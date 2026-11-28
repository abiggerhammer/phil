{-# LANGUAGE OverloadedStrings #-}
module Main (main) where

import Control.Monad (forM_, unless)
import Data.Text (Text)
import Phil.Surface.GrammarV1.Parser
import Phil.Surface.GrammarV1.ReferenceToken
import Phil.Surface.Syntax (Located (..))
import System.Environment (getArgs)

witnesses :: [(Text, GrammarV1GenericKind)]
witnesses =
  [ ("Type", GrammarV1TypeKind), ("Nat", GrammarV1NatKind)
  , ("Session", GrammarV1SessionKind), ("Message", GrammarV1MessageKind)
  , ("Effects", GrammarV1EffectsKind) ]

sourceFor :: Text -> Text
sourceFor kind = "type Probe[K : " <> kind <> "] = Unit;"

assert :: String -> Bool -> IO ()
assert label ok = unless ok (fail label)

parse :: Text -> Either GrammarV1ParseDiagnostic GrammarV1SourceFile
parse = parseGrammarV1StructuralSource "primitive-kind-pilot"

tokensFor :: Text -> IO [GrammarV1ReferenceToken]
tokensFor source = either (fail . show) (pure . map locatedValue)
  (lexGrammarV1ReferenceTokens "primitive-kind-pilot" source)

actual :: Text -> IO GrammarV1SourceFile
actual = either (fail . show) pure . parse

isLeft :: Either a b -> Bool
isLeft (Left _) = True
isLeft (Right _) = False

mapLocatedValue :: (a -> b) -> Located a -> Located b
mapLocatedValue f (Located span' value) = Located span' (f value)

changeTop :: (GrammarV1TopLevelDecl -> GrammarV1TopLevelDecl)
  -> GrammarV1SourceFile -> GrammarV1SourceFile
changeTop f ast = ast { grammarV1TopLevelDecls =
  map (mapLocatedValue f) (grammarV1TopLevelDecls ast) }

changeAlias :: (GrammarV1TypeAliasDecl -> GrammarV1TypeAliasDecl)
  -> GrammarV1SourceFile -> GrammarV1SourceFile
changeAlias f = changeTop $ \top -> top { grammarV1Declaration =
  mapLocatedValue change (grammarV1Declaration top) }
  where
    change (GrammarV1TypeAliasDeclaration alias) = GrammarV1TypeAliasDeclaration (f alias)
    change other = other

changeParam :: (GrammarV1GenericParam -> GrammarV1GenericParam)
  -> GrammarV1TypeAliasDecl -> GrammarV1TypeAliasDecl
changeParam f alias = alias { grammarV1TypeAliasGenericParams =
  map (mapLocatedValue f) (grammarV1TypeAliasGenericParams alias) }

actualKind :: GrammarV1SourceFile -> Maybe GrammarV1GenericKind
actualKind ast = case (grammarV1ModuleDecl ast, grammarV1ImportDecls ast,
    grammarV1TopLevelDecls ast) of
  (Nothing, [], [top]) ->
    let value = locatedValue top in
    case (grammarV1Attributes value, locatedValue (grammarV1Declaration value)) of
      ([], GrammarV1TypeAliasDeclaration alias)
        | locatedValue (grammarV1TypeAliasName alias) == "Probe"
        , locatedValue (grammarV1TypeAliasTarget alias) == GrammarV1UnitType
        , null (grammarV1TypeAliasRequirements alias) ->
            case grammarV1TypeAliasGenericParams alias of
              [parameter]
                | locatedValue (grammarV1GenericParamName (locatedValue parameter)) == "K" ->
                    Just (locatedValue (grammarV1GenericParamKind (locatedValue parameter)))
              _ -> Nothing
      _ -> Nothing
  _ -> Nothing

assertRefusal :: [GrammarV1ReferenceToken] -> GrammarV1SourceFile -> IO ()
assertRefusal tokens ast = do
  assert "source selection changed" (grammarV1PrimitivePilotSelected tokens)
  assert "checker accepted mismatched carrier" (not (grammarV1PrimitivePilotCheck tokens ast))
  assert "selected guard failed open" (isLeft (grammarV1PrimitivePilotValidate tokens ast))

outsideControl :: IO ()
outsideControl = do
  let source = "type Other[K : Type] = Unit;"
  ts <- tokensFor source
  ast <- actual source
  assert "outside source selected" (not (grammarV1PrimitivePilotSelected ts))
  assert "outside source behavior changed" (grammarV1PrimitivePilotValidate ts ast == Right ast)
  case grammarV1TopLevelDecls ast of
    [top] -> case locatedValue (grammarV1Declaration (locatedValue top)) of
      GrammarV1TypeAliasDeclaration alias ->
        assert "outside source AST changed" (locatedValue (grammarV1TypeAliasName alias) == "Other"
          && locatedValue (grammarV1TypeAliasTarget alias) == GrammarV1UnitType)
      _ -> fail "outside declaration changed"
    _ -> fail "outside source cardinality changed"

main :: IO ()
main = do
  args <- getArgs
  case args of
    ["--refuse"] -> do
      forM_ witnesses $ \(kind, _) -> do
        ts <- tokensFor (sourceFor kind)
        assert "selected domain not independently recognized" (grammarV1PrimitivePilotSelected ts)
        assert "rejecting pilot checker bypassed" (case parse (sourceFor kind) of
          Left (GrammarV1SyntaxDiagnostic Nothing message) ->
            message == "primitive generic-kind correspondence check failed"
          _ -> False)
      outsideControl
      putStrLn "PASS: real recognizer with rejecting pilot-only stub"
    [] -> do
      values <- mapM (\(kind, expected) -> do
        let source = sourceFor kind
        ts <- tokensFor source
        ast <- actual source
        assert "not selected" (grammarV1PrimitivePilotSelected ts)
        assert "actual AST kind/shape mismatch" (actualKind ast == Just expected)
        assert "checker refused actual AST" (grammarV1PrimitivePilotCheck ts ast)
        assert "guard did not return original located AST" (grammarV1PrimitivePilotValidate ts ast == Right ast)
        print (kind, ts, ast)
        pure (kind, ts, ast)) witnesses
      forM_ values $ \(kind, ts, _) ->
        forM_ values $ \(other, _, ast) -> unless (kind == other) (assertRefusal ts ast)
      case values of
        (_, ts, ast) : _ -> do
          record <- actual "record R {}"
          let wrongAlias = changeAlias (\a -> a { grammarV1TypeAliasName =
                mapLocatedValue (const "Other") (grammarV1TypeAliasName a) }) ast
              wrongBinder = changeAlias (changeParam (\p -> p { grammarV1GenericParamName =
                mapLocatedValue (const "J") (grammarV1GenericParamName p) })) ast
              wrongTarget = changeAlias (\a -> a { grammarV1TypeAliasTarget =
                mapLocatedValue (const GrammarV1BoolType) (grammarV1TypeAliasTarget a) }) ast
              wrongKind = changeAlias (changeParam (\p -> p { grammarV1GenericParamKind =
                mapLocatedValue (const (GrammarV1ProviderKind GrammarV1UnitType)) (grammarV1GenericParamKind p) })) ast
              noParam = changeAlias (\a -> a { grammarV1TypeAliasGenericParams = [] }) ast
              extraParam = changeAlias (\a -> a { grammarV1TypeAliasGenericParams =
                grammarV1TypeAliasGenericParams a ++ grammarV1TypeAliasGenericParams a }) ast
              wrongDeclaration = ast { grammarV1TopLevelDecls = grammarV1TopLevelDecls record }
              noDecl = ast { grammarV1TopLevelDecls = [] }
              extraDecl = ast { grammarV1TopLevelDecls =
                grammarV1TopLevelDecls ast ++ grammarV1TopLevelDecls ast }
          mapM_ (assertRefusal ts) [wrongAlias, wrongBinder, wrongTarget, wrongKind,
            noParam, extraParam, wrongDeclaration, noDecl, extraDecl]
          case grammarV1TopLevelDecls ast of
            [Located span' _] -> do
              let at x = Located span' x
                  moduleAst = ast { grammarV1ModuleDecl =
                    Just (at (GrammarV1ModuleDecl (at (GrammarV1QualifiedName ["demo"])))) }
                  importAst = ast { grammarV1ImportDecls =
                    [at (GrammarV1ImportDecl (at (GrammarV1QualifiedName ["demo"])) Nothing)] }
                  attrAst = changeTop (\t -> t { grammarV1Attributes =
                    [at (GrammarV1Attribute (at "a") (at "b"))] }) ast
                  reqAst = changeAlias (\a -> a { grammarV1TypeAliasRequirements =
                    [at (GrammarV1StructuralRequirement (at "K") (at "linear"))] }) ast
              mapM_ (assertRefusal ts) [moduleAst, importAst, attrAst, reqAst]
            _ -> fail "positive AST not a singleton"
          let malformed = GrammarV1LiteralToken "type" : GrammarV1LiteralToken "Probe" : drop 2 ts
          assert "malformed lexical class selected" (not (grammarV1PrimitivePilotSelected malformed))
          assert "malformed token carrier accepted" (not (grammarV1PrimitivePilotCheck malformed ast))
        [] -> fail "no positive cases"
      forM_ ["type Probe[K : ] = Unit;", "type Probe[K : Type,] = Unit;",
        "type Probe[K : Type] = Unit; ;"] $ \source ->
          assert "malformed syntax accepted" (isLeft (parse source))
      outsideControl
      putStrLn "PASS: five actual production witnesses, twenty unequal-kind pairs, structural/carrier/syntax controls"
    _ -> fail "unexpected arguments"
