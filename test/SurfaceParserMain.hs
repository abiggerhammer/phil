{-# LANGUAGE OverloadedStrings #-}

module Main (main) where

import Control.Monad (forM, unless)
import qualified Data.Text as Text
import qualified Data.Text.IO as TextIO
import Paths_phil_core (getDataFileName)
import Phil.Surface.GrammarV1.Parser
  ( GrammarV1ParseDiagnostic (..)
  , parseGrammarV1StructuralSource
  )
import Phil.Surface.Parser
  ( ParseDiagnostic
  , parseSurfaceFile
  , parseSurfaceType
  )
import Phil.Surface.Syntax
  ( Block (..)
  , Component (..)
  , Located (..)
  , SourcePoint (..)
  , SourceSpan (..)
  , SurfaceFile (..)
  )
import System.Exit (exitFailure)

main :: IO ()
main = do
  results <- sequence
    [ testIO "accepted and rejected Phase 0 witnesses all parse" testWitnessCorpus
    , testPure "source spans preserve file, line, column, and offset" testSourceSpans
    , testPure "parser requires complete input consumption" testTrailingGarbage
    , testPure "unterminated blocks are syntax errors" testUnterminatedBlock
    , testPure "unrepresentable UInt widths reject instead of wrapping" testUIntWidthOverflow
    , testPure "certified record refusal reports the exact reserved first field" testReservedRecordField
    ]
  unless (and results) exitFailure

testReservedRecordField :: Either String ()
testReservedRecordField = do
  let file = "record-field.phil"
      parse = parseGrammarV1StructuralSource file
      message = "'protocol' is a keyword and cannot be a record field name"
      checkSpan input line column offset = case parse input of
        Left (GrammarV1SyntaxDiagnostic (Just extent) detail)
          | detail == message
          , pointMatches (sourceSpanStart extent) file line column offset
          , pointMatches (sourceSpanEnd extent) file line (column + 8) (offset + 8) -> Right ()
        other -> Left ("expected exact keyword span and diagnostic, got " ++ show other)
  checkSpan "record CurveFeeSplit { protocol : U64, platform : U64 }" 1 24 23
  checkSpan "record R { // field follows\n  protocol: U64 }" 2 3 30
  checkSpan "record R { protocol // separator follows\n : U64 }" 1 12 11
  checkSpan "record R { protocol\n : U64 }" 1 12 11
  case parse "record CurveFeeSplit { protocolFee : U64, platform : U64 }" of
    Right _ -> Right ()
    other -> Left ("valid record no longer recognized: " ++ show other)
  case parse "record R { first U64 }" of
    Left GrammarV1CertifiedGrammarDiagnostic -> Right ()
    other -> Left ("unrelated refusal was reclassified: " ++ show other)

testIO :: String -> IO (Either String ()) -> IO Bool
testIO label action = action >>= report label

testPure :: String -> Either String () -> IO Bool
testPure label = report label

report :: String -> Either String () -> IO Bool
report label result =
  case result of
    Right () -> putStrLn ("PASS: " ++ label) >> pure True
    Left message -> putStrLn ("FAIL: " ++ label ++ " -- " ++ message) >> pure False

testWitnessCorpus :: IO (Either String ())
testWitnessCorpus = do
  results <- forM witnessPaths $ \relativePath -> do
    path <- getDataFileName relativePath
    source <- TextIO.readFile path
    pure $ case parseSurfaceFile (Text.pack relativePath) source of
      Right (SurfaceFile [_]) -> Right ()
      Right (SurfaceFile components) ->
        Left (relativePath ++ " parsed with unexpected component count " ++ show (length components))
      Left diagnostic -> Left (relativePath ++ " failed to parse: " ++ showDiagnostic diagnostic)
  pure $ case [message | Left message <- results] of
    [] -> Right ()
    failures -> Left (unlines failures)

witnessPaths :: [FilePath]
witnessPaths =
  [ "examples/upload/client.phil"
  , "examples/upload/server.phil"
  , "examples/rejected/01-reuse-consumed-endpoint.phil"
  , "examples/rejected/02-drop-live-endpoint.phil"
  , "examples/rejected/03-wrong-protocol-order.phil"
  , "examples/rejected/04-nonexhaustive-offer.phil"
  , "examples/rejected/05-raw-field-access.phil"
  , "examples/rejected/06-parsed-used-as-validated.phil"
  , "examples/rejected/07-unrelated-payload-length.phil"
  , "examples/rejected/08-incompatible-branch-join.phil"
  , "examples/rejected/09-continue-after-fatal-recognition-failure.phil"
  , "examples/rejected/10-accept-before-digest-check.phil"
  , "examples/rejected/11-copy-authority-capability.phil"
  , "examples/rejected/12-ignore-cancellation-cleanup.phil"
  , "examples/rejected/13-commit-unrelated-parsed.phil"
  , "examples/rejected/14-copy-owned-payload.phil"
  , "examples/rejected/15-drop-pending-receive.phil"
  , "examples/rejected/16-escape-shared-loan.phil"
  , "examples/rejected/17-use-evidence-wrong-context.phil"
  , "examples/rejected/18-prove-opaque-digest.phil"
  , "examples/rejected/19-label-does-not-transfer-proof.phil"
  , "examples/rejected/20-unchecked-wraparound-proof.phil"
  ]

testSourceSpans :: Either String ()
testSourceSpans =
  case parseSurfaceFile "span-test.phil" "component A {\n  let x = foo()\n}\n" of
    Left diagnostic -> Left ("valid source failed to parse: " ++ showDiagnostic diagnostic)
    Right (SurfaceFile [Located componentSpan component]) ->
      case blockStatements (locatedValue (componentBody component)) of
        [Located statementSpan _]
          | pointMatches (sourceSpanStart componentSpan) "span-test.phil" 1 1 0
              && pointMatches (sourceSpanStart statementSpan) "span-test.phil" 2 3 16 -> Right ()
          | otherwise -> Left
              ("unexpected source spans: component=" ++ show componentSpan
                ++ ", statement=" ++ show statementSpan)
        statements -> Left ("unexpected statement count: " ++ show (length statements))
    Right (SurfaceFile components) ->
      Left ("unexpected component count: " ++ show (length components))

pointMatches :: SourcePoint -> Text.Text -> Int -> Int -> Int -> Bool
pointMatches point file line column offset =
  sourcePointFile point == file
    && sourcePointLine point == line
    && sourcePointColumn point == column
    && sourcePointOffset point == offset

testTrailingGarbage :: Either String ()
testTrailingGarbage =
  case parseSurfaceFile "trailing.phil" "component A {} garbage" of
    Left _ -> Right ()
    Right _ -> Left "parser accepted trailing non-comment input"

testUnterminatedBlock :: Either String ()
testUnterminatedBlock =
  case parseSurfaceFile "unterminated.phil" "component A { let x = foo()" of
    Left _ -> Right ()
    Right _ -> Left "parser accepted an unterminated component block"

testUIntWidthOverflow :: Either String ()
testUIntWidthOverflow =
  let absurdWidth = "U" <> Text.replicate 100 "9"
  in case parseSurfaceType "width.phil" absurdWidth of
      Left _ -> Right ()
      Right parsed -> Left ("parser wrapped an unrepresentable width: " ++ show parsed)

showDiagnostic :: ParseDiagnostic -> String
showDiagnostic = show
