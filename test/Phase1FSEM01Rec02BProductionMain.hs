{-# LANGUAGE OverloadedStrings #-}

module Main (main) where

import Control.Monad (forM_, unless)
import qualified Crypto.Hash.SHA256 as SHA256
import qualified Data.ByteString as Bytes
import qualified Data.ByteString.Char8 as ASCII
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as Text
import Numeric (showHex)
import Phil.Compiler.SourceArchitecture
import Phil.Compiler.SourceBundle
import Phil.Compiler.SourceCore
import Phil.Compiler.SourceCorePolicy
import Phil.Compiler.SourceSystems
import Phil.Core.Checker (CheckState (..))
import Phil.Core.Context
import Phil.Core.DataDestruction (OwnedField (..))
import Phil.Core.Static
import Phil.Core.Syntax
import Phil.Surface.Check.Engine
import Phil.Surface.Check.Types
import Phil.Surface.GrammarV1.BinderScope (grammarV1ResolvedBinderCoreName)
import Phil.Surface.GrammarV1.CheckedRecordProjection
import Phil.Surface.GrammarV1.RecordSourceIdentity
import Phil.Surface.Lineage
import Phil.Surface.Syntax
import Phil.Systems.GenericLowering
import Phil.Systems.IR (CompilationProfile (CheckedRuntime))
import Phil.Systems.Phase1Stage (verifyPhase1StageBundle)

main :: IO ()
main = do
  original <- load "test/fixtures/fsem01-rec01-source-record-v1/accepted-full.phil"
    "test/fixtures/fsem01-rec02a-record-origin-v1/accepted.tsv"
    "5a7853282fdf151245a8def87242e1edeabd7253f97de023bbc822b1e57b3593"
    "7c7e3e79fe8d3b2dc9b0343c25ec0723585a366b4568a510e341f076fca4c9c8"
    "decl.fsem01.rec02a.packet" "decl.fsem01.rec02a.unpack" 60 179
  equal <- load "test/fixtures/fsem01-rec02b-production-v1/equal-typed.phil"
    "test/fixtures/fsem01-rec02b-production-v1/equal-typed.tsv"
    "9a0753c9f6a6b93040f24c4461b30e53f439f1785d9b60365e8f691145387ff9"
    "fa385376168cfeeac155c7b245e0cc92a99f9788a78c3d0239cc531847385d1f"
    "decl.fsem01.rec02b.test.packet" "decl.fsem01.rec02b.test.unpack" 58 177
  checkRun original [TyUInt 8, TyBool]
  checkRun equal [TyUInt 8, TyUInt 8]
  selectedVariants equal
  architectureControls
  putStrLn "PASS: REC-02B production, ordinary-source exclusions and actual lowering"

load :: Text -> FilePath -> String -> String -> Text -> Text -> Int -> Int
     -> IO CheckedRecordProjection
load path manifestPath sourcePin manifestPin recordKey functionKey start end = do
  source <- Bytes.readFile (Text.unpack path)
  manifest <- Bytes.readFile manifestPath
  assert "exact selected bytes" (digest source == sourcePin && digest manifest == manifestPin)
  let selection = (source, manifest)
      check = checkSelectedRecordProjection emptyStaticContext path selection
      rows = ASCII.lines manifest
  assert "record and function sites" (case rows of
    [_, record, function] ->
      drop 2 (ASCII.split '\t' record) == [ASCII.pack (Text.unpack recordKey), "0", ASCII.pack (show start)]
        && drop 2 (ASCII.split '\t' function) ==
          [ASCII.pack (Text.unpack functionKey), ASCII.pack (show start), ASCII.pack (show end)]
    _ -> False)
  assert "changed source or manifest cannot stand in for selected bytes"
    (not (accepted (check (source <> "\n", manifest))) &&
     not (accepted (check (source, manifest <> "\n"))))
  subject <- require (check selection)
  let witness = projectionWitness subject
  assert "selected record and function identities"
    (identityDeclarationKey (checkedRecordIdentity witness) == DeclarationKey recordKey
      && identityDeclarationKey (checkedFunctionIdentity witness) == DeclarationKey functionKey)
  pure subject

checkRun :: CheckedRecordProjection -> [Ty] -> IO ()
checkRun subject unrestrictedTypes = do
  let run = traceSurfaceCheckedRecord subject
      witness = projectionWitness subject
      owner = grammarV1ResolvedBinderCoreName (checkedOwner witness)
      payload = grammarV1ResolvedBinderCoreName (checkedReturnedBinder witness)
      resultTy = TyBytes (RefNat 8)
      env = (emptySurfaceEnvironment emptyStaticContext)
        { surfaceInitialBindings = Map.singleton (unName owner)
            (InitialBinding Linear (checkedOwnerType witness) PlainShape) }
  initial <- present "initial state" (recordProjectionInitial run)
  after <- present "post-let state" (recordProjectionAfterLet run)
  terminal <- present "terminal path" (recordProjectionTerminal run)
  result <- require (recordProjectionOutcome run)
  native <- require (eliminateCheckedRecord witness (resourceContext (stateCore initial)))
  assert "actual typed initialization and exact native successor"
    (linearBindings (resourceContext (stateCore initial)) == Map.singleton owner (checkedOwnerType witness)
      && resourceContext (stateCore after) == native)
  assert "field metadata and OwnedBytesShape"
    (Map.lookup (unName payload) (stateBindings after) ==
      Just (BindingMeta Linear resultTy (OwnedBytesShape (RefNat 8) (Just (RefOpaque (SortStableId "OwnedBytes") (unName payload)))))
      && Map.notMember (unName owner) (stateBindings after)
      && [ty | (OwnedField _ Unrestricted ty, Just _) <- checkedRecordFieldPlan witness] == unrestrictedTypes)
  assert "actual ordinary terminal return"
    (pathControl terminal == PathReturn resultTy
      && coreControls result == [Return resultTy]
      && linearBindings (resourceContext (stateCore (pathState terminal))) == Map.empty
      && checkSurfaceCheckedRecord subject == Right result)
  let located = projectionComponent subject
      component = locatedValue located
  case blockStatements (locatedValue (componentBody component)) of
    [Located site (LetStatement patternValue _), ret] -> do
      let rejected pat = checkSurfaceComponent env
            (Located (locatedSpan located) (component { componentBody = Located site (Block
              [Located site (LetStatement pat (Located site (VariableExpression "missing"))), ret]) }))
      forM_ [patternValue, Located site (TuplePattern [patternValue])] $ \pat ->
        assert "ordinary, raw and nested record rejects before own RHS" $ case rejected pat of
          Left err -> surfaceErrorClass err == TypeMismatch
            && surfaceErrorDetail err == "record elimination requires the exact checked original source projection"
          Right _ -> False
    _ -> fail "canonical source projection does not carry one let and one return"
  where
    coreControls = checkedTerminalControls

selectedVariants :: CheckedRecordProjection -> IO ()
selectedVariants reference = do
  let path = "test/fixtures/fsem01-rec02b-production-v1/equal-typed.phil"
  original <- Bytes.readFile (Text.unpack path)
  let select source recordKey functionKey =
        let header = ASCII.intercalate "\t"
              ["phil-record-origin-v1", "grammar-v1", ASCII.pack (Text.unpack path), ASCII.pack (digest source)]
            record = ASCII.intercalate "\t" ["record", "equal-packet-site", recordKey, "0", "58"]
            function = ASCII.intercalate "\t"
              ["fn", "equal-unpack-site", functionKey, "58", ASCII.pack (show (Bytes.length source))]
            selection = (source, ASCII.unlines [header, record, function])
        in checkSelectedRecordProjection emptyStaticContext path selection selection
      check source = select source "decl.fsem01.rec02b.test.packet" "decl.fsem01.rec02b.test.unpack"
      alter fields = replaceBytes "tag, payload, flag" fields original
  forM_ [alter "flag, payload, tag", alter "payload",
          replaceBytes "return payload" "return b" (alter "tag, payload = b, flag")] $ \source -> do
    checked <- require (check source)
    assert "explicitly selected aliases, omission and reorder preserve the declared nominal schema"
      (checkedOwnerType (projectionWitness checked) == checkedOwnerType (projectionWitness reference)
        && accepted (checkSurfaceCheckedRecord checked))
  forM_ [alter "tag, payload, tag", alter "other, payload, flag", alter "tag, flag",
          replaceBytes "return payload" "return tag" original] $ \source ->
    assert "explicitly selected invalid field plan or return is refused" (not (accepted (check source)))
  reordered <- require (check (replaceBytes "tag : U8, payload : Bytes[8], flag : U8"
    "flag : U8, payload : Bytes[8], tag : U8" original))
  assert "declared schema order changes nominal identity"
    (checkedOwnerType (projectionWitness reordered) /= checkedOwnerType (projectionWitness reference))
  renamed <- require (select original "decl.fsem01.rec02b.test.other-packet" "decl.fsem01.rec02b.test.other-unpack")
  assert "different selected nominal and function keys stay distinct under identical display names"
    (checkedOwnerType (projectionWitness renamed) /= checkedOwnerType (projectionWitness reference)
      && identityDeclarationKey (checkedFunctionIdentity (projectionWitness renamed)) /=
        identityDeclarationKey (checkedFunctionIdentity (projectionWitness reference)))

replaceBytes :: Bytes.ByteString -> Bytes.ByteString -> Bytes.ByteString -> Bytes.ByteString
replaceBytes original replacement source =
  let (before, rest) = ASCII.breakSubstring original source
  in before <> replacement <> Bytes.drop (Bytes.length original) rest

architectureControls :: IO ()
architectureControls = do
  portable <- require (decodePortableSourceBundle bundleText)
  checked <- require (checkPortableSourceBundle (Map.singleton "program:demo" key)
    (Map.singleton key (environment {surfaceExpectedProvides = Just TyUnit})) portable)
  architecture <- require (buildCheckedSourceArchitecture roots checked)
  admission <- require (prepareSourceSystemsAdmission policy architecture program)
  lowered <- require (lowerSourceSystems admission realization)
  _ <- require (verifyPhase1StageBundle lowered)
  case checkedSourceUnits checked of
    [unit] -> do
      let location = locatedSpan (checkedSourceComponent unit)
          recordSite offset = SourceSpan (SourcePoint "carrier" 1 offset offset)
            (SourcePoint "carrier" 1 (offset + 1) (offset + 1))
          carrier offset = Located (recordSite offset) (RecordPattern
            (Located location "Packet") [(Located location "field", Located location "target")])
          value = Located location UnitExpression
          binding patternValue = Located location (LetStatement patternValue value)
          inner offset = Located location (Block [binding (carrier offset)])
          borrow offset = Located location (BorrowExpression value "borrowed" (inner offset))
          prop offset = Located location (PropositionNegation
            (Located location (PropositionEqual value (borrow offset))))
          arm offset = Located location (CaseArm (CasePattern "alt" []) (inner offset))
          cleanArm = Located location (CaseArm (CasePattern "clean" []) (Located location (Block [])))
          component = locatedValue (checkedSourceComponent unit)
          replaceBody statements = component {componentBody = Located location (Block statements)}
          asStatement = Located location . ExpressionStatement
          patternOnly = case blockStatements (locatedValue (componentBody component)) of
            Located letSpan (LetStatement _ rhs) : rest ->
              replaceBody (Located letSpan (LetStatement (carrier 10) rhs) : rest)
            _ -> component
          variants =
            [ patternOnly
            , replaceBody [binding (Located location (TuplePattern [carrier 10]))]
            , replaceBody [asStatement (borrow 10)]
            , replaceBody [asStatement (Located location (DecideExpression value [cleanArm, arm 10, arm 20]))]
            , replaceBody [asStatement (Located location (OfferExpression value [cleanArm, arm 10, arm 20]))]
            , replaceBody [asStatement (Located location
                (FallbackExpression value (RejectFallback (borrow 10))))]
            , component {componentProvides = Just (Located location (SurfaceProofType (prop 10)))}
            , component {componentParameters =
                [Located location (Parameter "p" (Just (Located location
                  (SurfaceBytesType (borrow 10)))))]}
            , replaceBody [asStatement (Located location
                (ReceiveExpression (Located location (SurfaceBytesType (borrow 10))) (borrow 20)))]
            , replaceBody [asStatement (Located location
                (AcceptExpression (borrow 10) (Located location (SurfaceBytesType (borrow 20)))))]
            ]
          changed candidate = unit {checkedSourceComponent = Located location candidate}
          injected candidate = checked {checkedSourceUnits = [changed candidate]}
      forM_ variants $ \candidate -> do
        let bad = injected candidate
            forged = architecture {checkedSourceArchitectureBundle = bad}
            expected = SourceCoreUnsupportedRecordPattern (recordSite 10)
        assert "deterministic first record span at builder before missing root"
          (firstUnsupportedRecordPattern bad == Just (recordSite 10)
            && buildCheckedSourceArchitecture Map.empty bad ==
              Left (SourceArchitectureUnsupportedRecordPattern (recordSite 10)))
        assert "direct correspondence and wrapped admission exclude pattern carrier"
          (verifySourceCoreCorrespondence forged program == Left expected
            && prepareSourceSystemsAdmission policy forged program ==
              Left (SourceSystemsCorrespondenceRejected expected))
        assert "malformed native Core takes priority"
          (case prepareSourceSystemsAdmission policy forged invalidProgram of
            Left (SourceSystemsLoweringRejected _) -> True
            _ -> False)
      let semantics patternValue =
            sourceComponentDefinitionSemantics (replaceBody [binding patternValue])
          tag = Located location "tag"
          flag = Located location "flag"
          first = Located location "first"
          second = Located location "second"
          encoding constructor pairs = Located location (RecordPattern (Located location constructor) pairs)
          fields = [(tag, first), (flag, second)]
          encoded = semantics (encoding "Packet" fields)
          changedSpans = encoding "Packet"
            [(tag {locatedSpan = recordSite 20}, first), (flag, second {locatedSpan = recordSite 21})]
      assert "ordered observational encoding erases spans while retaining the constructor and each pair"
        (encoded == semantics (changedSpans {locatedSpan = recordSite 40})
          && all ((/= encoded) . semantics)
            [encoding "Other" fields, encoding "Packet" (reverse fields),
             encoding "Packet" ((tag, first) : fields), encoding "Packet" [(tag, second), (flag, first)]])
      let nonRoot = (changed patternOnly) {checkedSourceDeclarationKey = DeclarationKey "decl:other"}
          carried = checked {checkedSourceUnits = [unit, nonRoot]}
      assert "scan carried nonroot units"
        (firstUnsupportedRecordPattern carried == Just (recordSite 10)
          && verifySourceCoreCorrespondence (architecture {checkedSourceArchitectureBundle = carried}) program ==
            Left (SourceCoreUnsupportedRecordPattern (recordSite 10)))
    _ -> fail "test baseline should have one checked source unit"
  where
    key = DeclarationKey "decl:alpha"
    environment = emptySurfaceEnvironment emptyStaticContext
    roots = Map.singleton "program:demo" (InstanceLineageSiteId "instance.alpha")
    policy = emptySourceCoreCorrespondencePolicy
    bundleText = Text.unlines
      [ "PHIL-SOURCE-BUNDLE-LINEAGE-V1"
      , "grammar\t" <> unGrammarRevision canonicalGrammarRevisionV1
      , "root\tprogram:demo"
      , "unit\tunit.alpha\tsite.alpha\tdecl:alpha\tcomponent Alpha provides Unit { let ignored = unit return unit }"
      , "instance\tinstance.alpha\tinst:alpha"
      ]
    function = CoreSystemsFunction "Alpha" "entry" Map.empty $
      Map.singleton "entry" (CoreSystemsBlock "entry" [CoreTrace "source.checked"] (CoreSystemsEnd "return"))
    program = CoreSystemsProgram "rec02b test" CheckedRuntime
      (Map.singleton "Alpha" function) (Map.singleton "source.checked" Nothing)
    invalidProgram = program {coreProgramFunctions = Map.fromDistinctAscList [("Z", function), ("A", function)]}
    realization = GenericRealizationContext
      "context.rec02b" (SemanticAtom "test") "phase1-stage-verifier.v1"
      (Set.singleton "realization:rec02b") Set.empty Set.empty Map.empty Map.empty

assert :: String -> Bool -> IO ()
assert description condition = unless condition (fail description)

present :: String -> Maybe a -> IO a
present description = maybe (fail description) pure

require :: Show e => Either e a -> IO a
require = either (fail . show) pure

accepted :: Either e a -> Bool
accepted = either (const False) (const True)

digest :: Bytes.ByteString -> String
digest = concatMap hex . Bytes.unpack . SHA256.hash
  where
    hex byte = let digits = showHex byte "" in if byte < 16 then '0' : digits else digits
