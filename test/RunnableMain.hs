{-# LANGUAGE OverloadedStrings #-}

module Main (main) where

import Data.Char (ord)
import Data.Foldable (toList)
import qualified Data.Map.Strict as Map
import Data.Text (Text)
import qualified Data.Text as Text
import Numeric (showHex)
import Phil.Assurance (Digest (..))
import Phil.Compiler
import Phil.Core.Scalar
  ( ScalarLiteral (ScalarUIntLiteral)
  , ScalarType (ScalarUInt)
  )
import Phil.LLVM
  ( LLVMArtifact (llvmArtifactModule, llvmArtifactText)
  , LLVMModule (llvmDataLayout, llvmRuntimeABIProfile, llvmTargetTriple)
  )
import Phil.Systems
  ( BlockId (..)
  , ScalarDataflowError (..)
  , StageContract (..)
  , SystemsArtifact (..)
  , SystemsBlock (..)
  , SystemsFunction (..)
  , SystemsOp (..)
  , SystemsProgram (..)
  , SystemsTerminator (..)
  , SystemsValue (systemsValueRole)
  , SystemsValueRole (TypedScalar)
  , ValueId (..)
  , systemsProgramDigest
  , verifyScalarDataflow
  )
import System.Exit (exitFailure)

main :: IO ()
main = do
  results <- sequence
    [ test "ordinary compiler target names are exact and closed" compilerTargetNamesExact
    , test "compatibility compiler remains the exact Linux target path" compatibilityCompilerIsLinuxTarget
    , test "ordinary Linux target profile is exact" linuxTargetProfileExact
    , test "ordinary Darwin target profile is exact and provider-ABI-free" darwinTargetProfileExact
    , test "target selection preserves pre-LLVM Systems identity" targetSelectionPreservesSystemsIdentity
    , test "runnable Unit source compiles through verified LLVM" validUnitCompiles
    , test "direct U32 return compiles through verified LLVM" validU32Compiles
    , test "checked scalar let binding compiles through verified LLVM" scalarBindingCompiles
    , test "source scalar binding identity survives into Systems IR" bindingIdentitySurvivesSystems
    , test "source scalar binding becomes the LLVM SSA name" bindingIdentitySurvivesLLVM
    , test "scalar variable aliases do not introduce a copy" scalarAliasDoesNotCopy
    , test "U32 scalar type survives into Systems IR" u32TypeSurvivesSystems
    , test "direct U32 literal and width survive into LLVM SSA" u32ValueSurvivesLLVM
    , test "scalar SSA verifier rejects a missing definition" missingScalarDefinitionRejects
    , test "scalar SSA verifier rejects multiple definitions" duplicateScalarDefinitionRejects
    , test "scalar SSA verifier rejects a non-dominating definition" nonDominatingScalarDefinitionRejects
    , test "Surface projection rejects scalar literal drift" sourceLiteralDriftRejects
    , test "Surface projection rejects return-target drift" sourceReturnTargetDriftRejects
    , test "runnable source identity is content-bound" sourceIdentityIsContentBound
    , test "Unit-only compatibility entry point rejects scalar programs" unitEntryRejectsScalar
    , test "runnable fragment requires main component" nonMainRejects
    , test "runnable fragment rejects unsupported provides type" unsupportedProvidesRejects
    , test "runnable fragment requires matching Unit return" nonUnitReturnRejects
    , test "U32 runnable fragment rejects non-scalar return" nonScalarU32Rejects
    , test "U32 runnable fragment rejects out-of-range literal" u32OverflowRejects
    , test "U32 let binding rejects out-of-range literal" u32BindingOverflowRejects
    , test "native runnable scalar ABI currently rejects U16" u16ReturnRejects
    , test "scalar runnable fragment rejects unsupported expression statements" scalarExpressionStatementRejects
    , test "Unit runnable fragment rejects extra statements" extraUnitStatementRejects
    , test "runnable fragment requires one component" multipleComponentsReject
    , test "closed U32 arithmetic positive range and grouping fixtures" arithPositiveCorpus
    , test "closed U32 arithmetic rejects range, syntax and erased argument fixtures" arithNegativeCorpus
    , test "semicolon alone selects the closed U32 route without admitting canonical Unit" operatorFreeDispatch
    , test "closed U32 rejects unsupported headers and multiple components" closedHeaderRefusals
    , test "same-result legacy and arithmetic artifacts cannot cross the source route gate" closedSwapRefusals
    , test "closed U32 N02 independently expected trace tag sequence and projection" exactClosedTraceAndProjection
    , test "closed U32 projection refuses exact-route artifact mutations" closedProjectionRefusals
    , test "closed U32 alias projection preserves exact lexical root and unused definitions" closedAliasProjection
    , test "closed U32 traces distinguish Text offsets from UTF-8 byte offsets" closedUTF8Trace
    , test "closed U32 uses the same Systems source projection across ordinary targets" closedTargetProjection
    ]
  if and results then pure () else exitFailure

unitSource :: Text
unitSource = Text.unlines
  [ "component main provides Unit {"
  , "    return unit"
  , "}"
  ]

u32Source :: Text
u32Source = Text.unlines
  [ "component main provides U32 {"
  , "    return 42"
  , "}"
  ]

bindingSource :: Text
bindingSource = Text.unlines
  [ "component main provides U32 {"
  , "    let answer = 42"
  , "    return answer"
  , "}"
  ]

aliasSource :: Text
aliasSource = Text.unlines
  [ "component main provides U32 {"
  , "    let original = 42"
  , "    let answer = original"
  , "    return answer"
  , "}"
  ]

returnChoiceSource :: Text
returnChoiceSource = Text.unlines
  [ "component main provides U32 {"
  , "    let answer = 42"
  , "    let wrong = 7"
  , "    return answer"
  , "}"
  ]

compilerTargetNamesExact :: Bool
compilerTargetNamesExact =
  map compilerTargetName supportedCompilerTargets
    == ["x86_64-unknown-linux-gnu", "aarch64-apple-darwin"]
    && parseCompilerTarget "x86_64-unknown-linux-gnu"
      == Just CompilerTargetX86_64UnknownLinuxGNU
    && parseCompilerTarget "aarch64-apple-darwin"
      == Just CompilerTargetAArch64AppleDarwin
    && parseCompilerTarget "x86_64-apple-darwin" == Nothing

compatibilityCompilerIsLinuxTarget :: Bool
compatibilityCompilerIsLinuxTarget =
  compileRunnable "unit.phil" unitSource
    == compileRunnableForTarget
      CompilerTargetX86_64UnknownLinuxGNU
      "unit.phil"
      unitSource

linuxTargetProfileExact :: Bool
linuxTargetProfileExact =
  targetProfileMatches
    CompilerTargetX86_64UnknownLinuxGNU
    "x86_64-unknown-linux-gnu"
    "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128"

darwinTargetProfileExact :: Bool
darwinTargetProfileExact =
  case compileRunnableForTarget
      CompilerTargetAArch64AppleDarwin
      "unit.phil"
      unitSource of
    Left _ -> False
    Right runnable ->
      let llvmModule = llvmArtifactModule (runnableLLVMArtifact runnable)
      in llvmTargetTriple llvmModule == "aarch64-apple-darwin"
          && llvmDataLayout llvmModule == "e-m:o-i64:64-i128:128-n32:64-S128"
          && llvmRuntimeABIProfile llvmModule == "phil-runtime/phase0/reference-v1"

targetSelectionPreservesSystemsIdentity :: Bool
targetSelectionPreservesSystemsIdentity =
  case ( compileRunnableForTarget
           CompilerTargetX86_64UnknownLinuxGNU
           "binding.phil"
           bindingSource
       , compileRunnableForTarget
           CompilerTargetAArch64AppleDarwin
           "binding.phil"
           bindingSource
       ) of
    (Right linux, Right darwin) ->
      runnableSystemsArtifact linux == runnableSystemsArtifact darwin
        && runnableLLVMArtifact linux /= runnableLLVMArtifact darwin
    _ -> False

targetProfileMatches :: CompilerTarget -> Text -> Text -> Bool
targetProfileMatches target expectedTriple expectedLayout =
  case compileRunnableForTarget target "unit.phil" unitSource of
    Left _ -> False
    Right runnable ->
      let llvmModule = llvmArtifactModule (runnableLLVMArtifact runnable)
      in llvmTargetTriple llvmModule == expectedTriple
          && llvmDataLayout llvmModule == expectedLayout

validUnitCompiles :: Bool
validUnitCompiles = case compileRunnable "unit.phil" unitSource of
  Left _ -> False
  Right runnable ->
    let llvm = llvmArtifactText (runnableLLVMArtifact runnable)
    in runnableResult runnable == RunnableUnit
        && Text.isInfixOf "define i32 @main() {" llvm
        && Text.isInfixOf "ret i32 0 ; return-unit" llvm

validU32Compiles :: Bool
validU32Compiles = case compileRunnable "u32.phil" u32Source of
  Left _ -> False
  Right runnable ->
    runnableResult runnable == RunnableScalar (ScalarUInt 32)

scalarBindingCompiles :: Bool
scalarBindingCompiles = case compileRunnable "binding.phil" bindingSource of
  Left _ -> False
  Right runnable -> runnableResult runnable == RunnableScalar (ScalarUInt 32)

bindingIdentitySurvivesSystems :: Bool
bindingIdentitySurvivesSystems = case compileRunnable "binding.phil" bindingSource of
  Left _ -> False
  Right runnable ->
    case mainFunction (runnableSystemsArtifact runnable) of
      Nothing -> False
      Just functionValue ->
        case Map.lookup (ValueId "source.value.answer") (systemsFunctionValues functionValue) of
          Just value -> systemsValueRole value == TypedScalar (ScalarUInt 32)
          Nothing -> False

bindingIdentitySurvivesLLVM :: Bool
bindingIdentitySurvivesLLVM = case compileRunnable "binding.phil" bindingSource of
  Left _ -> False
  Right runnable ->
    let llvm = llvmArtifactText (runnableLLVMArtifact runnable)
    in Text.isInfixOf "%source_value_answer = add i32 0, 42" llvm
        && Text.isInfixOf "ret i32 %source_value_answer" llvm

scalarAliasDoesNotCopy :: Bool
scalarAliasDoesNotCopy = case compileRunnable "alias.phil" aliasSource of
  Left _ -> False
  Right runnable ->
    let llvm = llvmArtifactText (runnableLLVMArtifact runnable)
    in Text.isInfixOf "%source_value_original = add i32 0, 42" llvm
        && Text.isInfixOf "ret i32 %source_value_original" llvm
        && not (Text.isInfixOf "%source_value_answer =" llvm)

u32TypeSurvivesSystems :: Bool
u32TypeSurvivesSystems = case compileRunnable "u32.phil" u32Source of
  Left _ -> False
  Right runnable ->
    case toList
        (systemsProgramFunctions (systemsArtifactProgram (runnableSystemsArtifact runnable))) of
      [functionValue] ->
        any ((== TypedScalar (ScalarUInt 32)) . systemsValueRole)
          (toList (systemsFunctionValues functionValue))
      _ -> False

u32ValueSurvivesLLVM :: Bool
u32ValueSurvivesLLVM = case compileRunnable "u32.phil" u32Source of
  Left _ -> False
  Right runnable ->
    let llvm = llvmArtifactText (runnableLLVMArtifact runnable)
    in Text.isInfixOf "define i32 @main() {" llvm
        && Text.isInfixOf "%synthetic_return_value_0 = add i32 0, 42" llvm
        && Text.isInfixOf "ret i32 %synthetic_return_value_0" llvm

missingScalarDefinitionRejects :: Bool
missingScalarDefinitionRejects =
  case compileRunnable "binding.phil" bindingSource of
    Left _ -> False
    Right runnable ->
      let bad = adjustEntryBlock
            (\blockValue -> blockValue { systemsBlockOps = [] })
            (runnableSystemsArtifact runnable)
      in case verifyScalarDataflow bad of
          Left ScalarDefinitionMissing {} -> True
          _ -> False

duplicateScalarDefinitionRejects :: Bool
duplicateScalarDefinitionRejects =
  case compileRunnable "binding.phil" bindingSource of
    Left _ -> False
    Right runnable ->
      let bad = adjustEntryBlock
            (\blockValue -> blockValue
              { systemsBlockOps = systemsBlockOps blockValue <> systemsBlockOps blockValue })
            (runnableSystemsArtifact runnable)
      in case verifyScalarDataflow bad of
          Left ScalarDefinitionMultiple {} -> True
          _ -> False

nonDominatingScalarDefinitionRejects :: Bool
nonDominatingScalarDefinitionRejects =
  case compileRunnable "binding.phil" bindingSource of
    Left _ -> False
    Right runnable ->
      case mainFunction (runnableSystemsArtifact runnable) of
        Nothing -> False
        Just functionValue ->
          case Map.lookup (BlockId "block.entry") (systemsFunctionBlocks functionValue) of
            Nothing -> False
            Just entryBlock ->
              let lateBlockId = BlockId "late.definition"
                  lateBlock = SystemsBlock
                    { systemsBlockId = lateBlockId
                    , systemsBlockOps = systemsBlockOps entryBlock
                    , systemsBlockTerminator = TermEnd "late-definition-test"
                    }
                  changedFunction = functionValue
                    { systemsFunctionBlocks = Map.fromList
                        [ (BlockId "block.entry", entryBlock { systemsBlockOps = [] })
                        , (lateBlockId, lateBlock)
                        ]
                    }
                  bad = replaceMainFunction changedFunction (runnableSystemsArtifact runnable)
              in case verifyScalarDataflow bad of
                  Left ScalarUseBeforeDefinition {} -> True
                  _ -> False

sourceLiteralDriftRejects :: Bool
sourceLiteralDriftRejects =
  case compileRunnable "binding.phil" bindingSource of
    Left _ -> False
    Right runnable ->
      let bad = adjustEntryBlock changeLiteral (runnableSystemsArtifact runnable)
      in case verifyRunnableSourceProjection "binding.phil" bindingSource bad of
          Left (RunnableSourceProjectionError SourceProjectionNamedLiteralMismatch {}) -> True
          _ -> False
  where
    changeLiteral blockValue = blockValue
      { systemsBlockOps = map rewrite (systemsBlockOps blockValue) }
    rewrite operation = case operation of
      OpScalarLiteral (ValueId "source.value.answer") _ ->
        OpScalarLiteral (ValueId "source.value.answer") (ScalarUIntLiteral 32 43)
      _ -> operation

sourceReturnTargetDriftRejects :: Bool
sourceReturnTargetDriftRejects =
  case compileRunnable "return-choice.phil" returnChoiceSource of
    Left _ -> False
    Right runnable ->
      let bad = adjustEntryBlock
            (\blockValue -> blockValue
              { systemsBlockTerminator = TermReturnScalar (ValueId "source.value.wrong") })
            (runnableSystemsArtifact runnable)
      in case verifyRunnableSourceProjection "return-choice.phil" returnChoiceSource bad of
          Left (RunnableSourceProjectionError SourceProjectionReturnTargetMismatch {}) -> True
          _ -> False

sourceIdentityIsContentBound :: Bool
sourceIdentityIsContentBound =
  case ( compileRunnable "one.phil" bindingSource
       , compileRunnable "two.phil" (bindingSource <> "\n")
       ) of
    (Right first, Right second) -> runnableSourceDigest first /= runnableSourceDigest second
    _ -> False

unitEntryRejectsScalar :: Bool
unitEntryRejectsScalar = case compileRunnableUnit "u32.phil" u32Source of
  Left RunnableFragmentError {} -> True
  _ -> False

nonMainRejects :: Bool
nonMainRejects = fragmentRejects $ Text.unlines
  [ "component not_main provides Unit {"
  , "    return unit"
  , "}"
  ]

unsupportedProvidesRejects :: Bool
unsupportedProvidesRejects = fragmentRejects $ Text.unlines
  [ "component main provides Bool {"
  , "    return true"
  , "}"
  ]

nonUnitReturnRejects :: Bool
nonUnitReturnRejects = fragmentRejects $ Text.unlines
  [ "component main provides Unit {"
  , "    return true"
  , "}"
  ]

nonScalarU32Rejects :: Bool
nonScalarU32Rejects = fragmentRejects $ Text.unlines
  [ "component main provides U32 {"
  , "    return unit"
  , "}"
  ]

u32OverflowRejects :: Bool
u32OverflowRejects = fragmentRejects $ Text.unlines
  [ "component main provides U32 {"
  , "    return 4294967296"
  , "}"
  ]

u32BindingOverflowRejects :: Bool
u32BindingOverflowRejects = fragmentRejects $ Text.unlines
  [ "component main provides U32 {"
  , "    let answer = 4294967296"
  , "    return answer"
  , "}"
  ]

u16ReturnRejects :: Bool
u16ReturnRejects = fragmentRejects $ Text.unlines
  [ "component main provides U16 {"
  , "    return 42"
  , "}"
  ]

scalarExpressionStatementRejects :: Bool
scalarExpressionStatementRejects = fragmentRejects $ Text.unlines
  [ "component main provides U32 {"
  , "    1"
  , "    return 42"
  , "}"
  ]

extraUnitStatementRejects :: Bool
extraUnitStatementRejects = fragmentRejects $ Text.unlines
  [ "component main provides Unit {"
  , "    unit"
  , "    return unit"
  , "}"
  ]

multipleComponentsReject :: Bool
multipleComponentsReject = fragmentRejects $ unitSource <> Text.unlines
  [ "component helper provides Unit {"
  , "    return unit"
  , "}"
  ]

closedStageId :: Text
closedStageId = "surface-to-systems/runnable-main/closed-u32-arithmetic/v1"

legacyStageId :: Text
legacyStageId = "surface-to-systems/runnable-main/v3"

arithSource :: Text -> Text
arithSource body = "component main provides U32 { " <> body <> " }\n"

arithResult :: Integer -> RunnableProgram -> Bool
arithResult expected runnable = case mainFunction (runnableSystemsArtifact runnable) of
  Nothing -> False
  Just function -> case Map.lookup (systemsFunctionEntry function) (systemsFunctionBlocks function) of
    Just block -> case systemsBlockTerminator block of
      TermReturnScalar value ->
        OpScalarLiteral value (ScalarUIntLiteral 32 expected) `elem` systemsBlockOps block
      _ -> False
    Nothing -> False

bothEntriesAdmit :: Text -> Integer -> Text -> Bool
bothEntriesAdmit stage expected source =
  case compileRunnable "arithmetic.phil" source of
    Left _ -> False
    Right runnable ->
      let artifact = runnableSystemsArtifact runnable
      in stageContractId (systemsArtifactStageContract artifact) == stage
        && runnableResult runnable == RunnableScalar (ScalarUInt 32)
        && arithResult expected runnable
        && verifyRunnableSourceProjection "arithmetic.phil" source artifact == Right ()

arithPositiveCorpus :: Bool
arithPositiveCorpus = all (\(expression,value) ->
  bothEntriesAdmit closedStageId value (arithSource ("return " <> expression <> ";"))) cases
  where
    cases =
      [ ("0+0",0), ("10+20",30), ("255+1",256), ("2147483647+1",2147483648)
      , ("4294967294+1",4294967295), ("0-0",0), ("20-7",13)
      , ("4294967295-4294967295",0), ("0*4294967295",0)
      , ("65535*65537",4294967295), ("4294967295*1",4294967295)
      , ("2+3*4",14), ("(2+3)*4",20), ("20-7-3",10), ("20-(7-3)",16)
      , ("2*(3+(4*5))",46)
      ]

arithRejects :: Text -> SystemsArtifact -> Bool
arithRejects source artifact =
  isClosedRefusal (compileRunnable "arithmetic.phil" source)
    && isClosedRefusal (verifyRunnableSourceProjection "arithmetic.phil" source artifact)
  where
    isClosedRefusal (Left RunnableClosedUIntError {}) = True
    isClosedRefusal _ = False

arithNegativeCorpus :: Bool
arithNegativeCorpus =
  case compileRunnable "arithmetic.phil" (arithSource "return 42;") of
    Left _ -> False
    Right runnable -> all (\body -> arithRejects (arithSource body) (runnableSystemsArtifact runnable))
      [ "return 4294967295+1;", "return 4294967295+4294967295;"
      , "return 0-1;", "return 7-8;", "return 0+4294967296;", "return 10-(-1);"
      , "return 65536*65536;", "return 4294967295*2;", "return 4294967296*0;"
      , "return (4294967295+1)-1;", "return (0-1)*0;", "return 65536*65536-1;"
      , "return 4294967296;", "return x;", "let x=4294967296; return 42;"
      , "let x=42; let x=42; return x;", "return 42; return 42;"
      , "let x=42; return x", "let x=42 return x;", "return 40 + 2"
      , "let x=42; return x();", "let x=42; return x[];", "let x=42; return x[]();"
      , "let x=1; return x () + 1;", "let x=1; return x // comment\n [] + 1;"
      , "let x=1; return x[ ] ( ) + 1;"
      , "let x=1; return x.member + 1;", "let x=1; return x(2) + 1;"
      , "return 40/2;", "return 40%2;", "return 40<<2;", "return 40>>2;"
      , "return 40 + # 2;", "let dead=4294967295+1; return 0;"
      , "let dead=0-1; return 0;", "let dead=65536*65536*0; return 0;"
      , "return (1,2);"
      ]

operatorFreeDispatch :: Bool
operatorFreeDispatch =
  all (bothEntriesAdmit closedStageId 42 . arithSource)
    [ "return 42;", "let x=42; return x;", "let x=42; let y=(x); return y;"
    , "return (42);", "return 42; // ; + - * / % << >>\n"
    ]
    && all (bothEntriesAdmit legacyStageId 42 . arithSource)
      [ "return 42", "let x = 42 return x", "let x = 42 let y = (x) return y"
      , "return (42)", "return 42 // ; + - * / % << >>\n"
      ]
    && all (bothEntriesAdmit closedStageId 2 . arithSource)
      [ "let x=1; return x+1;", "let x=1; return (x)+1;"
      , "let x=1; return x // + hidden\n + 1;"
      ]

closedHeaderRefusals :: Bool
closedHeaderRefusals =
  case compileRunnable "arithmetic.phil" (arithSource "return 42;") of
    Left _ -> False
    Right runnable -> all (\source -> arithRejects source (runnableSystemsArtifact runnable))
      [ "component main provides Unit { return unit; }"
      , "component main provides U16 { return 42; }"
      , "component helper provides U32 { return 42; }"
      , "component main(x: U32) provides U32 { return x; }"
      , "component main provides U32 { return 42; } component other provides U32 { return 42; }"
      ]

rebindStage :: (StageContract -> StageContract) -> SystemsArtifact -> SystemsArtifact
rebindStage change artifact =
  artifact {systemsArtifactStageContract = change (systemsArtifactStageContract artifact)}

closedSwapRefusals :: Bool
closedSwapRefusals = all check
  [ ("return 42;","return 42")
  , ("let x = 42; let y = (x); return y;","let x = 42 let y = (x) return y")
  ]
  where
    check (cBody,vBody) =
      let c = arithSource cBody
          v = arithSource vBody
          file = "arithmetic.phil"
      in case (compileRunnable file c,compileRunnable file v) of
        (Right cc,Right vv) ->
          let cArt = runnableSystemsArtifact cc
              vArt = runnableSystemsArtifact vv
              digest = runnableSourceDigest
              stageError source expected actual supplied =
                verifyRunnableSourceProjection file source supplied ==
                  Left (RunnableSourceProjectionError (SourceProjectionStageMismatch expected actual))
              counterfeit = rebindStage (\s -> s {stageContractId = closedStageId,
                stageSourceArtifactDigest = digest cc}) vArt
          in verifyRunnableSourceProjection file c cArt == Right ()
            && verifyRunnableSourceProjection file v vArt == Right ()
            && stageError c closedStageId legacyStageId vArt
            && stageError v legacyStageId closedStageId cArt
            && stageError c closedStageId legacyStageId
                 (rebindStage (\s -> s {stageSourceArtifactDigest = digest cc}) vArt)
            && stageError v legacyStageId closedStageId
                 (rebindStage (\s -> s {stageSourceArtifactDigest = digest vv}) cArt)
            && stageError c closedStageId "unknown"
                 (rebindStage (\s -> s {stageContractId = "unknown"}) cArt)
            && verifyRunnableSourceProjection file c counterfeit ==
                 Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
        _ -> False

exactClosedTraceAndProjection :: Bool
exactClosedTraceAndProjection =
  case compileRunnable "arithmetic.phil" source of
    Left _ -> False
    Right runnable ->
      let artifact = runnableSystemsArtifact runnable
          stage = systemsArtifactStageContract artifact
          trace = stageTraceRelation stage
          sourcePinMatches = runnableSourceDigest runnable ==
            Digest "e12b5823b9e5d5eeff3a2d0ac03d2ed23fc3bd62937f4460bb78afc17b93acc7"
          expected = ValueId "synthetic.return.value.0"
      in sourcePinMatches && trace == n02ExpectedRows
        && case mainFunction artifact of
          Just fn -> Map.keys (systemsFunctionValues fn) == [expected]
            && case Map.lookup (systemsFunctionEntry fn) (systemsFunctionBlocks fn) of
              Just block -> systemsBlockOps block == [OpScalarLiteral expected (ScalarUIntLiteral 32 20)]
                && systemsBlockTerminator block == TermReturnScalar expected
              Nothing -> False
          Nothing -> False
  where
    source = arithSource "return (2 + 3) * 4;"

-- Exact expected rows transcribed from the independently specified ASCII
-- witness. Deliberately never derive an expectation from the compiler output.
n02ExpectedRows :: [Text]
n02ExpectedRows = zipWith testRow [0..]
  [ ("H",[digest,"933fa282487eeae6ba224d68a8d49b9691c4e1dd",
      "1be5b290e2f6148e580def101b947b7a4ca4dd92","70aabbf9ea95271b1ed6852dfe5ace049bbda959",
      "1b5d1a200bb3edfee04ee047a43191a2ff2c6751","800b3fa7b15bf0ee85b005520a95076093ec11fe",
      "U32","closed-u32-v1"])
  , ("D",["0,15,0,52,0,52","1,2,10,15,10,15","3,4,24,28,24,28","4,15,28,52,28,52","absent"])
  , ("I",["s0:rLGL","7,8,38,40,38,40","2","32","2"])
  , ("I",["s0:rLGR","9,10,42,43,42,43","3","32","3"])
  , ("B",["s0:rLG","7,10,38,43,38,43","8,9,40,42,40,42","add","s0:rLGL","s0:rLGR","32","2","3","5"]
      ++ site "s0:rLG" "8,9,40,42,40,42")
  , ("G",["s0:rL","6,11,37,45,37,45","s0:rLG","32","5"])
  , ("I",["s0:rR","12,13,47,48,47,48","4","32","4"])
  , ("B",["s0:r","6,13,37,48,37,48","11,12,45,47,45,47","mul","s0:rL","s0:rR","32","5","4","20"]
      ++ site "s0:r" "11,12,45,47,45,47")
  , ("R",["0","5,14,30,50,30,50","s0:r","define","synthetic.return.value.0","32","20"])
  , ("Z",["0","0","complete","0","0"])
  ]
  where
    digest = "e12b5823b9e5d5eeff3a2d0ac03d2ed23fc3bd62937f4460bb78afc17b93acc7"
    site expr spanText =
      ["n1a:" <> digest <> ":" <> expr,"component.main/" <> expr <> "/" <> spanText
      ,"n1a:" <> digest <> ":component.main","before-scalar-projection:" <> expr,"established"]

testRow :: Int -> (Text, [Text]) -> Text
testRow index (tag, fields) =
  Text.intercalate ":" ("n1a1" : Text.pack (show index) : tag : map (Text.concatMap asciiHex) fields)
  where
    asciiHex character =
      let code = ord character
          hex = showHex code ""
      in Text.pack (if code < 16 then '0' : hex else hex)

closedUTF8Trace :: Bool
closedUTF8Trace = case compileRunnable "arithmetic.phil" source of
  Left _ -> False
  Right runnable ->
    let artifact = runnableSystemsArtifact runnable
        resultRow = testRow 2 ("I",["s0:r","6,7,42,44,43,45","42","32","42"])
    in resultRow `elem` stageTraceRelation (systemsArtifactStageContract artifact)
      && verifyRunnableSourceProjection "arithmetic.phil" source artifact == Right ()
      && verifyRunnableSourceProjection "arithmetic.phil" (Text.replace "é" "e" source) artifact
           == Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
  where
    source = arithSource "// é\nreturn 42;"

closedTargetProjection :: Bool
closedTargetProjection =
  case (compileRunnableForTarget CompilerTargetX86_64UnknownLinuxGNU "arithmetic.phil" source,
        compileRunnableForTarget CompilerTargetAArch64AppleDarwin "arithmetic.phil" source) of
    (Right linux,Right darwin) -> runnableSystemsArtifact linux == runnableSystemsArtifact darwin
      && llvmTargetTriple (llvmArtifactModule (runnableLLVMArtifact linux)) == "x86_64-unknown-linux-gnu"
      && llvmTargetTriple (llvmArtifactModule (runnableLLVMArtifact darwin)) == "aarch64-apple-darwin"
    _ -> False
  where
    source = arithSource "return 65535*65537;"

closedProjectionRefusals :: Bool
closedProjectionRefusals =
  case compileRunnable "arithmetic.phil" source of
    Left _ -> False
    Right runnable ->
      let artifact = runnableSystemsArtifact runnable
          stage = systemsArtifactStageContract artifact
          changedTarget art = rebindStage (\s -> s {
            stageTargetArtifactDigest = systemsProgramDigest (systemsArtifactProgram art)}) art
          useOtherValue = changedTarget (adjustEntryBlock (\b -> b {
            systemsBlockTerminator = TermReturnScalar (ValueId "source.value.b")}) artifact)
          reorderedOps = changedTarget
            (adjustEntryBlock (\b -> b {systemsBlockOps = reverse (systemsBlockOps b)}) artifact)
          reorderedRows = rebindStage (\s -> s {stageTraceRelation = reverse (stageTraceRelation stage)}) artifact
          missingTrace = rebindStage (\s -> s {stageTraceRelation = drop 1 (stageTraceRelation stage)}) artifact
          expected = Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
      in all (\bad -> verifyRunnableSourceProjection "arithmetic.phil" source bad == expected)
        [useOtherValue,reorderedOps,reorderedRows,missingTrace]
        && verifyRunnableSourceProjection "arithmetic.phil" (source <> "\n") artifact == expected
  where
    source = arithSource "let a=7; let b=7; let dead=1+1; return a;"

closedAliasProjection :: Bool
closedAliasProjection =
  case compileRunnable "arithmetic.phil" source of
    Left _ -> False
    Right runnable ->
      let artifact = runnableSystemsArtifact runnable
          a = ValueId "source.value.a"
          b = ValueId "source.value.b"
          dead = ValueId "source.value.dead"
      in case mainFunction artifact of
        Just fn -> Map.keys (systemsFunctionValues fn) == [a,b,dead]
          && case Map.lookup (systemsFunctionEntry fn) (systemsFunctionBlocks fn) of
            Just block -> systemsBlockOps block ==
              [OpScalarLiteral a (ScalarUIntLiteral 32 7), OpScalarLiteral b (ScalarUIntLiteral 32 7),
               OpScalarLiteral dead (ScalarUIntLiteral 32 4)]
                && systemsBlockTerminator block == TermReturnScalar a
                && verifyRunnableSourceProjection "arithmetic.phil" source artifact == Right ()
            Nothing -> False
        Nothing -> False
  where
    source = arithSource "let a=7; let b=7; let c=(a); let d=c; let dead=2+2; return (d);"


mainFunction :: SystemsArtifact -> Maybe SystemsFunction
mainFunction artifact =
  Map.lookup "main" (systemsProgramFunctions (systemsArtifactProgram artifact))

replaceMainFunction :: SystemsFunction -> SystemsArtifact -> SystemsArtifact
replaceMainFunction functionValue artifact = artifact
  { systemsArtifactProgram = program
      { systemsProgramFunctions = Map.insert "main" functionValue (systemsProgramFunctions program) }
  }
  where
    program = systemsArtifactProgram artifact

adjustEntryBlock :: (SystemsBlock -> SystemsBlock) -> SystemsArtifact -> SystemsArtifact
adjustEntryBlock modify artifact =
  case mainFunction artifact of
    Nothing -> artifact
    Just functionValue ->
      let changed = functionValue
            { systemsFunctionBlocks = Map.adjust modify (BlockId "block.entry")
                (systemsFunctionBlocks functionValue)
            }
      in replaceMainFunction changed artifact

fragmentRejects :: Text -> Bool
fragmentRejects source = case compileRunnable "invalid.phil" source of
  Left RunnableFragmentError {} -> True
  _ -> False

test :: String -> Bool -> IO Bool
test label passed = do
  putStrLn ((if passed then "PASS: " else "FAIL: ") <> label)
  pure passed
