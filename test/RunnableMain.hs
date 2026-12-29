{-# LANGUAGE OverloadedStrings #-}

module Main (main) where

import Data.Char (ord)
import Data.Foldable (toList)
import Data.List (nub, permutations)
import qualified Data.Map.Strict as Map
import Data.Text (Text)
import qualified Data.Text as Text
import Numeric (showHex)
import Phil.Assurance (Digest (..), digestText)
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
  , SystemsValue (..)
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
    , test "experimental closed U32 SSA realizes binary instructions and rejects mutated evidence" n1bOrderedAndRefusals
    , test "closed U32 SSA verifier independently refuses graph and module substitutions" n1bIndependentLayerRefusals
    , test "closed U32 SSA refuses unused and subsequently repaired out-of-range intermediates" n1bIntermediateRangeRefusals
    , test "closed U32 SSA preserves full-width ordered operands and distinct equal binders" n1bFullWidthOrdered
    , test "closed U32 SSA producer and verifier refuse multiply overflow and subtraction underflow before repair" n1bRangeVerifierRefusals
    , test "closed U32 SSA retains unused valid arithmetic and returns the selected equal-valued alias" n1bUnusedBinaryReturnAlias
    , test "closed U32 SSA binds exact source bytes even when graph, module and output agree" n1bSourceOnlyReplayRefuses
    , test "closed U32 SSA pins first arithmetic refusal across competing failures" n1bFirstArithmeticRefusal
    , test "closed U32 SSA rejects fully rebound commutative operand substitutions" n1bCommutativeOperandReplay
    , test "closed U32 SSA refuses a literal before arithmetic with exact UTF-8 coordinates" n1bLiteralBeforeOperation
    , test "closed U32 SSA preserves grouping and precedence at intermediate range boundaries" n1bGroupingRangeBoundaries
    , test "closed U32 SSA checks full-width multiplication before a zero repair" n1bFullWidthProductRefusal
    , test "closed U32 SSA binds UTF-8 token extents independently of emitted instructions" n1bUTF8GraphReplay
    , test "closed U32 SSA retains immediate alias lineage even when register roots agree" n1bImmediateAliasReplay
    , test "closed U32 rejects duplicate and forward binders before later arithmetic failures" n1bBindingOrderRefusals
    , test "closed U32 independently pins equal high-bit computed operands in projection and SSA" closedComputedOperandOrder
    , test "closed U32 distinguishes escaped Unicode binders from literal escape spellings" closedEscapedBinderIdentity
    , test "closed U32 preserves padded decimal spelling and checks mathematical boundaries" closedPaddedDecimalBoundary
    , test "closed U32 subtracts across the signed boundary without signed comparison or zero repair" closedSignedBoundaryOrder
    , test "closed U32 retains ordered alias use sites when both operands share a register" closedSameRootOperandOrder
    , test "closed U32 evaluates the right operand even when a left zero determines the result" closedZeroLeftRange
    , test "closed U32 factorization checks the sum even when its factor is zero" closedAdditiveFactorizationBoundary
    , test "closed U32 checked multiplication association preserves the reached product boundary" closedMultiplicationAssociationBoundary
    , test "closed U32 mixed additive regrouping distinguishes both intermediate range boundaries" closedMixedAdditiveRegrouping
    , test "closed U32 zero-factor subtraction distinguishes distribution from checked factorization" closedZeroFactorSubtraction
    , test "closed U32 difference of squares retains checked factors and ordered equal roots" closedDifferenceOfSquares
    , test "closed U32 telescoping differences still check each intermediate" closedTelescopingDifferences
    , test "closed U32 cancellation of a shared addend checks both sums before subtraction" closedCommonAddendCancellation
    , test "closed U32 RHS obeys pre-binding scope even after a zero product operand" closedRhsBindingFrontier
    , test "closed U32 nonzero common multiplier checks products before cancellation" closedCommonMultiplierCancellation
    , test "closed U32 independent differences cannot borrow across checked subtraction boundaries" closedIndependentDifferences
    , test "closed U32 square expansion preserves each checked product and partial sum" closedSquareExpansionBoundary
    , test "closed U32 bilinear difference expansion cannot erase either checked factor" closedBilinearDifferenceExpansion
    , test "closed U32 crosses checked operators through a bound intermediate" closedBoundIntermediateMatrix
    , test "closed U32 checks each two-operator grouping over three independent bindings" closedThreeBindingGroupingMatrix
    , test "closed U32 retains shared intermediate fan-out and checks both branches before reconvergence" closedSharedIntermediateFanout
    , test "closed U32 preserves independent checked declaration order even when only one result is returned" closedIndependentDeclarationOrder
    , test "closed U32 joins computed aliases at the maximum after checked cancellation" closedComputedAliasCancellation
    , test "closed U32 first refusal distinguishes an overflowing operation from a literal in the other operand" closedCompetingLiteralOperation
    , test "closed U32 decimal admission never truncates at 64 or 128 bits" closedWideDecimalLiteral
    , test "closed U32 keeps supplementary-plane operand identity and CRLF byte extents" closedSupplementaryPlaneOperands
    , test "closed U32 binds target-specific arithmetic modules and text independently of source order" closedTargetArithmeticReplay
    , test "closed U32 rejects reordered, repeated and omitted evidence commitments before accepting ordered operands" closedCommitmentInventory
    , test "closed U32 orders definitions and first refusals across double-digit source and SSA identities" closedDoubleDigitOrder
    , test "closed U32 adds independently checked high-bit products only after a legal one-step reduction" closedHighBitProductSum
    , test "closed U32 admits a maximal square plus its exact complement but not a repaired overflowing successor square" closedSquareComplement
    , test "closed U32 preserves the first checked refusal across enclosing operator and skipped-sibling replacement" closedRefusalContextReplacement
    , test "closed U32 literal operands remain distinct from equal-valued bound operands" closedLiteralOperandIdentity
    , test "closed U32 unparenthesized mixed chains check precedence before left association" closedUnparenthesizedMixedChain
    , test "closed U32 multiplication admits the exact last quotient and refuses the next before repair" closedProductQuotientBoundary
    , test "closed U32 rejects equal-result arithmetic operator substitution in all evidence layers" closedEqualResultOperatorReplay
    , test "closed U32 admits exact additive complements and refuses one-step repaired range failures" closedAdditiveThresholds
    , test "closed U32 retains ordered unused alias declarations independently of their shared root" closedUnusedAliasOrder
    , test "closed U32 retains exact nested group ancestry and operation sites despite identical SSA" closedNestedGroupAncestry
    , test "closed U32 identity arithmetic creates a distinct definition rather than an alias" closedIdentityArithmeticDefinitions
    , test "closed U32 literal return remains a distinct definition after unused maximum arithmetic" closedLiteralReturnAfterArithmetic
    , test "closed U32 retains both repeated maximum products and their exact refusal sites" closedRepeatedProductOccurrences
    , test "closed U32 preserves checked intermediates across distributive arithmetic" closedDistributiveIntermediates
    , test "closed U32 preserves subtraction association at the exact zero boundary" closedSubtractionAssociationBoundary
    , test "closed U32 duplicate repair preserves the old lexical environment and checks the reached RHS" closedDuplicateRepairEnvironment
    , test "closed U32 parse guidance preserves accepted syntax and typed refusals" closedParseGuidance
    , test "closed U32 rejects unsupported headers and multiple components" closedHeaderRefusals
    , test "same-result legacy and arithmetic artifacts cannot cross the source route gate" closedSwapRefusals
    , test "closed U32 N02 independently expected trace tag sequence and projection" exactClosedTraceAndProjection
    , test "closed U32 projection refuses exact-route artifact mutations" closedProjectionRefusals
    , test "closed U32 alias projection preserves exact lexical root and unused definitions" closedAliasProjection
    , test "closed U32 traces distinguish Text offsets from UTF-8 byte offsets" closedUTF8Trace
    , test "closed U32 uses the same Systems source projection across ordinary targets" closedTargetProjection
    , test "closed U32 refusal evidence pins first failure with precise typed coordinates" closedTypedRefusals
    , test "closed U32 exact operator-free R02 inventories and lexical identities" closedExactOperatorFree
    , test "closed U32 verifier requires all five exact completion claims" closedCompletionDivergence
    , test "closed U32 rejects invented, substituted and replayed projection evidence" closedAdversarialEvidence
    , test "closed U32 Unicode binder and trailing trivia retain byte coordinates" closedUTF8Binder
    , test "closed U32 source names cannot capture generated SSA registers" closedSSANamespaceSeparation
    , test "legacy scalar lexical adjacency still uses v3" closedLegacyAdjacency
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

closedParseGuidance :: Bool
closedParseGuidance =
  bothEntriesAdmit closedStageId 4000000000 canonical
    && bothEntriesAdmit legacyStageId 42 bindingSource
    && case compileRunnable file canonical of
      Left _ -> False
      Right runnable ->
        all (checkParseRefusal (runnableSystemsArtifact runnable))
          [ (feeProgram "" "", True, Nothing)
          , (feeProgram ";" "", True, Nothing)
          , (feeProgram "" ";", True, Nothing)
          , (feeProgram " // ; is only trivia" "", True, Nothing)
          , (arithSource "return (40 + 2)", True, Nothing)
          , (arithSource "return 40 + ;", False, Nothing)
          , (arithSource "let protocol = 400000 * 10000; return protocol;", False,
              Just "'protocol' is a keyword and cannot be a local binding name")
          ]
          && case compileRunnable file (arithSource "return 40 + # 2;") of
            Left err@(RunnableClosedUIntError (ClosedUIntLexical _)) ->
              renderRunnableCompileError err == Text.pack (show err)
            _ -> False
  where
    file = "arithmetic.phil"
    canonical = feeProgram ";" ";"
    feeProgram letEnd returnEnd = Text.unlines
      [ "component main provides U32 {"
      , "    let fee = 400000 * 10000" <> letEnd
      , "    return fee" <> returnEnd
      , "}"
      ]
    hint = "In closed U32 syntax, end every let and the final return with ';'."
    checkParseRefusal artifact (source, wantHint, wantMessage) =
      case compileRunnable file source of
        Left err@(RunnableClosedUIntError (ClosedUIntParse detail)) ->
          let message = renderRunnableCompileError err
          in not (Text.null detail)
            && Text.isInfixOf hint message == wantHint
            && maybe True (\expected -> Text.isInfixOf expected message) wantMessage
            && verifyRunnableSourceProjection file source artifact == Left err
        _ -> False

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

testRow :: Int -> (Text,[Text]) -> Text
testRow index (tag, fields) =
  Text.intercalate ":" ("n1a1" : Text.pack (show index) : tag : map testField fields)

-- Compute the expected octets independently. This helper is in the public
-- test component, with no dependency on the Compiler's private trace encoder.
testField :: Text -> Text
testField = Text.concatMap (Text.concat . map hexByte . utf8 . ord)
  where
    hexByte octet =
      let h = showHex octet ""
      in Text.pack (if octet < 16 then '0' : h else h)
    utf8 n
      | n < 128 = [n]
      | n < 2048 = [192 + n `div` 64, continuation n]
      | n < 65536 = [224 + n `div` 4096, continuation (n `div` 64), continuation n]
      | otherwise = [240 + n `div` 262144, continuation (n `div` 4096),
                     continuation (n `div` 64), continuation n]
    continuation n = 128 + n `mod` 64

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
          trace = stageTraceRelation (systemsArtifactStageContract artifact)
      in all (`elem` trace) exactEdges && case mainFunction artifact of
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
    exactEdges =
      [ testRow 6 ("N",["s2:rG","19,20,55,56,55,56","a","b0:6","s0:r","source.value.a","32","7"])
      , testRow 8 ("L",["2","15,22,48,59,48,59","b2:16","16,17,52,53,52,53",
          "c","s2:r","alias","source.value.a","b0:6","32","7"])
      , testRow 9 ("N",["s3:r","25,26,65,66,65,66","c","b2:16","s2:r","source.value.a","32","7"])
      , testRow 10 ("L",["3","22,27,59,68,59,68","b3:23","23,24,63,64,63,64",
          "d","s3:r","alias","source.value.a","b2:16","32","7"])
      , testRow 15 ("N",["s5:rG","36,37,90,91,90,91","d","b3:23","s3:r","source.value.a","32","7"])
      ]


closedTypedRefusals :: Bool
closedTypedRefusals =
  case compileRunnable "arithmetic.phil" (arithSource "return 42;") of
    Left _ -> False
    Right runnable -> all (check (runnableSystemsArtifact runnable)) cases
  where
    check artifact (body, refusal) =
      let src = arithSource body
          expected = RunnableClosedUIntError refusal
      in case (compileRunnable "arithmetic.phil" src,
               verifyRunnableSourceProjection "arithmetic.phil" src artifact) of
          (Left producer,Left verifier) -> producer == expected && verifier == expected
          _ -> False
    cases =
      [ ("return (4294967295+1)-1;",
          site "s0:rLG" (range 7 10 38 50) (range 8 9 48 49)
            ClosedUIntAdd 4294967295 1 4294967296)
      , ("return (0-1)*0;",
          site "s0:rLG" (range 7 10 38 41) (range 8 9 39 40)
            ClosedUIntSubtract 0 1 (-1))
      , ("return 65536*65536-1;",
          site "s0:rL" (range 6 9 37 48) (range 7 8 42 43)
            ClosedUIntMultiply 65536 65536 4294967296)
      , ("let dead=4294967295+1; return 0;",
          site "s0:r" (range 8 11 39 51) (range 9 10 49 50)
            ClosedUIntAdd 4294967295 1 4294967296)
      , ("return 0+4294967296;",
          ClosedUIntLiteral "s0:rR" (range 8 9 39 49) "4294967296"
            (ClosedUIntLiteralOutOfRange 32 4294967296))
      ]
    range i j start end = UIntExtent i j start end start end
    site identity whole operator op left right result =
      ClosedUIntOperation identity whole operator op left right result (ClosedUIntResultOutOfRange 32 result)

closedExactOperatorFree :: Bool
closedExactOperatorFree = all check fixtures
  where
    check (body,sourceHash,sourceEnd,tokenCount,definitions,returnId,events) =
      let source = arithSource body
      in case compileRunnable "arithmetic.phil" source of
        Left _ -> False
        Right runnable ->
          let artifact = runnableSystemsArtifact runnable
              contract = systemsArtifactStageContract artifact
              expectedOps = [OpScalarLiteral (ValueId name) (ScalarUIntLiteral 32 value)
                            | (name,value) <- definitions]
              declaration = ("D",[whole "0" "0","1,2,10,15,10,15","3,4,24,28,24,28",
                                   whole "4" "28","absent"])
              whole first start =
                Text.intercalate "," [first,tokenCount,start,sourceEnd,start,sourceEnd]
              expectedRows = zipWith testRow [1..]
                (declaration : events ++ [("Z",["0","0","complete","0","0"])])
          in runnableSourceDigest runnable == Digest sourceHash
            && stageSourceArtifactDigest contract == Digest sourceHash
            && drop 1 (stageTraceRelation contract) == expectedRows
            && verifyRunnableSourceProjection "arithmetic.phil" source artifact == Right ()
            && case mainFunction artifact of
              Nothing -> False
              Just fn ->
                systemsFunctionValues fn == Map.fromList
                  [(ValueId name, SystemsValue (ValueId name) (TypedScalar (ScalarUInt 32)) Nothing)
                    | (name,_) <- definitions]
                  && case Map.lookup (systemsFunctionEntry fn) (systemsFunctionBlocks fn) of
                    Just block -> systemsBlockOps block == expectedOps
                      && systemsBlockTerminator block == TermReturnScalar (ValueId returnId)
                    Nothing -> False
    direct = "synthetic.return.value.0"
    x = "source.value.x"
    xEvents =
      [ ("I", ["s0:r","8,9,38,40,38,40","42","32","42"])
      , ("L", ["0","5,10,30,42,30,42","b0:6","6,7,34,36,34,36","x","s0:r","define",x,"","32","42"])
      ]
    -- Exact frozen R02 ASCII bytes, including spaces and the final LF.
    -- Digests and half-open Text/UTF-8 offsets are fixture constants.
    fixtures =
      [ ("return 42;","2b0e7506f56e8b80be333e1024b7d69e6601a3447e74aa05797d3dec6ba00f5a",
          "43","9",[(direct,42)],direct,
          [ ("I", ["s0:r","6,7,37,39,37,39","42","32","42"])
          , ("R", ["0","5,8,30,41,30,41","s0:r","define",direct,"32","42"])
          ])
      , ("let x = 42; return x;","d1ed8de2eaaf49ad925bdf2357c729ce41af513b1f8efa47d8130da7618cb652",
          "54","14",[(x,42)],x,xEvents ++
          [ ("N", ["s1:r","11,12,49,50,49,50","x","b0:6","s0:r",x,"32","42"])
          , ("R", ["1","10,13,42,52,42,52","s1:r","reference",x,"32","42"])
          ])
      , ("let x = 42; let y = (x); return y;",
          "98b4bacbf9e8380f362f4c5116555bfa356babce90b66a56d2b2e4cb850ea3f0",
          "67","21",[(x,42)],x,xEvents ++
          [ ("N", ["s1:rG","14,15,51,52,51,52","x","b0:6","s0:r",x,"32","42"])
          , ("G", ["s1:r","13,16,50,53,50,53","s1:rG","32","42"])
          , ("L", ["1","10,17,42,55,42,55","b1:11","11,12,46,48,46,48","y","s1:r","alias",x,"b0:6","32","42"])
          , ("N", ["s2:r","18,19,62,63,62,63","y","b1:11","s1:r",x,"32","42"])
          , ("R", ["2","17,20,55,65,55,65","s2:r","reference",x,"32","42"])
          ])
      , ("return (42);","bf10b48b85f9112220af4cd2bd6835e3c6915294d42494516baa28531ef3237a",
          "45","11",[(direct,42)],direct,
          [ ("I", ["s0:rG","7,8,38,40,38,40","42","32","42"])
          , ("G", ["s0:r","6,9,37,41,37,41","s0:rG","32","42"])
          , ("R", ["0","5,10,30,43,30,43","s0:r","define",direct,"32","42"])
          ])
      ]

-- Simulate divergence of the producer's completion serializer without
-- changing the Core result, source digest, program or stage identity.
closedCompletionDivergence :: Bool
closedCompletionDivergence =
  case compileRunnable "arithmetic.phil" source of
    Left _ -> False
    Right runnable ->
      let exact = runnableSystemsArtifact runnable
          contract = systemsArtifactStageContract exact
          (prefix,suffix) = splitAt 4 (stageTraceRelation contract)
          refuse fields =
            let changed = rebindStage (\s -> s {stageTraceRelation = prefix ++ [testRow 4 ("Z",fields)]}) exact
            in changed /= exact && verifyRunnableSourceProjection "arithmetic.phil" source changed ==
               Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
      in length prefix == 4 && suffix == [testRow 4 ("Z",["0","0","complete","0","0"])]
        && verifyRunnableSourceProjection "arithmetic.phil" source exact == Right ()
        && all refuse
          [ ["1","0","complete","0","0"], ["0","1","complete","0","0"]
          , ["0","0","incomplete","0","0"], ["0","0","complete","1","0"]
          , ["0","0","complete","0","1"], ["0","0","complete","0"]
          , ["0","0","complete","0","0","0"]
          ]
  where
    source = arithSource "return 42;"

closedAdversarialEvidence :: Bool
closedAdversarialEvidence = binary && alias && inventory
  where
    mutationFixture body produce =
      let source = arithSource body
      in case compileRunnable "arithmetic.phil" source of
        Left _ -> False
        Right runnable ->
          let exact = runnableSystemsArtifact runnable
              candidates = produce exact
              refuse candidate = candidate /= exact
                && verifyRunnableSourceProjection "arithmetic.phil" source candidate
                    == Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
          in not (null candidates)
            && verifyRunnableSourceProjection "arithmetic.phil" source exact == Right ()
            && all refuse candidates
    binary = mutationFixture "let a=7; let b=7; return (a+b)+(b+a);" $ \artifact ->
      [ -- The swapped names have equal mathematical values, distinct binders.
        modifyArtifactField 7 [(2,"a"),(3,"b0:6"),(4,"s0:r"),(5,"source.value.a")] $
          modifyArtifactField 6 [(2,"b"),(3,"b1:11"),(4,"s1:r"),(5,"source.value.b")] artifact
      , -- Same operator/result, but replay the first addition's exact site.
        rebindSite 8 12 artifact
      , modifyArtifactField 6 [(1,"17,18,57,58,57,58")] artifact
      , modifyArtifactField 8 [(6,"16")] artifact
      ]
    alias = mutationFixture "let a=7; let b=7; let c=(a); let d=c; let dead=2+2; return (d);" $ \artifact ->
      [ -- Replace a with the equal-valued b in the grouped alias, then make
        -- all dependent roots and the returned value agree with the mutation.
        reboundTarget $
          adjustEntryBlock (\b -> b {systemsBlockTerminator = TermReturnScalar (ValueId "source.value.b")}) $
          foldr (uncurry modifyArtifactField) artifact
            [(6,[(2,"b"),(3,"b1:11"),(4,"s1:r"),(5,"source.value.b")]),
             (8,[(7,"source.value.b"),(8,"b1:11")]),(9,[(5,"source.value.b")]),
             (10,[(7,"source.value.b")]),(15,[(5,"source.value.b")]),
             (17,[(4,"source.value.b")])]
      ]
    inventory = mutationFixture "return (2 + 3) * 4;" $ \artifact ->
      case mainFunction artifact of
        Nothing -> []
        Just fn ->
          let newId = ValueId "synthetic.intermediate.0"
              oldId = ValueId "synthetic.return.value.0"
              values = systemsFunctionValues fn
              withValues updated = replaceMainFunction (fn {systemsFunctionValues = updated}) artifact
          in [reboundTarget $
                adjustEntryBlock (\b -> b
                  {systemsBlockOps = OpScalarLiteral newId (ScalarUIntLiteral 32 5) : systemsBlockOps b}) $
                withValues (Map.insert newId (SystemsValue newId (TypedScalar (ScalarUInt 32)) Nothing) values)
             , reboundTarget $ withValues (Map.adjust
                 (\v -> v {systemsStorageIdentity = Just "invented-storage"}) oldId values)
             , reboundTarget $ adjustEntryBlock
                 (\b -> b {systemsBlockOps = [OpScalarLiteral oldId (ScalarUIntLiteral 16 20)]}) $
                 withValues (Map.adjust (\v -> v {systemsValueRole = TypedScalar (ScalarUInt 16)}) oldId values)
             ]
    reboundTarget artifact = rebindStage (\s -> s
      {stageTargetArtifactDigest = systemsProgramDigest (systemsArtifactProgram artifact)}) artifact
    modifyArtifactField :: Int -> [(Int,Text)] -> SystemsArtifact -> SystemsArtifact
    modifyArtifactField index pairs = alterEvidence index $ \row ->
      Text.intercalate ":" [case lookup (i-3) pairs of
          Nothing -> token
          Just content -> testField content
        | (i,token) <- zip [0..] (Text.splitOn ":" row)]
    rebindSite :: Int -> Int -> SystemsArtifact -> SystemsArtifact
    rebindSite from to artifact =
      case drop from (stageTraceRelation (systemsArtifactStageContract artifact)) of
        original:_ -> alterEvidence to (\row -> Text.intercalate ":"
          (take 13 (Text.splitOn ":" row) ++ drop 13 (Text.splitOn ":" original))) artifact
        [] -> artifact
    alterEvidence :: Int -> (Text -> Text) -> SystemsArtifact -> SystemsArtifact
    alterEvidence index f = rebindStage (\s -> s
      { stageTraceRelation = zipWith (\i row -> if i == index then f row else row)
                                     [0..] (stageTraceRelation s) })

closedLegacyAdjacency :: Bool
closedLegacyAdjacency = bothEntriesAdmit legacyStageId 42
  (arithSource "let answer = 42return answer")

closedUTF8Binder :: Bool
closedUTF8Binder = case compileRunnable "arithmetic.phil" source of
  Left _ -> False
  Right runnable ->
    let artifact = runnableSystemsArtifact runnable
        trace = stageTraceRelation (systemsArtifactStageContract artifact)
        declaration = testRow 3 ("L",["0","5,10,30,45,30,47","b0:6","6,7,34,35,34,36",
          "λ","s0:r","define","source.value._u955_","","32","41"])
        use = testRow 4 ("N",["s1:rL","11,12,52,53,54,56","λ","b0:6","s0:r","source.value._u955_","32","41"])
    in declaration `elem` trace && use `elem` trace && arithResult 42 runnable
      && verifyRunnableSourceProjection "arithmetic.phil" source artifact == Right ()
  where
    source = arithSource "let λ=41; // é\nreturn λ+1;"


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

n1bOrderedAndRefusals :: Bool
n1bOrderedAndRefusals =
  case compileN1BForTarget linux file source of
    Right checked ->
      let llvm = n1bLLVMText checked
          N1BRaw tag graph ir bytes commitments = n1bRaw checked
          refuses raw candidate = case verifyN1BRaw linux file candidate raw of
            Left _ -> True
            Right _ -> False
          rejects candidate = case compileN1BForTarget linux file candidate of
            Left _ -> True
            Right _ -> False
          tampered = Text.replace "sub i32" "sub nuw i32" bytes
          rebound = take 3 commitments ++ [digestText ("phil/n1b/v1/text:" <> tampered)]
          legacyOK = case compileRunnable file bindingSource of
            Right _ -> True
            Left _ -> False
          oldCanonicalOK = case compileRunnable file (arithSource "return 42;") of
            Right _ -> True
            Left _ -> False
      in expectedHeader ++ exactBody == Text.lines llvm
        && verifyN1BRaw linux file source (n1bRaw checked) == Right checked
        && refuses (N1BRaw tag graph ir tampered rebound) source
        && refuses (N1BRaw tag graph ir bytes (drop 1 commitments)) source
        && refuses (N1BRaw "surface-to-systems/runnable-main/closed-u32-arithmetic/v1" graph ir bytes commitments) source
        && refuses (N1BRaw "surface-to-systems/runnable-main/v3" graph ir bytes commitments) source
        && (case verifyN1BRaw CompilerTargetAArch64AppleDarwin file source (n1bRaw checked) of
              Left _ -> True
              Right _ -> False)
        && refuses (n1bRaw checked) (arithSource "let x=7-3; let y=x; return (x+x)*3;")
        && all (rejects . arithSource) ["return 42;", "return 4294967295+1;", "return 7/3;", "return 0-1;"]
        && rejects bindingSource && legacyOK && oldCanonicalOK
    Left _ -> False
  where
    linux = CompilerTargetX86_64UnknownLinuxGNU
    file = "n1b.phil"
    source = arithSource "let x=7-3; let y=x; return (y+x)*3;"
    expectedHeader =
      [ "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128\""
      , "target triple = \"x86_64-unknown-linux-gnu\""
      ]
    exactBody =
      [ "define i32 @main() {"
      , "entry:"
      , "  %n1b0 = add i32 0, 7"
      , "  %n1b1 = add i32 0, 3"
      , "  %n1b2 = sub i32 %n1b0, %n1b1"
      , "  %n1b3 = add i32 %n1b2, %n1b2"
      , "  %n1b4 = add i32 0, 3"
      , "  %n1b5 = mul i32 %n1b3, %n1b4"
      , "  ret i32 %n1b5"
      , "}"
      ]

-- Keep source and the other layers at the original subject's bytes. Both
-- replacements are independently compiled legal artifacts; only the selected
-- layer and its digest change, not the source digest or textual output.
n1bIndependentLayerRefusals :: Bool
n1bIndependentLayerRefusals =
  graphOnly && moduleOnly
  where
    linux = CompilerTargetX86_64UnknownLinuxGNU
    file = "n1b-layers.phil"
    refuses original raw = case verifyN1BRaw linux file original raw of
      Left _ -> True
      Right _ -> False
    accepts original checked =
      verifyN1BRaw linux file original (n1bRaw checked) == Right checked
    graphSubject = arithSource "let a=7; let b=7; return a-3;"
    graphVariant = arithSource "let a=7; let b=7; return b-3;"
    moduleSubject = arithSource "let a=9-5; let b=6-2; return a-b;"
    moduleVariant = arithSource "let a=9-5; let b=6-2; return b-a;"
    graphOnly = case
      (compileN1BForTarget linux file graphSubject, compileN1BForTarget linux file graphVariant) of
      (Right original,Right alternate) -> case (n1bRaw original,n1bRaw alternate) of
        (N1BRaw tag graph llvm text [sourceDigest,graphDigest,moduleDigest,textDigest],
         N1BRaw _ otherGraph _ _ [_,otherGraphDigest,_,_]) ->
          let rebound = digestText ("phil/n1b/v1/graph:" <> Text.pack (show otherGraph))
          in accepts graphSubject original && accepts graphVariant alternate
            && graph /= otherGraph && rebound /= graphDigest && rebound == otherGraphDigest
            && refuses graphSubject
                 (N1BRaw tag otherGraph llvm text [sourceDigest,rebound,moduleDigest,textDigest])
        _ -> False
      _ -> False
    -- Equal intermediate values make both subtraction orders representable,
    -- but the distinct computed registers must not be interchanged.
    moduleOnly = case
      (compileN1BForTarget linux file moduleSubject, compileN1BForTarget linux file moduleVariant) of
      (Right original,Right alternate) -> case (n1bRaw original,n1bRaw alternate) of
        (N1BRaw tag graph llvm text [sourceDigest,graphDigest,moduleDigest,textDigest],
         N1BRaw _ _ otherLLVM _ [_,_,otherModuleDigest,_]) ->
          let rebound = digestText ("phil/n1b/v1/module:" <> Text.pack (show otherLLVM))
          in accepts moduleSubject original && accepts moduleVariant alternate
            && llvm /= otherLLVM && rebound /= moduleDigest && rebound == otherModuleDigest
            && refuses moduleSubject
                 (N1BRaw tag graph otherLLVM text [sourceDigest,graphDigest,rebound,textDigest])
        _ -> False
      _ -> False

n1bIntermediateRangeRefusals :: Bool
n1bIntermediateRangeRefusals =
  rejects "let ignored=4294967295+1; return 0+0;"
    && rejects "return (4294967295+1)-1;"
  where
    rejects body = case compileN1BForTarget CompilerTargetX86_64UnknownLinuxGNU
      "n1b-intermediate.phil" (arithSource body) of
        Left (RunnableClosedUIntError
          (ClosedUIntOperation _ _ _ ClosedUIntAdd 4294967295 1 4294967296
            (ClosedUIntResultOutOfRange 32 4294967296))) -> True
        _ -> False

-- The maximum is reached by a real multiplication, not by literal folding.
-- The independently declared equal value must retain its own register, while
-- the grouped alias must reuse the computed register. The final subtraction
-- is noncommutative with unequal operands; swapping it would underflow.
n1bFullWidthOrdered :: Bool
n1bFullWidthOrdered = all admits supportedCompilerTargets
  where
    file = "n1b-full-width.phil"
    source = arithSource
      "let top=65535*65537; let equal=4294967295; let alias=(top); let diff=equal-alias; return (alias-1)+diff;"
    admits target = case compileN1BForTarget target file source of
      Right checked ->
        drop 2 (Text.lines (n1bLLVMText checked)) == expectedBody
          && verifyN1BRaw target file source (n1bRaw checked) == Right checked
          && bothEntriesAdmit closedStageId 4294967294 source
      Left _ -> False
    expectedBody =
      [ "define i32 @main() {"
      , "entry:"
      , "  %n1b0 = add i32 0, 65535"
      , "  %n1b1 = add i32 0, 65537"
      , "  %n1b2 = mul i32 %n1b0, %n1b1"
      , "  %n1b3 = add i32 0, 4294967295"
      , "  %n1b4 = sub i32 %n1b3, %n1b2"
      , "  %n1b5 = add i32 0, 1"
      , "  %n1b6 = sub i32 %n1b2, %n1b5"
      , "  %n1b7 = add i32 %n1b6, %n1b4"
      , "  ret i32 %n1b7"
      , "}"
      ]

-- Use a real, accepted carrier as the verifier input. The invalid source
-- must fail at its first out-of-range operation, not merely at the later
-- carrier equality check. These cover the two operators absent from the
-- existing intermediate-overflow SSA test.
n1bRangeVerifierRefusals :: Bool
n1bRangeVerifierRefusals = all checkTarget supportedCompilerTargets
  where
    file = "n1b-range-verifier.phil"
    checkTarget target =
      case compileN1BForTarget target file (arithSource "return 0+0;") of
        Right checked -> all (rejects target (n1bRaw checked))
          [ ("let a=65536; let b=65536; let dead=a*b; return 0+0;",
              ClosedUIntMultiply, 65536, 65536, 4294967296)
          , ("let a=1; let b=0; return (b-a)*0;",
              ClosedUIntSubtract, 0, 1, -1)
          ]
        Left _ -> False
    rejects target raw (body, operator, lhs, rhs, result) =
      let source = arithSource body
      in case (compileN1BForTarget target file source, verifyN1BRaw target file source raw) of
        (Left producerError@(RunnableClosedUIntError
          (ClosedUIntOperation _ _ _ actualOp actualLhs actualRhs actualResult
            (ClosedUIntResultOutOfRange 32 refused))), Left verifierError) ->
            producerError == verifierError
              && (actualOp, actualLhs, actualRhs, actualResult, refused)
                   == (operator, lhs, rhs, result, result)
        _ -> False

-- A binary operation in an unused binding still belongs to the source graph.
-- The return refers to the second of two equal constants through a grouped
-- alias: neither dead-code elimination nor value-based register reuse is the
-- closed SSA contract.
n1bUnusedBinaryReturnAlias :: Bool
n1bUnusedBinaryReturnAlias = all check supportedCompilerTargets
  where
    file = "n1b-unused-binary.phil"
    source = arithSource
      "let a=4294967295; let b=4294967295; let alias=(b); let unused=(a-b)*1; return (alias);"
    check target = case compileN1BForTarget target file source of
      Right checked ->
        drop 2 (Text.lines (n1bLLVMText checked)) ==
          [ "define i32 @main() {", "entry:"
          , "  %n1b0 = add i32 0, 4294967295"
          , "  %n1b1 = add i32 0, 4294967295"
          , "  %n1b2 = sub i32 %n1b0, %n1b1"
          , "  %n1b3 = add i32 0, 1"
          , "  %n1b4 = mul i32 %n1b2, %n1b3"
          , "  ret i32 %n1b1", "}"
          ]
        && verifyN1BRaw target file source (n1bRaw checked) == Right checked
        && bothEntriesAdmit closedStageId 4294967295 source
      Left _ -> False

-- Only trailing trivia on the closing brace changes. No retained graph
-- occurrence or emitted instruction changes, so refusal of the replay must
-- depend on the exact source commitment, independently of the other layers.
n1bSourceOnlyReplayRefuses :: Bool
n1bSourceOnlyReplayRefuses = all check supportedCompilerTargets
  where
    file = "n1b-source-replay.phil"
    originalSource = arithSource "let a=8; return a-3;" <> "// alpha\n"
    alternateSource = arithSource "let a=8; return a-3;" <> "// bravo\n"
    check target = case
      (compileN1BForTarget target file originalSource, compileN1BForTarget target file alternateSource) of
      (Right original,Right alternate) -> case (n1bRaw original,n1bRaw alternate) of
        (N1BRaw tag graph llvm bytes [sourceDigest,graphDigest,moduleDigest,textDigest],
         N1BRaw otherTag otherGraph otherLLVM otherBytes
           [otherSourceDigest,otherGraphDigest,otherModuleDigest,otherTextDigest]) ->
          tag == otherTag && graph == otherGraph && llvm == otherLLVM && bytes == otherBytes
            && graphDigest == otherGraphDigest && moduleDigest == otherModuleDigest
            && textDigest == otherTextDigest && sourceDigest /= otherSourceDigest
            && sourceDigest == digestText ("phil/n1b/v1/source:" <> originalSource)
            && otherSourceDigest == digestText ("phil/n1b/v1/source:" <> alternateSource)
            && verifyN1BRaw target file originalSource (n1bRaw original) == Right original
            && verifyN1BRaw target file alternateSource (n1bRaw alternate) == Right alternate
            && refuses (verifyN1BRaw target file alternateSource (n1bRaw original))
            && refuses (verifyN1BRaw target file originalSource (n1bRaw alternate))
        _ -> False
      _ -> False
    refuses = (== Left (RunnableClosedUIntError
      (ClosedUIntShape "closed U32 SSA evidence differs from exact original source")))

-- Both sides of the first case fail independently; left is evaluated first.
-- The second case requires traversal of the right child after a legal left
-- child. The third pins statement order even though the first let is unused.
-- Hand-calculated half-open token and byte/Text intervals are ASCII fixtures.
n1bFirstArithmeticRefusal :: Bool
n1bFirstArithmeticRefusal = all check supportedCompilerTargets
  where
    file = "n1b-first-refusal.phil"
    check target = case compileN1BForTarget target file (arithSource "return 0+0;") of
      Right carrier -> all (refuses target (n1bRaw carrier)) cases
      Left _ -> False
    refuses target raw (body, refusal) =
      let source = arithSource body
          expected = Left (RunnableClosedUIntError refusal)
      in compileN1BForTarget target file source == expected
        && verifyN1BRaw target file source raw == expected
    range i j start end = UIntExtent i j start end start end
    site identity whole operator op lhs rhs result =
      ClosedUIntOperation identity whole operator op lhs rhs result (ClosedUIntResultOutOfRange 32 result)
    cases =
      [ ("return (65536*65536)+(0-1);",
          site "s0:rLG" (range 7 10 38 49) (range 8 9 43 44)
            ClosedUIntMultiply 65536 65536 4294967296)
      , ("return (0+0)+(65536*65536);",
          site "s0:rRG" (range 13 16 44 55) (range 14 15 49 50)
            ClosedUIntMultiply 65536 65536 4294967296)
      , ("let dead=0-1; return 65536*65536;",
          site "s0:r" (range 8 11 39 42) (range 9 10 40 41)
            ClosedUIntSubtract 0 1 (-1))
      ]


-- Commutativity is not permission to normalize operand identities. Both
-- variants independently compile and agree in value, but swapping two
-- grouped aliases of distinct equal-valued bindings changes each of the
-- product and sum operand orders. Even replacing all three downstream
-- layers and their valid digests must not attest the original source.
n1bCommutativeOperandReplay :: Bool
n1bCommutativeOperandReplay = all check supportedCompilerTargets
  where
    file = "n1b-commutative-replay.phil"
    prefix = "let a=65535; let b=65535; let x=(a); let y=(b); "
    originalSource = arithSource (prefix <> "return (x*y)+(y-x);")
    alternateSource = arithSource (prefix <> "return (y*x)+(y-x);")
    originalSumSource = arithSource (prefix <> "return (y-x)+(x*y);")
    check target =
      case compileN1BForTarget target file originalSource of
        Right original ->
          let body = drop 2 (Text.lines (n1bLLVMText original))
          in body ==
              [ "define i32 @main() {", "entry:"
              , "  %n1b0 = add i32 0, 65535"
              , "  %n1b1 = add i32 0, 65535"
              , "  %n1b2 = mul i32 %n1b0, %n1b1"
              , "  %n1b3 = sub i32 %n1b1, %n1b0"
              , "  %n1b4 = add i32 %n1b2, %n1b3"
              , "  ret i32 %n1b4", "}"
              ]
            && bothEntriesAdmit closedStageId 4294836225 originalSource
            && verifyN1BRaw target file originalSource (n1bRaw original) == Right original
            && all (replay target original) [alternateSource,originalSumSource]
        Left _ -> False
    replay target original candidate =
      case compileN1BForTarget target file candidate of
        Right alternate -> case (n1bRaw original,n1bRaw alternate) of
          (N1BRaw tag graph llvm bytes [sourceDigest,_,_,_],
           N1BRaw otherTag otherGraph otherLLVM otherBytes
             [otherSourceDigest,graphDigest,moduleDigest,textDigest]) ->
            let rebound = N1BRaw tag otherGraph otherLLVM otherBytes
                  [sourceDigest,graphDigest,moduleDigest,textDigest]
            in tag == otherTag && sourceDigest /= otherSourceDigest
              && graph /= otherGraph && llvm /= otherLLVM && bytes /= otherBytes
              && bothEntriesAdmit closedStageId 4294836225 candidate
              && verifyN1BRaw target file candidate (n1bRaw alternate) == Right alternate
              && verifyN1BRaw target file originalSource rebound ==
                   Left (RunnableClosedUIntError
                     (ClosedUIntShape "closed U32 SSA evidence differs from exact original source"))
          _ -> False
        Left _ -> False

-- An out-of-range literal is not an arithmetic operation failure; do not
-- truncate it or proceed into the independently invalid right child. The
-- non-ASCII comment moves the byte coordinate but not the Text coordinate.
n1bLiteralBeforeOperation :: Bool
n1bLiteralBeforeOperation = all check supportedCompilerTargets
  where
    file = "n1b-literal-before-operation.phil"
    source = arithSource "// é\nreturn 4294967296+(0-1);"
    expected = Left (RunnableClosedUIntError
      (ClosedUIntLiteral "s0:rL" (UIntExtent 6 7 42 52 43 53)
        "4294967296" (ClosedUIntLiteralOutOfRange 32 4294967296)))
    check target =
      case compileN1BForTarget target file (arithSource "return 4294967295*0;") of
        Right carrier -> compileN1BForTarget target file source == expected
          && verifyN1BRaw target file source (n1bRaw carrier) == expected
        Left _ -> False

-- Precedence and associativity determine which intermediate values must
-- be representable, even for mathematically equivalent product groupings.
-- Pin the accepted SSA operands and the exact operation refusal for a
-- contrasting grouping of each case.
n1bGroupingRangeBoundaries :: Bool
n1bGroupingRangeBoundaries = all check supportedCompilerTargets
  where
    file = "n1b-grouping-range.phil"
    check target = all (exercise target) fixtures
    exercise target (accepted, value, rows, rejected, refusal) =
      let good = arithSource accepted
          bad = arithSource rejected
          expected = RunnableClosedUIntError refusal
      in case (compileN1BForTarget target file good,
               compileRunnableForTarget target file good) of
        (Right checked, Right runnable) ->
          drop 2 (Text.lines (n1bLLVMText checked)) ==
            (["define i32 @main() {", "entry:"] ++ rows ++ ["  ret i32 %n1b4", "}"])
          && verifyN1BRaw target file good (n1bRaw checked) == Right checked
          && runnableResult runnable == RunnableScalar (ScalarUInt 32)
          && stageContractId (systemsArtifactStageContract (runnableSystemsArtifact runnable)) == closedStageId
          && arithResult value runnable
          && verifyRunnableSourceProjection file good (runnableSystemsArtifact runnable) == Right ()
          && compileN1BForTarget target file bad == Left expected
          && verifyN1BRaw target file bad (n1bRaw checked) == Left expected
          && compileRunnableForTarget target file bad == Left expected
          && verifyRunnableSourceProjection file bad (runnableSystemsArtifact runnable) == Left expected
        _ -> False
    range i j start end = UIntExtent i j start end start end
    fails identity whole operator op lhs rhs result =
      ClosedUIntOperation identity whole operator op lhs rhs result (ClosedUIntResultOutOfRange 32 result)
    fixtures =
      [ ("return 4294967295-4294967295+1;", 1,
          [ "  %n1b0 = add i32 0, 4294967295"
          , "  %n1b1 = add i32 0, 4294967295"
          , "  %n1b2 = sub i32 %n1b0, %n1b1"
          , "  %n1b3 = add i32 0, 1"
          , "  %n1b4 = add i32 %n1b2, %n1b3"
          ],
          "return 4294967295-(4294967295+1);",
          fails "s0:rRG" (range 9 12 49 61) (range 10 11 59 60)
            ClosedUIntAdd 4294967295 1 4294967296)
      , ("return 4294967295-65535*65537;", 0,
          [ "  %n1b0 = add i32 0, 4294967295"
          , "  %n1b1 = add i32 0, 65535"
          , "  %n1b2 = add i32 0, 65537"
          , "  %n1b3 = mul i32 %n1b1, %n1b2"
          , "  %n1b4 = sub i32 %n1b0, %n1b3"
          ],
          "return (4294967295-65535)*65537;",
          fails "s0:r" (range 6 13 37 61) (range 11 12 55 56)
            ClosedUIntMultiply 4294901760 65537 281474976645120)
      , ("return 65536*(65536*0);", 0,
          [ "  %n1b0 = add i32 0, 65536"
          , "  %n1b1 = add i32 0, 65536"
          , "  %n1b2 = add i32 0, 0"
          , "  %n1b3 = mul i32 %n1b1, %n1b2"
          , "  %n1b4 = mul i32 %n1b0, %n1b3"
          ],
          "return 65536*65536*0;",
          fails "s0:rL" (range 6 9 37 48) (range 7 8 42 43)
            ClosedUIntMultiply 65536 65536 4294967296)
      ]

-- maxBound squared exceeds signed 64-bit range. Neither a narrowed host
-- multiplication nor the enclosing multiplication by zero may turn this
-- into success. The legal counterpart uses the same distinct max-valued
-- bindings, and their subtraction must preserve both register identities.
n1bFullWidthProductRefusal :: Bool
n1bFullWidthProductRefusal = all check supportedCompilerTargets
  where
    file = "n1b-max-product.phil"
    prefix = "let a=4294967295; let b=4294967295; return (a // é\n "
    good = arithSource (prefix <> "- b)*0;")
    bad = arithSource (prefix <> "* b)*0;")
    expected = RunnableClosedUIntError
      (ClosedUIntOperation "s2:rLG" (UIntExtent 17 20 74 85 74 86)
        (UIntExtent 18 19 82 84 83 85) ClosedUIntMultiply
        4294967295 4294967295 18446744065119617025
        (ClosedUIntResultOutOfRange 32 18446744065119617025))
    check target =
      case (compileN1BForTarget target file good,
            compileRunnableForTarget target file good) of
        (Right checked,Right runnable) ->
          drop 2 (Text.lines (n1bLLVMText checked)) ==
            [ "define i32 @main() {", "entry:"
            , "  %n1b0 = add i32 0, 4294967295"
            , "  %n1b1 = add i32 0, 4294967295"
            , "  %n1b2 = sub i32 %n1b0, %n1b1"
            , "  %n1b3 = add i32 0, 0"
            , "  %n1b4 = mul i32 %n1b2, %n1b3"
            , "  ret i32 %n1b4", "}"
            ]
          && verifyN1BRaw target file good (n1bRaw checked) == Right checked
          && arithResult 0 runnable
          && verifyRunnableSourceProjection file good (runnableSystemsArtifact runnable) == Right ()
          && compileN1BForTarget target file bad == Left expected
          && verifyN1BRaw target file bad (n1bRaw checked) == Left expected
          && compileRunnableForTarget target file bad == Left expected
          && verifyRunnableSourceProjection file bad (runnableSystemsArtifact runnable) == Left expected
        _ -> False

-- Equal Text lengths and identical token spellings, values, SSA register
-- order and LLVM bytes do not imply equal source graph extents. Change
-- only a comment's UTF-8 width within the nested subtraction, then replay
-- each independently checked graph under the other's source commitment.
n1bUTF8GraphReplay :: Bool
n1bUTF8GraphReplay = all check supportedCompilerTargets
  where
    file = "n1b-utf8-graph.phil"
    fixture comment = arithSource
      ("let a=4294967295; let b=4294967295; return (a // " <> comment <> "\n - b)*a;")
    ascii = fixture "e"
    unicode = fixture "é"
    check target =
      case (compileN1BForTarget target file ascii, compileN1BForTarget target file unicode) of
        (Right first,Right second) -> case (n1bRaw first,n1bRaw second) of
          (N1BRaw tag graph llvm bytes [src,graphDigest,moduleDigest,textDigest],
           N1BRaw otherTag otherGraph otherLLVM otherBytes
             [otherSrc,otherGraphDigest,otherModuleDigest,otherTextDigest]) ->
            Text.length ascii == Text.length unicode
            && tag == otherTag && src /= otherSrc
            && graph /= otherGraph && graphDigest /= otherGraphDigest
            && llvm == otherLLVM && bytes == otherBytes
            && moduleDigest == otherModuleDigest && textDigest == otherTextDigest
            && bothEntriesAdmit closedStageId 0 ascii
            && bothEntriesAdmit closedStageId 0 unicode
            && verifyN1BRaw target file ascii (n1bRaw first) == Right first
            && verifyN1BRaw target file unicode (n1bRaw second) == Right second
            && verifyN1BRaw target file ascii
                 (N1BRaw tag otherGraph llvm bytes [src,otherGraphDigest,moduleDigest,textDigest])
                 == refusal
            && verifyN1BRaw target file unicode
                 (N1BRaw tag graph otherLLVM otherBytes [otherSrc,graphDigest,otherModuleDigest,otherTextDigest])
                 == refusal
          _ -> False
        _ -> False
    refusal = Left (RunnableClosedUIntError
      (ClosedUIntShape "closed U32 SSA evidence differs from exact original source"))

-- Both a and b reference the same computed root, not merely equal integer
-- values in distinct registers. Rebinding c to the other alias is invisible
-- in the LLVM module and text, yet changes its immediate lexical lineage.
n1bImmediateAliasReplay :: Bool
n1bImmediateAliasReplay = all check supportedCompilerTargets
  where
    file = "n1b-immediate-alias.phil"
    fixture alias = arithSource
      ("let root=65535*65537; let a=(root); let b=root; let c=(" <> alias <> "); return c-0;")
    first = fixture "a"
    second = fixture "b"
    check target =
      case (compileN1BForTarget target file first, compileN1BForTarget target file second,
            compileRunnableForTarget target file first, compileRunnableForTarget target file second) of
        (Right original,Right alternate,Right firstRunnable,Right secondRunnable) ->
          case (n1bRaw original,n1bRaw alternate) of
            (N1BRaw tag graph llvm bytes [src,graphDigest,moduleDigest,textDigest],
             N1BRaw otherTag otherGraph otherLLVM otherBytes
               [otherSrc,otherGraphDigest,otherModuleDigest,otherTextDigest]) ->
                let firstArtifact = runnableSystemsArtifact firstRunnable
                    secondArtifact = runnableSystemsArtifact secondRunnable
                in tag == otherTag && src /= otherSrc
                  && graph /= otherGraph && graphDigest /= otherGraphDigest
                  && llvm == otherLLVM && bytes == otherBytes
                  && moduleDigest == otherModuleDigest && textDigest == otherTextDigest
                  && drop 2 (Text.lines bytes) ==
                    [ "define i32 @main() {", "entry:"
                    , "  %n1b0 = add i32 0, 65535"
                    , "  %n1b1 = add i32 0, 65537"
                    , "  %n1b2 = mul i32 %n1b0, %n1b1"
                    , "  %n1b3 = add i32 0, 0"
                    , "  %n1b4 = sub i32 %n1b2, %n1b3"
                    , "  ret i32 %n1b4", "}"
                    ]
                  && verifyN1BRaw target file first (n1bRaw original) == Right original
                  && verifyN1BRaw target file second (n1bRaw alternate) == Right alternate
                  && verifyN1BRaw target file first
                       (N1BRaw tag otherGraph llvm bytes [src,otherGraphDigest,moduleDigest,textDigest])
                       == refusal
                  && verifyN1BRaw target file second
                       (N1BRaw tag graph otherLLVM otherBytes [otherSrc,graphDigest,otherModuleDigest,otherTextDigest])
                       == refusal
                  && arithResult 4294967295 firstRunnable && arithResult 4294967295 secondRunnable
                  && systemsArtifactProgram firstArtifact == systemsArtifactProgram secondArtifact
                  && verifyRunnableSourceProjection file first firstArtifact == Right ()
                  && verifyRunnableSourceProjection file second secondArtifact == Right ()
                  && verifyRunnableSourceProjection file first secondArtifact ==
                       Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
            _ -> False
        _ -> False
    refusal = Left (RunnableClosedUIntError
      (ClosedUIntShape "closed U32 SSA evidence differs from exact original source"))

-- A legal carrier never permits a duplicate binder, or resolution of a
-- later binder by value. Pin the source-derived refusal before a competing
-- invalid arithmetic operation, in the producer and independent verifier
-- of each route. In the duplicate case, even the duplicate RHS is invalid.
n1bBindingOrderRefusals :: Bool
n1bBindingOrderRefusals = all check supportedCompilerTargets
  where
    file = "n1b-binding-order.phil"
    good = arithSource "let a=4294967295; let b=(a); return b-a;"
    check target =
      case (compileN1BForTarget target file good,compileRunnableForTarget target file good) of
        (Right checked,Right runnable) ->
          verifyN1BRaw target file good (n1bRaw checked) == Right checked
          && arithResult 0 runnable
          && all (refuses target (n1bRaw checked) (runnableSystemsArtifact runnable)) fixtures
        _ -> False
    refuses target raw artifact (body, refusal) =
      let source = arithSource body
          expected = RunnableClosedUIntError refusal
      in compileN1BForTarget target file source == Left expected
        && verifyN1BRaw target file source raw == Left expected
        && compileRunnableForTarget target file source == Left expected
        && verifyRunnableSourceProjection file source artifact == Left expected
    fixtures =
      [ ("let a=4294967295; let a=4294967295+1; return 0+0;",
          ClosedUIntDuplicate "a")
      , ("let a=(b); let b=4294967295; return b+1;",
          ClosedUIntUnbound "s0:rG" "b")
      , ("let a=4294967295; return (b)+(a+1);",
          ClosedUIntUnbound "s1:rLG" "b")
      ]

-- Distinct computations reach the same high-bit U32 value. Swapping the
-- operands is invisible to the scalar Systems program and mathematical
-- result, but not to the ordered projection trace or the SSA registers.
-- Change only the independently expected name-use rows, leaving the
-- original source commitment, obligation event and program intact.
closedComputedOperandOrder :: Bool
closedComputedOperandOrder = all check supportedCompilerTargets
  where
    file = "closed-computed-order.phil"
    prefix = "let a=2147483647+1; let b=1073741824*2; return "
    first = arithSource (prefix <> "b-a;")
    second = arithSource (prefix <> "a-b;")
    a = "source.value.a"
    b = "source.value.b"
    use index identity extent name binder rhs root =
      testRow index ("N",[identity,extent,name,binder,rhs,root,"32","2147483648"])
    leftA = use 10 "s2:rL" "20,21,77,78,77,78" "a" "b0:6" "s0:r" a
    leftB = use 10 "s2:rL" "20,21,77,78,77,78" "b" "b1:13" "s1:r" b
    rightA = use 11 "s2:rR" "22,23,79,80,79,80" "a" "b0:6" "s0:r" a
    rightB = use 11 "s2:rR" "22,23,79,80,79,80" "b" "b1:13" "s1:r" b
    digest = "ce100cf2d3b91d8771829039aabc8de35a29be6c34cb0c440175a4d84b61931e"
    binary = testRow 12 ("B",
      ["s2:r","20,23,77,80,77,80","21,22,78,79,78,79","sub"
      ,"s2:rL","s2:rR","32","2147483648","2147483648","0"
      ,"n1a:" <> digest <> ":s2:r","component.main/s2:r/21,22,78,79,78,79"
      ,"n1a:" <> digest <> ":component.main","before-scalar-projection:s2:r","established"])
    expectedSSA lhs rhs =
      [ "define i32 @main() {", "entry:"
      , "  %n1b0 = add i32 0, 2147483647"
      , "  %n1b1 = add i32 0, 1"
      , "  %n1b2 = add i32 %n1b0, %n1b1"
      , "  %n1b3 = add i32 0, 1073741824"
      , "  %n1b4 = add i32 0, 2"
      , "  %n1b5 = mul i32 %n1b3, %n1b4"
      , "  %n1b6 = sub i32 " <> lhs <> ", " <> rhs
      , "  ret i32 %n1b6", "}"
      ]
    check target = case (compileRunnableForTarget target file first,
                          compileRunnableForTarget target file second,
                          compileN1BForTarget target file first,
                          compileN1BForTarget target file second) of
      (Right one,Right two,Right oneSSA,Right twoSSA) ->
        let original = runnableSystemsArtifact one
            alternate = runnableSystemsArtifact two
            rows artifact = stageTraceRelation (systemsArtifactStageContract artifact)
            mutated l r = rebindStage (\stage -> stage
              {stageTraceRelation = take 10 (stageTraceRelation stage) ++ [l,r]
                ++ drop 12 (stageTraceRelation stage)}) original
            refusal = Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
        in runnableSourceDigest one == Digest digest
          && systemsArtifactProgram original == systemsArtifactProgram alternate
          && arithResult 0 one && arithResult 0 two
          && take 3 (drop 10 (rows original)) == [leftB,rightA,binary]
          && take 2 (drop 10 (rows alternate)) == [leftA,rightB]
          && verifyRunnableSourceProjection file first original == Right ()
          && verifyRunnableSourceProjection file second alternate == Right ()
          && all (\bad -> verifyRunnableSourceProjection file first bad == refusal)
            [mutated leftA rightA,mutated leftB rightB,mutated leftA rightB]
          && drop 2 (Text.lines (n1bLLVMText oneSSA)) == expectedSSA "%n1b5" "%n1b2"
          && drop 2 (Text.lines (n1bLLVMText twoSSA)) == expectedSSA "%n1b2" "%n1b5"
          && verifyN1BRaw target file first (n1bRaw oneSSA) == Right oneSSA
          && verifyN1BRaw target file second (n1bRaw twoSSA) == Right twoSSA
      _ -> False

-- A Unicode source identifier and a literal imitation of its escape must
-- remain different roots through the ordinary LLVM sanitizer. Returning
-- either same-valued alias must select its own root in both compiler routes.
closedEscapedBinderIdentity :: Bool
closedEscapedBinderIdentity = all check supportedCompilerTargets
  where
    file = "closed-escaped-binder.phil"
    fixture alias = arithSource
      ("let λ=65535*65537; let _u955_=4294967295; let a=(λ); let b=(_u955_); return "
        <> alias <> ";")
    first = fixture "a"
    second = fixture "b"
    unicodeRoot = ValueId "source.value._u955_"
    literalRoot = ValueId "source.value.__u955__"
    expectedOps = [OpScalarLiteral unicodeRoot (ScalarUIntLiteral 32 4294967295),
                   OpScalarLiteral literalRoot (ScalarUIntLiteral 32 4294967295)]
    ordinaryBody name =
      [ "define i32 @main() {", "block_entry:"
      , "  %source_value__u955_ = add i32 0, 4294967295"
      , "  %source_value___u955__ = add i32 0, 4294967295"
      , "  ret i32 " <> name, "}"
      ]
    ssaBody name =
      [ "define i32 @main() {", "entry:"
      , "  %n1b0 = add i32 0, 65535"
      , "  %n1b1 = add i32 0, 65537"
      , "  %n1b2 = mul i32 %n1b0, %n1b1"
      , "  %n1b3 = add i32 0, 4294967295"
      , "  ret i32 " <> name, "}"
      ]
    exactOrdinary source root name runnable =
      let artifact = runnableSystemsArtifact runnable
          llvm = dropWhile (/= "define i32 @main() {")
                 (Text.lines (llvmArtifactText (runnableLLVMArtifact runnable)))
      in arithResult 4294967295 runnable
        && verifyRunnableSourceProjection file source artifact == Right ()
        && take 6 llvm == ordinaryBody name
        && case mainFunction artifact of
          Just fn -> Map.keys (systemsFunctionValues fn) == [literalRoot,unicodeRoot]
            && case Map.lookup (systemsFunctionEntry fn) (systemsFunctionBlocks fn) of
              Just block -> systemsBlockOps block == expectedOps
                && systemsBlockTerminator block == TermReturnScalar root
              Nothing -> False
          Nothing -> False
    replaceReturn root artifact =
      let changed = adjustEntryBlock (\block -> block
            {systemsBlockTerminator = TermReturnScalar root}) artifact
      in rebindStage (\stage -> stage
           {stageTargetArtifactDigest = systemsProgramDigest (systemsArtifactProgram changed)}) changed
    refusal = Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
    ssaRefusal = Left (RunnableClosedUIntError
      (ClosedUIntShape "closed U32 SSA evidence differs from exact original source"))
    check target = case (compileRunnableForTarget target file first,
                          compileRunnableForTarget target file second,
                          compileN1BForTarget target file first,
                          compileN1BForTarget target file second) of
      (Right one,Right two,Right oneSSA,Right twoSSA) ->
        exactOrdinary first unicodeRoot "%source_value__u955_" one
          && exactOrdinary second literalRoot "%source_value___u955__" two
          && verifyRunnableSourceProjection file first
               (replaceReturn literalRoot (runnableSystemsArtifact one)) == refusal
          && verifyRunnableSourceProjection file second
               (replaceReturn unicodeRoot (runnableSystemsArtifact two)) == refusal
          && drop 2 (Text.lines (n1bLLVMText oneSSA)) == ssaBody "%n1b2"
          && drop 2 (Text.lines (n1bLLVMText twoSSA)) == ssaBody "%n1b3"
          && verifyN1BRaw target file first (n1bRaw oneSSA) == Right oneSSA
          && verifyN1BRaw target file second (n1bRaw twoSSA) == Right twoSSA
          && case (n1bRaw oneSSA,n1bRaw twoSSA) of
            (N1BRaw tag graph llvm bytes [src,g,m,t],
             N1BRaw otherTag otherGraph otherLLVM otherBytes [otherSrc,otherG,otherM,otherT]) ->
                tag == otherTag && src /= otherSrc
                && verifyN1BRaw target file first
                     (N1BRaw tag otherGraph otherLLVM otherBytes [src,otherG,otherM,otherT]) == ssaRefusal
                && verifyN1BRaw target file second
                     (N1BRaw otherTag graph llvm bytes [otherSrc,g,m,t]) == ssaRefusal
            _ -> False
      _ -> False


-- The two sources have equal token extents, equal mathematical values and
-- identical SSA graphs, but different decimal spellings. Preserve each
-- original literal row rather than normalizing leading zeros or using a
-- decimal digit-count bound. A padded max+1 literal and the corresponding
-- overflowing addition must still be rejected at their distinct sites.
closedPaddedDecimalBoundary :: Bool
closedPaddedDecimalBoundary = all check supportedCompilerTargets
  where
    file = "closed-padded-decimal.phil"
    fixture a b = arithSource ("let a=" <> a <> "; let b=" <> b <> "; return (b-a)+a;")
    padded = "00004294967295"
    plain = "4294967295"
    first = fixture padded (plain <> "    ")
    second = fixture (plain <> "    ") padded
    literalA spelling = testRow 2 ("I",["s0:r","8,9,36,50,36,50",spelling,"32",plain])
    literalB spelling = testRow 4 ("I",["s1:r","13,14,58,72,58,72",spelling,"32",plain])
    expectedSSA =
      [ "define i32 @main() {", "entry:"
      , "  %n1b0 = add i32 0, 4294967295"
      , "  %n1b1 = add i32 0, 4294967295"
      , "  %n1b2 = sub i32 %n1b1, %n1b0"
      , "  %n1b3 = add i32 %n1b2, %n1b0"
      , "  ret i32 %n1b3", "}"
      ]
    rows artifact = stageTraceRelation (systemsArtifactStageContract artifact)
    replaceRow index row = rebindStage (\stage -> stage
      {stageTraceRelation = take index (stageTraceRelation stage) ++ [row]
        ++ drop (index + 1) (stageTraceRelation stage)})
    projectionRefusal = Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
    ssaRefusal = Left (RunnableClosedUIntError
      (ClosedUIntShape "closed U32 SSA evidence differs from exact original source"))
    negatives =
      [ (fixture "00004294967296" (plain <> "    "),
          ClosedUIntLiteral "s0:r" (UIntExtent 8 9 36 50 36 50)
            "00004294967296" (ClosedUIntLiteralOutOfRange 32 4294967296))
      , (arithSource "let a=00004294967295; return (a+1)*0;",
          ClosedUIntOperation "s1:rLG" (UIntExtent 12 15 60 63 60 63)
            (UIntExtent 13 14 61 62 61 62) ClosedUIntAdd
            4294967295 1 4294967296 (ClosedUIntResultOutOfRange 32 4294967296))
      ]
    rejects target raw artifact (source,detail) =
      let expected = RunnableClosedUIntError detail
      in compileRunnableForTarget target file source == Left expected
        && verifyRunnableSourceProjection file source artifact == Left expected
        && compileN1BForTarget target file source == Left expected
        && verifyN1BRaw target file source raw == Left expected
    check target = case (compileRunnableForTarget target file first,
                          compileRunnableForTarget target file second,
                          compileN1BForTarget target file first,
                          compileN1BForTarget target file second) of
      (Right one,Right two,Right oneSSA,Right twoSSA) ->
        let original = runnableSystemsArtifact one
            alternate = runnableSystemsArtifact two
        in arithResult 4294967295 one && arithResult 4294967295 two
          && systemsArtifactProgram original == systemsArtifactProgram alternate
          && take 1 (drop 2 (rows original)) == [literalA padded]
          && take 1 (drop 4 (rows original)) == [literalB plain]
          && take 1 (drop 2 (rows alternate)) == [literalA plain]
          && take 1 (drop 4 (rows alternate)) == [literalB padded]
          && verifyRunnableSourceProjection file first original == Right ()
          && verifyRunnableSourceProjection file second alternate == Right ()
          && verifyRunnableSourceProjection file first (replaceRow 2 (literalA plain) original) == projectionRefusal
          && verifyRunnableSourceProjection file first (replaceRow 4 (literalB padded) original) == projectionRefusal
          && drop 2 (Text.lines (n1bLLVMText oneSSA)) == expectedSSA
          && n1bLLVMText oneSSA == n1bLLVMText twoSSA
          && verifyN1BRaw target file first (n1bRaw oneSSA) == Right oneSSA
          && verifyN1BRaw target file second (n1bRaw twoSSA) == Right twoSSA
          && all (rejects target (n1bRaw oneSSA) original) negatives
          && case (n1bRaw oneSSA,n1bRaw twoSSA) of
            (N1BRaw tag graph llvm bytes [src,g,m,t],
             N1BRaw otherTag otherGraph otherLLVM otherBytes [otherSrc,otherG,otherM,otherT]) ->
              tag == otherTag && graph == otherGraph && llvm == otherLLVM && bytes == otherBytes
                && [g,m,t] == [otherG,otherM,otherT] && src /= otherSrc
                && verifyN1BRaw target file first (n1bRaw twoSSA) == ssaRefusal
                && verifyN1BRaw target file second (n1bRaw oneSSA) == ssaRefusal
            _ -> False
      _ -> False


-- The operands straddle the sign bit, and one is an actual computed
-- value.  Unsigned ordering is mathematical ordering, not signed i32
-- ordering. A four-byte comment and CRLF distinguish the token, Text
-- and UTF-8 positions of the inner subtraction. Reversing the operands
-- must fail here, including when a later multiply could hide the error.
closedSignedBoundaryOrder :: Bool
closedSignedBoundaryOrder = all check supportedCompilerTargets
  where
    file = "closed-signed-boundary.phil"
    fixture left right factor = arithSource
      ("let lo=2147483647; let hi=1073741824*2; return ("
        <> left <> " // 🐈\r\n -" <> right <> ")*" <> factor <> ";")
    good = fixture "hi" "lo" "4294967295"
    zero = fixture "hi" "lo" "0"
    bad = [fixture "lo" "hi" "4294967295",fixture "lo" "hi" "0"]
    expected = RunnableClosedUIntError
      (ClosedUIntOperation "s2:rLG" (UIntExtent 19 22 78 91 78 94)
        (UIntExtent 20 21 88 89 91 92) ClosedUIntSubtract
        2147483647 2147483648 (-1) (ClosedUIntResultOutOfRange 32 (-1)))
    ssaBody factor =
      [ "define i32 @main() {", "entry:"
      , "  %n1b0 = add i32 0, 2147483647"
      , "  %n1b1 = add i32 0, 1073741824"
      , "  %n1b2 = add i32 0, 2"
      , "  %n1b3 = mul i32 %n1b1, %n1b2"
      , "  %n1b4 = sub i32 %n1b3, %n1b0"
      , "  %n1b5 = add i32 0, " <> factor
      , "  %n1b6 = mul i32 %n1b4, %n1b5"
      , "  ret i32 %n1b6", "}"
      ]
    check target = case (compileRunnableForTarget target file good,
                         compileRunnableForTarget target file zero,
                         compileN1BForTarget target file good,
                         compileN1BForTarget target file zero) of
      (Right ordinary, Right zeroOrdinary, Right ssa, Right zeroSSA) ->
        let artifact = runnableSystemsArtifact ordinary
            zeroArtifact = runnableSystemsArtifact zeroOrdinary
            refuses source = compileRunnableForTarget target file source == Left expected
              && verifyRunnableSourceProjection file source artifact == Left expected
              && verifyRunnableSourceProjection file source zeroArtifact == Left expected
              && compileN1BForTarget target file source == Left expected
              && verifyN1BRaw target file source (n1bRaw ssa) == Left expected
              && verifyN1BRaw target file source (n1bRaw zeroSSA) == Left expected
        in arithResult 4294967295 ordinary && arithResult 0 zeroOrdinary
          && verifyRunnableSourceProjection file good artifact == Right ()
          && verifyRunnableSourceProjection file zero zeroArtifact == Right ()
          && drop 2 (Text.lines (n1bLLVMText ssa)) == ssaBody "4294967295"
          && drop 2 (Text.lines (n1bLLVMText zeroSSA)) == ssaBody "0"
          && verifyN1BRaw target file good (n1bRaw ssa) == Right ssa
          && verifyN1BRaw target file zero (n1bRaw zeroSSA) == Right zeroSSA
          && all refuses bad
      _ -> False

-- Swapping two immediate aliases of one computed root changes neither
-- operation registers nor target instructions. The source use identities,
-- including the original alias definitions, must still be ordered. A
-- rebound graph or only one rebound name row cannot attest the first source.
closedSameRootOperandOrder :: Bool
closedSameRootOperandOrder = all check supportedCompilerTargets
  where
    file = "closed-same-root-operands.phil"
    fixture lhs rhs = arithSource
      ("let root=65535*65537; let a=(root); let b=root; return ("
        <> lhs <> ")-(" <> rhs <> ");")
    first = fixture "a" "b"
    second = fixture "b" "a"
    use index identity extent name binder rhs =
      testRow index ("N",[identity,extent,name,binder,rhs,"source.value.root","32","4294967295"])
    leftA = use 11 "s3:rLG" "26,27,86,87,86,87" "a" "b1:13" "s1:r"
    leftB = use 11 "s3:rLG" "26,27,86,87,86,87" "b" "b2:20" "s2:r"
    rightA = use 13 "s3:rRG" "30,31,90,91,90,91" "a" "b1:13" "s1:r"
    rightB = use 13 "s3:rRG" "30,31,90,91,90,91" "b" "b2:20" "s2:r"
    expectedSSA =
      [ "define i32 @main() {", "entry:"
      , "  %n1b0 = add i32 0, 65535"
      , "  %n1b1 = add i32 0, 65537"
      , "  %n1b2 = mul i32 %n1b0, %n1b1"
      , "  %n1b3 = sub i32 %n1b2, %n1b2"
      , "  ret i32 %n1b3", "}"
      ]
    projectionRefusal = Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
    ssaRefusal = Left (RunnableClosedUIntError
      (ClosedUIntShape "closed U32 SSA evidence differs from exact original source"))
    rows = stageTraceRelation . systemsArtifactStageContract
    replace l r = rebindStage (\stage -> stage
      {stageTraceRelation = zipWith (\i row -> case i of
        11 -> l
        13 -> r
        _ -> row) [0 :: Int ..] (stageTraceRelation stage)})
    check target = case (compileRunnableForTarget target file first,
                          compileRunnableForTarget target file second,
                          compileN1BForTarget target file first,
                          compileN1BForTarget target file second) of
      (Right one,Right two,Right oneSSA,Right twoSSA) ->
        let original = runnableSystemsArtifact one
            alternate = runnableSystemsArtifact two
            orderedRows artifact = [row | (i,row) <- zip [0 :: Int ..] (rows artifact), i == 11 || i == 13]
        in arithResult 0 one && arithResult 0 two
          && systemsArtifactProgram original == systemsArtifactProgram alternate
          && orderedRows original == [leftA,rightB]
          && orderedRows alternate == [leftB,rightA]
          && verifyRunnableSourceProjection file first original == Right ()
          && verifyRunnableSourceProjection file second alternate == Right ()
          && all (\bad -> verifyRunnableSourceProjection file first bad == projectionRefusal)
               [replace leftB rightB original,replace leftA rightA original,replace leftB rightA original]
          && drop 2 (Text.lines (n1bLLVMText oneSSA)) == expectedSSA
          && n1bLLVMText oneSSA == n1bLLVMText twoSSA
          && verifyN1BRaw target file first (n1bRaw oneSSA) == Right oneSSA
          && verifyN1BRaw target file second (n1bRaw twoSSA) == Right twoSSA
          && case (n1bRaw oneSSA,n1bRaw twoSSA) of
            (N1BRaw tag graph llvm bytes [src,g,m,t],
             N1BRaw otherTag otherGraph otherLLVM otherBytes [otherSrc,otherG,otherM,otherT]) ->
              tag == otherTag && src /= otherSrc && graph /= otherGraph && g /= otherG
                && llvm == otherLLVM && bytes == otherBytes && [m,t] == [otherM,otherT]
                && verifyN1BRaw target file first
                     (N1BRaw tag otherGraph llvm bytes [src,otherG,m,t]) == ssaRefusal
                && verifyN1BRaw target file second
                     (N1BRaw tag graph otherLLVM otherBytes [otherSrc,g,otherM,otherT]) == ssaRefusal
            _ -> False
      _ -> False

-- A zero on the left of multiplication does not license short-circuiting
-- the right operand. The legal right subtraction still has an SSA
-- instruction. Its two out-of-range variants must refuse at the right
-- child before a mathematical zero product could obscure the error.
closedZeroLeftRange :: Bool
closedZeroLeftRange = all check supportedCompilerTargets
  where
    file = "closed-zero-left.phil"
    fixture rhs = arithSource ("let zero=0; let high=4294967295; return zero*(" <> rhs <> ");")
    good = fixture "high-1"
    bad =
      [ (fixture "high+1", ClosedUIntOperation "s2:rRG"
           (UIntExtent 19 22 76 82 76 82) (UIntExtent 20 21 80 81 80 81)
           ClosedUIntAdd 4294967295 1 4294967296 (ClosedUIntResultOutOfRange 32 4294967296))
      , (fixture "1-high", ClosedUIntOperation "s2:rRG"
           (UIntExtent 19 22 76 82 76 82) (UIntExtent 20 21 77 78 77 78)
           ClosedUIntSubtract 1 4294967295 (-4294967294) (ClosedUIntResultOutOfRange 32 (-4294967294)))
      ]
    expectedSSA =
      [ "define i32 @main() {", "entry:"
      , "  %n1b0 = add i32 0, 0"
      , "  %n1b1 = add i32 0, 4294967295"
      , "  %n1b2 = add i32 0, 1"
      , "  %n1b3 = sub i32 %n1b1, %n1b2"
      , "  %n1b4 = mul i32 %n1b0, %n1b3"
      , "  ret i32 %n1b4", "}"
      ]
    check target = case (compileRunnableForTarget target file good,
                         compileN1BForTarget target file good) of
      (Right ordinary, Right ssa) ->
        let artifact = runnableSystemsArtifact ordinary
            refuses (source,detail) =
              let expected = RunnableClosedUIntError detail
              in compileRunnableForTarget target file source == Left expected
                && verifyRunnableSourceProjection file source artifact == Left expected
                && compileN1BForTarget target file source == Left expected
                && verifyN1BRaw target file source (n1bRaw ssa) == Left expected
        in arithResult 0 ordinary
          && verifyRunnableSourceProjection file good artifact == Right ()
          && drop 2 (Text.lines (n1bLLVMText ssa)) == expectedSSA
          && verifyN1BRaw target file good (n1bRaw ssa) == Right ssa
          && all refuses bad
      _ -> False


-- Independently derive the last representable multiplier for each selected
-- factor by mathematical division, not by the compiler's arithmetic.
-- Its successor is forbidden even though subtracting the factor would
-- bring the unbounded product back into range. Exercise both operand
-- orders, including equal-valued distinct binders at the square boundary,
-- and retain the accepted intermediate and operation order in both routes.
closedProductQuotientBoundary :: Bool
closedProductQuotientBoundary = all check supportedCompilerTargets
  where
    file = "closed-product-quotient.phil"
    limit :: Integer
    limit = 4294967295
    factors = [3,7,255,257,65534,65536,65538,2147483648,4294967294]
    decimal = Text.pack . show
    padded = Text.justifyRight 10 '0' . decimal
    fixture left right factor = arithSource
      ("let l=" <> padded left <> "; let r=" <> padded right
        <> "; let p=l*r; return p-" <> padded factor <> ";")
    check target = all (exercise target)
      [(factor,swap) | factor <- factors, swap <- [False,True]]
    exercise target (factor,swap) =
      let q = limit `div` factor
          ordered n = if swap then (n,factor) else (factor,n)
          (left,right) = ordered q
          (badLeft,badRight) = ordered (q+1)
          productValue = factor*q
          rejectedValue = factor*(q+1)
          good = fixture left right factor
          bad = fixture badLeft badRight factor
          expected = RunnableClosedUIntError
            (ClosedUIntOperation "s2:r" (UIntExtent 18 21 72 75 72 75)
              (UIntExtent 19 20 73 74 73 74) ClosedUIntMultiply
              badLeft badRight rejectedValue (ClosedUIntResultOutOfRange 32 rejectedValue))
          expectedSSA =
            [ "define i32 @main() {", "entry:"
            , "  %n1b0 = add i32 0, " <> decimal left
            , "  %n1b1 = add i32 0, " <> decimal right
            , "  %n1b2 = mul i32 %n1b0, %n1b1"
            , "  %n1b3 = add i32 0, " <> decimal factor
            , "  %n1b4 = sub i32 %n1b2, %n1b3"
            , "  ret i32 %n1b4", "}"
            ]
      in productValue <= limit && rejectedValue > limit
        && rejectedValue-factor <= limit
        && case (compileRunnableForTarget target file good,
                 compileN1BForTarget target file good) of
          (Right ordinary, Right ssa) ->
            let artifact = runnableSystemsArtifact ordinary
                initial = [ OpScalarLiteral (ValueId "source.value.l") (ScalarUIntLiteral 32 left)
                          , OpScalarLiteral (ValueId "source.value.r") (ScalarUIntLiteral 32 right)
                          , OpScalarLiteral (ValueId "source.value.p") (ScalarUIntLiteral 32 productValue)
                          ]
                exactIntermediate = case mainFunction artifact of
                  Just fn -> case Map.lookup (systemsFunctionEntry fn) (systemsFunctionBlocks fn) of
                    Just block -> take 3 (systemsBlockOps block) == initial
                    Nothing -> False
                  Nothing -> False
            in exactIntermediate && arithResult (productValue-factor) ordinary
              && verifyRunnableSourceProjection file good artifact == Right ()
              && drop 2 (Text.lines (n1bLLVMText ssa)) == expectedSSA
              && verifyN1BRaw target file good (n1bRaw ssa) == Right ssa
              && compileRunnableForTarget target file bad == Left expected
              && verifyRunnableSourceProjection file bad artifact == Left expected
              && compileN1BForTarget target file bad == Left expected
              && verifyN1BRaw target file bad (n1bRaw ssa) == Left expected
          _ -> False


-- All three inner operators give zero, with the same distinct lexical
-- operands, exact source extents, outer multiplication and return. The
-- ordinary scalar program is identical, but neither a source-bound trace
-- nor the stage-local SSA graph may substitute the equal-result operator.
closedEqualResultOperatorReplay :: Bool
closedEqualResultOperatorReplay = all check supportedCompilerTargets
  where
    file = "closed-equal-result-operator.phil"
    fixture sign = arithSource ("let root=0; let a=(root); let b=0; return (a" <> sign <> "b)*1;")
    cases =
      [ ("+", "add", "4cd67db3d34b6b89228a0bf0de7a100a90f5b73d69f6e51b1fb01bcd05a573b8")
      , ("-", "sub", "555f4a7436a1855671847d5d51c100932a699226091994f094ddb41e3f4c99cc")
      , ("*", "mul", "a2fec432d7539093fc151aece7095bfd4a184688c8af3a722f73282a39fd296f")
      ]
    operationRow mnemonic digest = testRow 11 ("B",
      ["s3:rLG","24,27,73,76,73,76","25,26,74,75,74,75",mnemonic
      ,"s3:rLGL","s3:rLGR","32","0","0","0"
      ,"n1a:" <> digest <> ":s3:rLG","component.main/s3:rLG/25,26,74,75,74,75"
      ,"n1a:" <> digest <> ":component.main","before-scalar-projection:s3:rLG","established"])
    expectedSSA mnemonic =
      [ "define i32 @main() {", "entry:"
      , "  %n1b0 = add i32 0, 0"
      , "  %n1b1 = add i32 0, 0"
      , "  %n1b2 = " <> mnemonic <> " i32 %n1b0, %n1b1"
      , "  %n1b3 = add i32 0, 1"
      , "  %n1b4 = mul i32 %n1b2, %n1b3"
      , "  ret i32 %n1b4", "}"
      ]
    projectionRefusal = Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
    ssaRefusal = Left (RunnableClosedUIntError
      (ClosedUIntShape "closed U32 SSA evidence differs from exact original source"))
    rows = stageTraceRelation . systemsArtifactStageContract
    replace row = rebindStage (\stage -> stage
      {stageTraceRelation = take 11 (stageTraceRelation stage) ++ [row]
        ++ drop 12 (stageTraceRelation stage)})
    check target = all (exercise target)
      [(one,two) | one <- cases, two <- cases, one /= two]
    exercise target ((sign,mnemonic,digest),(otherSign,otherMnemonic,otherDigest)) =
      let first = fixture sign
          second = fixture otherSign
      in case (compileRunnableForTarget target file first,
               compileRunnableForTarget target file second,
               compileN1BForTarget target file first,
               compileN1BForTarget target file second) of
        (Right one,Right two,Right oneSSA,Right twoSSA) ->
          let original = runnableSystemsArtifact one
              alternate = runnableSystemsArtifact two
          in runnableSourceDigest one == Digest digest && runnableSourceDigest two == Digest otherDigest
            && arithResult 0 one && arithResult 0 two
            && systemsArtifactProgram original == systemsArtifactProgram alternate
            && take 1 (drop 11 (rows original)) == [operationRow mnemonic digest]
            && take 1 (drop 11 (rows alternate)) == [operationRow otherMnemonic otherDigest]
            && verifyRunnableSourceProjection file first original == Right ()
            && verifyRunnableSourceProjection file second alternate == Right ()
            && verifyRunnableSourceProjection file first
                 (replace (operationRow otherMnemonic digest) original) == projectionRefusal
            && drop 2 (Text.lines (n1bLLVMText oneSSA)) == expectedSSA mnemonic
            && drop 2 (Text.lines (n1bLLVMText twoSSA)) == expectedSSA otherMnemonic
            && verifyN1BRaw target file first (n1bRaw oneSSA) == Right oneSSA
            && verifyN1BRaw target file second (n1bRaw twoSSA) == Right twoSSA
            && case (n1bRaw oneSSA,n1bRaw twoSSA) of
              (N1BRaw tag graph llvm bytes [src,g,m,t],
               N1BRaw otherTag otherGraph otherLLVM otherBytes [otherSrc,otherG,otherM,otherT]) ->
                  tag == otherTag && src /= otherSrc && graph /= otherGraph
                    && llvm /= otherLLVM && bytes /= otherBytes
                    && all (\raw -> verifyN1BRaw target file first raw == ssaRefusal)
                         [ N1BRaw tag otherGraph llvm bytes [src,otherG,m,t]
                         , N1BRaw tag graph otherLLVM bytes [src,g,otherM,t]
                         , N1BRaw tag graph llvm otherBytes [src,g,m,otherT]
                         , N1BRaw tag otherGraph otherLLVM otherBytes [src,otherG,otherM,otherT]
                         ]
              _ -> False
        _ -> False

-- An inverse operation cannot repair a forbidden intermediate. Independently
-- derive the additive complement of each selected U32 value and the exact
-- zero subtraction boundary. The neighboring inputs themselves still fit
-- U32; an unbounded evaluation of the complete expression would return a
-- legal value. Both the ordinary projection and SSA must reject precisely
-- the first operation, retain the intermediate on the accepted side, and
-- observe the original operand order (not a signed or commutative rewrite).
closedAdditiveThresholds :: Bool
closedAdditiveThresholds = all check supportedCompilerTargets
  where
    file = "closed-additive-threshold.phil"
    limit :: Integer
    limit = 4294967295
    values = [1,32768,2147483647,2147483648,4294967294,4294967295]
    decimal = Text.pack . show
    padded = Text.justifyRight 10 '0' . decimal
    fixture left right symbol inverse = arithSource
      ("let l=" <> padded left <> "; let r=" <> padded right
        <> "; let p=l" <> symbol <> "r; return p" <> inverse <> "r;")
    check target = all (exercise target)
      [ (l,r,badL,badR,op,symbol,inverse,mnemonic,undo,intermediate,badValue)
      | value <- values
      , (l,r,badL,badR,op,symbol,inverse,mnemonic,undo,intermediate,badValue) <-
          [ (limit-value,value,limit-value+1,value,ClosedUIntAdd,"+","-","add","sub",limit,limit+1)
          , (value,limit-value,value,limit-value+1,ClosedUIntAdd,"+","-","add","sub",limit,limit+1)
          , (value,value,value-1,value,ClosedUIntSubtract,"-","+","sub","add",0,-1)
          ]
      ]
    exercise target (left,right,badLeft,badRight,op,symbol,inverse,mnemonic,undo,intermediate,badValue) =
      let good = fixture left right symbol inverse
          bad = fixture badLeft badRight symbol inverse
          refusal = RunnableClosedUIntError
            (ClosedUIntOperation "s2:r" (UIntExtent 18 21 72 75 72 75)
              (UIntExtent 19 20 73 74 73 74) op
              badLeft badRight badValue (ClosedUIntResultOutOfRange 32 badValue))
          expectedSSA =
            [ "define i32 @main() {", "entry:"
            , "  %n1b0 = add i32 0, " <> decimal left
            , "  %n1b1 = add i32 0, " <> decimal right
            , "  %n1b2 = " <> mnemonic <> " i32 %n1b0, %n1b1"
            , "  %n1b3 = " <> undo <> " i32 %n1b2, %n1b1"
            , "  ret i32 %n1b3", "}"
            ]
          repaired = if op == ClosedUIntAdd then badValue-badRight else badValue+badRight
      in all (\v -> 0 <= v && v <= limit) [badLeft,badRight,repaired]
        && case (compileRunnableForTarget target file good,
                 compileN1BForTarget target file good) of
          (Right ordinary, Right ssa) ->
            let artifact = runnableSystemsArtifact ordinary
                expectedOps =
                  [ OpScalarLiteral (ValueId "source.value.l") (ScalarUIntLiteral 32 left)
                  , OpScalarLiteral (ValueId "source.value.r") (ScalarUIntLiteral 32 right)
                  , OpScalarLiteral (ValueId "source.value.p") (ScalarUIntLiteral 32 intermediate)
                  , OpScalarLiteral (ValueId "synthetic.return.value.0") (ScalarUIntLiteral 32 left)
                  ]
                exact = case mainFunction artifact of
                  Just fn -> case Map.lookup (systemsFunctionEntry fn) (systemsFunctionBlocks fn) of
                    Just block -> systemsBlockOps block == expectedOps
                      && systemsBlockTerminator block == TermReturnScalar (ValueId "synthetic.return.value.0")
                    Nothing -> False
                  Nothing -> False
            in exact && arithResult left ordinary
              && verifyRunnableSourceProjection file good artifact == Right ()
              && drop 2 (Text.lines (n1bLLVMText ssa)) == expectedSSA
              && verifyN1BRaw target file good (n1bRaw ssa) == Right ssa
              && compileRunnableForTarget target file bad == Left refusal
              && verifyRunnableSourceProjection file bad artifact == Left refusal
              && compileN1BForTarget target file bad == Left refusal
              && verifyN1BRaw target file bad (n1bRaw ssa) == Left refusal
          _ -> False


-- Unused aliases emit no instructions and contribute no additional scalar
-- definitions. Even when their common root and every subsequent use are
-- identical, the declaration inventory must retain their lexical order.
-- Rebind only the declaration rows, not their source commitment or the
-- operation/binding uses. A forward alias must not obtain that same root
-- by looking up a later declaration.
closedUnusedAliasOrder :: Bool
closedUnusedAliasOrder = all check supportedCompilerTargets
  where
    file = "closed-unused-alias-order.phil"
    fixture name1 name2 = arithSource
      ("let root=65535*65537; let " <> name1 <> "=root; let " <> name2
        <> "=root; return root-0;")
    first = fixture "a" "b"
    second = fixture "b" "a"
    forward = arithSource "let root=65535*65537; let b=a; let a=root; return root-0;"
    root = "source.value.root"
    firstAlias name = testRow 7 ("L",
      ["1","12,17,52,64,52,64","b1:13","13,14,56,57,56,57",
       name,"s1:r","alias",root,"b0:6","32","4294967295"])
    secondAlias name = testRow 9 ("L",
      ["2","17,22,64,76,64,76","b2:18","18,19,68,69,68,69",
       name,"s2:r","alias",root,"b0:6","32","4294967295"])
    expectedSSA =
      [ "define i32 @main() {", "entry:"
      , "  %n1b0 = add i32 0, 65535"
      , "  %n1b1 = add i32 0, 65537"
      , "  %n1b2 = mul i32 %n1b0, %n1b1"
      , "  %n1b3 = add i32 0, 0"
      , "  %n1b4 = sub i32 %n1b2, %n1b3"
      , "  ret i32 %n1b4", "}"
      ]
    rows = stageTraceRelation . systemsArtifactStageContract
    replace a b = rebindStage (\stage -> stage
      {stageTraceRelation = zipWith (\i row -> case i of
        7 -> firstAlias a
        9 -> secondAlias b
        _ -> row) [0 :: Int ..] (stageTraceRelation stage)})
    projectionRefusal = Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
    ssaRefusal = Left (RunnableClosedUIntError
      (ClosedUIntShape "closed U32 SSA evidence differs from exact original source"))
    forwardRefusal = RunnableClosedUIntError (ClosedUIntUnbound "s1:r" "a")
    check target = case (compileRunnableForTarget target file first,
                          compileRunnableForTarget target file second,
                          compileN1BForTarget target file first,
                          compileN1BForTarget target file second) of
      (Right one,Right two,Right oneSSA,Right twoSSA) ->
        let original = runnableSystemsArtifact one
            alternate = runnableSystemsArtifact two
            aliasRows artifact = [row | (i,row) <- zip [0 :: Int ..] (rows artifact), i == 7 || i == 9]
            exactDefinitions = case mainFunction original of
              Just fn -> Map.keys (systemsFunctionValues fn) ==
                [ValueId root,ValueId "synthetic.return.value.0"]
              Nothing -> False
        in exactDefinitions && arithResult 4294967295 one && arithResult 4294967295 two
          && systemsArtifactProgram original == systemsArtifactProgram alternate
          && aliasRows original == [firstAlias "a",secondAlias "b"]
          && aliasRows alternate == [firstAlias "b",secondAlias "a"]
          && verifyRunnableSourceProjection file first original == Right ()
          && verifyRunnableSourceProjection file second alternate == Right ()
          && all (\bad -> verifyRunnableSourceProjection file first bad == projectionRefusal)
               [replace "b" "a" original,replace "a" "a" original,replace "b" "b" original]
          && drop 2 (Text.lines (n1bLLVMText oneSSA)) == expectedSSA
          && n1bLLVMText oneSSA == n1bLLVMText twoSSA
          && verifyN1BRaw target file first (n1bRaw oneSSA) == Right oneSSA
          && verifyN1BRaw target file second (n1bRaw twoSSA) == Right twoSSA
          && compileRunnableForTarget target file forward == Left forwardRefusal
          && verifyRunnableSourceProjection file forward original == Left forwardRefusal
          && compileN1BForTarget target file forward == Left forwardRefusal
          && verifyN1BRaw target file forward (n1bRaw oneSSA) == Left forwardRefusal
          && case (n1bRaw oneSSA,n1bRaw twoSSA) of
            (N1BRaw tag graph llvm bytes [src,g,m,t],
             N1BRaw otherTag otherGraph otherLLVM otherBytes [otherSrc,otherG,otherM,otherT]) ->
              tag == otherTag && src /= otherSrc && graph /= otherGraph && g /= otherG
                && llvm == otherLLVM && bytes == otherBytes && [m,t] == [otherM,otherT]
                && verifyN1BRaw target file first
                     (N1BRaw tag otherGraph llvm bytes [src,otherG,m,t]) == ssaRefusal
                && verifyN1BRaw target file second
                     (N1BRaw tag graph otherLLVM otherBytes [otherSrc,g,otherM,otherT]) == ssaRefusal
            _ -> False
      _ -> False


-- Reallocate a redundant pair of parentheses from the left subtraction
-- to the right name. Both sources have the same token count, result,
-- immediate lexical operands and SSA instructions, but the subtraction
-- has a different group ancestor and obligation site. Reject a changed
-- group row alone, not just a changed source or arithmetic operation.
closedNestedGroupAncestry :: Bool
closedNestedGroupAncestry = all check supportedCompilerTargets
  where
    file = "closed-nested-group.phil"
    fixture expression =
      arithSource ("let a=4294967295; let b=(a); return " <> expression <> ";")
    first = fixture "((a-b))+a"
    second = fixture "(a-b)+(a)"
    group index identity extent child value =
      testRow index ("G",[identity,extent,child,"32",value])
    inner = group 10 "s2:rLG" "19,24,67,72,67,72" "s2:rLGG" "0"
    outer = group 11 "s2:rL" "18,25,66,73,66,73" "s2:rLG" "0"
    otherLeft = group 10 "s2:rL" "18,23,66,71,66,71" "s2:rLG" "0"
    otherRight = group 12 "s2:rR" "24,27,72,75,72,75" "s2:rRG" "4294967295"
    subtractRow source identity extent siteExtent =
      let digest = unDigest (digestText source)
      in testRow 9 ("B",[identity,extent,siteExtent,"sub",identity <> "L",
        identity <> "R","32","4294967295","4294967295","0",
        "n1a:" <> digest <> ":" <> identity,
        "component.main/" <> identity <> "/" <> siteExtent,
        "n1a:" <> digest <> ":component.main",
        "before-scalar-projection:" <> identity,"established"])
    expectedSSA =
      [ "define i32 @main() {", "entry:"
      , "  %n1b0 = add i32 0, 4294967295"
      , "  %n1b1 = sub i32 %n1b0, %n1b0"
      , "  %n1b2 = add i32 %n1b1, %n1b0"
      , "  ret i32 %n1b2", "}"
      ]
    rows = stageTraceRelation . systemsArtifactStageContract
    replace i replacement = rebindStage (\stage -> stage
      {stageTraceRelation = take i (stageTraceRelation stage) ++ [replacement]
        ++ drop (i+1) (stageTraceRelation stage)})
    projectionRefusal = Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
    ssaRefusal = Left (RunnableClosedUIntError
      (ClosedUIntShape "closed U32 SSA evidence differs from exact original source"))
    range i j start end = UIntExtent i j start end start end
    badCases =
      [ (fixture "((a+b))+a", "s2:rLGG", range 20 23 68 71, range 21 22 69 70)
      , (fixture "(a+b)+(a)", "s2:rLG", range 19 22 67 70, range 20 21 68 69)
      ]
    check target = case (compileRunnableForTarget target file first,
                          compileRunnableForTarget target file second,
                          compileN1BForTarget target file first,
                          compileN1BForTarget target file second) of
      (Right one,Right two,Right oneSSA,Right twoSSA) ->
        let original = runnableSystemsArtifact one
            alternate = runnableSystemsArtifact two
            refuses (source,identity,extent,opExtent) =
              let expected = RunnableClosedUIntError (ClosedUIntOperation identity extent opExtent
                    ClosedUIntAdd 4294967295 4294967295 8589934590
                    (ClosedUIntResultOutOfRange 32 8589934590))
              in compileRunnableForTarget target file source == Left expected
                && verifyRunnableSourceProjection file source original == Left expected
                && compileN1BForTarget target file source == Left expected
                && verifyN1BRaw target file source (n1bRaw oneSSA) == Left expected
        in arithResult 4294967295 one && arithResult 4294967295 two
          && systemsArtifactProgram original == systemsArtifactProgram alternate
          && take 3 (drop 9 (rows original)) ==
               [subtractRow first "s2:rLGG" "20,23,68,71,68,71" "21,22,69,70,69,70",inner,outer]
          && take 2 (drop 9 (rows alternate)) ==
               [subtractRow second "s2:rLG" "19,22,67,70,67,70" "20,21,68,69,68,69",otherLeft]
          && take 1 (drop 12 (rows alternate)) == [otherRight]
          && verifyRunnableSourceProjection file first original == Right ()
          && verifyRunnableSourceProjection file second alternate == Right ()
          && all (\bad -> verifyRunnableSourceProjection file first bad == projectionRefusal)
               [ replace 10 otherLeft original
               , replace 11 (group 11 "s2:rLG" "19,24,67,72,67,72" "s2:rLGG" "0") original
               ]
          && drop 2 (Text.lines (n1bLLVMText oneSSA)) == expectedSSA
          && n1bLLVMText oneSSA == n1bLLVMText twoSSA
          && verifyN1BRaw target file first (n1bRaw oneSSA) == Right oneSSA
          && verifyN1BRaw target file second (n1bRaw twoSSA) == Right twoSSA
          && all refuses badCases
          && case (n1bRaw oneSSA,n1bRaw twoSSA) of
            (N1BRaw tag graph llvm bytes [src,g,m,t],
             N1BRaw otherTag otherGraph otherLLVM otherBytes [otherSrc,otherG,otherM,otherT]) ->
              tag == otherTag && src /= otherSrc && graph /= otherGraph && g /= otherG
                && llvm == otherLLVM && bytes == otherBytes && [m,t] == [otherM,otherT]
                && verifyN1BRaw target file first
                     (N1BRaw tag otherGraph llvm bytes [src,otherG,m,t]) == ssaRefusal
                && verifyN1BRaw target file second
                     (N1BRaw tag graph otherLLVM otherBytes [otherSrc,g,otherM,otherT]) == ssaRefusal
            _ -> False
      _ -> False


-- A neutral arithmetic operation retains a fresh source definition even
-- when its result equals one input and is immediately grouped and aliased.
-- Contrast returning that definition through c with returning the old a.
-- Neither numeric equality nor the neutral operand authorizes coalescing
-- these roots. Pin the operation and declaration rows, not just the value.
closedIdentityArithmeticDefinitions :: Bool
closedIdentityArithmeticDefinitions = all check supportedCompilerTargets
  where
    file = "closed-identity-arithmetic.phil"
    high = 4294967295 :: Integer
    decimal = Text.pack . show
    fixture k expression returned = arithSource
      ("let a=4294967295; let k=" <> decimal k <> "; let b=(" <> expression
        <> "); let c=(b); return (" <> returned <> ");")
    root name = "source.value." <> name
    definitionRow = testRow 10 ("L",["2","15,24,57,70,57,70","b2:16",
      "16,17,61,62,61,62","b","s2:r","define",root "b","","32",decimal high])
    aliasRow = testRow 13 ("L",["3","24,31,70,81,70,81","b3:25",
      "25,26,74,75,74,75","c","s3:r","alias",root "b","b2:16","32",decimal high])
    returnRow name = testRow 16 ("R",["4","31,36,81,93,81,93","s4:r",
      "reference",root name,"32",decimal high])
    operationRow source tag left right =
      let digest = unDigest (digestText source)
      in testRow 8 ("B",["s2:rG","19,22,64,67,64,67","20,21,65,66,65,66",
        tag,"s2:rGL","s2:rGR","32",decimal left,decimal right,decimal high,
        "n1a:" <> digest <> ":s2:rG","component.main/s2:rG/20,21,65,66,65,66",
        "n1a:" <> digest <> ":component.main","before-scalar-projection:s2:rG","established"])
    expectedSSA k tag lhs rhs ret =
      [ "define i32 @main() {", "entry:"
      , "  %n1b0 = add i32 0, 4294967295"
      , "  %n1b1 = add i32 0, " <> decimal k
      , "  %n1b2 = " <> tag <> " i32 " <> lhs <> ", " <> rhs
      , "  ret i32 " <> ret, "}"
      ]
    rows = stageTraceRelation . systemsArtifactStageContract
    replace i replacement = rebindStage (\stage -> stage
      {stageTraceRelation = take i (stageTraceRelation stage) ++ [replacement]
        ++ drop (i+1) (stageTraceRelation stage)})
    projectionRefusal = Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
    ssaRefusal = Left (RunnableClosedUIntError
      (ClosedUIntShape "closed U32 SSA evidence differs from exact original source"))
    controls =
      [ (0,"a+k","add",False), (0,"k+a","add",True), (0,"a-k","sub",False)
      , (1,"a*k","mul",False), (1,"k*a","mul",True) ]
    check target = all (exercise target) controls
    exercise target (k,expression,tag,swap) =
      let first = fixture k expression "c"
          second = fixture k expression "a"
          (lhs,rhs) = if swap then ("%n1b1","%n1b0") else ("%n1b0","%n1b1")
          (left,right) = if swap then (k,high) else (high,k)
          expectedOps = [OpScalarLiteral (ValueId (root n)) (ScalarUIntLiteral 32 v)
                        | (n,v) <- [("a",high),("k",k),("b",high)]]
          exactProjection requested artifact = case mainFunction artifact of
            Just fn -> Map.keys (systemsFunctionValues fn) == map (ValueId . root) ["a","b","k"]
              && case Map.lookup (systemsFunctionEntry fn) (systemsFunctionBlocks fn) of
                Just block -> systemsBlockOps block == expectedOps
                  && systemsBlockTerminator block == TermReturnScalar (ValueId (root requested))
                Nothing -> False
            Nothing -> False
          falseAlias = testRow 10 ("L",["2","15,24,57,70,57,70","b2:16",
            "16,17,61,62,61,62","b","s2:r","alias",root "a","b0:6","32",decimal high])
          badCases = [(1,"a+k",ClosedUIntAdd,high,1,high+1),
                      (0,"k-a",ClosedUIntSubtract,0,high,negate high),
                      (2,"a*k",ClosedUIntMultiply,high,2,2*high)]
      in case (compileRunnableForTarget target file first,
               compileRunnableForTarget target file second,
               compileN1BForTarget target file first,
               compileN1BForTarget target file second) of
        (Right one,Right two,Right oneSSA,Right twoSSA) ->
          let original = runnableSystemsArtifact one
              alternate = runnableSystemsArtifact two
              selectedRows source artifact requested =
                [row | (i,row) <- zip [0 :: Int ..] (rows artifact), i `elem` [8,10,13,16]]
                  == [operationRow source tag left right,definitionRow,aliasRow,returnRow requested]
              refuses (n,expr,op,l,r,result) =
                let source = fixture n expr "a"
                    expected = RunnableClosedUIntError (ClosedUIntOperation "s2:rG"
                      (UIntExtent 19 22 64 67 64 67) (UIntExtent 20 21 65 66 65 66)
                      op l r result (ClosedUIntResultOutOfRange 32 result))
                in compileRunnableForTarget target file source == Left expected
                  && verifyRunnableSourceProjection file source original == Left expected
                  && compileN1BForTarget target file source == Left expected
                  && verifyN1BRaw target file source (n1bRaw oneSSA) == Left expected
          in arithResult high one && arithResult high two
            && exactProjection "b" original && exactProjection "a" alternate
            && selectedRows first original "b" && selectedRows second alternate "a"
            && verifyRunnableSourceProjection file first original == Right ()
            && verifyRunnableSourceProjection file second alternate == Right ()
            && verifyRunnableSourceProjection file first (replace 10 falseAlias original) == projectionRefusal
            && verifyRunnableSourceProjection file first (replace 16 (returnRow "a") original) == projectionRefusal
            && drop 2 (Text.lines (n1bLLVMText oneSSA)) == expectedSSA k tag lhs rhs "%n1b2"
            && drop 2 (Text.lines (n1bLLVMText twoSSA)) == expectedSSA k tag lhs rhs "%n1b0"
            && verifyN1BRaw target file first (n1bRaw oneSSA) == Right oneSSA
            && verifyN1BRaw target file second (n1bRaw twoSSA) == Right twoSSA
            && all refuses badCases
            && case (n1bRaw oneSSA,n1bRaw twoSSA) of
              (N1BRaw version _ _ _ [src,_,_,_],
               N1BRaw otherVersion otherGraph otherLLVM otherBytes [otherSrc,g,m,t]) ->
                version == otherVersion && src /= otherSrc
                  && verifyN1BRaw target file first
                       (N1BRaw version otherGraph otherLLVM otherBytes [src,g,m,t]) == ssaRefusal
              _ -> False
        _ -> False


-- A terminal literal equal to an earlier computed root is a new definition,
-- not a reference to that root. Unlike operator-free controls, the unused
-- multiplication must remain checked and present in the SSA inventory.
closedLiteralReturnAfterArithmetic :: Bool
closedLiteralReturnAfterArithmetic = all check supportedCompilerTargets
  where
    file = "closed-literal-return-after-arithmetic.phil"
    fixture terminal = arithSource ("let a=65535*65537; let b=(a); return (" <> terminal <> ");")
    literalSource = fixture "4294967295"
    aliasReturnSource = fixture "b"
    invalidSource = fixture "4294967296"
    root = ValueId "source.value.a"
    fresh = ValueId "synthetic.return.value.0"
    maximumValue = 4294967295
    literal value = OpScalarLiteral value (ScalarUIntLiteral 32 maximumValue)
    exactArtifact definitions returned artifact = case mainFunction artifact of
      Just fn -> Map.keys (systemsFunctionValues fn) == definitions
        && case Map.lookup (systemsFunctionEntry fn) (systemsFunctionBlocks fn) of
          Just block -> systemsBlockOps block == map literal definitions
            && systemsBlockTerminator block == TermReturnScalar returned
          Nothing -> False
      Nothing -> False
    rows = stageTraceRelation . systemsArtifactStageContract
    literalRows =
      [ testRow 9 ("I",["s2:rG","21,22,68,78,68,78","4294967295","32","4294967295"])
      , testRow 10 ("G",["s2:r","20,23,67,79,67,79","s2:rG","32","4294967295"])
      , testRow 11 ("R",["2","19,24,60,81,60,81","s2:r","define",
          "synthetic.return.value.0","32","4294967295"]) ]
    aliasRows =
      [ testRow 9 ("N",["s2:rG","21,22,68,69,68,69","b","b1:13","s1:r",
          "source.value.a","32","4294967295"])
      , testRow 10 ("G",["s2:r","20,23,67,70,67,70","s2:rG","32","4294967295"])
      , testRow 11 ("R",["2","19,24,60,72,60,72","s2:r","reference",
          "source.value.a","32","4294967295"]) ]
    commonSSA = ["define i32 @main() {","entry:",
      "  %n1b0 = add i32 0, 65535","  %n1b1 = add i32 0, 65537",
      "  %n1b2 = mul i32 %n1b0, %n1b1"]
    failure = RunnableClosedUIntError (ClosedUIntLiteral "s2:rG"
      (UIntExtent 21 22 68 78 68 78) "4294967296"
      (ClosedUIntLiteralOutOfRange 32 4294967296))
    projectionRefusal = Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
    ssaRefusal = Left (RunnableClosedUIntError
      (ClosedUIntShape "closed U32 SSA evidence differs from exact original source"))
    check target =
      case (compileRunnableForTarget target file literalSource,
            compileRunnableForTarget target file aliasReturnSource,
            compileN1BForTarget target file literalSource,
            compileN1BForTarget target file aliasReturnSource) of
        (Right one,Right two,Right oneSSA,Right twoSSA) ->
          let oneArtifact = runnableSystemsArtifact one
              twoArtifact = runnableSystemsArtifact two
              falseReturn = rebindStage (\stage -> stage
                {stageTraceRelation = take 11 (stageTraceRelation stage)
                  ++ drop 2 aliasRows ++ drop 12 (stageTraceRelation stage)}) oneArtifact
          in exactArtifact [root,fresh] fresh oneArtifact
            && exactArtifact [root] root twoArtifact
            && take 3 (drop 9 (rows oneArtifact)) == literalRows
            && take 3 (drop 9 (rows twoArtifact)) == aliasRows
            && verifyRunnableSourceProjection file literalSource oneArtifact == Right ()
            && verifyRunnableSourceProjection file aliasReturnSource twoArtifact == Right ()
            && verifyRunnableSourceProjection file literalSource falseReturn == projectionRefusal
            && drop 2 (Text.lines (n1bLLVMText oneSSA)) ==
                 commonSSA ++ ["  %n1b3 = add i32 0, 4294967295","  ret i32 %n1b3","}"]
            && drop 2 (Text.lines (n1bLLVMText twoSSA)) ==
                 commonSSA ++ ["  ret i32 %n1b2","}"]
            && verifyN1BRaw target file literalSource (n1bRaw oneSSA) == Right oneSSA
            && verifyN1BRaw target file aliasReturnSource (n1bRaw twoSSA) == Right twoSSA
            && compileRunnableForTarget target file invalidSource == Left failure
            && verifyRunnableSourceProjection file invalidSource oneArtifact == Left failure
            && compileN1BForTarget target file invalidSource == Left failure
            && verifyN1BRaw target file invalidSource (n1bRaw oneSSA) == Left failure
            && case (n1bRaw oneSSA,n1bRaw twoSSA) of
              (N1BRaw tag _ _ _ [src,_,_,_],
               N1BRaw otherTag graph llvm bytes [otherSrc,g,m,t]) ->
                tag == otherTag && src /= otherSrc
                  && verifyN1BRaw target file literalSource
                    (N1BRaw tag graph llvm bytes [src,g,m,t]) == ssaRefusal
              _ -> False
        _ -> False


-- Equal subexpression results do not authorize reuse of an earlier checked
-- occurrence. Both products have distinct obligations and instructions even
-- when their lexical operands and full-width results agree. An invalid
-- repeated product must be refused at the first reached occurrence, even
-- when subtracting the identical products would otherwise return zero.
closedRepeatedProductOccurrences :: Bool
closedRepeatedProductOccurrences = all check supportedCompilerTargets
  where
    file = "closed-repeated-product.phil"
    high = 4294967295 :: Integer
    prefix = "let a=65535; let b=65537; "
    fixture expression = arithSource (prefix <> "return " <> expression <> "+4294967295;")
    first = fixture "(a*b)-(a*b)"
    swapped = fixture "(a*b)-(b*a)"
    shared = arithSource (prefix <> "let c=a*b; return c-c+4294967295;")
    rows = stageTraceRelation . systemsArtifactStageContract
    decimal = Text.pack . show
    productRow src index identity whole at left right =
      let digest = unDigest (digestText src)
      in testRow index ("B",[identity,whole,at,"mul",identity <> "L",identity <> "R",
        "32",decimal left,decimal right,decimal high,
        "n1a:" <> digest <> ":" <> identity,"component.main/" <> identity <> "/" <> at,
        "n1a:" <> digest <> ":component.main","before-scalar-projection:" <> identity,"established"])
    leftRow source index = productRow source index "s2:rLLG" "17,20,64,67,64,67"
      "18,19,65,66,65,66" 65535 65537
    rightRow source index left right = productRow source index "s2:rLRG" "23,26,70,73,70,73"
      "24,25,71,72,71,72" left right
    selected artifact = [row | (index,row) <- zip [0 :: Int ..] (rows artifact), index `elem` [8,12]]
    replace index replacement = rebindStage (\stage -> stage
      {stageTraceRelation = take index (stageTraceRelation stage) ++ [replacement]
        ++ drop (index+1) (stageTraceRelation stage)})
    projectionRefusal = Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
    ssaRefusal = Left (RunnableClosedUIntError
      (ClosedUIntShape "closed U32 SSA evidence differs from exact original source"))
    ssaPrefix = ["define i32 @main() {","entry:","  %n1b0 = add i32 0, 65535",
      "  %n1b1 = add i32 0, 65537","  %n1b2 = mul i32 %n1b0, %n1b1"]
    expectedSSA rhs = ssaPrefix ++ ["  %n1b3 = mul i32 " <> rhs,
      "  %n1b4 = sub i32 %n1b2, %n1b3","  %n1b5 = add i32 0, 4294967295",
      "  %n1b6 = add i32 %n1b4, %n1b5","  ret i32 %n1b6","}"]
    badCases =
      [(fixture "(a*b)-(b*b)","s2:rLRG",UIntExtent 23 26 70 73 70 73,UIntExtent 24 25 71 72 71 72),
       (fixture "(b*b)-(a*b)","s2:rLLG",UIntExtent 17 20 64 67 64 67,UIntExtent 18 19 65 66 65 66),
       (fixture "(b*b)-(b*b)","s2:rLLG",UIntExtent 17 20 64 67 64 67,UIntExtent 18 19 65 66 65 66)]
    check target = case (compileRunnableForTarget target file first,
                          compileRunnableForTarget target file swapped,
                          compileRunnableForTarget target file shared,
                          compileN1BForTarget target file first,
                          compileN1BForTarget target file swapped,
                          compileN1BForTarget target file shared) of
      (Right one,Right two,Right three,Right oneSSA,Right twoSSA,Right threeSSA) ->
        let original = runnableSystemsArtifact one
            alternate = runnableSystemsArtifact two
            refusal (source,identity,extent,opExtent) =
              let value = 65537 * 65537
                  expected = RunnableClosedUIntError (ClosedUIntOperation identity extent opExtent
                    ClosedUIntMultiply 65537 65537 value (ClosedUIntResultOutOfRange 32 value))
              in compileRunnableForTarget target file source == Left expected
                && verifyRunnableSourceProjection file source original == Left expected
                && compileN1BForTarget target file source == Left expected
                && verifyN1BRaw target file source (n1bRaw oneSSA) == Left expected
            replay alternative = case (n1bRaw oneSSA,n1bRaw alternative) of
              (N1BRaw tag graph _ _ [src,_,_,_],
               N1BRaw otherTag otherGraph otherLLVM otherText [otherSrc,g,m,t]) ->
                tag == otherTag && src /= otherSrc && graph /= otherGraph
                  && verifyN1BRaw target file first
                       (N1BRaw tag otherGraph otherLLVM otherText [src,g,m,t]) == ssaRefusal
              _ -> False
        in all (arithResult high) [one,two,three]
          && systemsArtifactProgram original == systemsArtifactProgram alternate
          && selected original == [leftRow first 8,rightRow first 12 65535 65537]
          && selected alternate == [leftRow swapped 8,rightRow swapped 12 65537 65535]
          && all (\(source,runnable) -> verifyRunnableSourceProjection file source
               (runnableSystemsArtifact runnable) == Right ()) [(first,one),(swapped,two),(shared,three)]
          && all (\bad -> verifyRunnableSourceProjection file first bad == projectionRefusal)
               [replace 12 (leftRow first 12) original,
                replace 8 (rightRow first 8 65535 65537) original,
                replace 12 (rightRow first 12 65537 65535) original]
          && drop 2 (Text.lines (n1bLLVMText oneSSA)) == expectedSSA "%n1b0, %n1b1"
          && drop 2 (Text.lines (n1bLLVMText twoSSA)) == expectedSSA "%n1b1, %n1b0"
          && drop 2 (Text.lines (n1bLLVMText threeSSA)) == ssaPrefix ++
               ["  %n1b3 = sub i32 %n1b2, %n1b2","  %n1b4 = add i32 0, 4294967295",
                "  %n1b5 = add i32 %n1b3, %n1b4","  ret i32 %n1b5","}"]
          && all (\(source,ssa) -> verifyN1BRaw target file source (n1bRaw ssa) == Right ssa)
               [(first,oneSSA),(swapped,twoSSA),(shared,threeSSA)]
          && all replay [twoSSA,threeSSA] && all refusal badCases
      _ -> False

-- Subtraction is neither associative nor commutative. At the exact zero
-- boundary, the two distinct same-valued subtrahends must remain ordered
-- in a left-associated chain. In a right-associated chain the inner
-- difference is zero, not the final result. Moving either side by one
-- independently makes one grouping invalid while the other remains legal.
closedSubtractionAssociationBoundary :: Bool
closedSubtractionAssociationBoundary = all check supportedCompilerTargets
  where
    file = "closed-subtraction-association.phil"
    fixture a b c expression = arithSource
      ("let a=" <> a <> "; let b=" <> b <> "; let c=" <> c <> "; return " <> expression <> ";")
    high = "4294967294"
    half = "2147483647"
    baseline = fixture high half half
    flat = baseline "a-b-c"
    swapped = baseline "a-c-b"
    grouped = baseline "a-(b-c)"
    groupedSwapped = baseline "a-(c-b)"
    smaller = fixture "4294967293" half half
    unequal = fixture high "2147483646" half
    flatBody l r = ["  %n1b3 = sub i32 %n1b0, " <> l,
      "  %n1b4 = sub i32 %n1b3, " <> r]
    groupedBody l r = ["  %n1b3 = sub i32 " <> l <> ", " <> r,
      "  %n1b4 = sub i32 %n1b0, %n1b3"]
    ssa a b instructions = ["define i32 @main() {", "entry:",
      "  %n1b0 = add i32 0, " <> a, "  %n1b1 = add i32 0, " <> b,
      "  %n1b2 = add i32 0, " <> half] ++ instructions ++ ["  ret i32 %n1b4", "}"]
    flatSSA = ssa high half (flatBody "%n1b1" "%n1b2")
    swappedSSA = ssa high half (flatBody "%n1b2" "%n1b1")
    groupedSSA = ssa high half (groupedBody "%n1b1" "%n1b2")
    groupedSwappedSSA = ssa high half (groupedBody "%n1b2" "%n1b1")
    badOuter = RunnableClosedUIntError (ClosedUIntOperation "s3:r"
      (UIntExtent 21 26 91 96 91 96) (UIntExtent 24 25 94 95 94 95)
      ClosedUIntSubtract 2147483646 2147483647 (-1) (ClosedUIntResultOutOfRange 32 (-1)))
    badInner = RunnableClosedUIntError (ClosedUIntOperation "s3:rRG"
      (UIntExtent 24 27 94 97 94 97) (UIntExtent 25 26 95 96 95 96)
      ClosedUIntSubtract 2147483646 2147483647 (-1) (ClosedUIntResultOutOfRange 32 (-1)))
    negative = [(smaller "a-b-c",badOuter),(smaller "a-c-b",badOuter),
                (unequal "a-(b-c)",badInner)]
    use index identity extent name binder rhs = testRow index ("N",
      [identity,extent,name,binder,rhs,"source.value." <> name,"32",half])
    leftB = use 9 "s3:rLR" "23,24,93,94,93,94" "b" "b1:11" "s1:r"
    leftC = use 9 "s3:rLR" "23,24,93,94,93,94" "c" "b2:16" "s2:r"
    rightC = use 11 "s3:rR" "25,26,95,96,95,96" "c" "b2:16" "s2:r"
    rightB = use 11 "s3:rR" "25,26,95,96,95,96" "b" "b1:11" "s1:r"
    rows = stageTraceRelation . systemsArtifactStageContract
    selected artifact = [row | (i,row) <- zip [0 :: Int ..] (rows artifact), i `elem` [9,11]]
    replace l r = rebindStage (\stage -> stage
      {stageTraceRelation = zipWith (\i row -> case i of
        9 -> l
        11 -> r
        _ -> row) [0 :: Int ..] (stageTraceRelation stage)})
    projectionRefusal = Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
    ssaRefusal = Left (RunnableClosedUIntError
      (ClosedUIntShape "closed U32 SSA evidence differs from exact original source"))
    check target =
      case (compileRunnableForTarget target file flat,compileRunnableForTarget target file swapped,
            compileN1BForTarget target file flat,compileN1BForTarget target file swapped) of
        (Right one,Right two,Right oneSSA,Right twoSSA) ->
          let original = runnableSystemsArtifact one
              alternate = runnableSystemsArtifact two
              accepts (source,value,expectedSSA) = case
                (compileRunnableForTarget target file source, compileN1BForTarget target file source) of
                  (Right runnable,Right checked) -> arithResult value runnable
                    && verifyRunnableSourceProjection file source (runnableSystemsArtifact runnable) == Right ()
                    && drop 2 (Text.lines (n1bLLVMText checked)) == expectedSSA
                    && verifyN1BRaw target file source (n1bRaw checked) == Right checked
                  _ -> False
              refuses (source,expected) = compileRunnableForTarget target file source == Left expected
                && verifyRunnableSourceProjection file source original == Left expected
                && compileN1BForTarget target file source == Left expected
                && verifyN1BRaw target file source (n1bRaw oneSSA) == Left expected
          in all (arithResult 0) [one,two]
            && systemsArtifactProgram original == systemsArtifactProgram alternate
            && selected original == [leftB,rightC] && selected alternate == [leftC,rightB]
            && verifyRunnableSourceProjection file flat original == Right ()
            && verifyRunnableSourceProjection file swapped alternate == Right ()
            && all (\bad -> verifyRunnableSourceProjection file flat bad == projectionRefusal)
                 [replace leftC rightC original,replace leftB rightB original,replace leftC rightB original]
            && drop 2 (Text.lines (n1bLLVMText oneSSA)) == flatSSA
            && drop 2 (Text.lines (n1bLLVMText twoSSA)) == swappedSSA
            && verifyN1BRaw target file flat (n1bRaw oneSSA) == Right oneSSA
            && verifyN1BRaw target file swapped (n1bRaw twoSSA) == Right twoSSA
            && all accepts [(grouped,4294967294,groupedSSA),(groupedSwapped,4294967294,groupedSwappedSSA),
                 (smaller "a-(b-c)",4294967293,ssa "4294967293" half (groupedBody "%n1b1" "%n1b2")),
                 (unequal "a-b-c",1,ssa high "2147483646" (flatBody "%n1b1" "%n1b2")),
                 (unequal "a-(c-b)",4294967293,ssa high "2147483646" (groupedBody "%n1b2" "%n1b1"))]
            && all refuses negative
            && case (n1bRaw oneSSA,n1bRaw twoSSA) of
              (N1BRaw tag graph _ _ [src,_,_,_],
               N1BRaw otherTag otherGraph otherLLVM otherText [otherSrc,g,m,t]) ->
                tag == otherTag && src /= otherSrc && graph /= otherGraph
                  && verifyN1BRaw target file flat
                       (N1BRaw tag otherGraph otherLLVM otherText [src,g,m,t]) == ssaRefusal
              _ -> False
        _ -> False


-- Distributivity holds for unbounded integers, but is not a valid general
-- transformation of checked U32 expressions. Both products in the
-- distributed form fit at the exact boundary, and replacing one equal-
-- valued factor by another must still change its use and SSA register.
-- Increasing both minuends by one leaves the factored result unchanged
-- but makes the first distributed multiplication fail before subtraction.
closedDistributiveIntermediates :: Bool
closedDistributiveIntermediates = all check supportedCompilerTargets
  where
    file = "closed-distributive-intermediates.phil"
    fixture above expression = arithSource
      ("let a=" <> (if above then "65538" else "65537")
        <> "; let b=" <> (if above then "65537" else "65536")
        <> "; let c=65535; let d=65535; return " <> expression <> ";")
    distributed = fixture False "a*c-b*d"
    exchanged = fixture False "a*d-b*c"
    factored = fixture False "(a-b)*c"
    factoredAbove = fixture True "(a-b)*c"
    expectedSSA above instructions =
      [ "define i32 @main() {", "entry:"
      , "  %n1b0 = add i32 0, " <> (if above then "65538" else "65537")
      , "  %n1b1 = add i32 0, " <> (if above then "65537" else "65536")
      , "  %n1b2 = add i32 0, 65535"
      , "  %n1b3 = add i32 0, 65535"
      ] ++ instructions ++ ["}"]
    distribution lhs rhs =
      [ "  %n1b4 = mul i32 %n1b0, " <> lhs
      , "  %n1b5 = mul i32 %n1b1, " <> rhs
      , "  %n1b6 = sub i32 %n1b4, %n1b5"
      , "  ret i32 %n1b6" ]
    factorization =
      [ "  %n1b4 = sub i32 %n1b0, %n1b1"
      , "  %n1b5 = mul i32 %n1b4, %n1b2"
      , "  ret i32 %n1b5" ]
    rows = stageTraceRelation . systemsArtifactStageContract
    factorUse index identity extent name binder rhs = testRow index ("N",
      [identity,extent,name,binder,rhs,"source.value." <> name,"32","65535"])
    leftC = factorUse 11 "s4:rLR" "28,29,91,92,91,92" "c" "b2:16" "s2:r"
    leftD = factorUse 11 "s4:rLR" "28,29,91,92,91,92" "d" "b3:21" "s3:r"
    rightD = factorUse 14 "s4:rRR" "32,33,95,96,95,96" "d" "b3:21" "s3:r"
    rightC = factorUse 14 "s4:rRR" "32,33,95,96,95,96" "c" "b2:16" "s2:r"
    selected artifact = [row | (i,row) <- zip [0 :: Int ..] (rows artifact), i `elem` [11,14]]
    replace l r = rebindStage (\stage -> stage
      {stageTraceRelation = zipWith (\i row -> case i of
        11 -> l
        14 -> r
        _ -> row) [0 :: Int ..] (stageTraceRelation stage)})
    projectionRefusal = Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
    ssaRefusal = Left (RunnableClosedUIntError
      (ClosedUIntShape "closed U32 SSA evidence differs from exact original source"))
    range i j start end = UIntExtent i j start end start end
    operation identity extent opExtent op lhs rhs result = RunnableClosedUIntError
      (ClosedUIntOperation identity extent opExtent op lhs rhs result
        (ClosedUIntResultOutOfRange 32 result))
    negativeCases =
      [ (fixture True "a*c-b*d", operation "s4:rL"
          (range 26 29 89 92) (range 27 28 90 91)
          ClosedUIntMultiply 65538 65535 4295032830)
      , (fixture True "b*d-a*c", operation "s4:rR"
          (range 30 33 93 96) (range 31 32 94 95)
          ClosedUIntMultiply 65538 65535 4295032830)
      , (fixture False "b*d-a*c", operation "s4:r"
          (range 26 33 89 96) (range 29 30 92 93)
          ClosedUIntSubtract 4294901760 4294967295 (-65535)) ]
    check target =
      case (compileRunnableForTarget target file distributed,
            compileRunnableForTarget target file exchanged,
            compileN1BForTarget target file distributed,
            compileN1BForTarget target file exchanged) of
        (Right one,Right two,Right oneSSA,Right twoSSA) ->
          let original = runnableSystemsArtifact one
              alternate = runnableSystemsArtifact two
              refuses (source,expected) =
                compileRunnableForTarget target file source == Left expected
                  && verifyRunnableSourceProjection file source original == Left expected
                  && compileN1BForTarget target file source == Left expected
                  && verifyN1BRaw target file source (n1bRaw oneSSA) == Left expected
              factorCase (source,above) = case
                (compileRunnableForTarget target file source,compileN1BForTarget target file source) of
                  (Right runnable,Right ssa) -> arithResult 65535 runnable
                    && verifyRunnableSourceProjection file source (runnableSystemsArtifact runnable) == Right ()
                    && drop 2 (Text.lines (n1bLLVMText ssa)) == expectedSSA above factorization
                    && verifyN1BRaw target file source (n1bRaw ssa) == Right ssa
                  _ -> False
          in all (arithResult 65535) [one,two]
            && systemsArtifactProgram original == systemsArtifactProgram alternate
            && selected original == [leftC,rightD] && selected alternate == [leftD,rightC]
            && verifyRunnableSourceProjection file distributed original == Right ()
            && verifyRunnableSourceProjection file exchanged alternate == Right ()
            && all (\bad -> verifyRunnableSourceProjection file distributed bad == projectionRefusal)
                 [replace leftD rightD original,replace leftC rightC original,replace leftD rightC original]
            && drop 2 (Text.lines (n1bLLVMText oneSSA)) == expectedSSA False (distribution "%n1b2" "%n1b3")
            && drop 2 (Text.lines (n1bLLVMText twoSSA)) == expectedSSA False (distribution "%n1b3" "%n1b2")
            && verifyN1BRaw target file distributed (n1bRaw oneSSA) == Right oneSSA
            && verifyN1BRaw target file exchanged (n1bRaw twoSSA) == Right twoSSA
            && all factorCase [(factored,False),(factoredAbove,True)]
            && all refuses negativeCases
            && case (n1bRaw oneSSA,n1bRaw twoSSA) of
              (N1BRaw tag graph _ _ [src,_,_,_],
               N1BRaw otherTag otherGraph otherLLVM otherText [otherSrc,g,m,t]) ->
                tag == otherTag && src /= otherSrc && graph /= otherGraph
                  && verifyN1BRaw target file distributed
                       (N1BRaw tag otherGraph otherLLVM otherText [src,g,m,t]) == ssaRefusal
              _ -> False
        _ -> False


-- Renaming only the occupied fourth binder exposes its RHS in the original
-- environment. The previous alias c still points to a, not the fresh d or
-- the distinct, equal-valued b. A duplicate guard must precede even an
-- overflowing RHS; repairing only that guard must expose the exact left
-- addition, despite the compensating subtraction and the later return.
closedDuplicateRepairEnvironment :: Bool
closedDuplicateRepairEnvironment = all check supportedCompilerTargets
  where
    file = "closed-duplicate-repair-environment.phil"
    fixture binder rhs = arithSource
      ("let a=4294967295; let b=4294967295; let c=(a); let " <> binder
        <> "=" <> rhs <> "; return d-b;")
    good = fixture "d" "(c-1)+1"
    alternateSource = fixture "d" "(b-1)+1"
    expectedSSA root =
      [ "define i32 @main() {", "entry:"
      , "  %n1b0 = add i32 0, 4294967295"
      , "  %n1b1 = add i32 0, 4294967295"
      , "  %n1b2 = add i32 0, 1"
      , "  %n1b3 = sub i32 " <> root <> ", %n1b2"
      , "  %n1b4 = add i32 0, 1"
      , "  %n1b5 = add i32 %n1b3, %n1b4"
      , "  %n1b6 = sub i32 %n1b5, %n1b1"
      , "  ret i32 %n1b6", "}"
      ]
    overflow = ClosedUIntOperation "s3:rLG"
      (UIntExtent 26 29 84 87 84 87) (UIntExtent 27 28 85 86 85 86)
      ClosedUIntAdd 4294967295 1 4294967296 (ClosedUIntResultOutOfRange 32 4294967296)
    negative =
      [ (fixture "c" "(c-1)+1", ClosedUIntDuplicate "c")
      , (fixture "c" "(c+1)-1", ClosedUIntDuplicate "c")
      , (fixture "d" "(c+1)-1", overflow)
      , (fixture "d" "(b+1)-1", overflow)
      ]
    use name binder rhs root = testRow 9 ("N",
      ["s3:rLGL","26,27,84,85,84,85",name,binder,rhs,root,"32","4294967295"])
    oldAlias = use "c" "b2:16" "s2:r" "source.value.a"
    oldRoot = use "a" "b0:6" "s0:r" "source.value.a"
    equalRoot = use "b" "b1:11" "s1:r" "source.value.b"
    prior = testRow 8 ("L",["2","15,22,66,77,66,77","b2:16","16,17,70,71,70,71",
      "c","s2:r","alias","source.value.a","b0:6","32","4294967295"])
    fresh = testRow 15 ("L",["3","22,33,77,92,77,92","b3:23","23,24,81,82,81,82",
      "d","s3:r","define","source.value.d","","32","4294967295"])
    rows = stageTraceRelation . systemsArtifactStageContract
    replace row = rebindStage (\stage -> stage
      {stageTraceRelation = take 9 (stageTraceRelation stage) ++ [row]
        ++ drop 10 (stageTraceRelation stage)})
    projectionRefusal = Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
    ssaRefusal = Left (RunnableClosedUIntError
      (ClosedUIntShape "closed U32 SSA evidence differs from exact original source"))
    check target = case (compileRunnableForTarget target file good,
                          compileRunnableForTarget target file alternateSource,
                          compileN1BForTarget target file good,
                          compileN1BForTarget target file alternateSource) of
      (Right one,Right two,Right oneSSA,Right twoSSA) ->
        let original = runnableSystemsArtifact one
            alternate = runnableSystemsArtifact two
            refuses (source,detail) =
              let expected = RunnableClosedUIntError detail
              in compileRunnableForTarget target file source == Left expected
                && verifyRunnableSourceProjection file source original == Left expected
                && compileN1BForTarget target file source == Left expected
                && verifyN1BRaw target file source (n1bRaw oneSSA) == Left expected
        in arithResult 0 one && arithResult 0 two
          && systemsArtifactProgram original == systemsArtifactProgram alternate
          && all (\artifact -> take 1 (drop 8 (rows artifact)) == [prior]
               && take 1 (drop 15 (rows artifact)) == [fresh]) [original,alternate]
          && take 1 (drop 9 (rows original)) == [oldAlias]
          && take 1 (drop 9 (rows alternate)) == [equalRoot]
          && verifyRunnableSourceProjection file good original == Right ()
          && verifyRunnableSourceProjection file alternateSource alternate == Right ()
          && all (\bad -> verifyRunnableSourceProjection file good (replace bad original)
                == projectionRefusal) [oldRoot,equalRoot]
          && drop 2 (Text.lines (n1bLLVMText oneSSA)) == expectedSSA "%n1b0"
          && drop 2 (Text.lines (n1bLLVMText twoSSA)) == expectedSSA "%n1b1"
          && verifyN1BRaw target file good (n1bRaw oneSSA) == Right oneSSA
          && verifyN1BRaw target file alternateSource (n1bRaw twoSSA) == Right twoSSA
          && all refuses negative
          && case (n1bRaw oneSSA,n1bRaw twoSSA) of
            (N1BRaw tag graph _ _ [src,_,_,_],
             N1BRaw otherTag otherGraph otherLLVM otherText [otherSrc,g,m,t]) ->
              tag == otherTag && src /= otherSrc && graph /= otherGraph
                && verifyN1BRaw target file good
                     (N1BRaw tag otherGraph otherLLVM otherText [src,g,m,t]) == ssaRefusal
            _ -> False
      _ -> False


-- Factoring a checked sum of zero products can introduce an intermediate
-- range failure; the unfactored form still retains two distinct high-bit
-- binders. At the exact sum boundary, both forms must verify, with their
-- own ordered SSA. A one-valued factor exposes overflow in the unfactored
-- outer addition instead of in the factored right child.
closedAdditiveFactorizationBoundary :: Bool
closedAdditiveFactorizationBoundary = all check supportedCompilerTargets
  where
    file = "closed-additive-factorization.phil"
    fixture z a expression = arithSource
      ("let z=" <> z <> "; let a=" <> a
        <> "; let b=2147483648; return " <> expression <> ";")
    atBoundary = "2147483647"
    aboveBoundary = "2147483648"
    source = fixture "0" aboveBoundary "z*a+z*b"
    swapped = fixture "0" aboveBoundary "z*b+z*a"
    expectedSSA z a instructions =
      [ "define i32 @main() {", "entry:"
      , "  %n1b0 = add i32 0, " <> z
      , "  %n1b1 = add i32 0, " <> a
      , "  %n1b2 = add i32 0, 2147483648"
      ] ++ instructions ++ ["}"]
    distributed l r =
      [ "  %n1b3 = mul i32 %n1b0, " <> l
      , "  %n1b4 = mul i32 %n1b0, " <> r
      , "  %n1b5 = add i32 %n1b3, %n1b4"
      , "  ret i32 %n1b5" ]
    factored l r =
      [ "  %n1b3 = add i32 " <> l <> ", " <> r
      , "  %n1b4 = mul i32 %n1b0, %n1b3"
      , "  ret i32 %n1b4" ]
    good =
      [ (source,0,expectedSSA "0" aboveBoundary (distributed "%n1b1" "%n1b2"))
      , (swapped,0,expectedSSA "0" aboveBoundary (distributed "%n1b2" "%n1b1"))
      , (fixture "0" atBoundary "z*a+z*b",0,
          expectedSSA "0" atBoundary (distributed "%n1b1" "%n1b2"))
      , (fixture "0" atBoundary "z*(a+b)",0,
          expectedSSA "0" atBoundary (factored "%n1b1" "%n1b2"))
      , (fixture "1" atBoundary "z*(b+a)",4294967295,
          expectedSSA "1" atBoundary (factored "%n1b2" "%n1b1"))
      , (fixture "1" atBoundary "z*a+z*b",4294967295,
          expectedSSA "1" atBoundary (distributed "%n1b1" "%n1b2"))
      ]
    range i j start end = UIntExtent i j start end start end
    refusal site whole operator = RunnableClosedUIntError
      (ClosedUIntOperation site whole operator ClosedUIntAdd
        2147483648 2147483648 4294967296 (ClosedUIntResultOutOfRange 32 4294967296))
    negative =
      [ (fixture "0" aboveBoundary "z*(a+b)",
          refusal "s3:rRG" (range 24 27 85 88) (range 25 26 86 87))
      , (fixture "0" aboveBoundary "z*(b+a)",
          refusal "s3:rRG" (range 24 27 85 88) (range 25 26 86 87))
      , (fixture "1" aboveBoundary "z*a+z*b",
          refusal "s3:r" (range 21 28 82 89) (range 24 25 85 86))
      ]
    exercise target (src,value,expectedRows) =
      case (compileRunnableForTarget target file src,compileN1BForTarget target file src) of
        (Right one,Right ssa) -> arithResult value one
          && verifyRunnableSourceProjection file src (runnableSystemsArtifact one) == Right ()
          && drop 2 (Text.lines (n1bLLVMText ssa)) == expectedRows
          && verifyN1BRaw target file src (n1bRaw ssa) == Right ssa
        _ -> False
    check target =
      case (compileRunnableForTarget target file source,compileN1BForTarget target file source,
            compileRunnableForTarget target file swapped,compileN1BForTarget target file swapped) of
        (Right one,Right oneSSA,Right two,Right twoSSA) ->
          let original = runnableSystemsArtifact one
              alternate = runnableSystemsArtifact two
              rejects (bad,expected) =
                compileRunnableForTarget target file bad == Left expected
                  && verifyRunnableSourceProjection file bad original == Left expected
                  && compileN1BForTarget target file bad == Left expected
                  && verifyN1BRaw target file bad (n1bRaw oneSSA) == Left expected
          in all (exercise target) good && all rejects negative
            && systemsArtifactProgram original == systemsArtifactProgram alternate
            && verifyRunnableSourceProjection file source alternate ==
                 Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
            && case (n1bRaw oneSSA,n1bRaw twoSSA) of
              (N1BRaw tag graph _ _ [src,_,_,_],
               N1BRaw otherTag otherGraph otherLLVM otherText [otherSrc,g,m,t]) ->
                tag == otherTag && src /= otherSrc && graph /= otherGraph
                  && verifyN1BRaw target file source
                       (N1BRaw tag otherGraph otherLLVM otherText [src,g,m,t]) ==
                       Left (RunnableClosedUIntError
                         (ClosedUIntShape "closed U32 SSA evidence differs from exact original source"))
              _ -> False
        _ -> False


-- Multiplication is associative over integers, not over checked evaluation.
-- Equal-valued distinct roots multiplied by zero first can be reassociated
-- into an unrepresentable inner product. At 65535*65537 the exact maximum
-- product still passes, and both groupings must preserve the reached order.
closedMultiplicationAssociationBoundary :: Bool
closedMultiplicationAssociationBoundary = all check supportedCompilerTargets
  where
    file = "closed-multiplication-association.phil"
    fixture a b expression = arithSource
      ("let a=" <> a <> "; let b=" <> b <> "; let z=0; return " <> expression <> ";")
    above = fixture "65536" "65536"
    boundary = fixture "65535" "65537"
    first = above "a*(b*z)"
    second = above "b*(a*z)"
    ssa a b l r outerL outerR =
      [ "define i32 @main() {", "entry:"
      , "  %n1b0 = add i32 0, " <> a
      , "  %n1b1 = add i32 0, " <> b
      , "  %n1b2 = add i32 0, 0"
      , "  %n1b3 = mul i32 " <> l <> ", " <> r
      , "  %n1b4 = mul i32 " <> outerL <> ", " <> outerR
      , "  ret i32 %n1b4", "}" ]
    aReg = "%n1b0"
    bReg = "%n1b1"
    zReg = "%n1b2"
    innerReg = "%n1b3"
    good =
      [ (first, ssa "65536" "65536" bReg zReg aReg innerReg)
      , (second, ssa "65536" "65536" aReg zReg bReg innerReg)
      , (above "z*a*b", ssa "65536" "65536" zReg aReg innerReg bReg)
      , (boundary "(a*b)*z", ssa "65535" "65537" aReg bReg innerReg zReg)
      , (boundary "z*(a*b)", ssa "65535" "65537" aReg bReg zReg innerReg)
      , (boundary "a*(b*z)", ssa "65535" "65537" bReg zReg aReg innerReg) ]
    extent i j start end = UIntExtent i j start end start end
    refusal site whole operator = RunnableClosedUIntError
      (ClosedUIntOperation site whole operator ClosedUIntMultiply
        65536 65536 4294967296 (ClosedUIntResultOutOfRange 32 4294967296))
    negative =
      [ (above "a*b*z", refusal "s3:rL" (extent 21 24 72 75) (extent 22 23 73 74))
      , (above "(a*b)*z", refusal "s3:rLG" (extent 22 25 73 76) (extent 23 24 74 75))
      , (above "z*(a*b)", refusal "s3:rRG" (extent 24 27 75 78) (extent 25 26 76 77)) ]
    accepts target (source,expectedSSA) =
      case (compileRunnableForTarget target file source,compileN1BForTarget target file source) of
        (Right one,Right checked) -> arithResult 0 one
          && verifyRunnableSourceProjection file source (runnableSystemsArtifact one) == Right ()
          && drop 2 (Text.lines (n1bLLVMText checked)) == expectedSSA
          && verifyN1BRaw target file source (n1bRaw checked) == Right checked
        _ -> False
    check target =
      case (compileRunnableForTarget target file first,compileN1BForTarget target file first,
            compileRunnableForTarget target file second,compileN1BForTarget target file second) of
        (Right one,Right oneSSA,Right two,Right twoSSA) ->
          let original = runnableSystemsArtifact one
              alternate = runnableSystemsArtifact two
              rejects (source,expected) =
                compileRunnableForTarget target file source == Left expected
                  && verifyRunnableSourceProjection file source original == Left expected
                  && compileN1BForTarget target file source == Left expected
                  && verifyN1BRaw target file source (n1bRaw oneSSA) == Left expected
          in all (accepts target) good && all rejects negative
            && systemsArtifactProgram original == systemsArtifactProgram alternate
            && verifyRunnableSourceProjection file first alternate ==
                 Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
            && case (n1bRaw oneSSA,n1bRaw twoSSA) of
              (N1BRaw tag graph _ _ [src,_,_,_],
               N1BRaw otherTag otherGraph otherLLVM otherText [otherSrc,g,m,t]) ->
                tag == otherTag && src /= otherSrc && graph /= otherGraph
                  && verifyN1BRaw target file first
                       (N1BRaw tag otherGraph otherLLVM otherText [src,g,m,t]) ==
                       Left (RunnableClosedUIntError
                         (ClosedUIntShape "closed U32 SSA evidence differs from exact original source"))
              _ -> False
        _ -> False


-- Regrouping a+b-c to a+(b-c) can avoid an overflow or introduce an
-- underflow. Both complete mathematical results fit. When b and c are
-- distinct equal-valued bindings, swapping their reads must also remain
-- visible in the checked SSA and source projection.
closedMixedAdditiveRegrouping :: Bool
closedMixedAdditiveRegrouping = all check supportedCompilerTargets
  where
    file = "closed-mixed-additive-regrouping.phil"
    fixture a b c expression = arithSource
      ("let a=" <> a <> "; let b=" <> b <> "; let c=" <> c
        <> "; return " <> expression <> ";")
    high = "4294967295"
    below = "4294967294"
    unitLiteral = "0000000001"
    zero = "0000000000"
    same a = fixture a unitLiteral unitLiteral
    unequal = fixture high zero unitLiteral
    first = same high "a+(b-c)"
    second = same high "a+(c-b)"
    aReg = "%n1b0"
    bReg = "%n1b1"
    cReg = "%n1b2"
    innerReg = "%n1b3"
    ssa a b instructions =
      [ "define i32 @main() {", "entry:"
      , "  %n1b0 = add i32 0, " <> a
      , "  %n1b1 = add i32 0, " <> b
      , "  %n1b2 = add i32 0, 1"
      ] ++ instructions ++ ["  ret i32 %n1b4", "}"]
    left l r =
      [ "  %n1b3 = add i32 " <> aReg <> ", " <> l
      , "  %n1b4 = sub i32 " <> innerReg <> ", " <> r ]
    right l r =
      [ "  %n1b3 = sub i32 " <> l <> ", " <> r
      , "  %n1b4 = add i32 " <> aReg <> ", " <> innerReg ]
    good =
      [ (first,4294967295,ssa high "1" (right bReg cReg))
      , (second,4294967295,ssa high "1" (right cReg bReg))
      , (same below "a+b-c",4294967294,ssa below "1" (left bReg cReg))
      , (same below "a+(b-c)",4294967294,ssa below "1" (right bReg cReg))
      , (same below "(a+c)-b",4294967294,ssa below "1" (left cReg bReg))
      , (unequal "a+b-c",4294967294,ssa high "0" (left bReg cReg)) ]
    extent i j start end = UIntExtent i j start end start end
    refusal site whole operator op lhs rhs result = RunnableClosedUIntError
      (ClosedUIntOperation site whole operator op lhs rhs result
        (ClosedUIntResultOutOfRange 32 result))
    negative =
      [ (same high "a+b-c",refusal "s3:rL" (extent 21 24 91 94)
          (extent 22 23 92 93) ClosedUIntAdd 4294967295 1 4294967296)
      , (same high "(a+c)-b",refusal "s3:rLG" (extent 22 25 92 95)
          (extent 23 24 93 94) ClosedUIntAdd 4294967295 1 4294967296)
      , (unequal "a+(b-c)",refusal "s3:rRG" (extent 24 27 94 97)
          (extent 25 26 95 96) ClosedUIntSubtract 0 1 (-1)) ]
    accepts target (source,value,expectedSSA) =
      case (compileRunnableForTarget target file source,compileN1BForTarget target file source) of
        (Right one,Right checked) -> arithResult value one
          && verifyRunnableSourceProjection file source (runnableSystemsArtifact one) == Right ()
          && drop 2 (Text.lines (n1bLLVMText checked)) == expectedSSA
          && verifyN1BRaw target file source (n1bRaw checked) == Right checked
        _ -> False
    check target =
      case (compileRunnableForTarget target file first,compileN1BForTarget target file first,
            compileRunnableForTarget target file second,compileN1BForTarget target file second) of
        (Right one,Right oneSSA,Right two,Right twoSSA) ->
          let original = runnableSystemsArtifact one
              alternate = runnableSystemsArtifact two
              rejects (source,expected) =
                compileRunnableForTarget target file source == Left expected
                  && verifyRunnableSourceProjection file source original == Left expected
                  && compileN1BForTarget target file source == Left expected
                  && verifyN1BRaw target file source (n1bRaw oneSSA) == Left expected
          in all (accepts target) good && all rejects negative
            && systemsArtifactProgram original == systemsArtifactProgram alternate
            && verifyRunnableSourceProjection file first alternate ==
                 Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
            && case (n1bRaw oneSSA,n1bRaw twoSSA) of
              (N1BRaw tag graph _ _ [src,_,_,_],
               N1BRaw otherTag otherGraph otherLLVM otherText [otherSrc,g,m,t]) ->
                tag == otherTag && src /= otherSrc && graph /= otherGraph
                  && verifyN1BRaw target file first
                       (N1BRaw tag otherGraph otherLLVM otherText [src,g,m,t]) ==
                       Left (RunnableClosedUIntError
                         (ClosedUIntShape "closed U32 SSA evidence differs from exact original source"))
              _ -> False
        _ -> False


-- Distribution over subtraction need not preserve definedness: when the
-- factor is zero, both products are valid even if the difference of the
-- original operands is negative. Factoring may introduce that underflow;
-- a nonzero factor also moves the refusal to the outer subtraction.
-- At equality retain the two distinct high-bit roots in source and SSA.
closedZeroFactorSubtraction :: Bool
closedZeroFactorSubtraction = all check supportedCompilerTargets
  where
    file = "closed-zero-factor-subtraction.phil"
    lower = "2147483647"
    upper = "2147483648"
    fixture z a expression = arithSource
      ("let z=" <> z <> "; let a=" <> a
        <> "; let b=2147483648; return " <> expression <> ";")
    first = fixture "0" upper "z*a-z*b"
    second = fixture "0" upper "z*b-z*a"
    ssa z a instructions =
      [ "define i32 @main() {", "entry:"
      , "  %n1b0 = add i32 0, " <> z
      , "  %n1b1 = add i32 0, " <> a
      , "  %n1b2 = add i32 0, 2147483648"
      ] ++ instructions ++ ["}"]
    distributed l r =
      [ "  %n1b3 = mul i32 %n1b0, " <> l
      , "  %n1b4 = mul i32 %n1b0, " <> r
      , "  %n1b5 = sub i32 %n1b3, %n1b4"
      , "  ret i32 %n1b5" ]
    factored l r =
      [ "  %n1b3 = sub i32 " <> l <> ", " <> r
      , "  %n1b4 = mul i32 %n1b0, %n1b3"
      , "  ret i32 %n1b4" ]
    aReg = "%n1b1"
    bReg = "%n1b2"
    positive =
      [ (first,0,ssa "0" upper (distributed aReg bReg))
      , (second,0,ssa "0" upper (distributed bReg aReg))
      , (fixture "0" lower "z*a-z*b",0,ssa "0" lower (distributed aReg bReg))
      , (fixture "0" lower "z*(b-a)",0,ssa "0" lower (factored bReg aReg))
      , (fixture "0" upper "z*(a-b)",0,ssa "0" upper (factored aReg bReg))
      , (fixture "1" lower "z*b-z*a",1,ssa "1" lower (distributed bReg aReg))
      , (fixture "1" lower "z*(b-a)",1,ssa "1" lower (factored bReg aReg)) ]
    extent i j start end = UIntExtent i j start end start end
    refusal site whole operator = RunnableClosedUIntError
      (ClosedUIntOperation site whole operator ClosedUIntSubtract
        2147483647 2147483648 (-1) (ClosedUIntResultOutOfRange 32 (-1)))
    negative =
      [ (fixture "0" lower "z*(a-b)",
          refusal "s3:rRG" (extent 24 27 85 88) (extent 25 26 86 87))
      , (fixture "0" lower "(a-b)*z",
          refusal "s3:rLG" (extent 22 25 83 86) (extent 23 24 84 85))
      , (fixture "1" lower "z*a-z*b",
          refusal "s3:r" (extent 21 28 82 89) (extent 24 25 85 86)) ]
    accepts target (source,value,expectedRows) =
      case (compileRunnableForTarget target file source,compileN1BForTarget target file source) of
        (Right one,Right checked) -> arithResult value one
          && verifyRunnableSourceProjection file source (runnableSystemsArtifact one) == Right ()
          && drop 2 (Text.lines (n1bLLVMText checked)) == expectedRows
          && verifyN1BRaw target file source (n1bRaw checked) == Right checked
        _ -> False
    check target =
      case (compileRunnableForTarget target file first,compileN1BForTarget target file first,
            compileRunnableForTarget target file second,compileN1BForTarget target file second) of
        (Right one,Right oneSSA,Right two,Right twoSSA) ->
          let original = runnableSystemsArtifact one
              alternate = runnableSystemsArtifact two
              rejects (source,expected) =
                compileRunnableForTarget target file source == Left expected
                  && verifyRunnableSourceProjection file source original == Left expected
                  && compileN1BForTarget target file source == Left expected
                  && verifyN1BRaw target file source (n1bRaw oneSSA) == Left expected
          in all (accepts target) positive && all rejects negative
            && systemsArtifactProgram original == systemsArtifactProgram alternate
            && verifyRunnableSourceProjection file first alternate ==
                 Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
            && case (n1bRaw oneSSA,n1bRaw twoSSA) of
              (N1BRaw tag graph _ _ [src,_,_,_],
               N1BRaw otherTag otherGraph otherLLVM otherText [otherSrc,g,m,t]) ->
                tag == otherTag && src /= otherSrc && graph /= otherGraph
                  && verifyN1BRaw target file first
                       (N1BRaw tag otherGraph otherLLVM otherText [src,g,m,t]) ==
                       Left (RunnableClosedUIntError
                         (ClosedUIntShape "closed U32 SSA evidence differs from exact original source"))
              _ -> False
        _ -> False


-- Factoring a difference of squares is not a generally defined U32
-- rewrite: the squared operands may overflow even though both factors
-- and their product fit. A computed zero difference cannot suppress an
-- overflowing sum. At equality the two square roots must remain distinct.
closedDifferenceOfSquares :: Bool
closedDifferenceOfSquares = all check supportedCompilerTargets
  where
    file = "closed-difference-of-squares.phil"
    small = "65535"
    large = "65536"
    maximumWord = "4294967295"
    pad = Text.justifyRight 10 '0'
    fixture a b expression = arithSource
      ("let a=" <> pad a <> "; let b=" <> pad b <> "; return " <> expression <> ";")
    first = fixture small small "a*a-b*b"
    second = fixture small small "b*b-a*a"
    ssa a b instructions =
      [ "define i32 @main() {", "entry:"
      , "  %n1b0 = add i32 0, " <> a
      , "  %n1b1 = add i32 0, " <> b
      ] ++ instructions ++ ["  ret i32 %n1b4", "}"]
    squares l r =
      [ "  %n1b2 = mul i32 " <> l <> ", " <> l
      , "  %n1b3 = mul i32 " <> r <> ", " <> r
      , "  %n1b4 = sub i32 %n1b2, %n1b3" ]
    factors l r =
      [ "  %n1b2 = sub i32 " <> l <> ", " <> r
      , "  %n1b3 = add i32 " <> l <> ", " <> r
      , "  %n1b4 = mul i32 %n1b2, %n1b3" ]
    aReg = "%n1b0"
    bReg = "%n1b1"
    positive =
      [ (first,0,ssa small small (squares aReg bReg))
      , (second,0,ssa small small (squares bReg aReg))
      , (fixture small small "(a-b)*(a+b)",0,ssa small small (factors aReg bReg))
      , (fixture large small "(a-b)*(a+b)",131071,ssa large small (factors aReg bReg))
      , (fixture large large "(a-b)*(a+b)",0,ssa large large (factors aReg bReg))
      , (fixture small "65534" "a*a-b*b",131069,ssa small "65534" (squares aReg bReg))
      , (fixture small "65534" "(a-b)*(a+b)",131069,ssa small "65534" (factors aReg bReg)) ]
    extent i j start end = UIntExtent i j start end start end
    refusal site whole operator op lhs rhs result = RunnableClosedUIntError
      (ClosedUIntOperation site whole operator op lhs rhs result
        (ClosedUIntResultOutOfRange 32 result))
    leftSquare = refusal "s2:rL" (extent 16 19 73 76) (extent 17 18 74 75)
      ClosedUIntMultiply 65536 65536 4294967296
    rightSquare = refusal "s2:rR" (extent 20 23 77 80) (extent 21 22 78 79)
      ClosedUIntMultiply 65536 65536 4294967296
    negative =
      [ (fixture large small "a*a-b*b",leftSquare)
      , (fixture large small "b*b-a*a",rightSquare)
      , (fixture large large "a*a-b*b",leftSquare)
      , (fixture large small "(b-a)*(b+a)",
          refusal "s2:rLG" (extent 17 20 74 77) (extent 18 19 75 76)
            ClosedUIntSubtract 65535 65536 (-1))
      , (fixture maximumWord maximumWord "(a-b)*(a+b)",
          refusal "s2:rRG" (extent 23 26 80 83) (extent 24 25 81 82)
            ClosedUIntAdd 4294967295 4294967295 8589934590)
      , (fixture maximumWord maximumWord "(a+b)*(a-b)",
          refusal "s2:rLG" (extent 17 20 74 77) (extent 18 19 75 76)
            ClosedUIntAdd 4294967295 4294967295 8589934590) ]
    accepts target (source,value,expectedRows) =
      case (compileRunnableForTarget target file source,compileN1BForTarget target file source) of
        (Right one,Right checked) -> arithResult value one
          && verifyRunnableSourceProjection file source (runnableSystemsArtifact one) == Right ()
          && drop 2 (Text.lines (n1bLLVMText checked)) == expectedRows
          && verifyN1BRaw target file source (n1bRaw checked) == Right checked
        _ -> False
    check target =
      case (compileRunnableForTarget target file first,compileN1BForTarget target file first,
            compileRunnableForTarget target file second,compileN1BForTarget target file second) of
        (Right one,Right oneSSA,Right two,Right twoSSA) ->
          let original = runnableSystemsArtifact one
              alternate = runnableSystemsArtifact two
              rejects (source,expected) =
                compileRunnableForTarget target file source == Left expected
                  && verifyRunnableSourceProjection file source original == Left expected
                  && compileN1BForTarget target file source == Left expected
                  && verifyN1BRaw target file source (n1bRaw oneSSA) == Left expected
          in all (accepts target) positive && all rejects negative
            && systemsArtifactProgram original == systemsArtifactProgram alternate
            && verifyRunnableSourceProjection file first alternate ==
                 Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
            && case (n1bRaw oneSSA,n1bRaw twoSSA) of
              (N1BRaw tag graph _ _ [src,_,_,_],
               N1BRaw otherTag otherGraph otherLLVM otherText [otherSrc,g,m,t]) ->
                tag == otherTag && src /= otherSrc && graph /= otherGraph
                  && verifyN1BRaw target file first
                       (N1BRaw tag otherGraph otherLLVM otherText [src,g,m,t]) ==
                       Left (RunnableClosedUIntError
                         (ClosedUIntShape "closed U32 SSA evidence differs from exact original source"))
              _ -> False
        _ -> False

-- Telescoping differences preserve the mathematical endpoint result only
-- when the middle value is between the endpoints. Checked U32 must reject
-- either underflow even if the simplified endpoint subtraction would fit.
-- Equal middle/end binders are independently named, not interchangeable.
closedTelescopingDifferences :: Bool
closedTelescopingDifferences = all check supportedCompilerTargets
  where
    file = "closed-telescoping-differences.phil"
    fixture a b c expression = arithSource
      ("let a=" <> pad a <> "; let b=" <> pad b <> "; let c=" <> pad c
        <> "; return " <> expression <> ";")
    pad = Text.justifyRight 10 '0'
    maximumWord = "4294967295"
    flat = "(a-b)+(b-c)"
    swapped = "(a-c)+(c-b)"
    first = fixture maximumWord "0" "0" flat
    second = fixture maximumWord "0" "0" swapped
    prefix a b c =
      [ "define i32 @main() {", "entry:"
      , "  %n1b0 = add i32 0, " <> a
      , "  %n1b1 = add i32 0, " <> b
      , "  %n1b2 = add i32 0, " <> c ]
    ssa a b c middle endpoint = prefix a b c ++
      [ "  %n1b3 = sub i32 %n1b0, " <> middle
      , "  %n1b4 = sub i32 " <> middle <> ", " <> endpoint
      , "  %n1b5 = add i32 %n1b3, %n1b4"
      , "  ret i32 %n1b5", "}" ]
    simplified a b c = prefix a b c ++
      [ "  %n1b3 = sub i32 %n1b0, %n1b2", "  ret i32 %n1b3", "}" ]
    positive =
      [ (first,4294967295,ssa maximumWord "0" "0" "%n1b1" "%n1b2")
      , (second,4294967295,ssa maximumWord "0" "0" "%n1b2" "%n1b1")
      , (fixture maximumWord "2147483648" "0" flat,4294967295,
          ssa maximumWord "2147483648" "0" "%n1b1" "%n1b2")
      , (fixture "10" "11" "9" "a-c",1,simplified "10" "11" "9")
      , (fixture "10" "8" "9" "a-c",1,simplified "10" "8" "9")
      , (fixture "10" "9" "9" flat,1,ssa "10" "9" "9" "%n1b1" "%n1b2") ]
    extent i j start end = UIntExtent i j start end start end
    refusal site whole operator lhs rhs = RunnableClosedUIntError
      (ClosedUIntOperation site whole operator ClosedUIntSubtract lhs rhs (lhs-rhs)
        (ClosedUIntResultOutOfRange 32 (lhs-rhs)))
    leftUnderflow = refusal "s3:rLG" (extent 22 25 92 95) (extent 23 24 93 94)
    rightUnderflow = refusal "s3:rRG" (extent 28 31 98 101) (extent 29 30 99 100)
    negative =
      [ (fixture "10" "11" "9" flat,leftUnderflow 10 11)
      , (fixture "10" "8" "9" flat,rightUnderflow 8 9)
      , (fixture "8" "9" "10" flat,leftUnderflow 8 9)
      , (fixture "8" "9" "10" "(b-c)+(a-b)",leftUnderflow 9 10) ]
    accepts target (source,value,expectedRows) =
      case (compileRunnableForTarget target file source, compileN1BForTarget target file source) of
        (Right runnable,Right checked) -> arithResult value runnable
          && verifyRunnableSourceProjection file source (runnableSystemsArtifact runnable) == Right ()
          && drop 2 (Text.lines (n1bLLVMText checked)) == expectedRows
          && verifyN1BRaw target file source (n1bRaw checked) == Right checked
        _ -> False
    check target =
      case (compileRunnableForTarget target file first,compileN1BForTarget target file first,
            compileRunnableForTarget target file second,compileN1BForTarget target file second) of
        (Right one,Right oneSSA,Right two,Right twoSSA) ->
          let original = runnableSystemsArtifact one
              alternate = runnableSystemsArtifact two
              rejects (source,expected) =
                compileRunnableForTarget target file source == Left expected
                  && verifyRunnableSourceProjection file source original == Left expected
                  && compileN1BForTarget target file source == Left expected
                  && verifyN1BRaw target file source (n1bRaw oneSSA) == Left expected
          in all (accepts target) positive && all rejects negative
            && systemsArtifactProgram original == systemsArtifactProgram alternate
            && verifyRunnableSourceProjection file first alternate ==
                 Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
            && case (n1bRaw oneSSA,n1bRaw twoSSA) of
              (N1BRaw tag graph _ _ [src,_,_,_],
               N1BRaw otherTag otherGraph otherLLVM otherText [otherSrc,g,m,t]) ->
                tag == otherTag && src /= otherSrc && graph /= otherGraph
                  && verifyN1BRaw target file first
                       (N1BRaw tag otherGraph otherLLVM otherText [src,g,m,t]) ==
                       Left (RunnableClosedUIntError
                         (ClosedUIntShape "closed U32 SSA evidence differs from exact original source"))
              _ -> False
        _ -> False


-- Cancelling a common addend from (a+b)-(a+c) is valid over the integers,
-- not a license to discard either checked sum. Even when the simplified
-- difference fits, the left sum can overflow; with a smaller left sum, the
-- right sum must be checked before the outer subtraction can underflow.
-- At equality, b and c remain separate definitions and ordered SSA reads.
closedCommonAddendCancellation :: Bool
closedCommonAddendCancellation = all check supportedCompilerTargets
  where
    file = "closed-common-addend-cancellation.phil"
    fixture a b c expression = arithSource
      ("let a=" <> pad a <> "; let b=" <> pad b <> "; let c=" <> pad c
        <> "; return " <> expression <> ";")
    pad = Text.justifyRight 10 '0'
    high = "2147483648"
    below = "2147483647"
    ordinary = "(a+b)-(a+c)"
    swapped = "(a+c)-(a+b)"
    first = fixture high below below ordinary
    second = fixture high below below swapped
    prefix a b c =
      [ "define i32 @main() {", "entry:"
      , "  %n1b0 = add i32 0, " <> a
      , "  %n1b1 = add i32 0, " <> b
      , "  %n1b2 = add i32 0, " <> c ]
    ssa a b c lhs rhs = prefix a b c ++
      [ "  %n1b3 = add i32 %n1b0, " <> lhs
      , "  %n1b4 = add i32 %n1b0, " <> rhs
      , "  %n1b5 = sub i32 %n1b3, %n1b4"
      , "  ret i32 %n1b5", "}" ]
    simplified a b c = prefix a b c ++
      [ "  %n1b3 = sub i32 %n1b1, %n1b2", "  ret i32 %n1b3", "}" ]
    positive =
      [ (first,0,ssa high below below "%n1b1" "%n1b2")
      , (second,0,ssa high below below "%n1b2" "%n1b1")
      , (fixture "4294967294" "1" "0" ordinary,1,
          ssa "4294967294" "1" "0" "%n1b1" "%n1b2")
      , (fixture high high below "b-c",1,simplified high high below)
      , (fixture high high high "b-c",0,simplified high high high) ]
    extent i j start end = UIntExtent i j start end start end
    refusal site whole operator op lhs rhs result = RunnableClosedUIntError
      (ClosedUIntOperation site whole operator op lhs rhs result
        (ClosedUIntResultOutOfRange 32 result))
    leftOverflow = refusal "s3:rLG" (extent 22 25 92 95) (extent 23 24 93 94)
      ClosedUIntAdd 2147483648 2147483648 4294967296
    rightOverflow = refusal "s3:rRG" (extent 28 31 98 101) (extent 29 30 99 100)
      ClosedUIntAdd 2147483648 2147483648 4294967296
    outerUnderflow = refusal "s3:r" (extent 21 32 91 102) (extent 26 27 96 97)
      ClosedUIntSubtract 2147483647 2147483648 (-1)
    negative =
      [ (fixture high high below ordinary,leftOverflow)
      , (fixture high high below swapped,rightOverflow)
      , (fixture high below high ordinary,rightOverflow)
      , (fixture high high high ordinary,leftOverflow)
      , (fixture below "0" "1" ordinary,outerUnderflow) ]
    accepts target (source,value,expectedRows) =
      case (compileRunnableForTarget target file source,compileN1BForTarget target file source) of
        (Right runnable,Right checked) -> arithResult value runnable
          && verifyRunnableSourceProjection file source (runnableSystemsArtifact runnable) == Right ()
          && drop 2 (Text.lines (n1bLLVMText checked)) == expectedRows
          && verifyN1BRaw target file source (n1bRaw checked) == Right checked
        _ -> False
    check target =
      case (compileRunnableForTarget target file first,compileN1BForTarget target file first,
            compileRunnableForTarget target file second,compileN1BForTarget target file second) of
        (Right one,Right oneSSA,Right two,Right twoSSA) ->
          let original = runnableSystemsArtifact one
              alternate = runnableSystemsArtifact two
              rejects (source,expected) =
                compileRunnableForTarget target file source == Left expected
                  && verifyRunnableSourceProjection file source original == Left expected
                  && compileN1BForTarget target file source == Left expected
                  && verifyN1BRaw target file source (n1bRaw oneSSA) == Left expected
          in all (accepts target) positive && all rejects negative
            && systemsArtifactProgram original == systemsArtifactProgram alternate
            && verifyRunnableSourceProjection file first alternate ==
                 Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
            && case (n1bRaw oneSSA,n1bRaw twoSSA) of
              (N1BRaw tag graph _ _ [src,_,_,_],
               N1BRaw otherTag otherGraph otherLLVM otherText [otherSrc,g,m,t]) ->
                tag == otherTag && src /= otherSrc && graph /= otherGraph
                  && verifyN1BRaw target file first
                       (N1BRaw tag otherGraph otherLLVM otherText [src,g,m,t]) ==
                       Left (RunnableClosedUIntError
                         (ClosedUIntShape "closed U32 SSA evidence differs from exact original source"))
              _ -> False
        _ -> False


-- A let RHS is checked in the environment *before* that let is introduced.
-- A zero left factor does not make a self-reference or forward reference
-- legal. Conversely, an overflowing left subtree must be refused before
-- consulting the unbound right operand. Retain the distinct equal roots
-- and a subsequent alias when the same RHS is repaired to a legal read.
closedRhsBindingFrontier :: Bool
closedRhsBindingFrontier = all check supportedCompilerTargets
  where
    file = "closed-rhs-binding-frontier.phil"
    fixture expression = arithSource
      ("let a=4294967295; let b=4294967295; let c=" <> expression
        <> "; let d=c; return d;")
    first = fixture "(a-b)*a"
    second = fixture "(b-a)*b"
    expectedSSA lhs rhs factor =
      [ "define i32 @main() {", "entry:"
      , "  %n1b0 = add i32 0, 4294967295"
      , "  %n1b1 = add i32 0, 4294967295"
      , "  %n1b2 = sub i32 " <> lhs <> ", " <> rhs
      , "  %n1b3 = mul i32 %n1b2, " <> factor
      , "  ret i32 %n1b3", "}" ]
    overflow = ClosedUIntOperation "s2:rLG"
      (UIntExtent 19 22 73 76 73 76) (UIntExtent 20 21 74 75 74 75)
      ClosedUIntAdd 4294967295 1 4294967296
      (ClosedUIntResultOutOfRange 32 4294967296)
    negative =
      [ (fixture "(a-b)*c",ClosedUIntUnbound "s2:rR" "c")
      , (fixture "(a-b)*d",ClosedUIntUnbound "s2:rR" "d")
      , (fixture "(c-a)*b",ClosedUIntUnbound "s2:rLGL" "c")
      , (fixture "(a+1)*c",overflow)
      , (fixture "c*(a+1)",ClosedUIntUnbound "s2:rL" "c")
      , (fixture "d*(a+1)",ClosedUIntUnbound "s2:rL" "d") ]
    check target =
      case (compileRunnableForTarget target file first,compileN1BForTarget target file first,
            compileRunnableForTarget target file second,compileN1BForTarget target file second) of
        (Right one,Right oneSSA,Right two,Right twoSSA) ->
          let original = runnableSystemsArtifact one
              alternate = runnableSystemsArtifact two
              rejects (source,detail) =
                let expected = RunnableClosedUIntError detail
                in compileRunnableForTarget target file source == Left expected
                  && verifyRunnableSourceProjection file source original == Left expected
                  && compileN1BForTarget target file source == Left expected
                  && verifyN1BRaw target file source (n1bRaw oneSSA) == Left expected
          in all (arithResult 0) [one,two]
            && systemsArtifactProgram original == systemsArtifactProgram alternate
            && verifyRunnableSourceProjection file first original == Right ()
            && verifyRunnableSourceProjection file second alternate == Right ()
            && verifyRunnableSourceProjection file first alternate ==
                 Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
            && drop 2 (Text.lines (n1bLLVMText oneSSA)) == expectedSSA "%n1b0" "%n1b1" "%n1b0"
            && drop 2 (Text.lines (n1bLLVMText twoSSA)) == expectedSSA "%n1b1" "%n1b0" "%n1b1"
            && verifyN1BRaw target file first (n1bRaw oneSSA) == Right oneSSA
            && verifyN1BRaw target file second (n1bRaw twoSSA) == Right twoSSA
            && all rejects negative
            && case (n1bRaw oneSSA,n1bRaw twoSSA) of
              (N1BRaw tag graph _ _ [src,_,_,_],
               N1BRaw otherTag otherGraph otherLLVM otherText [otherSrc,g,m,t]) ->
                tag == otherTag && src /= otherSrc && graph /= otherGraph
                  && verifyN1BRaw target file first
                       (N1BRaw tag otherGraph otherLLVM otherText [src,g,m,t]) ==
                       Left (RunnableClosedUIntError
                         (ClosedUIntShape "closed U32 SSA evidence differs from exact original source"))
              _ -> False
        _ -> False


-- Unlike the zero-factor distribution case, a positive common multiplier
-- makes the two expanded products independently range-limited. Their
-- difference can fit even when one or both products do not. At the exact
-- product maximum the two equal-valued roots still have distinct SSA reads.
closedCommonMultiplierCancellation :: Bool
closedCommonMultiplierCancellation = all check supportedCompilerTargets
  where
    file = "closed-common-multiplier-cancellation.phil"
    fixture b c expression = arithSource
      ("let a=0000065535; let b=" <> pad b <> "; let c=" <> pad c
        <> "; return " <> expression <> ";")
    pad = Text.justifyRight 10 '0'
    maximumFactor = "65537"
    above = "65538"
    expanded = "(a*b)-(a*c)"
    swapped = "(a*c)-(a*b)"
    factored = "a*(b-c)"
    first = fixture maximumFactor maximumFactor expanded
    second = fixture maximumFactor maximumFactor swapped
    prefix b c =
      [ "define i32 @main() {", "entry:"
      , "  %n1b0 = add i32 0, 65535"
      , "  %n1b1 = add i32 0, " <> b
      , "  %n1b2 = add i32 0, " <> c ]
    productRows b c lhs rhs = prefix b c ++
      [ "  %n1b3 = mul i32 %n1b0, " <> lhs
      , "  %n1b4 = mul i32 %n1b0, " <> rhs
      , "  %n1b5 = sub i32 %n1b3, %n1b4"
      , "  ret i32 %n1b5", "}" ]
    factorRows b c = prefix b c ++
      [ "  %n1b3 = sub i32 %n1b1, %n1b2"
      , "  %n1b4 = mul i32 %n1b0, %n1b3"
      , "  ret i32 %n1b4", "}" ]
    positive =
      [ (first,0,productRows maximumFactor maximumFactor "%n1b1" "%n1b2")
      , (second,0,productRows maximumFactor maximumFactor "%n1b2" "%n1b1")
      , (fixture maximumFactor "0" expanded,4294967295,
          productRows maximumFactor "0" "%n1b1" "%n1b2")
      , (fixture maximumFactor "0" factored,4294967295,factorRows maximumFactor "0")
      , (fixture above maximumFactor factored,65535,factorRows above maximumFactor)
      , (fixture above above factored,0,factorRows above above) ]
    extent i j start end = UIntExtent i j start end start end
    refusal site whole operator op lhs rhs result = RunnableClosedUIntError
      (ClosedUIntOperation site whole operator op lhs rhs result
        (ClosedUIntResultOutOfRange 32 result))
    overflow site whole operator =
      refusal site whole operator ClosedUIntMultiply 65535 65538 4295032830
    leftOverflow = overflow "s3:rLG" (extent 22 25 92 95) (extent 23 24 93 94)
    rightOverflow = overflow "s3:rRG" (extent 28 31 98 101) (extent 29 30 99 100)
    negative =
      [ (fixture above maximumFactor expanded,leftOverflow)
      , (fixture above maximumFactor swapped,rightOverflow)
      , (fixture maximumFactor above expanded,rightOverflow)
      , (fixture above above expanded,leftOverflow)
      , (fixture "65536" maximumFactor expanded,
          refusal "s3:r" (extent 21 32 91 102) (extent 26 27 96 97)
            ClosedUIntSubtract 4294901760 4294967295 (-65535))
      , (fixture maximumFactor above factored,
          refusal "s3:rRG" (extent 24 27 94 97) (extent 25 26 95 96)
            ClosedUIntSubtract 65537 65538 (-1)) ]
    accepts target (source,value,expectedRows) =
      case (compileRunnableForTarget target file source,compileN1BForTarget target file source) of
        (Right runnable,Right checked) -> arithResult value runnable
          && verifyRunnableSourceProjection file source (runnableSystemsArtifact runnable) == Right ()
          && drop 2 (Text.lines (n1bLLVMText checked)) == expectedRows
          && verifyN1BRaw target file source (n1bRaw checked) == Right checked
        _ -> False
    check target =
      case (compileRunnableForTarget target file first,compileN1BForTarget target file first,
            compileRunnableForTarget target file second,compileN1BForTarget target file second) of
        (Right one,Right oneSSA,Right two,Right twoSSA) ->
          let original = runnableSystemsArtifact one
              alternate = runnableSystemsArtifact two
              rejects (source,expected) =
                compileRunnableForTarget target file source == Left expected
                  && verifyRunnableSourceProjection file source original == Left expected
                  && compileN1BForTarget target file source == Left expected
                  && verifyN1BRaw target file source (n1bRaw oneSSA) == Left expected
          in all (accepts target) positive && all rejects negative
            && systemsArtifactProgram original == systemsArtifactProgram alternate
            && verifyRunnableSourceProjection file first alternate ==
                 Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
            && case (n1bRaw oneSSA,n1bRaw twoSSA) of
              (N1BRaw tag graph _ _ [src,_,_,_],
               N1BRaw otherTag otherGraph otherLLVM otherText [otherSrc,g,m,t]) ->
                tag == otherTag && src /= otherSrc && graph /= otherGraph
                  && verifyN1BRaw target file first
                       (N1BRaw tag otherGraph otherLLVM otherText [src,g,m,t]) ==
                       Left (RunnableClosedUIntError
                         (ClosedUIntShape "closed U32 SSA evidence differs from exact original source"))
              _ -> False
        _ -> False


-- Combining two differences can hide an underflow in either subtraction,
-- while expanding them into a difference of sums can introduce overflow.
-- In particular, two independently computed, equal differences must remain
-- distinct ordered operands even when their sum is one below the maximum.
closedIndependentDifferences :: Bool
closedIndependentDifferences = all check supportedCompilerTargets
  where
    file = "closed-independent-differences.phil"
    fixture a b c d expression = arithSource
      ("let a=" <> pad a <> "; let b=" <> pad b <> "; let c=" <> pad c
        <> "; let d=" <> pad d <> "; return " <> expression <> ";")
    pad = Text.justifyRight 10 '0'
    high = "2147483648"
    below = "2147483647"
    split = "(a-b)+(c-d)"
    swapped = "(c-d)+(a-b)"
    combined = "(a+c)-(b+d)"
    first = fixture high "1" high "1" split
    second = fixture high "1" high "1" swapped
    prefix a b c d =
      ["define i32 @main() {", "entry:"]
        ++ zipWith (\i v -> "  %n1b" <> i <> " = add i32 0, " <> v)
             ["0","1","2","3"] [a,b,c,d]
    splitRows a b c d l r = prefix a b c d ++
      [ "  %n1b4 = sub i32 " <> l
      , "  %n1b5 = sub i32 " <> r
      , "  %n1b6 = add i32 %n1b4, %n1b5"
      , "  ret i32 %n1b6", "}" ]
    left = "%n1b0, %n1b1"
    right = "%n1b2, %n1b3"
    combinedRows a b c d = prefix a b c d ++
      [ "  %n1b4 = add i32 %n1b0, %n1b2"
      , "  %n1b5 = add i32 %n1b1, %n1b3"
      , "  %n1b6 = sub i32 %n1b4, %n1b5"
      , "  ret i32 %n1b6", "}" ]
    positive =
      [ (first,4294967294,splitRows high "1" high "1" left right)
      , (second,4294967294,splitRows high "1" high "1" right left)
      , (fixture high "0" below "0" split,4294967295,
          splitRows high "0" below "0" left right)
      , (fixture "0" "1" "2" "1" combined,0,combinedRows "0" "1" "2" "1")
      , (fixture "2" "1" "0" "1" combined,0,combinedRows "2" "1" "0" "1")
      , (fixture high "0" below "0" combined,4294967295,
          combinedRows high "0" below "0") ]
    extent i j start end = UIntExtent i j start end start end
    refusal site whole operator op lhs rhs result = RunnableClosedUIntError
      (ClosedUIntOperation site whole operator op lhs rhs result
        (ClosedUIntResultOutOfRange 32 result))
    leftFailure = refusal "s4:rLG" (extent 27 30 110 113) (extent 28 29 111 112)
    rightFailure = refusal "s4:rRG" (extent 33 36 116 119) (extent 34 35 117 118)
    outerFailure = refusal "s4:r" (extent 26 37 109 120) (extent 31 32 114 115)
    negative =
      [ (fixture "0" "1" "2" "1" split,leftFailure ClosedUIntSubtract 0 1 (-1))
      , (fixture "2" "1" "0" "1" split,rightFailure ClosedUIntSubtract 0 1 (-1))
      , (fixture "0" "1" "0" "2" split,leftFailure ClosedUIntSubtract 0 1 (-1))
      , (fixture "0" "1" "0" "2" swapped,leftFailure ClosedUIntSubtract 0 2 (-2))
      , (fixture high "0" high "0" split,
          outerFailure ClosedUIntAdd 2147483648 2147483648 4294967296)
      , (fixture high "1" high "1" combined,
          leftFailure ClosedUIntAdd 2147483648 2147483648 4294967296)
      , (fixture "0" high "0" high combined,
          rightFailure ClosedUIntAdd 2147483648 2147483648 4294967296)
      , (fixture "0" "1" "0" "2" combined,
          outerFailure ClosedUIntSubtract 0 3 (-3)) ]
    accepts target (source,value,expectedRows) =
      case (compileRunnableForTarget target file source,compileN1BForTarget target file source) of
        (Right runnable,Right checked) -> arithResult value runnable
          && verifyRunnableSourceProjection file source (runnableSystemsArtifact runnable) == Right ()
          && drop 2 (Text.lines (n1bLLVMText checked)) == expectedRows
          && verifyN1BRaw target file source (n1bRaw checked) == Right checked
        _ -> False
    check target =
      case (compileRunnableForTarget target file first,compileN1BForTarget target file first,
            compileRunnableForTarget target file second,compileN1BForTarget target file second) of
        (Right one,Right oneSSA,Right two,Right twoSSA) ->
          let original = runnableSystemsArtifact one
              alternate = runnableSystemsArtifact two
              rejects (source,expected) =
                compileRunnableForTarget target file source == Left expected
                  && verifyRunnableSourceProjection file source original == Left expected
                  && compileN1BForTarget target file source == Left expected
                  && verifyN1BRaw target file source (n1bRaw oneSSA) == Left expected
          in all (accepts target) positive && all rejects negative
            && systemsArtifactProgram original == systemsArtifactProgram alternate
            && verifyRunnableSourceProjection file first alternate ==
                 Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
            && case (n1bRaw oneSSA,n1bRaw twoSSA) of
              (N1BRaw tag graph _ _ [src,_,_,_],
               N1BRaw otherTag otherGraph otherLLVM otherText [otherSrc,g,m,t]) ->
                tag == otherTag && src /= otherSrc && graph /= otherGraph
                  && verifyN1BRaw target file first
                       (N1BRaw tag otherGraph otherLLVM otherText [src,g,m,t]) ==
                       Left (RunnableClosedUIntError
                         (ClosedUIntShape "closed U32 SSA evidence differs from exact original source"))
              _ -> False
        _ -> False


-- Squaring a sum and expanding it into four products reach different checked
-- intermediates. Each square and cross product can fit independently while
-- either partial sum (or only the final addition) exceeds U32. The two
-- cross products must preserve their ordered, equal-valued distinct roots.
closedSquareExpansionBoundary :: Bool
closedSquareExpansionBoundary = all check supportedCompilerTargets
  where
    file = "closed-square-expansion.phil"
    fixture a b expression = arithSource
      ("let a=" <> pad a <> "; let b=" <> pad b <> "; return " <> expression <> ";")
    pad = Text.justifyRight 10 '0'
    factored = "(a+b)*(a+b)"
    reversed = "(b+a)*(a+b)"
    expanded = "((a*a)+(a*b))+((b*a)+(b*b))"
    exchanged = "((b*a)+(a*a))+((a*b)+(b*b))"
    first = fixture "32767" "32767" expanded
    second = fixture "32767" "32767" exchanged
    x = "%n1b0"
    y = "%n1b1"
    squareX = x <> ", " <> x
    squareY = y <> ", " <> y
    crossXY = x <> ", " <> y
    crossYX = y <> ", " <> x
    prefix a b =
      [ "define i32 @main() {", "entry:"
      , "  %n1b0 = add i32 0, " <> a
      , "  %n1b1 = add i32 0, " <> b ]
    factors a b lhs = prefix a b ++
      [ "  %n1b2 = add i32 " <> lhs
      , "  %n1b3 = add i32 " <> crossXY
      , "  %n1b4 = mul i32 %n1b2, %n1b3"
      , "  ret i32 %n1b4", "}" ]
    expansion a b lhs middle rhs = prefix a b ++
      [ "  %n1b2 = mul i32 " <> lhs
      , "  %n1b3 = mul i32 " <> middle
      , "  %n1b4 = add i32 %n1b2, %n1b3"
      , "  %n1b5 = mul i32 " <> rhs
      , "  %n1b6 = mul i32 " <> squareY
      , "  %n1b7 = add i32 %n1b5, %n1b6"
      , "  %n1b8 = add i32 %n1b4, %n1b7"
      , "  ret i32 %n1b8", "}" ]
    positive =
      [ (first,4294705156,expansion "32767" "32767" squareX crossXY crossYX)
      , (second,4294705156,expansion "32767" "32767" crossYX squareX crossXY)
      , (fixture "32767" "32768" factored,4294836225,factors "32767" "32768" crossXY)
      , (fixture "32768" "32767" reversed,4294836225,factors "32768" "32767" crossYX)
      , (fixture "32767" "32768" expanded,4294836225,
          expansion "32767" "32768" squareX crossXY crossYX)
      , (fixture "0" "65535" expanded,4294836225,
          expansion "0" "65535" squareX crossXY crossYX) ]
    extent i j start end = UIntExtent i j start end start end
    refusal site whole operator op lhs rhs result = RunnableClosedUIntError
      (ClosedUIntOperation site whole operator op lhs rhs result
        (ClosedUIntResultOutOfRange 32 result))
    factorOverflow = refusal "s2:r" (extent 16 27 73 84) (extent 21 22 78 79)
      ClosedUIntMultiply 65536 65536 4294967296
    outerOverflow = refusal "s2:r" (extent 16 43 73 100) (extent 29 30 86 87)
    leftSum = refusal "s2:rLG" (extent 17 28 74 85) (extent 22 23 79 80)
    rightSum = refusal "s2:rRG" (extent 31 42 88 99) (extent 36 37 93 94)
    negative =
      [ (fixture "32768" "32768" factored,factorOverflow)
      , (fixture "32768" "32768" expanded,
          outerOverflow ClosedUIntAdd 2147483648 2147483648 4294967296)
      , (fixture "65535" "3" expanded,
          leftSum ClosedUIntAdd 4294836225 196605 4295032830)
      , (fixture "3" "65535" expanded,
          rightSum ClosedUIntAdd 196605 4294836225 4295032830)
      , (fixture "65536" "0" expanded,
          refusal "s2:rLGLG" (extent 18 21 75 78) (extent 19 20 76 77)
            ClosedUIntMultiply 65536 65536 4294967296)
      , (fixture "0" "65536" expanded,
          refusal "s2:rRGRG" (extent 38 41 95 98) (extent 39 40 96 97)
            ClosedUIntMultiply 65536 65536 4294967296)
      , (fixture "4294967295" "1" factored,
          refusal "s2:rLG" (extent 17 20 74 77) (extent 18 19 75 76)
            ClosedUIntAdd 4294967295 1 4294967296)
      , (fixture "4294967295" "1" reversed,
          refusal "s2:rLG" (extent 17 20 74 77) (extent 18 19 75 76)
            ClosedUIntAdd 1 4294967295 4294967296) ]
    accepts target (source,value,expectedRows) =
      case (compileRunnableForTarget target file source,compileN1BForTarget target file source) of
        (Right runnable,Right ssa) -> arithResult value runnable
          && verifyRunnableSourceProjection file source (runnableSystemsArtifact runnable) == Right ()
          && drop 2 (Text.lines (n1bLLVMText ssa)) == expectedRows
          && verifyN1BRaw target file source (n1bRaw ssa) == Right ssa
        _ -> False
    check target =
      case (compileRunnableForTarget target file first,compileN1BForTarget target file first,
            compileRunnableForTarget target file second,compileN1BForTarget target file second) of
        (Right one,Right oneSSA,Right two,Right twoSSA) ->
          let original = runnableSystemsArtifact one
              alternate = runnableSystemsArtifact two
              rejects (source,expected) =
                compileRunnableForTarget target file source == Left expected
                  && verifyRunnableSourceProjection file source original == Left expected
                  && compileN1BForTarget target file source == Left expected
                  && verifyN1BRaw target file source (n1bRaw oneSSA) == Left expected
          in all (accepts target) positive && all rejects negative
            && systemsArtifactProgram original == systemsArtifactProgram alternate
            && verifyRunnableSourceProjection file first alternate ==
                 Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
            && case (n1bRaw oneSSA,n1bRaw twoSSA) of
              (N1BRaw tag graph _ _ [src,_,_,_],
               N1BRaw otherTag otherGraph otherLLVM otherText [otherSrc,g,m,t]) ->
                tag == otherTag && src /= otherSrc && graph /= otherGraph
                  && verifyN1BRaw target file first
                       (N1BRaw tag otherGraph otherLLVM otherText [src,g,m,t]) ==
                       Left (RunnableClosedUIntError
                         (ClosedUIntShape "closed U32 SSA evidence differs from exact original source"))
              _ -> False
        _ -> False


-- Expanding a product of two independent differences can hide an underflow
-- in either factor, or overflow a sum even though both differences fit.
-- Equal-valued roots a/c and b/d are distinct; even a commuted cross product
-- producing the same integer must retain its ordered source evidence.
closedBilinearDifferenceExpansion :: Bool
closedBilinearDifferenceExpansion = all check supportedCompilerTargets
  where
    file = "closed-bilinear-difference-expansion.phil"
    fixture a b c d expression = arithSource
      ("let a=" <> pad a <> "; let b=" <> pad b <> "; let c=" <> pad c
        <> "; let d=" <> pad d <> "; return " <> expression <> ";")
    pad = Text.justifyRight 10 '0'
    factored = "(a-b)*(c-d)"
    exchanged = "(c-d)*(a-b)"
    expanded = "((a*c)+(b*d))-((a*d)+(b*c))"
    commuted = "((c*a)+(d*b))-((d*a)+(c*b))"
    first = fixture "2" "1" "2" "1" expanded
    second = fixture "2" "1" "2" "1" commuted
    prefix a b c d =
      ["define i32 @main() {", "entry:"]
        ++ zipWith (\i v -> "  %n1b" <> i <> " = add i32 0, " <> v)
             ["0","1","2","3"] [a,b,c,d]
    factoredRows a b c d lhs rhs = prefix a b c d ++
      [ "  %n1b4 = sub i32 " <> lhs
      , "  %n1b5 = sub i32 " <> rhs
      , "  %n1b6 = mul i32 %n1b4, %n1b5"
      , "  ret i32 %n1b6", "}" ]
    left = "%n1b0, %n1b1"
    right = "%n1b2, %n1b3"
    ordered = ["%n1b0, %n1b2","%n1b1, %n1b3","%n1b0, %n1b3","%n1b1, %n1b2"]
    reversed = ["%n1b2, %n1b0","%n1b3, %n1b1","%n1b3, %n1b0","%n1b2, %n1b1"]
    expandedRows a b c d operands = prefix a b c d ++
      case operands of
        [ac,bd,ad,bc] ->
          [ "  %n1b4 = mul i32 " <> ac
          , "  %n1b5 = mul i32 " <> bd
          , "  %n1b6 = add i32 %n1b4, %n1b5"
          , "  %n1b7 = mul i32 " <> ad
          , "  %n1b8 = mul i32 " <> bc
          , "  %n1b9 = add i32 %n1b7, %n1b8"
          , "  %n1b10 = sub i32 %n1b6, %n1b9"
          , "  ret i32 %n1b10", "}" ]
        _ -> []
    positive =
      [ (first,1,expandedRows "2" "1" "2" "1" ordered)
      , (second,1,expandedRows "2" "1" "2" "1" reversed)
      , (fixture "2" "1" "2" "1" factored,1,
          factoredRows "2" "1" "2" "1" left right)
      , (fixture "2" "1" "2" "1" exchanged,1,
          factoredRows "2" "1" "2" "1" right left)
      , (fixture "65535" "0" "65537" "0" factored,4294967295,
          factoredRows "65535" "0" "65537" "0" left right)
      , (fixture "65535" "0" "65537" "0" expanded,4294967295,
          expandedRows "65535" "0" "65537" "0" ordered)
      , (fixture "0" "1" "0" "1" expanded,1,expandedRows "0" "1" "0" "1" ordered)
      , (fixture "46341" "46341" "46341" "46341" factored,0,
          factoredRows "46341" "46341" "46341" "46341" left right) ]
    extent i j start end = UIntExtent i j start end start end
    refusal site whole operator op lhs rhs result = RunnableClosedUIntError
      (ClosedUIntOperation site whole operator op lhs rhs result
        (ClosedUIntResultOutOfRange 32 result))
    leftFactor = refusal "s4:rLG" (extent 27 30 110 113) (extent 28 29 111 112)
    rightFactor = refusal "s4:rRG" (extent 33 36 116 119) (extent 34 35 117 118)
    outerProduct = refusal "s4:r" (extent 26 37 109 120) (extent 31 32 114 115)
    leftSum = refusal "s4:rLG" (extent 27 38 110 121) (extent 32 33 115 116)
    rightSum = refusal "s4:rRG" (extent 41 52 124 135) (extent 46 47 129 130)
    outerDifference = refusal "s4:r" (extent 26 53 109 136) (extent 39 40 122 123)
    negative =
      [ (fixture "0" "1" "0" "2" factored,leftFactor ClosedUIntSubtract 0 1 (-1))
      , (fixture "0" "1" "0" "2" exchanged,leftFactor ClosedUIntSubtract 0 2 (-2))
      , (fixture "2" "1" "0" "1" factored,rightFactor ClosedUIntSubtract 0 1 (-1))
      , (fixture "65536" "0" "65536" "0" factored,
          outerProduct ClosedUIntMultiply 65536 65536 4294967296)
      , (fixture "65536" "0" "65536" "0" expanded,
          refusal "s4:rLGLG" (extent 28 31 111 114) (extent 29 30 112 113)
            ClosedUIntMultiply 65536 65536 4294967296)
      , (fixture "65536" "0" "0" "65536" expanded,
          refusal "s4:rRGLG" (extent 42 45 125 128) (extent 43 44 126 127)
            ClosedUIntMultiply 65536 65536 4294967296)
      , (fixture "46341" "46341" "46341" "46341" expanded,
          leftSum ClosedUIntAdd 2147488281 2147488281 4294976562)
      , (fixture "65535" "500" "500" "65535" expanded,
          rightSum ClosedUIntAdd 4294836225 250000 4295086225)
      , (fixture "0" "1" "1" "0" expanded,outerDifference ClosedUIntSubtract 0 1 (-1)) ]
    accepts target (source,value,expectedRows) =
      case (compileRunnableForTarget target file source,compileN1BForTarget target file source) of
        (Right runnable,Right ssa) -> arithResult value runnable
          && verifyRunnableSourceProjection file source (runnableSystemsArtifact runnable) == Right ()
          && drop 2 (Text.lines (n1bLLVMText ssa)) == expectedRows
          && verifyN1BRaw target file source (n1bRaw ssa) == Right ssa
        _ -> False
    check target =
      case (compileRunnableForTarget target file first,compileN1BForTarget target file first,
            compileRunnableForTarget target file second,compileN1BForTarget target file second) of
        (Right one,Right oneSSA,Right two,Right twoSSA) ->
          let original = runnableSystemsArtifact one
              alternate = runnableSystemsArtifact two
              rejects (source,expected) =
                compileRunnableForTarget target file source == Left expected
                  && verifyRunnableSourceProjection file source original == Left expected
                  && compileN1BForTarget target file source == Left expected
                  && verifyN1BRaw target file source (n1bRaw oneSSA) == Left expected
          in all (accepts target) positive && all rejects negative
            && systemsArtifactProgram original == systemsArtifactProgram alternate
            && verifyRunnableSourceProjection file first alternate ==
                 Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
            && case (n1bRaw oneSSA,n1bRaw twoSSA) of
              (N1BRaw tag graph _ _ [src,_,_,_],
               N1BRaw otherTag otherGraph otherLLVM otherText [otherSrc,g,m,t]) ->
                tag == otherTag && src /= otherSrc && graph /= otherGraph
                  && verifyN1BRaw target file first
                       (N1BRaw tag otherGraph otherLLVM otherText [src,g,m,t]) ==
                       Left (RunnableClosedUIntError
                         (ClosedUIntShape "closed U32 SSA evidence differs from exact original source"))
              _ -> False
        _ -> False


-- Exercise all nine ordered pairs of supported operators across a let
-- boundary. An independent Integer calculation identifies whether the first
-- RHS or the return is the first invalid computation; no wrapping, skipping
-- a failed RHS, or substituting an equal-valued binding is permitted.
closedBoundIntermediateMatrix :: Bool
closedBoundIntermediateMatrix = all check supportedCompilerTargets
  where
    file = "closed-bound-intermediate-matrix.phil"
    high = 4294967295 :: Integer
    decimal = Text.pack . show
    pad = Text.justifyRight 10 '0' . decimal
    operands =
      [ (0,0), (0,1), (1,0), (1,1), (65535,65537), (65536,65536)
      , (2147483647,1), (2147483648,2147483648), (high-1,1), (high,1), (high,0) ]
    operators =
      [ ("+","add",ClosedUIntAdd,(+)), ("-","sub",ClosedUIntSubtract,(-))
      , ("*","mul",ClosedUIntMultiply,(*) ) ]
    cases = [(a,b,first,second) | (a,b) <- operands, first <- operators, second <- operators]
    inRange value = value >= 0 && value <= high
    fixture a b first second lhs rhs = arithSource
      ("let a=" <> pad a <> "; let b=" <> pad b <> "; let c=" <> lhs <> first <> rhs
        <> "; return c" <> second <> rhs <> ";")
    firstExtent = UIntExtent 18 21 72 75 72 75
    firstOperator = UIntExtent 19 20 73 74 73 74
    returnExtent = UIntExtent 23 26 84 87 84 87
    returnOperator = UIntExtent 24 25 85 86 85 86
    refusal site whole operator op lhs rhs result = RunnableClosedUIntError
      (ClosedUIntOperation site whole operator op lhs rhs result
        (ClosedUIntResultOutOfRange 32 result))
    expectedSSA a b first second lhs rhs =
      [ "define i32 @main() {", "entry:"
      , "  %n1b0 = add i32 0, " <> decimal a
      , "  %n1b1 = add i32 0, " <> decimal b
      , "  %n1b2 = " <> first <> " i32 " <> lhs <> ", " <> rhs
      , "  %n1b3 = " <> second <> " i32 %n1b2, " <> rhs
      , "  ret i32 %n1b3", "}" ]
    check target =
      case (compileRunnableForTarget target file carrier,compileN1BForTarget target file carrier) of
        (Right runnable,Right ssa) -> all (exercise target runnable ssa) cases
        _ -> False
    carrier = arithSource "return 0+0;"
    exercise target runnable ssa (a,b,(first,firstTag,firstOp,firstEval),
                                     (second,secondTag,secondOp,secondEval)) =
      let original = fixture a b first second "a" "b"
          swapped = fixture a b first second "b" "a"
          expectation lhs rhs =
            let intermediate = firstEval lhs rhs
                result = secondEval intermediate rhs
            in if not (inRange intermediate)
                then Left (refusal "s2:r" firstExtent firstOperator firstOp lhs rhs intermediate)
                else if not (inRange result)
                  then Left (refusal "s3:r" returnExtent returnOperator secondOp intermediate rhs result)
                  else Right result
          qualifies source expected instructions =
            case expected of
              Left err ->
                compileRunnableForTarget target file source == Left err
                  && verifyRunnableSourceProjection file source (runnableSystemsArtifact runnable) == Left err
                  && compileN1BForTarget target file source == Left err
                  && verifyN1BRaw target file source (n1bRaw ssa) == Left err
              Right value ->
                case (compileRunnableForTarget target file source,compileN1BForTarget target file source) of
                  (Right checked,Right checkedSSA) ->
                    arithResult value checked
                      && verifyRunnableSourceProjection file source (runnableSystemsArtifact checked) == Right ()
                      && drop 2 (Text.lines (n1bLLVMText checkedSSA)) == instructions
                      && verifyN1BRaw target file source (n1bRaw checkedSSA) == Right checkedSSA
                  _ -> False
          originalSSA = expectedSSA a b firstTag secondTag "%n1b0" "%n1b1"
          swappedSSA = expectedSSA a b firstTag secondTag "%n1b1" "%n1b0"
          refusesCrossReplay =
            case (compileRunnableForTarget target file original,compileRunnableForTarget target file swapped,
                  compileN1BForTarget target file original,compileN1BForTarget target file swapped) of
              (Right one,Right two,Right oneSSA,Right twoSSA) ->
                let oneArtifact = runnableSystemsArtifact one
                    twoArtifact = runnableSystemsArtifact two
                    projectionRefusal = Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
                    ssaRefusal = Left (RunnableClosedUIntError
                      (ClosedUIntShape "closed U32 SSA evidence differs from exact original source"))
                in systemsArtifactProgram oneArtifact == systemsArtifactProgram twoArtifact
                  && verifyRunnableSourceProjection file original twoArtifact == projectionRefusal
                  && verifyRunnableSourceProjection file swapped oneArtifact == projectionRefusal
                  && case (n1bRaw oneSSA,n1bRaw twoSSA) of
                    (N1BRaw tag graph llvm bytes [src,g,m,t],
                     N1BRaw otherTag otherGraph otherLLVM otherBytes [otherSrc,otherG,otherM,otherT]) ->
                      tag == otherTag && src /= otherSrc && graph /= otherGraph
                        && verifyN1BRaw target file original
                             (N1BRaw tag otherGraph otherLLVM otherBytes [src,otherG,otherM,otherT]) == ssaRefusal
                        && verifyN1BRaw target file swapped
                             (N1BRaw otherTag graph llvm bytes [otherSrc,g,m,t]) == ssaRefusal
                    _ -> False
              _ -> False
      in qualifies original (expectation a b) originalSSA
        && qualifies swapped (expectation b a) swappedSSA
        && (a /= b || case expectation a b of
            Left _ -> True
            Right _ -> refusesCrossReplay)

-- A computed difference feeds two separate branches, which are consumed
-- together in the return subtraction. Unlike a single intermediate chain,
-- this requires both uses of the same register to remain live. Changing
-- one branch's base or the final operand order must not be hidden by
-- equal-valued roots, nor may a later subtraction repair a bad branch.
closedSharedIntermediateFanout :: Bool
closedSharedIntermediateFanout = all check supportedCompilerTargets
  where
    file = "closed-shared-intermediate-fanout.phil"
    high = 4294967295 :: Integer
    decimal = Text.pack . show
    fixture b dBase eBase reversed = arithSource
      ("let a=65535*65537; let b=" <> Text.justifyRight 10 '0' (decimal b)
        <> "; let c=a-b; let d=" <> dBase <> "-c; let e=" <> eBase
        <> "+c; return " <> (if reversed then "e-d;" else "d-e;"))
    cases = [(b,d,e,rev) | b <- [high,high-1,0], d <- ["a","b"],
                           e <- ["a","b"], rev <- [False,True]]
    range value = value >= 0 && value <= high
    base b name = if name == "a" then high else b
    failureAt site whole operator op lhs rhs result = RunnableClosedUIntError
      (ClosedUIntOperation site whole operator op lhs rhs result
        (ClosedUIntResultOutOfRange 32 result))
    expected b dBase eBase reversed
      | not (range d) = Left (failureAt "s3:r" (UIntExtent 27 30 84 87 84 87)
          (UIntExtent 28 29 85 86 85 86) ClosedUIntSubtract (base b dBase) c d)
      | not (range e) = Left (failureAt "s4:r" (UIntExtent 34 37 95 98 95 98)
          (UIntExtent 35 36 96 97 96 97) ClosedUIntAdd (base b eBase) c e)
      | not (range result) = Left (failureAt "s5:r" (UIntExtent 39 42 107 110 107 110)
          (UIntExtent 40 41 108 109 108 109) ClosedUIntSubtract lhs rhs result)
      | otherwise = Right result
      where
        c = high-b
        d = base b dBase-c
        e = base b eBase+c
        (lhs,rhs) = if reversed then (e,d) else (d,e)
        result = lhs-rhs
    register name = if name == "a" then "%n1b2" else "%n1b3"
    instructions b dBase eBase reversed =
      [ "define i32 @main() {", "entry:"
      , "  %n1b0 = add i32 0, 65535"
      , "  %n1b1 = add i32 0, 65537"
      , "  %n1b2 = mul i32 %n1b0, %n1b1"
      , "  %n1b3 = add i32 0, " <> decimal b
      , "  %n1b4 = sub i32 %n1b2, %n1b3"
      , "  %n1b5 = sub i32 " <> register dBase <> ", %n1b4"
      , "  %n1b6 = add i32 " <> register eBase <> ", %n1b4"
      , "  %n1b7 = sub i32 " <> (if reversed then "%n1b6, %n1b5" else "%n1b5, %n1b6")
      , "  ret i32 %n1b7", "}" ]
    carrier = fixture high "a" "b" False
    check target = case (compileRunnableForTarget target file carrier,
                         compileN1BForTarget target file carrier) of
      (Right carrierRunnable,Right carrierSSA) ->
        all (exercise target carrierRunnable carrierSSA) cases
        && all (refusesReplay target carrierRunnable carrierSSA)
             [fixture high "b" "b" False,fixture high "a" "a" False,fixture high "a" "b" True]
      _ -> False
    exercise target carrierRunnable carrierSSA (b,dBase,eBase,reversed) =
      let source = fixture b dBase eBase reversed
      in case expected b dBase eBase reversed of
        Left err ->
          compileRunnableForTarget target file source == Left err
          && verifyRunnableSourceProjection file source (runnableSystemsArtifact carrierRunnable) == Left err
          && compileN1BForTarget target file source == Left err
          && verifyN1BRaw target file source (n1bRaw carrierSSA) == Left err
        Right value -> case (compileRunnableForTarget target file source,
                             compileN1BForTarget target file source) of
          (Right checked,Right checkedSSA) ->
            arithResult value checked
            && verifyRunnableSourceProjection file source (runnableSystemsArtifact checked) == Right ()
            && drop 2 (Text.lines (n1bLLVMText checkedSSA)) == instructions b dBase eBase reversed
            && verifyN1BRaw target file source (n1bRaw checkedSSA) == Right checkedSSA
          _ -> False
    refusesReplay target carrierRunnable carrierSSA variant =
      case (compileRunnableForTarget target file variant, compileN1BForTarget target file variant) of
        (Right changed,Right changedSSA) ->
          let original = runnableSystemsArtifact carrierRunnable
              alternate = runnableSystemsArtifact changed
              projectionRefusal = Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
              ssaRefusal = Left (RunnableClosedUIntError
                (ClosedUIntShape "closed U32 SSA evidence differs from exact original source"))
          in arithResult 0 changed && systemsArtifactProgram original == systemsArtifactProgram alternate
            && verifyRunnableSourceProjection file carrier alternate == projectionRefusal
            && verifyRunnableSourceProjection file variant original == projectionRefusal
            && case (n1bRaw carrierSSA,n1bRaw changedSSA) of
              (N1BRaw tag graph llvm bytes [src,g,m,t],
               N1BRaw otherTag otherGraph otherLLVM otherBytes [otherSrc,otherG,otherM,otherT]) ->
                tag == otherTag && src /= otherSrc && graph /= otherGraph && llvm /= otherLLVM
                  && verifyN1BRaw target file carrier
                       (N1BRaw tag otherGraph otherLLVM otherBytes [src,otherG,otherM,otherT]) == ssaRefusal
                  && verifyN1BRaw target file variant
                       (N1BRaw otherTag graph llvm bytes [otherSrc,g,m,t]) == ssaRefusal
              _ -> False
        _ -> False

-- Two independent arithmetic declarations are evaluated in source order,
-- even when only one definition is returned. The sum and product can
-- coincide (2+2 == 2*2) without identifying their distinct computations.
-- At the boundaries either operation can refuse on its own, or both can
-- refuse: swapping declarations must select the newly first failure.
closedIndependentDeclarationOrder :: Bool
closedIndependentDeclarationOrder = all check supportedCompilerTargets
  where
    file = "closed-independent-declarations.phil"
    high = 4294967295 :: Integer
    decimal = Text.pack . show
    padded = Text.justifyRight 10 '0' . decimal
    fixture x y productFirst returned = arithSource
      ("let x=" <> padded x <> "; let y=" <> padded y <> "; "
        <> (if productFirst then "let b=y*x; let a=x+y;" else "let a=x+y; let b=y*x;")
        <> " return " <> returned <> ";")
    cases = [(x,y,p,r) | (x,y) <- [(0,0),(2,2),(high,0),(high,1),(high,2),
                                  (65535,65537),(65536,65536)],
                         p <- [False,True], r <- ["a","b"]]
    operations :: Integer -> Integer -> Bool -> [(Text,ClosedUIntOperator,Integer,Integer,Integer)]
    operations x y productFirst =
      let addition = ("a",ClosedUIntAdd,x,y,x+y)
          productOp = ("b",ClosedUIntMultiply,y,x,x*y)
      in if productFirst then [productOp,addition] else [addition,productOp]
    failureAt index (_,op,lhs,rhs,value) =
      let (identity,whole,operator) = if index == (0 :: Int)
            then ("s2:r",UIntExtent 18 21 72 75 72 75,UIntExtent 19 20 73 74 73 74)
            else ("s3:r",UIntExtent 25 28 83 86 83 86,UIntExtent 26 27 84 85 84 85)
      in RunnableClosedUIntError
           (ClosedUIntOperation identity whole operator op lhs rhs value
             (ClosedUIntResultOutOfRange 32 value))
    expected x y productFirst returned =
      case [(index,op) | (index,op@(_,_,_,_,value)) <-
                         zip [0..] (operations x y productFirst), value > high] of
        (index,op):_ -> Left (failureAt index op)
        [] -> Right (if returned == "a" then x+y else x*y)
    definition name value = OpScalarLiteral (ValueId ("source.value." <> name))
                              (ScalarUIntLiteral 32 value)
    exactProjection x y productFirst returned artifact =
      case mainFunction artifact of
        Just function -> case Map.lookup (systemsFunctionEntry function) (systemsFunctionBlocks function) of
          Just block -> systemsBlockOps block ==
            [definition "x" x,definition "y" y]
            ++ [definition name value | (name,_,_,_,value) <- operations x y productFirst]
            && systemsBlockTerminator block ==
                 TermReturnScalar (ValueId ("source.value." <> returned))
          Nothing -> False
        Nothing -> False
    instructions x y productFirst returned =
      let add = "add i32 %n1b0, %n1b1"
          mul = "mul i32 %n1b1, %n1b0"
          (first,second,firstName) = if productFirst then (mul,add,"b") else (add,mul,"a")
      in [ "define i32 @main() {", "entry:"
         , "  %n1b0 = add i32 0, " <> decimal x
         , "  %n1b1 = add i32 0, " <> decimal y
         , "  %n1b2 = " <> first
         , "  %n1b3 = " <> second
         , "  ret i32 " <> (if returned == firstName then "%n1b2" else "%n1b3"), "}" ]
    carrier = fixture 2 2 False "a"
    check target = case (compileRunnableForTarget target file carrier,
                         compileN1BForTarget target file carrier) of
      (Right carrierRunnable,Right carrierSSA) ->
        all (exercise target carrierRunnable carrierSSA) cases
        && all (refusesReplay target carrierRunnable carrierSSA)
             [fixture 2 2 True "a",fixture 2 2 False "b",fixture 2 2 True "b"]
      _ -> False
    exercise target carrierRunnable carrierSSA (x,y,productFirst,returned) =
      let source = fixture x y productFirst returned
      in case expected x y productFirst returned of
        Left err ->
          compileRunnableForTarget target file source == Left err
          && verifyRunnableSourceProjection file source (runnableSystemsArtifact carrierRunnable) == Left err
          && compileN1BForTarget target file source == Left err
          && verifyN1BRaw target file source (n1bRaw carrierSSA) == Left err
        Right value -> case (compileRunnableForTarget target file source,
                             compileN1BForTarget target file source) of
          (Right checked,Right checkedSSA) ->
            arithResult value checked
            && exactProjection x y productFirst returned (runnableSystemsArtifact checked)
            && verifyRunnableSourceProjection file source (runnableSystemsArtifact checked) == Right ()
            && drop 2 (Text.lines (n1bLLVMText checkedSSA)) == instructions x y productFirst returned
            && verifyN1BRaw target file source (n1bRaw checkedSSA) == Right checkedSSA
          _ -> False
    refusesReplay target carrierRunnable carrierSSA variant =
      case (compileRunnableForTarget target file variant,compileN1BForTarget target file variant) of
        (Right changed,Right changedSSA) ->
          let original = runnableSystemsArtifact carrierRunnable
              alternate = runnableSystemsArtifact changed
              projectionRefusal = Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
              ssaRefusal = Left (RunnableClosedUIntError
                (ClosedUIntShape "closed U32 SSA evidence differs from exact original source"))
          in arithResult 4 changed
            && verifyRunnableSourceProjection file carrier alternate == projectionRefusal
            && verifyRunnableSourceProjection file variant original == projectionRefusal
            && case (n1bRaw carrierSSA,n1bRaw changedSSA) of
              (N1BRaw tag graph llvm bytes [src,g,m,t],
               N1BRaw otherTag otherGraph otherLLVM otherBytes [otherSrc,otherG,otherM,otherT]) ->
                tag == otherTag && src /= otherSrc && graph /= otherGraph && llvm /= otherLLVM
                  && verifyN1BRaw target file carrier
                       (N1BRaw tag otherGraph otherLLVM otherBytes [src,otherG,otherM,otherT]) == ssaRefusal
                  && verifyN1BRaw target file variant
                       (N1BRaw otherTag graph llvm bytes [otherSrc,g,m,t]) == ssaRefusal
              _ -> False
        _ -> False

-- The independent add and multiply definitions may coincide, but an alias
-- to either one is not an alias to the other. Consume that alias in a
-- subtraction and then add the maximum: only an exact zero difference
-- succeeds. Moving the computed values apart selects either the nested
-- underflow or the outer overflow; the same-root controls still succeed.
closedComputedAliasCancellation :: Bool
closedComputedAliasCancellation = all check supportedCompilerTargets
  where
    file = "closed-computed-alias-cancellation.phil"
    high = 4294967295 :: Integer
    decimal = Text.pack . show
    padded = Text.justifyRight 10 '0' . decimal
    fixture x y aliasFrom other = arithSource
      ("let x=" <> padded x <> "; let y=" <> padded y
        <> "; let a=x+y; let b=y*x; let c=" <> aliasFrom
        <> "; return (c-" <> other <> ")+4294967295;")
    cases = [(x,y,aliasFrom,other) | (x,y) <- [(0,0),(2,2),(1,3),(3,3),
                                             (high,0),(high-1,1),(65535,65537)],
                                     aliasFrom <- ["a","b"], other <- ["a","b"]]
    computed x y name = if name == "a" then x+y else x*y
    failureAt site whole operator op lhs rhs result = RunnableClosedUIntError
      (ClosedUIntOperation site whole operator op lhs rhs result
        (ClosedUIntResultOutOfRange 32 result))
    expected x y aliasFrom other
      | difference < 0 = Left (failureAt "s5:rLG" (UIntExtent 36 39 105 108 105 108)
          (UIntExtent 37 38 106 107 106 107) ClosedUIntSubtract lhs rhs difference)
      | difference > 0 = Left (failureAt "s5:r" (UIntExtent 35 42 104 120 104 120)
          (UIntExtent 40 41 109 110 109 110) ClosedUIntAdd difference high (difference+high))
      | otherwise = Right high
      where
        lhs = computed x y aliasFrom
        rhs = computed x y other
        difference = lhs-rhs
    register name = if name == "a" then "%n1b2" else "%n1b3"
    instructions x y aliasFrom other =
      [ "define i32 @main() {", "entry:"
      , "  %n1b0 = add i32 0, " <> decimal x
      , "  %n1b1 = add i32 0, " <> decimal y
      , "  %n1b2 = add i32 %n1b0, %n1b1"
      , "  %n1b3 = mul i32 %n1b1, %n1b0"
      , "  %n1b4 = sub i32 " <> register aliasFrom <> ", " <> register other
      , "  %n1b5 = add i32 0, 4294967295"
      , "  %n1b6 = add i32 %n1b4, %n1b5"
      , "  ret i32 %n1b6", "}" ]
    definition name value = OpScalarLiteral (ValueId ("source.value." <> name))
                              (ScalarUIntLiteral 32 value)
    exactDefinitions x y artifact =
      case mainFunction artifact of
        Just function -> case Map.lookup (systemsFunctionEntry function) (systemsFunctionBlocks function) of
          Just block -> take 4 (systemsBlockOps block) ==
            [definition "x" x,definition "y" y,definition "a" (x+y),definition "b" (x*y)]
            && Map.notMember (ValueId "source.value.c") (systemsFunctionValues function)
          Nothing -> False
        Nothing -> False
    carrier = fixture 2 2 "a" "b"
    check target = case (compileRunnableForTarget target file carrier,
                         compileN1BForTarget target file carrier) of
      (Right carrierRunnable,Right carrierSSA) ->
        all (exercise target carrierRunnable carrierSSA) cases
        && all (refusesReplay target carrierRunnable carrierSSA)
             [fixture 2 2 "b" "a",fixture 2 2 "a" "a",fixture 2 2 "b" "b"]
      _ -> False
    exercise target carrierRunnable carrierSSA (x,y,aliasFrom,other) =
      let source = fixture x y aliasFrom other
      in case expected x y aliasFrom other of
        Left err ->
          compileRunnableForTarget target file source == Left err
          && verifyRunnableSourceProjection file source (runnableSystemsArtifact carrierRunnable) == Left err
          && compileN1BForTarget target file source == Left err
          && verifyN1BRaw target file source (n1bRaw carrierSSA) == Left err
        Right value -> case (compileRunnableForTarget target file source,
                             compileN1BForTarget target file source) of
          (Right checked,Right checkedSSA) ->
            arithResult value checked
            && exactDefinitions x y (runnableSystemsArtifact checked)
            && verifyRunnableSourceProjection file source (runnableSystemsArtifact checked) == Right ()
            && drop 2 (Text.lines (n1bLLVMText checkedSSA)) == instructions x y aliasFrom other
            && verifyN1BRaw target file source (n1bRaw checkedSSA) == Right checkedSSA
          _ -> False
    refusesReplay target carrierRunnable carrierSSA variant =
      case (compileRunnableForTarget target file variant,compileN1BForTarget target file variant) of
        (Right changed,Right changedSSA) ->
          let original = runnableSystemsArtifact carrierRunnable
              alternate = runnableSystemsArtifact changed
              projectionRefusal = Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
              ssaRefusal = Left (RunnableClosedUIntError
                (ClosedUIntShape "closed U32 SSA evidence differs from exact original source"))
          in arithResult high changed
            && systemsArtifactProgram original == systemsArtifactProgram alternate
            && verifyRunnableSourceProjection file carrier alternate == projectionRefusal
            && verifyRunnableSourceProjection file variant original == projectionRefusal
            && case (n1bRaw carrierSSA,n1bRaw changedSSA) of
              (N1BRaw tag graph llvm bytes [src,g,m,t],
               N1BRaw otherTag otherGraph otherLLVM otherBytes [otherSrc,otherG,otherM,otherT]) ->
                tag == otherTag && src /= otherSrc && graph /= otherGraph && llvm /= otherLLVM
                  && verifyN1BRaw target file carrier
                       (N1BRaw tag otherGraph otherLLVM otherBytes [src,otherG,otherM,otherT]) == ssaRefusal
                  && verifyN1BRaw target file variant
                       (N1BRaw otherTag graph llvm bytes [otherSrc,g,m,t]) == ssaRefusal
              _ -> False
        _ -> False


-- A zero product will not excuse either child. One child checks an
-- addition and the other checks a literal before subtraction. Independent
-- repairs reveal the other refusal; reversing the groups reverses which
-- one is reached first. Equal-valued distinct roots are not interchangeable
-- in the successful source projection or ordered SSA evidence.
closedCompetingLiteralOperation :: Bool
closedCompetingLiteralOperation = all check supportedCompilerTargets
  where
    file = "closed-competing-literal-operation.phil"
    fixture subFirst swapped addBad literalBad = arithSource
      ("let a=4294967295; let b=4294967295; return " <> first <> "*" <> second <> ";")
      where
        (addRoot,subRoot) = if swapped then ("b","a") else ("a","b")
        addition = "(" <> addRoot <> "+" <> (if addBad then "0000000001" else "0000000000") <> ")"
        subtraction = "(" <> subRoot <> "-" <> (if literalBad then "4294967296" else "4294967295") <> ")"
        (first,second) = if subFirst then (subtraction,addition) else (addition,subtraction)
    source subFirst swapped = fixture subFirst swapped False False
    extent i j start end = UIntExtent i j start end start end
    operation subFirst = RunnableClosedUIntError
      (ClosedUIntOperation (if subFirst then "s2:rRG" else "s2:rLG")
        (if subFirst then extent 23 26 89 101 else extent 17 20 74 86)
        (if subFirst then extent 24 25 90 91 else extent 18 19 75 76)
        ClosedUIntAdd 4294967295 1 4294967296 (ClosedUIntResultOutOfRange 32 4294967296))
    literal subFirst = RunnableClosedUIntError
      (ClosedUIntLiteral (if subFirst then "s2:rLGR" else "s2:rRGR")
        (if subFirst then extent 19 20 76 86 else extent 25 26 91 101)
        "4294967296" (ClosedUIntLiteralOutOfRange 32 4294967296))
    expected subFirst addBad literalBad
      | literalBad && (subFirst || not addBad) = literal subFirst
      | otherwise = operation subFirst
    rows subFirst swapped =
      let (addReg,subReg) = if swapped then ("%n1b1","%n1b0") else ("%n1b0","%n1b1")
          (firstLiteral,firstOp,firstRoot,secondLiteral,secondOp,secondRoot) =
            if subFirst then ("4294967295","sub",subReg,"0","add",addReg)
                        else ("0","add",addReg,"4294967295","sub",subReg)
      in [ "define i32 @main() {", "entry:"
         , "  %n1b0 = add i32 0, 4294967295", "  %n1b1 = add i32 0, 4294967295"
         , "  %n1b2 = add i32 0, " <> firstLiteral
         , "  %n1b3 = " <> firstOp <> " i32 " <> firstRoot <> ", %n1b2"
         , "  %n1b4 = add i32 0, " <> secondLiteral
         , "  %n1b5 = " <> secondOp <> " i32 " <> secondRoot <> ", %n1b4"
         , "  %n1b6 = mul i32 %n1b3, %n1b5", "  ret i32 %n1b6", "}" ]
    projectionRefusal = Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
    ssaRefusal = Left (RunnableClosedUIntError
      (ClosedUIntShape "closed U32 SSA evidence differs from exact original source"))
    check target = all (exercise target) [(subFirst,swapped) | subFirst <- [False,True], swapped <- [False,True]]
    exercise target (subFirst,swapped) =
      let good = source subFirst swapped
          other = source subFirst (not swapped)
      in case (compileRunnableForTarget target file good,compileN1BForTarget target file good,
               compileRunnableForTarget target file other,compileN1BForTarget target file other) of
        (Right one,Right oneSSA,Right two,Right twoSSA) ->
          let original = runnableSystemsArtifact one
              alternate = runnableSystemsArtifact two
              refuses (addBad,literalBad) =
                let bad = fixture subFirst swapped addBad literalBad
                    err = expected subFirst addBad literalBad
                in compileRunnableForTarget target file bad == Left err
                  && verifyRunnableSourceProjection file bad original == Left err
                  && compileN1BForTarget target file bad == Left err
                  && verifyN1BRaw target file bad (n1bRaw oneSSA) == Left err
          in arithResult 0 one && arithResult 0 two
            && systemsArtifactProgram original == systemsArtifactProgram alternate
            && verifyRunnableSourceProjection file good original == Right ()
            && verifyRunnableSourceProjection file other alternate == Right ()
            && verifyRunnableSourceProjection file good alternate == projectionRefusal
            && drop 2 (Text.lines (n1bLLVMText oneSSA)) == rows subFirst swapped
            && verifyN1BRaw target file good (n1bRaw oneSSA) == Right oneSSA
            && verifyN1BRaw target file other (n1bRaw twoSSA) == Right twoSSA
            && all refuses [(True,True),(True,False),(False,True)]
            && case (n1bRaw oneSSA,n1bRaw twoSSA) of
              (N1BRaw tag graph _ _ [src,_,_,_],
               N1BRaw otherTag otherGraph otherLLVM otherText [otherSrc,g,m,t]) ->
                tag == otherTag && src /= otherSrc && graph /= otherGraph
                  && verifyN1BRaw target file good
                       (N1BRaw tag otherGraph otherLLVM otherText [src,g,m,t]) == ssaRefusal
              _ -> False
        _ -> False

-- Decimal admission must be mathematical even beyond the machine word.
-- The rejected values below have low 64/128 bits equal to a legal zero
-- or U32 maximum. They cannot be truncated into a useful zero product or
-- an equally valued binding. Forty-character padding keeps exact sites
-- fixed across the accepted and rejected inputs.
closedWideDecimalLiteral :: Bool
closedWideDecimalLiteral = all check supportedCompilerTargets
  where
    file = "closed-wide-decimal-literal.phil"
    high = 4294967295 :: Integer
    padded = Text.justifyRight 40 '0' . Text.pack . show
    fixture a b multiple swapped = arithSource
      ("let a=" <> padded a <> "; let b=" <> padded b <> "; return ("
        <> (if swapped then "b-a" else "a-b") <> ")*" <> padded multiple <> ";")
    good = fixture high high high False
    wide = [18446744073709551616,18446744078004518911,
            340282366920938463463374607431768211456,
            340282366920938463463374607436063178751]
    extent i j start end = UIntExtent i j start end start end
    literal site location value = RunnableClosedUIntError
      (ClosedUIntLiteral site location (padded value) (ClosedUIntLiteralOutOfRange 32 value))
    rejected value =
      [ (fixture value high high False,literal "s0:r" (extent 8 9 36 76) value)
      , (fixture high value high False,literal "s1:r" (extent 13 14 84 124) value)
      , (fixture high high value False,literal "s2:rR" (extent 22 23 139 179) value)
      , (fixture high high value True,literal "s2:rR" (extent 22 23 139 179) value) ]
    instructions multiple swapped =
      [ "define i32 @main() {", "entry:"
      , "  %n1b0 = add i32 0, 4294967295", "  %n1b1 = add i32 0, 4294967295"
      , "  %n1b2 = sub i32 " <> (if swapped then "%n1b1, %n1b0" else "%n1b0, %n1b1")
      , "  %n1b3 = add i32 0, " <> Text.pack (show multiple)
      , "  %n1b4 = mul i32 %n1b2, %n1b3", "  ret i32 %n1b4", "}" ]
    check target = case (compileRunnableForTarget target file good,compileN1BForTarget target file good) of
      (Right carrier,Right carrierSSA) ->
        let artifact = runnableSystemsArtifact carrier
            rejects (source,err) =
              compileRunnableForTarget target file source == Left err
              && verifyRunnableSourceProjection file source artifact == Left err
              && compileN1BForTarget target file source == Left err
              && verifyN1BRaw target file source (n1bRaw carrierSSA) == Left err
            accepts multiple swapped =
              let source = fixture high high multiple swapped
              in case (compileRunnableForTarget target file source,compileN1BForTarget target file source) of
                (Right result,Right ssa) -> arithResult 0 result
                  && verifyRunnableSourceProjection file source (runnableSystemsArtifact result) == Right ()
                  && drop 2 (Text.lines (n1bLLVMText ssa)) == instructions multiple swapped
                  && verifyN1BRaw target file source (n1bRaw ssa) == Right ssa
                _ -> False
            alternateSource = fixture high high high True
            refusesRebound = case (compileRunnableForTarget target file alternateSource,compileN1BForTarget target file alternateSource) of
              (Right alternate,Right alternateSSA) ->
                let other = runnableSystemsArtifact alternate
                in systemsArtifactProgram artifact == systemsArtifactProgram other
                  && verifyRunnableSourceProjection file good other ==
                       Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
                  && case (n1bRaw carrierSSA,n1bRaw alternateSSA) of
                    (N1BRaw tag graph _ _ [src,_,_,_],N1BRaw otherTag otherGraph llvm bytes [otherSrc,g,m,t]) ->
                      tag == otherTag && src /= otherSrc && graph /= otherGraph
                        && verifyN1BRaw target file good (N1BRaw tag otherGraph llvm bytes [src,g,m,t]) ==
                          Left (RunnableClosedUIntError
                            (ClosedUIntShape "closed U32 SSA evidence differs from exact original source"))
                    _ -> False
              _ -> False
        in all (uncurry accepts) [(multiple,swappedOrder) | multiple <- [0,high], swappedOrder <- [False,True]]
          && all rejects (concatMap rejected wide) && refusesRebound
      _ -> False


-- The two supplementary-plane letters occupy one Text position but four
-- UTF-8 bytes each. A supplementary-plane comment before the CRLF adds
-- another three bytes relative to its Text position. Swapping the equal
-- roots preserves the scalar result, whereas replacing subtraction by
-- multiplication fails before the outer multiply can be reached.
closedSupplementaryPlaneOperands :: Bool
closedSupplementaryPlaneOperands = all check supportedCompilerTargets
  where
    file = "closed-supplementary-plane.phil"
    fixture lhs rhs op comment = arithSource
      ("let 𐐀=4294967295; let 𐐁=4294967295; return ("
        <> lhs <> " // " <> comment <> "\r\n " <> op <> " " <> rhs <> ")*𐐀;")
    first = fixture "𐐀" "𐐁" "-" "🐈"
    second = fixture "𐐁" "𐐀" "-" "🐈"
    narrow = fixture "𐐀" "𐐁" "-" "x"
    bad = fixture "𐐀" "𐐁" "*" "🐈"
    narrowBad = fixture "𐐀" "𐐁" "*" "x"
    expected whole operator = RunnableClosedUIntError
      (ClosedUIntOperation "s2:rLG" whole operator ClosedUIntMultiply
        4294967295 4294967295 18446744065119617025
        (ClosedUIntResultOutOfRange 32 18446744065119617025))
    negative =
      [ (bad, expected (UIntExtent 17 20 74 86 80 101)
                       (UIntExtent 18 19 83 85 95 97))
      , (narrowBad, expected (UIntExtent 17 20 74 86 80 98)
                             (UIntExtent 18 19 83 85 92 94)) ]
    rows lhs rhs =
      [ "define i32 @main() {", "entry:"
      , "  %n1b0 = add i32 0, 4294967295"
      , "  %n1b1 = add i32 0, 4294967295"
      , "  %n1b2 = sub i32 " <> lhs <> ", " <> rhs
      , "  %n1b3 = mul i32 %n1b2, %n1b0"
      , "  ret i32 %n1b3", "}" ]
    projectionRefusal = Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
    ssaRefusal = Left (RunnableClosedUIntError
      (ClosedUIntShape "closed U32 SSA evidence differs from exact original source"))
    check target =
      case (compileRunnableForTarget target file first,compileN1BForTarget target file first) of
        (Right original,Right originalSSA) ->
          arithResult 0 original
          && verifyRunnableSourceProjection file first (runnableSystemsArtifact original) == Right ()
          && drop 2 (Text.lines (n1bLLVMText originalSSA)) == rows "%n1b0" "%n1b1"
          && verifyN1BRaw target file first (n1bRaw originalSSA) == Right originalSSA
          && all (refuses target original originalSSA) negative
          && replacement target original originalSSA second (rows "%n1b1" "%n1b0") False
          && replacement target original originalSSA narrow (rows "%n1b0" "%n1b1") True
        _ -> False
    refuses target original originalSSA (source,err) =
      compileRunnableForTarget target file source == Left err
      && verifyRunnableSourceProjection file source (runnableSystemsArtifact original) == Left err
      && compileN1BForTarget target file source == Left err
      && verifyN1BRaw target file source (n1bRaw originalSSA) == Left err
    replacement target original originalSSA source expectedRows sameModule =
      case (compileRunnableForTarget target file source,compileN1BForTarget target file source) of
        (Right changed,Right changedSSA) ->
          let originalArtifact = runnableSystemsArtifact original
              changedArtifact = runnableSystemsArtifact changed
          in arithResult 0 changed
            && systemsArtifactProgram originalArtifact == systemsArtifactProgram changedArtifact
            && verifyRunnableSourceProjection file source changedArtifact == Right ()
            && verifyRunnableSourceProjection file first changedArtifact == projectionRefusal
            && verifyRunnableSourceProjection file source originalArtifact == projectionRefusal
            && drop 2 (Text.lines (n1bLLVMText changedSSA)) == expectedRows
            && verifyN1BRaw target file source (n1bRaw changedSSA) == Right changedSSA
            && case (n1bRaw originalSSA,n1bRaw changedSSA) of
              (N1BRaw tag graph llvm bytes [src,g,m,t],
               N1BRaw otherTag otherGraph otherLLVM otherBytes [otherSrc,otherG,otherM,otherT]) ->
                tag == otherTag && src /= otherSrc && graph /= otherGraph
                  && (llvm == otherLLVM) == sameModule && (bytes == otherBytes) == sameModule
                  && verifyN1BRaw target file first
                       (N1BRaw tag otherGraph otherLLVM otherBytes [src,otherG,otherM,otherT]) == ssaRefusal
                  && verifyN1BRaw target file source
                       (N1BRaw otherTag graph llvm bytes [otherSrc,g,m,t]) == ssaRefusal
              _ -> False
        _ -> False


-- Both target profiles consume precisely the same checked ordered U32 graph.
-- Their LLVM module and text commitments are nevertheless separate authority
-- boundaries. Exercise a maximum-valued result with distinct equal operands,
-- then try internally digest-consistent cross-target layer substitutions.
-- The bad sources also pin the first range refusal before a target replay
-- can be diagnosed, including the later addition after a valid subtraction.
closedTargetArithmeticReplay :: Bool
closedTargetArithmeticReplay = all exercise
  [(target,other) | target <- supportedCompilerTargets,
                   other <- supportedCompilerTargets, target /= other]
  where
    file = "closed-target-arithmetic-replay.phil"
    fixture a b swapped = arithSource
      ("let a=" <> a <> "; let b=" <> b <> "; let c=2147483647; return "
        <> (if swapped then "(b-a)+(a+c);" else "(a-b)+(b+c);"))
    source = fixture "2147483648" "2147483648" False
    alternate = fixture "2147483648" "2147483648" True
    extent i j start end = UIntExtent i j start end start end
    fails site whole operator op lhs rhs result = RunnableClosedUIntError
      (ClosedUIntOperation site whole operator op lhs rhs result
        (ClosedUIntResultOutOfRange 32 result))
    negative =
      [ (fixture "2147483647" "2147483648" False,
          fails "s3:rLG" (extent 22 25 92 95) (extent 23 24 93 94)
            ClosedUIntSubtract 2147483647 2147483648 (-1))
      , (fixture "2147483649" "2147483648" False,
          fails "s3:r" (extent 21 32 91 102) (extent 26 27 96 97)
            ClosedUIntAdd 1 4294967295 4294967296)
      , (fixture "2147483649" "2147483649" False,
          fails "s3:rRG" (extent 28 31 98 101) (extent 29 30 99 100)
            ClosedUIntAdd 2147483649 2147483647 4294967296) ]
    rows swapped =
      [ "define i32 @main() {", "entry:"
      , "  %n1b0 = add i32 0, 2147483648"
      , "  %n1b1 = add i32 0, 2147483648"
      , "  %n1b2 = add i32 0, 2147483647"
      , "  %n1b3 = sub i32 " <> (if swapped then "%n1b1, %n1b0" else "%n1b0, %n1b1")
      , "  %n1b4 = add i32 " <> (if swapped then "%n1b0, %n1b2" else "%n1b1, %n1b2")
      , "  %n1b5 = add i32 %n1b3, %n1b4", "  ret i32 %n1b5", "}" ]
    ssaRefusal = Left (RunnableClosedUIntError
      (ClosedUIntShape "closed U32 SSA evidence differs from exact original source"))
    projectionRefusal = Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
    exercise (target,other) =
      case (compileRunnableForTarget target file source, compileRunnableForTarget other file source,
            compileRunnableForTarget target file alternate,
            compileN1BForTarget target file source, compileN1BForTarget other file source,
            compileN1BForTarget other file alternate) of
        (Right one,Right two,Right changed,Right oneSSA,Right twoSSA,Right changedSSA) ->
          let artifact = runnableSystemsArtifact one
              refuses (bad,err) =
                compileRunnableForTarget target file bad == Left err
                  && verifyRunnableSourceProjection file bad artifact == Left err
                  && compileN1BForTarget target file bad == Left err
                  && verifyN1BRaw target file bad (n1bRaw twoSSA) == Left err
          in all (arithResult 4294967295) [one,two,changed]
            && artifact == runnableSystemsArtifact two
            && systemsArtifactProgram artifact ==
                 systemsArtifactProgram (runnableSystemsArtifact changed)
            && verifyRunnableSourceProjection file source artifact == Right ()
            && verifyRunnableSourceProjection file alternate (runnableSystemsArtifact changed) == Right ()
            && verifyRunnableSourceProjection file source (runnableSystemsArtifact changed) == projectionRefusal
            && drop 2 (Text.lines (n1bLLVMText oneSSA)) == rows False
            && drop 2 (Text.lines (n1bLLVMText twoSSA)) == rows False
            && drop 2 (Text.lines (n1bLLVMText changedSSA)) == rows True
            && verifyN1BRaw target file source (n1bRaw oneSSA) == Right oneSSA
            && verifyN1BRaw other file source (n1bRaw twoSSA) == Right twoSSA
            && verifyN1BRaw other file alternate (n1bRaw changedSSA) == Right changedSSA
            && all refuses negative
            && case (n1bRaw oneSSA,n1bRaw twoSSA,n1bRaw changedSSA) of
              (N1BRaw tag graph llvm bytes [src,g,m,t],
               N1BRaw otherTag otherGraph otherLLVM otherBytes [otherSrc,otherG,otherM,otherT],
               N1BRaw altTag altGraph altLLVM altBytes [altSrc,altG,altM,altT]) ->
                tag == otherTag && tag == altTag && graph == otherGraph
                  && src == otherSrc && g == otherG && llvm /= otherLLVM && bytes /= otherBytes
                  && m /= otherM && t /= otherT && altSrc /= src && altGraph /= graph
                  && all (\raw -> verifyN1BRaw target file source raw == ssaRefusal)
                    [ N1BRaw tag graph otherLLVM bytes [src,g,otherM,t]
                    , N1BRaw tag graph llvm otherBytes [src,g,m,otherT]
                    , N1BRaw tag graph otherLLVM otherBytes [src,g,otherM,otherT]
                    , N1BRaw tag altGraph altLLVM altBytes [src,altG,altM,altT] ]
                  && verifyN1BRaw other file source
                       (N1BRaw tag altGraph altLLVM altBytes [src,altG,altM,altT]) == ssaRefusal
              _ -> False
        _ -> False

-- The four N1B digests form an ordered, exact inventory, not a set of
-- claims. Exercise all nonidentity permutations plus repeated, omitted and
-- extra entries on a legal near-limit product of distinct equal binders.
-- Keep the actual graph/module/text unchanged when mutating the inventory.
-- Even a malformed inventory must not obscure the first source refusal.
closedCommitmentInventory :: Bool
closedCommitmentInventory = all check supportedCompilerTargets
  where
    file = "closed-commitment-inventory.phil"
    fixture a b swapped = arithSource
      ("let a=" <> a <> "; let b=" <> b <> "; return "
        <> (if swapped then "(b-a)+(a*b);" else "(a-b)+(b*a);"))
    source = fixture "65535" "65535" False
    alternate = fixture "65535" "65535" True
    instructions swapped =
      [ "define i32 @main() {", "entry:"
      , "  %n1b0 = add i32 0, 65535", "  %n1b1 = add i32 0, 65535"
      , "  %n1b2 = sub i32 " <> (if swapped then "%n1b1, %n1b0" else "%n1b0, %n1b1")
      , "  %n1b3 = mul i32 " <> (if swapped then "%n1b0, %n1b1" else "%n1b1, %n1b0")
      , "  %n1b4 = add i32 %n1b2, %n1b3", "  ret i32 %n1b4", "}" ]
    shapeRefusal = Left (RunnableClosedUIntError
      (ClosedUIntShape "closed U32 SSA evidence differs from exact original source"))
    projectionRefusal = Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
    badSources =
      [ (fixture "65535" "65536" False,
          RunnableClosedUIntError (ClosedUIntOperation "s2:rLG"
            (UIntExtent 17 20 64 67 64 67) (UIntExtent 18 19 65 66 65 66)
            ClosedUIntSubtract 65535 65536 (-1) (ClosedUIntResultOutOfRange 32 (-1))))
      , (fixture "65536" "65536" False,
          RunnableClosedUIntError (ClosedUIntOperation "s2:rRG"
            (UIntExtent 23 26 70 73 70 73) (UIntExtent 24 25 71 72 71 72)
            ClosedUIntMultiply 65536 65536 4294967296
            (ClosedUIntResultOutOfRange 32 4294967296))) ]
    check target =
      case (compileRunnableForTarget target file source, compileRunnableForTarget target file alternate,
            compileN1BForTarget target file source, compileN1BForTarget target file alternate) of
        (Right one,Right two,Right oneSSA,Right twoSSA) ->
          let artifact = runnableSystemsArtifact one
              otherArtifact = runnableSystemsArtifact two
          in all (arithResult 4294836225) [one,two]
            && systemsArtifactProgram artifact == systemsArtifactProgram otherArtifact
            && verifyRunnableSourceProjection file source artifact == Right ()
            && verifyRunnableSourceProjection file alternate otherArtifact == Right ()
            && verifyRunnableSourceProjection file source otherArtifact == projectionRefusal
            && drop 2 (Text.lines (n1bLLVMText oneSSA)) == instructions False
            && drop 2 (Text.lines (n1bLLVMText twoSSA)) == instructions True
            && verifyN1BRaw target file source (n1bRaw oneSSA) == Right oneSSA
            && verifyN1BRaw target file alternate (n1bRaw twoSSA) == Right twoSSA
            && case (n1bRaw oneSSA,n1bRaw twoSSA) of
              (N1BRaw tag graph llvm bytes ds@[src,g,m,t],
               N1BRaw _ otherGraph otherLLVM otherBytes otherDs) ->
                let exact = [digestText ("phil/n1b/v1/source:" <> source),
                             digestText ("phil/n1b/v1/graph:" <> Text.pack (show graph)),
                             digestText ("phil/n1b/v1/module:" <> Text.pack (show llvm)),
                             digestText ("phil/n1b/v1/text:" <> bytes)]
                    raw changed = N1BRaw tag graph llvm bytes changed
                    omitted = [take i ds ++ drop (i+1) ds | i <- [0..3]]
                    repeated = [take i ds ++ [d] ++ drop (i+1) ds
                               | (i,original) <- zip [0..] ds, d <- ds, d /= original]
                    extras = [take i ds ++ [d] ++ drop i ds | i <- [0..4], d <- ds]
                    mutations = filter (/= ds) (permutations ds) ++ omitted ++ repeated ++ extras
                    refusal (bad,err) =
                      compileRunnableForTarget target file bad == Left err
                        && verifyRunnableSourceProjection file bad artifact == Left err
                        && compileN1BForTarget target file bad == Left err
                        && verifyN1BRaw target file bad (raw [t,m,g,src]) == Left err
                in ds == exact && length (nub ds) == 4
                  && length mutations == 59
                  && graph /= otherGraph && llvm /= otherLLVM && bytes /= otherBytes
                  && all (\changed -> verifyN1BRaw target file source (raw changed) == shapeRefusal)
                         mutations
                  && verifyN1BRaw target file source (raw otherDs) == shapeRefusal
                  && all refusal badSources
              _ -> False
        _ -> False

-- Textual sorting of s10 before s9 (or %n1b10 before %n1b9) must never
-- change source evaluation or graph order. Distinct near-limit products
-- straddle both identity boundaries: their equal values do not license
-- exchanging them, even though the two emitted products are equal.
closedDoubleDigitOrder :: Bool
closedDoubleDigitOrder = all check supportedCompilerTargets
  where
    file = "closed-double-digit-order.phil"
    prefix = "let a=65535; let b=65535; let c=65536; let d=0; let e=1; "
          <> "let f=2; let g=3; let h=4; let i=5; "
    fixture left right result = arithSource
      (prefix <> "let j=" <> left <> "; let k=" <> right <> "; return " <> result <> ";")
    source = fixture "a*b" "b*a" "j-k"
    alternate = fixture "b*a" "a*b" "k-j"
    values = [65535,65535,65536,0,1,2,3,4,5] :: [Integer]
    extent i j start end = UIntExtent i j start end start end
    jOp = extent 54 55 130 131
    kOp = extent 61 62 141 142
    retOp = extent 66 67 153 154
    rows swapped =
      ["define i32 @main() {","entry:"]
      ++ zipWith (\i v -> "  %n1b" <> Text.pack (show i) <> " = add i32 0, " <> Text.pack (show v))
           [0..8 :: Int] values
      ++ (if swapped then
           ["  %n1b9 = mul i32 %n1b1, %n1b0","  %n1b10 = mul i32 %n1b0, %n1b1",
            "  %n1b11 = sub i32 %n1b10, %n1b9"]
         else
           ["  %n1b9 = mul i32 %n1b0, %n1b1","  %n1b10 = mul i32 %n1b1, %n1b0",
            "  %n1b11 = sub i32 %n1b9, %n1b10"])
      ++ ["  ret i32 %n1b11","}"]
    failure site whole operator op lhs rhs result = RunnableClosedUIntError
      (ClosedUIntOperation site whole operator op lhs rhs result (ClosedUIntResultOutOfRange 32 result))
    negative =
      [ (fixture "c*c" "d-e" "j-k",failure "s9:r" (extent 53 56 129 132)
           jOp ClosedUIntMultiply 65536 65536 4294967296)
      , (fixture "d-e" "c*c" "j-k",failure "s9:r" (extent 53 56 129 132)
           jOp ClosedUIntSubtract 0 1 (-1))
      , (fixture "a*b" "c*c" "j-k",failure "s10:r" (extent 60 63 140 143)
           kOp ClosedUIntMultiply 65536 65536 4294967296)
      , (fixture "a*b" "b*c" "j-k",failure "s11:r" (extent 65 68 152 155)
           retOp ClosedUIntSubtract 4294836225 4294901760 (-65535)) ]
    projectionRefusal = Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
    shapeRefusal = Left (RunnableClosedUIntError
      (ClosedUIntShape "closed U32 SSA evidence differs from exact original source"))
    check target =
      case (compileRunnableForTarget target file source,compileRunnableForTarget target file alternate,
            compileN1BForTarget target file source,compileN1BForTarget target file alternate) of
        (Right one,Right two,Right oneSSA,Right twoSSA) ->
          let artifact = runnableSystemsArtifact one
              otherArtifact = runnableSystemsArtifact two
              refuses (bad,err) =
                compileRunnableForTarget target file bad == Left err
                  && verifyRunnableSourceProjection file bad artifact == Left err
                  && compileN1BForTarget target file bad == Left err
                  && verifyN1BRaw target file bad (n1bRaw oneSSA) == Left err
          in all (arithResult 0) [one,two] && systemsArtifactProgram artifact == systemsArtifactProgram otherArtifact
            && verifyRunnableSourceProjection file source artifact == Right ()
            && verifyRunnableSourceProjection file alternate otherArtifact == Right ()
            && verifyRunnableSourceProjection file source otherArtifact == projectionRefusal
            && verifyRunnableSourceProjection file alternate artifact == projectionRefusal
            && drop 2 (Text.lines (n1bLLVMText oneSSA)) == rows False
            && drop 2 (Text.lines (n1bLLVMText twoSSA)) == rows True
            && verifyN1BRaw target file source (n1bRaw oneSSA) == Right oneSSA
            && verifyN1BRaw target file alternate (n1bRaw twoSSA) == Right twoSSA
            && all refuses negative
            && case (n1bRaw oneSSA,n1bRaw twoSSA) of
              (N1BRaw tag graph llvm bytes [src,g,m,t],
               N1BRaw otherTag otherGraph otherLLVM otherText [otherSrc,otherG,otherM,otherT]) ->
                tag == otherTag && src /= otherSrc && graph /= otherGraph
                  && verifyN1BRaw target file source
                       (N1BRaw tag otherGraph otherLLVM otherText [src,otherG,otherM,otherT]) == shapeRefusal
                  && verifyN1BRaw target file alternate
                       (N1BRaw tag graph llvm bytes [otherSrc,g,m,t]) == shapeRefusal
              _ -> False
        _ -> False

-- Two independently checked products may both equal 2^31. Reducing either
-- product by one before addition reaches U32 max; reducing the sum after
-- addition instead must not rescue the overflowing intermediate. The two
-- products and their equal-valued roots remain distinct in both evidence paths.
closedHighBitProductSum :: Bool
closedHighBitProductSum = all check supportedCompilerTargets
  where
    file = "closed-high-bit-product-sum.phil"
    fixture a b result = arithSource
      ("let a=" <> a <> "; let b=" <> b
        <> "; let c=0000032768; let p=a*c; let q=b*c; return " <> result <> ";")
    equal = fixture "0000065536" "0000065536"
    source = equal "p+(q-1)"
    alternate = equal "q+(p-1)"
    extent i j start end = UIntExtent i j start end start end
    failure site whole operator op lhs rhs result = RunnableClosedUIntError
      (ClosedUIntOperation site whole operator op lhs rhs result (ClosedUIntResultOutOfRange 32 result))
    negative =
      [ (equal "(p+q)-1",failure "s5:rLG" (extent 36 39 114 117)
           (extent 37 38 115 116) ClosedUIntAdd 2147483648 2147483648 4294967296)
      , (equal "p+(q-0)",failure "s5:r" (extent 35 42 113 120)
           (extent 36 37 114 115) ClosedUIntAdd 2147483648 2147483648 4294967296)
      , (fixture "0000065536" "0000000000" "p+(q-1)",
           failure "s5:rRG" (extent 38 41 116 119) (extent 39 40 117 118)
             ClosedUIntSubtract 0 1 (-1))
      , (fixture "0000131072" "0000000000" "p+(q-1)",
           failure "s3:r" (extent 23 26 90 93) (extent 24 25 91 92)
             ClosedUIntMultiply 131072 32768 4294967296) ]
    rows swapped =
      [ "define i32 @main() {","entry:"
      , "  %n1b0 = add i32 0, 65536","  %n1b1 = add i32 0, 65536"
      , "  %n1b2 = add i32 0, 32768"
      , "  %n1b3 = mul i32 %n1b0, %n1b2","  %n1b4 = mul i32 %n1b1, %n1b2"
      , "  %n1b5 = add i32 0, 1"
      , "  %n1b6 = sub i32 " <> (if swapped then "%n1b3" else "%n1b4") <> ", %n1b5"
      , "  %n1b7 = add i32 " <> (if swapped then "%n1b4" else "%n1b3") <> ", %n1b6"
      , "  ret i32 %n1b7","}" ]
    projectionRefusal = Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
    shapeRefusal = Left (RunnableClosedUIntError
      (ClosedUIntShape "closed U32 SSA evidence differs from exact original source"))
    check target =
      case (compileRunnableForTarget target file source,compileRunnableForTarget target file alternate,
            compileN1BForTarget target file source,compileN1BForTarget target file alternate) of
        (Right one,Right two,Right oneSSA,Right twoSSA) ->
          let artifact = runnableSystemsArtifact one
              otherArtifact = runnableSystemsArtifact two
              refuses (bad,err) =
                compileRunnableForTarget target file bad == Left err
                  && verifyRunnableSourceProjection file bad artifact == Left err
                  && compileN1BForTarget target file bad == Left err
                  && verifyN1BRaw target file bad (n1bRaw oneSSA) == Left err
          in all (arithResult 4294967295) [one,two]
            && systemsArtifactProgram artifact == systemsArtifactProgram otherArtifact
            && verifyRunnableSourceProjection file source artifact == Right ()
            && verifyRunnableSourceProjection file alternate otherArtifact == Right ()
            && verifyRunnableSourceProjection file source otherArtifact == projectionRefusal
            && verifyRunnableSourceProjection file alternate artifact == projectionRefusal
            && drop 2 (Text.lines (n1bLLVMText oneSSA)) == rows False
            && drop 2 (Text.lines (n1bLLVMText twoSSA)) == rows True
            && verifyN1BRaw target file source (n1bRaw oneSSA) == Right oneSSA
            && verifyN1BRaw target file alternate (n1bRaw twoSSA) == Right twoSSA
            && all refuses negative
            && case (n1bRaw oneSSA,n1bRaw twoSSA) of
              (N1BRaw tag graph llvm bytes [src,g,m,t],
               N1BRaw otherTag otherGraph otherLLVM otherText [otherSrc,otherG,otherM,otherT]) ->
                tag == otherTag && src /= otherSrc && graph /= otherGraph
                  && verifyN1BRaw target file source
                       (N1BRaw tag otherGraph otherLLVM otherText [src,otherG,otherM,otherT]) == shapeRefusal
                  && verifyN1BRaw target file alternate
                       (N1BRaw tag graph llvm bytes [otherSrc,g,m,t]) == shapeRefusal
              _ -> False
        _ -> False


-- 65535^2 leaves precisely 2*65535 below U32 max. The two
-- independently ordered equal-valued roots supply both the product and
-- its complement. Rewriting the expression as (a+1)*(b+1)-1
-- is not a legal checked evaluation: the successor square overflows.
-- Raising just one root instead leaves the product in range but makes
-- the final addition overflow; raising both reaches the product first.
closedSquareComplement :: Bool
closedSquareComplement = all check supportedCompilerTargets
  where
    file = "closed-square-complement.phil"
    fixture a b term = arithSource
      ("let a=" <> Text.justifyRight 10 '0' a <> "; let b="
        <> Text.justifyRight 10 '0' b <> "; return " <> term <> ";")
    ordered swapped = if swapped then ("%n1b1","%n1b0") else ("%n1b0","%n1b1")
    source productSwap sumSwap = fixture "65535" "65535"
      ((if productSwap then "(b*a)" else "(a*b)")
        <> "+" <> (if sumSwap then "(b+a)" else "(a+b)"))
    -- Keep both ordered operands explicit even when the scalar value and
    -- ordinary Systems program are identical.
    rows productSwap sumSwap =
      let (pl,pr) = ordered productSwap
          (sl,sr) = ordered sumSwap
      in [ "define i32 @main() {","entry:"
         , "  %n1b0 = add i32 0, 65535","  %n1b1 = add i32 0, 65535"
         , "  %n1b2 = mul i32 " <> pl <> ", " <> pr
         , "  %n1b3 = add i32 " <> sl <> ", " <> sr
         , "  %n1b4 = add i32 %n1b2, %n1b3","  ret i32 %n1b4","}" ]
    extent i j start end = UIntExtent i j start end start end
    refusal site whole operator op lhs rhs result = RunnableClosedUIntError
      (ClosedUIntOperation site whole operator op lhs rhs result
        (ClosedUIntResultOutOfRange 32 result))
    outer = refusal "s2:r" (extent 16 27 73 84) (extent 21 22 78 79)
      ClosedUIntAdd 4294901760 131071 4295032831
    negative =
      [ (fixture "65536" "65535" "(a*b)+(a+b)", outer)
      , (fixture "65535" "65536" "(b*a)+(b+a)", outer)
      , (fixture "65536" "65536" "(a*b)+(a+b)",
          refusal "s2:rLG" (extent 17 20 74 77) (extent 18 19 75 76)
            ClosedUIntMultiply 65536 65536 4294967296)
      , (fixture "65535" "65535" "(a+1)*(b+1)-1",
          refusal "s2:rL" (extent 16 27 73 84) (extent 21 22 78 79)
            ClosedUIntMultiply 65536 65536 4294967296) ]
    projectionRefusal = Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
    shapeRefusal = Left (RunnableClosedUIntError
      (ClosedUIntShape "closed U32 SSA evidence differs from exact original source"))
    check target =
      let original = source False False
      in case (compileRunnableForTarget target file original,compileN1BForTarget target file original) of
        (Right one,Right oneSSA) ->
          let artifact = runnableSystemsArtifact one
              rejects (bad,err) =
                compileRunnableForTarget target file bad == Left err
                  && verifyRunnableSourceProjection file bad artifact == Left err
                  && compileN1BForTarget target file bad == Left err
                  && verifyN1BRaw target file bad (n1bRaw oneSSA) == Left err
              accepts (productSwap,sumSwap) =
                let other = source productSwap sumSwap
                in case (compileRunnableForTarget target file other,compileN1BForTarget target file other) of
                  (Right two,Right twoSSA) ->
                    let alternative = runnableSystemsArtifact two
                        cross = productSwap || sumSwap
                    in arithResult 4294967295 two
                      && systemsArtifactProgram artifact == systemsArtifactProgram alternative
                      && verifyRunnableSourceProjection file other alternative == Right ()
                      && drop 2 (Text.lines (n1bLLVMText twoSSA)) == rows productSwap sumSwap
                      && verifyN1BRaw target file other (n1bRaw twoSSA) == Right twoSSA
                      && (not cross || (verifyRunnableSourceProjection file original alternative == projectionRefusal
                            && case (n1bRaw oneSSA,n1bRaw twoSSA) of
                              (N1BRaw tag graph _ _ [src,_,_,_],
                               N1BRaw otherTag otherGraph llvm bytes [otherSrc,g,m,t]) ->
                                tag == otherTag && src /= otherSrc && graph /= otherGraph
                                  && verifyN1BRaw target file original
                                       (N1BRaw tag otherGraph llvm bytes [src,g,m,t]) == shapeRefusal
                              _ -> False))
                  _ -> False
          in all accepts [(p,q) | p <- [False,True], q <- [False,True]] && all rejects negative
        _ -> False


-- Replacing an enclosing operator or an unreached right sibling cannot
-- change the exact first checked failure in a common left subtree. After
-- repairing that left subtree, evaluation must reach the right failure at
-- its own site, even when multiplication would return zero. Positive
-- controls retain both ordered equal-valued roots and all three operations.
closedRefusalContextReplacement :: Bool
closedRefusalContextReplacement = all check supportedCompilerTargets
  where
    file = "closed-refusal-context.phil"
    fixture left sign right = arithSource
      ("let a=4294967295; let b=4294967295; return (" <> left <> ")"
        <> sign <> right <> ";")
    operations = [("+","add"),("-","sub"),("*","mul")]
    extent i j start end = UIntExtent i j start end start end
    operationRefusal site whole operator op lhs rhs result = RunnableClosedUIntError
      (ClosedUIntOperation site whole operator op lhs rhs result
        (ClosedUIntResultOutOfRange 32 result))
    leftFailure = operationRefusal "s2:rLG" (extent 17 20 74 77) (extent 18 19 75 76)
      ClosedUIntAdd 4294967295 1 4294967296
    rightFailure = operationRefusal "s2:rRG" (extent 23 26 80 83) (extent 24 25 81 82)
      ClosedUIntAdd 4294967295 1 4294967296
    rightUnderflow = operationRefusal "s2:rRG" (extent 23 26 80 83) (extent 24 25 81 82)
      ClosedUIntSubtract 0 4294967295 (-4294967295)
    negatives =
      [ (fixture left sign right, leftFailure)
      | (sign,_) <- operations, left <- ["a+1","b+1"]
      , right <- ["(b+1)","missing","4294967296"] ]
      ++ [ (fixture left sign right, expected)
         | (sign,_) <- operations, left <- ["a-b","b-a"]
         , (right,expected) <- [("(b+1)",rightFailure),("(0-b)",rightUnderflow)] ]
    rows swapped mnemonic =
      let (l,r) = if swapped then ("%n1b1","%n1b0") else ("%n1b0","%n1b1")
      in [ "define i32 @main() {","entry:"
         , "  %n1b0 = add i32 0, 4294967295"
         , "  %n1b1 = add i32 0, 4294967295"
         , "  %n1b2 = sub i32 " <> l <> ", " <> r
         , "  %n1b3 = sub i32 " <> r <> ", " <> l
         , "  %n1b4 = " <> mnemonic <> " i32 %n1b2, %n1b3"
         , "  ret i32 %n1b4","}" ]
    positive swapped sign = if swapped
      then fixture "b-a" sign "(a-b)" else fixture "a-b" sign "(b-a)"
    projectionRefusal = Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
    shapeRefusal = Left (RunnableClosedUIntError
      (ClosedUIntShape "closed U32 SSA evidence differs from exact original source"))
    check target =
      let original = positive False "*"
      in case (compileRunnableForTarget target file original,compileN1BForTarget target file original) of
        (Right one,Right oneSSA) ->
          let artifact = runnableSystemsArtifact one
              rejects (source,expected) =
                compileRunnableForTarget target file source == Left expected
                  && verifyRunnableSourceProjection file source artifact == Left expected
                  && compileN1BForTarget target file source == Left expected
                  && verifyN1BRaw target file source (n1bRaw oneSSA) == Left expected
              accepts swapped (sign,mnemonic) =
                let source = positive swapped sign
                in case (compileRunnableForTarget target file source,compileN1BForTarget target file source) of
                  (Right other,Right otherSSA) ->
                    let alternative = runnableSystemsArtifact other
                    in arithResult 0 other
                      && systemsArtifactProgram artifact == systemsArtifactProgram alternative
                      && verifyRunnableSourceProjection file source alternative == Right ()
                      && drop 2 (Text.lines (n1bLLVMText otherSSA)) == rows swapped mnemonic
                      && verifyN1BRaw target file source (n1bRaw otherSSA) == Right otherSSA
                      && (source == original || (verifyRunnableSourceProjection file original alternative == projectionRefusal
                            && case (n1bRaw oneSSA,n1bRaw otherSSA) of
                              (N1BRaw tag graph _ _ [src,_,_,_],
                               N1BRaw otherTag otherGraph llvm bytes [otherSrc,g,m,t]) ->
                                tag == otherTag && src /= otherSrc && graph /= otherGraph
                                  && verifyN1BRaw target file original
                                       (N1BRaw tag otherGraph llvm bytes [src,g,m,t]) == shapeRefusal
                              _ -> False))
                  _ -> False
          in all rejects negatives
            && and [accepts swapped op | swapped <- [False,True], op <- operations]
        _ -> False


-- Unlike an immediate lexical read, each literal operand creates a fresh
-- SSA value even when an existing binding has its exact full-width value.
-- Moving the literals across the two subtractions changes the ordered
-- evidence, not the folded result. A one-step decrease in either binder
-- must still be refused at the first reached subtraction with a low lhs.
closedLiteralOperandIdentity :: Bool
closedLiteralOperandIdentity = all check supportedCompilerTargets
  where
    file = "closed-literal-operand-identity.phil"
    fixture a b reversedLeft reversedRight = arithSource
      ("let a=" <> a <> "; let b=" <> b <> "; return ("
        <> (if reversedLeft then "4294967295-a" else "a-4294967295")
        <> ")+(" <> (if reversedRight then "4294967295-b" else "b-4294967295") <> ");")
    high = "4294967295"
    low = "4294967294"
    source = fixture high high
    extent i j start end = UIntExtent i j start end start end
    underflow site whole operator = RunnableClosedUIntError
      (ClosedUIntOperation site whole operator ClosedUIntSubtract 4294967294 4294967295 (-1)
        (ClosedUIntResultOutOfRange 32 (-1)))
    leftFailure = underflow "s2:rLG" (extent 17 20 74 86) (extent 18 19 75 76)
    rightFailure = underflow "s2:rRG" (extent 23 26 89 101) (extent 24 25 90 91)
    negatives =
      [ (fixture low high False False, leftFailure)
      , (fixture low low False True, leftFailure)
      , (fixture low low False False, leftFailure)
      , (fixture high low True False, rightFailure)
      , (fixture low low True False, rightFailure) ]
    rows a b reversedLeft reversedRight =
      [ "define i32 @main() {", "entry:"
      , "  %n1b0 = add i32 0, " <> a
      , "  %n1b1 = add i32 0, " <> b
      , "  %n1b2 = add i32 0, 4294967295"
      , "  %n1b3 = sub i32 " <> (if reversedLeft then "%n1b2, %n1b0" else "%n1b0, %n1b2")
      , "  %n1b4 = add i32 0, 4294967295"
      , "  %n1b5 = sub i32 " <> (if reversedRight then "%n1b4, %n1b1" else "%n1b1, %n1b4")
      , "  %n1b6 = add i32 %n1b3, %n1b5"
      , "  ret i32 %n1b6", "}" ]
    projectionRefusal = Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
    shapeRefusal = Left (RunnableClosedUIntError
      (ClosedUIntShape "closed U32 SSA evidence differs from exact original source"))
    check target =
      let original = source False False
      in case (compileRunnableForTarget target file original,compileN1BForTarget target file original) of
        (Right one,Right oneSSA) ->
          let artifact = runnableSystemsArtifact one
              rejects (bad,expected) =
                compileRunnableForTarget target file bad == Left expected
                  && verifyRunnableSourceProjection file bad artifact == Left expected
                  && compileN1BForTarget target file bad == Left expected
                  && verifyN1BRaw target file bad (n1bRaw oneSSA) == Left expected
              accepts l r =
                let other = source l r
                in case (compileRunnableForTarget target file other,compileN1BForTarget target file other) of
                  (Right two,Right twoSSA) ->
                    let alternative = runnableSystemsArtifact two
                    in arithResult 0 two
                      && systemsArtifactProgram artifact == systemsArtifactProgram alternative
                      && verifyRunnableSourceProjection file other alternative == Right ()
                      && drop 2 (Text.lines (n1bLLVMText twoSSA)) == rows high high l r
                      && verifyN1BRaw target file other (n1bRaw twoSSA) == Right twoSSA
                      && (not (l || r) ||
                            (verifyRunnableSourceProjection file original alternative == projectionRefusal
                            && verifyRunnableSourceProjection file other artifact == projectionRefusal
                            && case (n1bRaw oneSSA,n1bRaw twoSSA) of
                              (N1BRaw tag graph llvm text [src,g,m,t],
                               N1BRaw otherTag otherGraph otherLLVM otherText [otherSrc,otherG,otherM,otherT]) ->
                                tag == otherTag && src /= otherSrc && graph /= otherGraph
                                  && verifyN1BRaw target file original
                                    (N1BRaw tag otherGraph otherLLVM otherText [src,otherG,otherM,otherT]) == shapeRefusal
                                  && verifyN1BRaw target file other
                                    (N1BRaw otherTag graph llvm text [otherSrc,g,m,t]) == shapeRefusal
                              _ -> False))
                  _ -> False
              repaired a b l r expected =
                let other = fixture a b l r
                in case (compileRunnableForTarget target file other,compileN1BForTarget target file other) of
                  (Right two,Right twoSSA) ->
                    arithResult expected two
                      && verifyRunnableSourceProjection file other (runnableSystemsArtifact two) == Right ()
                      && drop 2 (Text.lines (n1bLLVMText twoSSA)) == rows a b l r
                      && verifyN1BRaw target file other (n1bRaw twoSSA) == Right twoSSA
                  _ -> False
          in and [accepts l r | l <- [False,True], r <- [False,True]]
            && repaired low low True True 2
            && repaired low high True False 1
            && repaired high low False True 1
            && all rejects negatives
        _ -> False


-- The bound-intermediate matrix checks two declarations over two roots.
-- Here three independently declared roots feed a single return expression:
-- both tree shapes must retain the exact reached operation and ordered SSA
-- operands, including when all three roots have the same mathematical value.
closedThreeBindingGroupingMatrix :: Bool
closedThreeBindingGroupingMatrix = all check supportedCompilerTargets
  where
    file = "closed-three-binding-grouping-matrix.phil"
    high = 4294967295 :: Integer
    decimal = Text.pack . show
    pad = Text.justifyRight 10 '0' . decimal
    operands =
      [ (0,0,0), (1,1,1), (2,2,2), (high,high,high)
      , (0,65536,65536), (65536,65536,0), (0,0,1), (1,0,0)
      , (high,1,1), (1,1,high), (65535,65537,1), (1,65535,65537)
      , (2147483648,2147483648,1) ]
    operators =
      [ ("+","add",ClosedUIntAdd,(+)), ("-","sub",ClosedUIntSubtract,(-))
      , ("*","mul",ClosedUIntMultiply,(*)) ]
    inRange value = value >= 0 && value <= high
    extent i j start end = UIntExtent i j start end start end
    prefix a b c = "let a=" <> pad a <> "; let b=" <> pad b
      <> "; let c=" <> pad c <> "; return "
    fixture a b c l r groupedLeft = arithSource (prefix a b c
      <> (if groupedLeft then "(a" <> l <> "b)" <> r <> "c"
          else "a" <> l <> "(b" <> r <> "c)") <> ";")
    refusal site whole operator op lhs rhs result = RunnableClosedUIntError
      (ClosedUIntOperation site whole operator op lhs rhs result
        (ClosedUIntResultOutOfRange 32 result))
    outerExtent = extent 21 28 91 98
    carrier = arithSource "return 0+0;"
    check target =
      case (compileRunnableForTarget target file carrier,compileN1BForTarget target file carrier) of
        (Right runnable,Right ssa) ->
          and [exercise target runnable ssa a b c first second groupedLeft
              | (a,b,c) <- operands, first <- operators, second <- operators
              , groupedLeft <- [False,True]]
        _ -> False
    exercise target runnable ssa a b c (l,lt,lo,lf) (r,rt,ro,rf) groupedLeft =
      let source = fixture a b c l r groupedLeft
          inner = if groupedLeft then lf a b else rf b c
          result = if groupedLeft then rf inner c else lf a inner
          wanted
            | not (inRange inner) = Left (if groupedLeft
                then refusal "s3:rLG" (extent 22 25 92 95) (extent 23 24 93 94) lo a b inner
                else refusal "s3:rRG" (extent 24 27 94 97) (extent 25 26 95 96) ro b c inner)
            | not (inRange result) = Left (if groupedLeft
                then refusal "s3:r" outerExtent (extent 26 27 96 97) ro inner c result
                else refusal "s3:r" outerExtent (extent 22 23 92 93) lo a inner result)
            | otherwise = Right result
          ssaRows =
            [ "define i32 @main() {","entry:"
            , "  %n1b0 = add i32 0, " <> decimal a
            , "  %n1b1 = add i32 0, " <> decimal b
            , "  %n1b2 = add i32 0, " <> decimal c ]
            ++ (if groupedLeft
                then ["  %n1b3 = " <> lt <> " i32 %n1b0, %n1b1"
                     ,"  %n1b4 = " <> rt <> " i32 %n1b3, %n1b2"]
                else ["  %n1b3 = " <> rt <> " i32 %n1b1, %n1b2"
                     ,"  %n1b4 = " <> lt <> " i32 %n1b0, %n1b3"])
            ++ ["  ret i32 %n1b4","}"]
      in case wanted of
        Left err ->
          compileRunnableForTarget target file source == Left err
            && verifyRunnableSourceProjection file source (runnableSystemsArtifact runnable) == Left err
            && compileN1BForTarget target file source == Left err
            && verifyN1BRaw target file source (n1bRaw ssa) == Left err
        Right value -> case (compileRunnableForTarget target file source,
                            compileN1BForTarget target file source) of
          (Right checked,Right checkedSSA) ->
            arithResult value checked
              && verifyRunnableSourceProjection file source (runnableSystemsArtifact checked) == Right ()
              && drop 2 (Text.lines (n1bLLVMText checkedSSA)) == ssaRows
              && verifyN1BRaw target file source (n1bRaw checkedSSA) == Right checkedSSA
              && (a /= b || b /= c || crossReplay target source checked checkedSSA
                    (fixture a b c l r (not groupedLeft)) value)
          _ -> False
    crossReplay target source checked checkedSSA alternative value =
      case (compileRunnableForTarget target file alternative,
            compileN1BForTarget target file alternative) of
        (Right other,Right otherSSA) | arithResult value other ->
          let one = runnableSystemsArtifact checked
              two = runnableSystemsArtifact other
          in systemsArtifactProgram one == systemsArtifactProgram two
            && verifyRunnableSourceProjection file source two ==
                Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
            && case (n1bRaw checkedSSA,n1bRaw otherSSA) of
              (N1BRaw tag graph _ _ [src,_,_,_],
               N1BRaw otherTag otherGraph llvm bytes [otherSrc,g,m,t]) ->
                tag == otherTag && src /= otherSrc && graph /= otherGraph
                  && verifyN1BRaw target file source
                       (N1BRaw tag otherGraph llvm bytes [src,g,m,t]) ==
                     Left (RunnableClosedUIntError
                       (ClosedUIntShape "closed U32 SSA evidence differs from exact original source"))
              _ -> False
        _ -> True


-- A four-root, unparenthesized chain combines multiplicative precedence
-- and additive left association. The product, first additive operation,
-- and final operation have three distinct refusal sites. In particular,
-- an eventual subtraction does not rescue an overflowing prefix sum.
-- Explicitly grouping the intended parse preserves the SSA but not the
-- exact source graph, even with four equal-valued independent binders.
closedUnparenthesizedMixedChain :: Bool
closedUnparenthesizedMixedChain = all check supportedCompilerTargets
  where
    file = "closed-unparenthesized-mixed-chain.phil"
    high = 4294967295 :: Integer
    decimal = Text.pack . show
    pad = Text.justifyRight 10 '0' . decimal
    operands =
      [ (high,65535,65537,high), (high-1,65535,65537,0)
      , (high,65536,65536,0), (high,65535,65535,high)
      , (high,1,1,1), (0,high,1,high), (1,1,1,1)
      , (0,0,0,0), (high,0,0,high), (0,65535,65537,high)
      , (high,high,high,high), (65535,65535,65535,65535) ]
    variants =
      [ ("-","sub",ClosedUIntSubtract,(-),"+","add",ClosedUIntAdd,(+))
      , ("+","add",ClosedUIntAdd,(+),"-","sub",ClosedUIntSubtract,(-)) ]
    inRange value = value >= 0 && value <= high
    extent i j start end = UIntExtent i j start end start end
    fixture a b c d first second grouped = arithSource
      ("let a=" <> pad a <> "; let b=" <> pad b
        <> "; let c=" <> pad c <> "; let d=" <> pad d <> "; return "
        <> (if grouped then "(a" <> first <> "(b*c))" <> second <> "d"
            else "a" <> first <> "b*c" <> second <> "d") <> ";")
    refusal site whole operator op lhs rhs result = RunnableClosedUIntError
      (ClosedUIntOperation site whole operator op lhs rhs result
        (ClosedUIntResultOutOfRange 32 result))
    carrier = arithSource "return 0+0;"
    projectionRefusal = Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
    shapeRefusal = Left (RunnableClosedUIntError
      (ClosedUIntShape "closed U32 SSA evidence differs from exact original source"))
    check target = case (compileRunnableForTarget target file carrier,
                         compileN1BForTarget target file carrier) of
      (Right runnable,Right ssa) ->
        and [exercise target runnable ssa a b c d variant
            | (a,b,c,d) <- operands, variant <- variants]
      _ -> False
    exercise target runnable ssa a b c d (first,firstTag,firstOp,firstEval,
                                         second,secondTag,secondOp,secondEval) =
      let source = fixture a b c d first second False
          grouped = fixture a b c d first second True
          productValue = b*c
          prefixValue = firstEval a productValue
          result = secondEval prefixValue d
          wanted
            | not (inRange productValue) = Left
                (refusal "s4:rLR" (extent 28 31 111 114) (extent 29 30 112 113)
                  ClosedUIntMultiply b c productValue)
            | not (inRange prefixValue) = Left
                (refusal "s4:rL" (extent 26 31 109 114) (extent 27 28 110 111)
                  firstOp a productValue prefixValue)
            | not (inRange result) = Left
                (refusal "s4:r" (extent 26 33 109 116) (extent 31 32 114 115)
                  secondOp prefixValue d result)
            | otherwise = Right result
          ssaRows =
            [ "define i32 @main() {","entry:"
            , "  %n1b0 = add i32 0, " <> decimal a
            , "  %n1b1 = add i32 0, " <> decimal b
            , "  %n1b2 = add i32 0, " <> decimal c
            , "  %n1b3 = add i32 0, " <> decimal d
            , "  %n1b4 = mul i32 %n1b1, %n1b2"
            , "  %n1b5 = " <> firstTag <> " i32 %n1b0, %n1b4"
            , "  %n1b6 = " <> secondTag <> " i32 %n1b5, %n1b3"
            , "  ret i32 %n1b6","}" ]
      in case wanted of
        Left err ->
          compileRunnableForTarget target file source == Left err
            && verifyRunnableSourceProjection file source (runnableSystemsArtifact runnable) == Left err
            && compileN1BForTarget target file source == Left err
            && verifyN1BRaw target file source (n1bRaw ssa) == Left err
        Right value -> case (compileRunnableForTarget target file source,
                            compileN1BForTarget target file source,
                            compileRunnableForTarget target file grouped,
                            compileN1BForTarget target file grouped) of
          (Right one,Right oneSSA,Right two,Right twoSSA) ->
            let original = runnableSystemsArtifact one
                alternate = runnableSystemsArtifact two
            in all (arithResult value) [one,two]
              && systemsArtifactProgram original == systemsArtifactProgram alternate
              && verifyRunnableSourceProjection file source original == Right ()
              && verifyRunnableSourceProjection file grouped alternate == Right ()
              && verifyRunnableSourceProjection file source alternate == projectionRefusal
              && verifyRunnableSourceProjection file grouped original == projectionRefusal
              && all ((== ssaRows) . drop 2 . Text.lines . n1bLLVMText) [oneSSA,twoSSA]
              && verifyN1BRaw target file source (n1bRaw oneSSA) == Right oneSSA
              && verifyN1BRaw target file grouped (n1bRaw twoSSA) == Right twoSSA
              && case (n1bRaw oneSSA,n1bRaw twoSSA) of
                (N1BRaw tag graph llvm bytes [src,g,m,t],
                 N1BRaw otherTag otherGraph otherLLVM otherBytes [otherSrc,otherG,otherM,otherT]) ->
                  tag == otherTag && src /= otherSrc && graph /= otherGraph && g /= otherG
                    && llvm == otherLLVM && bytes == otherBytes && [m,t] == [otherM,otherT]
                    && verifyN1BRaw target file source
                         (N1BRaw tag otherGraph llvm bytes [src,otherG,m,t]) == shapeRefusal
                    && verifyN1BRaw target file grouped
                         (N1BRaw otherTag graph otherLLVM otherBytes [otherSrc,g,otherM,otherT]) == shapeRefusal
                _ -> False
          _ -> False


-- Source identifiers resembling generated registers still resolve only in
-- the lexical environment. The two maximum-valued roots are named in the
-- reverse order of their allocated registers; aliases named after the
-- *future* subtraction and product registers must not capture those nodes.
closedSSANamespaceSeparation :: Bool
closedSSANamespaceSeparation = all check supportedCompilerTargets
  where
    file = "closed-ssa-namespace.phil"
    prefix = "let n1b1=4294967295; let n1b0=4294967295; let n1b3=n1b1; let n1b2=n1b0; return "
    fixture expression = arithSource (prefix <> expression <> ";")
    first = fixture "(n1b3-n1b2)*n1b1"
    second = fixture "(n1b2-n1b3)*n1b1"
    productRefusal = ClosedUIntOperation "s4:rLG"
      (UIntExtent 27 30 110 119 110 119) (UIntExtent 28 29 114 115 114 115)
      ClosedUIntMultiply 4294967295 4294967295 18446744065119617025
      (ClosedUIntResultOutOfRange 32 18446744065119617025)
    negative =
      [ (arithSource "let n1b1=4294967295; return n1b0+0;",
          ClosedUIntUnbound "s1:rL" "n1b0")
      , (arithSource "let n1b1=4294967295; let n1b0=4294967295; let p=n1b1-n1b0; return n1b2+0;",
          ClosedUIntUnbound "s3:rL" "n1b2")
      , (arithSource "let n1b1=1+2; let n1b0=1; let n1b3=n1b3; return n1b0+0;",
          ClosedUIntUnbound "s2:r" "n1b3")
      , (fixture "(n1b3*n1b2)*n1b1",productRefusal) ]
    rows lhs rhs =
      [ "define i32 @main() {","entry:"
      , "  %n1b0 = add i32 0, 4294967295"
      , "  %n1b1 = add i32 0, 4294967295"
      , "  %n1b2 = sub i32 " <> lhs <> ", " <> rhs
      , "  %n1b3 = mul i32 %n1b2, %n1b0"
      , "  ret i32 %n1b3","}" ]
    -- Pin the public projection trace instead of exposing the opaque N1B
    -- graph constructors merely for a test. Exact SSA rows and reciprocal
    -- verified raw graph rejection independently cover register order.
    lexicalRows swapped artifact =
      let use index site extent name binder rhs root =
            testRow index ("N",[site,extent,name,binder,rhs,root,"32","4294967295"])
          left name binder rhs root = use 10 "s4:rLGL" "27,28,110,114,110,114" name binder rhs root
          right name binder rhs root = use 11 "s4:rLGR" "29,30,115,119,115,119" name binder rhs root
          root1 = "source.value.n1b1"
          root0 = "source.value.n1b0"
          expected =
            [ use 6 "s2:r" "18,19,81,85,81,85" "n1b1" "b0:6" "s0:r" root1
            , testRow 7 ("L",["2","15,20,72,87,72,87","b2:16","16,17,76,80,76,80",
                "n1b3","s2:r","alias",root1,"b0:6","32","4294967295"])
            , use 8 "s3:r" "23,24,96,100,96,100" "n1b0" "b1:11" "s1:r" root0
            , testRow 9 ("L",["3","20,25,87,102,87,102","b3:21","21,22,91,95,91,95",
                "n1b2","s3:r","alias",root0,"b1:11","32","4294967295"])
            , if swapped then left "n1b2" "b3:21" "s3:r" root0
                         else left "n1b3" "b2:16" "s2:r" root1
            , if swapped then right "n1b3" "b2:16" "s2:r" root1
                         else right "n1b2" "b3:21" "s3:r" root0
            , use 14 "s4:rR" "32,33,121,125,121,125" "n1b1" "b0:6" "s0:r" root1 ]
      in all (`elem` stageTraceRelation (systemsArtifactStageContract artifact)) expected
    projectionRefusal = Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
    ssaRefusal = Left (RunnableClosedUIntError
      (ClosedUIntShape "closed U32 SSA evidence differs from exact original source"))
    check target =
      case (compileRunnableForTarget target file first,compileN1BForTarget target file first,
            compileRunnableForTarget target file second,compileN1BForTarget target file second) of
        (Right one,Right oneSSA,Right two,Right twoSSA) ->
          let artifact = runnableSystemsArtifact one
              alternate = runnableSystemsArtifact two
              rejects (source,detail) =
                let expected = RunnableClosedUIntError detail
                in compileRunnableForTarget target file source == Left expected
                  && verifyRunnableSourceProjection file source artifact == Left expected
                  && compileN1BForTarget target file source == Left expected
                  && verifyN1BRaw target file source (n1bRaw oneSSA) == Left expected
          in all (arithResult 0) [one,two] && all rejects negative
            && systemsArtifactProgram artifact == systemsArtifactProgram alternate
            && verifyRunnableSourceProjection file first artifact == Right ()
            && verifyRunnableSourceProjection file second alternate == Right ()
            && verifyRunnableSourceProjection file first alternate == projectionRefusal
            && verifyRunnableSourceProjection file second artifact == projectionRefusal
            && verifyN1BRaw target file first (n1bRaw oneSSA) == Right oneSSA
            && verifyN1BRaw target file second (n1bRaw twoSSA) == Right twoSSA
            && drop 2 (Text.lines (n1bLLVMText oneSSA)) == rows "%n1b0" "%n1b1"
            && drop 2 (Text.lines (n1bLLVMText twoSSA)) == rows "%n1b1" "%n1b0"
            && case (n1bRaw oneSSA,n1bRaw twoSSA) of
              (N1BRaw tag graph llvm bytes [src,g,m,t],
               N1BRaw otherTag otherGraph otherLLVM otherBytes [otherSrc,otherG,otherM,otherT]) ->
                tag == otherTag && src /= otherSrc
                  && graph /= otherGraph
                  && lexicalRows False artifact && lexicalRows True alternate
                  && verifyN1BRaw target file first
                       (N1BRaw tag otherGraph otherLLVM otherBytes [src,otherG,otherM,otherT]) == ssaRefusal
                  && verifyN1BRaw target file second
                       (N1BRaw otherTag graph llvm bytes [otherSrc,g,m,t]) == ssaRefusal
              _ -> False
        _ -> False
