{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}

module Phil.Surface.Check.Engine
  ( checkSurfaceComponent
  , checkSurfaceComponentWithEvidence
  , traceSurfaceBorrowComponent
  , ProductEliminationRun (..)
  , traceSurfaceProductEliminationComponent
  , RecordProjectionRun (..)
  , checkSurfaceCheckedRecord
  , traceSurfaceCheckedRecord
  , SourceIfJoinRun (..)
  , checkSurfaceSourceIfJoinComponent
  , traceSurfaceSourceIfJoinComponent
  , SourceScopedIfJoinRun (..)
  , checkSurfaceScopedSourceIfJoinComponent
  , traceSurfaceScopedSourceIfJoinComponent
  , SourceBranchBorrowObservation (..)
  , traceSurfaceSourceBranchBorrow
  , SourceBoolJoinInvariant (..)
  , SourceBoolJoinRun (..)
  , checkSurfaceSourceBoolJoinComponent
  , traceSurfaceSourceBoolJoinComponent
  , SourceLinearJoinRun (..)
  , checkSurfaceSourceLinearJoinComponent
  , traceSurfaceSourceLinearJoinComponent
  , SourceTwoBoolJoinRun (..)
  , checkSurfaceSourceTwoBoolJoinComponent
  , traceSurfaceSourceTwoBoolJoinComponent
  , SourceBoolLoopRun (..)
  , checkSurfaceSourceBoolLoopComponent
  , traceSurfaceSourceBoolLoopComponent
  , SourceBoolLoopBreakRun (..)
  , checkSurfaceSourceBoolLoopBreakComponent
  , traceSurfaceSourceBoolLoopBreakComponent
  , SourceLinearLoopRun (..)
  , checkSurfaceSourceLinearLoopComponent
  , traceSurfaceSourceLinearLoopComponent
  , BorrowTracePhase (..)
  , BorrowTraceCheckpoint (..)
  , BorrowTraceResourceObservation (..)
  , observeBorrowTraceResource
  , BorrowTraceRun (..)
  ) where

import Phil.Core.DataDestruction (OwnedField (..))
import Phil.Surface.GrammarV1.BinderScope (grammarV1ResolvedBinderCoreName)
import Phil.Surface.GrammarV1.CheckedRecordProjection
import Phil.Surface.GrammarV1.RecordSourceIdentity
  ( checkedOwner
  , checkedOwnerType
  , checkedRecordFieldPlan
  , eliminateCheckedRecord
  )
import Control.Monad (foldM, unless, when)
import Data.List (find, foldl')
import qualified Data.Map.Strict as Map
import Data.Maybe (mapMaybe)
import qualified Data.Set as Set
import Data.Set (Set)
import Data.Text (Text)
import qualified Data.Text as Text
import Phil.Core.Checker (CheckState (..))
import Phil.Core.Context
  ( ResourceContext (..)
  , consumeLinear
  , endSharedLoan
  , ensureComplete
  , insertBinding
  , joinContinuing
  , startSharedLoan
  )
import qualified Phil.Core.DataMode as ProductDataMode
import Phil.Core.Decision
  ( checkDecisionCertificate
  , proposeDecisionCertificate
  )
import Phil.Core.Focusing
  ( FocusMechanism (..)
  , FocusPlan (..)
  , FocusedRequirement (..)
  , checkBranchExhaustiveness
  , elaborateRefTermAs
  , focusProposition
  )
import Phil.Core.Recognition
  ( beginRawLoan
  , commitContext
  , commitReceive
  , failPendingRecognition
  , receiveFrame
  , receiveFrameContext
  , receivePendingSpec
  , parsedPendingOwner
  , parsedValueName
  , rawGrammarId
  , recognitionPendingOwner
  , trustedRecognitionFailure
  , trustedRecognitionSuccess
  )
import Phil.Core.Refinement
  ( evidenceProposition
  , normalizeProposition
  , normalizeRefTerm
  )
import Phil.Core.Session
  ( MessageSpec (..)
  , SessionError (..)
  , SessionStep (..)
  , closeEndpoint
  , exposeSessionHead
  , instantiateMessageStep
  , offerEndpoint
  , receiveEndpoint
  , selectEndpoint
  , sendEndpoint
  )
import Phil.Core.Syntax
  ( Branch (..)
  , Control (..)
  , ProductElementType (..)
  , GrammarId (..)
  , Mode (..)
  , Name (..)
  , Outcome (..)
  , PendingRecvSpec (..)
  , Proposition (..)
  , RefSort (..)
  , RefTerm (..)
  , Session (..)
  , Ty (..)
  , Value (..)
  )
import Phil.Core.Value
  ( EqualityBoundary (..)
  , ValueResult (..)
  , checkValue
  , checkValueUsing
  , compareTypes
  )
import Phil.Surface.Check.DigestSubjectCertification
  ( certifyDigestSubject )
import Phil.Surface.Check.Support
import Phil.Surface.Check.Types
import Phil.Surface.Elaborate
  ( elaborateProposition
  , elaborateRefTerm
  )
import Phil.Surface.Syntax
  ( Block (..)
  , BranchValue (..)
  , CaseArm (..)
  , CasePattern (..)
  , Component (..)
  , FailureTarget (..)
  , Fallback (..)
  , Located (..)
  , Parameter (..)
  , Pattern (..)
  , SourceSpan
  , Statement (..)
  , SurfaceExpression (..)
  , pattern InvokeExpression
  , SurfaceProposition
  , SurfaceType
  )

checkSurfaceComponent
  :: SurfaceEnvironment
  -> Located Component
  -> Either SurfaceCheckError SurfaceCheckResult
checkSurfaceComponent environment locatedComponent =
  fst <$> checkSurfaceComponentWithEvidence environment locatedComponent

-- | The normal checker and source-use observation share ONE real transition.
-- E2 must later seal this data under an actual rechecked raw-source producer.
checkSurfaceComponentWithEvidence
  :: SurfaceEnvironment
  -> Located Component
  -> Either SurfaceCheckError (SurfaceCheckResult, [SourceEvidenceEvent])
checkSurfaceComponentWithEvidence environment locatedComponent = do
  initial <- initializeState environment (locatedValue locatedComponent)
  checkProvides environment initial (locatedValue locatedComponent)
  paths <- checkBlock environment initial (componentBody (locatedValue locatedComponent))
  finalPaths <- mapM (finalizePath environment (locatedSpan locatedComponent)) paths
  let result = SurfaceCheckResult
        { checkedComponentName = componentName (locatedValue locatedComponent)
        , checkedTerminalControls = map toCoreControl finalPaths
        }
  Right (result, unionEventHistories (map pathState finalPaths))

-- | Keep branch-specific event records while collapsing only genuinely shared
-- pre-fork events. All successful static alternatives are observations.
unionEventHistories :: [SurfaceState] -> [SourceEvidenceEvent]
unionEventHistories = foldl' add []
  where
    add prior state = foldl' addOne prior (stateEvidenceEvents state)
    addOne prior event
      | event `elem` prior = prior
      | otherwise = prior ++ [event]

recordSourceEvidence :: SourceSpan -> SourceEvidenceUse -> SurfaceState -> SurfaceState
recordSourceEvidence site use state =
  let event = SourceEvidenceEvent
        { sourceEvidenceSite = site
        , sourceEvidenceBranchRoute = stateEvidenceBranchRoute state
        , sourceEvidenceOrdinal = stateEvidenceNextOrdinal state
        , sourceEvidenceUse = use
        }
  in state
    { stateEvidenceEvents = stateEvidenceEvents state ++ [event]
    , stateEvidenceNextOrdinal = stateEvidenceNextOrdinal state + 1
    }

enterEvidenceBranch :: SourceSpan -> Text -> SurfaceState -> SurfaceState
enterEvidenceBranch site label state = state
  { stateEvidenceBranchRoute =
      stateEvidenceBranchRoute state ++ [SourceEvidenceBranch site label]
  }

commonEvidenceRoute :: [[SourceEvidenceBranch]] -> [SourceEvidenceBranch]
commonEvidenceRoute [] = []
commonEvidenceRoute (first : rest) = foldl' common first rest
  where
    common left right = map fst $ takeWhile (uncurry (==)) (zip left right)

-- | A bounded, source-authorized two-predecessor if/join evaluation.
-- Both successor paths are checked against the SAME exact production initial
-- context; this is static branch checking, not a runtime choice or scheduler.
-- One terminal predecessor never participates in the continuing Core join.
-- All evaluation, join, return and terminal checks use the ordinary production
-- checker functions; there is no synthesized/trusted post-state.
data SourceIfJoinRun = SourceIfJoinRun
  { sourceIfJoinBefore :: Maybe ResourceContext
  , sourceIfJoinThenPaths :: [ResourceContext]
  , sourceIfJoinElsePaths :: [ResourceContext]
  , sourceIfJoinJoined :: Maybe ResourceContext
  , sourceIfJoinContinuingCount :: Int
  , sourceIfJoinTerminalCount :: Int
  , sourceIfJoinOutcome :: Either SurfaceCheckError SurfaceCheckResult
  } deriving (Eq, Show)

-- | Ordinary projection: only the result of the actual production run.
checkSurfaceSourceIfJoinComponent
  :: SurfaceEnvironment -> Located Component
  -> Located Block -> Located Block -> Located Statement
  -> Either SurfaceCheckError SurfaceCheckResult
checkSurfaceSourceIfJoinComponent env component left right result =
  sourceIfJoinOutcome (traceSurfaceSourceIfJoinComponent env component left right result)

-- | Exact recorded resource maps for the two source-derived predecessor
-- blocks. A failed predecessor has no fabricated successor. A join failure
-- retains the independently executed predecessor contexts but no joined
-- resource context. Terminal predecessors are excluded by joinExclusive.
traceSurfaceSourceIfJoinComponent
  :: SurfaceEnvironment -> Located Component
  -> Located Block -> Located Block -> Located Statement
  -> SourceIfJoinRun
traceSurfaceSourceIfJoinComponent env locatedComponent thenBlock elseBlock afterJoin =
  case initializeState env component of
    Left err -> emptyRun (Left err)
    Right initial ->
      case checkProvides env initial component of
        Left err -> (emptyRun (Left err))
          { sourceIfJoinBefore = Just (coreContext initial) }
        Right () ->
          let before = coreContext initial
              leftRun = checkBlock env initial thenBlock
          in case leftRun of
            Left err -> (emptyRun (Left err))
              { sourceIfJoinBefore = Just before }
            Right left ->
              let leftContexts = map (coreContext . pathState) left
                  rightRun = checkBlock env initial elseBlock
              in case rightRun of
                Left err -> (emptyRun (Left err))
                  { sourceIfJoinBefore = Just before
                  , sourceIfJoinThenPaths = leftContexts }
                Right right ->
                  let rightContexts = map (coreContext . pathState) right
                      allPaths = left ++ right
                      continuing = filter ((== PathContinue) . pathControl) allPaths
                      stopped = filter ((/= PathContinue) . pathControl) allPaths
                      snapshot errorValue joined = SourceIfJoinRun
                        { sourceIfJoinBefore = Just before
                        , sourceIfJoinThenPaths = leftContexts
                        , sourceIfJoinElsePaths = rightContexts
                        , sourceIfJoinJoined = joined
                        , sourceIfJoinContinuingCount = length continuing
                        , sourceIfJoinTerminalCount = length stopped
                        , sourceIfJoinOutcome = errorValue }
                  in case joinExclusive (locatedSpan afterJoin) allPaths of
                    Left err -> snapshot (Left err) Nothing
                    Right joinedPaths ->
                      let joinedContext = case filter ((== PathContinue) . pathControl) joinedPaths of
                            [one] -> Just (coreContext (pathState one))
                            _ -> Nothing
                          continuingJoined = filter
                            ((== PathContinue) . pathControl) joinedPaths
                          stoppedJoined = filter
                            ((/= PathContinue) . pathControl) joinedPaths
                          finished = do
                            when (null continuingJoined) $
                              throw afterJoin ControlAfterTerminal
                                "statement occurs after all incoming paths terminated"
                            advanced <- concat <$> mapM
                              (checkStatement env afterJoin) continuingJoined
                            final <- mapM
                              (finalizePath env (locatedSpan locatedComponent))
                              (stoppedJoined ++ advanced)
                            Right SurfaceCheckResult
                              { checkedComponentName = componentName component
                              , checkedTerminalControls = map toCoreControl final }
                      in snapshot finished joinedContext
  where
    component = locatedValue locatedComponent
    coreContext state = resourceContext (stateCore state)
    emptyRun result = SourceIfJoinRun
      { sourceIfJoinBefore = Nothing
      , sourceIfJoinThenPaths = []
      , sourceIfJoinElsePaths = []
      , sourceIfJoinJoined = Nothing
      , sourceIfJoinContinuingCount = 0
      , sourceIfJoinTerminalCount = 0
      , sourceIfJoinOutcome = result }

-- | A source-authorized, two-predecessor scope exit. Raw checkpoints are
-- produced by the real production checkBlock before pruneScopedPath; the
-- post-prune checkpoints are observed only if the actual scope exit succeeds.
-- A failure has no fabricated post-prune or joined successor.
data SourceScopedIfJoinRun = SourceScopedIfJoinRun
  { scopedIfJoinBefore :: Maybe ResourceContext
  , scopedIfJoinThenRaw :: [ResourceContext]
  , scopedIfJoinThenPruned :: [ResourceContext]
  , scopedIfJoinElseRaw :: [ResourceContext]
  , scopedIfJoinElsePruned :: [ResourceContext]
  , scopedIfJoinJoined :: Maybe ResourceContext
  , scopedIfJoinOutcome :: Either SurfaceCheckError SurfaceCheckResult
  } deriving (Eq, Show)

-- | This non-tracing path uses exactly the existing production checker
-- operations. It is an opt-in source-checked two-predecessor adapter, not
-- a new generic SurfaceExpression if constructor.
checkSurfaceScopedSourceIfJoinComponent
  :: SurfaceEnvironment -> Located Component
  -> Located Block -> Located Block -> [Located Statement]
  -> Either SurfaceCheckError SurfaceCheckResult
checkSurfaceScopedSourceIfJoinComponent env locatedComponent thenBlock elseBlock afterJoin = do
  let component = locatedValue locatedComponent
  initial <- initializeState env component
  checkProvides env initial component
  let scoped block = do
        raw <- checkBlock env initial block
        mapM
          (pruneScopedPath (locatedSpan block)
            (Map.keysSet (stateBindings initial)))
          raw
  left <- scoped thenBlock
  right <- scoped elseBlock
  joined <- joinExclusive (locatedSpan elseBlock) (left ++ right)
  returned <- checkStatements env joined afterJoin
  finished <- mapM
    (finalizePath env (locatedSpan locatedComponent))
    returned
  Right SurfaceCheckResult
    { checkedComponentName = componentName component
    , checkedTerminalControls = map toCoreControl finished
    }

-- | The same production checks, with raw and pruned native contexts at
-- each successful cut. A failed branch-pruning step records only its raw
-- predecessor, not an imaginary continuing post-state or partner branch.
traceSurfaceScopedSourceIfJoinComponent
  :: SurfaceEnvironment -> Located Component
  -> Located Block -> Located Block -> [Located Statement]
  -> SourceScopedIfJoinRun
traceSurfaceScopedSourceIfJoinComponent env locatedComponent thenBlock elseBlock afterJoin =
  case initializeState env component of
    Left err -> emptyRun (Left err)
    Right initial -> case checkProvides env initial component of
      Left err -> (emptyRun (Left err))
        { scopedIfJoinBefore = Just (coreContext initial) }
      Right () ->
        let before = coreContext initial
            incoming = Map.keysSet (stateBindings initial)
            rawLeft = checkBlock env initial thenBlock
        in case rawLeft of
          Left err -> (emptyRun (Left err))
            { scopedIfJoinBefore = Just before }
          Right leftPaths ->
            let leftRaw = map (coreContext . pathState) leftPaths
                cleanedLeft = mapM
                  (pruneScopedPath (locatedSpan thenBlock) incoming)
                  leftPaths
            in case cleanedLeft of
              Left err -> (emptyRun (Left err))
                { scopedIfJoinBefore = Just before
                , scopedIfJoinThenRaw = leftRaw }
              Right left ->
                let leftClean = map (coreContext . pathState) left
                    rawRight = checkBlock env initial elseBlock
                in case rawRight of
                  Left err -> (emptyRun (Left err))
                    { scopedIfJoinBefore = Just before
                    , scopedIfJoinThenRaw = leftRaw
                    , scopedIfJoinThenPruned = leftClean }
                  Right rightPaths ->
                    let rightRaw = map (coreContext . pathState) rightPaths
                        cleanedRight = mapM
                          (pruneScopedPath (locatedSpan elseBlock) incoming)
                          rightPaths
                        snapshot errorValue rightClean joined = SourceScopedIfJoinRun
                          { scopedIfJoinBefore = Just before
                          , scopedIfJoinThenRaw = leftRaw
                          , scopedIfJoinThenPruned = leftClean
                          , scopedIfJoinElseRaw = rightRaw
                          , scopedIfJoinElsePruned = rightClean
                          , scopedIfJoinJoined = joined
                          , scopedIfJoinOutcome = errorValue }
                    in case cleanedRight of
                      Left err -> snapshot (Left err) [] Nothing
                      Right right ->
                        let rightClean = map (coreContext . pathState) right
                            allPaths = left ++ right
                        in case joinExclusive (locatedSpan elseBlock) allPaths of
                          Left err -> snapshot (Left err) rightClean Nothing
                          Right joinedPaths ->
                            let joinedContext =
                                  case filter ((== PathContinue) . pathControl) joinedPaths of
                                    [one] -> Just (coreContext (pathState one))
                                    _ -> Nothing
                                result = do
                                  after <- checkStatements env joinedPaths afterJoin
                                  finished <- mapM
                                    (finalizePath env (locatedSpan locatedComponent))
                                    after
                                  Right SurfaceCheckResult
                                    { checkedComponentName = componentName component
                                    , checkedTerminalControls = map toCoreControl finished
                                    }
                            in snapshot result rightClean joinedContext
  where
    component = locatedValue locatedComponent
    coreContext state = resourceContext (stateCore state)
    emptyRun result = SourceScopedIfJoinRun
      { scopedIfJoinBefore = Nothing
      , scopedIfJoinThenRaw = []
      , scopedIfJoinThenPruned = []
      , scopedIfJoinElseRaw = []
      , scopedIfJoinElsePruned = []
      , scopedIfJoinJoined = Nothing
      , scopedIfJoinOutcome = result }

-- | Observe one actual production borrow inside a source-projected branch.
-- The ordinary checker uses evalBorrow through checkBlock. This observer calls
-- that same evalBorrowTraced implementation independently from the identical
-- initial state; exact source tests require its error classification to agree
-- with the branch execution. An error retains only reached checkpoints, never
-- an invented loan-close or post-join context.
data SourceBranchBorrowObservation = SourceBranchBorrowObservation
  { sourceBranchBorrowCuts :: [BorrowTraceCheckpoint]
  , sourceBranchBorrowOutcome :: Either SurfaceCheckError ()
  } deriving (Eq, Show)

-- | Deliberately bounded to a one-statement borrow-expression branch. Other
-- source statements have no loan trace: Nothing means not observed, not that
-- they were accepted. State initialization and source-scoped branch checking
-- are separate operations that must agree under the admitted fragment.
traceSurfaceSourceBranchBorrow
  :: SurfaceEnvironment
  -> Located Component
  -> Located Block
  -> Maybe SourceBranchBorrowObservation
traceSurfaceSourceBranchBorrow env component branch =
  case blockStatements (locatedValue branch) of
    [Located _ (ExpressionStatement locatedBorrow)] ->
      case locatedValue locatedBorrow of
        BorrowExpression owner view body ->
          Just $ case initializeState env (locatedValue component) of
            Left err -> SourceBranchBorrowObservation [] (Left err)
            Right initial ->
              case checkProvides env initial (locatedValue component) of
                Left err -> SourceBranchBorrowObservation [] (Left err)
                Right () ->
                  let (outcome, cuts) =
                        evalBorrowTraced env initial locatedBorrow owner view body
                  in SourceBranchBorrowObservation cuts (fmap (const ()) outcome)
        _ -> Nothing
    _ -> Nothing

-- | Only the source adapter may authorize these bounded propositions.
-- ProvenTrue represents the literal proposition true; ProvenReflexive
-- represents an equality whose two lexical occurrences resolve to the SAME
-- checked post-join binder. Unproved is never silently assumed.
data SourceBoolJoinInvariant
  = SourceBoolInvariantProvenTrue
  | SourceBoolInvariantProvenReflexive
  | SourceBoolInvariantUnproved
  deriving (Eq, Show)

-- | Actual production resource cut points for a single Bool join-state slot.
-- A failure records only the predecessor/join/telescope stages that were
-- reached. The slot is introduced through insertBindingMeta, not fabricated
-- as an arbitrary test-only ResourceContext.
data SourceBoolJoinRun = SourceBoolJoinRun
  { sourceBoolJoinBefore :: Maybe ResourceContext
  , sourceBoolJoinThen :: Maybe ResourceContext
  , sourceBoolJoinElse :: Maybe ResourceContext
  , sourceBoolJoinCoreJoined :: Maybe ResourceContext
  , sourceBoolJoinBound :: Maybe ResourceContext
  , sourceBoolJoinThenType :: Maybe (Mode, Ty)
  , sourceBoolJoinElseType :: Maybe (Mode, Ty)
  , sourceBoolJoinOutcome :: Either SurfaceCheckError SurfaceCheckResult
  } deriving (Eq, Show)

-- | One checked source predecessor whose final expression really evaluates to
-- an Unrestricted Bool. This is the PRODUCTION Surface checkValueBlock /
-- pruneScopedPath path; ownership effects are not synthesized or ignored.
checkBoolJoinPredecessor
  :: SurfaceEnvironment -> SurfaceState -> Located Block
  -> Either SurfaceCheckError SurfacePath
checkBoolJoinPredecessor env initial block = do
  raw <- checkValueBlock env initial block
  pruned <- mapM
    (pruneScopedPath (locatedSpan block) (Map.keysSet (stateBindings initial)))
    raw
  case pruned of
    [path@(SurfacePath PathContinue _
      (Just (RuntimeScalar scalar)))]
      | scalarType scalar == TyBool
      , decisionCarrierMode (scalarMode scalar) (scalarShape scalar)
          == Unrestricted ->
          Right path
    _ -> throw block TypeMismatch
      "join predecessor must produce one unrestricted Bool matching its checked state slot"

-- | Invariant discharge is deliberately narrower than source proposition
-- syntax. No caller-injected arbitrary logical predicate can be assumed.
checkBoolJoinInvariant
  :: SourceSpan -> SourceBoolJoinInvariant
  -> Either SurfaceCheckError ()
checkBoolJoinInvariant _ SourceBoolInvariantProvenTrue = Right ()
checkBoolJoinInvariant _ SourceBoolInvariantProvenReflexive = Right ()
checkBoolJoinInvariant span' SourceBoolInvariantUnproved =
  Left SurfaceCheckError
    { surfaceErrorSpan = span'
    , surfaceErrorClass = MissingEvidence
    , surfaceErrorDetail =
        "join invariant has no checked proof for this bounded source telescope"
    }

-- | Exact production projection for a two-arm Grammar-v1 source if with
-- one source-checked Bool slot, followed by ordinary source statements.
checkSurfaceSourceBoolJoinComponent
  :: SurfaceEnvironment -> Located Component
  -> Located Block -> Located Block
  -> SourceSpan -> Text -> SourceBoolJoinInvariant
  -> [Located Statement]
  -> Either SurfaceCheckError SurfaceCheckResult
checkSurfaceSourceBoolJoinComponent env locatedComponent left right
    joinSpan slotName invariant afterJoin = do
  let component = locatedValue locatedComponent
  initial <- initializeState env component
  checkProvides env initial component
  leftPath <- checkBoolJoinPredecessor env initial left
  rightPath <- checkBoolJoinPredecessor env initial right
  joinedPaths <- joinExclusive joinSpan [leftPath,rightPath]
  joined <- case joinedPaths of
    [SurfacePath PathContinue state _] -> Right state
    _ -> throw locatedComponent IncompatibleBranchResidue
      "checked Bool join requires exactly one continuing successor"
  bound <- insertBindingMeta joinSpan slotName
    (BindingMeta Unrestricted TyBool (shapeForType TyBool)) joined
  checkBoolJoinInvariant joinSpan invariant
  advanced <- checkStatements env [continuePath bound] afterJoin
  finished <- mapM
    (finalizePath env (locatedSpan locatedComponent))
    advanced
  Right SurfaceCheckResult
    { checkedComponentName = componentName component
    , checkedTerminalControls = map toCoreControl finished
    }

-- | Independent recording of the SAME production operations, preserving
-- exact source-derived resource contexts and observed operand types.
traceSurfaceSourceBoolJoinComponent
  :: SurfaceEnvironment -> Located Component
  -> Located Block -> Located Block
  -> SourceSpan -> Text -> SourceBoolJoinInvariant
  -> [Located Statement]
  -> SourceBoolJoinRun
traceSurfaceSourceBoolJoinComponent env locatedComponent left right
    joinSpan slotName invariant afterJoin =
  case initializeState env component of
    Left err -> emptyRun (Left err)
    Right initial -> case checkProvides env initial component of
      Left err -> (emptyRun (Left err))
        { sourceBoolJoinBefore = Just (context initial) }
      Right () ->
        let start = context initial
            leftResult = checkBoolJoinPredecessor env initial left
        in case leftResult of
          Left err -> (emptyRun (Left err))
            { sourceBoolJoinBefore = Just start }
          Right leftPath ->
            let l = context (pathState leftPath)
                leftType = operandType leftPath
                rightResult = checkBoolJoinPredecessor env initial right
            in case rightResult of
              Left err -> (emptyRun (Left err))
                { sourceBoolJoinBefore = Just start
                , sourceBoolJoinThen = Just l
                , sourceBoolJoinThenType = leftType }
              Right rightPath ->
                let rr = context (pathState rightPath)
                    rightType = operandType rightPath
                    beforeJoined = SourceBoolJoinRun
                      { sourceBoolJoinBefore = Just start
                      , sourceBoolJoinThen = Just l
                      , sourceBoolJoinElse = Just rr
                      , sourceBoolJoinCoreJoined = Nothing
                      , sourceBoolJoinBound = Nothing
                      , sourceBoolJoinThenType = leftType
                      , sourceBoolJoinElseType = rightType
                      , sourceBoolJoinOutcome =
                          Left SurfaceCheckError
                            { surfaceErrorSpan = joinSpan
                            , surfaceErrorClass = IncompatibleBranchResidue
                            , surfaceErrorDetail =
                                "source join has no completed successor"
                            }
                      }
                in case joinExclusive joinSpan [leftPath,rightPath] of
                  Left err -> beforeJoined { sourceBoolJoinOutcome = Left err }
                  Right joinedPaths -> case joinedPaths of
                    [SurfacePath PathContinue joined _] ->
                      let afterCore = beforeJoined
                            { sourceBoolJoinCoreJoined = Just (context joined) }
                      in case insertBindingMeta joinSpan slotName
                          (BindingMeta Unrestricted TyBool
                            (shapeForType TyBool)) joined of
                        Left err -> afterCore { sourceBoolJoinOutcome = Left err }
                        Right bound ->
                          let afterSlot = afterCore
                                { sourceBoolJoinBound = Just (context bound) }
                              outcome = do
                                checkBoolJoinInvariant joinSpan invariant
                                next <- checkStatements env
                                  [continuePath bound] afterJoin
                                final <- mapM
                                  (finalizePath env (locatedSpan locatedComponent))
                                  next
                                Right SurfaceCheckResult
                                  { checkedComponentName = componentName component
                                  , checkedTerminalControls =
                                      map toCoreControl final }
                          in afterSlot { sourceBoolJoinOutcome = outcome }
                    _ -> beforeJoined { sourceBoolJoinOutcome =
                      throw locatedComponent IncompatibleBranchResidue
                        "checked Bool join requires exactly one continuing successor" }
  where
    component = locatedValue locatedComponent
    context state = resourceContext (stateCore state)
    operandType path = case pathValue path of
      Just (RuntimeScalar scalar) ->
        Just (scalarMode scalar,scalarType scalar)
      _ -> Nothing
    emptyRun outcome = SourceBoolJoinRun
      { sourceBoolJoinBefore = Nothing
      , sourceBoolJoinThen = Nothing
      , sourceBoolJoinElse = Nothing
      , sourceBoolJoinCoreJoined = Nothing
      , sourceBoolJoinBound = Nothing
      , sourceBoolJoinThenType = Nothing
      , sourceBoolJoinElseType = Nothing
      , sourceBoolJoinOutcome = outcome }

-- | J-5: exactly one checked source Linear Bytes join-state slot.
-- Both real predecessor expression values must consume the declared owner
-- before joining their native Core contexts. The new slot is inserted after
-- the join; this is static resource typing, not dynamic phi execution.
data SourceLinearJoinRun = SourceLinearJoinRun
  { sourceLinearJoinBefore :: Maybe ResourceContext
  , sourceLinearJoinThen :: Maybe ResourceContext
  , sourceLinearJoinElse :: Maybe ResourceContext
  , sourceLinearJoinCoreJoined :: Maybe ResourceContext
  , sourceLinearJoinBound :: Maybe ResourceContext
  , sourceLinearJoinThenType :: Maybe (Mode, Ty)
  , sourceLinearJoinElseType :: Maybe (Mode, Ty)
  , sourceLinearJoinOutcome :: Either SurfaceCheckError SurfaceCheckResult
  } deriving (Eq, Show)

checkLinearJoinPredecessor
  :: SurfaceEnvironment -> SurfaceState -> Located Block -> Ty
  -> Either SurfaceCheckError SurfacePath
checkLinearJoinPredecessor environment initial block expectedType =
  checkSourceLinearLoopEdge
    "linear join predecessor must move the exact checked Linear Bytes actual"
    environment initial block expectedType

-- | The production checkValueBlock/moveVariable, joinExclusive, and
-- insertBindingMeta operations are used directly, not replaced by a
-- caller-supplied context or a fabricated Linear owner.
checkSurfaceSourceLinearJoinComponent
  :: SurfaceEnvironment -> Located Component
  -> Located Block -> Located Block
  -> SourceSpan -> Text -> Ty -> SourceBoolJoinInvariant
  -> [Located Statement]
  -> Either SurfaceCheckError SurfaceCheckResult
checkSurfaceSourceLinearJoinComponent environment locatedComponent left right
    joinSpan slotName expectedType invariant afterJoin = do
  let component = locatedValue locatedComponent
  initial <- initializeState environment component
  checkProvides environment initial component
  leftPath <- checkLinearJoinPredecessor environment initial left expectedType
  rightPath <- checkLinearJoinPredecessor environment initial right expectedType
  joinedPaths <- joinExclusive joinSpan [leftPath,rightPath]
  joined <- case joinedPaths of
    [SurfacePath PathContinue state _] -> Right state
    _ -> throw locatedComponent IncompatibleBranchResidue
      "checked Linear join needs one continuing successor"
  bound <- insertBindingMeta joinSpan slotName
    (BindingMeta Linear expectedType (shapeForType expectedType)) joined
  checkBoolJoinInvariant joinSpan invariant
  advanced <- checkStatements environment [continuePath bound] afterJoin
  finished <- mapM
    (finalizePath environment (locatedSpan locatedComponent)) advanced
  Right SurfaceCheckResult
    { checkedComponentName = componentName component
    , checkedTerminalControls = map toCoreControl finished
    }

traceSurfaceSourceLinearJoinComponent
  :: SurfaceEnvironment -> Located Component
  -> Located Block -> Located Block
  -> SourceSpan -> Text -> Ty -> SourceBoolJoinInvariant
  -> [Located Statement]
  -> SourceLinearJoinRun
traceSurfaceSourceLinearJoinComponent environment locatedComponent left right
    joinSpan slotName expectedType invariant afterJoin =
  case initializeState environment component of
    Left err -> emptyRun (Left err)
    Right initial -> case checkProvides environment initial component of
      Left err -> (emptyRun (Left err))
        { sourceLinearJoinBefore = Just (context initial) }
      Right () ->
        let start = context initial
        in case checkLinearJoinPredecessor environment initial left expectedType of
          Left err -> (emptyRun (Left err))
            { sourceLinearJoinBefore = Just start }
          Right leftPath ->
            let leftContext = context (pathState leftPath)
                leftType = operandType leftPath
            in case checkLinearJoinPredecessor environment initial right expectedType of
              Left err -> (emptyRun (Left err))
                { sourceLinearJoinBefore = Just start
                , sourceLinearJoinThen = Just leftContext
                , sourceLinearJoinThenType = leftType }
              Right rightPath ->
                let rightContext = context (pathState rightPath)
                    rightType = operandType rightPath
                    beforeJoin = (emptyRun (throw locatedComponent
                        IncompatibleBranchResidue
                        "linear join has no completed successor"))
                      { sourceLinearJoinBefore = Just start
                      , sourceLinearJoinThen = Just leftContext
                      , sourceLinearJoinElse = Just rightContext
                      , sourceLinearJoinThenType = leftType
                      , sourceLinearJoinElseType = rightType }
                in case joinExclusive joinSpan [leftPath,rightPath] of
                  Left err -> beforeJoin { sourceLinearJoinOutcome = Left err }
                  Right joinedPaths -> case joinedPaths of
                    [SurfacePath PathContinue joined _] ->
                      let afterCore = beforeJoin
                            { sourceLinearJoinCoreJoined = Just (context joined) }
                      in case insertBindingMeta joinSpan slotName
                          (BindingMeta Linear expectedType
                            (shapeForType expectedType)) joined of
                        Left err -> afterCore { sourceLinearJoinOutcome = Left err }
                        Right bound ->
                          let afterSlot = afterCore
                                { sourceLinearJoinBound = Just (context bound) }
                              outcome = do
                                checkBoolJoinInvariant joinSpan invariant
                                advanced <- checkStatements environment
                                  [continuePath bound] afterJoin
                                finished <- mapM
                                  (finalizePath environment
                                    (locatedSpan locatedComponent)) advanced
                                Right SurfaceCheckResult
                                  { checkedComponentName = componentName component
                                  , checkedTerminalControls =
                                      map toCoreControl finished }
                          in afterSlot { sourceLinearJoinOutcome = outcome }
                    _ -> beforeJoin { sourceLinearJoinOutcome =
                      throw locatedComponent IncompatibleBranchResidue
                        "checked Linear join needs one continuing successor" }
  where
    component = locatedValue locatedComponent
    context state = resourceContext (stateCore state)
    operandType path = case pathValue path of
      Just (RuntimeScalar scalar) ->
        Just (decisionCarrierMode (scalarMode scalar) (scalarShape scalar),
              scalarType scalar)
      _ -> Nothing
    emptyRun outcome = SourceLinearJoinRun
      { sourceLinearJoinBefore = Nothing
      , sourceLinearJoinThen = Nothing
      , sourceLinearJoinElse = Nothing
      , sourceLinearJoinCoreJoined = Nothing
      , sourceLinearJoinBound = Nothing
      , sourceLinearJoinThenType = Nothing
      , sourceLinearJoinElseType = Nothing
      , sourceLinearJoinOutcome = outcome }

-- | Two exactly typed Bool join-state slots. All observation fields are native
-- Surface/Core resource cuts. No post-error successor is fabricated.
data SourceTwoBoolJoinRun = SourceTwoBoolJoinRun
  { sourceTwoBoolJoinBefore :: Maybe ResourceContext
  , sourceTwoBoolJoinThen :: Maybe ResourceContext
  , sourceTwoBoolJoinElse :: Maybe ResourceContext
  , sourceTwoBoolJoinCoreJoined :: Maybe ResourceContext
  , sourceTwoBoolJoinFirstBound :: Maybe ResourceContext
  , sourceTwoBoolJoinBothBound :: Maybe ResourceContext
  , sourceTwoBoolJoinThenTypes :: Maybe [(Mode, Ty)]
  , sourceTwoBoolJoinElseTypes :: Maybe [(Mode, Ty)]
  , sourceTwoBoolJoinOutcome :: Either SurfaceCheckError SurfaceCheckResult
  } deriving (Eq, Show)

-- | Preserve the production checkValueBlock and pruneScopedPath boundary;
-- require an actual two-element RuntimeTuple, not a synthetically supplied
-- pair of scalar types or a bare single Bool.
checkTwoBoolJoinPredecessor
  :: SurfaceEnvironment -> SurfaceState -> Located Block
  -> Either SurfaceCheckError SurfacePath
checkTwoBoolJoinPredecessor env initial block = do
  raw <- checkValueBlock env initial block
  pruned <- mapM
    (pruneScopedPath (locatedSpan block) (Map.keysSet (stateBindings initial)))
    raw
  case pruned of
    [path@(SurfacePath PathContinue _
      (Just (RuntimeTuple [RuntimeScalar first, RuntimeScalar second])))]
      | validBool first && validBool second -> Right path
    _ -> throw block TypeMismatch
      "two-slot join predecessor requires a pair of unrestricted Bool values"
  where
    validBool scalar =
      scalarType scalar == TyBool &&
      decisionCarrierMode (scalarMode scalar) (scalarShape scalar)
        == Unrestricted

-- | Only the source-validated slot identities/types reach the native checker.
-- Join both resource states before inserting EITHER post-join binder.
checkSurfaceSourceTwoBoolJoinComponent
  :: SurfaceEnvironment -> Located Component
  -> Located Block -> Located Block
  -> SourceSpan -> Text -> Text -> SourceBoolJoinInvariant
  -> [Located Statement]
  -> Either SurfaceCheckError SurfaceCheckResult
checkSurfaceSourceTwoBoolJoinComponent env locatedComponent left right
    joinSpan firstName secondName invariant afterJoin = do
  let component = locatedValue locatedComponent
  initial <- initializeState env component
  checkProvides env initial component
  leftPath <- checkTwoBoolJoinPredecessor env initial left
  rightPath <- checkTwoBoolJoinPredecessor env initial right
  joinedPaths <- joinExclusive joinSpan [leftPath,rightPath]
  joined <- case joinedPaths of
    [SurfacePath PathContinue state _] -> Right state
    _ -> throw locatedComponent IncompatibleBranchResidue
      "checked two-slot Bool join requires exactly one continuing successor"
  firstBound <- insertBindingMeta joinSpan firstName
    (BindingMeta Unrestricted TyBool (shapeForType TyBool)) joined
  bothBound <- insertBindingMeta joinSpan secondName
    (BindingMeta Unrestricted TyBool (shapeForType TyBool)) firstBound
  checkBoolJoinInvariant joinSpan invariant
  advanced <- checkStatements env [continuePath bothBound] afterJoin
  finished <- mapM
    (finalizePath env (locatedSpan locatedComponent)) advanced
  Right SurfaceCheckResult
    { checkedComponentName = componentName component
    , checkedTerminalControls = map toCoreControl finished
    }

-- | Independent exact native replay of the same source-derived checker
-- operations. A failed predecessor or insertion leaves only reached cuts.
traceSurfaceSourceTwoBoolJoinComponent
  :: SurfaceEnvironment -> Located Component
  -> Located Block -> Located Block
  -> SourceSpan -> Text -> Text -> SourceBoolJoinInvariant
  -> [Located Statement]
  -> SourceTwoBoolJoinRun
traceSurfaceSourceTwoBoolJoinComponent env locatedComponent left right
    joinSpan firstName secondName invariant afterJoin =
  case initializeState env component of
    Left err -> emptyRun (Left err)
    Right initial -> case checkProvides env initial component of
      Left err -> (emptyRun (Left err))
        { sourceTwoBoolJoinBefore = Just (context initial) }
      Right () ->
        let start = context initial
        in case checkTwoBoolJoinPredecessor env initial left of
          Left err -> (emptyRun (Left err))
            { sourceTwoBoolJoinBefore = Just start }
          Right leftPath ->
            let leftContext = context (pathState leftPath)
                leftTypes = operandTypes leftPath
            in case checkTwoBoolJoinPredecessor env initial right of
              Left err -> (emptyRun (Left err))
                { sourceTwoBoolJoinBefore = Just start
                , sourceTwoBoolJoinThen = Just leftContext
                , sourceTwoBoolJoinThenTypes = leftTypes }
              Right rightPath ->
                let rightContext = context (pathState rightPath)
                    rightTypes = operandTypes rightPath
                    beforeJoin = (emptyRun (throw locatedComponent
                        IncompatibleBranchResidue
                        "two-slot join has no completed successor"))
                      { sourceTwoBoolJoinBefore = Just start
                      , sourceTwoBoolJoinThen = Just leftContext
                      , sourceTwoBoolJoinElse = Just rightContext
                      , sourceTwoBoolJoinThenTypes = leftTypes
                      , sourceTwoBoolJoinElseTypes = rightTypes }
                in case joinExclusive joinSpan [leftPath,rightPath] of
                  Left err -> beforeJoin { sourceTwoBoolJoinOutcome = Left err }
                  Right joinedPaths -> case joinedPaths of
                    [SurfacePath PathContinue joined _] ->
                      let afterCore = beforeJoin
                            { sourceTwoBoolJoinCoreJoined = Just (context joined) }
                      in case insertBindingMeta joinSpan firstName
                          (BindingMeta Unrestricted TyBool
                            (shapeForType TyBool)) joined of
                        Left err -> afterCore { sourceTwoBoolJoinOutcome = Left err }
                        Right firstBound ->
                          let afterFirst = afterCore
                                { sourceTwoBoolJoinFirstBound = Just (context firstBound) }
                          in case insertBindingMeta joinSpan secondName
                              (BindingMeta Unrestricted TyBool
                                (shapeForType TyBool)) firstBound of
                            Left err -> afterFirst
                              { sourceTwoBoolJoinOutcome = Left err }
                            Right bothBound ->
                              let afterBoth = afterFirst
                                    { sourceTwoBoolJoinBothBound = Just (context bothBound) }
                                  outcome = do
                                    checkBoolJoinInvariant joinSpan invariant
                                    next <- checkStatements env
                                      [continuePath bothBound] afterJoin
                                    final <- mapM
                                      (finalizePath env (locatedSpan locatedComponent))
                                      next
                                    Right SurfaceCheckResult
                                      { checkedComponentName = componentName component
                                      , checkedTerminalControls = map toCoreControl final
                                      }
                              in afterBoth { sourceTwoBoolJoinOutcome = outcome }
                    _ -> beforeJoin { sourceTwoBoolJoinOutcome =
                      throw locatedComponent IncompatibleBranchResidue
                        "checked two-slot Bool join requires exactly one continuing successor" }
  where
    component = locatedValue locatedComponent
    context state = resourceContext (stateCore state)
    operandTypes path = case pathValue path of
      Just (RuntimeTuple [RuntimeScalar first, RuntimeScalar second]) ->
        Just [ (scalarMode first, scalarType first)
             , (scalarMode second, scalarType second) ]
      _ -> Nothing
    emptyRun outcome = SourceTwoBoolJoinRun
      { sourceTwoBoolJoinBefore = Nothing
      , sourceTwoBoolJoinThen = Nothing
      , sourceTwoBoolJoinElse = Nothing
      , sourceTwoBoolJoinCoreJoined = Nothing
      , sourceTwoBoolJoinFirstBound = Nothing
      , sourceTwoBoolJoinBothBound = Nothing
      , sourceTwoBoolJoinThenTypes = Nothing
      , sourceTwoBoolJoinElseTypes = Nothing
      , sourceTwoBoolJoinOutcome = outcome
      }

-- | FSEM-01 L-1: a single checked source Bool loop header and one explicit
-- continue backedge. These are exactly the production native resource cuts,
-- not an evaluator of repeated runtime loop iterations. The optional cuts
-- make it impossible to invent a joined state after an early error.
data SourceBoolLoopRun = SourceBoolLoopRun
  { sourceBoolLoopBefore :: Maybe ResourceContext
  , sourceBoolLoopEntry :: Maybe ResourceContext
  , sourceBoolLoopHeader :: Maybe ResourceContext
  , sourceBoolLoopBackedge :: Maybe ResourceContext
  , sourceBoolLoopReentered :: Maybe ResourceContext
  , sourceBoolLoopEntryType :: Maybe (Mode, Ty)
  , sourceBoolLoopBackedgeType :: Maybe (Mode, Ty)
  , sourceBoolLoopOutcome :: Either SurfaceCheckError ()
  } deriving (Eq, Show)

-- | An edge's actual source expression runs through ordinary value checking
-- and scope pruning. Only a genuine unrestricted Bool value is admitted;
-- neither a syntactic variable name nor an injected caller mode suffices.
checkSourceBoolLoopEdge
  :: Text -> SurfaceEnvironment -> SurfaceState -> Located Block
  -> Either SurfaceCheckError SurfacePath
checkSourceBoolLoopEdge diagnostic env current block = do
  raw <- checkValueBlock env current block
  pruned <- mapM
    (pruneScopedPath (locatedSpan block) (Map.keysSet (stateBindings current)))
    raw
  case pruned of
    [path@(SurfacePath PathContinue _
      (Just (RuntimeScalar scalar)))]
      | scalarType scalar == TyBool
      , decisionCarrierMode (scalarMode scalar) (scalarShape scalar)
          == Unrestricted -> Right path
    _ -> throw block TypeMismatch diagnostic

checkSourceBoolLoopInvariant
  :: SourceSpan -> SourceBoolJoinInvariant -> Either SurfaceCheckError ()
checkSourceBoolLoopInvariant _ SourceBoolInvariantProvenTrue = Right ()
checkSourceBoolLoopInvariant _ SourceBoolInvariantProvenReflexive = Right ()
checkSourceBoolLoopInvariant span' SourceBoolInvariantUnproved =
  Left SurfaceCheckError
    { surfaceErrorSpan = span'
    , surfaceErrorClass = MissingEvidence
    , surfaceErrorDetail =
        "loop invariant has no checked proof for this bounded source backedge"
    }

-- | Static entry/backedge resource typing, not a dynamic loop evaluator.
-- The header is introduced only after a valid entry actual; the native join
-- requires agreement between header-state and continue-state resources.
-- There is no invented ordinary successor after an unconditional continue.
checkSurfaceSourceBoolLoopComponent
  :: SurfaceEnvironment -> Located Component
  -> Located Block -> Located Block -> SourceSpan -> Text
  -> SourceBoolJoinInvariant
  -> Either SurfaceCheckError ()
checkSurfaceSourceBoolLoopComponent env locatedComponent entry backedge
    loopSpan headerName invariant = do
  let component = locatedValue locatedComponent
  initial <- initializeState env component
  checkProvides env initial component
  entryPath <- checkSourceBoolLoopEdge
    "loop initial entry must produce one unrestricted Bool"
    env initial entry
  header <- insertBindingMeta loopSpan headerName
    (BindingMeta Unrestricted TyBool (shapeForType TyBool))
    (pathState entryPath)
  checkSourceBoolLoopInvariant loopSpan invariant
  backedgePath <- checkSourceBoolLoopEdge
    "loop continue backedge must produce one unrestricted Bool"
    env header backedge
  reentry <- joinExclusive loopSpan [continuePath header, backedgePath]
  case reentry of
    [SurfacePath PathContinue _ _] -> Right ()
    _ -> throw locatedComponent IncompatibleBranchResidue
      "loop backedge has no continuing resource-state successor"

-- | Independently reruns the same production transitions. The observed
-- resource state after join is real: not a synthesized before/after pair.
traceSurfaceSourceBoolLoopComponent
  :: SurfaceEnvironment -> Located Component
  -> Located Block -> Located Block -> SourceSpan -> Text
  -> SourceBoolJoinInvariant -> SourceBoolLoopRun
traceSurfaceSourceBoolLoopComponent env locatedComponent entry backedge
    loopSpan headerName invariant =
  case initializeState env component of
    Left err -> emptyRun (Left err)
    Right initial -> case checkProvides env initial component of
      Left err -> (emptyRun (Left err))
        { sourceBoolLoopBefore = Just (context initial) }
      Right () ->
        let start = context initial
        in case checkSourceBoolLoopEdge
          "loop initial entry must produce one unrestricted Bool"
          env initial entry of
          Left err -> (emptyRun (Left err))
            { sourceBoolLoopBefore = Just start }
          Right entryPath ->
            let entryContext = context (pathState entryPath)
                entryType = operandType entryPath
                beforeHeader = (emptyRun (throw locatedComponent
                    IncompatibleBranchResidue
                    "loop entry has no checked header"))
                  { sourceBoolLoopBefore = Just start
                  , sourceBoolLoopEntry = Just entryContext
                  , sourceBoolLoopEntryType = entryType }
            in case insertBindingMeta loopSpan headerName
              (BindingMeta Unrestricted TyBool (shapeForType TyBool))
              (pathState entryPath) of
              Left err -> beforeHeader { sourceBoolLoopOutcome = Left err }
              Right header ->
                let beforeInvariant = beforeHeader
                      { sourceBoolLoopHeader = Just (context header) }
                in case checkSourceBoolLoopInvariant loopSpan invariant of
                  Left err -> beforeInvariant
                    { sourceBoolLoopOutcome = Left err }
                  Right () ->
                    case checkSourceBoolLoopEdge
                      "loop continue backedge must produce one unrestricted Bool"
                      env header backedge of
                      Left err -> beforeInvariant
                        { sourceBoolLoopOutcome = Left err }
                      Right backedgePath ->
                        let beforeJoin = beforeInvariant
                              { sourceBoolLoopBackedge =
                                  Just (context (pathState backedgePath))
                              , sourceBoolLoopBackedgeType =
                                  operandType backedgePath }
                        in case joinExclusive loopSpan
                          [continuePath header, backedgePath] of
                          Left err -> beforeJoin
                            { sourceBoolLoopOutcome = Left err }
                          Right paths -> case paths of
                            [SurfacePath PathContinue next _] ->
                              beforeJoin
                                { sourceBoolLoopReentered = Just (context next)
                                , sourceBoolLoopOutcome = Right () }
                            _ -> beforeJoin
                              { sourceBoolLoopOutcome =
                                  throw locatedComponent IncompatibleBranchResidue
                                    "loop backedge has no continuing resource-state successor" }
  where
    component = locatedValue locatedComponent
    context state = resourceContext (stateCore state)
    operandType path = case pathValue path of
      Just (RuntimeScalar scalar) ->
        Just (scalarMode scalar,scalarType scalar)
      _ -> Nothing
    emptyRun result = SourceBoolLoopRun
      { sourceBoolLoopBefore = Nothing
      , sourceBoolLoopEntry = Nothing
      , sourceBoolLoopHeader = Nothing
      , sourceBoolLoopBackedge = Nothing
      , sourceBoolLoopReentered = Nothing
      , sourceBoolLoopEntryType = Nothing
      , sourceBoolLoopBackedgeType = Nothing
      , sourceBoolLoopOutcome = result
      }

-- | FSEM-01 L-2: one source-bound Linear Bytes loop-state ownership move.
-- The entry consumes the source owner before the header is installed.
-- Continue consumes that exact header, then rebinds the SAME semantic
-- header key before native resource reentry. No runtime loop execution.
-- Every optional context is a reached production Core state, not a cast.
data SourceLinearLoopRun = SourceLinearLoopRun
  { sourceLinearLoopBefore :: Maybe ResourceContext
  , sourceLinearLoopEntryConsumed :: Maybe ResourceContext
  , sourceLinearLoopHeaderBound :: Maybe ResourceContext
  , sourceLinearLoopLoanCuts :: [BorrowTraceCheckpoint]
  , sourceLinearLoopAfterLoan :: Maybe ResourceContext
  , sourceLinearLoopBackedgeConsumed :: Maybe ResourceContext
  , sourceLinearLoopBackedgeRebound :: Maybe ResourceContext
  , sourceLinearLoopReentered :: Maybe ResourceContext
  , sourceLinearLoopEntryType :: Maybe (Mode, Ty)
  , sourceLinearLoopBackedgeType :: Maybe (Mode, Ty)
  , sourceLinearLoopOutcome :: Either SurfaceCheckError ()
  } deriving (Eq, Show)

-- | Both actuals run through the ordinary production Surface value checker.
-- Source declaration checking fixes expectedType. Merely spelling a name
-- and claiming a Linear type is insufficient: a stale or borrowed owner
-- fails in moveVariable / Core.useBinding before this edge can pass.
checkSourceLinearLoopEdge
  :: Text -> SurfaceEnvironment -> SurfaceState
  -> Located Block -> Ty -> Either SurfaceCheckError SurfacePath
checkSourceLinearLoopEdge diagnostic env current block expectedType = do
  raw <- checkValueBlock env current block
  pruned <- mapM
    (pruneScopedPath (locatedSpan block) (Map.keysSet (stateBindings current)))
    raw
  case pruned of
    [path@(SurfacePath PathContinue _
      (Just (RuntimeScalar scalar)))]
      | scalarType scalar == expectedType
      , decisionCarrierMode (scalarMode scalar) (scalarShape scalar)
          == Linear -> Right path
    _ -> throw block TypeMismatch diagnostic

-- | Run the real scoped-borrow evaluator in the loop body. The loan must
-- close before the continuing owner can move. No synthetic Core context is
-- supplied by this adapter.
checkSourceLinearLoopLoan
  :: SurfaceEnvironment -> SurfaceState -> Located Block
  -> Either SurfaceCheckError SurfaceState
checkSourceLinearLoopLoan env header borrowed = do
  raw <- checkBlock env header borrowed
  pruned <- mapM
    (pruneScopedPath (locatedSpan borrowed) (Map.keysSet (stateBindings header)))
    raw
  case pruned of
    [SurfacePath PathContinue next _] -> Right next
    _ -> throw borrowed BorrowEscape
      "scoped loop loan must close on one continuing predecessor"

-- | Source has already selected an exactly typed, one-state Linear Bytes
-- telescope and one explicit continuing actual with lexical authority.
-- This checks one static entry/reentry obligation, NOT unbounded execution.
checkSurfaceSourceLinearLoopComponent
  :: SurfaceEnvironment -> Located Component
  -> Located Block -> Maybe (Located Block) -> Located Block -> SourceSpan
  -> Text -> Ty -> SourceBoolJoinInvariant
  -> Either SurfaceCheckError ()
checkSurfaceSourceLinearLoopComponent env locatedComponent entry maybeBorrow backedge
    loopSpan headerName expectedType invariant = do
  let component = locatedValue locatedComponent
      meta = BindingMeta Linear expectedType (shapeForType expectedType)
  initial <- initializeState env component
  checkProvides env initial component
  entryPath <- checkSourceLinearLoopEdge
    "linear loop entry must move the exact Linear Bytes owner"
    env initial entry expectedType
  header <- insertBindingMeta loopSpan headerName meta (pathState entryPath)
  checkSourceBoolLoopInvariant loopSpan invariant
  loanClosed <- maybe (Right header) (checkSourceLinearLoopLoan env header)
    maybeBorrow
  backedgePath <- checkSourceLinearLoopEdge
    "linear loop continue must move the exact Linear Bytes owner"
    env loanClosed backedge expectedType
  rebound <- insertBindingMeta loopSpan headerName meta
    (pathState backedgePath)
  reentered <- joinExclusive loopSpan [continuePath header, continuePath rebound]
  case reentered of
    [SurfacePath PathContinue _ _] -> Right ()
    _ -> throw locatedComponent IncompatibleBranchResidue
      "linear loop backedge has no checked continuing successor"

-- | Re-execute actual entry, scoped loan, continue, rebinding and native
-- reentry. Borrow checkpoints come from the SAME evalBorrowTraced operation
-- used by the normal evaluator; only reached resource cuts are reported.
traceSurfaceSourceLinearLoopComponent
  :: SurfaceEnvironment -> Located Component
  -> Located Block -> Maybe (Located Block) -> Located Block -> SourceSpan
  -> Text -> Ty -> SourceBoolJoinInvariant -> SourceLinearLoopRun
traceSurfaceSourceLinearLoopComponent env locatedComponent entry maybeBorrow
    backedge loopSpan headerName expectedType invariant =
  case initializeState env component of
    Left err -> emptyRun (Left err)
    Right initial -> case checkProvides env initial component of
      Left err -> (emptyRun (Left err))
        { sourceLinearLoopBefore = Just (context initial) }
      Right () ->
        let start = context initial
        in case checkSourceLinearLoopEdge
          "linear loop entry must move the exact Linear Bytes owner"
          env initial entry expectedType of
          Left err -> (emptyRun (Left err))
            { sourceLinearLoopBefore = Just start }
          Right entryPath ->
            let consumed = (emptyRun (throw locatedComponent
                  IncompatibleBranchResidue "linear loop header not reached"))
                  { sourceLinearLoopBefore = Just start
                  , sourceLinearLoopEntryConsumed =
                      Just (context (pathState entryPath))
                  , sourceLinearLoopEntryType = operandType entryPath }
                meta = BindingMeta Linear expectedType
                  (shapeForType expectedType)
            in case insertBindingMeta loopSpan headerName meta
                (pathState entryPath) of
              Left err -> consumed { sourceLinearLoopOutcome = Left err }
              Right header ->
                let bound = consumed
                      { sourceLinearLoopHeaderBound = Just (context header) }
                in case checkSourceBoolLoopInvariant loopSpan invariant of
                  Left err -> bound { sourceLinearLoopOutcome = Left err }
                  Right () ->
                    let cuts = maybe [] (loanCuts header) maybeBorrow
                        observed = bound { sourceLinearLoopLoanCuts = cuts }
                        borrowResult = maybe (Right header)
                          (checkSourceLinearLoopLoan env header) maybeBorrow
                    in case borrowResult of
                      Left err -> observed { sourceLinearLoopOutcome = Left err }
                      Right loanClosed ->
                        let afterLoan = observed
                              { sourceLinearLoopAfterLoan =
                                  case maybeBorrow of
                                    Nothing -> Nothing
                                    Just _ -> Just (context loanClosed) }
                        in case checkSourceLinearLoopEdge
                          "linear loop continue must move the exact Linear Bytes owner"
                          env loanClosed backedge expectedType of
                          Left err -> afterLoan { sourceLinearLoopOutcome = Left err }
                          Right backedgePath ->
                            let spent = afterLoan
                                  { sourceLinearLoopBackedgeConsumed =
                                      Just (context (pathState backedgePath))
                                  , sourceLinearLoopBackedgeType =
                                      operandType backedgePath }
                            in case insertBindingMeta loopSpan headerName meta
                                (pathState backedgePath) of
                              Left err -> spent
                                { sourceLinearLoopOutcome = Left err }
                              Right rebound ->
                                let restored = spent
                                      { sourceLinearLoopBackedgeRebound =
                                          Just (context rebound) }
                                in case joinExclusive loopSpan
                                  [continuePath header,continuePath rebound] of
                                  Left err -> restored
                                    { sourceLinearLoopOutcome = Left err }
                                  Right paths -> case paths of
                                    [SurfacePath PathContinue joined _] ->
                                      restored
                                        { sourceLinearLoopReentered =
                                            Just (context joined)
                                        , sourceLinearLoopOutcome = Right () }
                                    _ -> restored
                                      { sourceLinearLoopOutcome =
                                          throw locatedComponent IncompatibleBranchResidue
                                            "linear loop backedge has no checked continuing successor" }
  where
    component = locatedValue locatedComponent
    context state = resourceContext (stateCore state)
    operandType path = case pathValue path of
      Just (RuntimeScalar scalar) ->
        Just (scalarMode scalar,scalarType scalar)
      _ -> Nothing
    loanCuts current source = case blockStatements (locatedValue source) of
      [Located _ (ExpressionStatement expression)] ->
        case locatedValue expression of
          BorrowExpression owner view body ->
            snd (evalBorrowTraced env current expression owner view body)
          _ -> []
      _ -> []
    emptyRun result = SourceLinearLoopRun
      { sourceLinearLoopBefore = Nothing
      , sourceLinearLoopEntryConsumed = Nothing
      , sourceLinearLoopHeaderBound = Nothing
      , sourceLinearLoopLoanCuts = []
      , sourceLinearLoopAfterLoan = Nothing
      , sourceLinearLoopBackedgeConsumed = Nothing
      , sourceLinearLoopBackedgeRebound = Nothing
      , sourceLinearLoopReentered = Nothing
      , sourceLinearLoopEntryType = Nothing
      , sourceLinearLoopBackedgeType = Nothing
      , sourceLinearLoopOutcome = result
      }

-- | Bounded parsed-source break/exit route. A zero-actual source break
-- contributes a continuation ONLY outside the lexical loop-header scope;
-- ordinary production Return then enforces terminal LinearCompletion.
-- Every optional checkpoint is reached by production Surface/Core checks,
-- not synthesized from a source syntax label.
data SourceBoolLoopBreakRun = SourceBoolLoopBreakRun
  { sourceBoolLoopBreakBefore :: Maybe ResourceContext
  , sourceBoolLoopBreakEntry :: Maybe ResourceContext
  , sourceBoolLoopBreakHeader :: Maybe ResourceContext
  , sourceBoolLoopBreakExited :: Maybe ResourceContext
  , sourceBoolLoopBreakTerminal :: Maybe ResourceContext
  , sourceBoolLoopBreakEntryType :: Maybe (Mode, Ty)
  , sourceBoolLoopBreakOutcome :: Either SurfaceCheckError SurfaceCheckResult
  } deriving (Eq, Show)

-- | One single explicitly checked zero-actual break, not a dynamic loop or
-- general source break evaluator. Lexical LoopStateScope / LoopControl have
-- separately certified that the body really ends in break with zero actuals.
-- After that source break we REMOVE its fresh header using the production
-- pruneScopedPath, then check the source-authorized return through the real
-- checkStatements / returnPath / ensureTerminalState implementation.
checkSurfaceSourceBoolLoopBreakComponent
  :: SurfaceEnvironment -> Located Component
  -> Located Block -> SourceSpan -> Text -> SourceBoolJoinInvariant
  -> [Located Statement]
  -> Either SurfaceCheckError SurfaceCheckResult
checkSurfaceSourceBoolLoopBreakComponent env locatedComponent entry
    loopSpan headerName invariant afterBreak = do
  let component = locatedValue locatedComponent
  initial <- initializeState env component
  checkProvides env initial component
  entryPath <- checkSourceBoolLoopEdge
    "loop break initial entry must produce one unrestricted Bool"
    env initial entry
  header <- insertBindingMeta loopSpan headerName
    (BindingMeta Unrestricted TyBool (shapeForType TyBool))
    (pathState entryPath)
  checkSourceBoolLoopInvariant loopSpan invariant
  exited <- pruneScopedPath loopSpan
    (Map.keysSet (stateBindings initial)) (continuePath header)
  returned <- checkStatements env [exited] afterBreak
  finished <- mapM
    (finalizePath env (locatedSpan locatedComponent)) returned
  Right SurfaceCheckResult
    { checkedComponentName = componentName component
    , checkedTerminalControls = map toCoreControl finished
    }

-- | Same native checks recorded independently; when a return rejects unpaid
-- Linear debt, only pre-terminal exit context exists, never fabricated return.
traceSurfaceSourceBoolLoopBreakComponent
  :: SurfaceEnvironment -> Located Component
  -> Located Block -> SourceSpan -> Text -> SourceBoolJoinInvariant
  -> [Located Statement]
  -> SourceBoolLoopBreakRun
traceSurfaceSourceBoolLoopBreakComponent env locatedComponent entry
    loopSpan headerName invariant afterBreak =
  case initializeState env component of
    Left err -> emptyRun (Left err)
    Right initial -> case checkProvides env initial component of
      Left err -> (emptyRun (Left err))
        { sourceBoolLoopBreakBefore = Just (context initial) }
      Right () ->
        let start = context initial
        in case checkSourceBoolLoopEdge
          "loop break initial entry must produce one unrestricted Bool"
          env initial entry of
          Left err -> (emptyRun (Left err))
            { sourceBoolLoopBreakBefore = Just start }
          Right entryPath ->
            let entered = (emptyRun (throw locatedComponent
                  IncompatibleBranchResidue "loop exit not reached"))
                  { sourceBoolLoopBreakBefore = Just start
                  , sourceBoolLoopBreakEntry =
                      Just (context (pathState entryPath))
                  , sourceBoolLoopBreakEntryType =
                      case pathValue entryPath of
                        Just (RuntimeScalar scalar) ->
                          Just (scalarMode scalar,scalarType scalar)
                        _ -> Nothing }
            in case insertBindingMeta loopSpan headerName
                (BindingMeta Unrestricted TyBool (shapeForType TyBool))
                (pathState entryPath) of
              Left err -> entered { sourceBoolLoopBreakOutcome = Left err }
              Right header ->
                let bounded = entered
                      { sourceBoolLoopBreakHeader = Just (context header) }
                in case checkSourceBoolLoopInvariant loopSpan invariant of
                  Left err -> bounded { sourceBoolLoopBreakOutcome = Left err }
                  Right () ->
                    case pruneScopedPath loopSpan
                      (Map.keysSet (stateBindings initial))
                      (continuePath header) of
                      Left err -> bounded
                        { sourceBoolLoopBreakOutcome = Left err }
                      Right exited ->
                        let afterExit = bounded
                              { sourceBoolLoopBreakExited =
                                  Just (context (pathState exited)) }
                            terminal = do
                              returned <- checkStatements env
                                [exited] afterBreak
                              mapM (finalizePath env
                                (locatedSpan locatedComponent)) returned
                        in case terminal of
                          Left err -> afterExit
                            { sourceBoolLoopBreakOutcome = Left err }
                          Right paths -> afterExit
                            { sourceBoolLoopBreakTerminal =
                                case paths of
                                  [path] | pathControl path /= PathContinue ->
                                    Just (context (pathState path))
                                  _ -> Nothing
                            , sourceBoolLoopBreakOutcome =
                                Right SurfaceCheckResult
                                  { checkedComponentName = componentName component
                                  , checkedTerminalControls =
                                      map toCoreControl paths } }
  where
    component = locatedValue locatedComponent
    context state = resourceContext (stateCore state)
    emptyRun result = SourceBoolLoopBreakRun
      { sourceBoolLoopBreakBefore = Nothing
      , sourceBoolLoopBreakEntry = Nothing
      , sourceBoolLoopBreakHeader = Nothing
      , sourceBoolLoopBreakExited = Nothing
      , sourceBoolLoopBreakTerminal = Nothing
      , sourceBoolLoopBreakEntryType = Nothing
      , sourceBoolLoopBreakOutcome = result
      }

-- | Concrete checkpoints from the *same* production borrow evaluator used by
-- ordinary checking. These are not an abstract small-step semantics or a
-- source-to-Rocq simulation proof. 'TraceBodyResult' records whether the
-- borrow expression's resulting runtime value contains this owner's view.
data BorrowTracePhase
  = TraceBeforeLoan
  | TraceLoanStarted
  | TraceBodyResult Bool
  | TraceEscapeRejected
  | TraceLoanClosed
  | TraceOwnerReturned
  deriving (Eq, Show)

data BorrowTraceCheckpoint = BorrowTraceCheckpoint
  { tracePhase :: BorrowTracePhase
  , traceOwnerName :: Name
  , traceViewName :: Name
  , traceUnrestrictedOwners :: Map.Map Name Ty
  , traceAffineOwners :: Map.Map Name Ty
  , traceLinearOwners :: Map.Map Name Ty
  , traceActiveLoans :: Set Name
  }
  deriving (Eq, Show)

-- | Fail-closed, one-owner observation of the *recorded production*
-- resource maps, not a value reconstructed from a phase label.
-- Every key is examined: a foreign linear binding, an unexpected type, or
-- a foreign active loan refuses the admitted single-owner fragment.
data BorrowTraceResourceObservation = BorrowTraceResourceObservation
  { borrowObservedPhase :: BorrowTracePhase
  , borrowObservedOwnerPresent :: Bool
  , borrowObservedLoanActive :: Bool
  }
  deriving (Eq, Show)

observeBorrowTraceResource
  :: Name -> Name -> Ty -> BorrowTraceCheckpoint
  -> Maybe BorrowTraceResourceObservation
observeBorrowTraceResource expectedOwner expectedView expectedType checkpoint
  | traceOwnerName checkpoint /= expectedOwner = Nothing
  | traceViewName checkpoint /= expectedView = Nothing
  -- checkScopedValueBlock prunes the temporary SharedBytes view before the
  -- observed body-result checkpoint; it is not live at these cut points.
  | not (Map.null (traceUnrestrictedOwners checkpoint)) = Nothing
  | not (Map.null (traceAffineOwners checkpoint)) = Nothing
  | otherwise = do
      linearPresent <- case Map.toList (traceLinearOwners checkpoint) of
        [] -> Just False
        [(name, ty)]
          | name == expectedOwner && ty == expectedType -> Just True
        _ -> Nothing
      loanActive <- case Set.toList (traceActiveLoans checkpoint) of
        [] -> Just False
        [name] | name == expectedOwner -> Just True
        _ -> Nothing
      Just BorrowTraceResourceObservation
        { borrowObservedPhase = tracePhase checkpoint
        , borrowObservedOwnerPresent = linearPresent
        , borrowObservedLoanActive = loanActive
        }

data BorrowTraceRun = BorrowTraceRun
  { traceOutcome :: Either SurfaceCheckError SurfaceCheckResult
  , traceCheckpoints :: [BorrowTraceCheckpoint]
  }
  deriving (Eq, Show)

-- | Bounded observation API for a two-statement synthetic component:
-- one borrow expression statement followed by one return. The ordinary
-- checker continues to use 'evalBorrow', which delegates to the *same*
-- traced evaluator and discards checkpoints. Error outcomes preserve the
-- checkpoints reached before failure, not an invented post-error state.
-- Unsupported statement shapes return Nothing (non-competence).
traceSurfaceBorrowComponent
  :: SurfaceEnvironment
  -> Located Component
  -> Maybe BorrowTraceRun
traceSurfaceBorrowComponent environment locatedComponent =
  case blockStatements (locatedValue (componentBody component)) of
    [ Located borrowSpan
        (ExpressionStatement borrow@(Located _ (BorrowExpression owner view body)))
      , returned@(Located _ (ReturnStatement _))
      ] -> Just (run borrowSpan borrow owner view body returned)
    _ -> Nothing
  where
    component = locatedValue locatedComponent

    run borrowSpan borrow owner view body returned =
      case initializeState environment component of
        Left err -> BorrowTraceRun (Left err) []
        Right initial ->
          case checkProvides environment initial component of
            Left err -> BorrowTraceRun (Left err) []
            Right () ->
              let (borrowed, points) =
                    evalBorrowTraced environment initial borrow owner view body
              in case borrowed of
                   Left err -> BorrowTraceRun (Left err) points
                   Right paths ->
                     case do
                       discarded <- mapM (discardValue borrowSpan) paths
                       joined <- joinExclusive borrowSpan discarded
                       concat <$> mapM (checkStatement environment returned) joined
                     of
                       Left err -> BorrowTraceRun (Left err) points
                       Right returnedPaths ->
                         let returnPoints =
                               case points of
                                 first : _ ->
                                   [ snapshotBorrow TraceOwnerReturned
                                       (traceOwnerName first)
                                       view
                                       (pathState path)
                                   | path <- returnedPaths
                                   , case pathControl path of
                                       PathReturn _ -> True
                                       _ -> False
                                   ]
                                 [] -> []
                             allPoints = points ++ returnPoints
                         in case mapM
                             (finalizePath environment (locatedSpan locatedComponent))
                             returnedPaths of
                              Left err -> BorrowTraceRun (Left err) allPoints
                              Right finalPaths -> BorrowTraceRun
                                (Right SurfaceCheckResult
                                  { checkedComponentName = componentName component
                                  , checkedTerminalControls = map toCoreControl finalPaths
                                  })
                                allPoints

snapshotBorrow :: BorrowTracePhase -> Name -> Text -> SurfaceState
  -> BorrowTraceCheckpoint
snapshotBorrow phase owner view state =
  let context = resourceContext (stateCore state)
  in BorrowTraceCheckpoint
    { tracePhase = phase
    , traceOwnerName = owner
    , traceViewName = Name view
    , traceUnrestrictedOwners = unrestrictedBindings context
    , traceAffineOwners = affineBindings context
    , traceLinearOwners = linearBindings context
    , traceActiveLoans = sharedLoans context
    }

initializeState :: SurfaceEnvironment -> Component -> Either SurfaceCheckError SurfaceState
initializeState environment component = do
  withInitial <- foldM insertInitial emptySurfaceState $
    Map.toAscList (surfaceInitialBindings environment)
  foldM insertParameter withInitial (componentParameters component)
  where
    insertInitial state (name, binding) =
      insertBindingMeta syntheticSpan name
        (BindingMeta
          (initialMode binding)
          (initialType binding)
          (shapeForBinding name (initialShape binding)))
        state

    insertParameter state locatedParameter =
      let parameter = locatedValue locatedParameter
          name = parameterName parameter
      in case Map.lookup name (stateBindings state) of
          Just existing -> case parameterType parameter of
            Nothing -> Right state
            Just surfaceTy -> do
              (mode, ty, _) <- resolveSurfaceType environment state surfaceTy
              unless
                (mode == bindingMode existing
                  && compareTypes (bindingType existing) ty == DefinitionallyEqual) $
                throw locatedParameter TypeMismatch
                  "parameter type disagrees with the architecture-supplied binding"
              Right state
          Nothing -> case parameterType parameter of
            Nothing -> throw locatedParameter TypeMismatch
              "untyped parameter has no architecture-supplied binding"
            Just surfaceTy -> do
              (mode, ty, shape) <- resolveSurfaceType environment state surfaceTy
              insertBindingMeta (locatedSpan locatedParameter) name
                (BindingMeta mode ty (shapeForBinding name shape)) state

checkProvides :: SurfaceEnvironment -> SurfaceState -> Component -> Either SurfaceCheckError ()
checkProvides environment state component =
  case (surfaceExpectedProvides environment, componentProvides component) of
    (Nothing, _) -> Right ()
    (Just expected, Just surfaceTy) -> do
      (_, actual, _) <- resolveSurfaceType environment state surfaceTy
      unless (compareTypes actual expected == DefinitionallyEqual) $
        throw surfaceTy TypeMismatch
          "provides type disagrees with the architecture contract"
    (Just _, Nothing) -> Left SurfaceCheckError
      { surfaceErrorSpan = locatedSpan (componentBody component)
      , surfaceErrorClass = TypeMismatch
      , surfaceErrorDetail = "component is missing its required provides clause"
      }

checkBlock
  :: SurfaceEnvironment
  -> SurfaceState
  -> Located Block
  -> Either SurfaceCheckError [SurfacePath]
checkBlock environment state locatedBlock =
  checkStatements environment [continuePath state] $
    blockStatements (locatedValue locatedBlock)

checkStatements
  :: SurfaceEnvironment
  -> [SurfacePath]
  -> [Located Statement]
  -> Either SurfaceCheckError [SurfacePath]
checkStatements _ paths [] = Right paths
checkStatements environment paths (statement : rest) = do
  let continuing = filter ((== PathContinue) . pathControl) paths
      stopped = filter ((/= PathContinue) . pathControl) paths
  when (null continuing) $
    throw statement ControlAfterTerminal
      "statement occurs after all incoming paths terminated"
  advanced <- concat <$> mapM (checkStatement environment statement) continuing
  checkStatements environment (stopped ++ advanced) rest

checkStatement
  :: SurfaceEnvironment
  -> Located Statement
  -> SurfacePath
  -> Either SurfaceCheckError [SurfacePath]
checkStatement = checkStatementWithRecord Nothing

checkStatementWithRecord
  :: Maybe CheckedRecordProjection
  -> SurfaceEnvironment
  -> Located Statement
  -> SurfacePath
  -> Either SurfaceCheckError [SurfacePath]
checkStatementWithRecord record environment locatedStatement path =
  case locatedValue locatedStatement of
    LetStatement pattern' expression
      | containsRecordPattern pattern' ->
          case record of
            Just subject
              | [canonical, _] <- recordStatements subject
              , locatedStatement == canonical ->
                  (pure . continuePath) <$> consumeProjectedRecord subject pattern' (pathState path)
            _ -> throw pattern' TypeMismatch
              "record elimination requires the exact checked original source projection"
      | Just owner <- sourceCheckedProductOwner environment pattern' expression -> do
          after <- eliminateCheckedProduct environment pattern' expression
            owner (pathState path)
          Right [continuePath after]
      | otherwise -> do
          evaluated <- evalLetExpression environment (pathState path) pattern' expression
          bound <- mapM (bindPath pattern') evaluated
          joinExclusive (locatedSpan locatedStatement) bound
    ReturnStatement expression -> do
      evaluated <- evalExpression environment (pathState path) expression
      mapM (returnPath environment (locatedSpan locatedStatement)) evaluated
    ExpressionStatement expression -> do
      evaluated <- evalExpression environment (pathState path) expression
      discarded <- mapM (discardValue (locatedSpan locatedStatement)) evaluated
      joinExclusive (locatedSpan locatedStatement) discarded


-- | Only an explicitly source-checked product-owner contract may authorize
-- elimination of an existing TyProduct scalar through a flat tuple let.
-- Ordinary tuple expressions continue through the legacy binder path.
sourceCheckedProductOwner
  :: SurfaceEnvironment
  -> Located Pattern
  -> Located SurfaceExpression
  -> Maybe Text
sourceCheckedProductOwner environment pattern' expression =
  case (locatedValue pattern', locatedValue expression) of
    (TuplePattern _, VariableExpression name)
      | Map.member name (surfaceExpectedProductEliminations environment) ->
          Just name
    _ -> Nothing

-- | This is the ACTUAL production Core operation: consume the checked
-- product owner and restore positional element modes to distinct successors.
-- No synthetic RuntimeTuple, arbitrary caller-injected output modes or
-- unchecked semantic fallbacks are used for this bounded opt-in path.
eliminateCheckedProduct
  :: SurfaceEnvironment
  -> Located Pattern
  -> Located SurfaceExpression
  -> Text
  -> SurfaceState
  -> Either SurfaceCheckError SurfaceState
eliminateCheckedProduct environment pattern' expression owner state = do
  expected <- case Map.lookup owner (surfaceExpectedProductEliminations environment) of
    Just elements -> Right elements
    Nothing -> throw expression TypeMismatch
      "product elimination requires an exact checked source contract"
  meta <- lookupMeta expression owner state
  unless (bindingType meta == TyProduct expected
       && bindingMode meta == ProductDataMode.productMode expected) $
    throw expression TypeMismatch
      "product owner differs from checked source elimination contract"
  successors <- case locatedValue pattern' of
    TuplePattern names -> traverse flatSuccessor names
    _ -> throw pattern' TypeMismatch
      "product elimination requires a flat tuple binding pattern"
  when (any (\name -> Map.member name (stateBindings state)) successors) $
    throw pattern' StructuralUse
      "product successor collides with an active binding"
  restored <- case ProductDataMode.eliminateProductBinding
      (Name owner) (map Name successors) (resourceContext (stateCore state)) of
    Left err -> Left SurfaceCheckError
      { surfaceErrorSpan = locatedSpan pattern'
      , surfaceErrorClass = case err of
          ProductDataMode.ProductArityMismatch _ _ -> TypeMismatch
          ProductDataMode.ProductExpected _ _ -> TypeMismatch
          ProductDataMode.ProductModeMismatch _ _ _ -> TypeMismatch
          _ -> StructuralUse
      , surfaceErrorDetail =
          "product elimination: " <> Text.pack (show err)
      }
    Right context -> Right context
  -- Every installed successor was independently checked by Core
  -- eliminateProductBinding; metadata is re-associated with the same
  -- type and structural mode, and bytes shapes are rebound to the new name.
  let rebound = Map.fromList
        [ (name, BindingMeta mode ty (shapeForBinding name (shapeForType ty)))
        | (name, ProductElementType mode ty) <- zip successors expected ]
  Right state
    { stateCore = (stateCore state) { resourceContext = restored }
    , stateBindings = Map.union rebound
        (Map.delete owner (stateBindings state))
    }
  where
    flatSuccessor entry = case locatedValue entry of
      BindPattern name -> Right name
      _ -> throw entry TypeMismatch
        "product elimination cannot restore a nested binding pattern"

-- | Finite observation of the EXACT production let transition. Before/after
-- states come from initializeState and checkStatement, not a reconstructed
-- Core model. The ordinary checker separately executes the entire source
-- projection; after-elimination is absent if that step rejected.
data ProductEliminationRun = ProductEliminationRun
  { productEliminationBefore :: Maybe ResourceContext
  , productEliminationAfter :: Maybe ResourceContext
  , productEliminationOutcome :: Either SurfaceCheckError SurfaceCheckResult
  } deriving (Eq, Show)

traceSurfaceProductEliminationComponent
  :: SurfaceEnvironment
  -> Located Component
  -> Maybe ProductEliminationRun
traceSurfaceProductEliminationComponent environment locatedComponent =
  case blockStatements (locatedValue (componentBody component)) of
    [elimination@(Located _ (LetStatement pattern' expression)), Located _
       (ReturnStatement _)]
      | Just _ <- sourceCheckedProductOwner environment pattern' expression ->
          let ordinary = checkSurfaceComponent environment locatedComponent
              initialResult = do
                initial <- initializeState environment component
                checkProvides environment initial component
                Right initial
          in Just $ case initialResult of
            Left _ -> ProductEliminationRun Nothing Nothing ordinary
            Right initial ->
              let before = resourceContext (stateCore initial)
                  afterResult = checkStatement environment elimination
                    (continuePath initial)
                  after = case afterResult of
                    Right [path] | pathControl path == PathContinue ->
                      Just (resourceContext (stateCore (pathState path)))
                    _ -> Nothing
              in ProductEliminationRun (Just before) after ordinary
    _ -> Nothing
  where
    component = locatedValue locatedComponent

-- | Observations of the actual committed prefixes and terminal path of the
-- bounded runner. No supplied observation can authorize another transition.
data RecordProjectionRun = RecordProjectionRun
  { recordProjectionInitial :: Maybe SurfaceState
  , recordProjectionAfterLet :: Maybe SurfaceState
  , recordProjectionTerminal :: Maybe SurfacePath
  , recordProjectionOutcome :: Either SurfaceCheckError SurfaceCheckResult
  } deriving (Eq, Show)

containsRecordPattern :: Located Pattern -> Bool
containsRecordPattern value = case locatedValue value of
  BindPattern _ -> False
  TuplePattern patterns -> any containsRecordPattern patterns
  RecordPattern _ _ -> True

recordStatements :: CheckedRecordProjection -> [Located Statement]
recordStatements = blockStatements . locatedValue . componentBody
  . locatedValue . projectionComponent

consumeProjectedRecord
  :: CheckedRecordProjection -> Located Pattern -> SurfaceState
  -> Either SurfaceCheckError SurfaceState
consumeProjectedRecord subject pattern' state = do
  -- Let the actual native operation establish schema/owner/freshness
  -- precedence before any additional metadata consistency check.
  restored <- case eliminateCheckedRecord witness context of
    Left err -> throw pattern' StructuralUse
      ("record elimination: " <> Text.pack (show err))
    Right after -> Right after
  unless (Map.lookup (unName owner) (stateBindings state) == Just ownerMetadata) $
    throw pattern' TypeMismatch "record owner metadata differs from the checked Linear owner"
  when (any (\(_, Name name) -> Map.member name (stateBindings state)) destinations) $
    throw pattern' StructuralUse "record destination metadata collides with an active binding"
  expected <- case foldM restore expectedBase destinations of
    Left err -> throw pattern' StructuralUse
      ("record successor consistency: " <> Text.pack (show err))
    Right after -> Right after
  unless (restored == expected) $
    throw pattern' StructuralUse "record native successor differs from the checked field plan"
  let rebound = Map.fromList
        [ (name, BindingMeta mode ty (shapeForBinding name (shapeForType ty)))
        | (OwnedField _ mode ty, Name name) <- destinations
        ]
  Right state
    { stateCore = (stateCore state) { resourceContext = restored }
    , stateBindings = Map.union rebound (Map.delete (unName owner) (stateBindings state))
    }
  where
    witness = projectionWitness subject
    owner = grammarV1ResolvedBinderCoreName (checkedOwner witness)
    ownerTy = checkedOwnerType witness
    ownerMetadata = BindingMeta Linear ownerTy (shapeForBinding (unName owner) (shapeForType ownerTy))
    context = resourceContext (stateCore state)
    expectedBase = context { linearBindings = Map.delete owner (linearBindings context) }
    destinations = [(field, name) | (field, Just name) <- checkedRecordFieldPlan witness]
    restore current (OwnedField _ mode ty, name) = insertBinding mode name ty current

checkSurfaceCheckedRecord :: CheckedRecordProjection -> Either SurfaceCheckError SurfaceCheckResult
checkSurfaceCheckedRecord = recordProjectionOutcome . traceSurfaceCheckedRecord

traceSurfaceCheckedRecord :: CheckedRecordProjection -> RecordProjectionRun
traceSurfaceCheckedRecord subject =
  case (recordStatements subject, initialize) of
    ([binding, returning], Right initial) ->
      runCheckedRecord subject environment binding returning initial
    (_, Left err) -> RecordProjectionRun Nothing Nothing Nothing (Left err)
    (_, Right _) -> RecordProjectionRun Nothing Nothing Nothing
      (throw locatedComponent TypeMismatch "checked record needs one let and final return")
  where
    locatedComponent = projectionComponent subject
    component = locatedValue locatedComponent
    witness = projectionWitness subject
    owner = grammarV1ResolvedBinderCoreName (checkedOwner witness)
    ty = checkedOwnerType witness
    shape = shapeForType ty
    metadata = BindingMeta Linear ty (shapeForBinding (unName owner) shape)
    environment = (emptySurfaceEnvironment (projectionStatic subject))
      { surfaceInitialBindings = Map.singleton (unName owner) (InitialBinding Linear ty shape) }
    initialize = do
      initial <- initializeState environment component
      checkProvides environment initial component
      let emptyResources = resourceContext (stateCore emptySurfaceState)
          expected = emptyResources { linearBindings = Map.singleton owner ty }
      unless (resourceContext (stateCore initial) == expected
          && stateBindings initial == Map.singleton (unName owner) metadata) $
        throw locatedComponent TypeMismatch "record initialization disagrees with the checked owner"
      Right initial

runCheckedRecord
  :: CheckedRecordProjection -> SurfaceEnvironment -> Located Statement
  -> Located Statement -> SurfaceState -> RecordProjectionRun
runCheckedRecord subject environment binding returning initial =
  case checkStatementWithRecord (Just subject) environment binding (continuePath initial) of
    Left err -> failed Nothing err
    Right [after] | pathControl after == PathContinue ->
      case finish after of
        Left err -> failed (Just (pathState after)) err
        Right terminal -> RecordProjectionRun (Just initial) (Just (pathState after)) (Just terminal)
          (Right (SurfaceCheckResult (componentName component) [toCoreControl terminal]))
    Right _ -> RecordProjectionRun (Just initial) Nothing Nothing
      (throw binding TypeMismatch "record let must produce one continuing successor")
  where
    locatedComponent = projectionComponent subject
    component = locatedValue locatedComponent
    failed after err = RecordProjectionRun (Just initial) after Nothing (Left err)
    finish after = do
      paths <- checkStatement environment returning after
      case paths of
        [returned] | pathControl returned == PathReturn (projectionReturnType subject) ->
          finalizePath environment (locatedSpan locatedComponent) returned
        _ -> throw returning TypeMismatch "record return disagrees with the checked scalar contract"

evalLetExpression
  :: SurfaceEnvironment
  -> SurfaceState
  -> Located Pattern
  -> Located SurfaceExpression
  -> Either SurfaceCheckError [SurfacePath]
evalLetExpression environment state pattern' expression =
  case locatedValue expression of
    ReceiveExpression messageTy endpoint ->
      evalReceiveWithBinding
        environment state expression messageTy endpoint (receivePatternTerm pattern')
    ReceiveExactExpression count endpoint evidence ->
      evalReceiveExactWithBinding
        environment state expression count endpoint evidence (receivePatternTerm pattern')
    _ -> evalExpression environment state expression

receivePatternTerm :: Located Pattern -> Maybe RefTerm
receivePatternTerm pattern' =
  case locatedValue pattern' of
    TuplePattern [_, payloadPattern] ->
      case locatedValue payloadPattern of
        BindPattern name -> Just (RefVar (Name name))
        _ -> Nothing
    _ -> Nothing

bindPath :: Located Pattern -> SurfacePath -> Either SurfaceCheckError SurfacePath
bindPath _ path | pathControl path /= PathContinue = Right path
bindPath pattern' path = case pathValue path of
  Nothing -> throw pattern' TypeMismatch "expression produced no bindable result"
  Just value -> do
    next <- bindPattern pattern' value (pathState path)
    Right (continuePath next)

bindPattern :: Located Pattern -> RuntimeValue -> SurfaceState -> Either SurfaceCheckError SurfaceState
bindPattern pattern' value state = case (locatedValue pattern', value) of
  (BindPattern name, RuntimeScalar scalar) ->
    insertBindingMeta (locatedSpan pattern') name
      (BindingMeta
        (scalarMode scalar)
        (scalarType scalar)
        (shapeForBinding name (scalarShape scalar)))
      state
  (BindPattern name, RuntimeUnit) ->
    insertBindingMeta (locatedSpan pattern') name
      (BindingMeta Unrestricted TyUnit PlainShape) state
  (TuplePattern patterns, RuntimeTuple values)
    | length patterns == length values ->
        foldM (\current (subPattern, subValue) -> bindPattern subPattern subValue current)
          state
          (zip patterns values)
    | otherwise -> throw pattern' TypeMismatch "tuple binding arity mismatch"
  _ -> throw pattern' TypeMismatch "pattern does not match expression result"

returnPath
  :: SurfaceEnvironment
  -> SourceSpan
  -> SurfacePath
  -> Either SurfaceCheckError SurfacePath
returnPath _ _ path | pathControl path /= PathContinue = Right path
returnPath environment span' path = do
  let state = pathState path
  ty <- case surfaceExpectedProductReturn environment of
    Nothing -> Right (maybe TyUnit runtimeType (pathValue path))
    Just expected -> case pathValue path of
      Just (RuntimeTuple values)
        | Just actual <- traverse observedProductElement values
        , actual == expected ->
            Right (TyProduct actual)
      _ -> Left SurfaceCheckError
        { surfaceErrorSpan = span'
        , surfaceErrorClass = TypeMismatch
        , surfaceErrorDetail =
            "returned tuple elements do not match the checked product contract"
        }
  ensureTerminalState environment span' Nothing state
  Right path { pathControl = PathReturn ty, pathValue = Nothing }

-- A checked product expectation is necessary before returning a TyProduct.
-- This avoids changing unrelated tuple expression semantics. Nested tuple
-- return elaboration is deliberately not admitted here.
observedProductElement :: RuntimeValue -> Maybe ProductElementType
observedProductElement RuntimeUnit =
  Just (ProductElementType Unrestricted TyUnit)
observedProductElement (RuntimeScalar scalar) =
  Just (ProductElementType
    (decisionCarrierMode (scalarMode scalar) (scalarShape scalar))
    (scalarType scalar))
observedProductElement (RuntimeTuple _) = Nothing

discardValue :: SourceSpan -> SurfacePath -> Either SurfaceCheckError SurfacePath
discardValue _ path | pathControl path /= PathContinue = Right path
discardValue span' path = case pathValue path of
  Just value | restrictedRuntimeValue value -> Left SurfaceCheckError
    { surfaceErrorSpan = span'
    , surfaceErrorClass = LinearCompletion
    , surfaceErrorDetail = "restricted expression result is discarded"
    }
  _ -> Right path { pathValue = Nothing }

evalExpression
  :: SurfaceEnvironment
  -> SurfaceState
  -> Located SurfaceExpression
  -> Either SurfaceCheckError [SurfacePath]
evalExpression environment state locatedExpression =
  case locatedValue locatedExpression of
    VariableExpression name -> do
      (scalar, next) <- moveVariable locatedExpression name state
      Right [valuePath next (RuntimeScalar scalar)]
    IntegerExpression literal -> Right
      [ valuePath state (RuntimeScalar
          (ScalarValue Unrestricted
            (TyOpaque ("Integer[" <> Text.pack (show literal) <> "]"))
            PlainShape))
      ]
    BooleanExpression _ -> Right
      [ valuePath state (RuntimeScalar
          (ScalarValue Unrestricted TyBool (DecisionShape BooleanDecision)))
      ]
    UnitExpression -> Right [valuePath state RuntimeUnit]
    TupleExpression expressions -> do
      (values, next) <- evalSequentialValues environment state expressions
      Right [valuePath next (RuntimeTuple values)]
    FieldExpression base field -> do
      scalar <- readField environment state locatedExpression base field
      Right [valuePath state (RuntimeScalar scalar)]
    BinaryExpression {} -> do
      scalar <- inferReadOnlyScalar environment state locatedExpression
      Right [valuePath state (RuntimeScalar scalar)]
    ConstructExpression constructor fields -> do
      scalar <- constructValue environment state locatedExpression constructor fields
      Right [valuePath state (RuntimeScalar scalar)]
    InvokeExpression name arguments ->
      evalCallable environment state locatedExpression name arguments
    CallExpression name arguments ->
      evalPrimitive environment state locatedExpression name arguments
    ReceiveExpression messageTy endpoint ->
      evalReceive environment state locatedExpression messageTy endpoint
    ReceiveFrameExpression endpoint ->
      evalReceiveFrame environment state locatedExpression endpoint
    RecognizeExpression grammar raw ->
      evalRecognize environment state locatedExpression grammar raw
    ValidateExpression claim context subject ->
      evalValidate environment state locatedExpression claim context subject
    SendExpression value endpoint ->
      evalSend environment False state locatedExpression value endpoint
    SendExactExpression value endpoint ->
      evalSend environment True state locatedExpression value endpoint
    ReceiveExactExpression count endpoint evidence ->
      evalReceiveExact environment state locatedExpression count endpoint evidence
    SelectExpression branch endpoint evidence ->
      evalSelect environment state locatedExpression branch endpoint evidence
    CommitReceiveExpression pending evidence ->
      evalCommit environment state locatedExpression pending evidence
    BorrowExpression owner view body ->
      evalBorrow environment state locatedExpression owner view body
    DecideExpression scrutinee arms ->
      evalDecide environment state locatedExpression scrutinee arms
    OfferExpression endpoint arms ->
      evalOffer environment state locatedExpression endpoint arms
    FailExpression target resource ->
      evalFail environment state locatedExpression target resource
    CloseExpression target ->
      evalClose environment state locatedExpression target
    ReleaseExpression owner ->
      evalRelease environment state locatedExpression owner
    AcceptExpression value targetTy ->
      evalAccept environment state locatedExpression value targetTy
    ProveExpression proposition ->
      evalProve environment state locatedExpression proposition
    FallbackExpression base fallback ->
      evalFallback environment state locatedExpression base fallback

evalCallable
  :: SurfaceEnvironment
  -> SurfaceState
  -> Located SurfaceExpression
  -> Text
  -> [Located SurfaceExpression]
  -> Either SurfaceCheckError [SurfacePath]
evalCallable environment state located name arguments =
  case Map.lookup name (surfaceCallables environment) of
    Nothing -> throw located UnknownCallable
      ("callable is not declared in invocation Sigma: " <> name)
    Just signature -> do
      let parameters = surfaceCallableParameters signature
      unless (length arguments == length parameters) $
        throw located TypeMismatch
          ("callable arity mismatch; expected " <> Text.pack (show (length parameters)))
      next <- foldM checkArgument state (zip parameters arguments)
      case Map.lookup
          (surfaceCallableDeclarationKey signature)
          (surfaceCallableOutcomes environment) of
        Nothing -> do
          result <- callableResultValue signature
          Right [valuePath next result]
        Just outcomes ->
          let invocationSpan = locatedSpan located
              declarationKey = surfaceCallableDeclarationKey signature
              withOccurrenceState outcome =
                let key =
                      (invocationSpan, declarationKey, callableOutcomeLabel outcome)
                in outcome
                  { callableOutcomeFacts = Map.findWithDefault
                      [] key (surfaceCallableOutcomeFacts environment)
                  , callableOutcomeObligations = Map.findWithDefault
                      [] key (surfaceCallableOutcomeObligations environment)
                  }
              occurrenceResources = Map.fromList
                [ (label, spec)
                | ((resourceSpan, resourceKey, label), spec) <-
                    Map.toList (surfaceCallableOutcomeResources environment)
                , resourceSpan == invocationSpan
                , resourceKey == declarationKey
                ]
          in callableDecision
              next
              signature
              (map withOccurrenceState outcomes)
              occurrenceResources
  where
    checkArgument current ((expectedMode, expectedType), expression) = do
      paths <- evalExpression environment current expression
      case paths of
        [SurfacePath PathContinue next (Just value)] -> do
          unless (compareTypes (runtimeType value) expectedType == DefinitionallyEqual) $
            throw expression TypeMismatch "callable argument type mismatch"
          actualMode <- callableRuntimeMode expression value
          unless (actualMode == expectedMode) $
            throw expression StructuralUse "callable argument structural mode mismatch"
          Right next
        _ -> throw expression TypeMismatch
          "callable argument must produce exactly one continuing value"

    callableRuntimeMode expression value = case value of
      RuntimeUnit -> Right Unrestricted
      RuntimeScalar scalar ->
        Right (decisionCarrierMode (scalarMode scalar) (scalarShape scalar))
      RuntimeTuple _ -> throw expression TypeMismatch
        "tuple-valued callable arguments require an explicit product signature"

    callableResultValue signature = case surfaceCallableResult signature of
      Nothing -> Right RuntimeUnit
      Just (mode, ty)
        | compareTypes ty TyUnit == DefinitionallyEqual ->
            if mode == Unrestricted
              then Right RuntimeUnit
              else throw located TypeMismatch
                "callable signature cannot return restricted Unit"
        | otherwise -> Right
            (RuntimeScalar (ScalarValue mode ty (shapeForType ty)))

    callableDecision next signature outcomes resources = do
      when (null outcomes) $
        throw located TypeMismatch "callable decision declares no outcomes"
      let labels = map callableOutcomeLabel outcomes
          continuingLabels = Set.fromList
            [ callableOutcomeLabel outcome
            | outcome <- outcomes
            , callableOutcomeControl outcome == CallableOutcomeContinues
            ]
          resourceLabels = Map.keysSet resources
      unless (Set.size (Set.fromList labels) == length labels) $
        throw located TypeMismatch "callable decision outcome labels are not unique"
      unless (all exactObligationArity outcomes) $
        throw located MissingEvidence
          "CALL-019 residual obligation bindings are missing or substituted"
      unless (Set.null resourceLabels || resourceLabels == continuingLabels) $
        throw located IncompatibleBranchResidue
          "CALL-019 occurrence resource residue does not exactly cover continuing outcomes"
      case surfaceCallableResult signature of
        Nothing -> Right
          [ valuePath next (RuntimeScalar
              (ScalarValue Unrestricted
                (TyOpaque "CallableDecision")
                (DecisionShape (CallableDecision outcomes resources))))
          ]
        Just _ -> throw located TypeMismatch
          "branch-dispatched callable cannot also expose one unbranched result"

    exactObligationArity outcome =
      length (callableOutcomeObligations outcome)
        == callableOutcomeResidualObligationArity outcome

evalPrimitive
  :: SurfaceEnvironment
  -> SurfaceState
  -> Located SurfaceExpression
  -> Text
  -> [Located SurfaceExpression]
  -> Either SurfaceCheckError [SurfacePath]
evalPrimitive environment state located name arguments =
  case Map.lookup name (surfacePrimitives environment) of
    Nothing -> throw located UnknownPrimitive
      ("primitive is not declared in Sigma: " <> name)
    Just primitive -> evalPrimitiveRule environment state located primitive arguments

evalPrimitiveRule
  :: SurfaceEnvironment
  -> SurfaceState
  -> Located SurfaceExpression
  -> PrimitiveSemantics
  -> [Located SurfaceExpression]
  -> Either SurfaceCheckError [SurfacePath]
evalPrimitiveRule environment state located primitive arguments =
  case primitive of
    PrimitiveSupportedVersions -> do
      arity 0
      let binder = Name "$versions"
          base = TyOpaqueSorted "SupportedVersions" versionSetSort
          proposition = LessThan (RefNat 0) (RefLen (RefVar binder))
      scalar (TyRefined binder base proposition) PlainShape
    PrimitiveSha256 -> readArguments 1 >> scalar (TyOpaque "Digest") PlainShape
    PrimitiveShouldCancel -> arity 0 >> scalar TyBool (DecisionShape BooleanDecision)
    PrimitiveChooseSupported ->
      readArguments 2 >> scalar (TyOpaque "SupportedDecision") (DecisionShape ChooseSupportedDecision)
    PrimitiveStore -> do
      arity 1
      (_, next) <- moveLinearArgument state (head arguments)
      Right
        [ valuePath next (RuntimeScalar
            (ScalarValue Unrestricted
              (TyOpaque "StoreResult")
              (DecisionShape StoreDecision)))
        ]
    PrimitiveFixtureBytes -> do
      arity 0
      let (frame, next) = freshFrame state
      Right
        [ valuePath next (RuntimeScalar
            (ScalarValue Unrestricted
              (TyOpaqueSorted "RawBytes" byteSequenceSort)
              (FixtureRawShape frame)))
        ]
    PrimitiveUncheckedU32Add -> do
      readArguments 2
      scalar (TyUInt 32) UncheckedArithmeticShape
    PrimitiveNewCancellationScope -> do
      arity 0
      Right
        [ valuePath state (RuntimeTuple
            [ RuntimeScalar (ScalarValue Linear (TyOpaque "CancelScope") PlainShape)
            , RuntimeScalar (ScalarValue Affine (TyOpaque "CancelCap") PlainShape)
            ])
        ]
    PrimitiveAllocateLinearBuffer ->
      arity 1 >> scalarWithMode Linear (TyOpaque "LinearBuffer") PlainShape
    PrimitiveRecordUploadId -> readArguments 1 >> unit
    PrimitiveConsumeBeginPolicyEvidence -> do
      arity 1
      evidenceName <- namedExpression MissingEvidence (head arguments)
      meta <- lookupMeta (head arguments) (unName evidenceName) state
      let checkedUse = Right [valuePath
            (recordSourceEvidence (locatedSpan located)
              (SourceBeginPolicyEvidence evidenceName (bindingType meta)) state)
            RuntimeUnit]
      case bindingType meta of
        TyValidated "BeginPolicy" _ _ -> checkedUse
        TyProof (Atom "BeginPolicy" _) -> checkedUse
        _ -> throw (head arguments) MissingEvidence
          "binding is not BeginPolicy evidence"
    PrimitiveUse -> do
      next <- foldM consumeRestrictedIfNamed state arguments
      Right [valuePath next RuntimeUnit]
    PrimitiveInspect -> readArguments 1 >> unit
    PrimitiveAuthorizeStore -> consumeOne
    PrimitiveDelegate -> consumeOne
    PrimitiveContinueCommonState -> readArguments 1 >> unit
    PrimitiveProviderDecision disciplines outcomes -> do
      arity (length disciplines)
      when (null outcomes) $
        throw located TypeMismatch "provider decision declares no outcomes"
      let labels = map providerOutcomeLabel outcomes
      unless (Set.size (Set.fromList labels) == length labels) $
        throw located TypeMismatch "provider decision outcome labels are not unique"
      next <- foldM applyProviderArgument state (zip disciplines arguments)
      Right
        [ valuePath next (RuntimeScalar
            (ScalarValue Unrestricted
              (TyOpaque "ProviderDecision")
              (DecisionShape (ProviderDecision outcomes))))
        ]
    PrimitiveHandlePayload -> unit
  where
    arity expected = unless (length arguments == expected) $
      throw located TypeMismatch
        ("primitive arity mismatch; expected " <> Text.pack (show expected))

    readArguments expected = do
      arity expected
      mapM_ (inferReadOnlyScalar environment state) arguments

    scalar ty shape = scalarWithMode Unrestricted ty shape
    scalarWithMode mode ty shape =
      Right [valuePath state (RuntimeScalar (ScalarValue mode ty shape))]
    unit = Right [valuePath state RuntimeUnit]

    consumeOne = do
      arity 1
      (_, next) <- moveVariableArgument state (head arguments)
      Right [valuePath next RuntimeUnit]

    consumeRestrictedIfNamed current expression = case locatedValue expression of
      VariableExpression name -> case Map.lookup name (stateBindings current) of
        Just meta | bindingMode meta /= Unrestricted ->
          snd <$> moveVariable expression name current
        _ -> Right current
      _ -> Right current

    applyProviderArgument current (discipline, expression) =
      case discipline of
        PrimitiveReadOnly -> do
          _ <- inferReadOnlyScalar environment current expression
          Right current
        PrimitiveConsume -> do
          (value, next) <- moveVariableArgument current expression
          when (scalarMode value == Unrestricted) $
            throw expression StructuralUse
              "provider consume argument requires an affine or linear owner"
          Right next

moveVariableArgument
  :: SurfaceState
  -> Located SurfaceExpression
  -> Either SurfaceCheckError (ScalarValue, SurfaceState)
moveVariableArgument state expression = do
  name <- namedExpression StructuralUse expression
  moveVariable expression (unName name) state

moveLinearArgument
  :: SurfaceState
  -> Located SurfaceExpression
  -> Either SurfaceCheckError (ScalarValue, SurfaceState)
moveLinearArgument state expression = do
  (scalar, next) <- moveVariableArgument state expression
  unless (scalarMode scalar == Linear) $
    throw expression StructuralUse "operation requires a linear owner"
  Right (scalar, next)

evalSequentialValues
  :: SurfaceEnvironment
  -> SurfaceState
  -> [Located SurfaceExpression]
  -> Either SurfaceCheckError ([RuntimeValue], SurfaceState)
evalSequentialValues environment = go []
  where
    go accumulated current [] = Right (reverse accumulated, current)
    go accumulated current (expression : rest) = do
      paths <- evalExpression environment current expression
      case paths of
        [SurfacePath PathContinue next (Just value)] ->
          go (value : accumulated) next rest
        _ -> throw expression TypeMismatch
          "tuple element cannot branch or terminate"

evalReceive
  :: SurfaceEnvironment
  -> SurfaceState
  -> Located SurfaceExpression
  -> Located SurfaceType
  -> Located SurfaceExpression
  -> Either SurfaceCheckError [SurfacePath]
evalReceive environment state located surfaceMessage endpointExpression =
  evalReceiveWithBinding environment state located surfaceMessage endpointExpression Nothing

evalReceiveWithBinding
  :: SurfaceEnvironment
  -> SurfaceState
  -> Located SurfaceExpression
  -> Located SurfaceType
  -> Located SurfaceExpression
  -> Maybe RefTerm
  -> Either SurfaceCheckError [SurfacePath]
evalReceiveWithBinding environment state located surfaceMessage endpointExpression actual = do
  endpoint <- endpointName endpointExpression
  meta <- lookupMeta endpointExpression endpoint state
  expectedMessage <- sessionReceiveMessage located meta
  (_, writtenMessage, _) <- resolveSurfaceType environment state surfaceMessage
  unless (compareTypes writtenMessage expectedMessage == DefinitionallyEqual) $
    throw surfaceMessage TypeMismatch
      "written receive type does not match the protocol message"
  let (temp, state1) = freshName "$recv" state
  rawStep <- mapSession located $
    receiveEndpoint (Name endpoint) temp (resourceContext (stateCore state1))
  message <- requireMessage located rawStep
  step <- instantiateSurfaceMessageStep located actual rawStep
  let state2 = applySessionContext endpoint (stepContext step) state1
  (successor, state3) <- extractLinearTemp (locatedSpan located) temp state2
  mode <- maybe (throw located TypeMismatch "nominal payload requires a checked structural mode") Right
    (messageMode (messageType message))
  let received = ScalarValue
        mode
        (messageType message)
        (shapeForType (messageType message))
  Right
    [ valuePath state3
        (RuntimeTuple [RuntimeScalar successor, RuntimeScalar received])
    ]

evalReceiveFrame
  :: SurfaceEnvironment
  -> SurfaceState
  -> Located SurfaceExpression
  -> Located SurfaceExpression
  -> Either SurfaceCheckError [SurfacePath]
evalReceiveFrame environment state located endpointExpression = do
  endpoint <- endpointName endpointExpression
  _ <- sessionReceiveFrameGrammar located =<< lookupMeta endpointExpression endpoint state
  let (pendingTemp, state1) = freshName "$pending" state
      (frame, state2) = freshFrame state1
  step <- mapRecognition located $
    receiveFrame
      (Name endpoint)
      pendingTemp
      frame
      (resourceContext (stateCore state2))
  let state3 = applySessionContext endpoint (receiveFrameContext step) state2
  (pendingScalar, state4) <- extractLinearTemp (locatedSpan located) pendingTemp state3
  if surfaceLegacyReceiveFrameRaw environment
    then Right
      [ valuePath state4 (RuntimeTuple
          [ RuntimeScalar pendingScalar
          , RuntimeScalar
              (ScalarValue Unrestricted
                (TyOpaqueSorted "RawBytes" byteSequenceSort)
                (LegacyRawShape (pendingGrammar (receivePendingSpec step)) frame))
          ])
      ]
    else Right [valuePath state4 (RuntimeScalar pendingScalar)]

evalRecognize
  :: SurfaceEnvironment
  -> SurfaceState
  -> Located SurfaceExpression
  -> Text
  -> Located SurfaceExpression
  -> Either SurfaceCheckError [SurfacePath]
evalRecognize environment state located grammar rawExpression = do
  raw <- inferReadOnlyScalar environment state rawExpression
  case scalarShape raw of
    PendingRawShape rawView -> do
      unless (rawGrammarId rawView == GrammarId grammar) $
        throw located RecognitionProvenance
          "recognizer grammar differs from pending frame grammar"
      parsed <- mapRecognition located $
        trustedRecognitionSuccess
          rawView
          (Name ("$parsed-" <> grammar))
          (resourceContext (stateCore state))
      failure <- mapRecognition located $
        trustedRecognitionFailure
          rawView
          "recognition-failure"
          (resourceContext (stateCore state))
      decision (RecognitionDecision parsed failure grammar)
    LegacyRawShape grammarId frame
      | grammarId == GrammarId grammar ->
          decision (LegacyRecognitionDecision grammarId frame grammar)
      | otherwise -> throw located RecognitionProvenance
          "recognizer grammar differs from pending frame grammar"
    FixtureRawShape frame -> Right
      [ valuePath state (RuntimeScalar
          (ScalarValue Unrestricted
            (TyOpaque ("Parsed[" <> grammar <> "]"))
            (ExternalParsedShape grammar frame)))
      ]
    _ -> throw rawExpression TypeMismatch "recognize requires a raw byte view"
  where
    decision kind = Right
      [ valuePath state (RuntimeScalar
          (ScalarValue Unrestricted
            (TyOpaque "RecognitionDecision")
            (DecisionShape kind)))
      ]

evalValidate
  :: SurfaceEnvironment
  -> SurfaceState
  -> Located SurfaceExpression
  -> Text
  -> Maybe (Located SurfaceExpression)
  -> Located SurfaceExpression
  -> Either SurfaceCheckError [SurfacePath]
evalValidate environment state located claim context subject
  | claim == "DigestMatches" = do
      case context of
        Just _ -> throw located TypeMismatch
          "DigestMatches does not accept an explicit context locator"
        Nothing -> Right ()
      (beginName, stableOwner) <- digestMatchesForSubject subject
      (certifiedBegin, certifiedOwner) <-
        case certifyDigestSubject beginName stableOwner of
          Right pair -> Right pair
          Left errorValue -> throw located TypeMismatch
            ("DigestMatches subject correspondence kernel disagreement: "
              <> Text.pack (show errorValue))
      let proposition =
            Atom "DigestMatches" [RefVar certifiedBegin, certifiedOwner]
      decision (DigestDecision proposition)
  | otherwise = do
      contextName <- case context of
        Just expression -> namedExpression MissingEvidence expression
        Nothing -> Right (Name "$implicit-context")
      subjectName <- namedExpression TypeMismatch subject
      _ <- lookupMeta subject (unName subjectName) state
      decision (ValidationDecision claim contextName subjectName)
  where
    digestMatchesForSubject expression =
      case locatedValue expression of
        TupleExpression [beginExpression, payloadExpression] -> do
          beginName <- namedExpression TypeMismatch beginExpression
          beginScalar <- inferReadOnlyScalar environment state beginExpression
          unless (grammarOfTy (scalarType beginScalar) == Just "Begin") $
            throw beginExpression TypeMismatch
              "DigestMatches first subject must be a Begin value"

          payloadScalar <- inferReadOnlyScalar environment state payloadExpression
          stableOwner <- case scalarShape payloadScalar of
            BorrowedViewShape _ (Just stable) -> Right stable
            BorrowedViewShape _ Nothing ->
              throw payloadExpression TypeMismatch
                "DigestMatches payload view has no stable owner identity"
            _ -> throw payloadExpression TypeMismatch
              "DigestMatches second subject must be a borrowed byte view"

          unless
            (compareTypes
              (scalarType payloadScalar)
              (TyOpaqueSorted "SharedBytes" byteSequenceSort)
              == DefinitionallyEqual) $
            throw payloadExpression TypeMismatch
              "DigestMatches second subject has the wrong validator type"

          Right (beginName, stableOwner)
        TupleExpression _ ->
          throw expression TypeMismatch
            "DigestMatches requires exactly two ordered subjects"
        _ ->
          throw expression TypeMismatch
            "DigestMatches requires an ordered (Begin, borrowed-bytes) subject pair"

    decision kind = Right
      [ valuePath state (RuntimeScalar
          (ScalarValue Unrestricted
            (TyOpaque "ValidationDecision")
            (DecisionShape kind)))
      ]

    _ = located

evalSend
  :: SurfaceEnvironment
  -> Bool
  -> SurfaceState
  -> Located SurfaceExpression
  -> Located SurfaceExpression
  -> Located SurfaceExpression
  -> Either SurfaceCheckError [SurfacePath]
evalSend environment exact state located valueExpression endpointExpression = do
  endpoint <- endpointName endpointExpression
  endpointMeta <- lookupMeta endpointExpression endpoint state
  expected <- sessionSendMessage located endpointMeta
  when (exact && not (isBytesTy expected)) $
    throw located TypeMismatch "send_exact requires a byte protocol message"
  actual <- messageOccurrenceTerm environment state valueExpression
  (value, state1) <- moveOrReadValue environment state valueExpression
  checkScalarAgainst state1 valueExpression value expected
  let (temp, state2) = freshName "$send" state1
  rawStep <- mapSession located $
    sendEndpoint (Name endpoint) temp (resourceContext (stateCore state2))
  step <- instantiateSurfaceMessageStep located actual rawStep
  let state3 = applySessionContext endpoint (stepContext step) state2
  (successor, state4) <- extractLinearTemp (locatedSpan located) temp state3
  Right [valuePath state4 (RuntimeScalar successor)]

evalReceiveExact
  :: SurfaceEnvironment
  -> SurfaceState
  -> Located SurfaceExpression
  -> Located SurfaceExpression
  -> Located SurfaceExpression
  -> Maybe (Located SurfaceExpression)
  -> Either SurfaceCheckError [SurfacePath]
evalReceiveExact environment state located count endpointExpression explicitEvidence =
  evalReceiveExactWithBinding
    environment state located count endpointExpression explicitEvidence Nothing

evalReceiveExactWithBinding
  :: SurfaceEnvironment
  -> SurfaceState
  -> Located SurfaceExpression
  -> Located SurfaceExpression
  -> Located SurfaceExpression
  -> Maybe (Located SurfaceExpression)
  -> Maybe RefTerm
  -> Either SurfaceCheckError [SurfacePath]
evalReceiveExactWithBinding environment state located count endpointExpression explicitEvidence actual = do
  endpoint <- endpointName endpointExpression
  endpointMeta <- lookupMeta endpointExpression endpoint state
  expected <- sessionReceiveMessage located endpointMeta
  expectedIndex <- case rewriteTy state expected of
    TyBytes index -> Right index
    other -> throw located TypeMismatch
      ("receive_exact requires Bytes, found " <> Text.pack (show other))
  checkedState <- checkConfiguredRequirement
    environment state count (surfaceReceiveExactRequirement environment) explicitEvidence
  rawCount <- mapElaboration count $
    elaborateRefTerm (elaborationEnv environment state) count
  (natCount, _) <- mapFocusing count $
    elaborateRefTermAs
      (surfaceStaticContext environment)
      (stateCore state)
      SortNat
      (rewriteRefTerm state rawCount)
  unless (normalizeRefTerm natCount == normalizeRefTerm expectedIndex) $
    throw count TypeMismatch
      "receive_exact count differs from the protocol byte length"
  let (temp, state1) = freshName "$receive-exact" checkedState
  rawStep <- mapSession located $
    receiveEndpoint (Name endpoint) temp (resourceContext (stateCore state1))
  step <- instantiateSurfaceMessageStep located actual rawStep
  let state2 = applySessionContext endpoint (stepContext step) state1
  (successor, state3) <- extractLinearTemp (locatedSpan located) temp state2

  let payload = ScalarValue Linear (TyBytes expectedIndex) (OwnedBytesShape expectedIndex Nothing)
  Right
    [ valuePath state3
        (RuntimeTuple [RuntimeScalar successor, RuntimeScalar payload])
    ]

evalSelect
  :: SurfaceEnvironment
  -> SurfaceState
  -> Located SurfaceExpression
  -> BranchValue
  -> Located SurfaceExpression
  -> Maybe (Located SurfaceExpression)
  -> Either SurfaceCheckError [SurfacePath]
evalSelect environment state located branch endpointExpression explicitEvidence = do
  endpoint <- endpointName endpointExpression
  endpointMeta <- lookupMeta endpointExpression endpoint state
  (expectedPayload, _) <- sessionSelectBranch located endpointMeta (branchValueLabel branch)
  actual <- selectedOccurrenceTerm environment state expectedPayload (branchValueArguments branch)
  requiredUses <- mapM
    (\requirement -> checkRequirement environment state located requirement explicitEvidence)
    (Map.findWithDefault []
      (branchValueLabel branch)
      (surfaceSelectRequirements environment))
  let withRequirements = foldl'
        (\current use -> recordSourceEvidence (locatedSpan located) use current)
        state requiredUses
  state1 <- checkSelectedPayload
    environment withRequirements expectedPayload (branchValueArguments branch) explicitEvidence
  let (temp, state2) = freshName "$select" state1
  rawStep <- mapSession located $
    selectEndpoint
      (Name endpoint)
      temp
      (branchValueLabel branch)
      (resourceContext (stateCore state2))
  step <- instantiateSurfaceMessageStep located actual rawStep
  let state3 = applySessionContext endpoint (stepContext step) state2
  (successor, state4) <- extractLinearTemp (locatedSpan located) temp state3
  Right [valuePath state4 (RuntimeScalar successor)]

evalCommit
  :: SurfaceEnvironment
  -> SurfaceState
  -> Located SurfaceExpression
  -> Located SurfaceExpression
  -> Located SurfaceExpression
  -> Either SurfaceCheckError [SurfacePath]
evalCommit environment state located pendingExpression evidenceExpression = do
  pendingName <- namedExpression RecognitionProvenance pendingExpression
  pendingMeta <- lookupMeta pendingExpression (unName pendingName) state
  spec <- case bindingType pendingMeta of
    TyPendingRecv pending -> Right pending
    _ -> throw pendingExpression RecognitionProvenance
      "commit_receive target is not a pending receive"
  evidence <- inferReadOnlyScalar environment state evidenceExpression
  (successor, next) <- case scalarShape evidence of
    ParsedShape parsed _ -> do
      let (temp, state1) = freshName "$commit" state
      step <- mapRecognition located $
        commitReceive pendingName temp parsed (resourceContext (stateCore state1))
      let state2 = applySessionContext (unName pendingName) (commitContext step) state1
      extractLinearTemp (locatedSpan located) temp state2
    LegacyParsedShape grammar frame _
      | grammar == pendingGrammar spec && frame == pendingFrame spec -> do
          (_, context) <- mapCore (locatedSpan located) RecognitionProvenance $
            consumeLinear pendingName (resourceContext (stateCore state))
          let state1 = consumeSurfaceName (unName pendingName) state
              (temp, state2) = freshName "$legacy-commit" state1
          context2 <- mapCore (locatedSpan located) RecognitionProvenance $
            insertBinding Linear temp (TyEndpoint (pendingContinuation spec)) context
          extractLinearTemp
            (locatedSpan located)
            temp
            state2 { stateCore = (stateCore state2) { resourceContext = context2 } }
      | otherwise -> throw evidenceExpression RecognitionProvenance
          "parsed evidence belongs to a different frame"
    ExternalParsedShape _ _ -> throw evidenceExpression RecognitionProvenance
      "fixture recognition evidence cannot commit this pending receive"
    ForgedParsedShape -> throw evidenceExpression RecognitionProvenance
      "forged parsed evidence has no ingress provenance"
    _ -> throw evidenceExpression RecognitionProvenance
      "commit_receive requires Parsed evidence"
  let evidenceSource = case locatedValue evidenceExpression of
        VariableExpression name -> Just (Name name)
        _ -> Nothing
      recorded = recordSourceEvidence (locatedSpan located)
        (SourceParsedCommitEvidence pendingName evidenceSource (scalarShape evidence)) next
  Right [valuePath recorded (RuntimeScalar successor)]

evalBorrow
  :: SurfaceEnvironment
  -> SurfaceState
  -> Located SurfaceExpression
  -> Located SurfaceExpression
  -> Text
  -> Located Block
  -> Either SurfaceCheckError [SurfacePath]
evalBorrow environment state located ownerExpression viewName body =
  fst (evalBorrowTraced environment state located ownerExpression viewName body)

-- | The normal evaluator and the observation API share *one* transition
-- implementation. Unlike Either alone, the paired result retains checkpoints
-- reached before a rejection. No later state is fabricated on that path.
evalBorrowTraced
  :: SurfaceEnvironment
  -> SurfaceState
  -> Located SurfaceExpression
  -> Located SurfaceExpression
  -> Text
  -> Located Block
  -> (Either SurfaceCheckError [SurfacePath], [BorrowTraceCheckpoint])
evalBorrowTraced environment state located ownerExpression viewName body =
  case do
    ownerName <- namedExpression BorrowEscape ownerExpression
    ownerMeta <- lookupMeta ownerExpression (unName ownerName) state
    Right (ownerName, ownerMeta)
  of
    Left err -> (Left err, [])
    Right (ownerName, ownerMeta) ->
      let entry = snapshotBorrow TraceBeforeLoan ownerName viewName state
      in case begin ownerName ownerMeta of
           Left err -> (Left err, [entry])
           Right (view, loaned) ->
             let started = snapshotBorrow TraceLoanStarted ownerName viewName loaned
                 prefix = [entry, started]
             in case insertBindingMeta (locatedSpan located) viewName
                 (BindingMeta Unrestricted (scalarType view) (scalarShape view))
                 loaned of
                  Left err -> (Left err, prefix)
                  Right withView ->
                    case checkScopedValueBlock environment state withView body of
                      Left err -> (Left err, prefix)
                      Right bodyPaths ->
                        let (finished, suffix) = finishAll ownerName bodyPaths
                        in (finished, prefix ++ suffix)
  where
    begin ownerName ownerMeta = case bindingType ownerMeta of
      TyPendingRecv _ -> do
        (raw, context) <- mapRecognition located $
          beginRawLoan ownerName (resourceContext (stateCore state))
        Right
          ( ScalarValue Unrestricted
              (TyOpaqueSorted "RawBytes" byteSequenceSort)
              (PendingRawShape raw)
          , state { stateCore = (stateCore state) { resourceContext = context } }
          )
      _
        | bindingMode ownerMeta == Linear || bindingMode ownerMeta == Affine -> do
            context <- mapCore (locatedSpan located) BorrowEscape $
              startSharedLoan ownerName (resourceContext (stateCore state))
            Right
              ( ScalarValue Unrestricted
                  (TyOpaqueSorted "SharedBytes" byteSequenceSort)
                  (BorrowedViewShape ownerName (stableByteOwner ownerMeta))
              , state { stateCore = (stateCore state) { resourceContext = context } }
              )
        | otherwise -> throw ownerExpression BorrowEscape
            "borrow requires an affine or linear owner"

    stableByteOwner meta = case bindingShape meta of
      OwnedBytesShape _ stable -> stable
      _ -> Nothing

    finishAll _ [] = (Right [], [])
    finishAll ownerName (path : rest) =
      let (current, currentPoints) = finishOne ownerName path
      in case current of
           Left err -> (Left err, currentPoints)
           Right next ->
             let (remaining, remainingPoints) = finishAll ownerName rest
             in (fmap (next :) remaining, currentPoints ++ remainingPoints)

    finishOne ownerName path =
      let escapes = case pathValue path of
            Just value -> containsBorrowedView ownerName value
            Nothing -> False
          bodyPoint =
            snapshotBorrow (TraceBodyResult escapes) ownerName viewName
              (pathState path)
      in if pathControl path /= PathContinue
           then (throw located BorrowEscape
                   "borrow body terminates before the loan ends", [bodyPoint])
           else if escapes
             then ( throw located BorrowEscape
                      "shared view escapes its lexical scope"
                  , [ bodyPoint
                    , snapshotBorrow TraceEscapeRejected ownerName viewName
                        (pathState path)
                    ])
             else case removeScopedBinding (locatedSpan located) viewName
                 (pathState path) of
               Left err -> (Left err, [bodyPoint])
               Right state1 ->
                 case mapCore (locatedSpan located) BorrowEscape $
                     endSharedLoan ownerName (resourceContext (stateCore state1)) of
                   Left err -> (Left err, [bodyPoint])
                   Right context ->
                     let closed = state1
                           { stateCore = (stateCore state1)
                               { resourceContext = context }
                           }
                     in ( Right path { pathState = closed }
                        , [ bodyPoint
                          , snapshotBorrow TraceLoanClosed ownerName viewName closed
                          ])

containsBorrowedView :: Name -> RuntimeValue -> Bool
containsBorrowedView _ RuntimeUnit = False
containsBorrowedView owner (RuntimeTuple values) = any (containsBorrowedView owner) values
containsBorrowedView owner (RuntimeScalar scalar) = case scalarShape scalar of
  BorrowedViewShape actual _ -> actual == owner
  PendingRawShape _ -> True
  _ -> False

-- | A decision scrutinee is an expression, not merely a read-only term.
-- Evaluate it once, carry its resource effects into every arm, and refuse a
-- scrutinee that itself branches or terminates.  This is the surface analogue
-- of A-normalization and is essential for validate/recognize/store decisions.
evalDecide
  :: SurfaceEnvironment
  -> SurfaceState
  -> Located SurfaceExpression
  -> Located SurfaceExpression
  -> [Located CaseArm]
  -> Either SurfaceCheckError [SurfacePath]
evalDecide environment state located scrutinee arms = do
  evaluated <- evalExpression environment state scrutinee
  (scalar, decisionState) <- case evaluated of
    [SurfacePath PathContinue next (Just (RuntimeScalar value))] -> Right (value, next)
    [SurfacePath PathContinue _ (Just _)] ->
      throw scrutinee TypeMismatch "decide requires a scalar decision value"
    [SurfacePath PathContinue _ Nothing] ->
      throw scrutinee TypeMismatch "decide scrutinee produced no value"
    _ -> throw scrutinee TypeMismatch
      "decide scrutinee may not branch or terminate"
  decision <- case scalarShape scalar of
    DecisionShape value -> Right value
    _
      | scalarType scalar == TyBool -> Right BooleanDecision
      | otherwise -> throw scrutinee TypeMismatch
          "decide requires a declared decision value"
  let expected = Set.fromList (decisionLabels decision)
      actual = Set.fromList $
        map (casePatternLabel . caseArmPattern . locatedValue) arms
  unless (expected == actual && Set.size expected == length arms) $
    throw located BranchExhaustiveness
      "decision handlers do not exactly cover all alternatives"
  concat <$> mapM (checkDecisionArm environment decisionState decision) arms

checkDecisionArm
  :: SurfaceEnvironment
  -> SurfaceState
  -> DecisionKind
  -> Located CaseArm
  -> Either SurfaceCheckError [SurfacePath]
checkDecisionArm environment original decision locatedArm = do
  let pattern' = caseArmPattern (locatedValue locatedArm)
      label = casePatternLabel pattern'
      state = enterEvidenceBranch (locatedSpan locatedArm) label original
  case callableDecisionControl decision label of
    Just (CallableOutcomeCloses outcome) ->
      checkDeclaredTerminalCallableArm environment state outcome locatedArm
    Just (CallableOutcomeFatals outcome) ->
      checkDeclaredFatalCallableArm environment state outcome locatedArm
    _ -> do
      resourceState <- applyCallableDecisionResources
        (locatedSpan locatedArm) decision label state
      withBinders <- bindDecisionPattern
        resourceState
        decision
        label
        (casePatternBinders pattern')
        locatedArm
      case callableDecisionObligations decision label of
        Just obligations ->
          checkCallableDecisionArm
            environment
            resourceState
            withBinders
            obligations
            (caseArmBody (locatedValue locatedArm))
        Nothing ->
          checkScopedValueBlock
            environment
            resourceState
            withBinders
            (caseArmBody (locatedValue locatedArm))

applyCallableDecisionResources
  :: SourceSpan
  -> DecisionKind
  -> Text
  -> SurfaceState
  -> Either SurfaceCheckError SurfaceState
applyCallableDecisionResources span' decision label state = case decision of
  CallableDecision _ resources -> case Map.lookup label resources of
    Nothing -> Right state
    Just resourceSpec -> applyCallableOutcomeResourceSpec span' resourceSpec state
  _ -> Right state

applyCallableOutcomeResourceSpec
  :: SourceSpan
  -> CallableOutcomeResourceSpec
  -> SurfaceState
  -> Either SurfaceCheckError SurfaceState
applyCallableOutcomeResourceSpec span' resourceSpec initial = do
  next <- foldM applyOne initial $
    Map.toAscList (callableOutcomeResourceBindings resourceSpec)
  applyActiveEndpoint next
  where
    applyOne current (name, expectation) = case expectation of
      CallableOutcomeResourceAbsent -> removeExisting name current
      CallableOutcomeResourcePresent expected ->
        case Map.lookup name (stateBindings current) of
          Just actual | actual == expected -> Right current
          _ -> do
            cleared <- removeExisting name current
            insertBindingMeta span' name expected cleared

    removeExisting name current = case Map.lookup name (stateBindings current) of
      Nothing -> Right current
      Just meta -> case bindingMode meta of
        Unrestricted -> removeScopedBinding span' name current
        Affine -> snd <$> moveVariable (Located span' ()) name current
        Linear -> snd <$> moveVariable (Located span' ()) name current

    applyActiveEndpoint current = case
        callableOutcomeResourceActiveEndpoint resourceSpec of
      Nothing -> Right current { stateActiveEndpoint = Nothing }
      Just name -> case Map.lookup name (stateBindings current) of
        Just meta -> case bindingType meta of
          TyEndpoint _ -> Right current { stateActiveEndpoint = Just name }
          actual -> resourceError
            ("CALL-019 active endpoint residue names non-endpoint binding "
              <> name <> ": " <> Text.pack (show actual))
        Nothing -> resourceError
          ("CALL-019 active endpoint residue names absent binding " <> name)

    resourceError detail = Left SurfaceCheckError
      { surfaceErrorSpan = span'
      , surfaceErrorClass = IncompatibleBranchResidue
      , surfaceErrorDetail = detail
      }

callableDecisionObligations
  :: DecisionKind
  -> Text
  -> Maybe [(Text, Proposition)]
callableDecisionObligations decision label = case decision of
  CallableDecision outcomes _ -> case
      [ callableOutcomeObligations outcome
      | outcome <- outcomes
      , callableOutcomeLabel outcome == label
      , callableOutcomeControl outcome == CallableOutcomeContinues
      ] of
    [obligations] -> Just obligations
    _ -> Nothing
  _ -> Nothing

checkCallableDecisionArm
  :: SurfaceEnvironment
  -> SurfaceState
  -> SurfaceState
  -> [(Text, Proposition)]
  -> Located Block
  -> Either SurfaceCheckError [SurfacePath]
checkCallableDecisionArm environment incoming scoped obligations body = do
  paths <- checkValueBlock environment scoped body
  mapM checkAndPrune paths
  where
    checkAndPrune path = do
      checked <- foldM checkObligation (pathState path) obligations
      pruneScopedPath
        (locatedSpan body)
        (Map.keysSet (stateBindings incoming))
        path { pathState = checked }

    checkObligation branchState (name, proposition) =
      let required = rewriteProposition branchState proposition
      in case exactEvidenceBinding required branchState of
        Just binding -> Right (recordSourceEvidence (locatedSpan body)
          (SourceCallableResidualEvidence name required binding) branchState)
        Nothing -> Left SurfaceCheckError
          { surfaceErrorSpan = locatedSpan body
          , surfaceErrorClass = MissingEvidence
          , surfaceErrorDetail =
              "CALL-019 residual obligation is not discharged: " <> name
          }

callableDecisionControl :: DecisionKind -> Text -> Maybe CallableOutcomeControlSpec
callableDecisionControl decision label = case decision of
  CallableDecision outcomes _ -> case
      [ callableOutcomeControl outcome
      | outcome <- outcomes
      , callableOutcomeLabel outcome == label
      ] of
    [control] -> Just control
    _ -> Nothing
  _ -> Nothing

checkDeclaredTerminalCallableArm
  :: SurfaceEnvironment
  -> SurfaceState
  -> Outcome
  -> Located CaseArm
  -> Either SurfaceCheckError [SurfacePath]
checkDeclaredTerminalCallableArm environment state outcome locatedArm = do
  let pattern' = caseArmPattern (locatedValue locatedArm)
      body = caseArmBody (locatedValue locatedArm)
  unless (null (casePatternBinders pattern')) $
    throw locatedArm TypeMismatch
      "declared-terminal callable outcome cannot bind a caller payload"
  unless (null (blockStatements (locatedValue body))) $
    throw locatedArm ControlAfterTerminal
      "declared-terminal callable outcome arm cannot continue"
  ensureTerminalState environment (locatedSpan locatedArm) (Just outcome) state
  Right [SurfacePath (PathClosed outcome) state Nothing]

checkDeclaredFatalCallableArm
  :: SurfaceEnvironment
  -> SurfaceState
  -> Outcome
  -> Located CaseArm
  -> Either SurfaceCheckError [SurfacePath]
checkDeclaredFatalCallableArm environment state outcome locatedArm = do
  let pattern' = caseArmPattern (locatedValue locatedArm)
      body = caseArmBody (locatedValue locatedArm)
  unless (null (casePatternBinders pattern')) $
    throw locatedArm TypeMismatch
      "declared-fatal callable outcome cannot bind a caller payload"
  unless (null (blockStatements (locatedValue body))) $
    throw locatedArm ControlAfterTerminal
      "declared-fatal callable outcome arm cannot continue"
  ensureTerminalState environment (locatedSpan locatedArm) (Just outcome) state
  Right [SurfacePath (PathFatal outcome) state Nothing]

decisionLabels :: DecisionKind -> [Text]
decisionLabels decision = case decision of
  BooleanDecision -> ["true", "false"]
  ChooseSupportedDecision -> ["none", "some"]
  RecognitionDecision {} -> ["rejected", "accepted"]
  LegacyRecognitionDecision {} -> ["failure", "success"]
  ValidationDecision {} -> ["rejected", "accepted"]
  DigestDecision {} -> ["rejected", "accepted"]
  StoreDecision -> ["failure", "success"]
  ProviderDecision outcomes -> map providerOutcomeLabel outcomes
  CallableDecision outcomes _ -> map callableOutcomeLabel outcomes

bindDecisionPattern
  :: SurfaceState
  -> DecisionKind
  -> Text
  -> [Text]
  -> Located a
  -> Either SurfaceCheckError SurfaceState
bindDecisionPattern state decision label binders located =
  case (decision, label, binders) of
    (BooleanDecision, "true", []) -> Right state
    (BooleanDecision, "false", []) -> Right state
    (ChooseSupportedDecision, "none", [noCommon]) ->
      insertProof located noCommon
        (Disjoint serverSupportedTerm helloVersionsTerm) state
    (ChooseSupportedDecision, "some", [version, offered, supported]) -> do
      state1 <- insertBindingMeta (locatedSpan located) version
        (BindingMeta Unrestricted (TyUInt 16) PlainShape) state
      state2 <- insertProof located offered
        (Member (RefVar (Name version)) helloVersionsTerm) state1
      insertProof located supported
        (Member (RefVar (Name version)) serverSupportedTerm) state2
    (RecognitionDecision parsed _ grammar, "accepted", [parsedName]) ->
      insertBindingMeta (locatedSpan located) parsedName
        (BindingMeta Unrestricted
          (TyOpaque ("Parsed[" <> grammar <> "]"))
          (ParsedShape parsed grammar))
        state
    (RecognitionDecision _ failure _, "rejected", [reason]) ->
      insertBindingMeta (locatedSpan located) reason
        (BindingMeta Unrestricted
          (TyOpaque "RecognitionFailure")
          (RecognitionFailureShape failure))
        state
    (LegacyRecognitionDecision grammar frame grammarText, "success", [parsedName]) ->
      insertBindingMeta (locatedSpan located) parsedName
        (BindingMeta Unrestricted
          (TyOpaque ("Parsed[" <> grammarText <> "]"))
          (LegacyParsedShape grammar frame grammarText))
        state
    (LegacyRecognitionDecision grammar frame _, "failure", [reason]) ->
      insertBindingMeta (locatedSpan located) reason
        (BindingMeta Unrestricted
          (TyOpaque "RecognitionFailure")
          (LegacyRecognitionFailureShape grammar frame))
        state
    (ValidationDecision claim context subject, "accepted", [evidence]) ->
      insertBindingMeta (locatedSpan located) evidence
        (BindingMeta Unrestricted
          (TyValidated claim context subject)
          PlainShape)
        state
    (ValidationDecision claim _ _, "rejected", [reason]) ->
      insertBindingMeta (locatedSpan located) reason
        (BindingMeta Unrestricted
          (TyOpaque ("ValidationFailure[" <> claim <> "]"))
          PlainShape)
        state
    (DigestDecision proposition, "accepted", [evidence]) ->
      insertProof located evidence proposition state
    (DigestDecision _, "rejected", [reason]) ->
      insertBindingMeta (locatedSpan located) reason
        (BindingMeta Unrestricted (TyOpaque "DigestFailure") PlainShape) state
    (StoreDecision, "success", [identifier]) ->
      insertBindingMeta (locatedSpan located) identifier
        (BindingMeta Unrestricted (TyOpaque "UploadId") PlainShape) state
    (StoreDecision, "failure", [reason]) ->
      insertBindingMeta (locatedSpan located) reason
        (BindingMeta Unrestricted (TyOpaque "StorageFailure") PlainShape) state
    (ProviderDecision outcomes, providerLabel, providerBinders) ->
      case
        [ providerOutcomePayload outcome
        | outcome <- outcomes
        , providerOutcomeLabel outcome == providerLabel
        ] of
        [payload]
          | length payload == length providerBinders ->
              foldM
                (\current (name, (mode, ty)) ->
                  insertBindingMeta (locatedSpan located) name
                    (BindingMeta mode ty (shapeForBinding name (shapeForType ty)))
                    current)
                state
                (zip providerBinders payload)
        _ -> throw located TypeMismatch
          "provider decision arm binder shape is incompatible with the declared outcome"
    (CallableDecision outcomes _, callableLabel, callableBinders) ->
      case
        [ (callableOutcomePayload outcome, callableOutcomeFacts outcome)
        | outcome <- outcomes
        , callableOutcomeLabel outcome == callableLabel
        , callableOutcomeControl outcome == CallableOutcomeContinues
        ] of
        [(payload, facts)]
          | length payload == length callableBinders -> do
              withPayload <- foldM
                (\current (name, (mode, ty)) ->
                  insertBindingMeta (locatedSpan located) name
                    (BindingMeta mode ty (shapeForBinding name (shapeForType ty)))
                    current)
                state
                (zip callableBinders payload)
              foldM
                (\current (name, proposition) ->
                  insertProof located name proposition current)
                withPayload
                facts
        _ -> throw located TypeMismatch
          "callable decision arm binder shape is incompatible with the declared outcome"
    _ -> throw located TypeMismatch
      "decision arm binder shape is incompatible with the decision result"

insertProof
  :: Located a
  -> Text
  -> Proposition
  -> SurfaceState
  -> Either SurfaceCheckError SurfaceState
insertProof located name proposition state =
  insertBindingMeta (locatedSpan located) name
    (BindingMeta Unrestricted
      (TyProof (rewriteProposition state proposition))
      PlainShape)
    state

evalOffer
  :: SurfaceEnvironment
  -> SurfaceState
  -> Located SurfaceExpression
  -> Located SurfaceExpression
  -> [Located CaseArm]
  -> Either SurfaceCheckError [SurfacePath]
evalOffer environment state located endpointExpression arms = do
  endpoint <- endpointName endpointExpression
  endpointMeta <- lookupMeta endpointExpression endpoint state
  branches <- sessionOfferBranches located endpointMeta
  mapBranchExhaustiveness
    located branches (map (casePatternLabel . caseArmPattern . locatedValue) arms)
  concat <$> mapM (checkOfferArm environment state endpoint) arms

checkOfferArm
  :: SurfaceEnvironment
  -> SurfaceState
  -> Text
  -> Located CaseArm
  -> Either SurfaceCheckError [SurfacePath]
checkOfferArm environment incoming endpoint locatedArm = do
  let pattern' = caseArmPattern (locatedValue locatedArm)
      label = casePatternLabel pattern'
      branched = enterEvidenceBranch (locatedSpan locatedArm) label incoming
      (temp, state1) = freshName "$offer" branched
  rawStep <- mapSession locatedArm $
    offerEndpoint
      (Name endpoint)
      temp
      label
      (resourceContext (stateCore state1))
  let actual = case (stepMessage rawStep, casePatternBinders pattern') of
        (Just _, [name]) -> Just (RefVar (Name name))
        _ -> Nothing
  step <- instantiateSurfaceMessageStep locatedArm actual rawStep
  let state2 = applySessionContext endpoint (stepContext step) state1
  (successor, state3) <- extractLinearTemp (locatedSpan locatedArm) temp state2
  rebound <- insertBindingMeta (locatedSpan locatedArm) endpoint
    (BindingMeta Linear (scalarType successor) PlainShape) state3
  withPayload <- bindOfferPayload
    locatedArm
    (stepMessage step)
    (casePatternBinders pattern')
    rebound
  checkScopedValueBlock
    environment incoming withPayload (caseArmBody (locatedValue locatedArm))

bindOfferPayload
  :: Located a
  -> Maybe MessageSpec
  -> [Text]
  -> SurfaceState
  -> Either SurfaceCheckError SurfaceState
bindOfferPayload _ Nothing [] state = Right state
bindOfferPayload located (Just message) [name] state = do
  mode <- maybe (throw located TypeMismatch "nominal payload requires a checked structural mode") Right
    (messageMode (messageType message))
  insertBindingMeta (locatedSpan located) name
    (BindingMeta
      mode
      (messageType message)
      (shapeForBinding name (shapeForType (messageType message))))
    state
bindOfferPayload located Nothing (_ : _) _ =
  throw located TypeMismatch "branch carries no payload"
bindOfferPayload located (Just _) _ _ =
  throw located TypeMismatch "branch payload binder arity mismatch"

checkValueBlock
  :: SurfaceEnvironment
  -> SurfaceState
  -> Located Block
  -> Either SurfaceCheckError [SurfacePath]
checkValueBlock environment state locatedBlock =
  case blockStatements (locatedValue locatedBlock) of
    [] -> Right [valuePath state RuntimeUnit]
    statements -> do
      prefix <- checkStatements environment [continuePath state] (init statements)
      concat <$> mapM (finish (last statements)) prefix
  where
    finish statement path
      | pathControl path /= PathContinue = Right [path]
      | otherwise = case locatedValue statement of
          ExpressionStatement expression ->
            evalExpression environment (pathState path) expression
          _ -> checkStatement environment statement path

checkScopedValueBlock
  :: SurfaceEnvironment
  -> SurfaceState
  -> SurfaceState
  -> Located Block
  -> Either SurfaceCheckError [SurfacePath]
checkScopedValueBlock environment incoming scoped body = do
  paths <- checkValueBlock environment scoped body
  mapM
    (pruneScopedPath
      (locatedSpan body)
      (Map.keysSet (stateBindings incoming)))
    paths

pruneScopedPath
  :: SourceSpan
  -> Set Text
  -> SurfacePath
  -> Either SurfaceCheckError SurfacePath
pruneScopedPath _ _ path | pathControl path /= PathContinue = Right path
pruneScopedPath span' incoming path = do
  let state = pathState path
      localNames = Map.keysSet (stateBindings state) `Set.difference` incoming
      locals = mapMaybe
        (\name -> fmap ((,) name) (Map.lookup name (stateBindings state)))
        (Set.toList localNames)
      escapedValue = fmap (forgetScopedRecordAliases localNames) (pathValue path)
  ensureEscapingValueSupported localNames escapedValue
  mapM_ ensureDiscardable locals
  next <- foldM (\current name -> removeScopedBinding span' name current)
    state
    (map fst locals)
  Right path { pathState = next, pathValue = escapedValue }
  where
    ensureDiscardable (name, meta)
      | bindingMode meta == Linear = Left SurfaceCheckError
          { surfaceErrorSpan = span'
          , surfaceErrorClass = LinearCompletion
          , surfaceErrorDetail = "linear branch-local binding remains live: " <> name
          }
      | otherwise = Right ()

    ensureEscapingValueSupported localNames maybeValue =
      case maybeValue of
        Nothing -> Right ()
        Just value ->
          let unsupported = Set.intersection localNames (runtimeValueSubjects value)
          in unless (Set.null unsupported) $
              Left SurfaceCheckError
                { surfaceErrorSpan = span'
                , surfaceErrorClass = TypeMismatch
                , surfaceErrorDetail =
                    "branch result depends on out-of-scope subject(s): "
                      <> Text.intercalate ", " (Set.toAscList unsupported)
                }

-- A constructed record copies unrestricted field data.  When such a record
-- leaves a lexical scope, a bare field alias to a local source name can be
-- forgotten if the field's own type is otherwise closed over that scope.  The
-- next binding rebases the field to its new projection identity.  Proofs and
-- genuinely dependent field types still retain their subjects and are rejected
-- by the support check below.
forgetScopedRecordAliases :: Set Text -> RuntimeValue -> RuntimeValue
forgetScopedRecordAliases _ RuntimeUnit = RuntimeUnit
forgetScopedRecordAliases localNames (RuntimeTuple values) =
  RuntimeTuple (map (forgetScopedRecordAliases localNames) values)
forgetScopedRecordAliases localNames (RuntimeScalar scalar) =
  RuntimeScalar (scalar { scalarShape = forgetShape (scalarShape scalar) })
  where
    forgetShape shape = case shape of
      RecordShape record fields ->
        RecordShape record (Map.map forgetField fields)
      other -> other

    forgetField info = case fieldAlias info of
      Just (RefVar (Name subject))
        | Set.member subject localNames
        , Set.null
            (Set.intersection localNames (freeTypeSubjects (fieldType info))) ->
            info { fieldAlias = Nothing }
      _ -> info

runtimeValueSubjects :: RuntimeValue -> Set Text
runtimeValueSubjects RuntimeUnit = Set.empty
runtimeValueSubjects (RuntimeTuple values) =
  Set.unions (map runtimeValueSubjects values)
runtimeValueSubjects (RuntimeScalar scalar) =
  Set.union
    (freeTypeSubjects (scalarType scalar))
    (shapeSubjects (scalarShape scalar))

shapeSubjects :: SurfaceShape -> Set Text
shapeSubjects shape = case shape of
  PlainShape -> Set.empty
  RecordShape _ fields ->
    Set.unions
      [ Set.union
          (freeTypeSubjects (fieldType info))
          (maybe Set.empty (freeTermSubjects Set.empty) (fieldAlias info))
      | info <- Map.elems fields
      ]
  OwnedBytesShape index stable ->
    Set.union
      (freeTermSubjects Set.empty index)
      (maybe Set.empty (freeTermSubjects Set.empty) stable)
  BorrowedViewShape owner stable ->
    Set.insert
      (unName owner)
      (maybe Set.empty (freeTermSubjects Set.empty) stable)
  ParsedShape parsed _ ->
    Set.fromList
      [ unName (parsedPendingOwner parsed)
      , unName (parsedValueName parsed)
      ]
  RecognitionFailureShape failure ->
    Set.singleton (unName (recognitionPendingOwner failure))
  DecisionShape decision -> decisionSubjects decision
  _ -> Set.empty

decisionSubjects :: DecisionKind -> Set Text
decisionSubjects decision = case decision of
  BooleanDecision -> Set.empty
  ChooseSupportedDecision ->
    Set.union
      (freeTermSubjects Set.empty serverSupportedTerm)
      (freeTermSubjects Set.empty helloVersionsTerm)
  RecognitionDecision parsed failure _ ->
    Set.fromList
      [ unName (parsedPendingOwner parsed)
      , unName (parsedValueName parsed)
      , unName (recognitionPendingOwner failure)
      ]
  LegacyRecognitionDecision {} -> Set.empty
  ValidationDecision _ context subject ->
    Set.fromList [unName context, unName subject]
  DigestDecision proposition ->
    freePropositionSubjects Set.empty proposition
  StoreDecision -> Set.empty
  ProviderDecision outcomes ->
    Set.unions
      [ freeTypeSubjects ty
      | outcome <- outcomes
      , (_, ty) <- providerOutcomePayload outcome
      ]
  CallableDecision outcomes resources ->
    Set.union
      (Set.unions
        [ callableOutcomeSubjects outcome
        | outcome <- outcomes
        , callableOutcomeControl outcome == CallableOutcomeContinues
        ])
      (Set.unions (map callableResourceSubjects (Map.elems resources)))
  where
    callableOutcomeSubjects outcome =
      Set.unions
        [ Set.unions
            [ freeTypeSubjects ty
            | (_, ty) <- callableOutcomePayload outcome
            ]
        , Set.unions
            [ freePropositionSubjects Set.empty proposition
            | (_, proposition) <- callableOutcomeFacts outcome
            ]
        , Set.unions
            [ freePropositionSubjects Set.empty proposition
            | (_, proposition) <- callableOutcomeObligations outcome
            ]
        ]

    callableResourceSubjects resourceSpec =
      Set.union
        (maybe Set.empty Set.singleton
          (callableOutcomeResourceActiveEndpoint resourceSpec))
        (Set.unions
          [ Set.insert name (resourceBindingSubjects binding)
          | (name, binding) <-
              Map.toList (callableOutcomeResourceBindings resourceSpec)
          ])

    resourceBindingSubjects binding = case binding of
      CallableOutcomeResourceAbsent -> Set.empty
      CallableOutcomeResourcePresent meta ->
        Set.union
          (freeTypeSubjects (bindingType meta))
          (shapeSubjects (bindingShape meta))

freeTypeSubjects :: Ty -> Set Text
freeTypeSubjects = goTy Set.empty
  where
    goTy bound ty = case ty of
      TyBytes index -> freeTermSubjects bound index
      TyPendingRecv pending ->
        goSession
          (Set.insert (unName (pendingBinder pending)) bound)
          (pendingContinuation pending)
      TyProof proposition -> freePropositionSubjects bound proposition
      TyValidated _ context subject ->
        Set.fromList
          [ name
          | name <- [unName context, unName subject]
          , not (Set.member name bound)
          ]
      TyEndpoint session -> goSession bound session
      TyProduct elements ->
        Set.unions
          (map (goTy bound . productElementType) elements)
      TyRefined binder base proposition ->
        Set.union
          (goTy bound base)
          (freePropositionSubjects
            (Set.insert (unName binder) bound)
            proposition)
      _ -> Set.empty

    goSession bound session = case session of
      Send binder message continuation ->
        Set.union
          (goTy bound message)
          (goSession
            (Set.insert (unName binder) bound)
            continuation)
      Receive binder message continuation ->
        Set.union
          (goTy bound message)
          (goSession
            (Set.insert (unName binder) bound)
            continuation)
      Select branches -> Set.unions (map (goBranch bound) branches)
      Offer branches -> Set.unions (map (goBranch bound) branches)
      End _ -> Set.empty
      Rec _ body -> goSession bound body
      SessionVar _ -> Set.empty

    goBranch bound branch =
      case branchPayload branch of
        Nothing -> goSession bound (branchContinuation branch)
        Just (binder, payload) ->
          Set.union
            (goTy bound payload)
            (goSession
              (Set.insert (unName binder) bound)
              (branchContinuation branch))

freePropositionSubjects :: Set Text -> Proposition -> Set Text
freePropositionSubjects bound proposition =
  Set.difference
    (Set.fromList (map unName (propositionNames proposition)))
    bound

freeTermSubjects :: Set Text -> RefTerm -> Set Text
freeTermSubjects bound term =
  Set.difference
    (Set.fromList (map unName (termNames term)))
    bound

evalFail
  :: SurfaceEnvironment
  -> SurfaceState
  -> Located SurfaceExpression
  -> FailureTarget
  -> Located SurfaceExpression
  -> Either SurfaceCheckError [SurfacePath]
evalFail environment state located target resourceExpression = do
  resourceName <- namedExpression StructuralUse resourceExpression
  next <- if failureTargetClass target == "recognition"
    then failRecognition state located resourceName target
    else consumeFatal state located resourceName
  ensureTerminalState
    environment
    (locatedSpan located)
    (Just (Outcome "failure"))
    next
  Right
    [ SurfacePath
        (PathFailed (failureTargetClass target) "explicit")
        next
        Nothing
    ]

failRecognition
  :: SurfaceState
  -> Located a
  -> Name
  -> FailureTarget
  -> Either SurfaceCheckError SurfaceState
failRecognition state located pendingName target =
  case failureTargetArguments target of
    [reasonExpression] -> do
      reason <- namedExpression RecognitionProvenance reasonExpression
      reasonMeta <- lookupMeta reasonExpression (unName reason) state
      pendingMeta <- lookupMeta located (unName pendingName) state
      spec <- case bindingType pendingMeta of
        TyPendingRecv pending -> Right pending
        _ -> throw located RecognitionProvenance
          "recognition failure target is not PendingRecv"
      case bindingShape reasonMeta of
        RecognitionFailureShape failure -> do
          context <- mapRecognition located $
            failPendingRecognition
              pendingName
              failure
              (resourceContext (stateCore state))
          Right (applySessionContext (unName pendingName) context state)
        LegacyRecognitionFailureShape grammar frame
          | grammar == pendingGrammar spec && frame == pendingFrame spec ->
              consumeFatal state located pendingName
          | otherwise -> throw reasonExpression RecognitionProvenance
              "recognition failure belongs to a different frame"
        _ -> throw reasonExpression RecognitionProvenance
          "failure value lacks matching recognition provenance"
    _ -> throw located RecognitionProvenance
      "recognition failure requires exactly one reason value"

consumeFatal :: SurfaceState -> Located a -> Name -> Either SurfaceCheckError SurfaceState
consumeFatal state located name = do
  (_, context) <- mapCore (locatedSpan located) StructuralUse $
    consumeLinear name (resourceContext (stateCore state))
  Right (applySessionContext (unName name) context state)

evalClose
  :: SurfaceEnvironment
  -> SurfaceState
  -> Located SurfaceExpression
  -> Located SurfaceExpression
  -> Either SurfaceCheckError [SurfacePath]
evalClose environment state located target = do
  (endpoint, outcome) <- resolveCloseTarget state target
  step <- mapSession located $
    closeEndpoint (Name endpoint) outcome (resourceContext (stateCore state))
  let next = applySessionContext endpoint (stepContext step) state
  ensureTerminalState environment (locatedSpan located) (Just outcome) next
  Right [SurfacePath (PathClosed outcome) next Nothing]

resolveCloseTarget
  :: SurfaceState
  -> Located SurfaceExpression
  -> Either SurfaceCheckError (Text, Outcome)
resolveCloseTarget state target = case locatedValue target of
  VariableExpression name
    | name `elem` ["success", "failure", "cancelled"] -> do
        endpoint <- currentEndpoint target state
        Right (endpoint, Outcome name)
  VariableExpression name -> do
    meta <- lookupMeta target name state
    case bindingType meta of
      TyEndpoint session -> do
        headSession <- mapSession target (exposeSessionHead session)
        case headSession of
          End outcome -> Right (name, outcome)
          _ -> throw target SessionAction "endpoint is not at an end state"
      _ -> throw target SessionAction "close requires an endpoint or terminal outcome"
  _ -> throw target SessionAction "close target must be a name"

evalRelease
  :: SurfaceEnvironment
  -> SurfaceState
  -> Located SurfaceExpression
  -> Located SurfaceExpression
  -> Either SurfaceCheckError [SurfacePath]
evalRelease environment state located ownerExpression = do
  name <- namedExpression ReleaseCompetence ownerExpression
  meta <- lookupMeta ownerExpression (unName name) state
  when (bindingMode meta == Unrestricted) $
    throw ownerExpression ReleaseCompetence
      "release requires an owning affine or linear resource"
  -- Architecture release contracts predate source-level occurrence aliases.
  -- Compare both sides in the live alias-normal form so a recognized frame's
  -- stable occurrence identity does not invalidate its already-declared owner
  -- consumer while still selecting only an exact canonical owner type.
  let canonicalEnvironment = environment
        { surfaceReleaseTransitions =
            [ transition
                { releaseTransitionOwnerType =
                    rewriteTy state (releaseTransitionOwnerType transition)
                }
            | transition <- surfaceReleaseTransitions environment
            ]
        }
  transition <- case
      selectReleaseTransition canonicalEnvironment (rewriteTy state (bindingType meta)) of
    Left selectionError ->
      throw ownerExpression ReleaseCompetence (Text.pack (show selectionError))
    Right selected -> Right selected
  (_, next) <- moveVariable ownerExpression (unName name) state
  case releaseTransitionOutcome transition of
    ReleaseContinuesUnit -> Right [valuePath next RuntimeUnit]
    ReleaseTerminates outcome -> do
      ensureTerminalState environment (locatedSpan located) (Just outcome) next
      Right [SurfacePath (PathClosed outcome) next Nothing]
    ReleaseFails failureClass detail -> do
      ensureTerminalState environment
        (locatedSpan located)
        (Just (Outcome "failure"))
        next
      Right [SurfacePath (PathFailed failureClass detail) next Nothing]
    ReleaseBranchSensitive outcomes ->
      throw ownerExpression ReleaseCompetence
        ("branch-sensitive release escaped competence selection: "
          <> Text.pack (show outcomes))

evalAccept
  :: SurfaceEnvironment
  -> SurfaceState
  -> Located SurfaceExpression
  -> Located SurfaceExpression
  -> Located SurfaceType
  -> Either SurfaceCheckError [SurfacePath]
evalAccept environment state located valueExpression surfaceTarget = do
  valueName <- namedExpression TypeMismatch valueExpression
  (_, target, _) <- resolveSurfaceType environment state surfaceTarget
  result <- case checkValue
      (VVar valueName)
      (rewriteTy state target)
      (stateCore state) of
    Left errorValue -> Left (valueError located errorValue)
    Right checked -> Right checked
  let next = applyValueResult (locatedSpan located) (unName valueName) state result
      mode = maybe Unrestricted bindingMode $
        Map.lookup (unName valueName) (stateBindings state)
  Right
    [ valuePath next (RuntimeScalar (ScalarValue mode target PlainShape))
    ]

evalProve
  :: SurfaceEnvironment
  -> SurfaceState
  -> Located SurfaceExpression
  -> Located SurfaceProposition
  -> Either SurfaceCheckError [SurfacePath]
evalProve environment state located propositionSource = do
  proposition <- mapElaboration propositionSource $
    elaborateProposition (elaborationEnv environment state) propositionSource
  plan <- mapFocusing propositionSource $
    focusProposition
      (surfaceStaticContext environment)
      (stateCore state)
      proposition
  let requirements = focusPrerequisites plan ++ [focusGoal plan]
      unresolved = filter (not . dischargedRequirement) requirements
  if null unresolved
    then proofValue proposition requirements []
    else if any ((== FocusNeedsExplicitMechanism) . focusedMechanism) unresolved
      then throw located OpaqueProof
        "opaque claim cannot be introduced by generic prove"
      else if propositionMentionsUnchecked state proposition
        then throw located UncheckedArithmetic
          "unchecked machine arithmetic has no mathematical proof postcondition"
        else do
          solved <- mapM (solveRequirement state) unresolved
          if and solved
            then proofValue proposition requirements unresolved
            else throw located MissingEvidence
              "transparent proposition is not established by checked evidence/certificate"
  where
    proofValue proposition requirements decisionChecked =
      let next = foldl'
            (\current requirement -> recordSourceEvidence (locatedSpan located)
              (SourceProveEvidence requirement (requirement `elem` decisionChecked))
              current)
            state requirements
      in Right
        [ valuePath next (RuntimeScalar
            (ScalarValue Unrestricted (TyProof proposition) PlainShape))
        ]

evalFallback
  :: SurfaceEnvironment
  -> SurfaceState
  -> Located SurfaceExpression
  -> Located SurfaceExpression
  -> Fallback
  -> Either SurfaceCheckError [SurfacePath]
evalFallback environment state located base fallback = do
  case fallback of
    FailFallback _ -> validateFatalFallback environment state located base
    RejectFallback _ -> Right ()
  evalExpression environment state base

validateFatalFallback
  :: SurfaceEnvironment
  -> SurfaceState
  -> Located a
  -> Located SurfaceExpression
  -> Either SurfaceCheckError ()
validateFatalFallback environment state located base = do
  failureState <- case locatedValue base of
    ReceiveFrameExpression endpoint -> consumeEndpoint endpoint
    ReceiveExactExpression _ endpoint _ -> consumeEndpoint endpoint
    SendExpression _ endpoint -> consumeEndpoint endpoint
    SendExactExpression _ endpoint -> consumeEndpoint endpoint
    _ -> Right state
  ensureTerminalState
    environment
    (locatedSpan located)
    (Just (Outcome "failure"))
    failureState
  where
    consumeEndpoint expression = do
      endpoint <- endpointName expression
      (_, context) <- mapCore (locatedSpan located) StructuralUse $
        consumeLinear (Name endpoint) (resourceContext (stateCore state))
      Right (applySessionContext endpoint context state)

checkSelectedPayload
  :: SurfaceEnvironment
  -> SurfaceState
  -> Maybe MessageSpec
  -> [Located SurfaceExpression]
  -> Maybe (Located SurfaceExpression)
  -> Either SurfaceCheckError SurfaceState
checkSelectedPayload _ state Nothing [] _ = Right state
checkSelectedPayload environment state (Just message) [argument] explicitEvidence =
  case locatedValue argument of
    VariableExpression name -> do
      result <- case explicitEvidence of
        Just evidence | isRefined (messageType message) -> do
          evidenceName <- namedExpression MissingEvidence evidence
          mapValueResult argument $
            checkValueUsing
              evidenceName
              (VVar (Name name))
              (rewriteTy state (messageType message))
              (stateCore state)
        _ -> mapValueResult argument $
          checkValue
            (VVar (Name name))
            (rewriteTy state (messageType message))
            (stateCore state)
      Right (applyValueResult (locatedSpan argument) name state result)
    _ -> do
      scalar <- inferReadOnlyScalar environment state argument
      checkScalarAgainst state argument scalar (messageType message)
      Right state
checkSelectedPayload _ _ Nothing (_ : _) _ = Left SurfaceCheckError
  { surfaceErrorSpan = syntheticSpan
  , surfaceErrorClass = TypeMismatch
  , surfaceErrorDetail = "branch carries no payload"
  }
checkSelectedPayload _ _ (Just _) _ _ = Left SurfaceCheckError
  { surfaceErrorSpan = syntheticSpan
  , surfaceErrorClass = TypeMismatch
  , surfaceErrorDetail = "branch payload arity mismatch"
  }

checkConfiguredRequirement
  :: SurfaceEnvironment
  -> SurfaceState
  -> Located a
  -> Maybe Proposition
  -> Maybe (Located SurfaceExpression)
  -> Either SurfaceCheckError SurfaceState
checkConfiguredRequirement _ state _ Nothing _ = Right state
checkConfiguredRequirement environment state located (Just proposition) explicitEvidence = do
  use <- checkRequirement environment state located proposition explicitEvidence
  Right (recordSourceEvidence (locatedSpan located) use state)

checkRequirement
  :: SurfaceEnvironment
  -> SurfaceState
  -> Located a
  -> Proposition
  -> Maybe (Located SurfaceExpression)
  -> Either SurfaceCheckError SourceEvidenceUse
checkRequirement environment state located proposition explicitEvidence = do
  let required = rewriteProposition state proposition
  case exactEvidenceBinding required state of
    Just name -> Right (SourceRequirementEvidence required (Just name) Nothing)
    Nothing -> case explicitEvidence of
      Just expression -> do
        evidenceName <- namedExpression MissingEvidence expression
        meta <- lookupMeta expression (unName evidenceName) state
        case evidenceProposition (bindingType meta) of
          Just actual
            | normalizeProposition (rewriteProposition state actual)
                == normalizeProposition required ->
                    Right (SourceRequirementEvidence required (Just evidenceName) Nothing)
          _ -> throw expression MissingEvidence
              "explicit evidence proves a different proposition/context/subject"
      Nothing -> do
        plan <- mapFocusing located $
          focusProposition
            (surfaceStaticContext environment)
            (stateCore state)
            required
        if dischargedRequirement (focusGoal plan)
            && all dischargedRequirement (focusPrerequisites plan)
          then Right (SourceRequirementEvidence required Nothing (Just plan))
          else throw located MissingEvidence
            ("required proposition is not established: " <> Text.pack (show required))

-- | Identify the existing unrestricted binder whose proposition matches.
exactEvidenceBinding :: Proposition -> SurfaceState -> Maybe Name
exactEvidenceBinding proposition state =
  fmap fst $ find (matches . snd) $
    Map.toAscList $ unrestrictedBindings $ resourceContext $ stateCore state
  where
    required = normalizeProposition proposition
    matches ty = case evidenceProposition ty of
      Just actual ->
        normalizeProposition (rewriteProposition state actual) == required
      Nothing -> False

checkScalarAgainst
  :: SurfaceState
  -> Located a
  -> ScalarValue
  -> Ty
  -> Either SurfaceCheckError ()
checkScalarAgainst state located scalar expected =
  case compareTypes
      (rewriteTy state (scalarType scalar))
      (rewriteTy state expected) of
    DefinitionallyEqual -> Right ()
    RequiresPropositionalEquality ->
      throw located ExplicitTransport
        "dependent value requires explicit equality transport"
    IncompatibleTypes ->
      throw located TypeMismatch
        "value type is incompatible with protocol/target type"

messageOccurrenceTerm
  :: SurfaceEnvironment
  -> SurfaceState
  -> Located SurfaceExpression
  -> Either SurfaceCheckError (Maybe RefTerm)
messageOccurrenceTerm environment state expression =
  case locatedValue expression of
    VariableExpression name -> Right (Just (RefVar (Name name)))
    _ -> optionalRefTerm environment state expression

selectedOccurrenceTerm
  :: SurfaceEnvironment
  -> SurfaceState
  -> Maybe MessageSpec
  -> [Located SurfaceExpression]
  -> Either SurfaceCheckError (Maybe RefTerm)
selectedOccurrenceTerm environment state expected arguments =
  case (expected, arguments) of
    (Just _, [argument]) -> messageOccurrenceTerm environment state argument
    _ -> Right Nothing

instantiateSurfaceMessageStep
  :: Located a
  -> Maybe RefTerm
  -> SessionStep
  -> Either SurfaceCheckError SessionStep
instantiateSurfaceMessageStep located actual step =
  case instantiateMessageStep actual step of
    Left (MissingMessageInstantiation binder) ->
      throw located TypeMismatch
        ("dependent session continuation has no logical occurrence for message binder "
          <> unName binder)
    Left (UnsupportedMessageInstantiation binder replacement) ->
      throw located TypeMismatch
        ("dependent session continuation cannot represent message binder "
          <> unName binder <> " as " <> Text.pack (show replacement))
    other -> mapSession located other

moveOrReadValue
  :: SurfaceEnvironment
  -> SurfaceState
  -> Located SurfaceExpression
  -> Either SurfaceCheckError (ScalarValue, SurfaceState)
moveOrReadValue environment state expression = case locatedValue expression of
  VariableExpression name -> moveVariable expression name state
  _ -> do
    scalar <- inferReadOnlyScalar environment state expression
    Right (scalar, state)

joinExclusive :: SourceSpan -> [SurfacePath] -> Either SurfaceCheckError [SurfacePath]
joinExclusive _ [] = Right []
joinExclusive span' paths = do
  let continuing = filter ((== PathContinue) . pathControl) paths
      stopped = filter ((/= PathContinue) . pathControl) paths
  case continuing of
    [] -> Right stopped
    [single] -> Right (stopped ++ [single])
    _ -> do
      joined <- mapCore span' IncompatibleBranchResidue $
        joinContinuing $ map (resourceContext . stateCore . pathState) continuing
      state <- joinMetadata span' continuing joined
      Right (stopped ++ [continuePath state])

joinMetadata
  :: SourceSpan
  -> [SurfacePath]
  -> ResourceContext
  -> Either SurfaceCheckError SurfaceState
joinMetadata span' paths joined = do
  let states = map pathState paths
      firstState = head states
      surviving = Map.filterWithKey
        (bindingSurvives joined)
        (stateBindings firstState)
  mapM_ (ensureAgrees surviving) (tail states)
  Right firstState
    { stateCore = (stateCore firstState) { resourceContext = joined }
    , stateBindings = surviving
    , stateFresh = maximum (map stateFresh states)
    , stateFrame = maximum (map stateFrame states)
    , stateActiveEndpoint = commonActiveEndpoint states surviving
    , stateEvidenceBranchRoute = commonEvidenceRoute (map stateEvidenceBranchRoute states)
    , stateEvidenceEvents = unionEventHistories states
    , stateEvidenceNextOrdinal = maximum (map stateEvidenceNextOrdinal states)
    }
  where
    ensureAgrees surviving state = mapM_
      (\(name, meta) -> case Map.lookup name (stateBindings state) of
        Just other | other == meta -> Right ()
        _ -> Left SurfaceCheckError
          { surfaceErrorSpan = span'
          , surfaceErrorClass = IncompatibleBranchResidue
          , surfaceErrorDetail =
              "continuing branches disagree on metadata for " <> name
          })
      (Map.toList surviving)

bindingSurvives :: ResourceContext -> Text -> BindingMeta -> Bool
bindingSurvives context name meta = case bindingMode meta of
  Unrestricted -> Map.member (Name name) (unrestrictedBindings context)
  Affine -> Map.member (Name name) (affineBindings context)
  Linear -> Map.member (Name name) (linearBindings context)

commonActiveEndpoint :: [SurfaceState] -> Map.Map Text BindingMeta -> Maybe Text
commonActiveEndpoint states surviving = case map stateActiveEndpoint states of
  first : rest | all (== first) rest -> first
  _ -> case
    [ name
    | (name, meta) <- Map.toList surviving
    , isEndpointTy (bindingType meta)
    ] of
      [name] -> Just name
      _ -> Nothing

finalizePath
  :: SurfaceEnvironment
  -> SourceSpan
  -> SurfacePath
  -> Either SurfaceCheckError SurfacePath
finalizePath environment span' path = do
  case pathControl path of
    PathContinue -> ensureTerminalState environment span' Nothing (pathState path)
    PathReturn _ -> ensureTerminalState environment span' Nothing (pathState path)
    PathClosed outcome ->
      ensureTerminalState environment span' (Just outcome) (pathState path)
    PathFatal outcome ->
      ensureTerminalState environment span' (Just outcome) (pathState path)
    PathFailed _ _ ->
      ensureTerminalState environment span' (Just (Outcome "failure")) (pathState path)
  Right path

ensureTerminalState
  :: SurfaceEnvironment
  -> SourceSpan
  -> Maybe Outcome
  -> SurfaceState
  -> Either SurfaceCheckError ()
ensureTerminalState environment span' maybeOutcome state =
  let allowed = maybe Set.empty
        (\outcome -> Map.findWithDefault Set.empty outcome (surfaceTerminalAllowances environment))
        maybeOutcome
      context = resourceContext (stateCore state)
      reduced = context
        { linearBindings = Map.withoutKeys
            (linearBindings context)
            (Set.map Name allowed)
        }
  in case ensureComplete reduced of
      Right () -> Right ()
      Left errorValue -> Left SurfaceCheckError
        { surfaceErrorSpan = span'
        , surfaceErrorClass = LinearCompletion
        , surfaceErrorDetail = Text.pack (show errorValue)
        }

toCoreControl :: SurfacePath -> Control
toCoreControl path = case pathControl path of
  PathContinue -> Continue
  PathReturn ty -> Return ty
  PathClosed outcome -> Closed outcome
  PathFatal outcome -> Fatal outcome
  PathFailed failureClass detail -> Failed failureClass detail

mapBranchExhaustiveness
  :: Located a
  -> [Branch]
  -> [Text]
  -> Either SurfaceCheckError ()
mapBranchExhaustiveness located branches handlers =
  case checkBranchExhaustiveness branches handlers of
    Right () -> Right ()
    Left errorValue -> Left SurfaceCheckError
      { surfaceErrorSpan = locatedSpan located
      , surfaceErrorClass = BranchExhaustiveness
      , surfaceErrorDetail = Text.pack (show errorValue)
      }

dischargedRequirement :: FocusedRequirement -> Bool
dischargedRequirement requirement = case focusedMechanism requirement of
  FocusByDefinition -> True
  FocusByEvidence _ -> True
  _ -> False

solveRequirement :: SurfaceState -> FocusedRequirement -> Either SurfaceCheckError Bool
solveRequirement state requirement = case focusedMechanism requirement of
  FocusNeedsDecisionProcedure ->
    case proposeDecisionCertificate
      (stateCore state)
      []
      (focusedCanonical requirement) of
        Nothing -> Right False
        Just certificate -> case checkDecisionCertificate
            (stateCore state)
            []
            (focusedCanonical requirement)
            certificate of
          Right () -> Right True
          Left _ -> Right False
  _ -> Right False

propositionMentionsUnchecked :: SurfaceState -> Proposition -> Bool
propositionMentionsUnchecked state proposition = any tainted (propositionNames proposition)
  where
    tainted (Name name) = case Map.lookup name (stateBindings state) of
      Just meta -> bindingShape meta == UncheckedArithmeticShape
      Nothing -> False

propositionNames :: Proposition -> [Name]
propositionNames proposition = case proposition of
  Truth -> []
  Falsehood -> []
  Equal left right -> names left ++ names right
  NotEqual left right -> names left ++ names right
  LessThan left right -> names left ++ names right
  LessEqual left right -> names left ++ names right
  Member left right -> names left ++ names right
  Disjoint left right -> names left ++ names right
  Conjunction left right -> propositionNames left ++ propositionNames right
  Disjunction left right -> propositionNames left ++ propositionNames right
  Negation inner -> propositionNames inner
  Atom _ arguments -> concatMap names arguments
  where
    names = termNames

termNames :: RefTerm -> [Name]
termNames term = case term of
  RefVar name -> [name]
  RefField base _ _ -> termNames base
  RefLen value -> termNames value
  RefToNat value -> termNames value
  RefAdd left right -> termNames left ++ termNames right
  RefSub left right -> termNames left ++ termNames right
  RefScale _ value -> termNames value
  _ -> []

applyValueResult :: SourceSpan -> Text -> SurfaceState -> ValueResult -> SurfaceState
applyValueResult site source state result =
  let next = foldl'
        (\current evidence -> recordSourceEvidence site (SourceCoreValueEvidence evidence) current)
        (state { stateCore = valueResultState result })
        (valueResultEvidence result)
      coreName = Name source
      context = resourceContext (stateCore next)
      stillPresent =
        Map.member coreName (unrestrictedBindings context)
          || Map.member coreName (affineBindings context)
          || Map.member coreName (linearBindings context)
  in if stillPresent then next else consumeSurfaceName source next

serverSupportedTerm :: RefTerm
serverSupportedTerm = RefVar (Name "serverSupported")

helloVersionsTerm :: RefTerm
helloVersionsTerm = RefField (RefVar (Name "hello")) "versions" versionSetSort
