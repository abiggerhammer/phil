module Phil.Surface.GrammarV1.CheckedProposition
  ( grammarV1CheckedProposition
  , grammarV1CheckedCallableProposition
  ) where

import Phil.Core.Focusing
  ( FocusStep
  , FocusingError (..)
  , canonicalizeProposition
  )
import Phil.Core.SortCheck (SortError (..))
import Phil.Core.Static (StaticContext)
import Phil.Core.Syntax (Proposition, RefSort (..))
import Phil.Surface.Check.Types
  ( SurfaceState
  , stateCore
  )
import Phil.Surface.GrammarV1.BoundProposition
  ( grammarV1BoundProposition
  )
import Phil.Surface.GrammarV1.BoundRelation (grammarV1BoundRelationResult)
import Phil.Surface.GrammarV1.Parser
  ( GrammarV1Proposition (..)
  , GrammarV1RelationOperator (..)
  )
import Phil.Surface.Syntax (Located (..))

-- | Compose the complete already-supported binding-aware Grammar-v1
-- proposition tree with Core's established focusing authority. Structural
-- source non-competence remains Nothing. Once a Core proposition exists, claim
-- existence/arity/sorts, transparent expansion, UInt-to-Nat focusing,
-- proposition sort checking, recursive-claim rejection, and normalization are
-- owned exactly once by canonicalizeProposition over the supplied StaticContext
-- and the live Core CheckState. This bridge adds no leaf-local retry, claim
-- table, coercion, proof, evidence, assumption, or fallback interpretation.
grammarV1CheckedProposition
  :: StaticContext
  -> SurfaceState
  -> GrammarV1Proposition
  -> Maybe (Either FocusingError (Proposition, [FocusStep]))
grammarV1CheckedProposition staticContext state source = do
  proposition <- grammarV1BoundProposition state source
  pure (focusBoundProposition staticContext state proposition)

-- | The semantic callable clause diagnostic route. Preserve the actual Core
-- sort mismatch for a whole-clause Nat/UInt equality, in source operand order.
-- The old Maybe bridge remains unchanged for proof types, refinements and
-- other consumers. In particular do not promote a nested failure (which
-- could mask another unsupported leaf), or other relation failures, to this
-- diagnosis. Success uses the same relation and final focusing authorities.
grammarV1CheckedCallableProposition
  :: StaticContext
  -> SurfaceState
  -> GrammarV1Proposition
  -> Maybe (Either FocusingError (Proposition, [FocusStep]))
grammarV1CheckedCallableProposition staticContext state source = case source of
  GrammarV1RelationProposition _ (Located _ GrammarV1EqualRelation) _ -> do
    bound <- grammarV1BoundRelationResult state source
    case bound of
      Right proposition -> Just (focusBoundProposition staticContext state proposition)
      Left err@(FocusSortError (EqualitySortMismatch SortNat (SortUInt _))) ->
        Just (Left err)
      Left err@(FocusSortError (EqualitySortMismatch (SortUInt _) SortNat)) ->
        Just (Left err)
      Left _ -> Nothing
  _ -> grammarV1CheckedProposition staticContext state source

focusBoundProposition
  :: StaticContext
  -> SurfaceState
  -> Proposition
  -> Either FocusingError (Proposition, [FocusStep])
focusBoundProposition staticContext state =
  canonicalizeProposition staticContext (stateCore state)
