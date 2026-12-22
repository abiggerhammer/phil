{-# LANGUAGE OverloadedStrings #-}

module Phil.Surface.GrammarV1.CheckedRecordProjection
  ( CheckedRecordProjection
  , checkSelectedRecordProjection
  , projectionStatic
  , projectionWitness
  , projectionComponent
  , projectionReturnType
  ) where

import Control.Monad (unless)
import qualified Data.ByteString as Bytes
import qualified Data.Map.Strict as Map
import Data.Text (Text)
import qualified Data.Text.Encoding as Text
import Phil.Core.DataDestruction (OwnedField (..))
import Phil.Core.Static (StaticContext, identityDeclarationKey)
import Phil.Core.Syntax (Mode (..), Name (..), Ty (..))
import Phil.Surface.GrammarV1.BinderScope (grammarV1ResolvedBinderCoreName)
import qualified Phil.Surface.GrammarV1.Parser as G
import Phil.Surface.GrammarV1.RecordSourceIdentity
import Phil.Surface.GrammarV1.SourceRecordFieldDisposition
import Phil.Surface.Syntax

data CheckedRecordProjection = CheckedRecordProjection
  StaticContext Text (Bytes.ByteString, Bytes.ByteString)
  ConditionallyCheckedRecord (Located Component) Ty

projectionStatic :: CheckedRecordProjection -> StaticContext
projectionStatic (CheckedRecordProjection static _ _ _ _ _) = static

projectionWitness :: CheckedRecordProjection -> ConditionallyCheckedRecord
projectionWitness (CheckedRecordProjection _ _ _ witness _ _) = witness

projectionComponent :: CheckedRecordProjection -> Located Component
projectionComponent (CheckedRecordProjection _ _ _ _ component _) = component

projectionReturnType :: CheckedRecordProjection -> Ty
projectionReturnType (CheckedRecordProjection _ _ _ _ _ ty) = ty

checkSelectedRecordProjection
  :: StaticContext
  -> Text
  -> (Bytes.ByteString, Bytes.ByteString)
  -> (Bytes.ByteString, Bytes.ByteString)
  -> Either RecordSourceError CheckedRecordProjection
checkSelectedRecordProjection static path selected actual@(sourceBytes, _) = do
  witness <- checkSelectedRecordSource static path selected actual
  source <- either (const (Left MalformedRecordSourceEncoding)) Right (Text.decodeUtf8' sourceBytes)
  parsed <- either (Left . MalformedRecordSource) Right (G.parseGrammarV1StructuralSource path source)
  let key = identityDeclarationKey (checkedFunctionIdentity witness)
  trace <- maybe (Left RecordSourceOutsideFragment)
    (either (Left . RecordSourceDispositionRejected) Right)
    (grammarV1CheckedSourceRecordDisposition static key parsed)
  let fieldPlan =
        [ (OwnedField (Name (recordTransferLabel field)) (recordTransferMode field)
            (recordTransferType field), grammarV1ResolvedBinderCoreName <$> recordTransferDestination field)
        | field <- recordDispositionFields trace
        ]
      owner = checkedOwner witness
      returned = checkedReturnedBinder witness
      resultType = recordDispositionReturnedType trace
  unless (fieldPlan == checkedRecordFieldPlan witness
      && owner == recordDispositionOwner trace
      && returned == recordDispositionReturnedBinder trace
      && recordDispositionStructuralMode trace == Linear) $
    Left RecordSourceOutsideFragment
  fn <- case G.grammarV1TopLevelDecls parsed of
    [_, Located _ top]
      | Located spanValue (G.GrammarV1FunctionDeclaration function) <- G.grammarV1Declaration top ->
          Right (Located spanValue function)
    _ -> Left RecordSourceOutsideFragment
  let targets = Map.fromList [(unName label, name) | (OwnedField label _ _, Just name) <- fieldPlan]
  component <- projectComponent targets (grammarV1ResolvedBinderCoreName owner)
    (grammarV1ResolvedBinderCoreName returned) fn
  Right (CheckedRecordProjection static path selected witness component resultType)

projectComponent
  :: Map.Map Text Name -> Name -> Name -> Located G.GrammarV1FunctionDecl
  -> Either RecordSourceError (Located Component)
projectComponent targets owner returned (Located fnSpan fn) =
  case G.grammarV1BlockStatements (locatedValue body) of
    [ Located letSpan (G.GrammarV1LetStatement
        (Located patternSpan (G.GrammarV1RecordPattern (Located constructorSpan qualified) fields)) rhs)
      , Located returnSpan (G.GrammarV1ReturnStatement result)
      ] -> do
        recordName <- case G.grammarV1QualifiedNameParts qualified of
          [name] -> Right name
          _ -> Left RecordSourceOutsideFragment
        mapped <- traverse projectField fields
        let constructor = Located constructorSpan recordName
            lhs = Located patternSpan (RecordPattern constructor mapped)
            binding = Located letSpan (LetStatement lhs (variable rhs owner))
            returning = Located returnSpan (ReturnStatement (variable result returned))
        unless (length mapped == Map.size targets) (Left RecordSourceOutsideFragment)
        Right (Located fnSpan (Component functionName [] Nothing
          (Located (locatedSpan body) (Block [binding, returning]))))
    _ -> Left RecordSourceOutsideFragment
  where
    body = G.grammarV1FunctionBody fn
    functionName = locatedValue (G.grammarV1FunctionName fn)
    variable original (Name name) = Located (locatedSpan original) (VariableExpression name)
    projectField (Located _ field) = do
      let label = G.grammarV1FieldPatternName field
      destinationSpan <- case G.grammarV1FieldPatternValue field of
        Nothing -> Right (locatedSpan label)
        Just (Located _ (G.GrammarV1IdentifierPattern alias)) -> Right (locatedSpan alias)
        _ -> Left RecordSourceOutsideFragment
      Name destination <- maybe (Left RecordSourceOutsideFragment) Right
        (Map.lookup (locatedValue label) targets)
      Right (label, Located destinationSpan destination)
