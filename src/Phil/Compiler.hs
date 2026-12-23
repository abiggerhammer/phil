{-# LANGUAGE OverloadedStrings #-}

module Phil.Compiler
  ( RunnableCompileError (..)
  , SourceProjectionError (..)
  , ClosedUIntError (..)
  , ClosedUIntRefusal (..)
  , ClosedUIntOperator (..)
  , UIntExtent (..)
  , RunnableResult (..)
  , RunnableProgram (..)
  , CompilerTarget (..)
  , supportedCompilerTargets
  , compilerTargetName
  , parseCompilerTarget
  , compilerTargetLLVMProfile
  , compileRunnable
  , compileRunnableForTarget
  , compileRunnableUnit
  , verifyRunnableSourceProjection
  , renderRunnableCompileError
  , N1BChecked
  , N1BRaw (..)
  , n1bRaw
  , n1bLLVMText
  , compileN1BForTarget
  , verifyN1BRaw
  ) where

import Control.Monad (foldM, forM_, unless, when)
import qualified Data.ByteString as ByteString
import Data.Char (ord)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as Text
import qualified Data.Text.Encoding as TextEncoding
import Numeric (showHex)
import Phil.Assurance
import qualified Phil.Core.Checker as Core
import qualified Phil.Core.SortCheck as Core
import qualified Phil.Core.UIntArithmetic as UInt
import Phil.Core.Scalar
  ( ScalarLiteral (..)
  , ScalarType (..)
  , renderScalarType
  , scalarLiteralInRange
  , scalarLiteralType
  )
import Phil.Core.Static (emptyStaticContext)
import Phil.Core.Syntax (ObligationId (..), RefTerm (RefUInt), Ty (TyUInt, TyUnit))
import Phil.LLVM
  ( LLVMArtifact (llvmArtifactText)
  , LLVMTargetProfile (..)
  , LLVMVerificationContext (..)
  , LLVMVerificationError
  , lowerSystemsConservative
  , phase0LLVMTarget
  , verifyLLVMEmission
  )
import Phil.Surface.Check
  ( SurfaceCheckError
  , SurfaceEnvironment (..)
  , checkSurfaceComponent
  , emptySurfaceEnvironment
  )
import qualified Phil.Surface.GrammarV1.Lexer as G
import qualified Phil.Surface.GrammarV1.Parser as G
import qualified Phil.Surface.GrammarV1.RuntimeScalar as G
import Phil.Surface.Parser (ParseDiagnostic, parseSurfaceFile)
import Phil.Surface.Syntax
  ( Block (..)
  , Component (..)
  , Located (..)
  , Pattern (..)
  , SourcePoint (..)
  , SourceSpan (..)
  , Statement (..)
  , SurfaceExpression (..)
  , SurfaceFile (..)
  , SurfaceType (..)
  )
import Phil.Systems
  ( BlockId (..)
  , CompilationProfile (CertifiedRelease)
  , LoweringLedger (..)
  , ScalarDataflowError
  , StageContract (..)
  , SystemsArtifact (..)
  , SystemsBlock (..)
  , SystemsFunction (..)
  , SystemsOp (OpScalarLiteral)
  , SystemsProgram (..)
  , SystemsTerminator (TermEnd, TermReturnScalar)
  , SystemsValue (..)
  , SystemsValueRole (TypedScalar)
  , SystemsVerificationContext (..)
  , SystemsVerificationError
  , ValueId (..)
  , deriveLoweringLedgerRoot
  , systemsArtifactDigest
  , systemsProgramDigest
  , verifyScalarDataflow
  , verifySystemsArtifact
  )

data RunnableCompileError
  = RunnableParseError ParseDiagnostic
  | RunnableClosedUIntError ClosedUIntError
  | RunnableSurfaceCheckError SurfaceCheckError
  | RunnableFragmentError Text
  | RunnableSystemsVerificationError SystemsVerificationError
  | RunnableScalarDataflowError ScalarDataflowError
  | RunnableSourceProjectionError SourceProjectionError
  | RunnableLLVMVerificationError LLVMVerificationError
  deriving (Eq, Show)

data ClosedUIntError
  = ClosedUIntLexical Text
  | ClosedUIntParse Text
  | ClosedUIntShape Text
  | ClosedUIntOccurrence Text SourceSpan
  | ClosedUIntDuplicate Text
  | ClosedUIntUnbound Text Text
  | ClosedUIntLiteral Text UIntExtent Text ClosedUIntRefusal
  | ClosedUIntOperation Text UIntExtent UIntExtent ClosedUIntOperator Integer Integer Integer ClosedUIntRefusal
  | ClosedUIntIncomplete Text
  deriving (Eq, Show)

-- Structured finite-boundary refusals; diagnostic detail is not the tag
-- and cannot substitute for first-occurrence or ordered-operand evidence.
data ClosedUIntRefusal
  = ClosedUIntLiteralOutOfRange Int Integer
  | ClosedUIntLiteralMalformed
  | ClosedUIntResultOutOfRange Int Integer
  | ClosedUIntAuthorityRefusal Text
  | ClosedUIntProofRequired
  deriving (Eq, Show)

data ClosedUIntOperator = ClosedUIntAdd | ClosedUIntSubtract | ClosedUIntMultiply
  deriving (Eq, Show)

data SourceProjectionError
  = SourceProjectionStageMismatch Text Text
  | SourceProjectionClosedUIntMismatch
  | SourceProjectionFunctionSetMismatch [Text]
  | SourceProjectionBlockSetMismatch [BlockId]
  | SourceProjectionNamedLiteralMismatch ValueId ScalarLiteral (Maybe ScalarLiteral)
  | SourceProjectionUnexpectedLiteralDefinition ValueId ScalarLiteral
  | SourceProjectionScalarValueSetMismatch [ValueId] [ValueId]
  | SourceProjectionScalarTypeMismatch ValueId ScalarType (Maybe ScalarType)
  | SourceProjectionReturnTargetMismatch ValueId SystemsTerminator
  | SourceProjectionReturnLiteralMismatch ScalarLiteral SystemsTerminator
  | SourceProjectionUnitTerminatorMismatch SystemsTerminator
  | SourceProjectionUnsupportedSource Text
  deriving (Eq, Show)

data RunnableResult
  = RunnableUnit
  | RunnableScalar ScalarType
  deriving (Eq, Show)

data RunnableProgram = RunnableProgram
  { runnableSourceDigest :: Digest
  , runnableResult :: RunnableResult
  , runnableSystemsArtifact :: SystemsArtifact
  , runnableLLVMArtifact :: LLVMArtifact
  }
  deriving (Eq, Show)

-- | Public host-target identity for the ordinary conservative compiler path.
--
-- This is deliberately separate from the Steve/runtime-choice target profile:
-- ordinary runnable lowering does not acquire the provider ABI merely because
-- it is emitted for the same host architecture.
data CompilerTarget
  = CompilerTargetX86_64UnknownLinuxGNU
  | CompilerTargetAArch64AppleDarwin
  deriving (Bounded, Enum, Eq, Ord, Show)

supportedCompilerTargets :: [CompilerTarget]
supportedCompilerTargets = [minBound .. maxBound]

compilerTargetName :: CompilerTarget -> Text
compilerTargetName target = case target of
  CompilerTargetX86_64UnknownLinuxGNU -> "x86_64-unknown-linux-gnu"
  CompilerTargetAArch64AppleDarwin -> "aarch64-apple-darwin"

parseCompilerTarget :: Text -> Maybe CompilerTarget
parseCompilerTarget targetName = case targetName of
  "x86_64-unknown-linux-gnu" -> Just CompilerTargetX86_64UnknownLinuxGNU
  "aarch64-apple-darwin" -> Just CompilerTargetAArch64AppleDarwin
  _ -> Nothing

compilerTargetLLVMProfile :: CompilerTarget -> LLVMTargetProfile
compilerTargetLLVMProfile target = case target of
  CompilerTargetX86_64UnknownLinuxGNU -> phase0LLVMTarget
  CompilerTargetAArch64AppleDarwin -> phase0LLVMTarget
    { llvmTargetTripleName = "aarch64-apple-darwin"
    , llvmTargetDataLayout = "e-m:o-i64:64-i128:128-n32:64-S128"
    }

-- The experimental B1 lane has its own stage-local identities and typed
-- operation graph. Neither existing SystemsArtifact nor LLVMArtifact can
-- carry this graph, so prior A and v3 entry points remain disjoint.
newtype N1BRegister = N1BRegister Int
  deriving (Eq, Show)

data N1BOperation
  = N1BConstant N1BRegister UIntExtent Integer
  | N1BAdd N1BRegister UIntExtent N1BRegister N1BRegister
  | N1BSubtract N1BRegister UIntExtent N1BRegister N1BRegister
  | N1BMultiply N1BRegister UIntExtent N1BRegister N1BRegister
  deriving (Eq, Show)

data N1BBinding = N1BBinding Text UIntExtent UIntExtent N1BRegister (Maybe Text)
  deriving (Eq, Show)

data N1BUse = N1BUse Text UIntExtent Text N1BRegister
  deriving (Eq, Show)

data N1BProgram = N1BProgram [N1BOperation] [N1BBinding] [N1BUse] UIntExtent N1BRegister
  deriving (Eq, Show)

-- Retain the source occurrence and literal value on distinct graph nodes.
data N1BLLVMInstruction
  = N1BLLVMConstant Text Integer
  | N1BLLVMBinary Text ClosedUIntOperator Text Text
  deriving (Eq, Show)

data N1BLLVMModule = N1BLLVMModule CompilerTarget [N1BLLVMInstruction] Text
  deriving (Eq, Show)

data N1BRaw = N1BRaw Text N1BProgram N1BLLVMModule Text [Digest]
  deriving (Eq, Show)

newtype N1BChecked = N1BChecked N1BRaw
  deriving (Eq, Show)

n1bLLVMText :: N1BChecked -> Text
n1bLLVMText (N1BChecked (N1BRaw _ _ _ llvm _)) = llvm

n1bRaw :: N1BChecked -> N1BRaw
n1bRaw (N1BChecked raw) = raw

compileN1BForTarget :: CompilerTarget -> Text -> Text -> Either RunnableCompileError N1BChecked
compileN1BForTarget target file source = do
  let digest = digestText source
  graph <- admitClosedUInt file source >>= n1bProduce digest
  let llvm = n1bLower target graph
      output = n1bEmit llvm
      raw = N1BRaw "surface-to-llvm/closed-u32-ssa/v1" graph llvm output
        [ digestText ("phil/n1b/v1/source:" <> source)
        , digestText ("phil/n1b/v1/graph:" <> shown graph)
        , digestText ("phil/n1b/v1/module:" <> shown llvm)
        , digestText ("phil/n1b/v1/text:" <> output)
        ]
  verifyN1BRaw target file source raw

verifyN1BRaw :: CompilerTarget -> Text -> Text -> N1BRaw -> Either RunnableCompileError N1BChecked
verifyN1BRaw target file source supplied = do
  graph@(N1BProgram instructions _ _ _ result) <- inspectClosedUInt file source >>= n1bReconstruct (digestText source)
  let register (N1BRegister i) = Text.concat ["%","n1b",shown i]
      row node = case node of
        N1BConstant r _ value -> N1BLLVMConstant (register r) value
        N1BAdd r _ a b -> N1BLLVMBinary (register r) ClosedUIntAdd (register a) (register b)
        N1BSubtract r _ a b -> N1BLLVMBinary (register r) ClosedUIntSubtract (register a) (register b)
        N1BMultiply r _ a b -> N1BLLVMBinary (register r) ClosedUIntMultiply (register a) (register b)
      expectedRow item = case item of
        N1BLLVMConstant r value -> Text.concat ["  ",r," = add i32 0, ",shown value]
        N1BLLVMBinary r operator l q ->
          let word = case operator of
                ClosedUIntAdd -> "add"
                ClosedUIntSubtract -> "sub"
                ClosedUIntMultiply -> "mul"
          in Text.concat ["  ",r," = ",word," i32 ",l,", ",q]
      rows = map row instructions
      returned = register result
      expectedModule = N1BLLVMModule target rows returned
      profile = compilerTargetLLVMProfile target
      output = Text.intercalate "\n"
        (["target datalayout = \"" <> llvmTargetDataLayout profile <> "\""
         ,"target triple = \"" <> llvmTargetTripleName profile <> "\""
         ,"define i32 @main() {","entry:"]
          ++ map expectedRow rows ++ ["  ret i32 " <> returned,"}",""])
      expected = N1BRaw "surface-to-llvm/closed-u32-ssa/v1" graph expectedModule output
        (map (digestText . uncurry (<>))
          [("phil/n1b/v1/source:",source),("phil/n1b/v1/graph:",shown graph)
          ,("phil/n1b/v1/module:",shown expectedModule),("phil/n1b/v1/text:",output)])
  unless (expected == supplied) (uintShape "closed U32 SSA evidence differs from exact original source")
  pure (N1BChecked supplied)

n1bProduce :: Digest -> UIntPlan -> Either RunnableCompileError N1BProgram
n1bProduce digest (UIntPlan _ lets retExtent result) = do
  (bindings,siteRows,state) <- foldM bind (Map.empty,[],(0,[],[],False)) (zip [0..] lets)
  (returned,_,_,(_,final,reverseUses,sawBinary)) <- expression bindings (uintExprId (length lets)) result state
  unless sawBinary (uintShape "closed U32 SSA requires at least one binary operator")
  requireUIntCompletion
  pure (N1BProgram (reverse final) (reverse siteRows) (reverse reverseUses) retExtent returned)
  where
    bind (bindings,siteRows,state) (i,UIntLet stmt nameSite name rhs) = do
      when (Map.member name bindings) (uintError (ClosedUIntDuplicate name))
      (resultId,value,direct,next) <- expression bindings (uintExprId i) rhs state
      pure (Map.insert name (resultId,value) bindings,
        N1BBinding name stmt nameSite resultId direct:siteRows,next)
    expression bindings identity (UIntExpr location node) (i,ops,uses,flag) = case node of
      UIntNumber digits -> do
        value <- uintLiteral identity location digits
        let r = N1BRegister i
        pure (r,value,Nothing,(i+1,N1BConstant r location value:ops,uses,flag))
      UIntName name -> case Map.lookup name bindings of
        Nothing -> uintError (ClosedUIntUnbound identity name)
        Just (r,value) -> pure (r,value,Just name,(i,ops,N1BUse identity location name r:uses,flag))
      UIntGroup inner -> expression bindings (identity <> "G") inner (i,ops,uses,flag)
      UIntBin operator _ spelling left right -> do
        (l,lval,_,afterLeft) <- expression bindings (identity <> "L") left (i,ops,uses,flag)
        (r,rval,_,(n,afterRight,finalUses,_)) <- expression bindings (identity <> "R") right afterLeft
        let out = N1BRegister n
            sourceKey = "n1b:" <> unDigest digest
            site = UInt.PlainUIntArithmeticSite
              (ObligationId (sourceKey <> ":" <> identity))
              ("component.main/" <> identity <> "/" <> extentText spelling)
              (sourceKey <> ":component.main")
              ("before-ssa-projection:" <> identity)
            op = case operator of
              UInt.UIntAdd -> N1BAdd
              UInt.UIntSubtract -> N1BSubtract
              UInt.UIntMultiply -> N1BMultiply
        value <- checkUIntMath identity location spelling operator lval rval site
        pure (out,value,Nothing,(n+1,op out spelling l r:afterRight,finalUses,True))

n1bReconstruct :: Digest -> UIntPlan -> Either RunnableCompileError N1BProgram
n1bReconstruct digest (UIntPlan _ bindings returnStatement terminal) = do
  (operations,result,binderRows,useRows) <- statements 0 0 [] bindings
  unless (any binary operations) (uintShape "closed U32 SSA requires at least one binary operator")
  requireUIntCompletion
  pure (N1BProgram operations binderRows useRows returnStatement result)
  where
    statements :: Int -> Int -> [(Text,(N1BRegister,Integer))] -> [UIntLet]
      -> Either RunnableCompileError ([N1BOperation],N1BRegister,[N1BBinding],[N1BUse])
    binary (N1BConstant _ _ _) = False
    binary _ = True
    statements n next env remaining = case remaining of
      [] -> do
        (result,_,_,ops,uses,_) <- walk next env (Text.concat ["s",shown n,":r"]) terminal
        pure (ops,result,[],uses)
      UIntLet statement binder name rhs : more -> do
        when (any ((== name) . fst) env) (uintError (ClosedUIntDuplicate name))
        (ref,value,alias,ops,uses,after) <- walk next env (Text.concat ["s",shown n,":r"]) rhs
        (rest,result,binderRows,useRows) <- statements (n+1) after ((name,(ref,value)):env) more
        pure (ops ++ rest,result,N1BBinding name statement binder ref alias:binderRows,uses ++ useRows)
    walk next env identity (UIntExpr occurrence node) = case node of
      UIntNumber spelling -> do
        value <- uintLiteral identity occurrence spelling
        let ref = N1BRegister next
        pure (ref,value,Nothing,[N1BConstant ref occurrence value],[],next+1)
      UIntName name -> case lookup name env of
        Nothing -> uintError (ClosedUIntUnbound identity name)
        Just (ref,value) -> pure (ref,value,Just name,[],[N1BUse identity occurrence name ref],next)
      UIntGroup child -> walk next env (Text.snoc identity 'G') child
      UIntBin operator _ spanOfOperator lhs rhs -> do
        (leftId,left,_,leftOps,leftUses,afterLeft) <- walk next env (Text.snoc identity 'L') lhs
        (rightId,right,_,rightOps,rightUses,afterRight) <- walk afterLeft env (Text.snoc identity 'R') rhs
        let out = N1BRegister afterRight
            scope = Text.concat ["n1b:",unDigest digest]
            site = UInt.PlainUIntArithmeticSite
              { UInt.plainUIntArithmeticObligationId = ObligationId (Text.intercalate ":" [scope,identity])
              , UInt.plainUIntArithmeticOrigin = Text.intercalate "/" ["component.main",identity,extentText spanOfOperator]
              , UInt.plainUIntArithmeticScope = Text.intercalate ":" [scope,"component.main"]
              , UInt.plainUIntArithmeticRequiredPoint = Text.append "before-ssa-projection:" identity
              }
            op = case operator of
              UInt.UIntAdd -> N1BAdd out spanOfOperator leftId rightId
              UInt.UIntSubtract -> N1BSubtract out spanOfOperator leftId rightId
              UInt.UIntMultiply -> N1BMultiply out spanOfOperator leftId rightId
        value <- checkUIntMath identity occurrence spanOfOperator operator left right site
        pure (out,value,Nothing,leftOps ++ rightOps ++ [op],leftUses ++ rightUses,afterRight+1)

n1bLower :: CompilerTarget -> N1BProgram -> N1BLLVMModule
n1bLower target (N1BProgram operations _ _ _ returned) =
  N1BLLVMModule target (map lower operations) (ref returned)
  where
    ref (N1BRegister n) = "%n1b" <> shown n
    lower node = case node of
      N1BConstant r _ value -> N1BLLVMConstant (ref r) value
      N1BAdd r _ l q -> b ClosedUIntAdd r l q
      N1BSubtract r _ l q -> b ClosedUIntSubtract r l q
      N1BMultiply r _ l q -> b ClosedUIntMultiply r l q
    b operator r l q = N1BLLVMBinary (ref r) operator (ref l) (ref q)

n1bEmit :: N1BLLVMModule -> Text
n1bEmit (N1BLLVMModule target operations result) =
  let profile = compilerTargetLLVMProfile target
  in Text.unlines
       (["target datalayout = \"" <> llvmTargetDataLayout profile <> "\""
        ,"target triple = \"" <> llvmTargetTripleName profile <> "\""
        ,"define i32 @main() {","entry:"]
        ++ map emit operations ++ ["  ret i32 " <> result,"}"])
  where
    emit item = case item of
      N1BLLVMConstant r value -> "  " <> r <> " = add i32 0, " <> shown value
      N1BLLVMBinary r operator lhs rhs ->
        "  " <> r <> " = " <> mnemonic operator <> " i32 " <> lhs <> ", " <> rhs
    mnemonic ClosedUIntAdd = "add"
    mnemonic ClosedUIntSubtract = "sub"
    mnemonic ClosedUIntMultiply = "mul"

data LoweredBody = LoweredBody
  { loweredValues :: Map.Map ValueId SystemsValue
  , loweredOperations :: [SystemsOp]
  , loweredTerminator :: SystemsTerminator
  , loweredTraceRelation :: [Text]
  }

data ScalarLowerState = ScalarLowerState
  { scalarBindings :: Map.Map Text ValueId
  , scalarValues :: Map.Map ValueId SystemsValue
  , scalarOperations :: [SystemsOp]
  , scalarSyntheticIndex :: Int
  }

data ExpectedScalarReturn
  = ExpectedReturnValue ValueId
  | ExpectedReturnLiteral ScalarLiteral
  deriving (Eq, Show)

data ExpectedScalarProjection = ExpectedScalarProjection
  { expectedNamedLiterals :: Map.Map ValueId ScalarLiteral
  , expectedScalarReturn :: ExpectedScalarReturn
  }
  deriving (Eq, Show)

compileRunnable :: Text -> Text -> Either RunnableCompileError RunnableProgram
compileRunnable = compileRunnableForTarget CompilerTargetX86_64UnknownLinuxGNU

compileRunnableForTarget
  :: CompilerTarget
  -> Text
  -> Text
  -> Either RunnableCompileError RunnableProgram
compileRunnableForTarget target sourceName source = do
  route <- selectRunnableRoute sourceName source
  let sourceDigest = digestText source
  (result, systemsArtifact, systemsContext) <- case route of
    LegacyRoute -> do
      (component, runnableResult') <- checkedLegacy sourceName source
      (artifact, context) <- buildRunnableSystems sourceDigest runnableResult' component
      Right (runnableResult', artifact, context)
    ClosedUIntRoute -> do
      plan <- admitClosedUInt sourceName source
      body <- lowerClosedUInt sourceDigest plan
      let (artifact, context) = assembleRunnableSystems ClosedUIntRoute sourceDigest body
      Right (RunnableScalar (ScalarUInt 32), artifact, context)
  requireRunnableStage route systemsArtifact
  mapLeft RunnableSystemsVerificationError $
    verifySystemsArtifact systemsContext systemsArtifact
  verifyRunnableSourceProjection sourceName source systemsArtifact
  let targetProfile = compilerTargetLLVMProfile target
      llvmArtifact = lowerSystemsConservative targetProfile systemsArtifact
      llvmContext = runnableLLVMContext systemsContext targetProfile
  verifyConcreteRunnableLLVMNames (llvmArtifactText llvmArtifact)
  mapLeft RunnableLLVMVerificationError $
    verifyLLVMEmission llvmContext systemsArtifact llvmArtifact
  Right RunnableProgram
    { runnableSourceDigest = sourceDigest
    , runnableResult = result
    , runnableSystemsArtifact = systemsArtifact
    , runnableLLVMArtifact = llvmArtifact
    }

compileRunnableUnit :: Text -> Text -> Either RunnableCompileError RunnableProgram
compileRunnableUnit sourceName source = do
  runnable <- compileRunnable sourceName source
  case runnableResult runnable of
    RunnableUnit -> Right runnable
    RunnableScalar _ ->
      Left (RunnableFragmentError "Unit-only compiler entry point received a scalar program")

verifyRunnableSourceProjection
  :: Text
  -> Text
  -> SystemsArtifact
  -> Either RunnableCompileError ()
verifyRunnableSourceProjection sourceName source systemsArtifact = do
  route <- selectRunnableRoute sourceName source
  requireRunnableStage route systemsArtifact
  case route of
    LegacyRoute -> do
      (component, result) <- checkedLegacy sourceName source
      mapLeft RunnableScalarDataflowError (verifyScalarDataflow systemsArtifact)
      mapLeft RunnableSourceProjectionError (verifySourceProjection result component systemsArtifact)
    ClosedUIntRoute -> do
      plan <- inspectClosedUInt sourceName source
      let sourceDigest = digestText source
      expectation <- reconstructClosedUInt sourceDigest plan
      context <- checkClosedUIntArtifact sourceDigest expectation systemsArtifact
      mapLeft RunnableSystemsVerificationError (verifySystemsArtifact context systemsArtifact)
      mapLeft RunnableScalarDataflowError (verifyScalarDataflow systemsArtifact)

checkedLegacy :: Text -> Text -> Either RunnableCompileError (Located Component, RunnableResult)
checkedLegacy sourceName source = do
  surfaceFile <- mapLeft RunnableParseError (parseSurfaceFile sourceName source)
  component <- requireSingleComponent surfaceFile
  result <- requireRunnableHeader component
  _ <- mapLeft RunnableSurfaceCheckError $
    checkSurfaceComponent (runnableSurfaceEnvironment result) component
  Right (component, result)

data RunnableRoute = LegacyRoute | ClosedUIntRoute
  deriving (Eq, Show)

runnableStage :: RunnableRoute -> Text
runnableStage LegacyRoute = "surface-to-systems/runnable-main/v3"
runnableStage ClosedUIntRoute = "surface-to-systems/runnable-main/closed-u32-arithmetic/v1"

requireRunnableStage :: RunnableRoute -> SystemsArtifact -> Either RunnableCompileError ()
requireRunnableStage route artifact =
  let expected = runnableStage route
      actual = stageContractId (systemsArtifactStageContract artifact)
  in unless (actual == expected) $
       Left (RunnableSourceProjectionError (SourceProjectionStageMismatch expected actual))

selectRunnableRoute :: Text -> Text -> Either RunnableCompileError RunnableRoute
selectRunnableRoute sourceName source =
  case G.lexGrammarV1SourceTokens sourceName source of
    Right tokens
      | any (intent . locatedValue) tokens -> Right ClosedUIntRoute
      | otherwise -> Right LegacyRoute
    Left lexError -> case parseSurfaceFile sourceName source of
      Right (SurfaceFile [component])
        | strictLegacyShape component -> Right LegacyRoute
      _ -> uintError (ClosedUIntLexical (shown lexError))
  where
    intent (G.GrammarSymbol symbol) = symbol `elem` ["+","-","*","/","%","<<",">>",";"]
    intent _ = False

strictLegacyShape :: Located Component -> Bool
strictLegacyShape component = case requireRunnableHeader component of
  Right RunnableUnit -> case body of
    [Located _ (ReturnStatement (Located _ UnitExpression))] -> True
    _ -> False
  Right (RunnableScalar (ScalarUInt 32)) -> scalar body
  _ -> False
  where
    body = blockStatements (locatedValue (componentBody (locatedValue component)))
    scalar [Located _ (ReturnStatement value)] = atom value
    scalar (Located _ (LetStatement (Located _ (BindPattern _)) value) : rest) =
      atom value && scalar rest
    scalar _ = False
    atom (Located _ (IntegerExpression _)) = True
    atom (Located _ (VariableExpression _)) = True
    atom _ = False

renderRunnableCompileError :: RunnableCompileError -> Text
renderRunnableCompileError compileError = case compileError of
  RunnableFragmentError detail -> detail
  RunnableClosedUIntError (ClosedUIntParse detail) ->
    "Closed U32 source could not be parsed (" <> detail <> ")."
  _ -> Text.pack (show compileError)

runnableSurfaceEnvironment :: RunnableResult -> SurfaceEnvironment
runnableSurfaceEnvironment result =
  (emptySurfaceEnvironment emptyStaticContext)
    { surfaceExpectedProvides = Just expectedType }
  where
    expectedType = case result of
      RunnableUnit -> TyUnit
      RunnableScalar (ScalarUInt width) -> TyUInt width
      RunnableScalar ScalarBool -> TyUInt 1

requireSingleComponent :: SurfaceFile -> Either RunnableCompileError (Located Component)
requireSingleComponent (SurfaceFile [component]) = Right component
requireSingleComponent (SurfaceFile components) =
  Left (RunnableFragmentError
    ("runnable fragment requires exactly one component; found "
      <> Text.pack (show (length components))))

requireRunnableHeader :: Located Component -> Either RunnableCompileError RunnableResult
requireRunnableHeader locatedComponent = do
  let component = locatedValue locatedComponent
  unless (componentName component == "main") $
    fragment "runnable fragment requires the component name `main`"
  unless (null (componentParameters component)) $
    fragment "runnable fragment does not yet support component parameters"
  case componentProvides component of
    Just provided -> case locatedValue provided of
      SurfaceUnitType -> Right RunnableUnit
      SurfaceUIntType 32 -> Right (RunnableScalar (ScalarUInt 32))
      SurfaceUIntType width ->
        fragment
          ("native runnable main currently supports U32 scalar returns; found U"
            <> Text.pack (show width))
      _ -> fragment "runnable main currently requires `provides Unit` or `provides U32`"
    Nothing -> fragment "runnable main requires an explicit provides type"

buildRunnableSystems
  :: Digest
  -> RunnableResult
  -> Located Component
  -> Either RunnableCompileError (SystemsArtifact, SystemsVerificationContext)
buildRunnableSystems sourceDigest result locatedComponent = do
  body <- case result of
    RunnableUnit -> lowerUnitBody (componentBody (locatedValue locatedComponent))
    RunnableScalar scalarType ->
      lowerScalarBody scalarType (componentBody (locatedValue locatedComponent))
  Right (assembleRunnableSystems LegacyRoute sourceDigest body)

assembleRunnableSystems
  :: RunnableRoute -> Digest -> LoweredBody -> (SystemsArtifact, SystemsVerificationContext)
assembleRunnableSystems route sourceDigest body =
  let entryBlock = BlockId "block.entry"
      blockValue = SystemsBlock
        { systemsBlockId = entryBlock
        , systemsBlockOps = loweredOperations body
        , systemsBlockTerminator = loweredTerminator body
        }
      function = SystemsFunction
        { systemsFunctionName = "main"
        , systemsFunctionEntry = entryBlock
        , systemsFunctionValues = loweredValues body
        , systemsFunctionBlocks = Map.singleton entryBlock blockValue
        }
      program = SystemsProgram
        { systemsProgramName = "runnable-main"
        , systemsProgramProfile = CertifiedRelease
        , systemsProgramFunctions = Map.singleton "main" function
        }
      targetDigest = systemsProgramDigest program
      decisions = Map.empty
      loweringRoot = deriveLoweringLedgerRoot decisions
      loweringLedger = LoweringLedger
        { loweringLedgerDecisions = decisions
        , loweringLedgerRoot = loweringRoot
        }
      stageContract = StageContract
        { stageContractId = runnableStage route
        , stageSourceArtifactDigest = sourceDigest
        , stageTargetArtifactDigest = targetDigest
        , stageFacts = []
        , stageInvariants = Map.empty
        , stageRequiredEdges = []
        , stageDerivedObligations = []
        , stageAssumptions = []
        , stageTraceRelation = loweredTraceRelation body
        , stageResourceFailureRelation = ["no resources; no failure edges"]
        }
      artifact = SystemsArtifact
        { systemsArtifactProgram = program
        , systemsArtifactStageContract = stageContract
        , systemsArtifactLoweringLedger = loweringLedger
        }
      assuranceLedger = emptyLedger
      fragmentName = case route of
        LegacyRoute -> "runnable-main/v3"
        ClosedUIntRoute -> "runnable-main/closed-u32-arithmetic/v1"
      coreDigest = digestText $ case route of
        LegacyRoute -> "phil-core/runnable-main-fragment/v3"
        ClosedUIntRoute -> "phil-core/" <> fragmentName
      systemsTarget = "systems-ir/" <> fragmentName
      systemsProfile = "systems/certified-release/" <> fragmentName
      validityContext = Map.singleton "fragment" fragmentName
      provisionalManifest = emptyManifest
        { manifestArchitectureDigest = sourceDigest
        , manifestPhilCoreDigest = coreDigest
        , manifestImplementationDigest = systemsArtifactDigest artifact
        , manifestTarget = systemsTarget
        , manifestCompilationProfile = systemsProfile
        , manifestLoweringLedgerRoot = loweringRoot
        , manifestValidityContext = validityContext
        }
      manifest = provisionalManifest
        { manifestId = deriveManifestId assuranceLedger provisionalManifest }
      assuranceContext = emptyVerificationContext
        { verificationArchitectureDigest = sourceDigest
        , verificationPhilCoreDigest = coreDigest
        , verificationImplementationDigest = systemsArtifactDigest artifact
        , verificationTarget = systemsTarget
        , verificationCompilationProfile = systemsProfile
        , verificationExpectedObligations = Set.empty
        , verificationLoweringLedgerRoot = loweringRoot
        , verificationValidityContext = validityContext
        }
      systemsContext = SystemsVerificationContext
        { systemsAssuranceLedger = assuranceLedger
        , systemsAssuranceManifest = manifest
        , systemsAssuranceVerificationContext = assuranceContext
        , systemsExpectedSourceArtifactDigest = sourceDigest
        , systemsExpectedRuntimeKinds = Map.empty
        , systemsExpectedSourceFacts = Set.empty
        , systemsFactsRequiringTransfer = Set.empty
        }
  in (artifact, systemsContext)

-- Original token extents include trailing trivia. An interval claims actual
-- lexer tokens, not text trimmed or resynthesized from the structural AST.
data UIntExtent = UIntExtent Int Int Int Int Int Int
  deriving (Eq, Show)

extentText :: UIntExtent -> Text
extentText (UIntExtent i j ts te bs be) = Text.intercalate "," (map shown [i,j,ts,te,bs,be])

extentStart :: UIntExtent -> Int
extentStart (UIntExtent i _ _ _ _ _) = i

extentEnd :: UIntExtent -> Int
extentEnd (UIntExtent _ j _ _ _ _) = j

type UIntRow = (Text, [Text])

data UIntExpr = UIntExpr UIntExtent UIntNode
data UIntNode
  = UIntNumber Text
  | UIntName Text
  | UIntGroup UIntExpr
  | UIntBin UInt.UIntArithmeticOperator Text UIntExtent UIntExpr UIntExpr

data UIntLet = UIntLet UIntExtent UIntExtent Text UIntExpr
data UIntPlan = UIntPlan UIntRow [UIntLet] UIntExtent UIntExpr

data UIntSource = UIntSource
  { uintSourceText :: Text
  , uintTokens :: Map.Map Int (Located G.GrammarV1Token)
  , uintTokenStarts :: Map.Map SourcePoint Int
  , uintTokenEnds :: Map.Map SourcePoint Int
  , uintByteOffsets :: Map.Map Int Int
  }

shown :: Show a => a -> Text
shown = Text.pack . show

uintError :: ClosedUIntError -> Either RunnableCompileError a
uintError = Left . RunnableClosedUIntError

uintShape :: Text -> Either RunnableCompileError a
uintShape = uintError . ClosedUIntShape

requireUIntOccurrence :: Text -> SourceSpan -> Bool -> Either RunnableCompileError ()
requireUIntOccurrence tag sourceSpan ok =
  unless ok (uintError (ClosedUIntOccurrence tag sourceSpan))

uintTokenIndex :: Text -> Text -> [Located G.GrammarV1Token] -> Either RunnableCompileError UIntSource
uintTokenIndex file source tokens = do
  let indexed = zip [0..] tokens
      starts = [(sourceSpanStart (locatedSpan token), i) | (i,token) <- indexed]
      ends = [(sourceSpanEnd (locatedSpan token), i + 1) | (i,token) <- indexed]
      positions = Map.fromDistinctAscList (zip [0..] (scanl step 0 (Text.unpack source)))
      step n c = n + ByteString.length (TextEncoding.encodeUtf8 (Text.singleton c))
      validPoint point = sourcePointFile point == file && Map.member (sourcePointOffset point) positions
      ordered = and (zipWith (\(a,_) (b,_) -> a == b) ends (drop 1 starts))
  unless (not (null tokens) && ordered && all (validPoint . fst) (starts ++ ends)
    && and (zipWith (\(a,_) (b,_) -> sourcePointOffset a < sourcePointOffset b) starts ends)
    && fmap (sourcePointOffset . fst) (lastMay ends) == Just (Text.length source)) $
    uintShape "original token inventory is not contiguous through EOF"
  Right UIntSource
    { uintSourceText = source
    , uintTokens = Map.fromDistinctAscList indexed
    , uintTokenStarts = Map.fromList starts
    , uintTokenEnds = Map.fromList ends
    , uintByteOffsets = positions
    }
  where
    lastMay [] = Nothing
    lastMay values = Just (last values)

uintExtent :: UIntSource -> Text -> SourceSpan -> Either RunnableCompileError UIntExtent
uintExtent input tag sourceSpan =
  let start = sourceSpanStart sourceSpan
      end = sourceSpanEnd sourceSpan
      ts = sourcePointOffset start
      te = sourcePointOffset end
  in case ( Map.lookup start (uintTokenStarts input), Map.lookup end (uintTokenEnds input)
          , Map.lookup ts (uintByteOffsets input), Map.lookup te (uintByteOffsets input)) of
    (Just i, Just j, Just bs, Just be) | i < j && ts < te && bs < be ->
      Right (UIntExtent i j ts te bs be)
    _ -> uintError (ClosedUIntOccurrence tag sourceSpan)

uintSpelling :: G.GrammarV1Token -> Text
uintSpelling token = case token of
  G.GrammarKeyword word -> word
  G.GrammarIdentifier word -> word
  G.GrammarUIntType word -> word
  G.GrammarDecimalInteger word -> word
  G.GrammarSymbol word -> word
  G.GrammarString _ -> "" -- never admitted by the finite skeleton

uintToken :: UIntSource -> Int -> G.GrammarV1Token -> Either RunnableCompileError ()
uintToken input i expected = case Map.lookup i (uintTokens input) of
  Just (Located sourceSpan actual) -> do
    let at = sourcePointOffset (sourceSpanStart sourceSpan)
        spelling = uintSpelling expected
        raw = Text.take (Text.length spelling) (Text.drop at (uintSourceText input))
    requireUIntOccurrence ("expected token " <> spelling) sourceSpan
      (actual == expected && not (Text.null spelling) && raw == spelling)
  Nothing -> uintShape "missing original token"

uintSingleton :: UIntSource -> G.GrammarV1Token -> Located a -> Either RunnableCompileError UIntExtent
uintSingleton input token located = do
  extent <- uintExtent input "single token extent" (locatedSpan located)
  requireUIntOccurrence "extra token(s) in single occurrence" (locatedSpan located)
    (extentEnd extent == extentStart extent + 1)
  uintToken input (extentStart extent) token
  Right extent

exprExtent :: UIntExpr -> UIntExtent
exprExtent (UIntExpr extent _) = extent

admitUIntExpr :: UIntSource -> Located G.GrammarV1Expression -> Either RunnableCompileError UIntExpr
admitUIntExpr input located = do
  extent <- uintExtent input "expression" sourceSpan
  let i = extentStart extent
      j = extentEnd extent
      exact tag = requireUIntOccurrence tag sourceSpan
      symbol at token = uintToken input at (G.GrammarSymbol token)
  node <- case locatedValue located of
    G.GrammarV1IntegerExpression digits -> do
      exact "unsigned ASCII digits only" (not (Text.null digits) && Text.all (\c -> c >= '0' && c <= '9') digits)
      _ <- uintSingleton input (G.GrammarDecimalInteger digits) located
      Right (UIntNumber digits)
    G.GrammarV1NameExpression (G.GrammarV1StaticReference (G.GrammarV1QualifiedName [name]) []) [] -> do
      _ <- uintSingleton input (G.GrammarIdentifier name) located
      Right (UIntName name)
    G.GrammarV1ParenthesizedExpression inner -> do
      child <- admitUIntExpr input inner
      let inside = exprExtent child
      exact "parenthesized token skeleton" (extentStart inside == i + 1 && extentEnd inside == j - 1)
      symbol i "("
      symbol (j - 1) ")"
      Right (UIntGroup child)
    G.GrammarV1BinaryExpression l op r -> do
      (operator, opText, spelling) <- case locatedValue op of
        G.GrammarV1Add -> Right (UInt.UIntAdd, "add", "+")
        G.GrammarV1Subtract -> Right (UInt.UIntSubtract, "sub", "-")
        G.GrammarV1Multiply -> Right (UInt.UIntMultiply, "mul", "*")
        _ -> uintShape "only plain +, -, * are admitted"
      left <- admitUIntExpr input l
      operatorExtent <- uintSingleton input (G.GrammarSymbol spelling) op
      right <- admitUIntExpr input r
      let le = exprExtent left
          re = exprExtent right
      exact "ordered binary token skeleton"
        (extentStart le == i && extentEnd le == extentStart operatorExtent
          && extentEnd operatorExtent == extentStart re && extentEnd re == j)
      Right (UIntBin operator opText operatorExtent left right)
    _ -> uintShape "unsupported closed U32 expression"
  Right (UIntExpr extent node)
  where
    sourceSpan = locatedSpan located

admitClosedUInt :: Text -> Text -> Either RunnableCompileError UIntPlan
admitClosedUInt file source = do
  tokens <- mapLeft (RunnableClosedUIntError . ClosedUIntLexical . shown) $
    G.lexGrammarV1SourceTokens file source
  original <- uintTokenIndex file source tokens
  parsed <- mapLeft (RunnableClosedUIntError . ClosedUIntParse . shown) $
    G.parseGrammarV1StructuralSource file source
  (whole, component) <- case parsed of
    G.GrammarV1SourceFile Nothing []
      [Located _ (G.GrammarV1TopLevelDecl []
        (Located extent (G.GrammarV1ComponentDeclaration decl)))] -> Right (extent, decl)
    _ -> uintShape "expected exactly one component and no module, imports or attributes"
  let name = G.grammarV1ComponentName component
      body = G.grammarV1ComponentBody component
      token = uintToken original
      syntax = G.GrammarSymbol
      keyword = G.GrammarKeyword
  unless (locatedValue name == "main" && null (G.grammarV1ComponentGenericParams component)
    && null (G.grammarV1ComponentRequirements component)) $
    uintShape "expected non-generic main with no requirements"
  (inputLength, inputShape) <- case G.grammarV1ComponentTermParams component of
    Nothing -> Right (0, "absent")
    Just [] -> do
      token 2 (syntax "(")
      token 3 (syntax ")")
      Right (2, "empty")
    _ -> uintShape "main requires zero inputs"
  ty <- case G.grammarV1ComponentProvides component of
    Just located | locatedValue located == G.GrammarV1UnsignedType "U32" -> Right located
    _ -> uintShape "expected explicit provides U32"
  componentExtent <- uintExtent original "component" whole
  nameExtent <- uintSingleton original (G.GrammarIdentifier "main") name
  typeExtent <- uintSingleton original (G.GrammarUIntType "U32") ty
  bodyExtent <- uintExtent original "body" (locatedSpan body)
  let start = 4 + inputLength
      end = length tokens
  unless (extentStart componentExtent == 0 && extentEnd componentExtent == end
    && extentStart nameExtent == 1 && extentStart typeExtent == start - 1
    && extentStart bodyExtent == start && extentEnd bodyExtent == end) $
    uintShape "component header/body does not match complete original token skeleton"
  token 0 (keyword "component")
  token (start - 2) (keyword "provides")
  token start (syntax "{")
  token (end - 1) (syntax "}")
  (bindings, returnExtent, result) <- uintStatements original (start + 1) (end - 1)
    (G.grammarV1BlockStatements (locatedValue body))
  let declaration = ("D", map extentText [componentExtent,nameExtent,typeExtent,bodyExtent] ++ [inputShape])
  Right (UIntPlan declaration bindings returnExtent result)

uintStatements
  :: UIntSource -> Int -> Int -> [Located G.GrammarV1Statement]
  -> Either RunnableCompileError ([UIntLet], UIntExtent, UIntExpr)
uintStatements input first final statements = case statements of
  [Located sourceSpan (G.GrammarV1ReturnStatement expression)] -> do
    extent <- uintExtent input "return" sourceSpan
    result <- admitUIntExpr input expression
    let span' = exprExtent result
    requireUIntOccurrence "terminating return skeleton" sourceSpan
      (extentStart extent == first && extentEnd extent == final
        && extentStart span' == first + 1 && extentEnd span' == final - 1)
    uintToken input first (G.GrammarKeyword "return")
    uintToken input (final - 1) (G.GrammarSymbol ";")
    Right ([], extent, result)
  Located sourceSpan (G.GrammarV1LetStatement pattern' expression) : rest -> do
    name <- case locatedValue pattern' of
      G.GrammarV1IdentifierPattern ident
        | locatedSpan ident == locatedSpan pattern' -> Right ident
      _ -> uintShape "expected single-name let"
    binder <- uintSingleton input (G.GrammarIdentifier (locatedValue name)) name
    extent <- uintExtent input "let" sourceSpan
    rhs <- admitUIntExpr input expression
    let rhsExtent = exprExtent rhs
        next = extentEnd extent
    requireUIntOccurrence "let token skeleton" sourceSpan
      (extentStart extent == first && extentStart binder == first + 1
        && extentStart rhsExtent == first + 3 && extentEnd rhsExtent == next - 1)
    uintToken input first (G.GrammarKeyword "let")
    uintToken input (first + 2) (G.GrammarSymbol "=")
    uintToken input (next - 1) (G.GrammarSymbol ";")
    (bindings, returnExtent, result) <- uintStatements input next final rest
    Right (UIntLet extent binder (locatedValue name) rhs : bindings, returnExtent, result)
  _ -> uintShape "expected lets followed by exactly one final return"

-- Verification admission is a forward token-cursor walk of the independently
-- parsed source. It does not reuse the producer's admitted plan, interval
-- adjacency decisions, declaration row, or operator selection.
inspectClosedUInt :: Text -> Text -> Either RunnableCompileError UIntPlan
inspectClosedUInt file source = do
  tokens <- mapLeft (RunnableClosedUIntError . ClosedUIntLexical . shown) $
    G.lexGrammarV1SourceTokens file source
  input <- uintTokenIndex file source tokens
  tree <- mapLeft (RunnableClosedUIntError . ClosedUIntParse . shown) $
    G.parseGrammarV1StructuralSource file source
  case tree of
    G.GrammarV1SourceFile Nothing []
      [Located _ (G.GrammarV1TopLevelDecl []
        (Located componentSpan (G.GrammarV1ComponentDeclaration decl)))] ->
          component input (length tokens) componentSpan decl
    _ -> uintShape "expected one bare component declaration"
  where
    component input tokenCount componentSpan decl = do
      let within = validateExtent input
          token = uintToken input
          body = G.grammarV1ComponentBody decl
      unless (null (G.grammarV1ComponentGenericParams decl)
        && null (G.grammarV1ComponentRequirements decl)) $
        uintShape "component shape"
      token 0 (G.GrammarKeyword "component")
      let identifier = G.grammarV1ComponentName decl
      unless (locatedValue identifier == "main") $ uintShape "expected main"
      name <- within "component name" 1 2 (locatedSpan identifier)
      token 1 (G.GrammarIdentifier "main")
      (cursor, inputForm) <- case G.grammarV1ComponentTermParams decl of
        Nothing -> Right (2,"absent")
        Just [] -> do
          token 2 (G.GrammarSymbol "(")
          token 3 (G.GrammarSymbol ")")
          Right (4,"empty")
        _ -> uintShape "expected zero inputs"
      token cursor (G.GrammarKeyword "provides")
      sourceType <- case G.grammarV1ComponentProvides decl of
        Just ty | locatedValue ty == G.GrammarV1UnsignedType "U32" -> Right ty
        _ -> uintShape "expected U32"
      let open = cursor + 2
      retainedType <- within "provided type" (cursor + 1) open (locatedSpan sourceType)
      token (cursor + 1) (G.GrammarUIntType "U32")
      token open (G.GrammarSymbol "{")
      (statements, returnSite, result, close) <- inspectStatements input (open + 1)
        (G.grammarV1BlockStatements (locatedValue body))
      token close (G.GrammarSymbol "}")
      unless (close + 1 == tokenCount) $ uintShape "unclaimed source tokens"
      retainedBody <- within "body" open (close + 1) (locatedSpan body)
      whole <- within "component" 0 (close + 1) componentSpan
      Right (UIntPlan ("D",[extentText whole,extentText name,extentText retainedType,
        extentText retainedBody,inputForm]) statements returnSite result)
    validateExtent input category first next span' = do
      extent <- uintExtent input category span'
      requireUIntOccurrence category span'
        (extentStart extent == first && extentEnd extent == next)
      Right extent
    inspectStatements input cursor statements = case statements of
      Located span' (G.GrammarV1ReturnStatement expression) : [] -> do
        uintToken input cursor (G.GrammarKeyword "return")
        (value, delimiter) <- inspectExpr input (cursor + 1) expression
        uintToken input delimiter (G.GrammarSymbol ";")
        site <- validateExtent input "return" cursor (delimiter + 1) span'
        Right ([], site, value, delimiter + 1)
      Located span' (G.GrammarV1LetStatement pat expr) : more -> do
        uintToken input cursor (G.GrammarKeyword "let")
        ident <- case locatedValue pat of
          G.GrammarV1IdentifierPattern bindingName -> Right bindingName
          _ -> uintShape "expected one binding identifier"
        let name = locatedValue ident
        uintToken input (cursor + 1) (G.GrammarIdentifier name)
        binder <- validateExtent input "binding" (cursor + 1) (cursor + 2) (locatedSpan ident)
        _ <- validateExtent input "binding pattern" (cursor + 1) (cursor + 2) (locatedSpan pat)
        uintToken input (cursor + 2) (G.GrammarSymbol "=")
        (rhs, delimiter) <- inspectExpr input (cursor + 3) expr
        uintToken input delimiter (G.GrammarSymbol ";")
        site <- validateExtent input "let" cursor (delimiter + 1) span'
        (later, finalSite, result, close) <- inspectStatements input (delimiter + 1) more
        Right (UIntLet site binder name rhs : later, finalSite, result, close)
      _ -> uintShape "expected exactly one final return"
    inspectExpr input cursor ast = do
      (node, next) <- case locatedValue ast of
        G.GrammarV1IntegerExpression digits
          | not (Text.null digits) && Text.all (\c -> c >= '0' && c <= '9') digits -> do
              uintToken input cursor (G.GrammarDecimalInteger digits)
              Right (UIntNumber digits, cursor + 1)
        G.GrammarV1NameExpression (G.GrammarV1StaticReference (G.GrammarV1QualifiedName [name]) []) [] -> do
          uintToken input cursor (G.GrammarIdentifier name)
          Right (UIntName name, cursor + 1)
        G.GrammarV1ParenthesizedExpression inner -> do
          uintToken input cursor (G.GrammarSymbol "(")
          (child, close) <- inspectExpr input (cursor + 1) inner
          uintToken input close (G.GrammarSymbol ")")
          Right (UIntGroup child, close + 1)
        G.GrammarV1BinaryExpression left op right -> do
          (l, opIndex) <- inspectExpr input cursor left
          (symbol, identity) <- case locatedValue op of
            G.GrammarV1Add -> Right ("+", (UInt.UIntAdd,"add"))
            G.GrammarV1Subtract -> Right ("-", (UInt.UIntSubtract,"sub"))
            G.GrammarV1Multiply -> Right ("*", (UInt.UIntMultiply,"mul"))
            _ -> uintShape "operation is not plain U32"
          uintToken input opIndex (G.GrammarSymbol symbol)
          operatorSpan <- validateExtent input "arithmetic operator" opIndex (opIndex + 1) (locatedSpan op)
          (r, end) <- inspectExpr input (opIndex + 1) right
          Right (UIntBin (fst identity) (snd identity) operatorSpan l r,end)
        _ -> uintShape "expression outside closed U32"
      span' <- validateExtent input "expression" cursor next (locatedSpan ast)
      Right (UIntExpr span' node,next)


data UIntBinding = UIntBinding
  { uintBinderIdentity :: Text
  , uintBinderRhs :: Text
  , uintBinderRoot :: ValueId
  , uintBinderValue :: Integer
  }

data UIntResult = UIntResult
  { uintResultValue :: Integer
  , uintResultAlias :: Maybe UIntBinding
  , uintExpressionRows :: [UIntRow]
  }

uintLiteral :: Text -> UIntExtent -> Text -> Either RunnableCompileError Integer
uintLiteral identity occurrence digits = do
  literal <- mapLeft (RunnableClosedUIntError . ClosedUIntLiteral identity occurrence digits . literalRefusal) $
    G.grammarV1ContextualUIntLiteral (G.GrammarV1UnsignedType "U32") (G.GrammarV1IntegerExpression digits)
  case literal of
    ScalarUIntLiteral 32 value -> Right value
    _ -> uintError (ClosedUIntLiteral identity occurrence digits
      (ClosedUIntAuthorityRefusal "unexpected scalar authority width"))
  where
    literalRefusal (G.GrammarV1RuntimeUIntLiteralOutOfRange width value) =
      ClosedUIntLiteralOutOfRange width value
    literalRefusal (G.GrammarV1RuntimeIntegerLiteralMalformed _) = ClosedUIntLiteralMalformed
    literalRefusal err = ClosedUIntAuthorityRefusal (shown err)

publicUIntOperator :: UInt.UIntArithmeticOperator -> ClosedUIntOperator
publicUIntOperator operator = case operator of
  UInt.UIntAdd -> ClosedUIntAdd
  UInt.UIntSubtract -> ClosedUIntSubtract
  UInt.UIntMultiply -> ClosedUIntMultiply

checkUIntMath :: Text -> UIntExtent -> UIntExtent -> UInt.UIntArithmeticOperator
  -> Integer -> Integer -> UInt.PlainUIntArithmeticSite -> Either RunnableCompileError Integer
checkUIntMath identity extent opSpan operator left right site = do
  let value = UInt.applyUIntArithmeticOperator operator left right
      failure = RunnableClosedUIntError . ClosedUIntOperation identity extent opSpan
        (publicUIntOperator operator) left right value
      refuse err = case err of
        UInt.UIntArithmeticSortError (Core.InvalidUIntLiteral width invalid)
          | invalid == value -> ClosedUIntResultOutOfRange width invalid
        UInt.UIntArithmeticKnownResultOutOfRange _ width _ _ invalid ->
          ClosedUIntResultOutOfRange width invalid
        _ -> ClosedUIntAuthorityRefusal (shown err)
  decision <- mapLeft (failure . refuse) $
    UInt.checkPlainUIntArithmetic Core.emptyCheckState operator 32
      (RefUInt 32 left) (RefUInt 32 right) (RefUInt 32 value) site
  case decision of
    UInt.PlainUIntArithmeticEstablished (ScalarUIntLiteral 32 checked)
      | checked == value -> Right value
    UInt.PlainUIntArithmeticRequiresProof _ -> Left (failure ClosedUIntProofRequired)
    _ -> Left (failure (ClosedUIntAuthorityRefusal "plain arithmetic was not established"))

uintOperation :: Digest -> Text -> UIntExtent -> UIntExtent -> UInt.UIntArithmeticOperator
  -> Integer -> Integer -> Either RunnableCompileError (Integer, [Text])
uintOperation digest identity extent opSpan operator left right = do
  let siteId = "n1a:" <> unDigest digest <> ":" <> identity
      origin = "component.main/" <> identity <> "/" <> extentText opSpan
      scope = "n1a:" <> unDigest digest <> ":component.main"
      point = "before-scalar-projection:" <> identity
      site = UInt.PlainUIntArithmeticSite (ObligationId siteId) origin scope point
  value <- checkUIntMath identity extent opSpan operator left right site
  Right (value,[siteId,origin,scope,point,"established"])

uintBinderId :: Int -> UIntExtent -> Text
uintBinderId index location = "b" <> shown index <> ":" <> shown (extentStart location)

uintExprId :: Int -> Text
uintExprId index = "s" <> shown index <> ":r"

uintHeader :: Digest -> UIntRow
uintHeader digest = ("H",
  [ unDigest digest
  , "933fa282487eeae6ba224d68a8d49b9691c4e1dd"
  , "1be5b290e2f6148e580def101b947b7a4ca4dd92"
  , "70aabbf9ea95271b1ed6852dfe5ace049bbda959"
  , "1b5d1a200bb3edfee04ee047a43191a2ff2c6751"
  , "800b3fa7b15bf0ee85b005520a95076093ec11fe"
  , "U32", "closed-u32-v1"
  ])

-- Share the Core completion check, not the evidence any caller serializes.
requireUIntCompletion :: Either RunnableCompileError ()
requireUIntCompletion = do
  checked <- mapLeft (RunnableClosedUIntError . ClosedUIntIncomplete . shown) $
    Core.completeComponent Core.emptyCheckState
  unless (Map.null (Core.residualObligations checked)
    && Map.null (Core.residualLogicalSubjects checked)
    && Map.null (Core.logicalTypingContext checked)
    && checked == Core.emptyCheckState) $
    uintError (ClosedUIntIncomplete "nonempty residual state")

uintEncodeRows :: [UIntRow] -> [Text]
uintEncodeRows = zipWith encode ([0..] :: [Int])
  where
    encode ordinal (tag, fields) =
      Text.intercalate ":" ("n1a1" : shown ordinal : tag : map field fields)
    field = Text.concat . map encodeByte . ByteString.unpack . TextEncoding.encodeUtf8
    encodeByte byte =
      let hex = showHex byte ""
      in Text.pack (if byte < 16 then '0' : hex else hex)

uintDefinition :: ValueId -> Integer -> (SystemsValue, SystemsOp)
uintDefinition identity value =
  ( SystemsValue
      { systemsValueId = identity
      , systemsValueRole = TypedScalar (ScalarUInt 32)
      , systemsStorageIdentity = Nothing
      }
  , OpScalarLiteral identity (ScalarUIntLiteral 32 value)
  )

uintReturnId :: ValueId
uintReturnId = ValueId "synthetic.return.value.0"

-- Producer: walk an admitted source expression and build the checked postorder
-- trace. The result carries an immediate lexical binding only for a bare name,
-- including transparent grouping of a name.
lowerUIntExpression
  :: Digest -> Map.Map Text UIntBinding -> Text -> UIntExpr
  -> Either RunnableCompileError UIntResult
lowerUIntExpression digest env identity (UIntExpr extent node) =
  case node of
    UIntNumber digits -> do
      value <- uintLiteral identity extent digits
      Right (UIntResult value Nothing [("I",prefix ++ [digits,"32",shown value])])
    UIntName name -> case Map.lookup name env of
      Nothing -> uintError (ClosedUIntUnbound identity name)
      Just binding ->
        let value = uintBinderValue binding
            fields = [name,uintBinderIdentity binding,uintBinderRhs binding
                     ,unValueId (uintBinderRoot binding),"32",shown value]
        in Right (UIntResult value (Just binding) [("N",prefix ++ fields)])
    UIntGroup child -> do
      let inside = identity <> "G"
      evaluated <- lowerUIntExpression digest env inside child
      Right evaluated {uintExpressionRows = uintExpressionRows evaluated
        ++ [("G",prefix ++ [inside,"32",shown (uintResultValue evaluated)])]}
    UIntBin operator name opSpan left right -> do
      let li = identity <> "L"
          ri = identity <> "R"
      l <- lowerUIntExpression digest env li left
      r <- lowerUIntExpression digest env ri right
      let a = uintResultValue l
          b = uintResultValue r
      (value, site) <- uintOperation digest identity extent opSpan operator a b
      let event = ("B",prefix ++ [extentText opSpan,name,li,ri,"32",shown a,shown b,shown value] ++ site)
      Right (UIntResult value Nothing (uintExpressionRows l ++ uintExpressionRows r ++ [event]))
  where
    prefix = [identity,extentText extent]

data UIntLowering = UIntLowering
  { uintLowerBindings :: Map.Map Text UIntBinding
  , uintLowerValues :: Map.Map ValueId SystemsValue
  , uintLowerOpsReversed :: [SystemsOp]
  , uintLowerRowsReversed :: [UIntRow]
  }

lowerClosedUInt :: Digest -> UIntPlan -> Either RunnableCompileError LoweredBody
lowerClosedUInt digest (UIntPlan declaration bindings statement result) = do
  let start = UIntLowering Map.empty Map.empty [] [declaration,uintHeader digest]
  final <- foldM lower start (zip [0..] bindings)
  let index = length bindings
      identity = uintExprId index
  actual <- lowerUIntExpression digest (uintLowerBindings final) identity result
  let value = uintResultValue actual
      (returnId, mode, state) = case uintResultAlias actual of
        Just binding -> (uintBinderRoot binding,"reference",final)
        Nothing -> (uintReturnId,"define",emit uintReturnId value final)
      row = ("R",[shown index,extentText statement,identity,mode,unValueId returnId,"32",shown value])
  requireUIntCompletion
  let done = ("Z",["0","0","complete","0","0"])
  Right LoweredBody
    { loweredValues = uintLowerValues state
    , loweredOperations = reverse (uintLowerOpsReversed state)
    , loweredTerminator = TermReturnScalar returnId
    , loweredTraceRelation = uintEncodeRows
        (reverse (uintLowerRowsReversed state) ++ uintExpressionRows actual ++ [row,done])
    }
  where
    emit identity value state =
      let (definition, op) = uintDefinition identity value
      in state
        { uintLowerValues = Map.insert identity definition (uintLowerValues state)
        , uintLowerOpsReversed = op : uintLowerOpsReversed state
        }
    lower state (index, UIntLet placement token name expression) = do
      let bindings' = uintLowerBindings state
          binder = uintBinderId index token
          identity = uintExprId index
      when (Map.member name bindings') $ uintError (ClosedUIntDuplicate name)
      evaluation <- lowerUIntExpression digest bindings' identity expression
      let value = uintResultValue evaluation
          (root, mode, direct, next) = case uintResultAlias evaluation of
            Just prior -> (uintBinderRoot prior,"alias",uintBinderIdentity prior,state)
            Nothing ->
              let v = sourceScalarValueId name in (v,"define","",emit v value state)
          bind = UIntBinding binder identity root value
          row = ("L",[shown index,extentText placement,binder,extentText token,name,identity,
                      mode,unValueId root,direct,"32",shown value])
      Right next
        { uintLowerBindings = Map.insert name bind bindings'
        , uintLowerRowsReversed = row : reverse (uintExpressionRows evaluation) ++ uintLowerRowsReversed next
        }

-- Verifier: reconstruct from a fresh original-source plan, using a distinct
-- expression/projection traversal, lexically ordered bindings, and ordered
-- definition inventory. No field of the supplied artifact feeds this code.
reconstructClosedUInt :: Digest -> UIntPlan -> Either RunnableCompileError LoweredBody
reconstructClosedUInt digest (UIntPlan declaration lets lastStatement terminal) =
  reconstructBody <$> reconstruct 0 [] lets
  where
    reconstruct index env remaining = case remaining of
      [] -> do
        let identity = uintExprId index
        (value, reference, events) <- expectedExpr env identity terminal
        let (mode, root, definitions) = case reference of
              Nothing -> ("define",uintReturnId,[(uintReturnId,value)])
              Just binding -> ("reference",uintBinderRoot binding,[])
        let row = ("R",[shown index,extentText lastStatement,identity,mode,unValueId root,"32",shown value])
        requireUIntCompletion
        -- Independently pin every canonical completion field. The producer's
        -- row is not an input to the verification expectation.
        let expectedCompletion = ("Z",["0","0","complete","0","0"])
        Right (root,definitions,events ++ [row,expectedCompletion])
      UIntLet location spelling name expression : rest -> do
        when (any ((== name) . fst) env) $ uintError (ClosedUIntDuplicate name)
        let identity = uintExprId index
            binderId = uintBinderId index spelling
        (value, reference, events) <- expectedExpr env identity expression
        let (root, tag, alias, definitions) = case reference of
              Nothing -> let v = sourceScalarValueId name in (v,"define","",[(v,value)])
              Just prior -> (uintBinderRoot prior,"alias",uintBinderIdentity prior,[])
            binding = UIntBinding binderId identity root value
            fields = [shown index,extentText location,binderId,extentText spelling,name
                     ,identity,tag,unValueId root,alias,"32",shown value]
        (returnId, laterDefs, laterRows) <- reconstruct (index + 1) ((name,binding):env) rest
        Right (returnId, definitions ++ laterDefs, events ++ [("L",fields)] ++ laterRows)
    expectedExpr env identity (UIntExpr location node) = case node of
      UIntNumber digits -> do
        value <- uintLiteral identity location digits
        Right (value,Nothing,[row "I" [digits,"32",shown value]])
      UIntName name -> case lookup name env of
        Nothing -> uintError (ClosedUIntUnbound identity name)
        Just prior ->
          let value = uintBinderValue prior
          in Right (value,Just prior,[row "N" [name,uintBinderIdentity prior,uintBinderRhs prior,
            unValueId (uintBinderRoot prior),"32",shown value]])
      UIntGroup inner -> do
        let child = identity <> "G"
        (value, reference, events) <- expectedExpr env child inner
        Right (value,reference,events ++ [row "G" [child,"32",shown value]])
      UIntBin operator tag spelling l r -> do
        let li = identity <> "L"
            ri = identity <> "R"
        (left,_,leftEvents) <- expectedExpr env li l
        (right,_,rightEvents) <- expectedExpr env ri r
        let sourceKey = "n1a:" <> unDigest digest
            obligation = sourceKey <> ":" <> identity
            whereFrom = Text.intercalate "/" ["component.main",identity,extentText spelling]
            ownerScope = sourceKey <> ":component.main"
            requiredAt = Text.append "before-scalar-projection:" identity
            exactSite = UInt.PlainUIntArithmeticSite
              { UInt.plainUIntArithmeticObligationId = ObligationId obligation
              , UInt.plainUIntArithmeticOrigin = whereFrom
              , UInt.plainUIntArithmeticScope = ownerScope
              , UInt.plainUIntArithmeticRequiredPoint = requiredAt
              }
        value <- checkUIntMath identity location spelling operator left right exactSite
        let fields = [extentText spelling,tag,li,ri,"32",shown left,shown right,
                      shown value,obligation,whereFrom,ownerScope,requiredAt,"established"]
        Right (value,Nothing,leftEvents ++ rightEvents ++ [row "B" fields])
      where
        row tag fields = (tag, identity : extentText location : fields)
    reconstructBody (root, definitions, rows) =
      LoweredBody
        { loweredValues = Map.fromList
            [(identity, SystemsValue identity (TypedScalar (ScalarUInt 32)) Nothing)
            | (identity,_) <- definitions]
        , loweredOperations = [OpScalarLiteral identity (ScalarUIntLiteral 32 value)
                              | (identity,value) <- definitions]
        , loweredTerminator = TermReturnScalar root
        , loweredTraceRelation = uintEncodeRows (expectedHeader : declaration : rows)
        }


    expectedHeader = ("H", [unDigest digest,
      "933fa282487eeae6ba224d68a8d49b9691c4e1dd",
      "1be5b290e2f6148e580def101b947b7a4ca4dd92",
      "70aabbf9ea95271b1ed6852dfe5ace049bbda959",
      "1b5d1a200bb3edfee04ee047a43191a2ff2c6751",
      "800b3fa7b15bf0ee85b005520a95076093ec11fe","U32","closed-u32-v1"])

checkClosedUIntArtifact
  :: Digest -> LoweredBody -> SystemsArtifact -> Either RunnableCompileError SystemsVerificationContext
checkClosedUIntArtifact source expected actual = do
  let entry = BlockId "block.entry"
      block = SystemsBlock entry (loweredOperations expected) (loweredTerminator expected)
      fn = SystemsFunction
        { systemsFunctionName = "main", systemsFunctionEntry = entry
        , systemsFunctionValues = loweredValues expected
        , systemsFunctionBlocks = Map.singleton entry block
        }
      program = SystemsProgram "runnable-main" CertifiedRelease (Map.singleton "main" fn)
      contract = StageContract
        { stageContractId = "surface-to-systems/runnable-main/closed-u32-arithmetic/v1"
        , stageSourceArtifactDigest = source
        , stageTargetArtifactDigest = systemsProgramDigest program
        , stageFacts = []
        , stageInvariants = Map.empty
        , stageRequiredEdges = []
        , stageDerivedObligations = []
        , stageAssumptions = []
        , stageTraceRelation = loweredTraceRelation expected
        , stageResourceFailureRelation = ["no resources; no failure edges"]
        }
      loweringCommitment = deriveLoweringLedgerRoot Map.empty
      lowering = LoweringLedger {loweringLedgerDecisions = Map.empty, loweringLedgerRoot = loweringCommitment}
      expectedArtifact = SystemsArtifact program contract lowering
  unless (actual == expectedArtifact) $
    Left (RunnableSourceProjectionError SourceProjectionClosedUIntMismatch)
  let implementation = systemsArtifactDigest expectedArtifact
      ledger = emptyLedger
      coreDigest = digestText "phil-core/runnable-main/closed-u32-arithmetic/v1"
      target = "systems-ir/runnable-main/closed-u32-arithmetic/v1"
      profile = "systems/certified-release/runnable-main/closed-u32-arithmetic/v1"
      validity = Map.singleton "fragment" "runnable-main/closed-u32-arithmetic/v1"
      unsigned = emptyManifest
        { manifestArchitectureDigest = source, manifestPhilCoreDigest = coreDigest
        , manifestImplementationDigest = implementation, manifestTarget = target
        , manifestCompilationProfile = profile, manifestLoweringLedgerRoot = loweringCommitment
        , manifestValidityContext = validity
        }
      manifest = unsigned {manifestId = deriveManifestId ledger unsigned}
      context = emptyVerificationContext
        { verificationArchitectureDigest = source, verificationPhilCoreDigest = coreDigest
        , verificationImplementationDigest = implementation, verificationTarget = target
        , verificationCompilationProfile = profile, verificationExpectedObligations = Set.empty
        , verificationLoweringLedgerRoot = loweringCommitment, verificationValidityContext = validity
        }
  Right SystemsVerificationContext
    { systemsAssuranceLedger = ledger
    , systemsAssuranceManifest = manifest
    , systemsAssuranceVerificationContext = context
    , systemsExpectedSourceArtifactDigest = source
    , systemsExpectedRuntimeKinds = Map.empty
    , systemsExpectedSourceFacts = Set.empty
    , systemsFactsRequiringTransfer = Set.empty
    }


lowerUnitBody :: Located Block -> Either RunnableCompileError LoweredBody
lowerUnitBody locatedBlock =
  case blockStatements (locatedValue locatedBlock) of
    [statement] -> case locatedValue statement of
      ReturnStatement expression
        | locatedValue expression == UnitExpression -> Right LoweredBody
            { loweredValues = Map.empty
            , loweredOperations = []
            , loweredTerminator = TermEnd "return-unit"
            , loweredTraceRelation = ["return unit -> normal completion"]
            }
      _ -> fragment "Unit runnable main body must be exactly `return unit`"
    _ -> fragment "Unit runnable main body must be exactly `return unit`"

lowerScalarBody
  :: ScalarType
  -> Located Block
  -> Either RunnableCompileError LoweredBody
lowerScalarBody scalarType locatedBlock = do
  (finalState, returnValue) <- lowerScalarStatements
    scalarType
    emptyScalarLowerState
    (blockStatements (locatedValue locatedBlock))
  Right LoweredBody
    { loweredValues = scalarValues finalState
    , loweredOperations = scalarOperations finalState
    , loweredTerminator = TermReturnScalar returnValue
    , loweredTraceRelation =
        [ "checked surface scalar bindings -> Systems SSA values"
        , "return " <> renderScalarType scalarType <> " -> typed native scalar return"
        ]
    }

emptyScalarLowerState :: ScalarLowerState
emptyScalarLowerState = ScalarLowerState
  { scalarBindings = Map.empty
  , scalarValues = Map.empty
  , scalarOperations = []
  , scalarSyntheticIndex = 0
  }

lowerScalarStatements
  :: ScalarType
  -> ScalarLowerState
  -> [Located Statement]
  -> Either RunnableCompileError (ScalarLowerState, ValueId)
lowerScalarStatements _ _ [] =
  fragment "scalar runnable main must end with a return statement"
lowerScalarStatements scalarType state (statement : rest) =
  case locatedValue statement of
    LetStatement patternValue expression -> do
      next <- lowerScalarLet scalarType state patternValue expression
      lowerScalarStatements scalarType next rest
    ReturnStatement expression -> do
      unless (null rest) $
        fragment "scalar return must be the final statement in runnable main"
      lowerScalarReturn scalarType state expression
    ExpressionStatement _ ->
      fragment "scalar runnable main currently supports only `let` bindings and `return`"

lowerScalarLet
  :: ScalarType
  -> ScalarLowerState
  -> Located Pattern
  -> Located SurfaceExpression
  -> Either RunnableCompileError ScalarLowerState
lowerScalarLet scalarType state patternValue expression =
  case locatedValue patternValue of
    TuplePattern _ -> fragment "scalar runnable `let` requires a single-name binding"
    RecordPattern _ _ -> fragment "scalar runnable `let` does not support record patterns"
    BindPattern name -> do
      unless (Map.notMember name (scalarBindings state)) $
        fragment ("scalar binding is already defined: " <> name)
      case locatedValue expression of
        IntegerExpression value -> do
          literal <- scalarIntegerLiteral scalarType value
          defineNamedScalar name literal state
        VariableExpression source -> do
          sourceValue <- lookupScalarBinding source state
          Right state
            { scalarBindings = Map.insert name sourceValue (scalarBindings state) }
        _ -> fragment
          "scalar runnable `let` currently accepts an integer literal or scalar variable"

lowerScalarReturn
  :: ScalarType
  -> ScalarLowerState
  -> Located SurfaceExpression
  -> Either RunnableCompileError (ScalarLowerState, ValueId)
lowerScalarReturn scalarType state expression =
  case locatedValue expression of
    VariableExpression name -> do
      valueId <- lookupScalarBinding name state
      Right (state, valueId)
    IntegerExpression value -> do
      literal <- scalarIntegerLiteral scalarType value
      defineSyntheticScalar literal state
    _ -> fragment
      "scalar runnable return currently accepts an integer literal or scalar variable"

lookupScalarBinding :: Text -> ScalarLowerState -> Either RunnableCompileError ValueId
lookupScalarBinding name state =
  case Map.lookup name (scalarBindings state) of
    Nothing -> fragment ("unknown scalar binding during lowering: " <> name)
    Just valueId -> Right valueId

scalarIntegerLiteral :: ScalarType -> Integer -> Either RunnableCompileError ScalarLiteral
scalarIntegerLiteral scalarType value =
  case scalarType of
    ScalarUInt width -> do
      let literal = ScalarUIntLiteral width value
      unless (scalarLiteralInRange literal) $
        fragment
          (renderScalarType scalarType <> " scalar literal is outside its mathematical range")
      Right literal
    ScalarBool -> fragment "boolean scalar lowering does not accept integer literals"

sourceScalarValueId :: Text -> ValueId
sourceScalarValueId name =
  ValueId ("source.value." <> encodeSourceIdentifierComponent name)

-- | Injective ASCII encoding for one source identifier component.
--
-- The conservative LLVM renderer keeps its stable sanitizer for existing
-- runtime/ABI spellings. Source identifiers therefore arrive at that boundary
-- in a form for which the sanitizer is injective and legal.
--
-- ASCII letters and digits keep their spelling. Underscore doubles, so no raw
-- source spelling can imitate the escape introducer. Every other Unicode code
-- point is represented by its decimal scalar value between "_u" and "_".
encodeSourceIdentifierComponent :: Text -> Text
encodeSourceIdentifierComponent = Text.concatMap encodeCharacter
  where
    encodeCharacter character
      | isASCIIAlphaNum character = Text.singleton character
      | character == '_' = "__"
      | otherwise = "_u" <> Text.pack (show (ord character)) <> "_"

    isASCIIAlphaNum character =
      ('a' <= character && character <= 'z')
        || ('A' <= character && character <= 'Z')
        || ('0' <= character && character <= '9')

-- | Final concrete check for the ordinary public compiler path.
verifyConcreteRunnableLLVMNames :: Text -> Either RunnableCompileError ()
verifyConcreteRunnableLLVMNames rendered = do
  let names = concatMap renderedLocalDefinitions (Text.lines rendered)
  forM_ names $ \name ->
    unless (validLLVMUnquotedLocalName name) $
      fragment ("renderer produced an illegal LLVM local identifier: " <> name)
  case firstDuplicateLocalName Set.empty names of
    Nothing -> Right ()
    Just name -> fragment ("renderer produced a duplicate LLVM local identifier: " <> name)

renderedLocalDefinitions :: Text -> [Text]
renderedLocalDefinitions line =
  let stripped = Text.strip line
  in case Text.stripPrefix "%" stripped of
      Just rest ->
        let (name, suffix) = Text.breakOn " = " rest
        in if Text.null suffix then [] else [name]
      Nothing
        | Text.isSuffixOf ":" stripped
        , let name = Text.dropEnd 1 stripped
        , not (Text.null name)
        -> [name]
        | otherwise -> []

validLLVMUnquotedLocalName :: Text -> Bool
validLLVMUnquotedLocalName name =
  case Text.uncons name of
    Nothing -> False
    Just (first, rest) ->
      validLLVMUnquotedLocalStart first && Text.all validLLVMUnquotedLocalRest rest

validLLVMUnquotedLocalStart :: Char -> Bool
validLLVMUnquotedLocalStart character =
  ('a' <= character && character <= 'z')
    || ('A' <= character && character <= 'Z')
    || character == '-'
    || character == '.'
    || character == '$'
    || character == '_'

validLLVMUnquotedLocalRest :: Char -> Bool
validLLVMUnquotedLocalRest character =
  validLLVMUnquotedLocalStart character
    || ('0' <= character && character <= '9')

firstDuplicateLocalName :: Set.Set Text -> [Text] -> Maybe Text
firstDuplicateLocalName _ [] = Nothing
firstDuplicateLocalName seen (name : rest)
  | Set.member name seen = Just name
  | otherwise = firstDuplicateLocalName (Set.insert name seen) rest

defineNamedScalar
  :: Text
  -> ScalarLiteral
  -> ScalarLowerState
  -> Either RunnableCompileError ScalarLowerState
defineNamedScalar name literal state = do
  let valueId = sourceScalarValueId name
  unless (Map.notMember valueId (scalarValues state)) $
    fragment ("Systems scalar value identity is already defined: " <> name)
  Right (appendScalarDefinition name valueId literal state)

defineSyntheticScalar
  :: ScalarLiteral
  -> ScalarLowerState
  -> Either RunnableCompileError (ScalarLowerState, ValueId)
defineSyntheticScalar literal state =
  let (valueId, nextIndex) = freshSyntheticValue state
      advanced = state { scalarSyntheticIndex = nextIndex }
      next = appendScalarDefinition "" valueId literal advanced
  in Right (next, valueId)

freshSyntheticValue :: ScalarLowerState -> (ValueId, Int)
freshSyntheticValue state = choose (scalarSyntheticIndex state)
  where
    choose index =
      let candidate = ValueId ("synthetic.return.value." <> Text.pack (show index))
      in if Map.member candidate (scalarValues state)
          then choose (index + 1)
          else (candidate, index + 1)

appendScalarDefinition
  :: Text
  -> ValueId
  -> ScalarLiteral
  -> ScalarLowerState
  -> ScalarLowerState
appendScalarDefinition sourceName valueId literal state = state
  { scalarBindings =
      if Text.null sourceName
        then scalarBindings state
        else Map.insert sourceName valueId (scalarBindings state)
  , scalarValues = Map.insert valueId scalarValue (scalarValues state)
  , scalarOperations = scalarOperations state <> [OpScalarLiteral valueId literal]
  }
  where
    scalarValue = SystemsValue
      { systemsValueId = valueId
      , systemsValueRole = TypedScalar (scalarLiteralType literal)
      , systemsStorageIdentity = Nothing
      }

verifySourceProjection
  :: RunnableResult
  -> Located Component
  -> SystemsArtifact
  -> Either SourceProjectionError ()
verifySourceProjection result locatedComponent artifact = do
  function <- requireProjectionMain artifact
  blockValue <- requireProjectionEntryBlock function
  case result of
    RunnableUnit -> verifyUnitProjection function blockValue
    RunnableScalar scalarType -> do
      expected <- expectedScalarProjection
        scalarType
        (blockStatements (locatedValue (componentBody (locatedValue locatedComponent))))
      verifyScalarProjection scalarType expected function blockValue

requireProjectionMain :: SystemsArtifact -> Either SourceProjectionError SystemsFunction
requireProjectionMain artifact =
  case Map.toAscList (systemsProgramFunctions (systemsArtifactProgram artifact)) of
    [("main", function)] -> Right function
    entries -> Left (SourceProjectionFunctionSetMismatch (map fst entries))

requireProjectionEntryBlock :: SystemsFunction -> Either SourceProjectionError SystemsBlock
requireProjectionEntryBlock function =
  case Map.toAscList (systemsFunctionBlocks function) of
    [(blockId, blockValue)]
      | blockId == systemsFunctionEntry function -> Right blockValue
    entries -> Left (SourceProjectionBlockSetMismatch (map fst entries))

verifyUnitProjection
  :: SystemsFunction
  -> SystemsBlock
  -> Either SourceProjectionError ()
verifyUnitProjection function blockValue = do
  let scalarIds =
        [ valueId
        | (valueId, value) <- Map.toAscList (systemsFunctionValues function)
        , TypedScalar _ <- [systemsValueRole value]
        ]
      definitions = scalarLiteralDefinitions blockValue
  unless (null scalarIds && Map.null definitions) $
    Left (SourceProjectionScalarValueSetMismatch [] scalarIds)
  unless (systemsBlockTerminator blockValue == TermEnd "return-unit") $
    Left (SourceProjectionUnitTerminatorMismatch (systemsBlockTerminator blockValue))

verifyScalarProjection
  :: ScalarType
  -> ExpectedScalarProjection
  -> SystemsFunction
  -> SystemsBlock
  -> Either SourceProjectionError ()
verifyScalarProjection scalarType expected function blockValue = do
  let definitions = scalarLiteralDefinitions blockValue
      typedValues = Map.fromList
        [ (valueId, actualType)
        | (valueId, value) <- Map.toAscList (systemsFunctionValues function)
        , TypedScalar actualType <- [systemsValueRole value]
        ]
      definitionIds = Map.keysSet definitions
      typedIds = Map.keysSet typedValues
  unless (definitionIds == typedIds) $
    Left (SourceProjectionScalarValueSetMismatch
      (Set.toAscList definitionIds)
      (Set.toAscList typedIds))
  forM_ (Map.toAscList typedValues) $ \(valueId, actualType) ->
    unless (actualType == scalarType) $
      Left (SourceProjectionScalarTypeMismatch valueId scalarType (Just actualType))
  forM_ (Map.toAscList (expectedNamedLiterals expected)) $ \(valueId, expectedLiteral) ->
    case Map.lookup valueId definitions of
      Just actualLiteral | actualLiteral == expectedLiteral -> pure ()
      actual -> Left (SourceProjectionNamedLiteralMismatch valueId expectedLiteral actual)
  case expectedScalarReturn expected of
    ExpectedReturnValue expectedValue -> do
      unless (systemsBlockTerminator blockValue == TermReturnScalar expectedValue) $
        Left (SourceProjectionReturnTargetMismatch
          expectedValue
          (systemsBlockTerminator blockValue))
      rejectUnexpectedDefinitions
        (Map.keysSet (expectedNamedLiterals expected))
        definitions
    ExpectedReturnLiteral expectedLiteral ->
      case systemsBlockTerminator blockValue of
        TermReturnScalar returnedValue -> do
          case Map.lookup returnedValue definitions of
            Just actualLiteral | actualLiteral == expectedLiteral -> pure ()
            _ -> Left (SourceProjectionReturnLiteralMismatch
              expectedLiteral
              (systemsBlockTerminator blockValue))
          let allowed = Set.insert returnedValue
                (Map.keysSet (expectedNamedLiterals expected))
          rejectUnexpectedDefinitions allowed definitions
        other -> Left (SourceProjectionReturnLiteralMismatch expectedLiteral other)
  where
    rejectUnexpectedDefinitions allowed definitions =
      case
        [ (valueId, literal)
        | (valueId, literal) <- Map.toAscList definitions
        , Set.notMember valueId allowed
        ] of
          [] -> pure ()
          (valueId, literal) : _ ->
            Left (SourceProjectionUnexpectedLiteralDefinition valueId literal)

scalarLiteralDefinitions :: SystemsBlock -> Map.Map ValueId ScalarLiteral
scalarLiteralDefinitions blockValue = Map.fromList
  [ (output, literal)
  | OpScalarLiteral output literal <- systemsBlockOps blockValue
  ]

expectedScalarProjection
  :: ScalarType
  -> [Located Statement]
  -> Either SourceProjectionError ExpectedScalarProjection
expectedScalarProjection scalarType = go Map.empty Map.empty
  where
    go _ _ [] = unsupported "scalar source projection has no return"
    go bindings definitions (statement : rest) =
      case locatedValue statement of
        LetStatement patternValue expression ->
          case locatedValue patternValue of
            TuplePattern _ -> unsupported "scalar source projection does not support tuple bindings"
            RecordPattern _ _ -> unsupported "scalar source projection does not support record patterns"
            BindPattern name -> do
              when (Map.member name bindings) $
                unsupported ("duplicate scalar source binding: " <> name)
              case locatedValue expression of
                IntegerExpression value -> do
                  literal <- projectionIntegerLiteral scalarType value
                  let valueId = sourceScalarValueId name
                  go
                    (Map.insert name valueId bindings)
                    (Map.insert valueId literal definitions)
                    rest
                VariableExpression source ->
                  case Map.lookup source bindings of
                    Nothing -> unsupported ("unknown scalar source alias: " <> source)
                    Just sourceValue ->
                      go (Map.insert name sourceValue bindings) definitions rest
                _ -> unsupported "unsupported scalar source binding expression"
        ReturnStatement expression -> do
          unless (null rest) $
            unsupported "scalar source return is not final"
          expectedReturn <- case locatedValue expression of
            VariableExpression name ->
              case Map.lookup name bindings of
                Nothing -> unsupported ("unknown scalar source return: " <> name)
                Just valueId -> Right (ExpectedReturnValue valueId)
            IntegerExpression value ->
              ExpectedReturnLiteral <$> projectionIntegerLiteral scalarType value
            _ -> unsupported "unsupported scalar source return expression"
          Right ExpectedScalarProjection
            { expectedNamedLiterals = definitions
            , expectedScalarReturn = expectedReturn
            }
        ExpressionStatement _ ->
          unsupported "unsupported scalar source expression statement"

projectionIntegerLiteral
  :: ScalarType
  -> Integer
  -> Either SourceProjectionError ScalarLiteral
projectionIntegerLiteral scalarType value = case scalarType of
  ScalarUInt width ->
    let literal = ScalarUIntLiteral width value
    in if scalarLiteralInRange literal
        then Right literal
        else unsupported "scalar source literal is outside its mathematical range"
  ScalarBool -> unsupported "boolean source projection does not accept integer literals"

unsupported :: Text -> Either SourceProjectionError a
unsupported = Left . SourceProjectionUnsupportedSource

runnableLLVMContext
  :: SystemsVerificationContext
  -> LLVMTargetProfile
  -> LLVMVerificationContext
runnableLLVMContext systemsContext target = LLVMVerificationContext
  { llvmSystemsContext = systemsContext
  , llvmExpectedLanguageVersion = llvmTargetLanguageVersion target
  , llvmExpectedToolVersion = llvmTargetToolVersion target
  , llvmExpectedTargetTriple = llvmTargetTripleName target
  , llvmExpectedDataLayout = llvmTargetDataLayout target
  , llvmExpectedRuntimeABIDigest = llvmTargetRuntimeABIDigest target
  , llvmExpectedRuntimeABIProfile = llvmTargetRuntimeABIProfile target
  , llvmAuthorizedStrengthenings = Map.empty
  }

fragment :: Text -> Either RunnableCompileError a
fragment = Left . RunnableFragmentError

mapLeft :: (left -> mapped) -> Either left right -> Either mapped right
mapLeft transform = either (Left . transform) Right
