module SurfaceGrammarPrimitiveGenericKindPilotKernel where

import qualified Prelude

andb :: Prelude.Bool -> Prelude.Bool -> Prelude.Bool
andb b1 b2 =
  case b1 of {
   Prelude.True -> b2;
   Prelude.False -> Prelude.False}

eqb :: Prelude.Bool -> Prelude.Bool -> Prelude.Bool
eqb b1 b2 =
  case b1 of {
   Prelude.True -> b2;
   Prelude.False ->
    case b2 of {
     Prelude.True -> Prelude.False;
     Prelude.False -> Prelude.True}}

data Ascii0 =
   Ascii Prelude.Bool Prelude.Bool Prelude.Bool Prelude.Bool Prelude.Bool 
 Prelude.Bool Prelude.Bool Prelude.Bool

eqb0 :: Ascii0 -> Ascii0 -> Prelude.Bool
eqb0 a b =
  case a of {
   Ascii a0 a1 a2 a3 a4 a5 a6 a7 ->
    case b of {
     Ascii b0 b1 b2 b3 b4 b5 b6 b7 ->
      case case case case case case case eqb a0 b0 of {
                                     Prelude.True -> eqb a1 b1;
                                     Prelude.False -> Prelude.False} of {
                                Prelude.True -> eqb a2 b2;
                                Prelude.False -> Prelude.False} of {
                           Prelude.True -> eqb a3 b3;
                           Prelude.False -> Prelude.False} of {
                      Prelude.True -> eqb a4 b4;
                      Prelude.False -> Prelude.False} of {
                 Prelude.True -> eqb a5 b5;
                 Prelude.False -> Prelude.False} of {
            Prelude.True -> eqb a6 b6;
            Prelude.False -> Prelude.False} of {
       Prelude.True -> eqb a7 b7;
       Prelude.False -> Prelude.False}}}

data String =
   EmptyString
 | String0 Ascii0 String

eqb1 :: String -> String -> Prelude.Bool
eqb1 s1 s2 =
  case s1 of {
   EmptyString ->
    case s2 of {
     EmptyString -> Prelude.True;
     String0 _ _ -> Prelude.False};
   String0 c1 s1' ->
    case s2 of {
     EmptyString -> Prelude.False;
     String0 c2 s2' ->
      case eqb0 c1 c2 of {
       Prelude.True -> eqb1 s1' s2';
       Prelude.False -> Prelude.False}}}

data ConcreteToken =
   TLiteral String
 | TLexical String String

data PilotKind =
   PilotType
 | PilotNat
 | PilotSession
 | PilotMessage
 | PilotEffects

data PilotCarrier =
   PilotInvalid
 | PilotAlias String String PilotKind Prelude.Bool

pilot_kind_literal :: PilotKind -> String
pilot_kind_literal kind =
  case kind of {
   PilotType -> String0 (Ascii Prelude.False Prelude.False Prelude.True
    Prelude.False Prelude.True Prelude.False Prelude.True Prelude.False)
    (String0 (Ascii Prelude.True Prelude.False Prelude.False Prelude.True
    Prelude.True Prelude.True Prelude.True Prelude.False) (String0 (Ascii
    Prelude.False Prelude.False Prelude.False Prelude.False Prelude.True
    Prelude.True Prelude.True Prelude.False) (String0 (Ascii Prelude.True
    Prelude.False Prelude.True Prelude.False Prelude.False Prelude.True
    Prelude.True Prelude.False) EmptyString)));
   PilotNat -> String0 (Ascii Prelude.False Prelude.True Prelude.True
    Prelude.True Prelude.False Prelude.False Prelude.True Prelude.False)
    (String0 (Ascii Prelude.True Prelude.False Prelude.False Prelude.False
    Prelude.False Prelude.True Prelude.True Prelude.False) (String0 (Ascii
    Prelude.False Prelude.False Prelude.True Prelude.False Prelude.True
    Prelude.True Prelude.True Prelude.False) EmptyString));
   PilotSession -> String0 (Ascii Prelude.True Prelude.True Prelude.False
    Prelude.False Prelude.True Prelude.False Prelude.True Prelude.False)
    (String0 (Ascii Prelude.True Prelude.False Prelude.True Prelude.False
    Prelude.False Prelude.True Prelude.True Prelude.False) (String0 (Ascii
    Prelude.True Prelude.True Prelude.False Prelude.False Prelude.True
    Prelude.True Prelude.True Prelude.False) (String0 (Ascii Prelude.True
    Prelude.True Prelude.False Prelude.False Prelude.True Prelude.True
    Prelude.True Prelude.False) (String0 (Ascii Prelude.True Prelude.False
    Prelude.False Prelude.True Prelude.False Prelude.True Prelude.True
    Prelude.False) (String0 (Ascii Prelude.True Prelude.True Prelude.True
    Prelude.True Prelude.False Prelude.True Prelude.True Prelude.False)
    (String0 (Ascii Prelude.False Prelude.True Prelude.True Prelude.True
    Prelude.False Prelude.True Prelude.True Prelude.False) EmptyString))))));
   PilotMessage -> String0 (Ascii Prelude.True Prelude.False Prelude.True
    Prelude.True Prelude.False Prelude.False Prelude.True Prelude.False)
    (String0 (Ascii Prelude.True Prelude.False Prelude.True Prelude.False
    Prelude.False Prelude.True Prelude.True Prelude.False) (String0 (Ascii
    Prelude.True Prelude.True Prelude.False Prelude.False Prelude.True
    Prelude.True Prelude.True Prelude.False) (String0 (Ascii Prelude.True
    Prelude.True Prelude.False Prelude.False Prelude.True Prelude.True
    Prelude.True Prelude.False) (String0 (Ascii Prelude.True Prelude.False
    Prelude.False Prelude.False Prelude.False Prelude.True Prelude.True
    Prelude.False) (String0 (Ascii Prelude.True Prelude.True Prelude.True
    Prelude.False Prelude.False Prelude.True Prelude.True Prelude.False)
    (String0 (Ascii Prelude.True Prelude.False Prelude.True Prelude.False
    Prelude.False Prelude.True Prelude.True Prelude.False) EmptyString))))));
   PilotEffects -> String0 (Ascii Prelude.True Prelude.False Prelude.True
    Prelude.False Prelude.False Prelude.False Prelude.True Prelude.False)
    (String0 (Ascii Prelude.False Prelude.True Prelude.True Prelude.False
    Prelude.False Prelude.True Prelude.True Prelude.False) (String0 (Ascii
    Prelude.False Prelude.True Prelude.True Prelude.False Prelude.False
    Prelude.True Prelude.True Prelude.False) (String0 (Ascii Prelude.True
    Prelude.False Prelude.True Prelude.False Prelude.False Prelude.True
    Prelude.True Prelude.False) (String0 (Ascii Prelude.True Prelude.True
    Prelude.False Prelude.False Prelude.False Prelude.True Prelude.True
    Prelude.False) (String0 (Ascii Prelude.False Prelude.False Prelude.True
    Prelude.False Prelude.True Prelude.True Prelude.True Prelude.False)
    (String0 (Ascii Prelude.True Prelude.True Prelude.False Prelude.False
    Prelude.True Prelude.True Prelude.True Prelude.False) EmptyString))))))}

pilot_tokens :: PilotKind -> [] ConcreteToken
pilot_tokens kind =
  (:) (TLiteral (String0 (Ascii Prelude.False Prelude.False Prelude.True
    Prelude.False Prelude.True Prelude.True Prelude.True Prelude.False)
    (String0 (Ascii Prelude.True Prelude.False Prelude.False Prelude.True
    Prelude.True Prelude.True Prelude.True Prelude.False) (String0 (Ascii
    Prelude.False Prelude.False Prelude.False Prelude.False Prelude.True
    Prelude.True Prelude.True Prelude.False) (String0 (Ascii Prelude.True
    Prelude.False Prelude.True Prelude.False Prelude.False Prelude.True
    Prelude.True Prelude.False) EmptyString))))) ((:) (TLexical (String0
    (Ascii Prelude.True Prelude.False Prelude.False Prelude.True
    Prelude.False Prelude.False Prelude.True Prelude.False) (String0 (Ascii
    Prelude.False Prelude.False Prelude.True Prelude.False Prelude.False
    Prelude.False Prelude.True Prelude.False) (String0 (Ascii Prelude.True
    Prelude.False Prelude.True Prelude.False Prelude.False Prelude.False
    Prelude.True Prelude.False) (String0 (Ascii Prelude.False Prelude.True
    Prelude.True Prelude.True Prelude.False Prelude.False Prelude.True
    Prelude.False) (String0 (Ascii Prelude.False Prelude.False Prelude.True
    Prelude.False Prelude.True Prelude.False Prelude.True Prelude.False)
    (String0 (Ascii Prelude.True Prelude.False Prelude.False Prelude.True
    Prelude.False Prelude.False Prelude.True Prelude.False) (String0 (Ascii
    Prelude.False Prelude.True Prelude.True Prelude.False Prelude.False
    Prelude.False Prelude.True Prelude.False) (String0 (Ascii Prelude.True
    Prelude.False Prelude.False Prelude.True Prelude.False Prelude.False
    Prelude.True Prelude.False) (String0 (Ascii Prelude.True Prelude.False
    Prelude.True Prelude.False Prelude.False Prelude.False Prelude.True
    Prelude.False) (String0 (Ascii Prelude.False Prelude.True Prelude.False
    Prelude.False Prelude.True Prelude.False Prelude.True Prelude.False)
    EmptyString)))))))))) (String0 (Ascii Prelude.False Prelude.False
    Prelude.False Prelude.False Prelude.True Prelude.False Prelude.True
    Prelude.False) (String0 (Ascii Prelude.False Prelude.True Prelude.False
    Prelude.False Prelude.True Prelude.True Prelude.True Prelude.False)
    (String0 (Ascii Prelude.True Prelude.True Prelude.True Prelude.True
    Prelude.False Prelude.True Prelude.True Prelude.False) (String0 (Ascii
    Prelude.False Prelude.True Prelude.False Prelude.False Prelude.False
    Prelude.True Prelude.True Prelude.False) (String0 (Ascii Prelude.True
    Prelude.False Prelude.True Prelude.False Prelude.False Prelude.True
    Prelude.True Prelude.False) EmptyString)))))) ((:) (TLiteral (String0
    (Ascii Prelude.True Prelude.True Prelude.False Prelude.True Prelude.True
    Prelude.False Prelude.True Prelude.False) EmptyString)) ((:) (TLexical
    (String0 (Ascii Prelude.True Prelude.False Prelude.False Prelude.True
    Prelude.False Prelude.False Prelude.True Prelude.False) (String0 (Ascii
    Prelude.False Prelude.False Prelude.True Prelude.False Prelude.False
    Prelude.False Prelude.True Prelude.False) (String0 (Ascii Prelude.True
    Prelude.False Prelude.True Prelude.False Prelude.False Prelude.False
    Prelude.True Prelude.False) (String0 (Ascii Prelude.False Prelude.True
    Prelude.True Prelude.True Prelude.False Prelude.False Prelude.True
    Prelude.False) (String0 (Ascii Prelude.False Prelude.False Prelude.True
    Prelude.False Prelude.True Prelude.False Prelude.True Prelude.False)
    (String0 (Ascii Prelude.True Prelude.False Prelude.False Prelude.True
    Prelude.False Prelude.False Prelude.True Prelude.False) (String0 (Ascii
    Prelude.False Prelude.True Prelude.True Prelude.False Prelude.False
    Prelude.False Prelude.True Prelude.False) (String0 (Ascii Prelude.True
    Prelude.False Prelude.False Prelude.True Prelude.False Prelude.False
    Prelude.True Prelude.False) (String0 (Ascii Prelude.True Prelude.False
    Prelude.True Prelude.False Prelude.False Prelude.False Prelude.True
    Prelude.False) (String0 (Ascii Prelude.False Prelude.True Prelude.False
    Prelude.False Prelude.True Prelude.False Prelude.True Prelude.False)
    EmptyString)))))))))) (String0 (Ascii Prelude.True Prelude.True
    Prelude.False Prelude.True Prelude.False Prelude.False Prelude.True
    Prelude.False) EmptyString)) ((:) (TLiteral (String0 (Ascii Prelude.False
    Prelude.True Prelude.False Prelude.True Prelude.True Prelude.True
    Prelude.False Prelude.False) EmptyString)) ((:) (TLiteral
    (pilot_kind_literal kind)) ((:) (TLiteral (String0 (Ascii Prelude.True
    Prelude.False Prelude.True Prelude.True Prelude.True Prelude.False
    Prelude.True Prelude.False) EmptyString)) ((:) (TLiteral (String0 (Ascii
    Prelude.True Prelude.False Prelude.True Prelude.True Prelude.True
    Prelude.True Prelude.False Prelude.False) EmptyString)) ((:) (TLiteral
    (String0 (Ascii Prelude.True Prelude.False Prelude.True Prelude.False
    Prelude.True Prelude.False Prelude.True Prelude.False) (String0 (Ascii
    Prelude.False Prelude.True Prelude.True Prelude.True Prelude.False
    Prelude.True Prelude.True Prelude.False) (String0 (Ascii Prelude.True
    Prelude.False Prelude.False Prelude.True Prelude.False Prelude.True
    Prelude.True Prelude.False) (String0 (Ascii Prelude.False Prelude.False
    Prelude.True Prelude.False Prelude.True Prelude.True Prelude.True
    Prelude.False) EmptyString))))) ((:) (TLiteral (String0 (Ascii
    Prelude.True Prelude.True Prelude.False Prelude.True Prelude.True
    Prelude.True Prelude.False Prelude.False) EmptyString)) [])))))))))

pilot_token_eqb :: ConcreteToken -> ConcreteToken -> Prelude.Bool
pilot_token_eqb x y =
  case x of {
   TLiteral a ->
    case y of {
     TLiteral b -> eqb1 a b;
     TLexical _ _ -> Prelude.False};
   TLexical a b ->
    case y of {
     TLiteral _ -> Prelude.False;
     TLexical c d -> andb (eqb1 a c) (eqb1 b d)}}

pilot_tokens_eqb :: ([] ConcreteToken) -> ([] ConcreteToken) -> Prelude.Bool
pilot_tokens_eqb xs ys =
  case xs of {
   [] -> case ys of {
          [] -> Prelude.True;
          (:) _ _ -> Prelude.False};
   (:) x rest ->
    case ys of {
     [] -> Prelude.False;
     (:) y rest' -> andb (pilot_token_eqb x y) (pilot_tokens_eqb rest rest')}}

pilot_check :: ([] ConcreteToken) -> PilotCarrier -> Prelude.Bool
pilot_check tokens carrier =
  case carrier of {
   PilotInvalid -> Prelude.False;
   PilotAlias alias binder kind target ->
    andb
      (eqb1 alias (String0 (Ascii Prelude.False Prelude.False Prelude.False
        Prelude.False Prelude.True Prelude.False Prelude.True Prelude.False)
        (String0 (Ascii Prelude.False Prelude.True Prelude.False
        Prelude.False Prelude.True Prelude.True Prelude.True Prelude.False)
        (String0 (Ascii Prelude.True Prelude.True Prelude.True Prelude.True
        Prelude.False Prelude.True Prelude.True Prelude.False) (String0
        (Ascii Prelude.False Prelude.True Prelude.False Prelude.False
        Prelude.False Prelude.True Prelude.True Prelude.False) (String0
        (Ascii Prelude.True Prelude.False Prelude.True Prelude.False
        Prelude.False Prelude.True Prelude.True Prelude.False)
        EmptyString))))))
      (andb
        (eqb1 binder (String0 (Ascii Prelude.True Prelude.True Prelude.False
          Prelude.True Prelude.False Prelude.False Prelude.True
          Prelude.False) EmptyString))
        (andb target (pilot_tokens_eqb tokens (pilot_tokens kind))))}

