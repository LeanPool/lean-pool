/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Eng.Routes

/-! # Contracts of the engine -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Eng

open Growth NSA Tally HX HX.Obj Square Square.Curve

variable {z : Station} {I : Type}

namespace Board

open scoped Classical in
/-- Reference outcomes for a game. -/
structure Award [Fintype I] (Q : Board z I) (k : Setup z)
    (m : Scale) (ε lam b τ : ℝˢ) (X Y : k.space.Flag) (x y R : Q.Flags) : Prop where
  box (i) : (R i).box (10 * m.v)
  cost (i) : m.Mod (k.energy (Q.s i) (R i)).val
  near (i) : ((R i).nd (y i)).val ≺ ε
  /-- Solo test. -/
  single (i : I) (T : (z.X (Q.s i)).Flag) (nudge : T.Nudged (R i) (Q.d i / 3)) :
    Q.score k ε lam i (x i) (R i) T ≤ₐ[2] τ + 1000 * Q.blemish k ε i
  /-- Joint test. -/
  pay {E} [Fintype E] (routes : Q.Routes k E) (δ : ℝˢ) (L : Q.Flags)
      (ideal : Q.Ideal ε y L) (echo : Q.Echo k m ε lam b δ X Y y L)
      (T : Q.Flags) (nudge : ∀ i, (T i).Nudged (R i) (Q.d i / 3))
      (close : ∀ i, ((T i).nd (L i)).val ≺ ε) :
    (∑ i, Q.score k ε lam i (x i) (R i) (T i)) + (routes.reward y L).val / ε ^ 2
      ≤ₐ[2] τ + (1 + 100*δ) * Q.h ε * Q.v ε + 1000 * Q.j k ε

end Board

open scoped Classical in
/-- ENG seam. -/
class Engine : Prop where
  award {z : Station} {k : Setup z} {I : Type} [Fintype I] {Q : Board z I}
      {m : Scale} {ε lam b τ : ℝˢ} {a : Slot} {X Y : k.space.Flag}
      {xa ya : (z.X a).Flag} {x y : Q.Flags}
      (valid : Q.Valid k m ε lam b a X Y xa ya x y)
      (pay : AnchorPay k m ε lam τ a xa ya) :
    ∃ R, Q.Award k m ε lam b τ X Y x y R

end OAI.NumberTheory.RankCircuits.SQ.Eng
