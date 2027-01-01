/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Pas.Axis.Matrix
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HPerm
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Grid.Matrix

/-! # Internal ports on types and their variation matrices -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA

/-- The internal type of ports (lens-like projections) from the state type `S` onto `A`. -/
@[internal] def HP (S A : Obj.{0}) : Obj := ★(Port S A)

variable {S A B : Obj.{0}}

/-- The internal function reading the component of a state through the port `x`. -/
@[internal] def hpGet (x : HP S A) : S ⟶ᵢ A := ★(x.get)

instance : CoeFun (HP S A) (fun _ => S → A) :=
  ⟨fun x s => hpGet x s⟩

/-- The state `s` with its component at port `x` replaced by `a`. -/
@[internal] def hpPut (x : HP S A) (s : S) (a : A) : S := ★(x.put s a)

/-- The internal proposition that `f` is unaffected by writes through the port `x`. -/
@[internal] def hpFree (x : HP S A) {T : Obj} (f : S ⟶ᵢ T) : Prop := ★(x.Free f)

/-- The internal proposition that the ports `x` and `y` are orthogonal. -/
@[internal] def hpOrth (x : HP S A) (y : HP S B) : Prop := ★(x.Orth y)

/-- The composite port selecting the part `y` of the component read by `x`. -/
@[internal] def hpSub (x : HP S A) (y : HP A B) : HP S B := ★(x.sub y)

/-- The joint port of two orthogonal ports, onto the product of their components. -/
@[internal] def hpPair (x : HP S A) (y : HP S B) (h : hpOrth x y) :
    HP S (A ×ᵢ B) := ★(x.pair y h)

/-- The port onto the whole state induced by an equivalence `S ≃ A`. -/
@[internal] def hpFull (e : HEquiv S A) : HP S A := ★(Port.full e)

/-- The port onto the first factor of a product. -/
@[internal] def hpFst : HP (A ×ᵢ B) A := ★(Port.fst)

/-- The port onto the second factor of a product. -/
@[internal] def hpSnd : HP (A ×ᵢ B) B := ★(Port.snd)

/-- Internal square integer matrices indexed by `S`. -/
abbrev zMat (S : Obj.{0}) : Obj := HMatrix S S ℤ

/-- The integer matrix on `S` obtained from a state-dependent family of matrices acting on the port
component. -/
@[internal] def hpVary (x : HP S A) (M : S ⟶ᵢ zMat A) : zMat S :=
  ★(x.vary M)

/-- The integer matrix on `S` obtained by letting `M` act on the component at port `x`. -/
@[internal] def hpInf (x : HP S A) (M : zMat A) : zMat S :=
  ★(x.infM M)

lemma hpOrth.symm {x : HP S A} {y : HP S B} : hpOrth x y → hpOrth y x := by
  standardize
  exact Port.Orth.symm

lemma hpSub_apply (x : HP S A) (y : HP A B) (s : S) :
    hpSub x y s = y (x s) := by standardize; rfl

lemma hpPair_apply (x : HP S A) (y : HP S B) (h : hpOrth x y) (s : S) :
    hpPair x y h s = ipair (x s) (y s) := by standardize; rfl

example [HIdx S] [ha : HFinite A] [hb : HFinite B] (x : HP S A) (y : HP S B) (h : hpOrth x y)
    (P : zMat A) (M : S ⟶ᵢ zMat B) (hM : hpFree x M) :
    hpInf x P * hpVary y M = hpVary y M * hpInf x P := by
  standardize with h hM ha hb
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  exact h.vary_comm (Port.free_const P) hM

end OAI.NumberTheory.RankCircuits.Pas
