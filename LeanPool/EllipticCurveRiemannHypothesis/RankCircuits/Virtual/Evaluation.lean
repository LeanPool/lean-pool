/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Virtual.Tap
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Virtual.Yard

/-!
# Evaluation algebras in a world
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip

variable {K α : Type} [Field K] [Finite α] [Nonempty α] {v : K →+* L} {W : World S v α}
  {z w : Sig S L α}

namespace World

variable (W)

open scoped Classical in
/-- The yard at position `x` whose `High z a` predicate says that `W` taps `z` along the rod at
`S.core x` with level `a`. -/
def yard (x : ℝ) : Yard L (Sig S L α) where
  High z a := W.Tap z (rod (S.core x) a)
  scalar r _ h := W.tap_scalar r (Eventually.of_forall fun _ => h)
  weaken h g := h.lower g
  sub h g := h.sub g
  mul h g := h.mul_rod g
  root n hn h g := h.root n hn g

open scoped Classical in
/-- Evaluable at x (finite height tap). -/
def Eval (x : ℝ) (z : Sig S L α) : Prop :=
  ∃ a, W.Tap z (rod (S.core x) a)

open scoped Classical in
/-- The separation quotient of the bounded part of the yard at `x`. -/
@[implicit_reducible]
def A (x : ℝ) : Type := SeparationQuotient (W.yard x).Part

open scoped Classical in
instance (x) : NormedCommRing (W.A x) := by unfold A; infer_instance

open scoped Classical in
instance (x) : NormedAlgebra L (W.A x) :=
  SeparationQuotient.instNormedAlgebra (E := (W.yard x).Part) L

open SeparationQuotient

open scoped Classical in
/-- The algebra homomorphism from the yard's bounded part to its separation quotient. -/
def point (x) : (W.yard x).Part →ₐ[L] W.A x where
  toFun := SeparationQuotient.mk
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_one' := rfl
  map_zero' := rfl
  commutes' _ := rfl

open scoped Classical in
lemma point_on (x) : Function.Surjective (W.point x) := surjective_mk

open scoped Classical in
lemma norm_point (x q) : ‖W.point x q‖ = ‖q‖ := norm_mk q

open scoped Classical in
lemma norm_unit (x) : ‖(1 : W.A x)‖ ≤ 1 := by
  rw [← map_one (W.point x), W.norm_point]
  exact (W.yard x).unit

open scoped Classical in
lemma ultra (x) (a b : W.A x) : ‖a+b‖ ≤ max ‖a‖ ‖b‖ := by
  obtain ⟨a,rfl⟩ := W.point_on _ a
  obtain ⟨b,rfl⟩ := W.point_on _ b
  rw [← map_add,norm_point,norm_point,norm_point]
  exact (W.yard x).ultra a b

open scoped Classical in
lemma power (x) (a : W.A x) (n : ℕ) (hn : 0 < n) : ‖a^n‖ = ‖a‖^n := by
  obtain ⟨a,rfl⟩ := W.point_on _ a
  rw [← map_pow,norm_point,norm_point]
  exact (W.yard x).power a n hn

open scoped Classical in
instance (x) : IsUltrametricDist (W.A x) := ⟨by
  intro a b c
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm]
  simpa using W.ultra x (a-b) (b-c)⟩

open scoped Classical in
/-- Value, meaningful for evaluable signals. -/
def val (x) (z : Sig S L α) : W.A x :=
  if h : W.Eval x z then W.point x ⟨z,h⟩ else 0

variable {W} {x a : ℝ}

open scoped Classical in
lemma Eval.val (h : W.Eval x z) : W.val x z = W.point x ⟨z,h⟩ := dite_eq_left h

open scoped Classical in
lemma Tap.eval (h : W.Tap z (rod (S.core x) a)) : W.Eval x z := ⟨a,h⟩

open scoped Classical in
lemma Tap.norm_le (h : W.Tap z (rod (S.core x) a)) : ‖W.val x z‖ ≤ exp (-a) := by
  erw [h.eval.val,norm_point]; exact (W.yard x).norm_le h

open scoped Classical in
lemma Eval.tap (h : W.Eval x z) (g : ‖W.val x z‖ < exp (-a)) :
    W.Tap z (rod (S.core x) a) := by
  rw [h.val] at g
  exact (W.yard x).of_lt ((W.norm_point x ⟨z, h⟩).symm.trans_lt g)

variable (W)

open scoped Classical in
lemma exists_eval (x) (a : W.A x) : ∃ z, W.Eval x z ∧ W.val x z = a := by
  obtain ⟨⟨z,hz⟩,rfl⟩ := W.point_on _ a
  exact ⟨z,hz,dite_eq_left hz⟩

open scoped Classical in
lemma eval_zero (x) : W.Eval x 0 := ⟨0,W.tap_zero _⟩

open scoped Classical in
lemma val_zero (x) : W.val x 0 = 0 := by
  rw [(W.eval_zero x).val]; exact map_zero (W.point x)

open scoped Classical in
lemma eval_scalar (x) (r : L) : W.Eval x (algebraMap L _ r) :=
  (W.yard x).bounded.algebraMap_mem _

open scoped Classical in
lemma val_scalar (x) (r : L) : W.val x (algebraMap L _ r) = algebraMap L _ r := by
  rw [(W.eval_scalar x r).val]; exact (W.point x).commutes r

open scoped Classical in
lemma eval_one (x) : W.Eval x 1 := by simpa using W.eval_scalar x 1

open scoped Classical in
lemma val_one (x) : W.val x 1 = 1 := by simpa using W.val_scalar x 1

variable {W}

open scoped Classical in
lemma Eval.add (hz : W.Eval x z) (hw : W.Eval x w) : W.Eval x (z + w) :=
  (W.yard x).bounded.add_mem hz hw

open scoped Classical in
lemma Eval.val_add (hz : W.Eval x z) (hw : W.Eval x w) :
    W.val x (z + w) = W.val x z + W.val x w := by
  rw [(hz.add hw).val, hz.val, hw.val]
  exact map_add (W.point x) ⟨z, hz⟩ ⟨w, hw⟩

open scoped Classical in
lemma Eval.sub (hz : W.Eval x z) (hw : W.Eval x w) : W.Eval x (z - w) :=
  (W.yard x).bounded.sub_mem hz hw

open scoped Classical in
lemma Eval.val_sub (hz : W.Eval x z) (hw : W.Eval x w) :
    W.val x (z - w) = W.val x z - W.val x w := by
  rw [(hz.sub hw).val, hz.val, hw.val]
  exact map_sub (W.point x) ⟨z, hz⟩ ⟨w, hw⟩

open scoped Classical in
lemma Eval.mul (hz : W.Eval x z) (hw : W.Eval x w) : W.Eval x (z * w) :=
  (W.yard x).bounded.mul_mem hz hw

open scoped Classical in
lemma Eval.val_mul (hz : W.Eval x z) (hw : W.Eval x w) :
    W.val x (z * w) = W.val x z * W.val x w := by
  rw [(hz.mul hw).val, hz.val, hw.val]
  exact map_mul (W.point x) ⟨z, hz⟩ ⟨w, hw⟩

open scoped Classical in
lemma Eval.neg (hz : W.Eval x z) : W.Eval x (-z) :=
  (W.yard x).bounded.neg_mem hz

open scoped Classical in
lemma Eval.val_neg (hz : W.Eval x z) : W.val x (-z) = -W.val x z := by
  rw [hz.neg.val, hz.val]
  exact map_neg (W.point x) ⟨z, hz⟩

open scoped Classical in
lemma Eval.smul (hz : W.Eval x z) (r : L) : W.Eval x (r • z) :=
  (W.yard x).bounded.smul_mem hz r

open scoped Classical in
lemma Eval.val_smul (hz : W.Eval x z) (r : L) : W.val x (r • z) = r • W.val x z := by
  rw [(hz.smul r).val,hz.val]
  exact map_smul (W.point x) r ⟨z, hz⟩

open scoped Classical in
lemma Eval.zero_iff (hz : W.Eval x z) :
    W.val x z = 0 ↔ ∀ h, W.Tap z (rod (S.core x) h) :=
  ⟨fun he _ => hz.tap (by rw [he,norm_zero]; positivity), fun g =>
    norm_le_zero_iff.mp (exp_test le_rfl fun a _ => (g a).norm_le)⟩

open scoped Classical in
/-- Evaluability along a segment between evaluable endpoints. -/
lemma Eval.bridge {y t : ℝ} (hx : W.Eval x z) (hy : W.Eval y z) (ht : t ∈ Ioo x y) :
    W.Eval t z := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  let r := (t-x)/(y-x)
  rcases ht with ⟨h1,h2⟩
  exact ⟨(1-r)*a+r*b-1, ha.bridge (p := fun _ => y) (b := fun _ => b) hb
    (Eventually.of_forall fun _ => ⟨r,⟨by cash,by cash⟩,by cash,by cash⟩)⟩

end World
end OAI.NumberTheory.RankCircuits.Virtual
