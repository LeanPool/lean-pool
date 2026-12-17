/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200BinaryHellinger
public import LeanPool.ConservedThermalRegister.SpatialLimit
public import LeanPool.ConservedThermalRegister.C200AreaSelect

/-! # Entropy ledgers for an observed finite word and the native two-lift origin -/

@[expose] public section

namespace C200.Physical
open U3 Finset
noncomputable section
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
/-- Unnormalized residual entropy over a finite row of posterior weights, without division
by a possibly zero observation mass. Row entropy of a zero-mass fiber is automatically zero.
-/
def rowH (f : X → ℝ) : ℝ :=
  Hfin f - bitTerm (∑ x, f x)
/-- A mixture of nonnegative rows cannot decrease unnormalized posterior entropy. -/
theorem rowH_add (f g : X → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    rowH f + rowH g ≤ rowH (fun x => f x + g x) :=
  by
  have m := mix_fiber univ f g hf hg
  simp only [binaryFiber, sum_sub_distrib, sum_add_distrib] at m
  unfold rowH Hfin; rw [sum_add_distrib]; linarith
private theorem rowH_sum {I : Type*} (s : Finset I) (f : I → X → ℝ) (hf : ∀ i x, 0 ≤ f i x) :
    ∑ i ∈ s, rowH (f i) ≤ rowH (fun x => ∑ i ∈ s, f i x) := by
  classical
    induction s using Finset.induction_on with
  | empty => simp [rowH, Hfin, bitTerm]
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact
      (add_le_add (le_refl (rowH (f i))) ih).trans
        (rowH_add _ _ (hf i) (fun x => sum_nonneg (fun i _ => hf i x)))
/-- Conditioning on a coarser observation can only increase the residual row entropy;
the coarse law is the actual pushforward, not an independent draw or a prior. -/
theorem rowH_coarsen (f : Y → X → ℝ) (hf : ∀ y x, 0 ≤ f y x) (v : Y → Z) :
    ∑ y, rowH (f y) ≤ ∑ z, rowH (fun x => pushLaw (fun y => f y x) v z) := by
  classical
  have repl (y : Y) : rowH (f y) = ∑ z : Z, rowH (fun x => if v y = z then f y x else 0) :=
    by
    symm; rw [sum_eq_single (v y)]
    · simp
    · intro b _ ne; simp [Ne.symm ne, rowH, Hfin, bitTerm]
    · simp
  calc
    _ = ∑ y, ∑ z : Z, rowH (fun x => if v y = z then f y x else 0) :=
      sum_congr rfl (fun y _ => repl y)
    _ = _ := sum_comm
    _ ≤ _ := by
      apply sum_le_sum; intro z _
      exact
        rowH_sum univ _
          (fun y x => by
            split <;>
              first
              | exact hf y x
              | exact le_rfl)
/-- Disintegrate the actual finite joint into one entropy row per observed report word. -/
theorem joint_row (d K : ℕ) (p : G d → ℝ) :
    originGiven p K = ∑ y : Fin K → G d, rowH (fun a => latentJoint p a y) :=
  by
  unfold originGiven blockH latentH Hfin rowH
  rw [Fintype.sum_prod_type, sum_comm, sum_sub_distrib]; rfl
/-- Full finite origin conditional on all K observed charges, as the sum of nonnegative
binary posterior fibers obtained by splitting along the actual native dyadicPair. -/
theorem posterior_split (d K : ℕ) (p : G (d + 1) → ℝ) :
    originGiven p K =
      (∑ y : Fin K → G (d + 1),
          rowH
            (fun a : G d =>
              latentJoint p (dyadicPair d (a, false)) y +
                latentJoint p (dyadicPair d (a, true)) y)) +
        ∑ y : Fin K → G (d + 1),
          ∑ a : G d,
            binaryFiber (latentJoint p (dyadicPair d (a, false)) y)
              (latentJoint p (dyadicPair d (a, true)) y) :=
  by
  rw [joint_row, ← sum_add_distrib]; apply sum_congr rfl; intro y _
  let f := fun g : G (d + 1) => latentJoint p g y
  have de := dropEntropySplit d f
  have e :
    pushLaw f (nativeDrop d) = fun a =>
      f (dyadicPair d (a, false)) + f (dyadicPair d (a, true)) :=
    funext (dropAtom d f)
  have mass : (∑ g, f g) = ∑ a, (f (dyadicPair d (a, false)) + f (dyadicPair d (a, true))) :=
    by rw [← (dyadicPair d).sum_comp f, Fintype.sum_prod_type]; simp [add_comm]
  change rowH f = rowH (fun a => f (dyadicPair d (a, false)) + f (dyadicPair d (a, true))) + _
  unfold rowH; rw [de, e, mass]; ring
end
end C200.Physical
