/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.NativeDyadic

/-! # Native Experiment -/

@[expose] public section

namespace C200.Physical
open Finset U3
noncomputable section
variable {Z H : Type*} [Fintype Z] [Fintype H] [AddCommGroup Z] [AddCommGroup H]

/-- The full ideal experiment: one uniform held origin and independent endpoint
charges. A score sees that origin (for assessment only) and all signed reports. -/
def experiment (K : ℕ) (p : Z → ℝ) (s : Z → (Fin K → Z) → ℝ) : ℝ :=
  (∑ θ, ∑ z : Fin K → Z, likelihood p z * s θ (fun i => θ - z i)) / Fintype.card Z

/-- Nonnegative weights in the original experiment preserve pointwise bounds. -/
theorem experiment_mono (K : ℕ) (p : Z → ℝ) (hp : ∀ x, 0 ≤ p x)
    {s t : Z → (Fin K → Z) → ℝ} (h : ∀ g y, s g y ≤ t g y) :
    experiment K p s ≤ experiment K p t := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum; intro g _; apply sum_le_sum; intro z _
  exact mul_le_mul_of_nonneg_left (h _ _) (prod_nonneg (fun i _ => hp (z i)))

/-- Additivity holds for arbitrary scores of the same shared set of observations. -/
theorem experiment_add (K : ℕ) (p : Z → ℝ) (s t : Z → (Fin K → Z) → ℝ) :
    experiment K p (fun g y => s g y + t g y) = experiment K p s + experiment K p t := by
  simp [experiment, mul_add, sum_add_distrib, add_div]

/-- Marginalizing complete iid endpoints through P preserves every projected-observation
test, even with a fixed nonzero true held charge. -/
theorem raw_coarsen (K : ℕ) (P : Z →+ H) (p : Z → ℝ) (g : Z)
    (s : (Fin K → H) → ℝ) :
    (∑ z : Fin K → Z, likelihood p z * s (fun i => P (g - z i))) =
    ∑ z : Fin K → H, likelihood (pushLaw p P) z * s (fun i => P g - z i) := by
  classical
  let t := fun z : Fin K → H => s (fun i => P g - z i)
  change (∑ z : Fin K → Z, likelihood p z * s (fun i => P (g - z i))) = ∑ z, _ * t z
  simp only [map_sub]
  change (∑ z : Fin K → Z, likelihood p z * t (P ∘ z)) = _
  rw [← push_expectation (likelihood p) (fun z : Fin K → Z => P ∘ z) t]
  simp only [push_iid, t]

/-- Uniformity under the *native* first-site deletion and correct joint endpoint
pushforward, at the level of every bounded decoding score. -/
theorem experiment_drop (K d : ℕ) (p : G (d + 1) → ℝ) (s : G d → (Fin K → G d) → ℝ) :
    experiment K p (fun g y => s (nativeDrop d g) (nativeDrop d ∘ y)) =
      experiment K (pushLaw p (nativeDrop d)) s := by
  classical
  let P := nativeDrop d
  let f (a : G d) := ∑ z : Fin K → G d, likelihood (pushLaw p P) z * s a (fun i => a - z i)
  have h (g : G (d + 1)) :
     (∑ z : Fin K → G (d + 1), likelihood p z * s (P g) (P ∘ (fun i => g - z i))) = f (P g) :=
     raw_coarsen K P p g (s (P g))
  have hsum : ∑ g : G (d + 1), f (P g) = 2 * ∑ a : G d, f a := by
    rw [← (dyadicPair d).sum_comp (fun g => f (P g)), Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, P, dyadicPair_drop, sum_add_distrib, two_mul]
  have hcard : Fintype.card (G (d + 1)) = Fintype.card (G d) * 2 := by
    rw [← Fintype.card_congr (dyadicPair d), Fintype.card_prod, Fintype.card_bool]
  change (∑ g : G (d + 1), ∑ z : Fin K → G (d + 1), likelihood p z * s (P g) (P ∘ (fun i => g - z
    i))) /
    Fintype.card (G (d + 1)) = (∑ g : G d, f g) / Fintype.card (G d)
  simp_rw [h]
  rw [hsum, hcard]; push_cast; ring
end
end C200.Physical
