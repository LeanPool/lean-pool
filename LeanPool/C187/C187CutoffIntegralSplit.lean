/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187BrownianCutoffLimit

/-! Exact integral splitting for the simultaneous trap and signed pair cutoff. -/

@[expose] public section

open MeasureTheory Set

namespace C187.PassB

/-- Subtracting the bounded signed physical cutoff from the clipped trap
with the full pair term leaves exactly the discarded signed pair tail. -/
theorem trap_pair_cutoff_integral_split {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {U V f : X → ℝ} (hU : Measurable U) (hV : Measurable V) (hU0 : ∀ x, 0 ≤ U x)
    (hf : Integrable f μ) (hVf : Integrable (fun x => V x * f x) μ)
    (g : ℝ) (n : ℕ) :
    ((∫ x, min (U x) n * f x ∂μ) + g * (∫ x, V x * f x ∂μ)) -
      (∫ x, signedTrapPairCutoff U V g n x * f x ∂μ) =
        g * (∫ x in {x | (n : ℝ) < |V x|}, V x * f x ∂μ) := by
  let A : Set X := {x | (n : ℝ) < |V x|}
  let p (x : X) := V x * f x
  let minU (x : X) := min (U x) n
  let c (x : X) := minU x * f x + g * Aᶜ.indicator p x
  have hA : MeasurableSet A := measurableSet_lt measurable_const (continuous_abs.measurable.comp hV)
  have hUbounded (x : X) : ‖minU x‖ ≤ (n : ℝ) := by
    exact (Real.norm_of_nonneg (le_min (hU0 x) (Nat.cast_nonneg n))) ▸ min_le_right (U x) (n : ℝ)
  have hmin : Measurable minU := hU.min measurable_const
  have hi : Integrable (fun x => minU x * f x) μ :=
    ((hf.mul_bdd (c := (n : ℝ)) hmin.aestronglyMeasurable (ae_of_all _ hUbounded)).congr
      (ae_of_all _ fun x => mul_comm (f x) (minU x)))
  have hInt : (∫ x, signedTrapPairCutoff U V g n x * f x ∂μ) = ∫ x, c x ∂μ := by
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    change (minU x + g * (if |V x| ≤ (n : ℝ) then V x else 0)) * f x =
      minU x * f x + g * Aᶜ.indicator p x
    by_cases ht : |V x| ≤ (n : ℝ)
    · have hAc : x ∈ Aᶜ := fun h => (not_lt_of_ge ht) h
      rw [ite_eq_left ht, indicator_of_mem hAc]
      unfold p
      ring
    · have hAc : x ∉ Aᶜ := fun h => h (lt_of_not_ge ht)
      rw [ite_eq_right ht, indicator_of_notMem hAc]
      ring
  have hc : (∫ x, c x ∂μ) = (∫ x, minU x * f x ∂μ) + g * ∫ x in Aᶜ, p x ∂μ := by
    unfold c
    rw [integral_add hi ((hVf.indicator hA.compl).const_mul g), integral_const_mul,
      integral_indicator hA.compl]
  have hp : (∫ x in A, p x ∂μ) + ∫ x in Aᶜ, p x ∂μ = ∫ x, p x ∂μ :=
    integral_add_compl hA hVf
  change ((∫ x, minU x * f x ∂μ) + g * (∫ x, p x ∂μ)) -
      (∫ x, signedTrapPairCutoff U V g n x * f x ∂μ) = g * (∫ x in A, p x ∂μ)
  rw [hInt, hc, ← hp]
  ring

end C187.PassB
