/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Frank Koppens
-/

/- Lean Pool ported this file to its pinned dependencies and module paths. -/

module

public import Mathlib.Analysis.Normed.Algebra.Spectrum

/-!
# Interval bounds for the real spectrum of a nonnegative element

The real spectrum of a nonnegative element of a normed ℝ-algebra lies in `Icc 0 (‖a‖ * ‖1‖)`,
or in `Icc 0 ‖a‖` when `‖1‖ = 1`.
-/

variable {𝕜 : Type*} {A : Type*}

@[expose] public section

namespace spectrum

section SpectrumCompact

variable [NormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]

/-- For a nonnegative element `a` of a normed ℝ-algebra, the real spectrum of `a` lies in
`Icc 0 (‖a‖ * ‖(1 : A)‖)`. Combines `spectrum_nonneg_of_nonneg` (for the lower bound) with
`norm_le_norm_of_mem` (for the upper bound). No `NormOneClass` hypothesis. -/
theorem subset_Icc_norm_mul_of_nonneg [NormedAlgebra ℝ A] [PartialOrder A]
    [NonnegSpectrumClass ℝ A] {a : A} (ha : 0 ≤ a) :
    spectrum ℝ a ⊆ Set.Icc 0 (‖a‖ * ‖(1 : A)‖) := fun k hk ↦ by
  have h_nonneg : 0 ≤ k := spectrum_nonneg_of_nonneg ha hk
  refine ⟨h_nonneg, ?_⟩
  calc k = ‖k‖ := (Real.norm_of_nonneg h_nonneg).symm
    _ ≤ ‖a‖ * ‖(1 : A)‖ := by
      rcases subsingleton_or_nontrivial A with h | h
      · rw [spectrum.of_subsingleton] at hk
        exact hk.elim
      · exact (norm_le_norm_of_mem hk).trans
          (le_mul_of_one_le_right (norm_nonneg _) (one_le_norm_one A))

/-- For a nonnegative element `a` of a normed ℝ-algebra, the real spectrum
of `a` lies in `Icc 0 ‖a‖`. Combines `spectrum_nonneg_of_nonneg` (for the lower bound) with
`norm_le_norm_of_mem` (for the upper bound). -/
theorem subset_Icc_norm_of_nonneg [NormedAlgebra ℝ A] [PartialOrder A]
    [NonnegSpectrumClass ℝ A] {a : A} (ha : 0 ≤ a) :
    spectrum ℝ a ⊆ Set.Icc 0 ‖a‖ := fun k hk ↦ by
  have h_nonneg : 0 ≤ k := spectrum_nonneg_of_nonneg ha hk
  refine ⟨h_nonneg, ?_⟩
  calc k = ‖k‖ := (Real.norm_of_nonneg h_nonneg).symm
    _ ≤ ‖a‖ := norm_le_norm_of_mem hk

end SpectrumCompact

end spectrum
