/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Paper.ForwardDulac

/-!
# Restricting a weighted Dulac expansion in the parameter

Source: manuscript §2.4, lines 257–274, and PROOF_ROUTE Section 2 items 4–5.
The scalar radius, exponent, coefficient, remainder and all constants stay fixed.
-/

@[expose] public section

namespace Hilbert16.ForwardDulac
open Set

/-- A weighted expansion restricts to any parameter subset, with the same constants.
Source: the parameter restrictions in §2.4, lines 257–274.
DAG: G11_WeightedExpansionRestriction. Restrict each pointwise and continuity clause;
use the same remainder. The coefficient-ratio limit restricts along the inclusion of
the product parameter sets, by monotonicity of the neighborhood-within filter.
No openness, compactness or nonemptiness assumption on either set is needed. -/
theorem HasWeightedExpansion.mono {m : ℕ} {P Q : Set (Fin m → ℝ)}
    {nu delta C : (Fin m → ℝ) → ℝ} {corner : (Fin m → ℝ) → ℝ → ℝ}
    {t₀ eta K : ℝ} (H : HasWeightedExpansion P nu delta C corner t₀ eta K)
    (hQP : Q ⊆ P) : HasWeightedExpansion Q nu delta C corner t₀ eta K := by
  refine {
    t₀_pos := H.t₀_pos
    eta_pos := H.eta_pos
    K_pos := H.K_pos
    delta_continuous := H.delta_continuous.mono hQP
    coeff_continuous := H.coeff_continuous.mono hQP
    coeff_pos := fun p hp ↦ H.coeff_pos p (hQP hp)
    map_differentiable := fun p hp ↦ H.map_differentiable p (hQP hp)
    map_continuous := H.map_continuous.mono (prod_mono hQP Subset.rfl)
    derivative_continuous := H.derivative_continuous.mono (prod_mono hQP Subset.rfl)
    remainder := ?_
    coefficient_ratio := fun p hp ↦ (H.coefficient_ratio p (hQP hp)).mono_left
      (nhdsWithin_mono _ (prod_mono hQP hQP)) }
  obtain ⟨e, hed, hec, hedc, heq, heb⟩ := H.remainder
  exact ⟨e, fun p hp ↦ hed p (hQP hp), hec.mono (prod_mono hQP Subset.rfl),
    hedc.mono (prod_mono hQP Subset.rfl),
    fun p hp ↦ heq p (hQP hp), fun p hp ↦ heb p (hQP hp)⟩

end Hilbert16.ForwardDulac
