/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.CompactSuperpositionFiniteRegularity

/-!
# Smoothness of compact-coefficient superposition

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 265–267;
`G09A2B1B_CompactCoefficientSuperposition`, steps 3–6. Finite-order regularity of the
operator-valued derivative gives smoothness for arbitrary Banach codomain universes.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff

namespace Hilbert16

/-- Smooth superposition regularity for any lift with the pointwise formula.

Source: compact-coefficient superposition, steps 3–6, expanding §2.4, lines 265–267.
Form the partial derivative coefficient A=DG composed with the state/parameter injection,
then obtain its continuous lift NA. Its codomain (Q×E)→L[R]F automatically lies in a
universe containing Q and E. Thus the finite-order theorem applies to NA at every order,
without a universe restriction on the original F. Composing NA with the fixed bounded
coefficient operator gives a smooth derivative candidate. The uniform remainder criterion
identifies that candidate with fderiv N. The open-domain C-infinity derivative criterion
proves smoothness on the original domain, with no order-dependent shrinking.
-/
theorem compactSuperposition_contDiffOn
    {T Q E F : Type*} [TopologicalSpace T]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (V : Set Q) (hV : IsOpen V) (theta : T → ℝ) (htheta : Continuous theta)
    (hrange : ∀ t, 0 ≤ theta t ∧ theta t ≤ 1)
    (G : (Q × E) × ℝ → F)
    (hG : ContDiffOn ℝ ∞ G ((V ×ˢ univ) ×ˢ univ))
    (N : Q × BoundedContinuousFunction T E → BoundedContinuousFunction T F)
    (hN : ∀ p ∈ V, ∀ y t, N (p, y) t = G ((p, y t), theta t)) :
    ContDiffOn ℝ ∞ N (V ×ˢ univ) := by
  let I : (Q × E) →L[ℝ] ((Q × E) × ℝ) := ContinuousLinearMap.inl ℝ _ _
  let A : (Q × E) × ℝ → (Q × E) →L[ℝ] F :=
    fun z ↦ (fderiv ℝ G z).comp I
  have hU : IsOpen ((V ×ˢ (univ : Set E)) ×ˢ (univ : Set ℝ)) :=
    (hV.prod isOpen_univ).prod isOpen_univ
  have hA : ContDiffOn ℝ ∞ A ((V ×ˢ univ) ×ˢ univ) :=
    (hG.fderiv_of_isOpen hU (by simp)).clm_comp contDiffOn_const
  obtain ⟨NA, hNA, _, _⟩ :=
    continuousCompactSuperposition V hV theta htheta hrange A hA.continuousOn
  obtain ⟨L, hL, _⟩ := boundedCoefficientOperator (T := T) (Q := Q) (E := E) (F := F)
  have hd (z : Q × BoundedContinuousFunction T E) (hz : z.1 ∈ V) :
      HasFDerivAt N (L (NA z)) z := by
    apply compactPath_hasFDerivAt V hV theta hrange G (hG.of_le (by simp)) N hN z hz
    intro a t
    rw [hL, hNA z.1 hz z.2 t]
    rfl
  have hNA_smooth : ContDiffOn ℝ ∞ NA (V ×ˢ univ) :=
    contDiffOn_infty.mpr (fun n ↦ compactSuperposition_contDiffOn_nat
      V hV theta htheta hrange n A (hA.of_le (by simp)) NA hNA)
  have hs : ContDiffOn ℝ ∞ (fun z ↦ L (NA z)) (V ×ˢ univ) :=
    L.contDiff.comp_contDiffOn hNA_smooth
  apply (contDiffOn_infty_iff_fderiv_of_isOpen (hV.prod isOpen_univ)).2
  exact ⟨fun z hz ↦ (hd z hz.1).differentiableAt.differentiableWithinAt,
    hs.congr (fun z hz ↦ (hd z hz.1).fderiv)⟩

end Hilbert16
