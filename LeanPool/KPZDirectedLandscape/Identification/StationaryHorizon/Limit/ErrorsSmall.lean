/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.AirySheetErrorsAsymptoticallySmall

/-! # The coupling errors tend to zero uniformly on compacts in probability

DOV Theorem 1.3 gives `E a^{‖o_N|_K‖^{3/2}} → 1` for some `a > 1`. By Markov's inequality this
forces `P(sup_K |o_N| ≥ δ) → 0` for every `δ > 0`. -/

public section

open MeasureTheory Filter
open scoped Topology

namespace KPZIdentification.StationaryHorizon

open PathLaws.DL.Draft

/-- Uniform smallness on a compact set in probability. -/
theorem errors_small {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {o : ℕ → Ω → C(ℝ × ℝ, ℝ)} (h : AirySheetErrorsAsymptoticallySmall μ o)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, μ {w | ∃ p ∈ K, δ ≤ |o n w p|} ≤ ENNReal.ofReal ε := by
  obtain ⟨a, ha, hint, hlim⟩ := h.2 K hK
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  set c : ℝ := a ^ (δ ^ ((3 : ℝ) / 2)) with hc_def
  have hc : 1 < c := Real.one_lt_rpow ha (by positivity)
  have hw1 (f : C(ℝ × ℝ, ℝ)) : 1 ≤ airySheetErrorWeight K hK a ha f :=
    Real.one_le_rpow ha.le (Real.rpow_nonneg (norm_nonneg _) _)
  have hsub (n : ℕ) : {w | ∃ p ∈ K, δ ≤ |o n w p|} ⊆
      {w | c - 1 ≤ airySheetErrorWeight K hK a ha (o n w) - 1} := by
    rintro w ⟨p, hp, hpδ⟩
    have hle : δ ≤ ‖(o n w).restrict K‖ := by
      refine hpδ.trans ?_
      have := ContinuousMap.norm_coe_le_norm ((o n w).restrict K) ⟨p, hp⟩
      simpa [Real.norm_eq_abs] using this
    have h32 : δ ^ ((3 : ℝ) / 2) ≤ ‖(o n w).restrict K‖ ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow hδ.le hle (by norm_num)
    change c - 1 ≤ a ^ (‖(o n w).restrict K‖ ^ ((3 : ℝ) / 2)) - 1
    linarith [Real.rpow_le_rpow_of_exponent_le ha.le h32]
  have hev : ∀ᶠ n in atTop, ∫ w, airySheetErrorWeight K hK a ha (o n w) ∂μ < 1 + ε * (c - 1) :=
    hlim.eventually (gt_mem_nhds (by nlinarith))
  filter_upwards [hint, hev] with n hn hlt
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (f := fun w => airySheetErrorWeight K hK a ha (o n w) - 1)
    (Eventually.of_forall fun w => by simp only [Pi.zero_apply]; linarith [hw1 (o n w)])
    (hn.sub (integrable_const 1)) (c - 1)
  rw [integral_sub hn (integrable_const 1), integral_const, probReal_univ, smul_eq_mul,
    mul_one] at hmk
  have hreal : μ.real {w | c - 1 ≤ airySheetErrorWeight K hK a ha (o n w) - 1} ≤ ε := by
    by_contra hcon
    push Not at hcon
    nlinarith
  calc μ {w | ∃ p ∈ K, δ ≤ |o n w p|}
      ≤ μ {w | c - 1 ≤ airySheetErrorWeight K hK a ha (o n w) - 1} := measure_mono (hsub n)
    _ = ENNReal.ofReal (μ.real {w | c - 1 ≤ airySheetErrorWeight K hK a ha (o n w) - 1}) :=
        (ofReal_measureReal).symm
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hreal

end KPZIdentification.StationaryHorizon
