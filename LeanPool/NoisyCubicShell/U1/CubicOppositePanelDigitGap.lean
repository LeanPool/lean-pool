/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicTwoAdicRadius
public import LeanPool.NoisyCubicShell.U1.CubicOppositePanelDetectorLower
public import LeanPool.NoisyCubicShell.U1.CubicQuadrantOrdinaryRadius

/-! # Cubic Opposite Panel Digit Gap -/

@[expose] public section

namespace U1.N5
open Filter U1.Chi
open scoped Topology PadicInt

noncomputable section

variable (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ)

private def digitGap (B : ℕ) : ℝ :=
  selectedMagnetization u hu hs * ((1 - δ ^ 2) ^ ((2 * B + 1) ^ 2 : ℕ) / 4)

private def centerError (R : ℕ) : ℝ :=
  (629856 * u) ^ (R / 4) / (1 - 629856 * u)

private theorem digitGap_pos (B : ℕ) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) : 0 < digitGap u hu hs δ B :=
  by
  have hb : 0 < 1 - δ ^ 2 := by nlinarith
  exact mul_pos (selectedMagnetization_pos u hu hs) (div_pos (pow_pos hb _) (by norm_num))

include hu hs in
private theorem centerError_tendsto_zero : Tendsto (centerError u) atTop (𝓝 0) :=
  by
  have hdiv : Tendsto (fun R : ℕ => R / 4) atTop atTop :=
    by
    refine tendsto_atTop.mpr fun N => ?_
    filter_upwards [eventually_ge_atTop (4 * N)] with R hR
    omega
  unfold centerError
  have hpower :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ 629856 * u by positivity) hs).comp
          hdiv).div_const
      (1 - 629856 * u)
  simpa only [Function.comp_apply, zero_div] using hpower

private theorem digitGap_le (B R : ℕ) (hR : 0 < R) (hB : 2 ^ multiplicity 2 R ≤ B)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    digitGap u hu hs δ B ≤
      oppositePanelPhysicalRisk R u hu hs δ - (1 - selectedMagnetization u hu hs) / 2 +
        centerError u R :=
  by
  have h := (oppositePanelRisk_lowDigit_lower R (R / 4) (by omega) u hu hs δ hδ₀ hδ₁).2
  change digitGap u hu hs δ (2 ^ multiplicity 2 R) - centerError u R ≤ _ at h
  apply le_trans _ (sub_le_iff_le_add.mp h)
  unfold digitGap
  apply mul_le_mul_of_nonneg_left _ (selectedMagnetization_pos u hu hs).le
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply pow_le_pow_of_le_one (by nlinarith) (by nlinarith)
  exact Nat.pow_le_pow_left (by omega) 2

/-- A fixed upper bound on the lowest nonzero binary place forces a positive
separation from the one-spin risk along any divergent sequence. -/
theorem oppositePanelPhysicalRisk_twoPowerDivisor_tendsto (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {R : ℕ → ℕ} (hR : Tendsto R atTop atTop)
    (hrisk :
      Tendsto (fun n => oppositePanelPhysicalRisk (R n) u hu hs δ) atTop
        (𝓝 ((1 - selectedMagnetization u hu hs) / 2))) :
    Tendsto (fun n => (2 : ℕ) ^ multiplicity 2 (R n)) atTop atTop :=
  by
  refine tendsto_atTop.mpr fun B => ?_
  have hzero :=
    (hrisk.sub
          (tendsto_const_nhds :
            Tendsto (fun _ : ℕ => (1 - selectedMagnetization u hu hs) / 2) atTop
              (𝓝 ((1 - selectedMagnetization u hu hs) / 2)))).add
      ((centerError_tendsto_zero u hu hs).comp hR)
  simp only [sub_self, zero_add] at hzero
  filter_upwards [hR.eventually_ge_atTop 1,
    hzero.eventually (gt_mem_nhds (digitGap_pos u hu hs δ B hδ₀ hδ₁))] with n hn hsmall
  by_contra! hB
  exact (not_lt_of_ge (digitGap_le u hu hs δ B (R n) hn hB.le hδ₀.le hδ₁.le)) hsmall

theorem physicalRisk_limit_of_digit_limit (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (happrox :
      Tendsto
        (fun R : ℕ =>
          oppositePanelPhysicalRisk R u hu hs δ - quadrantPadicRisk u hu hs δ (R : ℤ_[2]))
        atTop (𝓝 0))
    {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) {a : ℤ_[2]}
    (ha : Tendsto (fun n => (R n : ℤ_[2])) atTop (𝓝 a)) :
    Tendsto (fun n => oppositePanelPhysicalRisk (R n) u hu hs δ) atTop
      (𝓝 (quadrantPadicRisk u hu hs δ a)) :=
  by
  have h :=
    (happrox.comp hR).add
      ((quadrantPadicRisk_continuous u hu hs δ hδ₀ hδ₁).continuousAt.tendsto.comp ha)
  rw [zero_add] at h
  exact h.congr fun n => sub_add_cancel _ _

/-- The actual finite-panel separation transfers to each nonzero germ. -/
theorem quadrantPadicRisk_strict_of_physical_approx (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (happrox :
      Tendsto
        (fun R : ℕ =>
          oppositePanelPhysicalRisk R u hu hs δ - quadrantPadicRisk u hu hs δ (R : ℤ_[2]))
        atTop (𝓝 0))
    {a : ℤ_[2]} (ha : a ≠ 0) :
    (1 - selectedMagnetization u hu hs) / 2 < quadrantPadicRisk u hu hs δ a :=
  by
  obtain ⟨s, hnonzero⟩ := exists_twoAdic_nonzero_digit ha
  let R := ordinaryTwoAdicLift a
  have hR := tendsto_ordinaryTwoAdicLift_atTop a
  have hris :=
    physicalRisk_limit_of_digit_limit u hu hs δ hδ₀ hδ₁.le happrox hR
      (tendsto_ordinaryTwoAdicLift_twoAdic a)
  have hlim :=
    (hris.sub
          (tendsto_const_nhds :
            Tendsto (fun _ : ℕ => (1 - selectedMagnetization u hu hs) / 2) atTop
              (𝓝 ((1 - selectedMagnetization u hu hs) / 2)))).add
      ((centerError_tendsto_zero u hu hs).comp hR)
  rw [add_zero] at hlim
  have hbound :
    digitGap u hu hs δ (2 ^ s) ≤
      quadrantPadicRisk u hu hs δ a - (1 - selectedMagnetization u hu hs) / 2 :=
    by
    apply ge_of_tendsto hlim
    filter_upwards [hR.eventually_ge_atTop 1, eventually_ge_atTop s] with j hj hsj
    have hdvd : ¬2 ^ s ∣ R j :=
      by
      rw [← twoAdic_natCast_digit_eq_zero_iff, ordinaryTwoAdicLift_digit a hsj]
      exact hnonzero
    exact
      digitGap_le u hu hs δ (2 ^ s) (R j) hj (twoPowerDivisor_le_of_not_dvd hdvd) hδ₀.le
        hδ₁.le
  linarith [digitGap_pos u hu hs δ (2 ^ s) hδ₀ hδ₁]

/-- Once the zero germ is the unique minimizing one, the nonzero dyadic
germs witness infinitely many values by continuity. -/
theorem quadrantPadicRisk_range_infinite_of_strict (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hstrict :
      ∀ a : ℤ_[2],
        a ≠ 0 → (1 - selectedMagnetization u hu hs) / 2 < quadrantPadicRisk u hu hs δ a) :
    (Set.range (quadrantPadicRisk u hu hs δ)).Infinite :=
  by
  intro hfin
  let q := (1 - selectedMagnetization u hu hs) / 2
  let S := Set.range (quadrantPadicRisk u hu hs δ) \ { q }
  have hclosed : IsClosed S := (hfin.subset Set.sdiff_subset).isClosed
  have hlim :=
    (quadrantPadicRisk_continuous u hu hs δ hδ₀ hδ₁).continuousAt.tendsto.comp
      tendsto_twoAdic_dyadic_zero
  rw [quadrantPadicRisk_zero u hu hs δ hδ₀ hδ₁] at hlim
  have hmem : q ∈ S :=
    hclosed.mem_of_tendsto hlim
      (Eventually.of_forall fun j =>
        by
        have hj : ((2 ^ j : ℕ) : ℤ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
        exact ⟨Set.mem_range_self _, fun h => (hstrict _ hj).ne' h⟩)
  exact hmem.2 rfl

/-- Sufficiency of a diverging lowest binary place follows by continuity once
the actual finite risk has been identified with the profile asymptotically. -/
theorem oppositePanelPhysicalRisk_tendsto_of_twoPowerDivisor_of_physical_approx (hδ₀ : 0 < δ)
    (hδ₁ : δ ≤ 1)
    (happrox :
      Tendsto
        (fun R : ℕ =>
          oppositePanelPhysicalRisk R u hu hs δ - quadrantPadicRisk u hu hs δ (R : ℤ_[2]))
        atTop (𝓝 0))
    {R : ℕ → ℕ} (hR : Tendsto R atTop atTop)
    (hdiv : Tendsto (fun n => (2 : ℕ) ^ multiplicity 2 (R n)) atTop atTop) :
    Tendsto (fun n => oppositePanelPhysicalRisk (R n) u hu hs δ) atTop
      (𝓝 ((1 - selectedMagnetization u hu hs) / 2)) :=
  by
  rw [← quadrantPadicRisk_zero u hu hs δ hδ₀ hδ₁]
  exact
    physicalRisk_limit_of_digit_limit u hu hs δ hδ₀ hδ₁ happrox hR
      (tendsto_twoAdic_natCast_zero_of_twoPowerDivisor hdiv)

end
end U1.N5
