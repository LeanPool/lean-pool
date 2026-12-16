/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Final.Little
public import LeanPool.FPPFluctuations.Slab.Defs
import LeanPool.FPPFluctuations.Final.NewMax
import LeanPool.FPPFluctuations.Flat.Competitor
import LeanPool.FPPFluctuations.Record.Basic

/-! # The slab lower bound contradicts vanishing normalized variance -/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter Topology Set
open FPPFluctuations.Strip FPPFluctuations.Record FPPFluctuations.Shift
open FPPFluctuations.Exp FPPFluctuations.Flat FPPFluctuations.Slab
open scoped ENNReal

namespace FPPFluctuations.Final

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

private theorem flat_normalized_variance_ge_of_slab (X : Setting.{u} 1) {m M s B c p : ℝ}
    (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    (hs : 1 ≤ s) (hB : 0 < B) (hc : 0 < c) (hp : 0 < p)
    (hmean : s ≤ ∫ ω, flatRV X M s 0 ω ∂X.P)
    {E : Set X.Ω} (hE : MeasurableSet[X.info (rectE1 s (B * wScale X s))] E)
    (hprob : ENNReal.ofReal p ≤ X.P E)
    (hfast : ∀ᵐ ω ∂X.P, ω ∈ E →
      X.setTime M (rectE1 s (B * wScale X s)) ω 0 (s • e₁) ≤ s - c * envelope X s) :
    p * c ^ 2 ≤
      (∫ ω, (flatRV X M s 0 ω - ∫ ξ, flatRV X M s 0 ξ ∂X.P) ^ 2 ∂X.P) /
        envelope X s ^ 2 := by
  let Q := envelope X s
  let F := flatRV X M s 0
  let e := ∫ ξ, F ξ ∂X.P
  have hQ : 0 < Q := (Real.rpow_pos_of_pos (zero_lt_one.trans_le hs) _).trans_le
    (trialScale_envelope X hs).2.1
  have hE' : MeasurableSet E := X.info_le _ E hE
  have hprob' : p ≤ X.P.real E := by
    rw [measureReal_def, ← ENNReal.toReal_ofReal hp.le]
    exact ENNReal.toReal_mono (measure_ne_top _ _) hprob
  have hF := memLp_flatRV_final X hm hX hs 0 2
  have hI : Integrable (fun ω => (F ω - e) ^ 2) X.P := (hF.sub (memLp_const e)).integrable_sq
  have hIe : Integrable (E.indicator fun _ : X.Ω => (c * Q) ^ 2) X.P :=
    (integrable_const _).indicator hE'
  have hle : (∫ ω, E.indicator (fun _ : X.Ω => (c * Q) ^ 2) ω ∂X.P) ≤
      ∫ ω, (F ω - e) ^ 2 ∂X.P := by
    refine integral_mono_ae hIe hI ?_
    filter_upwards [hfast] with ω hω
    by_cases hw : ω ∈ E
    · rw [indicator_of_mem hw]
      have hFw : F ω ≤ s - c * Q :=
        (flatRV_le_setTime_rectE1 X (fun ω x => (hX ω x).2) ω
          (zero_lt_one.trans_le hs) (mul_nonneg hB.le (Real.sqrt_nonneg _))).trans (hω hw)
      have hd : c * Q ≤ e - F ω := by
        change s ≤ e at hmean
        linarith only [hFw, hmean]
      rw [← neg_sub, neg_sq]
      exact pow_le_pow_left₀ (mul_nonneg hc.le hQ.le) hd 2
    · rw [indicator_of_notMem hw]
      exact sq_nonneg _
  rw [integral_indicator_const _ hE', smul_eq_mul] at hle
  apply (le_div_iff₀ (sq_pos_of_pos hQ)).mpr
  change p * c ^ 2 * Q ^ 2 ≤ _
  rw [mul_assoc, ← mul_pow]
  exact (mul_le_mul_of_nonneg_right hprob' (sq_nonneg _)).trans hle

/-- **Contradiction** (l.806), conditional on (flatinc) and the FLAT-1 and slab conclusions. -/
theorem qScale_le_rpow_of_flatinc_of_flat_of_slab (m M : ℝ) (X : Setting.{u} 1)
    (hnorm : X.IsNormalized) (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    (hinc : ∃ C : ℝ, ∀ n : ℝ, 1 ≤ n → ∀ a b : ℝ,
      ∫ ω, (flatRV X M n a ω - flatRV X M n b ω) ^ 2 ∂X.P ≤ C * (1 + |a - b|))
    (hmean : ∀ n : ℝ, 1 ≤ n → n ≤ ∫ ω, flatRV X M n 0 ω ∂X.P)
    (hfour : ∃ C n₀ : ℝ, ∀ n : ℝ, n₀ ≤ n → IsRecord X n →
      ∫ ω, (flatRV X M n 0 ω - n) ^ 4 ∂X.P ≤ (C * envelope X n) ^ 4)
    (hescape : ∃ C c₀ H₀ : ℝ, 0 < c₀ ∧ ∀ H : ℝ, H₀ ≤ H → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℝ,
      ∀ n : ℝ, n₀ ≤ n → IsRecord X n → ∀ a : ℝ,
        X.P (flatEscape X M n a (H * wScale X n)) ≤
          ENNReal.ofReal (C * Real.exp (-(c₀ * H ^ 2)) + ε))
    (hslab : ∃ B₁ c₁ p₁ s₀ : ℝ, 0 < B₁ ∧ 0 < c₁ ∧ 0 < p₁ ∧ ∀ s : ℝ, s₀ ≤ s → IsRecord X s →
      ∃ E : Set X.Ω, MeasurableSet[X.info (rectE1 s (B₁ * wScale X s))] E ∧
        ENNReal.ofReal p₁ ≤ X.P E ∧
        ∀ᵐ ω ∂X.P, ω ∈ E →
          X.setTime M (rectE1 s (B₁ * wScale X s)) ω 0 (s • e₁) ≤ s - c₁ * envelope X s) :
    ∃ C : ℝ, ∀ s : ℝ, 1 ≤ s → qScale X s ≤ C * s ^ ((1 : ℝ) / 3) := by
  by_contra hunb
  obtain ⟨n, hn, hrec, _, hbig⟩ :=
    exists_newMax_seq X (fun ω x => (hX ω x).2) hunb
  obtain ⟨B, c, p, s₀, hB, hc, hp, hsl⟩ := hslab
  have hlim := tendsto_variance_flatRV_div_of_flatinc_of_flat m M X hnorm hm hX
    hinc hfour hescape n hn hrec hbig
  have he : ∀ᶠ _k : ℕ in atTop, False := by
    filter_upwards [hn.eventually_ge_atTop s₀,
      hlim.eventually (gt_mem_nhds (show 0 < p * c ^ 2 by positivity))] with k hk hlt
    obtain ⟨E, hE, hprob, hfast⟩ := hsl (n k) hk (hrec k)
    exact (not_lt_of_ge (flat_normalized_variance_ge_of_slab X hm hX (hrec k).1
      hB hc hp (hmean _ (hrec k).1) hE hprob hfast)) hlt
  obtain ⟨_, hfalse⟩ := Filter.Eventually.exists he
  exact hfalse

end FPPFluctuations.Final
