/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.GaussC

/-! # Hempel's bound with some constant

`1 / (|z| (C + |log |z||)) ≤ λ(z)` for `λ` the hyperbolic density of `ℂ ∖ {0, 1}` and a constant
`C > 0`: near `0` by the cusp chart (`Gauss.additive`), near `∞` by the symmetry `z ↦ 1/z`, near
`1` again by the cusp chart, elsewhere by compactness.
`Cusp.HempelBound` is the same statement with the explicit constant `Γ(1/4)⁴ / 4π²`. -/

@[expose] public section

open Set Filter Topology Metric Complex

namespace MLC.Gauss
open MLC.Cusp

/-- Hempel's bound with some constant -/
def HempelSome : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z ≠ 0 → z ≠ 1 → 1 / (‖z‖ * (C + |Real.log ‖z‖|)) ≤ lam {0, 1}ᶜ z

theorem hempel (hU : CoverFacts.PlaneUnif) : HempelSome := by
  set E : Set ℂ := {0, 1} with hEd
  have hE : E.Finite := pair_finite
  have hEn : E.Nontrivial := pair_nontrivial
  have hmem : ∀ z : ℂ, z ∉ E ↔ z ≠ 0 ∧ z ≠ 1 := fun z => by simp [hEd]
  -- `T z = 1/(λ(z) |z|)` is to be bounded by `C + |log |z||`
  set T : ℂ → ℝ := fun z => 1 / (lam Eᶜ z * ‖z‖) with hT
  have hsym : ∀ z, z ∉ E → T z = T z⁻¹ := fun z hz => by
    have h1 := lam_inv hE.isClosed hE.isClosed (e₀ := 0) (by simp [hEd]) (by simp [hEd])
        (fun z hz => by simp [hEd]) hz
    rw [sub_zero] at h1
    have h2 := norm_pos_iff.2 ((hmem z).1 hz).1
    simp only [hT, h1, norm_inv]; congr 1; field_simp
  obtain ⟨C0, h0⟩ := additive hU hE hEn (show (0 : ℂ) ∈ E by simp [hEd])
  obtain ⟨C1, h1⟩ := additive hU hE hEn (show (1 : ℂ) ∈ E by simp [hEd])
  simp only [sub_zero] at h0
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h0 h1
  obtain ⟨r, hr, h0⟩ := h0
  obtain ⟨s, hs, h1⟩ := h1
  set s' := min s (1 / 2) with hs'
  have hs0 : 0 < s' := lt_min hs (by norm_num)
  -- near `1`
  have b1 : ∀ z : ℂ, z ≠ 1 → ‖z - 1‖ < s' → T z ≤ 2 * (|C1| + 1) := fun z hz hzs => by
    have a1 := h1 (y := z) (by rw [dist_eq_norm]; exact hzs.trans_le (min_le_left _ _)) hz
    have a2 : ‖z - 1‖ < 1 / 2 := hzs.trans_le (min_le_right _ _)
    have a3 := norm_pos_iff.2 (sub_ne_zero.2 hz)
    have a4 : 1 / 2 ≤ ‖z‖ := by
      have := norm_sub_norm_le (1 : ℂ) z
      rw [norm_one, norm_sub_rev] at this; linarith
    have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at a4; linarith
    have hl := (lam_facts hU hE hEn ((hmem z).2 ⟨hz0, hz⟩)).1
    have a5 : ‖z - 1‖ * |Real.log ‖z - 1‖| ≤ 1 := by
      have := Real.abs_log_mul_self_lt ‖z - 1‖ a3 (by linarith)
      rw [abs_mul, abs_of_pos a3] at this; linarith
    have a6 : 1 / lam Eᶜ z ≤ |C1| + 1 := by
      have e : 1 / lam Eᶜ z = 1 / (lam Eᶜ z * ‖z - 1‖) * ‖z - 1‖ := by field_simp
      rw [e]
      calc _ ≤ (C1 + |Real.log ‖z - 1‖|) * ‖z - 1‖ := by gcongr
        _ = C1 * ‖z - 1‖ + ‖z - 1‖ * |Real.log ‖z - 1‖| := by ring
        _ ≤ |C1| * 1 + 1 := add_le_add (mul_le_mul (le_abs_self _) (by linarith) a3.le (abs_nonneg
            _)) a5
        _ = _ := by ring
    have e : T z = 1 / lam Eᶜ z * (1 / ‖z‖) := by simp only [hT]; field_simp
    rw [e, mul_comm 2]
    have a7 : 1 / ‖z‖ ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    gcongr
  -- the compact rest
  set r' := min r 1 with hr'
  have hr0 : 0 < r' := lt_min hr one_pos
  set Q : Set ℂ := (closedBall 0 (1 / r') ∩ {z | r' ≤ ‖z‖}) ∩ {z | s' ≤ ‖z - 1‖} with hQd
  have hQ : IsCompact Q := ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const
      continuous_norm)).inter_right (isClosed_le continuous_const (by fun_prop))
  have hQE : ∀ z ∈ Q, z ∉ E := fun z hz => (hmem z).2 ⟨fun h => by
    have := hz.1.2; rw [h, mem_ofPred_eq, norm_zero] at this; linarith, fun h => by
    have := hz.2; rw [h, mem_ofPred_eq, sub_self, norm_zero] at this; linarith⟩
  have hTc : ContinuousOn T Q := fun z hz => by
    have hzE := hQE z hz
    have h2 : (fun y => Real.exp (Real.log (lam Eᶜ y))) =ᶠ[𝓝 z] lam Eᶜ := by
      filter_upwards [hE.isClosed.isOpen_compl.mem_nhds hzE] with y hy
      rw [Real.exp_log (lam_facts hU hE hEn hy).1]
    have h3 : ContinuousAt (lam Eᶜ) z := (lam_facts hU hE hEn hzE).2.2.1.continuousAt.rexp.congr h2
    exact (continuousAt_const.div (h3.mul continuous_norm.continuousAt) (mul_ne_zero (lam_facts hU
        hE hEn hzE).1.ne' (norm_ne_zero_iff.2 ((hmem z).1 hzE).1))).continuousWithinAt
  obtain ⟨B, hB⟩ := hQ.exists_bound_of_continuousOn hTc
  set C := |C0| + 2 * (|C1| + 1) + |B| with hC
  have hC0 : 0 < C := by
    have := abs_nonneg C0
    have := abs_nonneg C1
    have := abs_nonneg B
    linarith
  have hsmall : ∀ z, z ∉ E → ‖z‖ < r' → T z ≤ C + |Real.log ‖z‖| := fun z hz hzr => by
    have := h0 (y := z) (by rw [dist_zero_right]; exact hzr.trans_le (min_le_left _ _))
        ((hmem z).1 hz).1
    have := le_abs_self C0; have := abs_nonneg C1; have := abs_nonneg B
    simp only [hT]; linarith
  have key : ∀ z, z ∉ E → T z ≤ C + |Real.log ‖z‖| := fun z hz => by
    have hz0 := norm_pos_iff.2 ((hmem z).1 hz).1
    by_cases c1 : ‖z‖ < r'
    · exact hsmall z hz c1
    by_cases c2 : 1 / r' < ‖z‖
    · have h3 := hsmall z⁻¹ ((hmem _).2 ⟨inv_ne_zero ((hmem z).1 hz).1, fun h => ((hmem z).1 hz).2
        (inv_eq_one.1 h)⟩) (by
        rw [norm_inv, inv_eq_one_div]; exact (one_div_lt hr0 hz0).1 c2)
      rwa [← hsym z hz, norm_inv, Real.log_inv, abs_neg] at h3
    push Not at c1 c2
    have := abs_nonneg C0; have := abs_nonneg C1; have := abs_nonneg B; have := abs_nonneg
        (Real.log ‖z‖)
    by_cases c3 : ‖z - 1‖ < s'
    · have := b1 z ((hmem z).1 hz).2 c3; linarith
    · have := (le_abs_self _).trans ((hB z ⟨⟨mem_closedBall_zero_iff.2 c2, c1⟩, not_lt.1
        c3⟩).trans (le_abs_self B)); linarith
  refine ⟨C, hC0, fun z hz0 hz1 => ?_⟩
  have hz := (hmem z).2 ⟨hz0, hz1⟩
  have h2 := key z hz
  have hl := (lam_facts hU hE hEn hz).1
  have hn := norm_pos_iff.2 hz0
  have hp : 0 < C + |Real.log ‖z‖| := by have := abs_nonneg (Real.log ‖z‖); linarith
  rw [div_le_iff₀ (by positivity)] at h2 ⊢
  linarith

end MLC.Gauss
