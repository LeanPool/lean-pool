/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.BersRD
public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.QC.Regularity.Quasisymmetry

/-!
# Quasiconformal maps of the plane: quasisymmetry, and composition with bi-Lipschitz maps

* `wq_of_geometric`: a `K`-quasiconformal map of the plane (`NoWanderingDomains.IsQCGeometric`) is
  weakly quasisymmetric, with a constant that depends only on `K`.
* `WQ.pow`: weak quasisymmetry for the ratio `2 ^ n`.
* `mqc_comp`: a weakly quasisymmetric map after a bi-Lipschitz map is metrically quasiconformal.
  With `Gehr.MQc.holomorphic'` this replaces the chain rule for Sobolev functions.
-/

public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal ComplexConjugate

namespace MLC.Mr
open MLC.Slod MLC.Gehr MLC.BersR
open NoWanderingDomains

/-! ## 1. Quasisymmetry -/

/-- points that are much closer to `a` have images that are closer to the image of `a` -/
lemma small {K : ℝ} (hK : 1 ≤ K) :
    ∃ δ : ℝ,
      0 < δ ∧
        δ ≤ 1 ∧
          ∀ h : ℂ → ℂ,
            IsQCGeometric h K →
              ∀ a b z : ℂ, ‖z - a‖ ≤ δ * ‖b - a‖ → ‖h z - h a‖ ≤ ‖h b - h a‖ / 2 :=
  by
  have hpos : 0 < π * K := by positivity
  refine
    ⟨Real.exp (-(480 * π * K)), Real.exp_pos _, Real.exp_le_one_iff.2 (by nlinarith),
      fun h hh a b z hz => ?_⟩
  rcases eq_or_ne b a with rfl | hba
  · rw [sub_self, norm_zero, mul_zero] at hz
    rw [sub_eq_zero.1 (norm_le_zero_iff.1 hz)]; simp
  have hb := norm_pos_iff.2 (sub_ne_zero.2 hba)
  have hδ := Real.exp_pos (-(480 * π * K))
  have h1 :=
    dist_le_etaStep hh (x₀ := a) (w := z) (b := ‖b - a‖) (t :=
      Real.exp (-(480 * π * K)) * ‖b - a‖) hb (by positivity)
      (mul_lt_of_lt_one_left hb (Real.exp_lt_one_iff.2 (by nlinarith)))
      (by rw [mul_comm]; gcongr; nlinarith) (mem_closedBall_iff_norm.2 hz)
  have h2 : ‖b - a‖ / (Real.exp (-(480 * π * K)) * ‖b - a‖) = Real.exp (480 * π * K) := by
    rw [Real.exp_neg]; field_simp
  have h3 :
    √(120 * π * K / Real.log (‖b - a‖ / (Real.exp (-(480 * π * K)) * ‖b - a‖))) = 1 / 2 :=
    by
    rw [h2, Real.log_exp,
      show 120 * π * K / (480 * π * K) = (1 / 2) ^ 2 by field_simp; norm_num]
    exact Real.sqrt_sq (by norm_num)
  have h4 : starInf h a ‖b - a‖ ≤ dist (h a) (h b) :=
    infDist_le_dist_of_mem (mem_image_of_mem h (mem_sphere_iff_norm.2 rfl))
  rw [h3, dist_eq_norm, norm_sub_rev] at h1
  rw [dist_eq_norm, norm_sub_rev (h a)] at h4
  linarith

/--
**quasiconformal maps of the plane are weakly quasisymmetric**, with a constant that depends only
on the dilatation
-/
theorem wq_of_geometric {K : ℝ} (hK : 1 ≤ K) :
    ∃ S : ℝ, 1 ≤ S ∧ ∀ h : ℂ → ℂ, IsQCGeometric h K → WQ h S :=
  by
  obtain ⟨δ, hδ, hδ1, key⟩ := small hK
  have hδ' : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).2 hδ1
  refine ⟨(δ⁻¹ + 1) * δ⁻¹, by nlinarith, fun h hh a b z hbz hab => ?_⟩
  set e := hh.2.1.isHomeomorph.homeomorph h with he
  have hs : ∀ p, e.symm (h p) = p := fun p => e.symm_apply_apply p
  have hinv : IsQCGeometric e.symm K := isQCGeometric_inv_of_isQCGeometric hh
  have h1 : ∀ p q c : ℂ, ‖p - c‖ < 2 * ‖q - c‖ → ‖h p - h c‖ ≤ δ⁻¹ * ‖h q - h c‖ :=
    fun p q c hpq => by
    by_contra! hcon
    have h2 :=
      key e.symm hinv (h c) (h p) (h q)
        (by rw [inv_mul_eq_div, div_lt_iff₀ hδ] at hcon; linarith)
    rw [hs, hs, hs] at h2
    linarith
  have hb := norm_pos_iff.2 (sub_ne_zero.2 hbz)
  rcases eq_or_ne a z with rfl | haz
  · rw [sub_self, norm_zero]; positivity
  have ha := norm_pos_iff.2 (sub_ne_zero.2 haz)
  set c := (z + a) / 2 with hc
  have e1 : ‖c - z‖ = ‖a - z‖ / 2 := by
    rw [show c - z = (a - z) / 2 by rw [hc]; ring, norm_div]; simp
  have e2 : ‖a - c‖ = ‖a - z‖ / 2 := by
    rw [show a - c = (a - z) / 2 by rw [hc]; ring, norm_div]; simp
  have e3 : ‖z - c‖ = ‖a - z‖ / 2 := by rw [norm_sub_rev, e1]
  have k1 := h1 c b z (by rw [e1]; linarith)
  have k2 := h1 a z c (by rw [e2, e3]; linarith)
  rw [norm_sub_rev (h z)] at k2
  have k3 := norm_sub_le_norm_sub_add_norm_sub (h a) (h c) (h z)
  calc
    ‖h a - h z‖ ≤ (δ⁻¹ + 1) * ‖h c - h z‖ := by linarith
    _ ≤ (δ⁻¹ + 1) * (δ⁻¹ * ‖h b - h z‖) := by gcongr
    _ = _ := by ring

/-- the same for the analytic definition -/
theorem wq_of_analytic {h : ℂ → ℂ} {b : BeltramiCoeff} (hh : IsQCAnalytic h b) :
    ∃ S : ℝ, 1 ≤ S ∧ WQ h S := by
  have h0 := b.normInf_nonneg
  have h1 := b.normInf_lt_one
  have hK : 1 ≤ b.K := by rw [BeltramiCoeff.K, le_div_iff₀ (by linarith)]; linarith
  obtain ⟨S, hS, k⟩ := wq_of_geometric hK
  refine ⟨S, hS, k h (isQCGeometric_of_isQCAnalytic hK (le_of_eq ?_) hh)⟩
  have : 1 - b.normInf ≠ 0 := by linarith
  rw [BeltramiCoeff.K]; field_simp; ring

/-- weak quasisymmetry for larger ratios -/
lemma _root_.MLC.BersR.WQ.pow {h : ℂ → ℂ} {S : ℝ} (hS : 0 ≤ S) (hq : WQ h S) (n : ℕ) :
    ∀ a b z : ℂ,
      b ≠ z → ‖a - z‖ ≤ 2 ^ n * ‖b - z‖ → ‖h a - h z‖ ≤ S ^ (n + 1) * ‖h b - h z‖ :=
  by
  induction n with
  | zero =>
    exact fun a b z hb h1 => by
      rw [zero_add, pow_one]
      exact hq a b z hb (by linarith [norm_nonneg (b - z)])
  | succ n ih =>
    intro a b z hb h1
    rcases eq_or_ne a z with rfl | haz
    · rw [sub_self, norm_zero]; positivity
    set c := (z + a) / 2 with hc
    have e1 : ‖c - z‖ = ‖a - z‖ / 2 := by
      rw [show c - z = (a - z) / 2 by rw [hc]; ring, norm_div]; simp
    have hcz : c ≠ z := fun e =>
      haz (by
        rw [e, sub_self, norm_zero] at e1
        exact sub_eq_zero.1 (norm_eq_zero.1 (by linarith)))
    have k1 := ih c b z hb (by rw [e1]; rw [pow_succ] at h1; linarith)
    have k2 := hq a c z hcz (by rw [e1]; linarith)
    calc
      _ ≤ _ := k2
      _ ≤ S * (S ^ (n + 1) * ‖h b - h z‖) := by gcongr
      _ = _ := by ring

/-! ## 2. Composition with bi-Lipschitz maps -/

/-- a weakly quasisymmetric map after a bi-Lipschitz map is metrically quasiconformal -/
theorem mqc_comp {h s : ℂ → ℂ} {S c C : ℝ} (hc : Continuous h) (hi : Function.Injective h)
    (hS : 0 ≤ S) (hq : WQ h S) {N : Set ℂ} (hN : IsOpen N) (hc0 : 0 < c)
    (hs : ∀ a ∈ N, ∀ b ∈ N, c * ‖a - b‖ ≤ ‖s a - s b‖ ∧ ‖s a - s b‖ ≤ C * ‖a - b‖) :
    ∃ H, MQc N (fun z => h (s z)) H :=
  by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / c) (one_lt_two : (1 : ℝ) < 2)
  rw [div_lt_iff₀ hc0] at hn
  have hsi : InjOn s N := fun a ha b hb e =>
    by
    have h1 := (hs a ha b hb).1
    rw [e, sub_self, norm_zero] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h1 hc0))
  have hsc : ContinuousOn s N :=
    by
    refine
      (LipschitzOnWith.of_dist_le_mul (K := (max C 0).toNNReal) fun a ha b hb =>
          ?_).continuousOn
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (le_max_right _ _)]
    exact (hs a ha b hb).2.trans (by gcongr; exact le_max_left _ _)
  refine
    ⟨S ^ (n + 1), hN, hc.comp_continuousOn hsc, fun a ha b hb e => hsi ha hb (hi e),
      fun z hz => ?_⟩
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hN z hz
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr a b ha' hb'
  have haN := hb (mem_ball.2 (ha'.trans_lt hr.2))
  have hbN := hb (mem_ball.2 (hb'.trans_lt hr.2))
  rw [dist_eq_norm] at ha' hb'
  rw [dist_eq_norm, dist_eq_norm]
  have h1 := (hs a haN z hz).2
  have h2 := (hs b hbN z hz).1
  have hr0 := hr.1
  rw [ha'] at h1; rw [hb'] at h2
  refine hq.pow hS n _ _ _ (fun e => ?_) ?_
  · rw [e, sub_self, norm_zero] at h2; exact absurd h2 (not_le.2 (by positivity))
  · calc
      _ ≤ _ := h1
      _ ≤ 2 ^ n * c * r := by gcongr
      _ = 2 ^ n * (c * r) := by ring
      _ ≤ _ := by gcongr

end MLC.Mr
