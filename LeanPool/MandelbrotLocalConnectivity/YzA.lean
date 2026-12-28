/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RayLA
public import TauCeti.Analysis.Convex.SimplyConnected

/-! # The transversal lemma

`m` is a holomorphic motion of the plane over the unit disk, `v` a holomorphic function on the
disk. Where the solution `s = g x` of `m s x = v s` is simple and `g` is continuous, `g` is
quasiconformal in the metric sense, with a constant that depends only on a bound `‖g x‖ < ρ < 1`
(`transv`).

Paper proof: `notes-review/Yoccoz-proof.md`, section 1. No hypothesis but Schottky's theorem,
which is proved in the library. -/

public section

open Set Filter Topology Metric Complex
open scoped ComplexConjugate

noncomputable section
namespace MLC.Yoc

/-- **Schwarz's lemma for the left half-plane**, on a ball about `s` -/
lemma schwarz_left {L : ℂ → ℂ} {s s' : ℂ} {R : ℝ} (hL : DifferentiableOn ℂ L (ball s R))
    (hneg : ∀ z ∈ ball s R, (L z).re < 0) (hR : 0 < R) (h : ‖s' - s‖ ≤ R / 2) :
    ‖L s' - L s‖ ≤ 4 * (‖s' - s‖ / R) * -(L s).re :=
  by
  have hs : s ∈ ball s R := mem_ball_self hR
  have hs' : s' ∈ ball s R := by rw [mem_ball_iff_norm]; linarith
  have hden : ∀ z ∈ ball s R, L z + conj (L s) ≠ 0 := fun z hz e =>
    by
    have := congrArg re e
    simp only [add_re, conj_re, zero_re] at this
    linarith [hneg z hz, hneg s hs]
  have hle : ∀ z ∈ ball s R, ‖L z - L s‖ ≤ ‖L z + conj (L s)‖ := fun z hz =>
    by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp only [sub_re, sub_im, add_re, add_im, conj_re, conj_im]
    nlinarith [mul_pos_of_neg_of_neg (hneg z hz) (hneg s hs)]
  have h1 :=
    dist_le_div_mul_dist_of_mapsTo_ball (f := fun z => (L z - L s) / (L z + conj (L s)))
      (c := s) (R₁ := R) (R₂ := 1) ((hL.sub_const _).fun_div (hL.add_const _) hden)
      (fun z hz => by
        rw [sub_self, zero_div, mem_closedBall_zero_iff, norm_div]
        exact div_le_one_of_le₀ (hle z hz) (norm_nonneg _))
      hs'
  rw [sub_self, zero_div, dist_zero_right, norm_div, dist_eq_norm,
    div_le_iff₀ (norm_pos_iff.2 (hden s' hs'))] at h1
  set τ := ‖s' - s‖ / R with hτ
  have e1 : 1 / R * ‖s' - s‖ = τ := by rw [hτ]; ring
  rw [e1] at h1
  have h2 : τ ≤ 1 / 2 := by rw [hτ, div_le_iff₀ hR]; linarith
  have h0 : 0 ≤ τ := by positivity
  have h3 : ‖L s' + conj (L s)‖ ≤ ‖L s' - L s‖ + 2 * -(L s).re :=
    by
    have e : L s' + conj (L s) = (L s' - L s) + ((2 * (L s).re : ℝ) : ℂ) := by
      rw [← add_conj]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_real, Real.norm_eq_abs, abs_of_neg (by linarith [hneg s hs])]; linarith
  have h4 := norm_nonneg (L s' - L s)
  have h5 := hneg s hs
  nlinarith [mul_le_mul_of_nonneg_left h3 h0, mul_nonneg h0 h4]

/--
a zero-free holomorphic function of modulus `< B` on a ball: its modulus changes little between
points that are close compared with the logarithm of its size
-/
lemma harnack {φ : ℂ → ℂ} {s s' : ℂ} {R B : ℝ} (hφ : DifferentiableOn ℂ φ (ball s R))
    (h0 : ∀ z ∈ ball s R, φ z ≠ 0) (hB : ∀ z ∈ ball s R, ‖φ z‖ < B) (hR : 0 < R)
    (h : ‖s' - s‖ ≤ R / 2) :
    ‖φ s‖ ≤ Real.exp (4 * (‖s' - s‖ / R) * Real.log (B / ‖φ s‖)) * ‖φ s'‖ :=
  by
  have hs : s ∈ ball s R := mem_ball_self hR
  have hs' : s' ∈ ball s R := by rw [mem_ball_iff_norm]; linarith
  have hB0 : 0 < B := (norm_nonneg _).trans_lt (hB s hs)
  obtain ⟨L, hL, he⟩ :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball s R) ∧ ∀ z ∈ ball s R, exp (L z) = φ z / B :=
    by
    have hsc : IsSimplyConnected (ball s R) := (convex_ball s R).isSimplyConnected ⟨s, hs⟩
    exact
      RayL.exists_log isOpen_ball hsc (hφ.div_const _) fun z hz =>
        div_ne_zero (h0 z hz) (ofReal_ne_zero.2 hB0.ne')
  have hre : ∀ z ∈ ball s R, (L z).re = Real.log (‖φ z‖ / B) := fun z hz =>
    by
    have := congrArg norm (he z hz)
    rw [norm_exp, norm_div, norm_real, Real.norm_of_nonneg hB0.le] at this
    rw [← this, Real.log_exp]
  have h1 :=
    schwarz_left hL
      (fun z hz => by
        rw [hre z hz]
        exact
          Real.log_neg (div_pos (norm_pos_iff.2 (h0 z hz)) hB0)
            ((div_lt_one hB0).2 (hB z hz)))
      hR h
  rw [hre s hs, ← Real.log_inv, inv_div] at h1
  have h2 : (L s).re - (L s').re ≤ ‖L s' - L s‖ := by
    have := (abs_re_le_norm (L s' - L s)); rw [sub_re] at this; linarith [neg_abs_le ((L s').re -
        (L s).re)]
  have h3 := Real.exp_le_exp.2 (h2.trans h1)
  have n0 : 0 < ‖φ s'‖ := norm_pos_iff.2 (h0 s' hs')
  have n1 : 0 < ‖φ s‖ := norm_pos_iff.2 (h0 s hs)
  rw [hre s hs, hre s' hs', Real.exp_sub, Real.exp_log (by positivity),
    Real.exp_log (by positivity)] at h3
  rw [← div_le_iff₀ n0]
  refine le_trans (le_of_eq ?_) h3
  field_simp

/-- `x log (C / x) → 0` as `x → 0`, in the form used below -/
lemma small_log {c C : ℝ} (hC : C ≠ 0) :
    Tendsto (fun x : ℝ => c * x * Real.log (C / x)) (𝓝[>] 0) (𝓝 0) :=
  by
  have h1 :
    Tendsto (fun x : ℝ => c * (x * Real.log C) - c * (Real.log x * x)) (𝓝[>] 0)
      (𝓝 (c * (0 * Real.log C) - c * 0)) :=
    by
    refine
      Tendsto.sub (((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _).const_mul c)
        (Tendsto.const_mul c ?_)
    simpa using tendsto_log_mul_rpow_nhdsGT_zero (r := 1) one_pos
  rw [show c * (0 * Real.log C) - c * 0 = 0 by ring] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Real.log_div hC (ne_of_gt hx)]; ring

end MLC.Yoc
