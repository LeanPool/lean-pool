/-
Copyright (c) 2026 Rahil Banthia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rahil Banthia
-/
/-
Adapted from anotb/grh-bridge-lean, revision ab0e8163e21bc233c03754a61094256d8d1bb962.
Modified for the Lean module system and Lean Pool’s Dirichlet nonvanishing statement.
-/

module

public import LeanPool.OrdinaryChowla.ErdosGRH.Bridge.HolLog
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Algebra.Order.Star.Real

/-!
# Log-derivative bounds on `re s ≥ 1/2 + δ` (Borel–Carathéodory + Cauchy, no zero counting)

Centre `c = 2 + it`, radius `R = 3/2 - δ/2` (the ball stays in `re > 1/2 + δ/2`), point
`w = σ + it` with `1/2 + δ ≤ σ ≤ 2`, Cauchy radius `ε = δ/4`. With `g` the holomorphic log of `E`
normalised by `g c = 0`, `re g ≤ A := log (4M(|t|+5)²) ≤ 3 log(M(|t|+5))` on the ball, and
`norm_logDeriv_le_of_ball` gives `‖E'/E (w)‖ ≤ 2A·(3/2)/((δ/4)(δ/4)) = 48A/δ² ≤
  144 log(M(|t|+5))/δ²`.
Constants may be loosened freely; downstream only needs some absolute constant.
-/

@[expose] public noncomputable section

open Complex

namespace ErdosGRH

/-- Borel–Carathéodory at an arbitrary centre (Mathlib's is centred at `0`). -/
theorem borelCaratheodory_center {g : ℂ → ℂ} {c z : ℂ} {R A : ℝ} (hA : 0 < A) (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (Metric.ball c R))
    (hre : ∀ w ∈ Metric.ball c R, (g w).re ≤ A) (hc : g c = 0) (hz : z ∈ Metric.ball c R) :
    ‖g z‖ ≤ 2 * A * ‖z - c‖ / (R - ‖z - c‖) := by
  have hmaps : Set.MapsTo (fun w ↦ w + c) (Metric.ball 0 R) (Metric.ball c R) := by
    intro w hw
    rw [mem_ball_iff_norm] at hw ⊢
    simpa using hw
  have hd : DifferentiableOn ℂ (fun w ↦ g (w + c)) (Metric.ball 0 R) :=
    hg.comp (differentiableOn_id.add_const c) hmaps
  have h1 : Set.MapsTo (fun w ↦ g (w + c)) (Metric.ball 0 R) {z | z.re ≤ A} :=
    fun w hw ↦ hre _ (hmaps hw)
  have hz' : z - c ∈ Metric.ball (0 : ℂ) R := by
    rw [mem_ball_iff_norm] at hz ⊢
    simpa using hz
  have h := Complex.borelCaratheodory_zero hA hd h1 hR hz' (by simpa using hc)
  simpa only [sub_add_cancel] using h

/-- Log-derivative bound in a zero-free disc, from an upper bound on `log |f|`. -/
theorem norm_logDeriv_le_of_ball {f : ℂ → ℂ} {c w : ℂ} {R ε A : ℝ} (hA : 0 < A) (hε : 0 < ε)
    (hf : DifferentiableOn ℂ f (Metric.ball c R)) (hf0 : ∀ z ∈ Metric.ball c R, f z ≠ 0)
    (hle : ∀ z ∈ Metric.ball c R, Real.log ‖f z‖ - Real.log ‖f c‖ ≤ A)
    (hw : ‖w - c‖ + ε < R) :
    ‖logDeriv f w‖ ≤ 2 * A * (‖w - c‖ + ε) / ((R - (‖w - c‖ + ε)) * ε) := by
  have hwc0 := norm_nonneg (w - c)
  have hR : 0 < R := by linarith
  have hcB : c ∈ Metric.ball c R := Metric.mem_ball_self hR
  have hwB : w ∈ Metric.ball c R := by
    rw [mem_ball_iff_norm]
    linarith
  obtain ⟨g, hgd, hgc, hg⟩ := exists_log_of_ne_zero_on_ball hf hf0
  have hfc : f c ≠ 0 := hf0 c hcB
  have hre : ∀ z ∈ Metric.ball c R, (g z).re ≤ A := by
    intro z hz
    have h1 := (hg z hz).1
    have hnorm : ‖f z‖ = ‖f c‖ * Real.exp (g z).re := by
      rw [h1, norm_mul, Complex.norm_exp]
    have hlog : Real.log ‖f z‖ = Real.log ‖f c‖ + (g z).re := by
      rw [hnorm, Real.log_mul (norm_ne_zero_iff.2 hfc) (Real.exp_pos _).ne', Real.log_exp]
    linarith [hle z hz]
  have hclosed : Metric.closedBall w ε ⊆ Metric.ball c R := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball_iff_norm]
    calc ‖z - c‖ = ‖z - w + (w - c)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖z - w‖ + ‖w - c‖ := norm_add_le _ _
      _ < R := by linarith
  have hpos : 0 < R - (‖w - c‖ + ε) := by linarith
  have hsphere : ∀ z ∈ Metric.sphere w ε,
      ‖g z‖ ≤ 2 * A * (‖w - c‖ + ε) / (R - (‖w - c‖ + ε)) := by
    intro z hz
    have hzB : z ∈ Metric.ball c R := hclosed (Metric.sphere_subset_closedBall hz)
    have hBC := borelCaratheodory_center hA hR hgd hre hgc hzB
    have hzc : ‖z - c‖ ≤ ‖w - c‖ + ε := by
      rw [Metric.mem_sphere, dist_eq_norm] at hz
      calc ‖z - c‖ = ‖z - w + (w - c)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖z - w‖ + ‖w - c‖ := norm_add_le _ _
        _ = ‖w - c‖ + ε := by rw [hz]; ring
    calc ‖g z‖ ≤ 2 * A * ‖z - c‖ / (R - ‖z - c‖) := hBC
      _ ≤ 2 * A * (‖w - c‖ + ε) / (R - (‖w - c‖ + ε)) := by
        apply div_le_div₀ (by nlinarith) _ hpos (by linarith)
        exact mul_le_mul_of_nonneg_left hzc (by linarith)
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hε
    (hgd.diffContOnCl_ball hclosed) hsphere
  rw [← (hg w hwB).2]
  calc ‖deriv g w‖ ≤ 2 * A * (‖w - c‖ + ε) / (R - (‖w - c‖ + ε)) / ε := hcauchy
    _ = 2 * A * (‖w - c‖ + ε) / ((R - (‖w - c‖ + ε)) * ε) := by rw [div_div]

variable {a : ℕ → ℂ} {E : ℂ → ℂ} {ρ : ℂ} {M : ℝ}

/-- `logDeriv E` is holomorphic on `re s > 1/2` (needs `ne_zero`, i.e. GRH). -/
theorem BridgeInput.differentiableAt_logDeriv (hI : BridgeInput a E ρ M) {s : ℂ}
    (hs : 1 / 2 < s.re) : DifferentiableAt ℂ (logDeriv E) s := by
  have hd : DifferentiableAt ℂ (deriv E) s :=
    (hI.differentiable.differentiableOn.deriv isOpen_univ).differentiableAt Filter.univ_mem
  exact hd.div (hI.differentiable s) (hI.ne_zero s hs)

/-- The strip bound, uniform in everything except `δ` and `log M`. -/
theorem BridgeInput.norm_logDeriv_le (hI : BridgeInput a E ρ M) {δ σ : ℝ} (hδ : 0 < δ)
    (hδ2 : δ ≤ 1 / 2) (hσ : 1 / 2 + δ ≤ σ) (hσ2 : σ ≤ 2) (t : ℝ) :
    ‖logDeriv E (σ + t * I)‖ ≤ 144 / δ ^ 2 * Real.log (M * (|t| + 5)) := by
  have hM := hI.one_le_M
  have ht0 := abs_nonneg t
  set u : ℝ := |t| + 5 with hu
  have hu5 : (5 : ℝ) ≤ u := by rw [hu]; linarith
  have hMu : (5 : ℝ) ≤ M * u := by nlinarith
  set L : ℝ := Real.log (M * u) with hL
  have hLpos : 0 < L := Real.log_pos (by linarith)
  set c : ℂ := 2 + t * I with hc
  set R : ℝ := 3 / 2 - δ / 2 with hR
  have hwc : (σ + t * I : ℂ) - c = ((σ - 2 : ℝ) : ℂ) := by
    rw [hc]; push_cast; ring
  have hnwc : ‖(σ + t * I : ℂ) - c‖ = 2 - σ := by
    rw [hwc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  have hball_re : ∀ z ∈ Metric.ball c R, 1 / 2 < z.re := by
    intro z hz
    rw [mem_ball_iff_norm] at hz
    have h1 : |(z - c).re| ≤ ‖z - c‖ := Complex.abs_re_le_norm _
    have h2 : (z - c).re = z.re - 2 := by rw [hc]; simp
    rw [h2] at h1
    have h3 := neg_abs_le (z.re - 2)
    linarith
  have hball_norm : ∀ z ∈ Metric.ball c R, 1 + ‖z‖ ≤ u := by
    intro z hz
    rw [mem_ball_iff_norm] at hz
    have hcn : ‖c‖ ≤ 2 + |t| := by
      calc ‖c‖ ≤ ‖(2 : ℂ)‖ + ‖(t : ℂ) * I‖ := by rw [hc]; exact norm_add_le _ _
        _ = 2 + |t| := by simp
    have hz2 : ‖z‖ ≤ ‖c‖ + ‖z - c‖ := by
      calc ‖z‖ = ‖c + (z - c)‖ := by rw [add_sub_cancel]
        _ ≤ ‖c‖ + ‖z - c‖ := norm_add_le _ _
    rw [hu]
    linarith
  have hEc : 1 / 4 ≤ ‖E c‖ := hI.lower t
  have hle : ∀ z ∈ Metric.ball c R, Real.log ‖E z‖ - Real.log ‖E c‖ ≤ 3 * L := by
    intro z hz
    have hz0 : E z ≠ 0 := hI.ne_zero z (hball_re z hz)
    have hgrowth : ‖E z‖ ≤ M * u ^ 2 := by
      have hg := hI.growth z (le_of_lt (hball_re z hz))
      have h2 : (1 + ‖z‖) ^ 2 ≤ u ^ 2 := by
        have := hball_norm z hz
        nlinarith [norm_nonneg z]
      calc ‖E z‖ ≤ M * (1 + ‖z‖) ^ 2 := hg
        _ ≤ M * u ^ 2 := by gcongr
    have hlog1 : Real.log ‖E z‖ ≤ Real.log (M * u ^ 2) :=
      Real.log_le_log (norm_pos_iff.2 hz0) hgrowth
    have hlog2 : Real.log (1 / 4) ≤ Real.log ‖E c‖ := Real.log_le_log (by norm_num) hEc
    have hMu2 : 0 < M * u ^ 2 := by positivity
    have hkey : M * u ^ 2 / (1 / 4) ≤ (M * u) ^ 3 := by
      have h4 : 4 ≤ M ^ 2 * u := by nlinarith
      have h5 : 0 ≤ M * u ^ 2 := by positivity
      nlinarith
    have hlog3 : Real.log (M * u ^ 2) - Real.log (1 / 4) ≤ 3 * L := by
      rw [← Real.log_div hMu2.ne' (by norm_num)]
      calc Real.log (M * u ^ 2 / (1 / 4)) ≤ Real.log ((M * u) ^ 3) :=
            Real.log_le_log (by positivity) hkey
        _ = 3 * L := by rw [Real.log_pow, hL]; norm_num
    linarith
  have hR0 : ‖(σ + t * I : ℂ) - c‖ + δ / 4 < R := by rw [hnwc, hR]; linarith
  have hmain := norm_logDeriv_le_of_ball (f := E) (c := c) (w := σ + t * I) (R := R)
    (ε := δ / 4) (A := 3 * L) (by positivity) (by positivity)
    hI.differentiable.differentiableOn (fun z hz ↦ hI.ne_zero z (hball_re z hz)) hle hR0
  rw [hnwc] at hmain
  have hr0 : 2 - σ + δ / 4 ≤ 3 / 2 := by linarith
  have hgap : δ / 4 ≤ R - (2 - σ + δ / 4) := by rw [hR]; linarith
  calc ‖logDeriv E (σ + t * I)‖
      ≤ 2 * (3 * L) * (2 - σ + δ / 4) / ((R - (2 - σ + δ / 4)) * (δ / 4)) := hmain
    _ ≤ 2 * (3 * L) * (3 / 2) / ((δ / 4) * (δ / 4)) := by
        apply div_le_div₀ (by positivity) _ (by positivity) _
        · exact mul_le_mul_of_nonneg_left hr0 (by positivity)
        · exact mul_le_mul_of_nonneg_right hgap (by positivity)
    _ = 144 / δ ^ 2 * L := by field_simp; ring

end ErdosGRH
