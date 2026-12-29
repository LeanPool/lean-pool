/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/

/- Adapted for Lean Pool from scottnarmstrong/KAM-dev at b6af80d73f92. -/
module

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
public import LeanPool.FixedSunPlanetaryKAM.Strip.AnalyticTaylor
public import Mathlib.Analysis.Calculus.DSlope

/-!
# Higher-order Schwarz bounds on complex discs and balls

The one-variable proof factors out the vanishing order using iterated divided differences.
The radial bound applies the disc estimate on a complex line through the origin.
-/

@[expose] public noncomputable section
open Set Filter Metric
open scoped Topology Nat
namespace KAM.Planetary

/-- The first `k` iterated `dslope`s at `0` vanish when the first `k` derivatives do. -/
theorem p11_iterate_dslope_zero {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (ball 0 R)) {k : ℕ}
    (hj : ∀ j < k, iteratedDeriv j g 0 = 0) :
    ∀ j < k, (Function.swap dslope (0 : ℂ))^[j] g 0 = 0 := by
  intro j hjk
  obtain ⟨p, r, hp⟩ := hg.analyticOnNhd isOpen_ball 0 (mem_ball_self hR)
  have h1 := (HasFPowerSeriesAt.has_fpower_series_iterate_dslope_fslope j ⟨r, hp⟩).coeff_zero 1
  rw [← h1, ← FormalMultilinearSeries.coeff, FormalMultilinearSeries.coeff_iterate_fslope,
    zero_add]
  have h2 := hp.factorial_smul 1 j
  have h4 : iteratedFDeriv ℂ j g 0 (fun _ => (1 : ℂ)) = 0 := hj j hjk
  rw [h4] at h2
  have h5 : j ! • p.coeff j = 0 := h2
  exact (smul_eq_zero.mp h5).resolve_left (Nat.factorial_ne_zero j)

/-- One-variable Schwarz lemma of order `k`. -/
theorem p11_schwarz_one {g : ℂ → ℂ} {R M : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (ball 0 R)) (hb : ∀ ζ ∈ ball (0 : ℂ) R, ‖g ζ‖ ≤ M) {k : ℕ}
    (hj : ∀ j < k, iteratedDeriv j g 0 = 0) {w : ℂ} (hw : ‖w‖ < R) :
    ‖g w‖ ≤ M * (‖w‖ / R) ^ k := by
  set h := (Function.swap dslope (0 : ℂ))^[k] g with hh_def
  have hfac : ∀ ζ, g ζ = ζ ^ k * h ζ := fun ζ => by
    simpa [hh_def] using
      (pow_sub_smul_iterate_dslope_of_zero k (p11_iterate_dslope_zero hR hg hj) ζ).symm
  have hh : DifferentiableOn ℂ h (ball 0 R) := by
    have : ∀ n, DifferentiableOn ℂ ((Function.swap dslope (0 : ℂ))^[n] g) (ball 0 R) := by
      intro n
      induction n with
      | zero => exact hg
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self hR))).mpr ih
    exact this k
  have hρ : ∀ ρ, ‖w‖ < ρ → ρ < R → ‖g w‖ ≤ M * (‖w‖ / ρ) ^ k := by
    intro ρ hwρ hρR
    have hρ0 : 0 < ρ := lt_of_le_of_lt (norm_nonneg w) hwρ
    have hcl : closure (ball (0 : ℂ) ρ) ⊆ ball 0 R := by
      rw [closure_ball 0 hρ0.ne']
      exact closedBall_subset_ball hρR
    have hbd : ‖h w‖ ≤ M / ρ ^ k := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) ρ)
        isBounded_ball ((hh.mono hcl).diffContOnCl) (fun ζ hζ => ?_)
        (subset_closure (mem_ball_zero_iff.mpr hwρ))
      rw [frontier_ball 0 hρ0.ne'] at hζ
      have hζn : ‖ζ‖ = ρ := by simpa using hζ
      have hζR : ζ ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr (hζn ▸ hρR)
      have := hb ζ hζR
      rw [hfac ζ, norm_mul, norm_pow, hζn] at this
      rw [le_div_iff₀ (pow_pos hρ0 k)]
      linarith [mul_comm (ρ ^ k) ‖h ζ‖]
    rw [hfac w, norm_mul, norm_pow, div_pow, ← mul_div_assoc, mul_comm M, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hbd (pow_nonneg (norm_nonneg w) k)
  have hcont : Tendsto (fun ρ : ℝ => M * (‖w‖ / ρ) ^ k) (𝓝[<] R) (𝓝 (M * (‖w‖ / R) ^ k)) :=
    ((continuousAt_const.mul ((continuousAt_const.div continuousAt_id hR.ne').pow k)).tendsto
      ).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hcont (by
    filter_upwards [Ioo_mem_nhdsLT hw] with ρ hρm using hρ ρ hρm.1 hρm.2)

/-- The order-`k` bound also holds on a closed disc of smaller positive radius. -/
theorem schwarz_quotient_bound_order {R M : ℝ} {g : ℂ → ℂ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (ball 0 R)) (hb : ∀ z ∈ ball (0 : ℂ) R, ‖g z‖ ≤ M)
    {k : ℕ} (hj : ∀ j < k, iteratedDeriv j g 0 = 0)
    {radius : ℝ} (hradius : 0 < radius) (hradiusR : radius < R) :
    ∀ z ∈ closedBall (0 : ℂ) radius, ‖g z‖ ≤ M / radius ^ k * ‖z‖ ^ k := by
  intro z hz
  have hzR := (mem_closedBall_zero_iff.mp hz).trans_lt hradiusR
  have hM := (norm_nonneg (g 0)).trans (hb 0 (mem_ball_self hR))
  have hratio := div_le_div_of_nonneg_left (norm_nonneg z) hradius hradiusR.le
  calc
    ‖g z‖ ≤ M * (‖z‖ / R) ^ k := p11_schwarz_one hR hg hb hj hzR
    _ ≤ M * (‖z‖ / radius) ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio _) hM
    _ = M / radius ^ k * ‖z‖ ^ k := by rw [div_pow, ← mul_div_assoc, ← mul_div_right_comm]

/-- The radial Schwarz lemma of order `k` on a complex normed space, with the jet hypothesis on
the diagonal values (`hc-mean`; the statement of `p11_radial_schwarz`). -/
theorem p11_radial_schwarz_diag {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {r M : ℝ} (hr : 0 < r) {F : E → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 r)) (hb : ∀ z ∈ Metric.ball (0 : E) r, ‖F z‖ ≤ M)
    {k : ℕ}
    (hj : ∀ j < k, ∀ v ∈ Metric.ball (0 : E) r, iteratedFDeriv ℂ j F 0 (fun _ => v) = 0) :
    ∀ z ∈ Metric.ball (0 : E) r, ‖F z‖ ≤ M * (‖z‖ / r) ^ k := by
  intro z hz
  have hzr : ‖z‖ < r := mem_ball_zero_iff.mp hz
  by_cases hz0 : z = 0
  · subst hz0
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using hb 0 hz
    · have h0 : F 0 = 0 := by
        have := hj 0 hk 0 (mem_ball_self hr)
        simpa using this
      simp [h0, zero_pow hk.ne']
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  set R : ℝ := r / ‖z‖ with hR
  have hR0 : 0 < R := div_pos hr hzn
  have hline : ∀ ζ ∈ ball (0 : ℂ) R, ζ • z ∈ Metric.ball (0 : E) r := by
    intro ζ hζ
    rw [mem_ball_zero_iff, norm_smul]
    have := mem_ball_zero_iff.mp hζ
    rwa [hR, lt_div_iff₀ hzn] at this
  have hg : DifferentiableOn ℂ (fun ζ : ℂ => F (ζ • z)) (ball 0 R) :=
    hF.comp ((differentiable_id.smul_const z).differentiableOn) hline
  have hjg : ∀ j < k, iteratedDeriv j (fun ζ : ℂ => F (ζ • z)) 0 = 0 := by
    intro j hjk
    have := iteratedDeriv_line_eq_iteratedFDeriv (isOpen_ball (x := (0 : E)) (ε := r))
      hF (mem_ball_self hr) z j
    simp only [zero_add] at this
    rw [this, hj j hjk z hz]
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, norm_one, hR, lt_div_iff₀ hzn]; linarith
  have key := p11_schwarz_one hR0 hg (fun ζ hζ => hb _ (hline ζ hζ)) hjg
    (w := 1) (mem_ball_zero_iff.mp h1)
  simpa [hR, div_div_eq_mul_div, mul_comm] using key

/-- Radial Schwarz on a finite-dimensional complex normed space. -/
theorem p11_radial_schwarz_gen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {k : ℕ} {r M : ℝ} (hr : 0 < r) {F : E → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 r)) (hb : ∀ z ∈ Metric.ball (0 : E) r, ‖F z‖ ≤ M)
    (hj : ∀ j < k, iteratedFDeriv ℂ j F 0 = 0) :
    ∀ z ∈ Metric.ball (0 : E) r, ‖F z‖ ≤ M * (‖z‖ / r) ^ k :=
  p11_radial_schwarz_diag hr hF hb fun j hjk v _ => by
    rw [hj j hjk]
    rfl

end KAM.Planetary
