/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.ChoquardCoulombTail
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Smooth squared-radius profiles of the same global Choquard shot -/

@[expose] public section

namespace C19SchrodingerPoisson

open Set Filter
open scoped Topology ContDiff NNReal ENNReal
noncomputable section

private theorem geom_series_analytic (M : ℝ) (hM : 0 < M) (c : ℕ → ℝ)
    (hc : ∀ n, |c n| ≤ M ^ (n + 1)) :
    AnalyticAt ℝ (fun s : ℝ => ∑' n, c n * s ^ n) 0 := by
  let R : NNReal := ⟨M⁻¹, inv_nonneg.mpr hM.le⟩
  let p := FormalMultilinearSeries.ofScalars ℝ c
  have hR : (R : ENNReal) ≤ p.radius := p.le_radius_of_bound M (r := R) (fun n => by
    change ‖FormalMultilinearSeries.ofScalars ℝ c n‖ * (M⁻¹) ^ n ≤ M
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
    calc
      _ ≤ M ^ (n + 1) * (M⁻¹) ^ n := mul_le_mul_of_nonneg_right (hc n) (by positivity)
      _ = M := by rw [pow_succ', mul_assoc, ← mul_pow, mul_inv_cancel₀ hM.ne', one_pow, mul_one])
  have hRpos : 0 < R := inv_pos.mpr hM
  have hpPos : 0 < p.radius := (ENNReal.coe_pos.mpr hRpos).trans_le hR
  have h := (p.hasFPowerSeriesOnBall hpPos).analyticAt
  have heq : p.sum = (fun s : ℝ => ∑' n, c n * s ^ n) := by
    change FormalMultilinearSeries.ofScalarsSum (E := ℝ) c = _
    rw [FormalMultilinearSeries.ofScalarsSum_eq_tsum]
    simp only [smul_eq_mul]
  rwa [heq] at h

theorem choquard_origin_analytic (a M : ℝ) (hM : 1 ≤ M) (ha : |a| ≤ M) :
    AnalyticAt ℝ (fun s => (choquardOriginSeries a s).1) 0 ∧
    AnalyticAt ℝ (fun s => (choquardOriginSeries a s).2) 0 :=
  ⟨geom_series_analytic M (zero_lt_one.trans_le hM) _
    (fun n => (choquard_origin_coeff_bound a M hM ha n).1),
   geom_series_analytic M (zero_lt_one.trans_le hM) _
    (fun n => (choquard_origin_coeff_bound a M hM ha n).2)⟩

/-- Away from the origin, the polynomial first-order radial system
    bootstraps all four spot values to every finite differentiability order. -/
theorem radial_segment_smooth {u w p q : ℝ → ℝ}
    (H : ∀ R : ℝ, ChoquardRadialSegment R u w p q) :
    ContDiffOn ℝ ∞ u (Ioi 0) ∧ ContDiffOn ℝ ∞ w (Ioi 0) ∧
      ContDiffOn ℝ ∞ p (Ioi 0) ∧ ContDiffOn ℝ ∞ q (Ioi 0) := by
  have hU (r : ℝ) (hr : r ∈ Ioi 0) := (H (r + 1)).uRate r ⟨hr, by linarith⟩
  have hW (r : ℝ) (hr : r ∈ Ioi 0) := (H (r + 1)).wRate r ⟨hr, by linarith⟩
  have hP (r : ℝ) (hr : r ∈ Ioi 0) := (H (r + 1)).pRate r ⟨hr, by linarith⟩
  have hQ (r : ℝ) (hr : r ∈ Ioi 0) := (H (r + 1)).qRate r ⟨hr, by linarith⟩
  have hAll (n : ℕ) :
      ContDiffOn ℝ n u (Ioi 0) ∧ ContDiffOn ℝ n w (Ioi 0) ∧
        ContDiffOn ℝ n p (Ioi 0) ∧ ContDiffOn ℝ n q (Ioi 0) := by
    induction n with
    | zero =>
      exact ⟨contDiffOn_zero.mpr (fun r hr => (hU r hr).continuousAt.continuousWithinAt),
        contDiffOn_zero.mpr (fun r hr => (hW r hr).continuousAt.continuousWithinAt),
        contDiffOn_zero.mpr (fun r hr => (hP r hr).continuousAt.continuousWithinAt),
        contDiffOn_zero.mpr (fun r hr => (hQ r hr).continuousAt.continuousWithinAt)⟩
    | succ n ih =>
      have hs : ContDiffOn ℝ (n : ℕ∞ω) (fun r : ℝ => r ^ 2) (Ioi 0) :=
        (contDiff_id.pow 2).contDiffOn
      have hsNZ (r : ℝ) (hr : r ∈ Ioi 0) : r ^ 2 ≠ 0 :=
        pow_ne_zero _ (ne_of_gt hr)
      have hadv (f f' : ℝ → ℝ) (hf : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt f (f' r) r)
          (hsmooth : ContDiffOn ℝ (n : ℕ∞ω) f' (Ioi 0)) :
          ContDiffOn ℝ (↑(n + 1) : ℕ∞ω) f (Ioi 0) := by
        rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
        exact ⟨fun r hr => (hf r hr).differentiableAt.differentiableWithinAt,
          by simp, hsmooth.congr (fun r hr => (hf r hr).deriv)⟩
      exact ⟨hadv u _ hU (ih.2.2.1.div hs hsNZ),
        hadv w _ hW (ih.2.2.2.div hs hsNZ),
        hadv p _ hP ((hs.mul (ih.2.1.sub contDiffOn_const)).mul ih.1),
        hadv q _ hQ (hs.mul (ih.1.pow 2))⟩
  exact ⟨contDiffOn_infty.2 (fun n => (hAll n).1),
    contDiffOn_infty.2 (fun n => (hAll n).2.1),
    contDiffOn_infty.2 (fun n => (hAll n).2.2.1),
    contDiffOn_infty.2 (fun n => (hAll n).2.2.2)⟩

/-- The extension to negative squared radius uses the local power series.
    At all nonnegative arguments these are exactly the selected shot values. -/
def choquardSquaredPath (a t₀ s : ℝ) : ℝ × ℝ :=
  if s < 0 then choquardOriginSeries a s else
    ((choquardRadialPath a t₀ (Real.sqrt s)).1, (choquardRadialPath a t₀ (Real.sqrt s)).2.1)

theorem choquard_squared_path_radius (a t₀ r : ℝ) (hr : 0 ≤ r) :
    choquardSquaredPath a t₀ (r ^ 2) =
      ((choquardRadialPath a t₀ r).1, (choquardRadialPath a t₀ r).2.1) := by
  rw [choquardSquaredPath, ite_eq_right (not_lt_of_ge (sq_nonneg r)), Real.sqrt_sq hr]

theorem choquard_squared_path_matches_origin (a M t₀ : ℝ) (hM : 1 ≤ M) (ha : |a| ≤ M)
    (h₀ : (2 * (2 * M ^ 2) ^ 2) * (Real.exp t₀) ^ 2 < 1) :
    choquardSquaredPath a t₀ =ᶠ[𝓝 0] choquardOriginSeries a := by
  filter_upwards [Iio_mem_nhds (sq_pos_of_pos (Real.exp_pos t₀))] with s hs
  rcases lt_trichotomy s 0 with h | rfl | h
  · simp only [choquardSquaredPath, ite_eq_left h]
  · simp [choquardSquaredPath, choquardRadialPath, choquard_origin_series_at_zero]
  · have hr : 0 < Real.sqrt s := Real.sqrt_pos.2 h
    have hR : Real.sqrt s ≤ Real.exp t₀ := by
      rw [← Real.sqrt_sq (Real.exp_pos t₀).le]
      exact Real.sqrt_le_sqrt hs.le
    have hlog : Real.log (Real.sqrt s) ≤ t₀ := by
      rw [← Real.log_exp t₀]
      exact Real.log_le_log hr hR
    have he := (choquard_maximal_matches_origin a M t₀ hM ha h₀ hlog).2
    rw [choquardSquaredPath, ite_eq_right h.not_gt, choquardRadialPath, ite_eq_right hr.not_ge, he]
    simp only [choquardLogOrigin, Real.exp_log hr, Real.sq_sqrt h.le]

theorem choquard_squared_path_smooth_on_nonnegative (a M t₀ : ℝ) (hM : 1 ≤ M)
    (ha : |a| ≤ M) (h₀ : (2 * (2 * M ^ 2) ^ 2) * (Real.exp t₀) ^ 2 < 1)
    (hGlobal : ∀ t : ℝ, choquardShotDecreasing a t₀ t) :
    ∀ s ≥ 0, ContDiffAt ℝ ∞ (fun x => (choquardSquaredPath a t₀ x).1) s ∧
      ContDiffAt ℝ ∞ (fun x => (choquardSquaredPath a t₀ x).2) s := by
  let f := choquardRadialPath a t₀
  have H (R : ℝ) : ChoquardRadialSegment R (fun r => (f r).1) (fun r => (f r).2.1)
      (fun r => (f r).2.2.1) (fun r => (f r).2.2.2) :=
    choquard_maximal_radial_segment a M t₀ R hM ha h₀ (hGlobal (Real.log R)).1
  intro s hs
  rcases eq_or_lt_of_le hs with h | h
  · subst s
    have he := choquard_squared_path_matches_origin a M t₀ hM ha h₀
    obtain ⟨hMatter, hRegulator⟩ := choquard_origin_analytic a M hM ha
    exact ⟨hMatter.contDiffAt.congr_of_eventuallyEq (he.fun_comp Prod.fst),
      hRegulator.contDiffAt.congr_of_eventuallyEq (he.fun_comp Prod.snd)⟩
  · obtain ⟨hu, hw, _, _⟩ := radial_segment_smooth H
    have hr : 0 < Real.sqrt s := Real.sqrt_pos.2 h
    have hS : ContDiffAt ℝ ∞ Real.sqrt s := (contDiffAt_id.sqrt h.ne')
    have hU := (hu.contDiffAt (Ioi_mem_nhds hr)).comp s hS
    have hW := (hw.contDiffAt (Ioi_mem_nhds hr)).comp s hS
    constructor
    · apply hU.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds h] with r hr
      change 0 < r at hr
      simp only [Function.comp_apply, choquardSquaredPath, ite_eq_right hr.not_gt, f]
    · apply hW.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds h] with r hr
      change 0 < r at hr
      simp only [Function.comp_apply, choquardSquaredPath, ite_eq_right hr.not_gt, f]

end
end C19SchrodingerPoisson
