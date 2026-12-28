/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.DiskGeom

/-! ## 1. The hyperbolic distance of the unit disk -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped ComplexConjugate

namespace MLC.Moving
open MLC.Pick

/-- the hyperbolic distance of the unit disk, of curvature `-1` -/
noncomputable def dD (u v : ℂ) : ℝ := Real.log ((1 + ‖φ v u‖) / (1 - ‖φ v u‖))

lemma φ_comm (u v : ℂ) : ‖φ v u‖ = ‖φ u v‖ := by
  rw [φ, φ, norm_div, norm_div, norm_sub_rev]
  congr 1
  rw [← RCLike.norm_conj (1 - conj v * u)]; congr 1; simp [mul_comm]

lemma dD_comm (u v : ℂ) : dD u v = dD v u := by rw [dD, dD, φ_comm]

lemma log_mono {r s : ℝ} (hr : 0 ≤ r) (h : r ≤ s) (hs : s < 1) :
    Real.log ((1 + r) / (1 - r)) ≤ Real.log ((1 + s) / (1 - s)) := by
  apply Real.log_le_log (div_pos (by linarith) (by linarith))
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

lemma dD_nonneg {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) : 0 ≤ dD u v := by
  have := log_mono le_rfl (norm_nonneg (φ v u)) (φ_lt hv hu)
  rwa [add_zero, sub_zero, div_one, Real.log_one] at this

@[simp] lemma dD_self (u : ℂ) : dD u u = 0 := by simp [dD, φ]

lemma dD_zero (u : ℂ) : dD u 0 = Real.log (E u) := by simp [dD, φ, E]

lemma φ_inv {a u v : ℂ} (ha : ‖a‖ < 1) (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    ‖φ (φ a v) (φ a u)‖ = ‖φ v u‖ :=
  by
  refine le_antisymm (φ_le (φ_diff ha) (fun z hz => φ_lt ha hz) hu hv) ?_
  have ha' : ‖-a‖ < 1 := by rwa [norm_neg]
  have := φ_le (φ_diff ha') (fun z hz => φ_lt ha' hz) (φ_lt ha hu) (φ_lt ha hv)
  rwa [φ_neg ha hu, φ_neg ha hv] at this

lemma dD_tri {u v w : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) (hw : ‖w‖ < 1) :
    dD u w ≤ dD u v + dD v w :=
  by
  have h1 := E_tri (φ_lt hw hu) (φ_lt hw hv)
  rw [φ_inv hw hu hv] at h1
  have h2 : ∀ x : ℂ, dD x w = Real.log (E (φ w x)) := fun x => rfl
  have h3 := φ_lt hv hu
  have h4 : 0 < (1 + ‖φ v u‖) / (1 - ‖φ v u‖) := div_pos (by positivity) (by linarith)
  rw [h2, h2, dD, add_comm, ← Real.log_mul (E_pos (φ_lt hw hv)).ne' h4.ne']
  exact Real.log_le_log (E_pos (φ_lt hw hu)) h1

lemma sq_of_dD {u v : ℂ} {M : ℝ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) (h : dD u v ≤ M) :
    ‖u - v‖ ^ 2 ≤ Real.exp M * ((1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2)) := by
  have h1 := φ_lt hv hu
  have h0 := norm_nonneg (φ v u)
  have h2 : (1 + ‖φ v u‖) / (1 - ‖φ v u‖) ≤ Real.exp M := by
    rwa [← Real.log_le_iff_le_exp (div_pos (by linarith) (by linarith))]
  have h3 := φ_sq hv hu
  have hd := norm_pos_iff.2 (den_ne hv hu)
  have h4 : ‖u - v‖ ^ 2 = ‖φ v u‖ ^ 2 * ‖1 - conj v * u‖ ^ 2 := by
    rw [φ, norm_div, div_pow, div_mul_cancel₀ _ (by positivity)]
  rw [eq_div_iff (by positivity)] at h3
  rw [← h3, h4, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [div_le_iff₀ (by linarith)] at h2
  nlinarith [Real.exp_pos M]

lemma dD_of_sq {u v : ℂ} {T : ℝ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) (hT : 0 ≤ T)
    (h : ‖u - v‖ ^ 2 ≤ T * ((1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2))) : dD u v ≤ Real.log (4 * (1 + T)) := by
  have h1 := φ_bound hu hv hT h
  have h2 := φ_lt hv hu
  have h0 := norm_nonneg (φ v u)
  refine Real.log_le_log (div_pos (by linarith) (by linarith)) ?_
  rw [div_le_iff₀ (by linarith)]
  rw [div_le_iff₀ (by positivity)] at h1
  nlinarith

lemma dD_of_near {u v : ℂ} {q : ℝ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) (hq : q ≤ 1 / 4)
    (h : ‖u - v‖ ≤ q * (1 - ‖v‖)) : dD u v ≤ 1 := by
  have h1 : ‖φ v u‖ ≤ 1 / 4 := by
    have hd := norm_pos_iff.2 (den_ne hv hu)
    rw [φ, norm_div, div_le_iff₀ hd]
    have h2 : 1 - ‖v‖ ≤ ‖1 - conj v * u‖ := by
      have := norm_sub_norm_le (1 : ℂ) (conj v * u)
      rw [norm_one, norm_mul, RCLike.norm_conj] at this
      nlinarith [norm_nonneg v]
    have h3 : 0 < 1 - ‖v‖ := by linarith
    nlinarith
  have h2 := log_mono (norm_nonneg _) h1 (by norm_num)
  refine h2.trans ?_
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (1 + 1 / 4) / (1 - 1 / 4) by norm_num)
  refine this.trans (by norm_num)

lemma dD_defect {u v : ℂ} {M : ℝ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) (h : dD u v ≤ M) :
    1 - ‖u‖ ≤ (2 + 4 * Real.exp M) * (1 - ‖v‖) :=
  defect_le hu hv (Real.exp_pos M).le (sq_of_dD hu hv h)

lemma dD_norm {u v : ℂ} {M : ℝ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) (h : dD u v ≤ M) :
    ‖u - v‖ ≤ (4 + 8 * Real.exp M) * (1 - ‖v‖) :=
  by
  have h1 := sq_of_dD hu hv h
  have h2 := dD_defect hu hv h
  have hM := Real.exp_pos M
  have h3 : 1 - ‖u‖ ^ 2 ≤ 2 * (1 - ‖u‖) := by nlinarith [norm_nonneg u]
  have h4 : 1 - ‖v‖ ^ 2 ≤ 2 * (1 - ‖v‖) := by nlinarith [norm_nonneg v]
  have h5 : 0 < 1 - ‖v‖ := by linarith
  refine le_of_sq_le_sq ?_ (by positivity)
  calc
    ‖u - v‖ ^ 2 ≤
        Real.exp M * ((2 * ((2 + 4 * Real.exp M) * (1 - ‖v‖))) * (2 * (1 - ‖v‖))) :=
      by
      refine h1.trans ?_
      have := (Pick.pos hu).le; have := (Pick.pos hv).le
      gcongr; linarith
    _ ≤ _ := by
      nlinarith [mul_pos hM (sq_pos_of_pos h5), mul_pos (mul_pos hM hM) (sq_pos_of_pos h5),
        sq_pos_of_pos h5]

/-- distances from the origin and defects -/
lemma dD_zero_bounds {u : ℂ} (hu : ‖u‖ < 1) :
    Real.log (1 / (1 - ‖u‖)) ≤ dD u 0 ∧ dD u 0 ≤ Real.log (2 / (1 - ‖u‖)) := by
  have h1 : 0 < 1 - ‖u‖ := by linarith
  rw [dD_zero, E]
  constructor
  · apply Real.log_le_log (by positivity); gcongr; linarith [norm_nonneg u]
  · apply Real.log_le_log (div_pos (by linarith [norm_nonneg u]) h1); gcongr; linarith

/-- Schwarz-Pick -/
lemma dD_pick {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hm : ∀ z : ℂ, ‖z‖ < 1 → ‖f z‖ < 1) {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    dD (f u) (f v) ≤ dD u v :=
  log_mono (norm_nonneg _) (φ_le hf hm hu hv) (φ_lt hv hu)

/-- Schwarz-Pick on the disk of radius `1 - ε`, for points of defect at least `2 ε` -/
lemma dD_pick_sub {f : ℂ → ℂ} {ε M : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hf : DifferentiableOn ℂ f (ball 0 (1 - ε))) (hm : MapsTo f (ball 0 (1 - ε)) (ball 0 1))
    {u v : ℂ} (hu : ‖u‖ ≤ 1 - 2 * ε) (hv : ‖v‖ ≤ 1 - 2 * ε) (h : dD u v ≤ M) :
    dD (f u) (f v) ≤ Real.log (4 * (1 + 64 * Real.exp M)) :=
  by
  have hρ : 0 < 1 - ε := by linarith
  have hin : ∀ z : ℂ, ‖z‖ < 1 → ((1 - ε : ℝ) : ℂ) * z ∈ ball (0 : ℂ) (1 - ε) := fun z hz =>
    by rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hρ.le]; nlinarith
  have hg : DifferentiableOn ℂ (fun z => f (((1 - ε : ℝ) : ℂ) * z)) (ball 0 1) :=
    hf.comp (by fun_prop) fun z hz => hin z (by simpa using hz)
  have hc : ((1 - ε : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hn : ∀ w : ℂ, ‖w / ((1 - ε : ℝ) : ℂ)‖ = ‖w‖ / (1 - ε) := fun w => by
    rw [norm_div, norm_real, Real.norm_of_nonneg hρ.le]
  have hs :
    ∀ w : ℂ,
      ‖w‖ ≤ 1 - 2 * ε →
        ‖w / ((1 - ε : ℝ) : ℂ)‖ < 1 ∧ 1 - ‖w‖ ^ 2 ≤ 4 * (1 - ‖w / ((1 - ε : ℝ) : ℂ)‖ ^ 2) :=
    fun w hw => by
    have h0 := norm_nonneg w
    rw [hn]
    have h1 : ‖w‖ / (1 - ε) < 1 := by rw [div_lt_one hρ]; linarith
    refine ⟨h1, ?_⟩
    have h2 : (1 - ‖w‖) / 2 ≤ 1 - ‖w‖ / (1 - ε) := by
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hρ]; nlinarith
    have h3 : 0 ≤ ‖w‖ / (1 - ε) := by positivity
    nlinarith
  obtain ⟨u1, u2⟩ := hs u hu
  obtain ⟨v1, v2⟩ := hs v hv
  have h1 := dD_pick hg (fun z hz => by simpa using hm (hin z hz)) u1 v1
  simp only [mul_div_cancel₀ _ hc] at h1
  refine h1.trans (dD_of_sq u1 v1 (by positivity) ?_)
  have h2 := sq_of_dD (by linarith) (by linarith) h
  rw [← sub_div, hn, div_pow]
  have h3 :
    ‖u - v‖ ^ 2 ≤
      16 * Real.exp M *
        ((1 - ‖u / ((1 - ε : ℝ) : ℂ)‖ ^ 2) * (1 - ‖v / ((1 - ε : ℝ) : ℂ)‖ ^ 2)) :=
    by
    refine h2.trans ?_
    have := (Pick.pos u1).le; have := (Pick.pos v1).le
    have := (Pick.pos (show ‖v‖ < 1 by linarith)).le
    calc
      _ ≤
          Real.exp M *
            ((4 * (1 - ‖u / ((1 - ε : ℝ) : ℂ)‖ ^ 2)) *
              (4 * (1 - ‖v / ((1 - ε : ℝ) : ℂ)‖ ^ 2))) :=
        by gcongr
      _ = _ := by ring
  rw [div_le_iff₀ (by positivity)]
  have h4 : (1 : ℝ) / 4 ≤ (1 - ε) ^ 2 := by nlinarith
  refine h3.trans ?_
  have h5 :
    0 ≤
      Real.exp M *
        ((1 - ‖u / ((1 - ε : ℝ) : ℂ)‖ ^ 2) * (1 - ‖v / ((1 - ε : ℝ) : ℂ)‖ ^ 2)) :=
    mul_nonneg (Real.exp_pos M).le (mul_nonneg (Pick.pos u1).le (Pick.pos v1).le)
  nlinarith

end MLC.Moving
