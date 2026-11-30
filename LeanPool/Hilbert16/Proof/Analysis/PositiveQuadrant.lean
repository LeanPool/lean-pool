/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Recognizing a negative quadrant from its positive boundary axes -/

@[expose] public section

open Set Filter
open scoped Topology ContDiff

namespace Hilbert16

/-- Two transverse smooth functions, vanishing on the respective positive coordinate
axes and negative on the opposite axes, are both negative on a small positive square.

Source: the local factor-coordinate argument in manuscript §2.1, lines 185–193.
Proof: right slopes give zero tangential derivatives and nonpositive normal derivatives.
Injectivity of the combined differential makes the normal derivatives strictly negative.
Continuity preserves their signs near zero; the mean value theorem on coordinate segments
then gives strict negativity in the positive quadrant. -/
theorem negative_on_small_positive_quadrant
    (f g : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) (hU : IsOpen U) (h0 : (0 : ℝ × ℝ) ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hinj : Function.Injective (fun v ↦ (fderiv ℝ f 0 v, fderiv ℝ g 0 v)))
    (a b R : ℝ) (ha : 0 < a) (hb : 0 < b) (hR : 0 < R)
    (hx : ∀ x ∈ Ioc 0 a, f (x, 0) = 0 ∧ g (x, 0) < 0)
    (hy : ∀ y ∈ Ioc 0 b, g (0, y) = 0 ∧ f (0, y) < 0) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
      ∀ z ∈ Ioo (0 : ℝ) r ×ˢ Ioo (0 : ℝ) r, z ∈ U ∧ f z < 0 ∧ g z < 0 := by
  have hf' := (hf.contDiffAt (hU.mem_nhds h0)).differentiableAt (by simp)
  have hg' := (hg.contDiffAt (hU.mem_nhds h0)).differentiableAt (by simp)
  have slopes (q : ℝ × ℝ → ℝ) (hq : DifferentiableAt ℝ q 0) (hq0 : q 0 = 0)
      (v : ℝ × ℝ) :
      Tendsto (fun t : ℝ ↦ q (t • v) / t) (𝓝[>] (0 : ℝ))
        (𝓝 (fderiv ℝ q 0 v)) := by
    have hv : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have hq' : HasFDerivAt q (fderiv ℝ q 0) ((0 : ℝ) • v) := by
      simpa using hq.hasFDerivAt
    have hd := hq'.comp_hasDerivAt 0 hv
    simpa [slope_fun_def_field, hq0] using
      (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  have hfx : fderiv ℝ f 0 (1, 0) = 0 := by
    apply tendsto_nhds_unique (slopes f hf' hf0 (1, 0))
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT ha] with t ht
    simp [hx t ⟨ht.1, ht.2.le⟩]
  have hgy : fderiv ℝ g 0 (0, 1) = 0 := by
    apply tendsto_nhds_unique (slopes g hg' hg0 (0, 1))
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT hb] with t ht
    simp [hy t ⟨ht.1, ht.2.le⟩]
  have hfy : fderiv ℝ f 0 (0, 1) < 0 := by
    have hn : fderiv ℝ f 0 (0, 1) ≤ 0 := by
      apply le_of_tendsto (slopes f hf' hf0 (0, 1))
      filter_upwards [Ioo_mem_nhdsGT hb] with t ht
      simpa using (div_neg_of_neg_of_pos (hy t ⟨ht.1, ht.2.le⟩).2 ht.1).le
    apply lt_of_le_of_ne hn
    intro he
    have hv := hinj (a₁ := (0, 1)) (a₂ := 0) (by simp [he, hgy])
    have := congrArg Prod.snd hv
    norm_num at this
  have hgx : fderiv ℝ g 0 (1, 0) < 0 := by
    have hn : fderiv ℝ g 0 (1, 0) ≤ 0 := by
      apply le_of_tendsto (slopes g hg' hg0 (1, 0))
      filter_upwards [Ioo_mem_nhdsGT ha] with t ht
      simpa using (div_neg_of_neg_of_pos (hx t ⟨ht.1, ht.2.le⟩).2 ht.1).le
    apply lt_of_le_of_ne hn
    intro he
    have hv := hinj (a₁ := (1, 0)) (a₂ := 0) (by simp [he, hfx])
    have := congrArg Prod.fst hv
    norm_num at this
  have hfn := ((hf.contDiffAt (hU.mem_nhds h0)).continuousAt_fderiv (by simp)).clm_apply
    (continuousAt_const (y := (0, 1)))
  have hgn := ((hg.contDiffAt (hU.mem_nhds h0)).continuousAt_fderiv (by simp)).clm_apply
    (continuousAt_const (y := (1, 0)))
  have hn : {z | z ∈ U ∧ fderiv ℝ f z (0, 1) < 0 ∧ fderiv ℝ g z (1, 0) < 0}
      ∈ 𝓝 (0 : ℝ × ℝ) := by
    filter_upwards [hU.mem_nhds h0, hfn.eventually (gt_mem_nhds hfy),
      hgn.eventually (gt_mem_nhds hgx)] with z hz hzf hzg
    exact ⟨hz, hzf, hzg⟩
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp hn
  let r := min R (min a (min b ε)) / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : r ≤ R := by
    have := min_le_left R (min a (min b ε)); dsimp [r]; linarith
  have hra : r < a := by
    have := min_le_right R (min a (min b ε))
    have := min_le_left a (min b ε)
    dsimp [r] at *; linarith
  have hrb : r < b := by
    have := min_le_right R (min a (min b ε))
    have := min_le_right a (min b ε)
    have := min_le_left b ε
    dsimp [r] at *; linarith
  have hrε : r < ε := by
    have := min_le_right R (min a (min b ε))
    have := min_le_right a (min b ε)
    have := min_le_right b ε
    dsimp [r] at *; linarith
  have hbox (z : ℝ × ℝ) (hz : z ∈ Icc 0 r ×ˢ Icc 0 r) :
      z ∈ U ∧ fderiv ℝ f z (0, 1) < 0 ∧ fderiv ℝ g z (1, 0) < 0 := by
    apply hεsub
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
    simpa [Real.norm_eq_abs, abs_of_nonneg hz.1.1, abs_of_nonneg hz.2.1] using
      And.intro (hz.1.2.trans_lt hrε) (hz.2.2.trans_lt hrε)
  refine ⟨r, hr, hrR, ?_⟩
  rintro ⟨x, y⟩ ⟨hx', hy'⟩
  have hxy := hbox (x, y) ⟨⟨hx'.1.le, hx'.2.le⟩, ⟨hy'.1.le, hy'.2.le⟩⟩
  refine ⟨hxy.1, ?_, ?_⟩
  · have hd (t : ℝ) (ht : t ∈ Icc 0 y) :
        HasDerivAt (fun t ↦ f (x, t)) (fderiv ℝ f (x, t) (0, 1)) t := by
      have hz := (hbox (x, t) ⟨⟨hx'.1.le, hx'.2.le⟩, ⟨ht.1, ht.2.trans hy'.2.le⟩⟩).1
      exact ((hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
        |>.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
    have hanti : StrictAntiOn (fun t ↦ f (x, t)) (Icc 0 y) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      intro t ht
      have ht' := interior_subset ht
      rw [(hd t ht').deriv]
      exact (hbox (x, t) ⟨⟨hx'.1.le, hx'.2.le⟩, ⟨ht'.1, ht'.2.trans hy'.2.le⟩⟩).2.1
    simpa [(hx x ⟨hx'.1, hx'.2.le.trans hra.le⟩).1] using
      hanti ⟨le_rfl, hy'.1.le⟩ ⟨hy'.1.le, le_rfl⟩ hy'.1
  · have hd (t : ℝ) (ht : t ∈ Icc 0 x) :
        HasDerivAt (fun t ↦ g (t, y)) (fderiv ℝ g (t, y) (1, 0)) t := by
      have hz := (hbox (t, y) ⟨⟨ht.1, ht.2.trans hx'.2.le⟩, ⟨hy'.1.le, hy'.2.le⟩⟩).1
      exact ((hg.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
        |>.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
    have hanti : StrictAntiOn (fun t ↦ g (t, y)) (Icc 0 x) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      intro t ht
      have ht' := interior_subset ht
      rw [(hd t ht').deriv]
      exact (hbox (t, y) ⟨⟨ht'.1, ht'.2.trans hx'.2.le⟩, ⟨hy'.1.le, hy'.2.le⟩⟩).2.2
    simpa [(hy y ⟨hy'.1, hy'.2.le.trans hrb.le⟩).1] using
      hanti ⟨le_rfl, hx'.1.le⟩ ⟨hx'.1.le, le_rfl⟩ hx'.1

end Hilbert16
