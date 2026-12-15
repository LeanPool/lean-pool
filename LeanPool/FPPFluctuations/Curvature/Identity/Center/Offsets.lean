/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Scale

/-! Height arguments of the joined tests at a doubling step. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The two deterministic comparisons for transverse units used at each step. -/
theorem center_scaleW_compare (μ : PtNorm 1) (t : ℝ) {l s : ℝ} (hl : 0 < l) (hls : l ≤ s) :
    scaleW μ l t ≤ scaleW μ s t ∧ scaleW μ s t ≤ s / l * scaleW μ l t := by
  have hQ := (Provider.scaleR_spec μ hl t).1
  have hQs := (Provider.scaleR_spec μ (hl.trans_le hls) t).1
  refine ⟨pow_le_pow_left₀ hQ.le (scaleR_mono μ hl hls t) 2, ?_⟩
  have hs := pow_le_pow_left₀ hQs.le (scaleR_le_sqrt_mul μ hl hls t) 2
  rw [mul_pow, Real.sq_sqrt (div_nonneg (hl.trans_le hls).le hl.le)] at hs
  exact hs

/-- At the center line the physical offset of the visit is its scaled height times the width. -/
theorem center_offset_eq_scaled (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i y : ℤ)
    {r : ℝ} (hr : 0 < r) (x : Vertex 1) :
    |lineOffset t (y - t * (i * L)) x| =
      |scaledY μ t (cutSite L i y) r x| * scaleW μ r t := by
  have ho : lineOffset t (y - t * (i * L)) (cutSite L i y) = 0 := by
    change (y : ℝ) - (y - t * (i * L)) - t * ↑(i * (L : ℤ)) = 0
    push_cast
    ring
  have hd := lineOffset_sub t (y - t * (i * L)) (cutSite L i y) x
  rw [ho, sub_zero] at hd
  rw [hd, scaledY, abs_div, abs_of_pos (scaleW_pos μ hr t), div_mul_cancel₀ _ (scaleW_pos μ hr
    t).ne']

/-- The three original visits are controlled by the two normalized displacements.
A fourth point is also controlled if it continues the first chord for one layer. -/
theorem center_step_offsets (μ : PtNorm 1) (t h R : ℝ)
    {r l L : ℝ} (hr : 0 < r) (hrl : r ≤ l) (hLl : L ≤ l)
    (hR : 0 ≤ R) (hW : 1 ≤ scaleW μ l t)
    (o x y : Vertex 1) (ho : |lineOffset t h o| ≤ R * scaleW μ r t) :
    let X := |lineOffset t 0 (x - o)| / scaleW μ l t
    let Y := |lineOffset t 0 (y - o)| / scaleW μ (2 * l) t
    let H := (R + 3) * (2 + X + Y) * scaleW μ l t
    |lineOffset t h o| ≤ H ∧ |lineOffset t h x| ≤ H ∧ |lineOffset t h y| ≤ H ∧
      ∀ z : Vertex 1,
        |lineOffset t 0 (z - o)| ≤ (L / l) * |lineOffset t 0 (x - o)| + 1 / 2 →
          |lineOffset t h z| ≤ H := by
  dsimp only
  let W := scaleW μ l t
  let X := |lineOffset t 0 (x - o)| / W
  let Y := |lineOffset t 0 (y - o)| / scaleW μ (2 * l) t
  have hl := hr.trans_le hrl
  have h2l : l ≤ 2 * l := by linarith only [hl]
  have hWp : 0 < W := scaleW_pos μ hl t
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hY : 0 ≤ Y := div_nonneg (abs_nonneg _) (scaleW_pos μ (hl.trans_le h2l) t).le
  have hw2 := (center_scaleW_compare μ t hl h2l).2
  rw [mul_div_cancel_right₀ _ hl.ne'] at hw2
  have ho' := ho.trans (mul_le_mul_of_nonneg_left (center_scaleW_compare μ t hr hrl).1 hR)
  have heX : |lineOffset t 0 (x - o)| = X * W := (div_mul_cancel₀ _ hWp.ne').symm
  have heY : |lineOffset t 0 (y - o)| = Y * scaleW μ (2 * l) t :=
    (div_mul_cancel₀ _ (scaleW_pos μ (hl.trans_le h2l) t).ne').symm
  have hb (v : Vertex 1) :
      |lineOffset t h v| ≤ |lineOffset t h o| + |lineOffset t 0 (v - o)| := by
    rw [← lineOffset_sub t h o v, add_comm]
    exact (by rw [sub_add_cancel] : |lineOffset t h v| =
      |(lineOffset t h v - lineOffset t h o) + lineOffset t h o|).le.trans (abs_add_le ..)
  have hm (F : ℝ) (hF : F ≤ (R + 3) * (2 + X + Y)) :
      F * W ≤ (R + 3) * (2 + X + Y) * W := mul_le_mul_of_nonneg_right hF hWp.le
  change _ ≤ (R + 3) * (2 + X + Y) * W ∧ _ ∧ _ ∧ _
  refine ⟨ho'.trans (hm _ ?_), ?_, ?_, ?_⟩
  · nlinarith only [hR, hX, hY, mul_nonneg hR (add_nonneg hX hY)]
  · have hh := (hb x).trans (add_le_add ho' heX.le)
    rw [← add_mul] at hh
    exact hh.trans (hm _ (by nlinarith only [hR, hX, hY, mul_nonneg hR (add_nonneg hX hY)]))
  · have hh := (hb y).trans (add_le_add ho' (heY.le.trans (mul_le_mul_of_nonneg_left hw2 hY)))
    rw [show R * W + Y * (2 * W) = (R + 2 * Y) * W by ring] at hh
    exact hh.trans (hm _ (by nlinarith only [hR, hX, hY, mul_nonneg hR (add_nonneg hX hY)]))
  · intro z hz
    have hz' := hz.trans (add_le_add
      (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hl).mpr hLl)) (show (1 : ℝ) / 2 ≤ W by
      linarith))
    rw [heX, ← add_one_mul] at hz'
    have hh := (hb z).trans (add_le_add ho' hz')
    rw [← add_mul] at hh
    exact hh.trans (hm _ (by nlinarith only [hR, hX, hY, mul_nonneg hR (add_nonneg hX hY)]))

/-- Uniform height arguments for the tested pairs from a bound on both physical offsets. -/
theorem center_step_profileH (μ : PtNorm 1) (t h : ℝ)
    {l M : ℝ} (hl : 0 < l) (hM : 0 ≤ M) {x y : Vertex 1}
    (hx : |lineOffset t h x| ≤ M * scaleW μ l t)
    (hy : |lineOffset t h y| ≤ M * scaleW μ l t) :
    1 ≤ profileH μ t h (3 * l) x y ∧
      profileH μ t h (3 * l) x y ≤ 2 + 2 * M := by
  have hl3 : l ≤ 3 * l := by linarith only [hl]
  have hw := (center_scaleW_compare μ t hl hl3).1
  have hws := scaleW_pos μ (hl.trans_le hl3) t
  unfold profileH
  constructor
  · have h := div_nonneg (add_nonneg (abs_nonneg (lineOffset t h x)) (abs_nonneg (lineOffset t h
  y))) hws.le
    linarith
  · refine add_le_add le_rfl ((div_le_iff₀ hws).mpr ?_)
    exact (add_le_add hx hy).trans (by
      have hh := mul_le_mul_of_nonneg_left hw (show 0 ≤ 2 * M by positivity)
      linarith only [hh])

end FPPCurvature
