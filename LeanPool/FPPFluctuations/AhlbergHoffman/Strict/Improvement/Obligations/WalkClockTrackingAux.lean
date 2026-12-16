/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WalkClockTrackingAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CommonVertexOfPointAux

/-! Clock and path tracking for road walks. -/

@[expose] public section

open Set

namespace AhlbergHoffman.Strict.Improvement.WalkClockTrackingAux

/-- Interpolate from `t` to `u` using the running maximum, with linear slack `s`. -/
noncomputable def clock (F : ℝ → ℝ) (L t u s y : ℝ) : ℝ :=
  t + (u - t - s) * ((running F y - running F 0) / (running F L - running F 0)) +
    s * (y / L)

theorem clock_properties {F : ℝ → ℝ} (hF : Continuous F) {L t u s B : ℝ}
    (hL : 0 < L) (hs : 0 < s) (hB : 0 ≤ B) (hΔ : 4 * B + s ≤ u - t)
    (hback : ∀ x y, 0 ≤ x → x ≤ y → y ≤ L → F x ≤ F y + B)
    (h0 : |F 0 - t| ≤ B) (h1 : |F L - u| ≤ B) :
    ContinuousOn (clock F L t u s) (Icc 0 L) ∧
      StrictMonoOn (clock F L t u s) (Icc 0 L) ∧
      clock F L t u s 0 = t ∧ clock F L t u s L = u ∧
      ∀ y ∈ Icc 0 L, |F y - clock F L t u s y| ≤ 3 * B + s := by
  have hm := running_mono (L := L) hF
  have hz : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hl : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
  have hb1 := running_bounds hF hback hl
  have he0 := abs_le.mp h0
  have he1 := abs_le.mp h1
  have hm0 : running F 0 = F 0 := running_zero F
  have hD : 0 < running F L - running F 0 := by
    rw [hm0]
    linarith only [hb1.1, he0.2, he1.1, hΔ, hB, hs]
  have ha : 0 ≤ u - t - s := by linarith only [hΔ, hB]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hc := running_continuousOn (L := L) hF
    exact (continuousOn_const.add (continuousOn_const.mul
      ((hc.sub continuousOn_const).div_const _))).add
      (continuousOn_const.mul (continuousOn_id.div_const _))
  · intro x hx y hy hxy
    have hr := div_le_div_of_nonneg_right (sub_le_sub_right (hm hx hy hxy.le) (running F 0)) hD.le
    have hv := mul_lt_mul_of_pos_left ((div_lt_div_iff_of_pos_right hL).mpr hxy) hs
    have hw := mul_le_mul_of_nonneg_left hr ha
    dsimp only [clock]
    linarith only [hv, hw]
  · simp only [clock, sub_self, zero_div, mul_zero, add_zero]
  · rw [clock, div_self hD.ne', div_self hL.ne']
    ring
  · intro y hy
    let r := (running F y - running F 0) / (running F L - running F 0)
    let v := y / L
    have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr (hm hz hy hy.1)) hD.le
    have hr1 : r ≤ 1 := (div_le_one hD).mpr (sub_le_sub_right (hm hy hl hy.2) _)
    have hv0 : 0 ≤ v := div_nonneg hy.1 hL.le
    have hv1 : v ≤ 1 := (div_le_one hL).mpr hy.2
    have hrD : (running F L - running F 0) * r = running F y - running F 0 :=
      mul_div_cancel₀ _ hD.ne'
    have hid : clock F L t u s y - running F y =
        (t - running F 0) * (1 - r) + (u - running F L) * r + s * (v - r) := by
      dsimp only [clock, v]
      nlinarith only [hrD]
    have e0 : -B ≤ t - running F 0 ∧ t - running F 0 ≤ B := by
      rw [hm0]
      constructor <;> linarith only [he0.1, he0.2]
    have e1 : -(2 * B) ≤ u - running F L ∧ u - running F L ≤ B := by
      constructor <;> linarith only [hb1.1, hb1.2, he1.1, he1.2]
    have hc : |clock F L t u s y - running F y| ≤ 2 * B + s := by
      rw [hid, abs_le]
      have p0 := mul_nonneg (by linarith only [e0.1, hB] : 0 ≤ t - running F 0 + 2 * B)
        (sub_nonneg.mpr hr1)
      have p1 := mul_nonneg (by linarith only [e1.1] : 0 ≤ u - running F L + 2 * B) hr0
      have q0 := mul_nonneg (by linarith only [e0.2, hB] : 0 ≤ 2 * B - (t - running F 0))
        (sub_nonneg.mpr hr1)
      have q1 := mul_nonneg (by linarith only [e1.2, hB] : 0 ≤ 2 * B - (u - running F L)) hr0
      have vlow := mul_nonneg hs.le (by linarith only [hv0, hr1] : 0 ≤ v - r + 1)
      have vhigh := mul_nonneg hs.le (by linarith only [hv1, hr0] : 0 ≤ 1 - (v - r))
      constructor <;> nlinarith only [p0, p1, q0, q1, vlow, vhigh]
    have hb := running_bounds hF hback hy
    have he : |F y - running F y| ≤ B := abs_le.mpr ⟨by linarith only [hb.2], by linarith only
      [hb.1, hB]⟩
    calc
      |F y - clock F L t u s y| ≤ |F y - running F y| + |running F y - clock F L t u s y| :=
        abs_sub_le _ _ _
      _ ≤ B + (2 * B + s) := add_le_add he (by rwa [abs_sub_comm])
      _ = 3 * B + s := by ring

variable {μ : PlaneNorm} {f : FlatFace μ}

theorem frame_tracking (g : RoadGeometry f) (x : Plane) (c E B : ℝ)
    (hE : |abCoord g x 0 - c| ≤ E) (hB : |abCoord g x 1| ≤ B) :
    ‖g.frame (x - c • directionA g)‖ ≤ E + B := by
  have hs0 := s_pos' g
  have hs1 : (g.s : ℝ) ≤ 1 := (s_lt' g).le.trans (by norm_num)
  have hE0 := (abs_nonneg _).trans hE
  have hB0 := (abs_nonneg _).trans hB
  have hscale (a : ℝ) : |(g.s : ℝ) * a| ≤ |a| := by
    rw [abs_mul, abs_of_pos hs0]
    exact mul_le_of_le_one_left (abs_nonneg _) hs1
  refine (pi_norm_le_iff_of_nonneg (add_nonneg hE0 hB0)).mpr fun i => ?_
  rw [Real.norm_eq_abs, map_sub, map_smul, frame_directionA]
  fin_cases i
  · change |g.frame x 0 - c * 1| ≤ E + B
    rw [mul_one, frame_apply_zero]
    calc
      |abCoord g x 0 + (g.s : ℝ) * abCoord g x 1 - c| =
          |(abCoord g x 0 - c) + (g.s : ℝ) * abCoord g x 1| := by congr 1; ring
      _ ≤ |abCoord g x 0 - c| + |(g.s : ℝ) * abCoord g x 1| := abs_add_le _ _
      _ ≤ E + B := add_le_add hE ((hscale _).trans hB)
  · change |g.frame x 1 - c * (g.s : ℝ)| ≤ E + B
    rw [frame_apply_one]
    calc
      |(g.s : ℝ) * abCoord g x 0 + abCoord g x 1 - c * (g.s : ℝ)| =
          |(g.s : ℝ) * (abCoord g x 0 - c) + abCoord g x 1| := by congr 1; ring
      _ ≤ |(g.s : ℝ) * (abCoord g x 0 - c)| + |abCoord g x 1| := abs_add_le _ _
      _ ≤ E + B := add_le_add ((hscale _).trans hE) hB

theorem clock_eq_walkClock (g : RoadGeometry f) (n : ℕ+) (w : AnyWalk)
    (t u y : ℝ) :
    clock (abscissa g n w) (w.length : ℝ) t u (g.s : ℝ) y = walkClock g n t u w y := by
  have he (a : ℝ) :
      running (abscissa g n w) a =
        sSup ((fun z => abCoord g ((1 / (n : ℝ)) • w.pos z) 0) '' Icc 0 a) := by
    unfold running
    congr 1
    apply image_congr
    intro z hz
    exact abscissa_eq g n w hz.1
  unfold clock walkClock
  rw [he y, he 0, he _]

end AhlbergHoffman.Strict.Improvement.WalkClockTrackingAux
