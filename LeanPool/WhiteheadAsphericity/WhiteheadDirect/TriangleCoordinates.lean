/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Pause

/-!
# Real coordinates for the triangular characteristic map

The radial coordinate is the sum of the two nonconstant barycentric
coordinates. For fixed positive radius the transverse coordinate is
strictly increasing on its full interval, with endpoints zero and one.
-/

@[expose] public section

open Set
noncomputable section
namespace WhiteheadDirect.Triangle.Coordinates

/-- The piecewise-linear bound on the radial coordinate along an edge of the parameter square. -/
def height (s : ℝ) := min (3 * s) (min 1 (3 - 3 * s))
/-- The radial coordinate that decreases to zero as the second parameter increases. -/
def rad (s t : ℝ) := (1 - t) * height s
/-- The bounded correction to the transverse coordinate used near the two ends. -/
def skew (s : ℝ) := max (-(1/3)) (min (2 * s - 1) (1/3))
/-- Correct the transverse coordinate by the radius-dependent skew. -/
def transverse (r s : ℝ) := s + r * skew s

theorem transverse_strict {r : ℝ} (hr : 0 ≤ r) : StrictMono (transverse r) := by
  intro s t h
  have hs : skew s ≤ skew t :=
    max_le_max le_rfl (min_le_min (by linarith) le_rfl)
  exact add_lt_add_of_lt_of_le h (mul_le_mul_of_nonneg_left hs hr)

theorem at_left {r : ℝ} (hr : r ≤ 1) : transverse r (r / 3) = 0 := by
  unfold transverse skew
  rw [max_eq_left (le_trans (min_le_left _ _) (by linarith))]
  ring

theorem at_right {r : ℝ} (hr : r ≤ 1) : transverse r (1 - r / 3) = 1 := by
  unfold transverse skew
  rw [min_eq_right (by linarith),max_eq_right (by norm_num)]
  ring

theorem height_bounds (s : ℝ) :
    height s ≤ 3 * s ∧ height s ≤ 1 ∧ height s ≤ 3 - 3 * s := by
  unfold height
  exact ⟨min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩

theorem rad_bounds {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ rad s t ∧ rad s t ≤ height s := by
  have hh : 0 ≤ height s :=
    le_min (by linarith [hs.1]) (le_min zero_le_one (by linarith [hs.2]))
  exact ⟨mul_nonneg (sub_nonneg.mpr ht.2) hh,
    mul_le_of_le_one_left hh (sub_le_self 1 ht.1)⟩

theorem bounds {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ rad s t ∧ rad s t ≤ 1 ∧
      0 ≤ transverse (rad s t) s ∧ transverse (rad s t) s ≤ 1 := by
  obtain ⟨hr,hh⟩ := rad_bounds hs ht
  obtain ⟨ha,hb,hc⟩ := height_bounds s
  have hu := hh.trans hb
  have h := (transverse_strict hr).monotone
  exact ⟨hr,hu,(at_left hu).symm.trans_le (h (by linarith)),
    (h (show s ≤ 1 - rad s t / 3 by linarith)).trans_eq (at_right hu)⟩

theorem inside {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < rad s t ∧ rad s t < 1 ∧
      0 < transverse (rad s t) s ∧ transverse (rad s t) s < 1 := by
  have hh : 0 < height s :=
    lt_min (by linarith [hs.1]) (lt_min zero_lt_one (by linarith [hs.2]))
  have hr : 0 < rad s t := mul_pos (sub_pos.mpr ht.2) hh
  have hw : rad s t < height s := mul_lt_of_lt_one_left hh (sub_lt_self 1 ht.1)
  obtain ⟨ha,hb,hc⟩ := height_bounds s
  have hu := hw.trans_le hb
  have h := transverse_strict hr.le
  exact ⟨hr,hu,(at_left hu.le).symm.trans_lt (h (by linarith)),
    (h (show s < 1 - rad s t / 3 by linarith)).trans_eq (at_right hu.le)⟩

theorem recover {s t u v : ℝ} (hr : 0 < rad s t)
    (er : rad s t = rad u v) (eq : transverse (rad s t) s = transverse (rad u v) u) :
    s = u ∧ t = v := by
  rw [← er] at eq
  obtain rfl := (transverse_strict hr.le).injective eq
  have hn : height s ≠ 0 := fun h => hr.ne' (by simp [rad,h])
  have h : 1 - t = 1 - v := mul_right_cancel₀ hn er
  exact ⟨rfl,by linarith⟩

theorem hits {r q : ℝ} (hr : 0 < r) (hu : r ≤ 1) (hq : q ∈ Icc (0 : ℝ) 1) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, rad s t = r ∧ transverse r s = q := by
  have hc : Continuous (transverse r) := by unfold transverse skew; fun_prop
  have he : q ∈ Icc (transverse r (r / 3)) (transverse r (1 - r / 3)) := by
    rwa [at_left hu,at_right hu]
  obtain ⟨s,⟨hs,hs'⟩,eq⟩ := intermediate_value_Icc (by linarith : r / 3 ≤ 1 - r / 3)
    hc.continuousOn he
  have hh : r ≤ height s := le_min (by linarith) (le_min hu (by linarith))
  have hp := hr.trans_le hh
  refine ⟨s,⟨by linarith,by linarith⟩,1 - r / height s,
    ⟨sub_nonneg.mpr ((div_le_one₀ hp).mpr hh),sub_le_self 1 (div_nonneg hr.le hp.le)⟩,?_,eq⟩
  rw [rad,sub_sub_cancel,div_mul_cancel₀ _ hp.ne']

end WhiteheadDirect.Triangle.Coordinates
