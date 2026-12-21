/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AdjacentPitmanTransform
import Mathlib.Tactic

/-! # Adjacent pitman braid -/

@[expose] public section

open Set
open scoped NNReal

namespace PathLaws.DL

-- Package an attained running minimum as a continuous path.
private noncomputable def minimumPath (f : NonnegativePath) : NonnegativePath :=
  ⟨runningGapMinimum f 0, continuous_runningGapMinimum f 0⟩

private theorem minimumPath_le (f : NonnegativePath) (t u : ℝ≥0) (hu : u ≤ t) :
    minimumPath f t ≤ f u := by
  -- Compare with the value at a point in the interval.
  simpa only [minimumPath, ContinuousMap.coe_mk, ContinuousMap.zero_apply, sub_zero] using
    runningGapMinimum_le f 0 t u hu

private theorem minimumPath_attained (f : NonnegativePath) (t : ℝ≥0) :
    ∃ u : ℝ≥0, u ≤ t ∧ minimumPath f t = f u := by
  -- The continuous path attains its minimum on the closed interval.
  obtain ⟨u, hu, h, _⟩ := runningGapMinimum_attained f 0 t
  refine ⟨u, hu.2, ?_⟩
  simpa only [minimumPath, ContinuousMap.coe_mk, ContinuousMap.zero_apply, sub_zero] using h

private theorem minimumPath_antitone (f : NonnegativePath) {s t : ℝ≥0} (hst : s ≤ t) :
    minimumPath f t ≤ minimumPath f s := by
  -- A minimizer on the smaller interval also belongs to the larger interval.
  obtain ⟨u, hu, h⟩ := minimumPath_attained f s
  rw [h]
  exact minimumPath_le f t u (hu.trans hst)

private theorem nested_minimum_attained (a b : NonnegativePath) (t : ℝ≥0) :
    ∃ u v : ℝ≥0, u ≤ v ∧ v ≤ t ∧
      minimumPath (b + minimumPath a) t = b v + a u := by
  -- First minimize the outer path, then minimize the inner path up to that time.
  obtain ⟨v, hv, hout⟩ := minimumPath_attained (b + minimumPath a) t
  obtain ⟨u, hu, hin⟩ := minimumPath_attained a v
  refine ⟨u, v, hu, hv, ?_⟩
  simpa only [ContinuousMap.add_apply, hin] using hout

private theorem first_minimum_hit (a : NonnegativePath) {u v : ℝ≥0}
    (hdrop : minimumPath a v < minimumPath a u) :
    ∃ s : ℝ≥0, u ≤ s ∧ s ≤ v ∧ a s = minimumPath a u ∧
      minimumPath a s = minimumPath a u := by
  -- A minimizer after u crosses the old minimum by continuity.
  obtain ⟨w, hwv, hw⟩ := minimumPath_attained a v
  have huw : u ≤ w := by
    by_contra h
    have hwle := minimumPath_le a u w (le_of_not_ge h)
    linarith
  have hau := minimumPath_le a u u le_rfl
  have hwa : a w ≤ minimumPath a u := by linarith
  obtain ⟨x, hx, hxa⟩ := intermediate_value_Icc' huw a.continuous.continuousOn ⟨hwa, hau⟩
  let hits : Set ℝ≥0 := Icc u v ∩ a ⁻¹' {minimumPath a u}
  have hc : IsCompact hits := by
    apply isCompact_Icc.inter_right
    exact isClosed_singleton.preimage a.continuous
  have hne : hits.Nonempty := ⟨x, ⟨⟨hx.1, hx.2.trans hwv⟩, hxa⟩⟩
  obtain ⟨s, hs, hsmin⟩ := hc.exists_isMinOn hne continuous_id.continuousOn
  have hsa : a s = minimumPath a u := hs.2
  refine ⟨s, hs.1.1, hs.1.2, hsa, ?_⟩
  -- No earlier value can fall below the old minimum before the first hit.
  have hupper := minimumPath_le a s s le_rfl
  obtain ⟨z, hzs, hz⟩ := minimumPath_attained a s
  have hlower : minimumPath a u ≤ a z := by
    by_cases hzu : z ≤ u
    · exact minimumPath_le a u z hzu
    · have huz : u ≤ z := le_of_not_ge hzu
      by_contra hbad
      have hza : a z < minimumPath a u := lt_of_not_ge hbad
      obtain ⟨y, hy, hya⟩ := intermediate_value_Icc' huz a.continuous.continuousOn
        ⟨le_of_lt hza, hau⟩
      have hymem : y ∈ hits := ⟨⟨hy.1, hy.2.trans (hzs.trans hs.1.2)⟩, hya⟩
      have hsy : s ≤ y := hsmin hymem
      have hyz : y < z := lt_of_le_of_ne hy.2 (by intro h; subst y; linarith)
      exact (not_lt_of_ge hzs) (lt_of_le_of_lt hsy hyz)
  linarith

private theorem running_minimum_lower (a b : NonnegativePath) (t : ℝ≥0) :
    minimumPath (a + minimumPath b) t ≤
      minimumPath a t +
        minimumPath (a - minimumPath a - minimumPath a +
          minimumPath (b + minimumPath a)) t := by
  -- Choose the outer minimizer and the two nested minimizers.
  let p := minimumPath a
  let q := minimumPath (b + p)
  obtain ⟨s, hs, hr⟩ := minimumPath_attained (a - p - p + q) t
  obtain ⟨u, v, huv, hvs, hq⟩ := nested_minimum_attained a b s
  have hqv : q s = b v + a u := hq
  have has : p s ≤ a s := minimumPath_le a s s le_rfl
  have hau : p s ≤ a u := minimumPath_le a s u (huv.trans hvs)
  have hpt : p t ≤ p s := minimumPath_antitone a hs
  change minimumPath (a + minimumPath b) t ≤ p t + minimumPath (a - p - p + q) t
  rw [hr]
  simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply]
  by_cases hlt : p t < p s
  · -- A new minimum after s permits the pair v ≤ w.
    obtain ⟨w, hwt, hw⟩ := minimumPath_attained a t
    have hsw : s ≤ w := by
      by_contra h
      have hws : w ≤ s := le_of_not_ge h
      have := minimumPath_le a s w hws
      change p s ≤ a w at this
      linarith
    have hb : minimumPath b w ≤ b v := minimumPath_le b w v (hvs.trans hsw)
    have hS := minimumPath_le (a + minimumPath b) t w hwt
    simp only [ContinuousMap.add_apply] at hS
    change p t = a w at hw
    linarith
  · -- If the minimum has not decreased, use the pair v ≤ s.
    have hsame : p t = p s := le_antisymm hpt (le_of_not_gt hlt)
    have hb : minimumPath b s ≤ b v := minimumPath_le b s v hvs
    have hS := minimumPath_le (a + minimumPath b) t s hs
    simp only [ContinuousMap.add_apply] at hS
    linarith

private theorem running_minimum_upper (a b : NonnegativePath) (t : ℝ≥0) :
    minimumPath a t +
        minimumPath (a - minimumPath a - minimumPath a +
          minimumPath (b + minimumPath a)) t ≤
      minimumPath (a + minimumPath b) t := by
  -- Choose the nested minimizers defining the right-hand side.
  let p := minimumPath a
  let q := minimumPath (b + p)
  obtain ⟨u, v, huv, hvt, hS⟩ := nested_minimum_attained b a t
  change p t + minimumPath (a - p - p + q) t ≤ minimumPath (a + minimumPath b) t
  rw [hS]
  have hpvu : p v ≤ p u := minimumPath_antitone a huv
  by_cases heq : p v = p u
  · -- When the minimum is unchanged, evaluate at v.
    have hq := minimumPath_le (b + p) v u huv
    have hr := minimumPath_le (a - p - p + q) t v hvt
    have hpt := minimumPath_antitone a (huv.trans hvt)
    simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply] at hq hr
    change q v ≤ b u + p u at hq
    change p t ≤ p u at hpt
    linarith
  · -- Otherwise evaluate at the first hit of the former minimum.
    have hdrop : minimumPath a v < minimumPath a u := lt_of_le_of_ne hpvu heq
    obtain ⟨s, hus, hsv, has, hps⟩ := first_minimum_hit a hdrop
    have hq := minimumPath_le (b + p) s u hus
    have hr := minimumPath_le (a - p - p + q) t s (hsv.trans hvt)
    have hpt := minimumPath_le a t v hvt
    simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply] at hq hr
    change q s ≤ b u + p u at hq
    change p t ≤ a v at hpt
    change a s = p u at has
    change p s = p u at hps
    linarith

private theorem gap_eq_minimum (f g : NonnegativePath) (t : ℝ≥0) :
    runningGapMinimum f g t = minimumPath (f - g) t := by
  -- Both minima range over the same gap on the same interval.
  simp only [minimumPath, ContinuousMap.coe_mk, runningGapMinimum,
    ContinuousMap.sub_apply, ContinuousMap.zero_apply, sub_zero]

private theorem pitman_top (f g h : NonnegativePath)
    (hf : f 0 = 0) (hg : g 0 = 0) (hh : h 0 = 0) :
    adjacentPitmanFirst (adjacentPitmanFirst f g)
        (adjacentPitmanFirst (adjacentPitmanSecond f g) h) =
      adjacentPitmanFirst f (adjacentPitmanFirst g h) := by
  -- Identify each transformed gap with the corresponding running-minimum path.
  let a : NonnegativePath := f - g
  let b : NonnegativePath := g - h
  let p := minimumPath a
  let q := minimumPath (b + p)
  have hgap1 : adjacentPitmanSecond f g - h = b + p := by
    ext t
    simp only [adjacentPitmanSecond, ContinuousMap.sub_apply, ContinuousMap.add_apply,
      ContinuousMap.coe_mk, gap_eq_minimum, hf, sub_zero, a, b, p]
    ring
  have hgap2 : adjacentPitmanFirst f g -
      adjacentPitmanFirst (adjacentPitmanSecond f g) h = a - p - p + q := by
    ext t
    simp only [adjacentPitmanFirst, adjacentPitmanSecond, ContinuousMap.sub_apply,
      ContinuousMap.add_apply, ContinuousMap.coe_mk, gap_eq_minimum, hf, hg, hh,
      sub_zero, a, b, p, q, ← hgap1]
    ring
  have hgap3 : f - adjacentPitmanFirst g h = a + minimumPath b := by
    ext t
    simp only [adjacentPitmanFirst, ContinuousMap.sub_apply, ContinuousMap.add_apply,
      ContinuousMap.coe_mk, gap_eq_minimum, hh, sub_zero, a, b]
    ring
  -- Substitute the two running-minimum inequalities into the top coordinate.
  ext t
  have hlo := running_minimum_lower a b t
  have hhi := running_minimum_upper a b t
  have heq := le_antisymm hhi hlo
  change f t - g 0 - runningGapMinimum f g t -
      adjacentPitmanFirst (adjacentPitmanSecond f g) h 0 -
      runningGapMinimum (adjacentPitmanFirst f g)
        (adjacentPitmanFirst (adjacentPitmanSecond f g) h) t =
    f t - adjacentPitmanFirst g h 0 -
      runningGapMinimum f (adjacentPitmanFirst g h) t
  rw [(adjacentPitman_zero _ _).1, (adjacentPitman_zero _ _).1, hg,
    sub_zero, gap_eq_minimum, gap_eq_minimum, gap_eq_minimum,
    hgap2, hgap3]
  change minimumPath a t + minimumPath (a - p - p + q) t =
    minimumPath (a + minimumPath b) t at heq
  linarith

private theorem reverse_gap (f g : NonnegativePath) (t : ℝ≥0) :
    runningGapMinimum (-g) (-f) t = runningGapMinimum f g t := by
  -- Reverse-negation preserves the pointwise gap.
  rw [gap_eq_minimum, gap_eq_minimum]
  congr 1
  abel_nf

private theorem reverse_first (f g : NonnegativePath) :
    adjacentPitmanFirst (-g) (-f) = -adjacentPitmanSecond f g := by
  -- The first reversed output is the negated second output.
  ext t
  change -g t - -f 0 - runningGapMinimum (-g) (-f) t =
    -(g t - f 0 + runningGapMinimum f g t)
  rw [reverse_gap]
  ring

private theorem reverse_second (f g : NonnegativePath) :
    adjacentPitmanSecond (-g) (-f) = -adjacentPitmanFirst f g := by
  -- The second reversed output is the negated first output.
  ext t
  change -f t - -g 0 + runningGapMinimum (-g) (-f) t =
    -(f t - g 0 - runningGapMinimum f g t)
  rw [reverse_gap]
  ring

private theorem pitman_bottom (f g h : NonnegativePath)
    (hf : f 0 = 0) (hg : g 0 = 0) (hh : h 0 = 0) :
    adjacentPitmanSecond (adjacentPitmanSecond f g) h =
      adjacentPitmanSecond (adjacentPitmanSecond f (adjacentPitmanFirst g h))
        (adjacentPitmanSecond g h) := by
  -- Reverse and negate the three paths, and apply the top-coordinate identity.
  have htop := pitman_top (-h) (-g) (-f) (by simp [hh]) (by simp [hg]) (by simp [hf])
  rw [reverse_first, reverse_second, reverse_first, reverse_first, reverse_first, reverse_first] at
    htop
  exact neg_injective htop.symm

private theorem pitman_middle (f g h : NonnegativePath)
    (hf : f 0 = 0) (hg : g 0 = 0) (hh : h 0 = 0) :
    adjacentPitmanSecond (adjacentPitmanFirst f g)
        (adjacentPitmanFirst (adjacentPitmanSecond f g) h) =
      adjacentPitmanFirst (adjacentPitmanSecond f (adjacentPitmanFirst g h))
        (adjacentPitmanSecond g h) := by
  -- Each pair update preserves its sum; the top and bottom coordinates agree.
  ext t
  have htop := congrArg (fun x : NonnegativePath => x t) (pitman_top f g h hf hg hh)
  have hbottom := congrArg (fun x : NonnegativePath => x t) (pitman_bottom f g h hf hg hh)
  have h1 := adjacentPitman_sum f g t
  have h2 := adjacentPitman_sum (adjacentPitmanSecond f g) h t
  have h3 := adjacentPitman_sum (adjacentPitmanFirst f g)
    (adjacentPitmanFirst (adjacentPitmanSecond f g) h) t
  have h4 := adjacentPitman_sum g h t
  have h5 := adjacentPitman_sum f (adjacentPitmanFirst g h) t
  have h6 := adjacentPitman_sum (adjacentPitmanSecond f (adjacentPitmanFirst g h))
    (adjacentPitmanSecond g h) t
  simp only [hf, hg, hh, (adjacentPitman_zero _ _).1, (adjacentPitman_zero _ _).2,
    sub_zero] at h1 h2 h3 h4 h5 h6
  linarith

/-- The centered adjacent Pitman transforms satisfy the three-row braid, DOV E:red-decomp. -/
theorem adjacentPitmanUpdate_braid (f : Fin 3 → NonnegativePath)
    (hzero : ∀ i, f i 0 = 0) :
    adjacentPitmanUpdate 0 (by decide)
        (adjacentPitmanUpdate 1 (by decide) (adjacentPitmanUpdate 0 (by decide) f)) =
      adjacentPitmanUpdate 1 (by decide)
        (adjacentPitmanUpdate 0 (by decide) (adjacentPitmanUpdate 1 (by decide) f)) := by
  -- Read the three literal updates coordinate by coordinate.
  funext i
  fin_cases i
  · simpa [adjacentPitmanUpdate] using pitman_top (f 0) (f 1) (f 2)
      (hzero 0) (hzero 1) (hzero 2)
  · simpa [adjacentPitmanUpdate] using pitman_middle (f 0) (f 1) (f 2)
      (hzero 0) (hzero 1) (hzero 2)
  · simpa [adjacentPitmanUpdate] using pitman_bottom (f 0) (f 1) (f 2)
      (hzero 0) (hzero 1) (hzero 2)

end PathLaws.DL
