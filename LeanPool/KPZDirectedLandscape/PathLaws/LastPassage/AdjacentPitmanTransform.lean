/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Tactic

/-! # Adjacent pitman transform -/

@[expose] public section

open Set
open scoped NNReal

namespace PathLaws.DL

/-- Continuous real paths on nonnegative time. -/
abbrev NonnegativePath := C(ℝ≥0, ℝ)

/-- The minimum gap in DOV §4, equation E:W-Gdef. -/
noncomputable def runningGapMinimum (f g : NonnegativePath) (t : ℝ≥0) : ℝ :=
  sInf ((fun r : ℝ≥0 => f (t * r) - g (t * r)) '' Icc 0 1)

/-- The minimum in DOV equation E:W-Gdef is attained, including at time zero. -/
theorem runningGapMinimum_attained (f g : NonnegativePath) (t : ℝ≥0) :
    ∃ s ∈ Icc 0 t, runningGapMinimum f g t = f s - g s ∧
      ∀ u ∈ Icc 0 t, f s - g s ≤ f u - g u := by
  -- Compactness gives a minimizer on the closed time interval.
  have hc : Continuous (fun s : ℝ≥0 => f s - g s) := f.continuous.sub g.continuous
  obtain ⟨s, hs, hmin⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) t)).exists_isMinOn ⟨0,
    by simp⟩ hc.continuousOn
  have himage : (fun r : ℝ≥0 => f (t * r) - g (t * r)) '' Icc 0 1 =
      (fun s : ℝ≥0 => f s - g s) '' Icc 0 t := by
    have hinterval : (fun r : ℝ≥0 => t * r) '' Icc 0 1 = Icc 0 t := by
      ext x
      constructor
      · rintro ⟨r, hr, rfl⟩
        exact ⟨zero_le, mul_le_of_le_one_right' hr.2⟩
      · intro hx
        by_cases ht : t = 0
        · subst t
          have : x = 0 := le_antisymm hx.2 (zero_le)
          subst x
          exact ⟨0, by simp, by simp⟩
        · refine ⟨x / t, ⟨zero_le, (div_le_one (pos_iff_ne_zero.mpr ht)).2 hx.2⟩, ?_⟩
          exact mul_div_cancel₀ x ht
    rw [← hinterval, image_image]
  refine ⟨s, hs, ?_, hmin⟩
  rw [runningGapMinimum, himage]
  apply le_antisymm
  · exact csInf_le (isCompact_Icc.bddBelow_image hc.continuousOn) (mem_image_of_mem _ hs)
  · exact le_csInf ⟨_, mem_image_of_mem _ hs⟩ (by rintro _ ⟨u, hu, rfl⟩; exact hmin hu)

/-- The minimum gap in DOV equation E:W-Gdef varies continuously with time. -/
theorem continuous_runningGapMinimum (f g : NonnegativePath) :
    Continuous (runningGapMinimum f g) := by
  -- Scale the fixed compact unit interval by the time parameter.
  apply IsCompact.continuous_sInf isCompact_Icc
  exact (f.continuous.comp (continuous_fst.mul continuous_snd)).sub
    (g.continuous.comp (continuous_fst.mul continuous_snd))

/-- The first path of the adjacent Pitman transform, DOV equation E:W-Gdef. -/
noncomputable def adjacentPitmanFirst (f g : NonnegativePath) : NonnegativePath :=
  ⟨fun t => f t - g 0 - runningGapMinimum f g t,
    (f.continuous.sub continuous_const).sub (continuous_runningGapMinimum f g)⟩

/-- The second path of the adjacent Pitman transform, DOV equation E:W-Gdef. -/
noncomputable def adjacentPitmanSecond (f g : NonnegativePath) : NonnegativePath :=
  ⟨fun t => g t - f 0 + runningGapMinimum f g t,
    (g.continuous.sub continuous_const).add (continuous_runningGapMinimum f g)⟩


/-- The minimum gap is bounded by each gap on the interval, DOV E:W-Gdef. -/
theorem runningGapMinimum_le (f g : NonnegativePath) (t u : ℝ≥0) (hu : u ≤ t) :
    runningGapMinimum f g t ≤ f u - g u := by
  -- Use the attained minimum's defining inequality.
  obtain ⟨s, _, h, hmin⟩ := runningGapMinimum_attained f g t
  rw [h]
  exact hmin u ⟨zero_le, hu⟩

/-- At time zero the gap minimum is the initial gap, DOV E:W-Gdef. -/
theorem runningGapMinimum_zero (f g : NonnegativePath) :
    runningGapMinimum f g 0 = f 0 - g 0 := by
  -- The only point of the interval is zero.
  obtain ⟨s, hs, h, _⟩ := runningGapMinimum_attained f g 0
  have hs0 : s = 0 := le_antisymm hs.2 zero_le
  simpa [hs0] using h

/-- Both transformed paths start at zero, DOV E:W-Gdef. -/
theorem adjacentPitman_zero (f g : NonnegativePath) :
    adjacentPitmanFirst f g 0 = 0 ∧ adjacentPitmanSecond f g 0 = 0 := by
  -- Substitute the singleton-interval minimum.
  simp only [adjacentPitmanFirst, adjacentPitmanSecond, ContinuousMap.coe_mk,
    runningGapMinimum_zero]
  constructor <;> ring

/-- The transformed paths are ordered, DOV E:W-Gdef. -/
theorem adjacentPitman_ordered (f g : NonnegativePath) (t : ℝ≥0) :
    adjacentPitmanSecond f g t ≤ adjacentPitmanFirst f g t := by
  -- Compare the minimum with the gaps at both endpoints.
  have h0 := runningGapMinimum_le f g t 0 zero_le
  have ht := runningGapMinimum_le f g t t le_rfl
  change g t - f 0 + runningGapMinimum f g t ≤ f t - g 0 - runningGapMinimum f g t
  linarith

/-- The transformed sum is the centered original sum, DOV E:W-Gdef. -/
theorem adjacentPitman_sum (f g : NonnegativePath) (t : ℝ≥0) :
    adjacentPitmanFirst f g t + adjacentPitmanSecond f g t =
      (f t - f 0) + (g t - g 0) := by
  -- The two minimum terms cancel.
  change (f t - g 0 - runningGapMinimum f g t) +
    (g t - f 0 + runningGapMinimum f g t) = _
  ring

/-- A zero-start ordered pair is fixed by DOV's transform E:W-Gdef. -/
theorem adjacentPitman_fixed (f g : NonnegativePath) (hf : f 0 = 0) (hg : g 0 = 0)
    (horder : ∀ t, g t ≤ f t) : adjacentPitmanFirst f g = f ∧ adjacentPitmanSecond f g = g := by
  -- The ordered gap has minimum zero at the origin.
  have hm (t : ℝ≥0) : runningGapMinimum f g t = 0 := by
    obtain ⟨s, _, hs, _⟩ := runningGapMinimum_attained f g t
    have hlow : 0 ≤ runningGapMinimum f g t := by rw [hs]; exact sub_nonneg.mpr (horder s)
    have hhigh := runningGapMinimum_le f g t 0 zero_le
    rw [hf, hg, sub_zero] at hhigh
    exact le_antisymm hhigh hlow
  constructor <;> ext t
  · change f t - g 0 - runningGapMinimum f g t = f t
    rw [hg, hm t]; ring
  · change g t - f 0 + runningGapMinimum f g t = g t
    rw [hf, hm t]; ring

/-- Literal adjacent update of a finite ensemble, DOV equation E:red-decomp. -/
noncomputable def adjacentPitmanUpdate {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    (f : Fin n → NonnegativePath) : Fin n → NonnegativePath :=
  fun j => if j = i then adjacentPitmanFirst (f i) (f ⟨i.val + 1, hi⟩)
    else if j = ⟨i.val + 1, hi⟩ then adjacentPitmanSecond (f i) (f ⟨i.val + 1, hi⟩)
    else f j

/-- The first affected coordinate uses the first path in DOV E:red-decomp. -/
theorem adjacentPitmanUpdate_first {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    (f : Fin n → NonnegativePath) :
    adjacentPitmanUpdate i hi f i = adjacentPitmanFirst (f i) (f ⟨i.val + 1, hi⟩) := by
  -- Select the first branch of the update.
  simp only [adjacentPitmanUpdate, ite_true]

/-- The second affected coordinate uses the second path in DOV E:red-decomp. -/
theorem adjacentPitmanUpdate_second {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    (f : Fin n → NonnegativePath) :
    adjacentPitmanUpdate i hi f ⟨i.val + 1, hi⟩ =
      adjacentPitmanSecond (f i) (f ⟨i.val + 1, hi⟩) := by
  -- The adjacent indices are distinct, so select the second branch.
  have h : (⟨i.val + 1, hi⟩ : Fin n) ≠ i := by
    intro heq
    have hv : i.val + 1 = i.val := congrArg Fin.val heq
    omega
  simp only [adjacentPitmanUpdate, h, ite_false, ite_true]

/-- All other coordinates are preserved by the update in DOV E:red-decomp. -/
theorem adjacentPitmanUpdate_other {n : ℕ} (i j : Fin n) (hi : i.val + 1 < n)
    (f : Fin n → NonnegativePath) (h1 : j ≠ i) (h2 : j ≠ ⟨i.val + 1, hi⟩) :
    adjacentPitmanUpdate i hi f j = f j := by
  -- Neither replacement branch applies.
  simp only [adjacentPitmanUpdate, h1, h2, ite_false]

/-- Disjoint adjacent updates commute, DOV equation E:red-decomp. -/
theorem adjacentPitmanUpdate_commute {n : ℕ} (i j : Fin n)
    (hi : i.val + 1 < n) (hj : j.val + 1 < n)
    (hdisjoint : i.val + 1 < j.val ∨ j.val + 1 < i.val)
    (f : Fin n → NonnegativePath) :
    adjacentPitmanUpdate i hi (adjacentPitmanUpdate j hj f) =
      adjacentPitmanUpdate j hj (adjacentPitmanUpdate i hi f) := by
  -- Disjointness makes each update leave the other's two inputs unchanged.
  have h1 : i ≠ j := by intro h; have := congrArg Fin.val h; omega
  have h2 : i ≠ (⟨j.val + 1, hj⟩ : Fin n) := by
    intro h
    have hh : i.val = j.val + 1 := congrArg Fin.val h
    omega
  have h3 : (⟨i.val + 1, hi⟩ : Fin n) ≠ j := by
    intro h
    have hh : i.val + 1 = j.val := congrArg Fin.val h
    omega
  have h4 : (⟨i.val + 1, hi⟩ : Fin n) ≠ ⟨j.val + 1, hj⟩ := by
    intro h; have hh : i.val + 1 = j.val + 1 := congrArg Fin.val h; omega
  funext k
  simp only [adjacentPitmanUpdate]
  by_cases hki : k = i <;> by_cases hkii : k = (⟨i.val + 1, hi⟩ : Fin n) <;>
    by_cases hkj : k = j <;> by_cases hkjj : k = (⟨j.val + 1, hj⟩ : Fin n) <;>
    simp only [hki, hkii, hkj, hkjj, h1, h2, h3, h4, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4,
      ite_true, ite_false] at *

end PathLaws.DL
