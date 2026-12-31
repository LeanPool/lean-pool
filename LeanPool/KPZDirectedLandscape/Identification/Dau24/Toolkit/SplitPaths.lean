/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.Assumptions.BrownianBridgePath
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.Order.Lattice

/-!
# Dau24 toolkit: outer and middle pieces of a path at two interior times

For `s ≤ a < b ≤ t` and a path `X` on `[s, t]`:

* `dau24SplitMid X` is the restriction of `X` to `[a, b]`;
* `dau24SplitNoise X` is that restriction minus its chord from `X a` to `X b`;
* `dau24SplitOuter X` is `X` with its piece on `[a, b]` replaced by the chord, so it agrees with
  `X` on `[s, a] ∪ [b, t]` (`dau24SplitOuter_apply_of_le`, `dau24SplitOuter_apply_of_ge`).

These are the objects of the two-time bridge split (`TwoTimeSplit`, plan node DAU-BBM2).
-/

public section

open MeasureTheory
open scoped NNReal

namespace KPZIdentification.Dau24.Toolkit

open PathLaws

variable {s t a b : ℝ}

/-- The point `a` of `[s, t]`. -/
@[expose] def dau24PtA (hsa : s ≤ a) (hab : a < b) (hbt : b ≤ t) : Set.Icc s t :=
  ⟨a, hsa, hab.le.trans hbt⟩

/-- The point `b` of `[s, t]`. -/
@[expose] def dau24PtB (hsa : s ≤ a) (hab : a < b) (hbt : b ≤ t) : Set.Icc s t :=
  ⟨b, hsa.trans hab.le, hbt⟩

/-- The inclusion `[a, b] → [s, t]`. -/
@[expose] def dau24SplitIncl (hsa : s ≤ a) (hbt : b ≤ t) : C(Set.Icc a b, Set.Icc s t) :=
  ⟨fun ρ => ⟨ρ.val, hsa.trans ρ.property.1, ρ.property.2.trans hbt⟩, by fun_prop⟩

/-- The clamp `[s, t] → [a, b]`, `u ↦ max a (min u b)`. -/
@[expose] def dau24SplitClamp (hab : a < b) : C(Set.Icc s t, Set.Icc a b) :=
  ⟨fun u => ⟨max a (min u.val b), le_max_left _ _, max_le hab.le (min_le_right _ _)⟩, by fun_prop⟩

/-- The restriction of a path on `[s, t]` to `[a, b]`. -/
@[expose] def dau24SplitMid (hsa : s ≤ a) (hbt : b ≤ t) (X : C(Set.Icc s t, ℝ)) :
    C(Set.Icc a b, ℝ) :=
  X.comp (dau24SplitIncl hsa hbt)

/-- The middle piece minus its chord: `X ρ - X a - (ρ - a) / (b - a) * (X b - X a)`. -/
@[expose] noncomputable def dau24SplitNoise (hsa : s ≤ a) (hab : a < b) (hbt : b ≤ t)
    (X : C(Set.Icc s t, ℝ)) : C(Set.Icc a b, ℝ) :=
  ⟨fun ρ => X (dau24SplitIncl hsa hbt ρ) - X (dau24PtA hsa hab hbt) -
    (ρ.val - a) / (b - a) * (X (dau24PtB hsa hab hbt) - X (dau24PtA hsa hab hbt)), by fun_prop⟩

/-- The path with its piece on `[a, b]` replaced by the chord from `X a` to `X b`. -/
@[expose] noncomputable def dau24SplitOuter (hsa : s ≤ a) (hab : a < b) (hbt : b ≤ t)
    (X : C(Set.Icc s t, ℝ)) : C(Set.Icc s t, ℝ) :=
  ⟨fun u => X u - dau24SplitNoise hsa hab hbt X (dau24SplitClamp hab u), by
    unfold dau24SplitNoise; fun_prop⟩

theorem dau24SplitNoise_apply (hsa : s ≤ a) (hab : a < b) (hbt : b ≤ t)
    (X : C(Set.Icc s t, ℝ)) (ρ : Set.Icc a b) :
    dau24SplitNoise hsa hab hbt X ρ = X (dau24SplitIncl hsa hbt ρ) - X (dau24PtA hsa hab hbt) -
      (ρ.val - a) / (b - a) * (X (dau24PtB hsa hab hbt) - X (dau24PtA hsa hab hbt)) := rfl

theorem dau24SplitOuter_apply (hsa : s ≤ a) (hab : a < b) (hbt : b ≤ t)
    (X : C(Set.Icc s t, ℝ)) (u : Set.Icc s t) :
    dau24SplitOuter hsa hab hbt X u =
      X u - dau24SplitNoise hsa hab hbt X (dau24SplitClamp hab u) := rfl

/-- Left of `a` the outer path is the path. -/
theorem dau24SplitOuter_apply_of_le (hsa : s ≤ a) (hab : a < b) (hbt : b ≤ t)
    (X : C(Set.Icc s t, ℝ)) (u : Set.Icc s t) (hu : u.val ≤ a) :
    dau24SplitOuter hsa hab hbt X u = X u := by
  have hcl : dau24SplitIncl hsa hbt (dau24SplitClamp hab u) = dau24PtA hsa hab hbt :=
    Subtype.ext (by simp [dau24SplitIncl, dau24SplitClamp, dau24PtA, min_eq_left (hu.trans hab.le),
      max_eq_left hu])
  have hcl' : ((dau24SplitClamp hab u : Set.Icc a b) : ℝ) = a := by
    simp [dau24SplitClamp, min_eq_left (hu.trans hab.le), max_eq_left hu]
  rw [dau24SplitOuter_apply, dau24SplitNoise_apply, hcl, hcl']
  ring

/-- Right of `b` the outer path is the path. -/
theorem dau24SplitOuter_apply_of_ge (hsa : s ≤ a) (hab : a < b) (hbt : b ≤ t)
    (X : C(Set.Icc s t, ℝ)) (u : Set.Icc s t) (hu : b ≤ u.val) :
    dau24SplitOuter hsa hab hbt X u = X u := by
  have hcl : dau24SplitIncl hsa hbt (dau24SplitClamp hab u) = dau24PtB hsa hab hbt :=
    Subtype.ext (by simp [dau24SplitIncl, dau24SplitClamp, dau24PtB, min_eq_right hu,
      max_eq_right hab.le])
  have hcl' : ((dau24SplitClamp hab u : Set.Icc a b) : ℝ) = b := by
    simp [dau24SplitClamp, min_eq_right hu, max_eq_right hab.le]
  rw [dau24SplitOuter_apply, dau24SplitNoise_apply, hcl, hcl', div_self (sub_pos.2 hab).ne']
  ring

theorem dau24SplitOuter_apply_ptA (hsa : s ≤ a) (hab : a < b) (hbt : b ≤ t)
    (X : C(Set.Icc s t, ℝ)) :
    dau24SplitOuter hsa hab hbt X (dau24PtA hsa hab hbt) = X (dau24PtA hsa hab hbt) :=
  dau24SplitOuter_apply_of_le hsa hab hbt X _ le_rfl

theorem dau24SplitOuter_apply_ptB (hsa : s ≤ a) (hab : a < b) (hbt : b ≤ t)
    (X : C(Set.Icc s t, ℝ)) :
    dau24SplitOuter hsa hab hbt X (dau24PtB hsa hab hbt) = X (dau24PtB hsa hab hbt) :=
  dau24SplitOuter_apply_of_ge hsa hab hbt X _ le_rfl

/-- The middle piece is its chord plus its noise. -/
theorem dau24SplitMid_eq (hsa : s ≤ a) (hab : a < b) (hbt : b ≤ t) (X : C(Set.Icc s t, ℝ)) :
    dau24SplitMid hsa hbt X = brownianBridgePath hab (X (dau24PtA hsa hab hbt))
      (X (dau24PtB hsa hab hbt)) 0 + dau24SplitNoise hsa hab hbt X := by
  ext ρ
  change X (dau24SplitIncl hsa hbt ρ) = ((0 : ℝ) - (ρ.val - a) / (b - a) * 0 +
    X (dau24PtA hsa hab hbt) + (ρ.val - a) / (b - a) *
      (X (dau24PtB hsa hab hbt) - X (dau24PtA hsa hab hbt))) + dau24SplitNoise hsa hab hbt X ρ
  rw [dau24SplitNoise_apply]
  ring

theorem dau24_measurable_splitNoise (hsa : s ≤ a) (hab : a < b) (hbt : b ≤ t) :
    Measurable (dau24SplitNoise hsa hab hbt) :=
  ContinuousMap.measurable_iff_eval.mpr fun _ =>
    (((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).sub
      (((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).const_mul _))

theorem dau24_measurable_splitOuter (hsa : s ≤ a) (hab : a < b) (hbt : b ≤ t) :
    Measurable (dau24SplitOuter hsa hab hbt) :=
  ContinuousMap.measurable_iff_eval.mpr fun u =>
    (ContinuousMap.measurable_eval u).sub
      ((ContinuousMap.measurable_eval _).comp (dau24_measurable_splitNoise hsa hab hbt))

end KPZIdentification.Dau24.Toolkit
