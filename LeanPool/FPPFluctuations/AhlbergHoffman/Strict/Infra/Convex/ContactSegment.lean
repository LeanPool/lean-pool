/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Probability.HasLaw
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Convex.Basic
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.Plane
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Extreme

/-!
# Compact convex sets in a planar affine line

A coordinate that is injective on a compact convex set identifies it with a closed interval.
A nonzero planar linear functional has such a coordinate on each of its level sets.
-/

public section

open Set

namespace AhlbergHoffman.Strict.Convex

/-- A unique minimum of a linear functional is an extreme point. Injectivity on the
set is a sufficient uniqueness hypothesis. -/
theorem mem_extremePoints_of_injOn_isMinOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (l : E →L[ℝ] ℝ) (hinj : K.InjOn l)
    {a : E} (ha : a ∈ K) (hmin : IsMinOn l K a) : a ∈ K.extremePoints ℝ := by
  refine ⟨ha, ?_⟩
  rintro x hx y hy ⟨r, s, hr, hs, hrs, heq⟩
  have hh := congrArg l heq
  simp only [map_add, map_smul, smul_eq_mul] at hh
  apply hinj hx ha
  have hmx : l a ≤ l x := hmin hx
  have hmy : l a ≤ l y := hmin hy
  have hweight : (r + s) * l a = l a := by rw [hrs, one_mul]
  nlinarith only [hmx, hmy, hr, hs, hweight, hh]

/-- A nontrivial compact convex set with an injective real linear coordinate is a segment. -/
theorem exists_eq_segment_of_injOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK : IsCompact K) (hcv : Convex ℝ K)
    (hnt : K.Nontrivial) (l : E →L[ℝ] ℝ) (hinj : K.InjOn l) :
    ∃ a ∈ K.extremePoints ℝ, ∃ b ∈ K.extremePoints ℝ,
      a ≠ b ∧ K = segment ℝ a b := by
  obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn hnt.nonempty l.continuous.continuousOn
  obtain ⟨b, hb, hmax⟩ := hK.exists_isMaxOn hnt.nonempty l.continuous.continuousOn
  have hab : l a < l b := by
    refine lt_of_le_of_ne (hmin hb) ?_
    intro heq
    obtain ⟨x, hx, y, hy, hxy⟩ := hnt
    have hconst : ∀ z ∈ K, l z = l a := by
      intro z hz
      exact le_antisymm ((hmax hz).trans heq.symm.le) (hmin hz)
    exact hxy (hinj hx hy ((hconst x hx).trans (hconst y hy).symm))
  have hea := mem_extremePoints_of_injOn_isMinOn l hinj ha hmin
  have heb := mem_extremePoints_of_injOn_isMinOn (-l)
    (fun x hx y hy heq => hinj hx hy (neg_injective heq)) hb
    (fun z hz => neg_le_neg (hmax hz))
  refine ⟨a, hea, b, heb, fun heq => hab.ne (congrArg l heq), ?_⟩
  apply Subset.antisymm
  · intro x hx
    let t : ℝ := (l x - l a) / (l b - l a)
    have hd : 0 < l b - l a := sub_pos.mpr hab
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr (hmin hx)) hd.le
    have ht₁ : t ≤ 1 := by
      dsimp [t]
      rw [div_le_one hd]
      exact sub_le_sub_right (hmax hx) _
    have hmem : (1 - t) • a + t • b ∈ K :=
      hcv ha hb (sub_nonneg.mpr ht₁) ht (sub_add_cancel 1 t)
    have hcoord : l ((1 - t) • a + t • b) = l x := by
      simp only [map_add, map_smul, smul_eq_mul]
      dsimp [t]
      field_simp
      ring
    exact ⟨1 - t, t, sub_nonneg.mpr ht₁, ht, sub_add_cancel 1 t,
      hinj hmem hx hcoord⟩
  · exact hcv.segment_subset ha hb

/-- On a level set of a nonzero functional on the plane, one of the two coordinates is
injective. -/
theorem exists_injOn_coordinate (h : Plane →L[ℝ] ℝ) (hh : h ≠ 0) (r : ℝ) :
    ∃ i : Fin 2, {x : Plane | h x = r}.InjOn (EuclideanSpace.proj i) := by
  have hdecomp : ∀ x : Plane,
      h x = x 0 * h AhlbergHoffman.Convex.e0 + x 1 * h AhlbergHoffman.Convex.e1 := by
    intro x
    conv_lhs => rw [AhlbergHoffman.Convex.decomp x]
    simp only [map_add, map_smul, smul_eq_mul]
  by_cases h₀ : h AhlbergHoffman.Convex.e0 = 0
  · have h₁ : h AhlbergHoffman.Convex.e1 ≠ 0 := by
      intro heq
      apply hh
      ext x
      change h x = 0
      rw [hdecomp x, h₀, heq, mul_zero, mul_zero, add_zero]
    refine ⟨0, ?_⟩
    intro x hx y hy hxy
    apply (AhlbergHoffman.Convex.eq_iff x y).mpr
    refine ⟨hxy, ?_⟩
    have heq : h x = h y := hx.trans hy.symm
    rw [hdecomp x, hdecomp y, h₀, mul_zero, mul_zero, zero_add, zero_add] at heq
    exact mul_right_cancel₀ h₁ heq
  · refine ⟨1, ?_⟩
    intro x hx y hy hxy
    apply (AhlbergHoffman.Convex.eq_iff x y).mpr
    refine ⟨?_, hxy⟩
    have heq : h x = h y := hx.trans hy.symm
    rw [hdecomp x, hdecomp y] at heq
    change x 1 = y 1 at hxy
    rw [hxy] at heq
    exact mul_right_cancel₀ h₀ (add_right_cancel heq)

/-- Every nontrivial compact convex subset of a planar affine line is a segment. -/
theorem exists_eq_segment_of_subset_level {K : Set Plane} (hK : IsCompact K)
    (hcv : Convex ℝ K) (hnt : K.Nontrivial) (h : Plane →L[ℝ] ℝ) (hh : h ≠ 0)
    (r : ℝ) (hlevel : ∀ x ∈ K, h x = r) :
    ∃ a ∈ K.extremePoints ℝ, ∃ b ∈ K.extremePoints ℝ,
      a ≠ b ∧ K = segment ℝ a b := by
  obtain ⟨i, hi⟩ := exists_injOn_coordinate h hh r
  exact exists_eq_segment_of_injOn hK hcv hnt (EuclideanSpace.proj i)
    (hi.mono fun x hx => hlevel x hx)

end AhlbergHoffman.Strict.Convex
