/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.ArcCircleGluing
public import LeanPool.TopologyByExample.Theorems.IntervalGaps
import Mathlib.Analysis.Convex.PathConnected

/-!
# Uniqueness of arcs in a space without simple closed curves

An excursion of one injective path outside another has boundary endpoints on
the second path. The two corresponding subarcs meet only at their endpoints
and therefore form a simple closed curve. Excluding such curves makes the
range of an arc uniquely determined by its endpoints.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology unitInterval

namespace TopologyByExample

/-- Reparametrize the part of a path between any two parameter values. -/
def arcSubpath {X : Type*} [TopologicalSpace X] {a b : X}
    (p : Path a b) (s t : I) : Path (p s) (p t) where
  toFun u := p.extend (Path.segment (s : ℝ) (t : ℝ) u)
  continuous_toFun := p.continuous_extend.comp (Path.segment (s : ℝ) (t : ℝ)).continuous
  source' := by simp
  target' := by simp

/-- A real line segment between interval points stays in the unit interval. -/
theorem arcSubpath_parameter_mem (s t u : I) : Path.segment (s : ℝ) (t : ℝ) u ∈ I := by
  apply (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).segment_subset s.property t.property
  rw [← Path.range_segment]
  exact mem_range_self u

/-- Subpaths use points only from the original path. -/
theorem range_arcSubpath_subset {X : Type*} [TopologicalSpace X] {a b : X}
    (p : Path a b) (s t : I) : range (arcSubpath p s t) ⊆ range p := by
  rintro z ⟨u, rfl⟩
  exact ⟨⟨_, arcSubpath_parameter_mem s t u⟩, (p.extend_apply _).symm⟩

/-- An injective path has injective nondegenerate subpaths. -/
theorem injective_arcSubpath {X : Type*} [TopologicalSpace X] {a b : X}
    (p : Path a b) (hp : Function.Injective p) (s t : I) (hst : s ≠ t) :
    Function.Injective (arcSubpath p s t) := by
  intro u v he
  change p.extend _ = p.extend _ at he
  rw [p.extend_apply (arcSubpath_parameter_mem s t u),
    p.extend_apply (arcSubpath_parameter_mem s t v)] at he
  exact Path.segment_injective_of_ne (Subtype.coe_injective.ne hst)
    (congrArg Subtype.val (hp he))

/-- An excursion of one arc outside another produces an embedded circle. -/
theorem exists_circle_injection_of_arc_not_subset {X : Type*} [TopologicalSpace X] [T2Space X]
    {a b : X} (p q : Path a b) (hp : Function.Injective p) (hq : Function.Injective q)
    (hnot : ¬ range p ⊆ range q) : ∃ f : C(Circle, X), Function.Injective f := by
  classical
  obtain ⟨z, ⟨t, rfl⟩, ht⟩ := not_subset.mp hnot
  let C : Peano.IntervalClosedSet :=
    { carrier := I ∩ p.extend ⁻¹' range q
      isClosed := isClosed_Icc.inter ((isCompact_range q.continuous).isClosed.preimage
        p.continuous_extend)
      subset_unitInterval := inter_subset_left
      zero_mem := ⟨by norm_num, by simp⟩
      one_mem := ⟨by norm_num, by simp⟩ }
  have htC : (t : ℝ) ∉ C.carrier := by
    intro h
    exact ht (by simpa using h.2)
  let l : I := ⟨C.left t, C.subset_unitInterval (C.left t).property⟩
  let r : I := ⟨C.right t, C.subset_unitInterval (C.right t).property⟩
  have hlr : (l : ℝ) < r := (C.left_lt htC).trans (C.lt_right htC)
  have hlr' : l ≠ r := fun he ↦ (ne_of_lt hlr) (congrArg Subtype.val he)
  have hlmem : p l ∈ range q := by
    have hm : p.extend (l : ℝ) ∈ range q := (C.left t).property.2
    simpa only [Path.extend_extends'] using hm
  have hrmem : p r ∈ range q := by
    have hm : p.extend (r : ℝ) ∈ range q := (C.right t).property.2
    simpa only [Path.extend_extends'] using hm
  obtain ⟨u, hu⟩ := hlmem
  obtain ⟨v, hv⟩ := hrmem
  have huv : u ≠ v := by
    intro he
    exact hlr' (hp (hu.symm.trans ((congrArg q he).trans hv)))
  let p' := arcSubpath p l r
  let q' : Path (p l) (p r) := (arcSubpath q u v).cast hu.symm hv.symm
  apply exists_circle_injection_of_two_arcs p' q'
    (injective_arcSubpath p hp l r hlr') (injective_arcSubpath q hq u v huv)
  rintro w ⟨⟨s, rfl⟩, hq'⟩
  have hwq : p' s ∈ range q := (range_arcSubpath_subset q u v) hq'
  let d : ℝ := Path.segment (l : ℝ) (r : ℝ) s
  have hdI : d ∈ I := arcSubpath_parameter_mem l r s
  have hd : d ∈ Icc (l : ℝ) r := by
    rw [← segment_eq_Icc hlr.le, ← Path.range_segment]
    exact mem_range_self s
  have hdC : d ∈ C.carrier := ⟨hdI, hwq⟩
  have he : d = l ∨ d = r := by
    by_contra h
    push Not at h
    exact C.not_mem_between t ⟨lt_of_le_of_ne hd.1 h.1.symm,
      lt_of_le_of_ne hd.2 h.2⟩ hdC
  change p.extend d ∈ {p l, p r}
  rcases he with he | he <;> simp [he]

/-- In a space without simple closed curves, two arcs with the same endpoints
have the same range. -/
theorem NoSimpleClosedCurve.range_eq {X : Type*} [TopologicalSpace X] [T2Space X]
    (hX : NoSimpleClosedCurve X) {a b : X} (p q : Path a b)
    (hp : Function.Injective p) (hq : Function.Injective q) : range p = range q := by
  apply Subset.antisymm
  · by_contra h
    obtain ⟨f, hf⟩ := exists_circle_injection_of_arc_not_subset p q hp hq h
    exact hX f hf
  · by_contra h
    obtain ⟨f, hf⟩ := exists_circle_injection_of_arc_not_subset q p hq hp h
    exact hX f hf

end TopologyByExample
