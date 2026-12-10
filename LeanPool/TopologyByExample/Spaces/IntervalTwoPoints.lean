/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.SeparatedRealSubsets
public import Mathlib.Tactic.NormNum

/-!
# A closed interval and two isolated points

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Topology
namespace TopologyByExample.IntervalTwoPoints

/-- The common sum presentation of the two displayed subsets. -/
abbrev Space := unitInterval ⊕ Bool

/-- The first arrangement, with one isolated point on each side. -/
def firstSet : Set ℝ := {0} ∪ Icc 1 2 ∪ {3}

/-- The second arrangement, with both isolated points on the right. -/
def secondSet : Set ℝ := Icc 0 1 ∪ {2} ∪ {3}

/-- Parametrize the first arrangement. -/
def firstMap : Space → ℝ := Sum.elim (fun x ↦ (x : ℝ) + 1) (fun b ↦ if b then 3 else 0)

/-- Parametrize the second arrangement. -/
def secondMap : Space → ℝ := Sum.elim (fun x ↦ (x : ℝ)) (fun b ↦ if b then 3 else 2)

/-- Both maps are continuous. -/
theorem continuous_firstMap : Continuous firstMap :=
  continuous_sum_dom.mpr ⟨continuous_subtype_val.add_const 1, continuous_of_discreteTopology⟩

/-- The second map is continuous. -/
theorem continuous_secondMap : Continuous secondMap :=
  continuous_sum_dom.mpr ⟨continuous_subtype_val, continuous_of_discreteTopology⟩

/-- The first parametrization is injective. -/
theorem firstMap_injective : Function.Injective firstMap := by
  intro x y h
  cases x with
  | inl x =>
    cases y with
    | inl y => exact congrArg Sum.inl (Subtype.ext (add_right_cancel h))
    | inr y => cases y <;> simp only [firstMap, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true,
        ↓reduceIte] at h <;> linarith [x.property.1, x.property.2]
  | inr x =>
    cases y with
    | inl y => cases x <;> simp only [firstMap, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true,
        ↓reduceIte] at h <;> linarith [y.property.1, y.property.2]
    | inr y => cases x <;> cases y <;> simp_all [firstMap]

/-- The second parametrization is injective. -/
theorem secondMap_injective : Function.Injective secondMap := by
  intro x y h
  cases x with
  | inl x =>
    cases y with
    | inl y => exact congrArg Sum.inl (Subtype.ext h)
    | inr y => cases y <;> simp only [secondMap, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true,
        ↓reduceIte] at h <;> linarith [x.property.1, x.property.2]
  | inr x =>
    cases y with
    | inl y => cases x <;> simp only [secondMap, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true,
        ↓reduceIte] at h <;> linarith [y.property.1, y.property.2]
    | inr y => cases x <;> cases y <;> simp_all [secondMap]

/-- The first image is exactly the displayed subset. -/
theorem range_firstMap : range firstMap = firstSet := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    cases y with
    | inl y => exact Or.inl (Or.inr ⟨by change 1 ≤ (y : ℝ) + 1; linarith [y.property.1],
        by change (y : ℝ) + 1 ≤ 2; linarith [y.property.2]⟩)
    | inr b => cases b <;> simp [firstMap, firstSet]
  · rintro ((hx | hx) | hx)
    · exact ⟨Sum.inr false, by simpa [firstMap] using hx.symm⟩
    · exact ⟨Sum.inl ⟨x - 1, by constructor <;> linarith [hx.1, hx.2]⟩, by simp [firstMap]⟩
    · exact ⟨Sum.inr true, by simpa [firstMap] using hx.symm⟩

/-- The second image is exactly the displayed subset. -/
theorem range_secondMap : range secondMap = secondSet := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    cases y with
    | inl y => exact Or.inl (Or.inl y.property)
    | inr b => cases b <;> simp [secondMap, secondSet]
  · rintro ((hx | hx) | hx)
    · exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩
    · exact ⟨Sum.inr false, by simpa [secondMap] using hx.symm⟩
    · exact ⟨Sum.inr true, by simpa [secondMap] using hx.symm⟩

/-- The first displayed subset is a closed interval with two isolated points. -/
def firstHomeomorph : Space ≃ₜ firstSet :=
  (continuous_firstMap.subtype_mk (fun x ↦ mem_range_self x)).homeoOfEquivCompactToT2
    (f := Equiv.ofInjective firstMap firstMap_injective) |>.trans
      (Homeomorph.setCongr range_firstMap)

/-- The second displayed subset has the same sum presentation. -/
def secondHomeomorph : Space ≃ₜ secondSet :=
  (continuous_secondMap.subtype_mk (fun x ↦ mem_range_self x)).homeoOfEquivCompactToT2
    (f := Equiv.ofInjective secondMap secondMap_injective) |>.trans
      (Homeomorph.setCongr range_secondMap)

/-- The two arrangements are homeomorphic as subspaces. -/
def arrangementsHomeomorph : firstSet ≃ₜ secondSet := firstHomeomorph.symm.trans secondHomeomorph

end TopologyByExample.IntervalTwoPoints
