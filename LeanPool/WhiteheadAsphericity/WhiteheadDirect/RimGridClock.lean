/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.RimGridData

/-!
# An interval parametrization of the entire rim

Traverse the two arcs of the square in opposite directions, identifying
only the initial and final points of the resulting closed path.
-/

@[expose] public section

open Set Topology
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.RimGrid
open Period

theorem middle (t : I) (h : 2 * (t : ℝ) = 1) :
    first (high t) = second (unitInterval.symm (low t)) := by
  have a : high t = 1 := Subtype.ext (by simp [high,h])
  have b : low t = 0 := Subtype.ext (by simp [low,h])
  rw [a,b,unitInterval.symm_zero,first_one]

/-- Traverse the boundary square once in the orientation of the rim. -/
def clock : C(I,S) where
  toFun t := if 2 * (t : ℝ) ≤ 1 then first (high t) else second (unitInterval.symm (low t))
  continuous_toFun := Continuous.if_le (first.continuous.comp continuous_high)
    (second.continuous.comp (unitInterval.continuous_symm.comp continuous_low))
    (continuous_const.mul continuous_subtypeVal) continuous_const middle

private theorem left (t a : I) (h : 2 * (t : ℝ) = (a : ℝ)) : clock t = first a := by
  have le : 2 * (t : ℝ) ≤ 1 := h.le.trans a.property.2
  have e : high t = a := Subtype.ext ((min_eq_right le).trans h)
  simp only [clock,ContinuousMap.coe_mk,ite_eq_left le,e]

private theorem right (t b : I) (h : 2 - 2 * (t : ℝ) = (b : ℝ)) : clock t = second b := by
  have le : 1 ≤ 2 * (t : ℝ) := by linarith [b.property.2]
  have e : unitInterval.symm (low t) = b := by
    apply Subtype.ext
    rw [unitInterval.coe_symm_eq]
    change 1 - max 0 (2 * (t : ℝ) - 1) = _
    rw [max_eq_right (sub_nonneg.mpr le)]
    linarith
  simp only [clock,ContinuousMap.coe_mk]
  split
  · next ht => rw [middle t (le_antisymm ht le),e]
  · rw [e]

theorem clock_join : clock 1 = clock 0 := by
  rw [left 0 0 (by norm_num),right 1 0 (by norm_num),first_zero]

theorem clock_onto : Function.Surjective clock := by
  intro z
  obtain ⟨a|a,rfl⟩ := arcs_quotient.surjective z
  · let t : I := ⟨(a : ℝ) / 2,by constructor <;> linarith [a.property.1,a.property.2]⟩
    exact ⟨t,left t a (by dsimp [t]; ring)⟩
  · let t : I := ⟨1 - (a : ℝ) / 2,by constructor <;> linarith [a.property.1,a.property.2]⟩
    exact ⟨t,right t a (by dsimp [t]; ring)⟩

private theorem pieces (t : I) :
    (∃ a : I, clock t = first a ∧ 2 * (t : ℝ) = (a : ℝ)) ∨
    (∃ b : I, clock t = second b ∧ 2 - 2 * (t : ℝ) = (b : ℝ)) := by
  rcases le_total (2 * (t : ℝ)) 1 with h|h
  · exact .inl ⟨⟨_,by linarith [t.property.1],h⟩,left _ _ rfl,rfl⟩
  · let b : I := ⟨2 - 2 * (t : ℝ),by constructor <;> linarith [t.property.2]⟩
    exact .inr ⟨b,right t b rfl,rfl⟩

private theorem cross {s t a b : I} (hs : 2 * (s : ℝ) = (a : ℝ))
    (ht : 2 - 2 * (t : ℝ) = (b : ℝ)) (eq : first a = second b) :
    s = t ∨ (s = 0 ∧ t = 1) := by
  have he := congrArg time eq
  rw [time_first,time_second] at he
  obtain rfl : a = b := Subtype.ext (by linarith)
  rcases overlap a eq with rfl|rfl
  · simp only [Set.Icc.coe_zero] at hs ht
    right
    constructor <;> apply Subtype.ext <;> simp only [Set.Icc.coe_zero,Set.Icc.coe_one] <;> linarith
  · simp only [Set.Icc.coe_one] at hs ht
    exact .inl (Subtype.ext (by linarith))

theorem clock_unique {s t : I} (e : clock s = clock t) :
    s = t ∨ (s = 1 ∧ t = 0) ∨ (t = 1 ∧ s = 0) := by
  rcases pieces s with ⟨a,ea,ha⟩|⟨a,ea,ha⟩ <;>
    rcases pieces t with ⟨b,eb,hb⟩|⟨b,eb,hb⟩ <;> rw [ea,eb] at e
  · have h := congrArg time e
    rw [time_first,time_first] at h
    exact .inl (Subtype.ext (by linarith))
  · exact (cross ha hb e).imp_right fun h => .inr h.symm
  · exact (cross hb ha e.symm).imp Eq.symm fun h => .inl h.symm
  · have h := congrArg time e
    rw [time_second,time_second] at h
    exact .inl (Subtype.ext (by linarith))

end WhiteheadDirect.RimGrid
