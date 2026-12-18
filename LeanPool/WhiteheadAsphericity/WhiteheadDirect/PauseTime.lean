/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Polygon

/-!
# Time change for a word with deleted intervals

The last position in the list is traversed first. Each retained interval
contributes its elapsed time, capped at one. Summing these contributions
and dividing by the shortened length removes the pauses continuously.
-/

@[expose] public section

open scoped unitInterval
noncomputable section
namespace WhiteheadDirect

variable {α : Type*}

namespace PauseTime

variable (keep : α → Bool)

private def elapsed : List α → ℝ → ℝ
  | [], _ => 0
  | p :: v, x => elapsed v x +
      if keep p then max 0 (min 1 (x - (v.length : ℝ))) else 0

private theorem continuous_elapsed (l : List α) : Continuous (elapsed keep l) := by
  induction l with
  | nil => exact continuous_const
  | cons p v ih =>
    change Continuous (fun x => elapsed keep (p :: v) x)
    simp only [elapsed]
    cases h : keep p
    · simpa only [Bool.false_eq_true, ite_false, add_zero] using ih
    · simp only [ite_true]
      exact ih.add (continuous_const.max (continuous_const.min
        (continuous_id.sub continuous_const)))

private theorem monotone_elapsed (l : List α) : Monotone (elapsed keep l) := by
  induction l with
  | nil => exact monotone_const
  | cons p v ih =>
    intro x y h
    rw [elapsed, elapsed]
    apply add_le_add (ih h)
    split
    · exact max_le_max le_rfl (min_le_min le_rfl (sub_le_sub h le_rfl))
    · exact le_rfl

private theorem before (p : α) (v : List α) {x : ℝ} (hx : x ≤ v.length) :
    elapsed keep (p :: v) x = elapsed keep v x := by
  have h : min 1 (x - (v.length : ℝ)) ≤ 0 := (min_le_right _ _).trans (sub_nonpos.mpr hx)
  simp [elapsed, max_eq_left h]

private theorem zero (l : List α) : elapsed keep l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons p v ih => exact (before keep p v (Nat.cast_nonneg _)).trans ih

private theorem full (l : List α) (x : ℝ) (hx : (l.length : ℝ) ≤ x) :
    elapsed keep l x = ((l.filter keep).length : ℝ) := by
  induction l with
  | nil => simp [elapsed]
  | cons p v ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one] at hx
    have hv : (v.length : ℝ) ≤ x := (le_add_of_nonneg_right zero_le_one).trans hx
    have hs : 1 ≤ x - (v.length : ℝ) := le_sub_iff_add_le'.mpr hx
    rw [elapsed, ih hv, min_eq_left hs, max_eq_right zero_le_one]
    cases h : keep p <;> simp [h]

private theorem at_interval (u : List α) (p : α) (v : List α) (t : I) :
    elapsed keep (u ++ p :: v) ((v.length : ℝ) + t) =
      ((v.filter keep).length : ℝ) + (if keep p then (t : ℝ) else 0) := by
  induction u with
  | nil =>
    rw [List.nil_append, elapsed, full keep v _ (le_add_of_nonneg_right t.property.1),
      add_sub_cancel_left, min_eq_right t.property.2, max_eq_right t.property.1]
  | cons a u ih =>
    have hu : (v.length : ℝ) + (t : ℝ) ≤ ((u ++ p :: v).length : ℝ) := by
      rw [List.length_append, List.length_cons, Nat.cast_add, Nat.cast_add, Nat.cast_one]
      exact (add_le_add_right t.property.2 _).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
    rw [List.cons_append, before keep a _ hu, ih]

end PauseTime

open PauseTime in
/-- Rescale the old parametrization to the shortened one. Deleted
positions are sent to a single time, with both endpoints included. -/
theorem pauseTime (l : List α) (keep : α → Bool) (hne : l.filter keep ≠ []) :
    ∃ g : C(I, I), Monotone g ∧ g 0 = 0 ∧ g 1 = 1 ∧
      ∀ (u : List α) (p : α) (v : List α), l = u ++ p :: v → ∀ s t : I,
        (s : ℝ) * (l.length : ℝ) = (v.length : ℝ) + (t : ℝ) →
        (g s : ℝ) * ((l.filter keep).length : ℝ) =
          ((v.filter keep).length : ℝ) + (if keep p then (t : ℝ) else 0) := by
  let a := (l.length : ℝ)
  let b := ((l.filter keep).length : ℝ)
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hb : 0 < b := Nat.cast_pos.mpr (List.length_pos_iff.mpr hne)
  let f (s : I) : ℝ := elapsed keep l ((s : ℝ) * a) / b
  have hc : Continuous f := ((continuous_elapsed keep l).comp
    (continuous_subtype_val.mul continuous_const)).div_const b
  have hm : Monotone f := fun _ _ h => div_le_div_of_nonneg_right
    (monotone_elapsed keep l (mul_le_mul_of_nonneg_right h ha)) hb.le
  have h0 : f 0 = 0 := by simp [f, zero]
  have h1 : f 1 = 1 := by
    change (elapsed keep l ((1 : I) * a) / b) = 1
    rw [Set.Icc.coe_one, one_mul, full keep l a le_rfl]
    exact div_self hb.ne'
  have hr (s : I) : f s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨h0.symm.trans_le (hm (show (0 : I) ≤ s from s.property.1)),
     (hm (show s ≤ (1 : I) from s.property.2)).trans_eq h1⟩
  let g : C(I, I) := ⟨fun s => ⟨f s, hr s⟩, hc.subtype_mk hr⟩
  refine ⟨g, fun _ _ h => hm h, Subtype.ext h0, Subtype.ext h1, ?_⟩
  intro u p v he s t hs
  change elapsed keep l ((s : ℝ) * (l.length : ℝ)) / b * b = _
  rw [div_mul_cancel₀ _ hb.ne', hs, he]
  exact at_interval keep u p v t

end WhiteheadDirect
