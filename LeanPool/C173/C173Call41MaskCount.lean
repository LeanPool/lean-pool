/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173Call41SiteBoxes

/-! The actual four-site boxes and the frozen Call 32 mask counts agree. -/

@[expose] public section
namespace C173.Call41

open Call05 (verts)
open Call32 (Mask homFour acceptedTriples fourthFiber)

/-- The six edge tests in exactly the native mask order 01,02,12,03,13,23. -/
def acceptsMask (adj : Nat → Nat → Bool) (mask : Mask) (g : Fin 4 → Nat) : Bool :=
  let (a,b,c,d,e,f) := mask
  (!a || adj (g 0) (g 1)) && ((!b || adj (g 0) (g 2)) && (!c || adj (g 1) (g 2))) &&
    ((!d || adj (g 0) (g 3)) && (!e || adj (g 1) (g 3)) && (!f || adj (g 2) (g 3)))

private theorem sum_gate (xs : List α) (p : α → Bool) (f : α → Nat) :
    (xs.map (fun z ↦ if p z then f z else 0)).sum = ((xs.filter p).map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [h, ih]

private theorem boxStep {n} (p : (Fin (n+1) → Nat) → Bool) :
    (boxes (n+1) (fun _ ↦ verts)).countP p =
      (verts.map fun x ↦ (boxes n (fun _ ↦ verts)).countP (fun h ↦ p (consSite x h))).sum := by
  simp only [boxes, List.countP_flatMap, List.countP_map, Function.comp_def]

private theorem box0_count (p : (Fin 0 → Nat) → Bool) :
    (boxes 0 (fun _ ↦ verts)).countP p = if p Fin.elim0 then 1 else 0 := by
  simp only [boxes, List.countP_cons, List.countP_nil]
  cases p Fin.elim0 <;> decide

private theorem accepts_cons (adj : Nat → Nat → Bool) (a b c d e f : Bool) (x y z w : Nat) :
    acceptsMask adj (a,b,c,d,e,f)
      (consSite x (consSite y (consSite z (consSite w Fin.elim0)))) =
    ((!a || adj x y) && ((!b || adj x z) && (!c || adj y z)) &&
      ((!d || adj x w) && (!e || adj y w) && (!f || adj z w))) := rfl

private theorem sum_const_one (xs : List α) : (xs.map fun _ ↦ (1 : Nat)).sum = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.add_comm]

private theorem sum_const_zero (xs : List α) : (xs.map fun _ ↦ (0 : Nat)).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.add_zero]

private theorem sum_flat_map (xs : List α) (f : α → List Nat) :
    (xs.flatMap f).sum = (xs.map fun z ↦ (f z).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]

private theorem folded_mask_count
    (adj : Nat → Nat → Bool) (a b c d e f : Bool) :
    (boxes 4 (fun _ ↦ verts)).countP (acceptsMask adj (a,b,c,d,e,f)) =
    (verts.map fun x ↦ (verts.map fun y ↦ if !a || adj x y then
      (verts.map fun z ↦ if (!b || adj x z) && (!c || adj y z) then
        fourthFiber adj x y z d e f else 0).sum else 0).sum).sum := by
  simp only [boxStep, box0_count, accepts_cons]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  by_cases hxy : (!a || adj x y) = true
  · simp only [hxy, Bool.true_and, ↓reduceIte]
    apply congrArg List.sum
    apply List.map_congr_left
    intro z _
    by_cases hz : ((!b || adj x z) && (!c || adj y z)) = true
    · simp only [hz, Bool.true_and, ↓reduceIte, sum_gate, sum_const_one, fourthFiber]
    · have hz' : ((!b || adj x z) && (!c || adj y z)) = false := Bool.eq_false_iff.2 hz
      simp only [hz', Bool.false_and, Bool.false_eq_true, ↓reduceIte, sum_const_zero]
  · have hxy' : (!a || adj x y) = false := Bool.eq_false_iff.2 hxy
    simp only [hxy', Bool.false_and, Bool.false_eq_true, ↓reduceIte, sum_const_zero]

/-- Exact readback of the actual admissible four-site configurations into
the frozen audited homFour count. -/
theorem homFour_eq_box_count (adj : Nat → Nat → Bool) (mask : Mask) :
    homFour adj mask = ((boxes 4 (fun _ ↦ verts)).filter (acceptsMask adj mask)).length := by
  obtain ⟨a,b,c,d,e,f⟩ := mask
  rw [← List.countP_eq_length_filter, folded_mask_count]
  simp only [homFour, ← List.sum_eq_foldl, acceptedTriples,
    List.map_flatMap, List.map_map, Function.comp_def, sum_flat_map, sum_gate]

end C173.Call41
