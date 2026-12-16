/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Expansion

/-! # Commutators in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local
variable {G : Type} {L : Local G}

open Classical in
/-- The four-letter word for the local commutator. -/
def commWord (L : Local G) (x y : G) := [L.inv x, L.inv y, x, y]
open Classical in
/-- Evaluate the commutator word using the totalized local product. -/
def comm (L : Local G) (x y : G) := L.val (L.commWord x y)
open Classical in
/-- Equality of the two totalized products with the factors exchanged. -/
def Commutes (L : Local G) (x y : G) := L.total x y = L.total y x

namespace Chart
variable (C : Chart L)

open Classical in
theorem inv_inv (x : G) : L.inv (L.inv x) = x := inverse_of_left (L.rightInv _)

open Classical in
theorem comm_eq {x y : G} (le : C.d x + C.d y ≤ 1 / 10) :
    L.comm x y = L.total (L.inv (L.total y x)) (L.total x y) := by
  have p := C.split_val [L.inv x, L.inv y] [x, y] (by simp [C.inv]; linarith)
  rw [C.inv_total (by linarith)]
  simpa [comm, commWord, val, L.total_eq (L.right _)] using p

open Classical in
theorem comm_spec {x y : G} (le : C.d x + C.d y ≤ 1 / 10) :
    L.mul (L.total y x) (L.comm x y) (L.total x y) ∧ C.d (L.comm x y) ≤ C.d x * C.d y := by
  obtain ⟨z, m, d⟩ := C.bracket x y le
  have a := C.total_le (x := y) (y := x) (by linarith)
  have nx := C.nn x
  have ny := C.nn y
  have b := C.left_undo (x := L.total y x) (y := z) (by nlinarith)
  rw [L.total_eq m] at b
  rw [C.comm_eq le, b]
  exact ⟨m, d⟩

open Classical in
theorem comm_inv {x y : G} (le : C.d x + C.d y ≤ 1 / 10) :
    L.inv (L.comm x y) = L.comm y x := by
  have a := C.total_le (x := x) (y := y) (by linarith)
  have b := C.total_le (x := y) (y := x) (by linarith)
  rw [C.comm_eq le, C.comm_eq (x := y) (by linarith),
    C.inv_total (by rw [C.inv]; linarith), inv_inv]

open Classical in
theorem comm_one {x y : G} (le : C.d x + C.d y ≤ 1 / 10) :
    L.comm x y = L.e ↔ L.Commutes x y := by
  have m := (C.comm_spec le).1
  constructor
  · intro e
    rw [e] at m
    exact L.unique m (L.right _)
  intro e
  unfold Commutes at e
  rw [e] at m
  exact C.cancel.1 _ trivial _ trivial _ trivial _ trivial m (L.right _)

open Classical in
theorem val_inv (w : List G) (le : weightSum C.d w ≤ 1 / 10) :
    L.val (w.reverse.map L.inv) = L.inv (L.val w) := by
  have cost : ∀ l : List G, weightSum C.d (l.reverse.map L.inv) = weightSum C.d l := by
    intro l
    simp [weightSum, List.map_map, Function.comp_def, C.inv, List.map_reverse]
  induction w with
  | nil => exact (inverse_of_left (L.left L.e)).symm
  | cons x w ih =>
    rw [weightSum_cons] at le
    have d := C.nn x
    have b := C.short w (by linarith)
    rw [List.reverse_cons, List.map_append, List.map_singleton, C.split_val _ _
      (by rw [cost]; simp [C.inv]; linarith), ih (by linarith)]
    change L.total _ (L.total _ L.e) = L.inv (L.total x (L.val w))
    rw [L.total_eq (L.right _), C.inv_total (by linarith)]

variable {r : ℕ} (g : Fin r → G)
open Classical in
theorem reverse_read (w : Word r) :
    (reverseSigns w).map (L.readLetter g) = (w.map (L.readLetter g)).reverse.map L.inv := by
  rw [reverseSigns, List.map_map, ← List.map_reverse, List.map_map]
  apply List.map_congr_left
  rintro ⟨i, b⟩ _
  cases b <;> simp [readLetter, inv_inv]

open Classical in
theorem reverse_cost (w : Word r) :
    weightSum C.d ((reverseSigns w).map (L.readLetter g)) =
      weightSum C.d (w.map (L.readLetter g)) := by
  rw [reverse_read]
  simp [weightSum, List.map_map, Function.comp_def, C.inv, List.map_reverse]

open Classical in
theorem bracket_eval (u v : Word r)
    (le : weightSum C.d (u.map (L.readLetter g)) + weightSum C.d (v.map (L.readLetter g)) ≤ 1 /
        20) :
    L.val ((Local.bracket u v).map (L.readLetter g)) =
      L.comm (L.val (u.map (L.readLetter g))) (L.val (v.map (L.readLetter g))) := by
  let a := u.map (L.readLetter g)
  let b := v.map (L.readLetter g)
  change weightSum C.d a + weightSum C.d b ≤ _ at le
  have na := weightSum_nn C.nn a
  have nb := weightSum_nn C.nn b
  have ax := C.short a (by linarith)
  have bx := C.short b (by linarith)
  rw [show Local.bracket u v = (reverseSigns u ++ reverseSigns v) ++ (u++v) by
    simp [Local.bracket, List.append_assoc], List.map_append, List.map_append, List.map_append]
  rw [C.split_val _ _ (by simp only [weightSum_append, C.reverse_cost]; unfold a b at le; linarith),
    C.split_val _ _ (by rw [C.reverse_cost, C.reverse_cost]; unfold a b at le; linarith),
    C.split_val a b (by linarith), reverse_read, reverse_read]
  change L.total (L.total (L.val (a.reverse.map L.inv)) (L.val (b.reverse.map L.inv))) _ = _
  rw [C.val_inv a (by linarith), C.val_inv b (by linarith),
    C.comm_eq (x := L.val a) (y := L.val b) (by linarith), C.inv_total (by linarith)]

open Classical in
theorem bracket_letters (i j : Letter r)
    (le : C.d (L.readLetter g i) + C.d (L.readLetter g j) ≤ 1 / 20) :
    L.val ((Local.bracket [i] [j]).map (L.readLetter g)) =
      L.comm (L.readLetter g i) (L.readLetter g j) := by
  rw [C.bracket_eval g [i] [j] (by simpa using le)]
  simp [val, L.total_eq (L.right _)]

end Chart
end BGT.Local
