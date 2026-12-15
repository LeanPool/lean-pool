/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Commutators

/-! # Hall witt in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local.Chart
variable {G : Type} {L : Local G} (C : Chart L) {r : ℕ}

namespace Free
open Classical in
/-- Prepend a signed letter, cancelling an inverse letter at the front when present. -/
def reduceStep (a : Letter r) (s : Word r) : Word r :=
  match s with
  | [] => [a]
  | b::w => if b = (a.1,!a.2) then w else a::b::w

open Classical in
/-- Freely reduce a signed word by folding the adjacent cancellation operation. -/
def reduce (w : Word r) := w.foldr reduceStep []

open Classical in
/-- A conjugated double commutator word in the Hall–Witt identity. -/
def term (x y z : Fin 3) : Word 3 :=
  [(y, false)] ++ Local.bracket (Local.bracket [(x, true)] [(y, false)]) [(z, true)] ++ [(y, true)]

open Classical in
theorem hall_witt : reduce (term 0 1 2 ++ (term 1 2 0 ++ term 2 0 1)) = [] := by decide
open Classical in
theorem term_length (x y z : Fin 3) : (term x y z).length = 12 := rfl
end Free

open Classical in
theorem word_length_bound (g : Fin r → G) {b : ℝ} (small : ∀ i, C.d (g i) ≤ b)
    (w : Word r) : weightSum C.d (w.map (L.readLetter g)) ≤ w.length * b := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons, weightSum_cons, C.read_cost, List.length_cons, Nat.cast_succ]
    linarith only [ih, small a.1]

open Classical in
theorem reduce_word (g : Fin r → G) (small : ∀ i, C.d (g i) ≤ 1 / 1000000)
    (w : Word r) (le : w.length ≤ 100) :
    (Free.reduce w).length ≤ w.length ∧
    L.val (w.map (L.readLetter g)) = L.val ((Free.reduce w).map (L.readLetter g)) := by
  induction w with
  | nil => exact ⟨le_rfl, rfl⟩
  | cons a w ih =>
    rw [List.length_cons] at le
    obtain ⟨l, e⟩ := ih (by omega)
    rw [show Free.reduce (a::w) = Free.reduceStep a (Free.reduce w) from rfl]
    rw [show L.val ((a::w).map (L.readLetter g)) =
      L.total (L.readLetter g a) (L.val (w.map (L.readLetter g))) from rfl, e]
    cases eq : Free.reduce w with
    | nil => exact ⟨by simp [Free.reduceStep], rfl⟩
    | cons b v =>
      rw [eq, List.length_cons] at l
      rw [Free.reduceStep]
      split
      · rename_i h
        subst b
        refine ⟨by simp; omega,?_⟩
        have rev : L.readLetter g (a.1,!a.2) = L.inv (L.readLetter g a) := by
          cases a with
          | mk i t => cases t <;> simp [readLetter, inv_inv]
        let x := L.readLetter g a
        let z := L.val (v.map (L.readLetter g))
        have hx : C.d x ≤ 1 / 1000000 := (C.read_cost _ _).le.trans (small _)
        have b := C.word_length_bound g small v
        have u : (v.length : ℝ) ≤ 100 := by exact_mod_cast (show v.length ≤ 100 by omega)
        have hz : C.d z ≤ 1 / 100 := (C.short _ (by linarith)).trans (by linarith)
        rw [List.map_cons, rev]
        change L.total x (L.total (L.inv x) z) = z
        rw [← C.assoc (by rw [C.inv]; linarith), L.total_eq (L.rightInv _), L.total_eq (L.left _)]
      exact ⟨by simp; omega, rfl⟩

open Classical in
theorem term_eval (g : Fin 3 → G) (small : ∀ i, C.d (g i) ≤ 1 / 1000000) (x y z : Fin 3) :
    L.val ((Free.term x y z).map (L.readLetter g)) = L.e ↔
      L.Commutes (L.comm (g x) (L.inv (g y))) (g z) := by
  let a := Local.bracket [(x, true)] [(y, false)]
  let b := Local.bracket a [(z, true)]
  let c := L.comm (g x) (L.inv (g y))
  have ha := C.word_length_bound g small a
  have hb := C.word_length_bound g small b
  rw [show a.length = 4 from rfl] at ha
  rw [show b.length = 10 from rfl] at hb
  norm_num only [Nat.cast_ofNat] at ha hb
  have ac : L.val (a.map (L.readLetter g)) = c := by
    have d := C.bracket_letters g (x, true) (y, false)
      (by simp only [C.read_cost]; linarith [small x, small y])
    exact d
  have sz : L.readLetter g (z, true) = g z := rfl
  have bc : L.val (b.map (L.readLetter g)) = L.comm c (g z) := by
    have d := C.bracket_eval g a [(z, true)]
      (by simp only [List.map_singleton, weightSum_cons, weightSum_nil, sz]; linarith [small z])
    rw [ac, List.map_singleton, sz, show L.val [g z] = g z from L.total_eq (L.right _)] at d
    exact d
  have sc := C.short (a.map (L.readLetter g)) (by linarith)
  rw [ac] at sc
  let t := L.comm c (g z)
  have sy := small y
  have st : C.d t ≤ 1 / 1000 := by
    have e := C.short (b.map (L.readLetter g)) (by linarith)
    rw [bc] at e
    unfold t
    linarith
  have m := C.binary (x := L.inv (g y)) (y := L.total t (g y))
    (by rw [C.inv]; linarith [C.total_le (x := t) (y := g y) (by linarith)])
  have eq : L.val ((Free.term x y z).map (L.readLetter g)) =
      L.total (L.inv (g y)) (L.total t (g y)) := by
    change L.val (([(y, false)] ++ b ++ [(y, true)]).map (L.readLetter g)) = _
    rw [List.append_assoc, List.map_append, List.map_append, List.map_singleton, List.map_singleton]
    change L.total (L.inv (g y)) (L.val (b.map (L.readLetter g) ++ [g y])) = _
    rw [C.split_val _ _ (by rw [weightSum_cons, weightSum_nil]; linarith), bc,
      show L.val [g y] = g y from L.total_eq (L.right _)]
  rw [eq, ← C.comm_one (x := c) (y := g z) (by linarith [small z])]
  change _ ↔ t = L.e
  constructor
  · intro e
    rw [e] at m
    have k := C.cancel.1 _ trivial _ trivial _ trivial _ trivial m (L.leftInv _)
    have p := C.binary (x := t) (y := g y) (by linarith)
    rw [k] at p
    exact C.cancel.2.1 _ trivial _ trivial _ trivial _ trivial p (L.left _)
  intro e
  rw [e, L.total_eq (L.left _), L.total_eq (L.leftInv _)]

open Classical in
theorem hall_witt {x y z : G} (hx : C.d x ≤ 1 / 1000000)
    (hy : C.d y ≤ 1 / 1000000) (hz : C.d z ≤ 1 / 1000000)
    (p : L.Commutes (L.comm y (L.inv z)) x)
    (q : L.Commutes (L.comm z (L.inv x)) y) :
    L.Commutes (L.comm x (L.inv y)) z := by
  let g : Fin 3 → G := fun i => if i = 0 then x else if i = 1 then y else z
  have small (i : Fin 3) : C.d (g i) ≤ 1 / 1000000 := by
    unfold g
    split
    · exact hx
    split <;> assumption
  let f := L.readLetter g
  let w := Free.term 0 1 2
  let v := Free.term 1 2 0
  let u := Free.term 2 0 1
  have van : L.val ((w ++ (v ++ u)).map f) = L.e := by
    have e := (C.reduce_word g small (w ++ (v ++ u)) (by unfold w v u; decide)).2
    rw [Free.hall_witt] at e
    exact e
  have b (a b c : Fin 3) : weightSum C.d ((Free.term a b c).map f) ≤ 1 / 100 :=
    (C.word_length_bound g small _).trans (by rw [Free.term_length]; norm_num)
  have ew : weightSum C.d (w.map f) ≤ 1 / 100 := b 0 1 2
  have ev : weightSum C.d (v.map f) ≤ 1 / 100 := b 1 2 0
  have eu : weightSum C.d (u.map f) ≤ 1 / 100 := b 2 0 1
  have a : L.val (v.map f) = L.e := (C.term_eval g small 1 2 0).mpr p
  have d : L.val (u.map f) = L.e := (C.term_eval g small 2 0 1).mpr q
  rw [List.map_append, List.map_append, C.split_val _ _ (by rw [weightSum_append]; linarith),
    C.split_val _ _ (by linarith), a, d, L.total_eq (L.right _), L.total_eq (L.right _)] at van
  exact (C.term_eval g small 0 1 2).mp van

end BGT.Local.Chart
