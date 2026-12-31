/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import Std

/-!
# Two-port permanent conditions and a signed unit example

The ports are specified by the deleted row and the deleted column.
Our row and column indices are zero-based.  The two distinguished indices
in the example are 0 and 3. The transfer-two matrix agrees with a prior example
by akiezun after transposition and relabeling. See the project source notes.
-/

@[expose] public section
namespace PortPermanent

/-- An integer matrix indexed by m row labels and n column labels. -/
abbrev Matrix (m n : Nat) := Fin m → Fin n → Int

variable {m n : Nat}

/-- First-row expansion without alternating signs.  Every occurrence of a
chosen column is charged separately, and one copy is removed.  The row
and column lists used by minors below have no repeated indices.  The
empty assignment contributes one only if no columns are left. -/
def permanentOn (A : Matrix m n) : List (Fin m) → List (Fin n) → Int
  | [], [] => 1
  | [], _ :: _ => 0
  | i :: rows, cols =>
    (cols.map fun j => A i j * permanentOn A rows (cols.erase j)).sum

theorem empty (A : Matrix m n) : permanentOn A [] [] = 1 := by
  rw [permanentOn]

theorem expand (A : Matrix m n) (i : Fin m) (rows : List (Fin m))
    (cols : List (Fin n)) :
    permanentOn A (i :: rows) cols =
      (cols.map fun j => A i j * permanentOn A rows (cols.erase j)).sum := by
  rw [permanentOn]

/-- Ordered original indices after simultaneous deletion. Repeating an
index in the deletion request has no effect. -/
def remaining (deleted : List (Fin n)) : List (Fin n) :=
  (List.finRange n).filter fun i => decide (i ∉ deleted)

theorem mem_remaining (deleted : List (Fin n)) (i : Fin n) :
    i ∈ remaining deleted ↔ i ∉ deleted := by
  simp only [remaining, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]

theorem remaining_nodup (deleted : List (Fin n)) :
    (remaining deleted).Nodup :=
  List.filter_sublist.nodup (List.nodup_finRange n)

theorem remaining_nil (n : Nat) : remaining ([] : List (Fin n)) = List.finRange n := by
  unfold remaining
  exact List.filter_eq_self.mpr (fun _ _ => by simp)

/-- The permanent evaluated on all rows and columns in index order. -/
def permanent (A : Matrix n n) : Int :=
  permanentOn A (List.finRange n) (List.finRange n)

/-- The first list removes rows, the second removes columns. -/
def minor (A : Matrix m n) (delRows : List (Fin m)) (delCols : List (Fin n)) : Int :=
  permanentOn A (remaining delRows) (remaining delCols)

theorem minor_nil (A : Matrix n n) : minor A [] [] = permanent A := by
  simp only [minor, remaining_nil, permanent]

/-- The permanent after deleting row i and column j. -/
def single (A : Matrix m n) (i : Fin m) (j : Fin n) : Int :=
  minor A [i] [j]

/-- The five conditions, with both cross directions asserted separately.
The common value is a free integer parameter. -/
structure Port (A : Matrix n n) (a b : Fin n) (c : Int) : Prop where
  /-- The two port labels are distinct. -/
  distinct : a ≠ b
  /-- The permanent of the whole matrix is zero. -/
  whole : permanent A = 0
  /-- Deleting row a and column a gives zero permanent. -/
  first : single A a a = 0
  /-- Deleting row b and column b gives zero permanent. -/
  second : single A b b = 0
  /-- Deleting both port rows and both port columns gives zero permanent. -/
  interior : minor A [a,b] [a,b] = 0
  /-- Deleting row a and column b gives the common transfer. -/
  forward : single A a b = c
  /-- Deleting row b and column a gives the common transfer. -/
  backward : single A b a = c
  /-- The common transfer is nonzero. -/
  nonzero : c ≠ 0

theorem Port.unique {A : Matrix n n} {a b : Fin n} {c d : Int}
    (h : Port A a b c) (k : Port A a b d) : c = d :=
  h.forward.symm.trans k.forward

/-- Integer sums on a list, with no condition on entries outside the list. -/
theorem sum_vanish {α : Type} (xs : List α) (g : α → Int)
    (zero : ∀ x, x ∈ xs → g x = 0) : (xs.map g).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun y hy => zero y (List.mem_cons_of_mem _ hy))
    rw [List.map_cons, List.sum_cons, zero x (by simp), tail, Int.add_zero]

theorem sum_single {α : Type} (xs : List α) (g : α → Int) (j : α)
    (nd : xs.Nodup) (mem : j ∈ xs)
    (off : ∀ y, y ∈ xs → y ≠ j → g y = 0) :
    (xs.map g).sum = g j := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp mem with eq | later
    · subst j
      have tail : (xs.map g).sum = 0 := by
        apply sum_vanish
        intro y hy
        exact off y (List.mem_cons_of_mem _ hy) (fun e => fresh (e ▸ hy))
      rw [tail, Int.add_zero]
    · have ne : x ≠ j := fun eq => fresh (eq.symm ▸ later)
      have tail := ih rest later (fun y hy => off y (List.mem_cons_of_mem _ hy))
      rw [off x (by simp) ne, tail, Int.zero_add]

/-- A useful reduction when the next row has only one available entry. -/
theorem expand_single (A : Matrix m n) (i : Fin m) (rows : List (Fin m))
    (cols : List (Fin n)) (j : Fin n) (nd : cols.Nodup) (mem : j ∈ cols)
    (off : ∀ k, k ∈ cols → k ≠ j → A i k = 0) :
    permanentOn A (i :: rows) cols = A i j * permanentOn A rows (cols.erase j) := by
  rw [expand]
  refine sum_single cols (fun k => A i k * permanentOn A rows (cols.erase k)) j nd mem ?_
  intro k hk ne
  rw [off k hk ne, Int.zero_mul]

theorem expand_zero (A : Matrix m n) (i : Fin m) (rows : List (Fin m))
    (cols : List (Fin n)) (zero : ∀ k, k ∈ cols → A i k = 0) :
    permanentOn A (i :: rows) cols = 0 := by
  rw [expand]
  apply sum_vanish
  intro k hk
  rw [zero k hk, Int.zero_mul]

/-- Keep every full assignment weight as a separate list item.
With distinct columns the first choice is the column for the first
row. Continuing on the erased list uses each column exactly once.
Zero-weight assignments are retained. -/
def weightsOn (A : Matrix m n) : List (Fin m) → List (Fin n) → List Int
  | [], [] => [1]
  | [], _ :: _ => []
  | i :: rows, cols =>
    cols.flatMap fun j =>
      (weightsOn A rows (cols.erase j)).map fun z => A i j * z

theorem sum_scale (xs : List Int) (a : Int) :
    (xs.map fun z => a * z).sum = a * xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.map_cons, List.sum_cons, ih, List.sum_cons, Int.mul_add]

theorem sum_blocks {α : Type} (xs : List α) (g : α → List Int) :
    (xs.flatMap g).sum = (xs.map fun x => (g x).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]

theorem permanentOn_sum (A : Matrix m n) (rows : List (Fin m)) (cols : List (Fin n)) :
    permanentOn A rows cols = (weightsOn A rows cols).sum := by
  induction rows generalizing cols with
  | nil => cases cols <;> simp [permanentOn, weightsOn]
  | cons i rows ih =>
    rw [expand, weightsOn, sum_blocks]
    simp only [sum_scale, ih]

theorem minor_sum (A : Matrix m n) (delRows : List (Fin m)) (delCols : List (Fin n)) :
    minor A delRows delCols =
      (weightsOn A (remaining delRows) (remaining delCols)).sum :=
  permanentOn_sum A _ _

/-- Row-major list of the entries. Equal integer values in different
positions occur separately. -/
def entries (A : Matrix m n) : List Int :=
  (List.finRange m).flatMap fun i => (List.finRange n).map (A i)

theorem mem_entries (A : Matrix m n) (z : Int) :
    z ∈ entries A ↔ ∃ i j, A i j = z := by
  unfold entries
  constructor
  · intro hz
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hz
    obtain ⟨j, _, eq⟩ := List.mem_map.mp hi
    exact ⟨i, j, eq⟩
  · rintro ⟨i, j, eq⟩
    exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
      List.mem_map.mpr ⟨j, List.mem_finRange j, eq⟩⟩

theorem entries_length (A : Matrix m n) : (entries A).length = m * n := by
  have aux (rs : List (Fin m)) :
      (rs.flatMap fun i => (List.finRange n).map (A i)).length = rs.length * n := by
    induction rs with
    | nil => simp
    | cons i rs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map,
        List.length_finRange, ih, List.length_cons, Nat.succ_mul]
      exact Nat.add_comm _ _
  unfold entries
  rw [aux, List.length_finRange]

/-- The number of matrix positions whose entries satisfy the given predicate. -/
def countWhere (A : Matrix m n) (P : Int → Prop) [DecidablePred P] : Nat :=
  ((entries A).filter fun z => decide (P z)).length

theorem countWhere_zero (A : Matrix m n) (P : Int → Prop) [DecidablePred P] :
    countWhere A P = 0 ↔ ∀ i j, ¬ P (A i j) := by
  have aux (xs : List Int) : xs.length = 0 ↔ ∀ z, z ∉ xs := by
    cases xs with
    | nil => simp
    | cons x xs =>
      constructor
      · intro h
        simp at h
      · intro h
        exact False.elim (h x (List.mem_cons_self ..))
  rw [countWhere, aux]
  constructor
  · intro h i j yes
    apply h (A i j)
    exact List.mem_filter.mpr ⟨(mem_entries A _).mpr ⟨i, j, rfl⟩, by simp [yes]⟩
  · intro h z hz
    obtain ⟨inside, test⟩ := List.mem_filter.mp hz
    obtain ⟨i, j, rfl⟩ := (mem_entries A z).mp inside
    exact h i j (of_decide_eq_true test)

/-- The number of matrix entries with absolute value greater than one. -/
def largeCount (A : Matrix m n) : Nat :=
  countWhere A (fun z => 1 < z.natAbs)

/-- The number of nonzero positions in the matrix. -/
def nonzeroCount (A : Matrix m n) : Nat :=
  countWhere A (fun z => z ≠ 0)

theorem largeCount_zero (A : Matrix m n) :
    largeCount A = 0 ↔ ∀ i j, (A i j).natAbs ≤ 1 := by
  rw [largeCount, countWhere_zero]
  constructor
  · intro h i j
    exact Nat.le_of_not_lt (h i j)
  · intro h i j
    exact Nat.not_lt_of_ge (h i j)

/-- Explicit alphabet, with no assumption about a fixed size or port set. -/
theorem unit_alphabet (A : Matrix m n) (h : largeCount A = 0) (i : Fin m) (j : Fin n) :
    A i j = -1 ∨ A i j = 0 ∨ A i j = 1 := by
  have bound := (largeCount_zero A).mp h i j
  cases e : A i j with
  | ofNat k =>
    rw [e] at bound
    change k ≤ 1 at bound
    have two : k = 0 ∨ k = 1 := by omega
    rcases two with rfl | rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  | negSucc k =>
    rw [e] at bound
    change k + 1 ≤ 1 at bound
    have zero : k = 0 := by omega
    subst k
    exact .inl rfl

/-- Four entries, in column order. -/
def row4 (a b c d : Int) (j : Fin 4) : Int :=
  match j.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

/-- The witness with the two outside indices as ports. -/
def star : Matrix 4 4 := fun i =>
  match i.val with
  | 0 => row4 0 1 (-1) 0
  | 1 => row4 1 (-1) 1 0
  | 2 => row4 0 1 1 1
  | _ => row4 0 1 1 0

/-- The two indices, in the paper's first-to-last order. -/
def left : Fin 4 := 0
/-- The last index of the four-by-four matrix, used as the right port. -/
def right : Fin 4 := 3

theorem retained_left : remaining [left] = [1,2,3] := by decide
theorem retained_right : remaining [right] = [0,1,2] := by decide
theorem retained_both : remaining [left,right] = [1,2] := by decide

theorem star_whole : permanent star = 0 := by decide
theorem star_first : single star left left = 0 := by decide
theorem star_second : single star right right = 0 := by decide
theorem star_interior : minor star [left,right] [left,right] = 0 := by decide
theorem star_forward : single star left right = 2 := by decide
theorem star_backward : single star right left = 2 := by decide

theorem star_port : Port star left right 2 :=
  ⟨by decide, star_whole, star_first, star_second, star_interior,
    star_forward, star_backward, by decide⟩

theorem star_large : largeCount star = 0 := by decide
theorem star_nonzero : nonzeroCount star = 10 := by decide

theorem star_bound (i j : Fin 4) : (star i j).natAbs ≤ 1 :=
  (largeCount_zero star).mp star_large i j

theorem star_alphabet (i j : Fin 4) :
    star i j = -1 ∨ star i j = 0 ∨ star i j = 1 :=
  unit_alphabet star star_large i j

/-- One matrix witnesses all the simultaneous requirements. -/
theorem counterexample :
    ∃ A : Matrix 4 4, Port A left right 2 ∧ largeCount A = 0 ∧
      nonzeroCount A = 10 ∧ ∀ i j, (A i j).natAbs ≤ 1 :=
  ⟨star, star_port, star_large, star_nonzero, star_bound⟩

/-- The universal claim fails when the common value is allowed to vary. -/
theorem not_two_large :
    ¬ (∀ (A : Matrix 4 4) (c : Int), Port A left right c → 2 ≤ largeCount A) := by
  intro claim
  have h := claim star 2 star_port
  rw [star_large] at h
  omega

end PortPermanent
end
