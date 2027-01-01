/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.InducedSunEncodings.SunReduction

/-!
# The length of the cycle selected by a model

Incidences are counted by list position. In particular, equal or opposite
literals sharing a variable never require a distinctness hypothesis.
The last section isolates a one-bit correction per satisfied clause.
-/

@[expose] public section
namespace SunLength
open SunFormula SunSelection SunTraverse

variable {A B : Type} {m q r : Nat}

/-! ## Sums over finite lists -/

/-- The sum of f over all positions of the list, counting repeated entries separately. -/
def tally (f : A → Nat) (xs : List A) : Nat := (xs.map f).sum

theorem tally_cons (f : A → Nat) (x : A) (xs : List A) :
    tally f (x :: xs) = f x + tally f xs := by
  simp only [tally, List.map_cons, List.sum_cons]

theorem tally_add (f g : A → Nat) (xs : List A) :
    tally (fun x => f x + g x) xs = tally f xs + tally g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [tally_cons, tally_cons f, tally_cons g, ih]; omega

theorem tally_const (n : Nat) (xs : List A) :
    tally (fun _ => n) xs = n * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [tally_cons, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]

theorem tally_map (f : B → Nat) (g : A → B) (xs : List A) :
    tally f (xs.map g) = tally (fun x => f (g x)) xs := by
  simp only [tally, List.map_map, Function.comp_def]

theorem tally_append (f : A → Nat) (xs ys : List A) :
    tally f (xs ++ ys) = tally f xs + tally f ys := by
  simp only [tally, List.map_append, List.sum_append]

theorem tally_flatMap (f : B → Nat) (g : A → List B) (xs : List A) :
    tally f (xs.flatMap g) = tally (fun x => tally f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, tally_append, ih, tally_cons]

theorem tally_swap (f : A → B → Nat) (xs : List A) (ys : List B) :
    tally (fun x => tally (f x) ys) xs =
      tally (fun y => tally (fun x => f x y) xs) ys := by
  induction xs with
  | nil =>
    change 0 = tally (fun _ => 0) ys
    rw [tally_const, Nat.zero_mul]
  | cons x xs ih =>
    rw [tally_cons, ih]
    have step : (fun y => tally (fun t => f t y) (x :: xs)) =
        (fun y => f x y + tally (fun t => f t y) xs) :=
      funext fun y => tally_cons (fun t => f t y) x xs
    rw [step]
    exact (tally_add (f x) (fun y => tally (fun t => f t y) xs) ys).symm

theorem tally_step (f : A → Nat) (xs : List A) (g : Nat → Nat)
    (h : ∀ i (hi : i < xs.length), g (i + 1) = g i + f (xs[i]'hi)) :
    g xs.length = g 0 + tally f xs := by
  induction xs generalizing g with
  | nil => rfl
  | cons x xs ih =>
    have first : g 1 = g 0 + f x := h 0 (by simp)
    have rest : g (xs.length + 1) = g 1 + tally f xs := by
      apply ih (fun i => g (i + 1))
      intro i hi
      exact h (i + 1) (Nat.succ_lt_succ hi)
    rw [List.length_cons, tally_cons, rest, first, Nat.add_assoc]

theorem total_eq_tally (w : Fin m → Nat) :
    total w = tally w (List.finRange m) := by
  have hs : ∀ i (hi : i < (List.finRange m).length),
      offset w (i + 1) = offset w i + w ((List.finRange m)[i]'hi) := by
    intro i hi
    have hm : i < m := by simpa only [List.length_finRange] using hi
    rw [List.getElem_finRange hi]
    exact offset_succ w ⟨i, hm⟩
  have he := tally_step w (List.finRange m) (offset w) hs
  rw [List.length_finRange, show offset w 0 = 0 from rfl, Nat.zero_add] at he
  exact he

/-- The natural number one when x equals y and zero otherwise. -/
def mark [DecidableEq A] (x y : A) : Nat := if x = y then 1 else 0

theorem tally_mark [DecidableEq A] (x : A) (xs : List A) (h : xs.Nodup) :
    tally (mark x) xs = if x ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp [tally]
  | cons y ys ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp h
    rw [tally_cons, ih nd]
    by_cases e : x = y
    · subst x
      simp [mark, fresh]
    · simp [mark, e]

/-! ## From path lengths to the number of selected row ends -/

/-- The branches in the traversal order given by a and its canonical clause choices. -/
def chosen (F : Formula q r) (a : Assignment q) : List (Branch q r) :=
  (List.finRange (q + r + 3)).map (modelOrder F a)

/-- The sum of branch degrees along the chosen traversal, counting repeated incidences. -/
def occurrences (F : Formula q r) (a : Assignment q) : Nat :=
  tally (degree F) (chosen F a)

theorem length_occurrences (F : Formula q r) (a : Assignment q) :
    SunReduction.sunLength F a = q + r + 3 + 2 * occurrences F a := by
  have aux : ∀ xs : List (Branch q r),
      tally (pathLength F) xs = xs.length + 2 * tally (degree F) xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [tally_cons, ih, List.length_cons, tally_cons, pathLength]
      omega
  have he := aux (chosen F a)
  have size : (chosen F a).length = q + r + 3 := by
    rw [chosen, List.length_map, List.length_finRange]
  rw [size] at he
  rw [SunReduction.sunLength, total_eq_tally]
  unfold occurrences
  rw [← he]
  exact (tally_map (pathLength F) (modelOrder F a) (List.finRange (q + r + 3))).symm

/-- The number of endpoints of ban record b that name branch p in F. -/
def ends (F : Formula q r) (p : Branch q r) (b : Ban q r) : Nat :=
  mark (paths F b).1 p + mark (paths F b).2 p

theorem degree_tally (F : Formula q r) (p : Branch q r) :
    degree F p = tally (ends F p) (bans q r) := by
  have hs : ∀ i (hi : i < (bans q r).length),
      prior F p (i + 1) = prior F p i + ends F p ((bans q r)[i]'hi) := by
    intro i hi
    have ne := paths_ne F _ (List.getElem_mem (l := bans q r) hi)
    rw [prior_succ, incidence, List.getElem?_eq_getElem hi]
    apply congrArg (Nat.add (prior F p i))
    let b := (bans q r)[i]'hi
    change (if (paths F b).1 = p ∨ (paths F b).2 = p then 1 else 0) = ends F p b
    by_cases h : (paths F b).1 = p
    · have h' : (paths F b).2 ≠ p := fun e => ne (h.trans e.symm)
      simp [ends, mark, h, h']
    · simp [ends, mark, h]
  have he := tally_step (ends F p) (bans q r) (prior F p) hs
  rw [show prior F p 0 = 0 from rfl, Nat.zero_add] at he
  exact he

/-- The indicator of a branch selected by a and s, with every padding branch selected. -/
def pick (a : Assignment q) (s : Picks r) : Branch q r → Nat
  | .varPath x v => mark (a x) v
  | .clausePath j i => mark (s j) i
  | .padding _ => 1

theorem count_chosen (F : Formula q r) (a : Assignment q) (hs : Satisfies F a)
    (p : Branch q r) : tally (mark p) (chosen F a) = pick a (canonical F a) p := by
  have ha := (selected_iff F a (canonical F a)).mpr ⟨hs, rfl⟩
  have h : SunRing.Circuit SunRing.segment (selected a (canonical F a)) (modelOrder F a) :=
    order_circuit a _ ha
  have nd : (chosen F a).Nodup :=
    map_nodup (modelOrder F a) h.simple _ (List.nodup_finRange _)
  have mem : p ∈ chosen F a ↔ selected a (canonical F a) p := by
    rw [h.support p, chosen, List.mem_map]
    exact ⟨fun ⟨i, _, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨i, List.mem_finRange i, hi⟩⟩
  rw [tally_mark p _ nd]
  by_cases hp : p ∈ chosen F a
  · rw [ite_eq_left hp]
    have ht := mem.mp hp
    cases p with
    | varPath x v => simp only [pick, mark, ite_eq_left (show a x = v from ht)]
    | clausePath j i => simp only [pick, mark, ite_eq_left (show canonical F a j = i from ht)]
    | padding _ => rfl
  · rw [ite_eq_right hp]
    have ht : ¬ selected a (canonical F a) p := fun e => hp (mem.mpr e)
    cases p with
    | varPath x v => simp only [pick, mark, ite_eq_right (show a x ≠ v from ht)]
    | clausePath j i => simp only [pick, mark, ite_eq_right (show canonical F a j ≠ i from ht)]
    | padding _ => exact False.elim (ht True.intro)

/-- The number of endpoints of b selected by a and its canonical clause choices for F. -/
def contribution (F : Formula q r) (a : Assignment q) (b : Ban q r) : Nat :=
  pick a (canonical F a) (paths F b).1 + pick a (canonical F a) (paths F b).2

theorem occurrences_by_row (F : Formula q r) (a : Assignment q) (hs : Satisfies F a) :
    occurrences F a = tally (contribution F a) (bans q r) := by
  have he : degree F = fun p => tally (ends F p) (bans q r) := funext (degree_tally F)
  rw [occurrences, he, tally_swap (ends F)]
  have row : (fun b => tally (fun p => ends F p b) (chosen F a)) = contribution F a := by
    funext b
    unfold ends contribution
    rw [tally_add (mark (paths F b).1) (mark (paths F b).2),
      count_chosen F a hs, count_chosen F a hs]
  rw [row]

/-! ## The nine records of a clause -/

/-- The natural number one for true and zero for false. -/
def bit (b : Bool) : Nat := if b then 1 else 0

/-- The Boolean truth value of the literal at position i in clause c under assignment a. -/
def truth (a : Assignment q) (c : Clause q) (i : Pos) : Bool := decide (TrueAt a c i)

theorem mark_true (x y : Bool) : mark x y = bit (decide (x = y)) := by
  cases x <;> cases y <;> rfl

theorem mark_false (x y : Bool) : mark x (!y) = bit (!(decide (x = y))) := by
  cases x <;> cases y <;> rfl

/-- Position zero if x is true, else one if y is true, else two. -/
def first (x y : Bool) : Pos := if x then 0 else if y then 1 else 2

theorem first_eq (a : Assignment q) (c : Clause q) :
    firstTrue a c = first (truth a c 0) (truth a c 1) := by
  simp only [firstTrue, first, truth, decide_eq_true_eq]

/-- Three pairs within the clause, three false-literal tests and the
    three earlier-true tests. In the last group x occurs twice. -/
def rowCost (p : Pos) (x y z : Bool) : Nat :=
  ((mark p 0 + mark p 1) + ((mark p 0 + mark p 2) + ((mark p 1 + mark p 2) + 0))) +
    (((mark p 0 + bit (!x)) + ((mark p 1 + bit (!y)) + ((mark p 2 + bit (!z)) + 0))) +
      ((mark p 1 + bit x) + ((mark p 2 + bit x) + ((mark p 2 + bit y) + 0))))

theorem clause_rows (F : Formula q r) (a : Assignment q) (j : Fin r) :
    tally (contribution F a) (clauseBans q j) =
      rowCost (canonical F a j) (truth a (F j) 0) (truth a (F j) 1) (truth a (F j) 2) := by
  have three : List.finRange 3 = ([0, 1, 2] : List Pos) := by decide
  simp only [clauseBans, crossBans, tally_append, increasing, three, List.map_cons,
    List.map_nil, tally_cons, contribution, paths, pick, mark_false]
  simp only [mark_true] <;> rfl

/-- Each of the two groups (x or y) and z contributes one extra incidence
    when false. The all-false row is a numerical identity only. -/
def cost (x y z : Bool) : Nat := 6 + bit (!(x || y)) + bit (!z)

theorem rowCost_eq (x y z : Bool) : rowCost (first x y) x y z = cost x y z := by
  cases x <;> cases y <;> cases z <;> rfl

theorem cost_table :
    cost false false false = 8 ∧ cost false false true = 7 ∧
    cost false true false = 7 ∧ cost false true true = 6 ∧
    cost true false false = 7 ∧ cost true false true = 6 ∧
    cost true true false = 7 ∧ cost true true true = 6 := by decide

/-- Six plus one if the first two literals are both false and one if the last is false. -/
def clauseCost (a : Assignment q) (c : Clause q) : Nat :=
  cost (truth a c 0) (truth a c 1) (truth a c 2)

theorem clause_contribution (F : Formula q r) (a : Assignment q) (j : Fin r) :
    tally (contribution F a) (clauseBans q j) = clauseCost a (F j) := by
  rw [clause_rows, canonical, first_eq, rowCost_eq] <;> rfl

theorem variable_contribution (F : Formula q r) (a : Assignment q) (x : Fin q) :
    contribution F a (.varBoth x) = 1 := by
  change mark (a x) false + mark (a x) true = 1
  cases a x <;> rfl

theorem occurrences_local (F : Formula q r) (a : Assignment q) (hs : Satisfies F a) :
    occurrences F a = q + tally (fun j => clauseCost a (F j)) (List.finRange r) := by
  rw [occurrences_by_row F a hs, bans, tally_append, tally_map, tally_flatMap]
  have hv : (fun x => contribution F a (.varBoth x)) = (fun _ : Fin q => 1) :=
    funext (variable_contribution F a)
  have hc : (fun j => tally (contribution F a) (clauseBans q j)) =
      (fun j => clauseCost a (F j)) := funext (clause_contribution F a)
  rw [hv, hc, tally_const, Nat.one_mul, List.length_finRange]

theorem length_local (F : Formula q r) (a : Assignment q) (hs : Satisfies F a) :
    SunReduction.sunLength F a =
      3 * q + r + 3 + 2 * ((List.finRange r).map (fun j => clauseCost a (F j))).sum := by
  rw [length_occurrences, occurrences_local F a hs]
  unfold tally
  omega

/-! ## A two-edge deficit for exactly the short clauses -/

/-- One if the last literal and at least one earlier literal are true, zero otherwise. -/
def correction (a : Assignment q) (c : Clause q) : Nat :=
  bit ((truth a c 0 || truth a c 1) && truth a c 2)

/-- The number of clause positions in F with correction one under assignment a. -/
def correctionCount (F : Formula q r) (a : Assignment q) : Nat :=
  tally (fun j => correction a (F j)) (List.finRange r)

theorem correction_iff (a : Assignment q) (c : Clause q) :
    correction a c = 1 ↔ (TrueAt a c 0 ∨ TrueAt a c 1) ∧ TrueAt a c 2 := by
  have hb : ∀ x y z : Bool, bit ((x || y) && z) = 1 ↔
      (x = true ∨ y = true) ∧ z = true := by decide
  rw [correction, hb]
  simp only [truth, decide_eq_true_eq]

theorem clause_balance (a : Assignment q) (c : Clause q) (h : ∃ i, TrueAt a c i) :
    clauseCost a c + correction a c = 7 := by
  have table : ∀ x y z : Bool, x = true ∨ y = true ∨ z = true →
      cost x y z + bit ((x || y) && z) = 7 := by decide
  apply table (truth a c 0) (truth a c 1) (truth a c 2)
  simp only [truth, decide_eq_true_eq]
  obtain ⟨i, hi⟩ := h
  rcases (by decide : ∀ p : Pos, p = 0 ∨ p = 1 ∨ p = 2) i with rfl | rfl | rfl
  · exact Or.inl hi
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr hi)

theorem correction_bound (F : Formula q r) (a : Assignment q) :
    correctionCount F a ≤ r := by
  have aux : ∀ js : List (Fin r), tally (fun j => correction a (F j)) js ≤ js.length := by
    intro js
    induction js with
    | nil => exact Nat.le_refl 0
    | cons j js ih =>
      have small : correction a (F j) ≤ 1 := by
        unfold correction bit
        split <;> decide
      rw [tally_cons, List.length_cons]
      omega
  have h := aux (List.finRange r)
  rw [List.length_finRange] at h
  exact h

/-- This is a length identity on the original graph. It does not assume
    that a graph implementing the extra two edges has been constructed. -/
theorem corrected_length (F : Formula q r) (a : Assignment q) (hs : Satisfies F a) :
    SunReduction.sunLength F a + 2 * correctionCount F a = 3 * q + 15 * r + 3 := by
  have eq : (fun j => clauseCost a (F j) + correction a (F j)) =
      (fun _ : Fin r => 7) := funext fun j => clause_balance a (F j) (hs j)
  have h := tally_add (fun j => clauseCost a (F j)) (fun j => correction a (F j))
    (List.finRange r)
  rw [eq, tally_const, List.length_finRange] at h
  rw [length_occurrences, occurrences_local F a hs, correctionCount]
  omega

theorem length_bounds (F : Formula q r) (a : Assignment q) (hs : Satisfies F a) :
    3 * q + 13 * r + 3 ≤ SunReduction.sunLength F a ∧
      SunReduction.sunLength F a ≤ 3 * q + 15 * r + 3 := by
  have he := corrected_length F a hs
  have hb := correction_bound F a
  omega

theorem equal_length_iff (F : Formula q r) (a b : Assignment q)
    (ha : Satisfies F a) (hb : Satisfies F b) :
    SunReduction.sunLength F a = SunReduction.sunLength F b ↔
      correctionCount F a = correctionCount F b := by
  have ea := corrected_length F a ha
  have eb := corrected_length F b hb
  omega

/-! ## A fixed supplement on branches, independent of the assignment

For each clause assign one extra slot to its first two branches and one
to the variable branch making its last literal true. Different clauses
may assign slots to the same variable branch. Each slot adds two edges.
Only the numerical widths are changed here.
-/

/-- A slot for p if it is branch 0 or 1 of row j or the branch making literal 2 of j true. -/
def extraAt (F : Formula q r) (p : Branch q r) (j : Fin r) : Nat :=
  mark (.clausePath j 0) p +
    (mark (.clausePath j 1) p + mark (.varPath (F j 2).idx (F j 2).value) p)

/-- The total number of extra slots assigned to branch p over all clause positions of F. -/
def extra (F : Formula q r) (p : Branch q r) : Nat :=
  tally (extraAt F p) (List.finRange r)

/-- The original path length for branch p plus two for each extra slot assigned to p. -/
def equalWidth (F : Formula q r) (p : Branch q r) : Nat :=
  pathLength F p + 2 * extra F p

theorem fixed_balance (x y z : Bool) :
    cost x y z + (mark (first x y) 0 + (mark (first x y) 1 + bit z)) = 8 := by
  cases x <;> cases y <;> cases z <;> rfl

theorem extra_balance (F : Formula q r) (a : Assignment q) (hs : Satisfies F a)
    (j : Fin r) : clauseCost a (F j) +
      tally (fun p => extraAt F p j) (chosen F a) = 8 := by
  unfold extraAt
  rw [tally_add (mark (Branch.clausePath (q := q) j 0))
      (fun p => mark (.clausePath j 1) p + mark (.varPath (F j 2).idx (F j 2).value) p),
    tally_add (mark (Branch.clausePath (q := q) j 1))
      (mark (.varPath (F j 2).idx (F j 2).value)),
    count_chosen F a hs, count_chosen F a hs, count_chosen F a hs]
  simp only [pick, mark_true, canonical, first_eq]
  exact fixed_balance (truth a (F j) 0) (truth a (F j) 1) (truth a (F j) 2)

theorem extra_total (F : Formula q r) (a : Assignment q) (hs : Satisfies F a) :
    occurrences F a + tally (extra F) (chosen F a) = q + 8 * r := by
  have h := tally_add (fun j => clauseCost a (F j))
    (fun j => tally (fun p => extraAt F p j) (chosen F a)) (List.finRange r)
  have eq : (fun j => clauseCost a (F j) +
      tally (fun p => extraAt F p j) (chosen F a)) = (fun _ : Fin r => 8) :=
    funext (extra_balance F a hs)
  rw [eq, tally_const, List.length_finRange, ← tally_swap (extraAt F)] at h
  rw [occurrences_local F a hs]
  unfold extra
  omega

theorem equalized_length (F : Formula q r) (a : Assignment q) (hs : Satisfies F a) :
    total (fun i => equalWidth F (modelOrder F a i)) = 3 * q + 17 * r + 3 := by
  have aux : ∀ xs : List (Branch q r), tally (equalWidth F) xs =
      xs.length + 2 * (tally (degree F) xs + tally (extra F) xs) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [tally_cons, ih, List.length_cons, tally_cons, tally_cons, equalWidth, pathLength]
      omega
  have bound := aux (chosen F a)
  have h := extra_total F a hs
  unfold occurrences at h
  have size : (chosen F a).length = q + r + 3 := by
    rw [chosen, List.length_map, List.length_finRange]
  rw [size, h] at bound
  rw [total_eq_tally, ← tally_map (equalWidth F) (modelOrder F a)]
  change tally (equalWidth F) (chosen F a) = _
  omega

end SunLength
end
