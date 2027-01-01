/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.InducedSunEncodings.SunReduction

/-!
# From width-at-most-three lists to the fixed three-position reduction

The variable domain is declared independently of the occurrences. An empty
conjunction has every assignment. An empty disjunction has no satisfying
assignment, even for a domain with no variables. No distinctness or sign
restriction is imposed on a clause or on the list of clauses.
-/

@[expose] public section
namespace SunPadding
open SunFormula

/-- A list of literal occurrences over q variables, possibly empty and allowing repetitions. -/
abbrev RawClause (q : Nat) := List (Literal q)
/-- A conjunction represented by a list of clauses over q declared variables. -/
abbrev CNF (q : Nat) := List (RawClause q)

variable {q : Nat}

/-- Every clause in D has at most three literal occurrences. -/
def Narrow (D : CNF q) : Prop := ∀ C ∈ D, C.length ≤ 3

/-- The assignment gives the variable of the literal its required Boolean value. -/
def TrueLit (a : Assignment q) (l : Literal q) : Prop := a l.idx = l.value

/-- At least one literal occurrence in C is true under a. -/
def HoldsClause (a : Assignment q) (C : RawClause q) : Prop :=
  ∃ l ∈ C, TrueLit a l

/-- The assignment a satisfies every clause of D. -/
def Holds (D : CNF q) (a : Assignment q) : Prop :=
  ∀ C ∈ D, HoldsClause a C

theorem holds_cons (a : Assignment q) (l : Literal q) (C : RawClause q) :
    HoldsClause a (l :: C) ↔ TrueLit a l ∨ HoldsClause a C := by
  constructor
  · rintro ⟨x, hx, h⟩
    rcases List.mem_cons.mp hx with rfl | ht
    · exact .inl h
    · exact .inr ⟨x, ht, h⟩
  · rintro (h | ⟨x, hx, h⟩)
    · exact ⟨l, List.mem_cons.mpr (.inl rfl), h⟩
    · exact ⟨x, List.mem_cons.mpr (.inr hx), h⟩

theorem holds_single (a : Assignment q) (x : Literal q) :
    HoldsClause a [x] ↔ TrueLit a x := by
  simp [HoldsClause]

theorem repeated_literal (a : Assignment q) (x : Literal q) :
    HoldsClause a [x, x] ↔ TrueLit a x := by
  rw [holds_cons, holds_single]
  simp

theorem opposite_literals (a : Assignment q) (j : Fin q) (v : Bool) :
    HoldsClause a [⟨j, v⟩, ⟨j, !v⟩] := by
  rw [holds_cons, holds_single]
  change a j = v ∨ a j = (!v)
  exact (by decide : ∀ b c : Bool, b = c ∨ b = (!c)) (a j) v

theorem empty_clause_false (a : Assignment q) : ¬ HoldsClause a [] := by
  simp [HoldsClause]

theorem empty_conjunction (a : Assignment q) : Holds [] a := by
  simp [Holds]

theorem narrow_empty (q : Nat) : Narrow ([] : CNF q) := by
  simp [Narrow]

theorem narrow_zero (D : CNF 0) : Narrow D := by
  intro C _
  cases C with
  | nil => exact Nat.zero_le _
  | cons x xs => exact Fin.elim0 x.idx

theorem unsat_of_empty {D : CNF q} (bad : [] ∈ D) (a : Assignment q) : ¬ Holds D a :=
  fun h => empty_clause_false a (h [] bad)

/-- The literal at position i of the ordered triple x, y, z. -/
def triple (x y z : Literal q) (i : Pos) : Literal q :=
  if i.val = 0 then x else if i.val = 1 then y else z

theorem triple_iff (a : Assignment q) (x y z : Literal q) :
    (∃ i, TrueAt a (triple x y z) i) ↔ TrueLit a x ∨ TrueLit a y ∨ TrueLit a z := by
  constructor
  · rintro ⟨i, hi⟩
    have casesI := (by decide : ∀ k : Pos, k = 0 ∨ k = 1 ∨ k = 2) i
    rcases casesI with rfl | rfl | rfl
    · exact .inl hi
    · exact .inr (.inl hi)
    · exact .inr (.inr hi)
  · rintro (hx | hy | hz)
    · exact ⟨0, hx⟩
    · exact ⟨1, hy⟩
    · exact ⟨2, hz⟩

/-- Repeat only the last occurrence. A width-three clause keeps its order. -/
def pad : (C : RawClause q) → C ≠ [] → C.length ≤ 3 → Clause q
  | [], ne, _ => False.elim (ne rfl)
  | [x], _, _ => triple x x x
  | [x, y], _, _ => triple x y y
  | [x, y, z], _, _ => triple x y z
  | _ :: _ :: _ :: _ :: _, _, width =>
    False.elim (by simp only [List.length_cons] at width; omega)

theorem pad_iff (a : Assignment q) (C : RawClause q) (ne : C ≠ []) (hw : C.length ≤ 3) :
    (∃ i, TrueAt a (pad C ne hw) i) ↔ HoldsClause a C := by
  cases C with
  | nil => exact False.elim (ne rfl)
  | cons x xs =>
    cases xs with
    | nil =>
      change (∃ i, TrueAt a (triple x x x) i) ↔ HoldsClause a [x]
      rw [triple_iff, holds_single]
      simp
    | cons y ys =>
      cases ys with
      | nil =>
        change (∃ i, TrueAt a (triple x y y) i) ↔ HoldsClause a [x, y]
        rw [triple_iff, holds_cons, holds_single]
        simp
      | cons z zs =>
        cases zs with
        | nil =>
          change (∃ i, TrueAt a (triple x y z) i) ↔ HoldsClause a [x, y, z]
          rw [triple_iff, holds_cons, holds_cons, holds_single]
        | cons w ws =>
          simp only [List.length_cons] at hw
          omega

/-! ## The ordinary branch preserves all variables and clause indices -/

/-- The clause at the zero-based list index j in D. -/
def clauseAt (D : CNF q) (j : Fin D.length) : RawClause q := D[j.val]'j.isLt

theorem clause_mem (D : CNF q) (j : Fin D.length) : clauseAt D j ∈ D :=
  List.getElem_mem (l := D) j.isLt

theorem nonempty_at (D : CNF q) (clean : [] ∉ D) (j : Fin D.length) :
    clauseAt D j ≠ [] :=
  fun h => clean (h ▸ clause_mem D j)

/-- The ordered triples obtained by repeating the last literal of each short clause. -/
def padded (D : CNF q) (hw : Narrow D) (clean : [] ∉ D) : Formula q D.length :=
  fun j => pad (clauseAt D j) (nonempty_at D clean j) (hw _ (clause_mem D j))

theorem padded_iff (D : CNF q) (hw : Narrow D) (clean : [] ∉ D) (a : Assignment q) :
    Satisfies (padded D hw clean) a ↔ Holds D a := by
  have atIndex : ∀ j : Fin D.length,
      (∃ i, TrueAt a (padded D hw clean j) i) ↔ HoldsClause a (clauseAt D j) :=
    fun j => pad_iff a _ (nonempty_at D clean j) (hw _ (clause_mem D j))
  constructor
  · intro h C hc
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    exact (atIndex ⟨j, hj⟩).mp (h ⟨j, hj⟩)
  · intro h j
    exact (atIndex j).mpr (h _ (clause_mem D j))

/-- No equality test on literal records is needed to detect empty clauses. -/
def hasEmpty : CNF q → Bool
  | [] => false
  | [] :: _ => true
  | (_ :: _) :: D => hasEmpty D

theorem hasEmpty_iff (D : CNF q) : hasEmpty D = true ↔ [] ∈ D := by
  induction D with
  | nil => simp [hasEmpty]
  | cons C D ih =>
    cases C with
    | nil => simp [hasEmpty]
    | cons x xs => simp [hasEmpty, ih]

/-! ## An empty clause is replaced by a contradiction on a fresh variable -/

/-- Two clauses requiring the fresh variable at index q to be false and true respectively. -/
def impossible (q : Nat) : Formula (q + 1) 2 :=
  fun j _ => ⟨⟨q, by omega⟩, if j.val = 0 then false else true⟩

theorem impossible_false (q : Nat) (a : Assignment (q + 1)) :
    ¬ Satisfies (impossible q) a := by
  intro h
  obtain ⟨i, hi⟩ := h 0
  obtain ⟨j, hj⟩ := h 1
  let fresh : Fin (q + 1) := ⟨q, by omega⟩
  change a fresh = false at hi
  change a fresh = true at hj
  exact (by decide : false ≠ true) (hi.symm.trans hj)

/-- The assignment on the first q variables obtained by dropping the final bit. -/
def restrict (a : Assignment (q + 1)) : Assignment q :=
  fun i => a ⟨i.val, by omega⟩

/-- A formula of ordered triples with its dimensions and assignment maps in both directions. -/
structure Output (q : Nat) where
  /-- The number of variables in the output formula. -/
  vars : Nat
  /-- The number of clauses in the output formula. -/
  rows : Nat
  /-- The output formula with three literal positions in every clause. -/
  formula : Formula vars rows
  /-- A map from assignments of the q input variables to assignments of the output variables. -/
  forward : Assignment q → Assignment vars
  /-- A map from assignments of the output variables to assignments of the q input variables. -/
  backward : Assignment vars → Assignment q

/-- Pad to triples, replacing the whole formula by a contradiction if any clause is empty. -/
def normalize (D : CNF q) (hw : Narrow D) : Output q :=
  if bad : hasEmpty D = true then
    ⟨q + 1, 2, impossible q, SunReduction.appendBit false, restrict⟩
  else
    ⟨q, D.length, padded D hw (fun h => bad ((hasEmpty_iff D).mpr h)), id, id⟩

theorem dimensions (D : CNF q) (hw : Narrow D) :
    let R := normalize D hw
    ([] ∈ D → R.vars = q + 1 ∧ R.rows = 2) ∧
    ([] ∉ D → R.vars = q ∧ R.rows = D.length) := by
  dsimp only [normalize]
  split
  · rename_i bad
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => False.elim (h ((hasEmpty_iff D).mp bad))⟩
  · rename_i clean
    exact ⟨fun h => False.elim (clean ((hasEmpty_iff D).mpr h)), fun _ => ⟨rfl, rfl⟩⟩

theorem normalize_bijection (D : CNF q) (hw : Narrow D) :
    let R := normalize D hw
    SunHost.InverseOn (Holds D) (Satisfies R.formula) R.forward R.backward := by
  let correct (R : Output q) := SunHost.InverseOn (Holds D) (Satisfies R.formula) R.forward R.backward
  change correct (normalize D hw)
  unfold normalize
  split
  · rename_i bad
    unfold correct
    constructor
    · intro a h
      exact False.elim (unsat_of_empty ((hasEmpty_iff D).mp bad) a h)
    · intro a h
      exact False.elim (impossible_false q a h)
  · rename_i good
    unfold correct
    have clean : [] ∉ D := fun h => good ((hasEmpty_iff D).mpr h)
    constructor
    · exact fun a h => ⟨(padded_iff D hw clean a).mpr h, rfl⟩
    · exact fun a h => ⟨(padded_iff D hw clean a).mp h, rfl⟩

/-! ## A checked entry point for raw lists -/

/-- The Boolean test that every clause in D has length at most three. -/
def fits (D : CNF q) : Bool := D.all (fun C => decide (C.length ≤ 3))

theorem fits_iff (D : CNF q) : fits D = true ↔ Narrow D := by
  simp only [fits, List.all_eq_true, decide_eq_true_eq, Narrow]

/-- Return the normalized output unless some clause is wider than three, then return none. -/
def prepare (D : CNF q) : Option (Output q) :=
  if h : fits D = true then some (normalize D ((fits_iff D).mp h)) else none

theorem prepare_ok (D : CNF q) (hw : Narrow D) :
    prepare D = some (normalize D hw) := by
  unfold prepare
  rw [dite_eq_left ((fits_iff D).mpr hw)]

theorem prepare_reject (D : CNF q) (hw : ¬ Narrow D) : prepare D = none := by
  unfold prepare
  rw [dite_eq_right (fun h => hw ((fits_iff D).mp h))]

theorem prepared_bijection (D : CNF q) {R : Output q} (h : prepare D = some R) :
    SunHost.InverseOn (Holds D) (Satisfies R.formula) R.forward R.backward := by
  by_cases hw : Narrow D
  · rw [prepare_ok D hw] at h
    have eq := Option.some.inj h
    subst R
    exact normalize_bijection D hw
  · rw [prepare_reject D hw] at h
    cases h

/-! ## Composition with the graph reduction -/

theorem compose {X Y Z : Type} {P : X → Prop} {Q : Y → Prop} {R : Z → Prop}
    {f : X → Y} {g : Y → X} {f' : Y → Z} {g' : Z → Y}
    (h : SunHost.InverseOn P Q f g) (k : SunHost.InverseOn Q R f' g') :
    SunHost.InverseOn P R (fun x => f' (f x)) (fun z => g (g' z)) := by
  constructor
  · intro x hx
    obtain ⟨hy, back⟩ := h.forward x hx
    obtain ⟨hz, ret⟩ := k.forward (f x) hy
    exact ⟨hz, (congrArg g ret).trans back⟩
  · intro z hz
    obtain ⟨hy, back⟩ := k.backward z hz
    obtain ⟨hx, ret⟩ := h.backward (g' z) hy
    exact ⟨hx, (congrArg f' ret).trans back⟩

theorem sun_bijection (D : CNF q) (hw : Narrow D) :
    let R := normalize D hw
    SunHost.InverseOn (Holds D) (SunReduction.IsSun R.formula)
      (fun a => SunReduction.encode R.formula (R.forward a))
      (fun S => R.backward (SunReduction.decode R.formula S)) :=
  compose (normalize_bijection D hw) (SunReduction.bijection (normalize D hw).formula)

theorem formula_count_iff (D : CNF q) (hw : Narrow D) (n : Nat) :
    SunHost.HasCount (Holds D) n ↔ SunHost.HasCount (Satisfies (normalize D hw).formula) n :=
  (normalize_bijection D hw).count_iff n

theorem sun_count_iff (D : CNF q) (hw : Narrow D) (n : Nat) :
    SunHost.HasCount (Holds D) n ↔
      SunHost.HasCount (SunReduction.IsSun (normalize D hw).formula) n :=
  (sun_bijection D hw).count_iff n

theorem prepared_count_iff (D : CNF q) {R : Output q} (h : prepare D = some R) (n : Nat) :
    SunHost.HasCount (Holds D) n ↔ SunHost.HasCount (SunReduction.IsSun R.formula) n :=
  ((prepared_bijection D h).count_iff n).trans (SunReduction.count_iff R.formula n)

theorem output_bound (D : CNF q) (hw : Narrow D) :
    SunReduction.nodeBound (normalize D hw).vars (normalize D hw).rows ≤
      11 * q + 76 * D.length + 169 := by
  have dim := dimensions D hw
  unfold SunReduction.nodeBound
  by_cases h : [] ∈ D
  · obtain ⟨v, c⟩ := dim.1 h
    rw [v, c]
    omega
  · obtain ⟨v, c⟩ := dim.2 h
    rw [v, c]
    omega

theorem reduction (D : CNF q) (hw : Narrow D) :
    let F := (normalize D hw).formula
    SunWeak.WeaklyChordal (SunReduction.adj F) ∧
    (∃ m, m ≤ 11 * q + 76 * D.length + 169 ∧
      SunHost.HasCount (fun _ : SunReduction.Node F => True) m) ∧
    (∃ n, n ≤ 2 ^ q ∧ SunHost.HasCount (Holds D) n ∧
      SunHost.HasCount (Satisfies F) n ∧ SunHost.HasCount (SunReduction.IsSun F) n) := by
  let F := (normalize D hw).formula
  obtain ⟨m, hm, countV⟩ := SunReduction.finite_host F
  obtain ⟨n, hn, countA⟩ := SunReduction.count_of_cover (Holds D)
    (SunReduction.assignments q) (fun a _ => SunReduction.assignment_mem q a)
  rw [SunReduction.assignments_length] at hn
  exact ⟨SunReduction.weakly_chordal F, ⟨m, Nat.le_trans hm (output_bound D hw), countV⟩,
    ⟨n, hn, countA, (formula_count_iff D hw n).mp countA, (sun_count_iff D hw n).mp countA⟩⟩

/-! ## Exact boundary counts -/

theorem restrict_append (v : Bool) (a : Assignment q) :
    restrict (SunReduction.appendBit v a) = a := by
  funext i
  unfold restrict SunReduction.appendBit
  rw [dite_eq_left i.isLt]

theorem append_injective (v : Bool) (a b : Assignment q)
    (he : SunReduction.appendBit v a = SunReduction.appendBit v b) : a = b :=
  (restrict_append v a).symm.trans ((congrArg restrict he).trans (restrict_append v b))

theorem assignment_nodup (q : Nat) : (SunReduction.assignments q).Nodup := by
  induction q with
  | zero => simp [SunReduction.assignments]
  | succ q ih =>
    rw [SunReduction.assignments]
    refine List.nodup_append.mpr
      ⟨SunTraverse.map_nodup (SunReduction.appendBit (q := q) false)
          (append_injective false) _ ih,
       SunTraverse.map_nodup (SunReduction.appendBit (q := q) true)
          (append_injective true) _ ih, ?_⟩
    intro x hx y hy eq
    obtain ⟨a, _, ea⟩ := List.mem_map.mp hx
    obtain ⟨b, _, eb⟩ := List.mem_map.mp hy
    have diff := congrFun (ea.trans (eq.trans eb.symm)) (⟨q, by omega⟩ : Fin (q + 1))
    simp [SunReduction.appendBit] at diff

theorem empty_formula_count (q : Nat) :
    SunHost.HasCount (Holds ([] : CNF q)) (2 ^ q) := by
  rw [← SunReduction.assignments_length q]
  let L := SunReduction.assignments q
  let f : Fin L.length → Assignment q := fun i => L[i.val]'i.isLt
  refine ⟨f, ?_, ?_⟩
  · intro i j eq
    exact Fin.ext (List.nodup_iff_eq_of_getElem_eq.mp (assignment_nodup q)
      i.val j.val i.isLt j.isLt eq)
  · intro a
    constructor
    · intro _
      obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp (SunReduction.assignment_mem q a)
      exact ⟨⟨i, hi⟩, eq⟩
    · exact fun _ => empty_conjunction a

theorem empty_clause_count (D : CNF q) (bad : [] ∈ D) : SunHost.HasCount (Holds D) 0 := by
  refine ⟨fun i => Fin.elim0 i, ?_, ?_⟩
  · intro i
    exact Fin.elim0 i
  · intro a
    constructor
    · intro h
      exact False.elim (unsat_of_empty bad a h)
    · rintro ⟨i, _⟩
      exact Fin.elim0 i

theorem empty_formula_suns (q : Nat) (hw : Narrow ([] : CNF q)) :
    SunHost.HasCount (SunReduction.IsSun (normalize ([] : CNF q) hw).formula) (2 ^ q) :=
  (sun_count_iff _ hw _).mp (empty_formula_count q)

theorem empty_clause_suns (D : CNF q) (hw : Narrow D) (bad : [] ∈ D) :
    SunHost.HasCount (SunReduction.IsSun (normalize D hw).formula) 0 :=
  (sun_count_iff D hw 0).mp (empty_clause_count D bad)

theorem zero_variables (D : CNF 0) :
    (D = [] ∧ SunHost.HasCount (Holds D) 1) ∨
    ([] ∈ D ∧ SunHost.HasCount (Holds D) 0) := by
  cases D with
  | nil => exact .inl ⟨rfl, empty_formula_count 0⟩
  | cons C D =>
    cases C with
    | nil =>
      have bad : [] ∈ (([] : RawClause 0) :: D) := List.mem_cons.mpr (.inl rfl)
      exact .inr ⟨bad, empty_clause_count _ bad⟩
    | cons x xs => exact Fin.elim0 x.idx

theorem zero_variable_suns (D : CNF 0) :
    SunHost.HasCount (SunReduction.IsSun (normalize D (narrow_zero D)).formula)
      (if D.isEmpty then 1 else 0) := by
  apply (sun_count_iff D (narrow_zero D) _).mp
  cases D with
  | nil => exact empty_formula_count 0
  | cons C D =>
    cases C with
    | nil => exact empty_clause_count _ (List.mem_cons.mpr (.inl rfl))
    | cons x xs => exact Fin.elim0 x.idx

end SunPadding
end
