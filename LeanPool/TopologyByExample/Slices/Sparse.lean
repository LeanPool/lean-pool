/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Slices.Basic
public import Mathlib.Data.Fintype.Pi

/-!
# Sparse certificates for candidate rows

A decision tree covers all assignments by splitting on coordinates. A leaf either
refutes one of the supplied clauses or identifies a supplied candidate row on selected coordinates.
Checking a tree visits its nodes, not the list of all assignments. This only
certifies an upper bound on possible projected rows; candidates still need witnesses or
further refutations before a classification is complete.

`Certificate.check` carries the partial assignment as a list of literals.
`Certificate.checkMask` carries it as two natural-number bit masks, the coordinates fixed true
and those fixed false; the kernel evaluates bit operations on numerals directly, so large
certificates check far faster under `decide +kernel`. Both have soundness theorems with the
same conclusion (`Certificate.covers`, `Certificate.coversMask`).

This file was written by Codex (OpenAI's AI model) and Claude (Anthropic's AI model) working
under the direction of David R. MacIver, who reviews it and is responsible for it.
-/
@[expose] public section
namespace TopologyByExample.Slices.Sparse

/-- A property coordinate together with its required truth value. -/
abbrev Literal (n : ℕ) := Fin n × Bool

/-- A row extends all literals in a partial assignment. -/
def Agrees {n : ℕ} (cube : List (Literal n)) (r : Row n) : Prop :=
  ∀ l ∈ cube, r l.1 = l.2

/-- A disjunctive clause is satisfied if at least one of its literals holds. -/
def Satisfies {n : ℕ} (clause : List (Literal n)) (r : Row n) : Prop :=
  ∃ l ∈ clause, r l.1 = l.2

namespace Satisfies
variable {n : ℕ} {P : Fin n → Prop} {i : Fin n} {rest : List (Literal n)}

/-! The following lemmas turn a disjunction of propositions into the satisfaction of the clause
recording it, for the row of truth values of the propositions. -/

/-- A proof of `P i` satisfies the one-literal clause asserting coordinate `i`. -/
theorem singleton_true (h : P i) :
    Satisfies [(i, true)] fun j ↦ @decide (P j) (Classical.propDecidable _) :=
  ⟨(i, true), List.mem_singleton_self _, @decide_eq_true _ (Classical.propDecidable _) h⟩

/-- A proof of `¬P i` satisfies the one-literal clause denying coordinate `i`. -/
theorem singleton_false (h : ¬P i) :
    Satisfies [(i, false)] fun j ↦ @decide (P j) (Classical.propDecidable _) :=
  ⟨(i, false), List.mem_singleton_self _, @decide_eq_false _ (Classical.propDecidable _) h⟩

/-- If `P i` holds or the rest of the clause is satisfied, then so is the clause with the literal
asserting coordinate `i` prepended. -/
theorem cons_true (h : P i ∨ Satisfies rest fun j ↦ @decide (P j) (Classical.propDecidable _)) :
    Satisfies ((i, true) :: rest) fun j ↦ @decide (P j) (Classical.propDecidable _) := by
  rcases h with h | ⟨l, hl, he⟩
  · exact ⟨(i, true), List.mem_cons_self .., @decide_eq_true _ (Classical.propDecidable _) h⟩
  · exact ⟨l, List.mem_cons_of_mem _ hl, he⟩

/-- If `¬P i` holds or the rest of the clause is satisfied, then so is the clause with the literal
denying coordinate `i` prepended. -/
theorem cons_false
    (h : ¬P i ∨ Satisfies rest fun j ↦ @decide (P j) (Classical.propDecidable _)) :
    Satisfies ((i, false) :: rest) fun j ↦ @decide (P j) (Classical.propDecidable _) := by
  rcases h with h | ⟨l, hl, he⟩
  · exact ⟨(i, false), List.mem_cons_self .., @decide_eq_false _ (Classical.propDecidable _) h⟩
  · exact ⟨l, List.mem_cons_of_mem _ hl, he⟩

end Satisfies

/-- A finite decision tree referencing candidate rows and clauses by bounded indices. -/
inductive Certificate (n m k : ℕ) where
  /-- The current partial assignment forces a supplied candidate row. -/
  | accept (row : Fin m)
  /-- The current partial assignment falsifies a supplied clause. -/
  | reject (clause : Fin k)
  /-- Split into the false branch and the true branch at a coordinate. -/
  | split (coordinate : Fin n) (no yes : Certificate n m k)

namespace Certificate
variable {n m k p : ℕ}

/-- Check a certificate locally at every node, without enumerating all rows. -/
def check (projection : Fin p → Fin n) (rows : Fin m → Row p)
    (clauses : Fin k → List (Literal n))
    (cube : List (Literal n)) : Certificate n m k → Bool
  | .accept j => decide (∀ i, (projection i, rows j i) ∈ cube)
  | .reject j => decide (∀ l ∈ clauses j, (l.1, !l.2) ∈ cube)
  | .split i no yes => check projection rows clauses ((i, false) :: cube) no &&
      check projection rows clauses ((i, true) :: cube) yes

/-- A checked subtree covers every clause-satisfying extension of its partial assignment. -/
theorem check_sound (projection : Fin p → Fin n) (rows : Fin m → Row p)
    (clauses : Fin k → List (Literal n))
    (cert : Certificate n m k) :
    ∀ cube, check projection rows clauses cube cert = true →
      ∀ r, Agrees cube r → (∀ j, Satisfies (clauses j) r) →
        ∃ j, (fun i ↦ r (projection i)) = rows j := by
  induction cert with
  | accept j =>
    intro cube hc r hr _
    simp only [check, decide_eq_true_eq] at hc
    exact ⟨j, funext fun i ↦ hr (projection i, rows j i) (hc i)⟩
  | reject j =>
    intro cube hc r hr ht
    simp only [check, decide_eq_true_eq] at hc
    obtain ⟨⟨i, b⟩, hl, hb⟩ := ht j
    have hn := hr (i, !b) (hc (i, b) hl)
    have he : b = !b := hb.symm.trans hn
    cases b <;> simp at he
  | split i no yes ihno ihyes =>
    intro cube hc r hr ht
    simp only [check, Bool.and_eq_true] at hc
    cases hi : r i with
    | false =>
      apply ihno _ hc.1 r _ ht
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact hi
      · exact hr l hl
    | true =>
      apply ihyes _ hc.2 r _ ht
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact hi
      · exact hr l hl

/-- A certificate checked at the empty assignment covers every model of the clauses. -/
theorem covers (projection : Fin p → Fin n) (rows : Fin m → Row p)
    (clauses : Fin k → List (Literal n))
    (cert : Certificate n m k) (h : check projection rows clauses [] cert = true)
    (r : Row n) (hr : ∀ j, Satisfies (clauses j) r) :
    ∃ j, (fun i ↦ r (projection i)) = rows j :=
  check_sound projection rows clauses cert [] h r (by simp [Agrees]) hr

/-- `allBelow f k` checks `f` at every index below `k`. -/
def allBelow (f : Fin p → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => (if h : k < p then f ⟨k, h⟩ else true) && allBelow f k

/-- `allBelow f k` holds only if `f` holds at every index below `k`. -/
private theorem allBelow_sound (f : Fin p → Bool) :
    ∀ k, allBelow f k = true → ∀ i : Fin p, i.val < k → f i = true := by
  intro k
  induction k with
  | zero => intro _ i hi; omega
  | succ k ih =>
    intro hk i hi
    simp only [allBelow, Bool.and_eq_true] at hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · exact ih hk.2 i hi
    · subst hi
      simpa using hk.1

/-- A row agrees with a partial assignment held as two masks: the coordinates whose bits are set
in `pos` are true and those whose bits are set in `neg` are false. -/
def AgreesMask (pos neg : ℕ) (r : Row n) : Prop :=
  ∀ i : Fin n, (pos.testBit i = true → r i = true) ∧ (neg.testBit i = true → r i = false)

/-- Check a certificate with the partial assignment held as two masks, the coordinates fixed true
and those fixed false. Bit operations on literals are evaluated efficiently by the kernel, so this
checks much faster than `check` under `decide +kernel`. -/
def checkMask (projection : Fin p → Fin n) (rows : Fin m → Row p)
    (clauses : Fin k → List (Literal n)) (pos neg : ℕ) : Certificate n m k → Bool
  | .accept j => allBelow (fun i ↦ (bif rows j i then pos else neg).testBit (projection i)) p
  | .reject j => (clauses j).all fun l ↦ (bif l.2 then neg else pos).testBit l.1
  | .split i no yes => checkMask projection rows clauses pos (neg ||| 1 <<< i.val) no &&
      checkMask projection rows clauses (pos ||| 1 <<< i.val) neg yes

/-- Setting bit `i` of a mask sets exactly that bit. -/
private theorem testBit_or_one_shiftLeft (a i j : ℕ) :
    (a ||| 1 <<< i).testBit j = true ↔ a.testBit j = true ∨ i = j := by
  simp [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

/-- A mask-checked subtree covers every clause-satisfying extension of its partial assignment. -/
theorem checkMask_sound (projection : Fin p → Fin n) (rows : Fin m → Row p)
    (clauses : Fin k → List (Literal n))
    (cert : Certificate n m k) :
    ∀ pos neg, checkMask projection rows clauses pos neg cert = true →
      ∀ r, AgreesMask pos neg r → (∀ j, Satisfies (clauses j) r) →
        ∃ j, (fun i ↦ r (projection i)) = rows j := by
  induction cert with
  | accept j =>
    intro pos neg hc r hr _
    refine ⟨j, funext fun i ↦ ?_⟩
    have hi := allBelow_sound _ p hc i i.isLt
    cases hj : rows j i
    · simp only [hj, Bool.cond_false] at hi
      exact (hr (projection i)).2 hi
    · simp only [hj, Bool.cond_true] at hi
      exact (hr (projection i)).1 hi
  | reject j =>
    intro pos neg hc r hr ht
    obtain ⟨⟨i, b⟩, hl, hb⟩ := ht j
    have hi := List.all_eq_true.mp hc _ hl
    cases b
    · simp only [Bool.cond_false] at hi
      have := (hr i).1 hi
      simp_all
    · simp only [Bool.cond_true] at hi
      have := (hr i).2 hi
      simp_all
  | split i no yes ihno ihyes =>
    intro pos neg hc r hr ht
    simp only [checkMask, Bool.and_eq_true] at hc
    cases hi : r i with
    | false =>
      refine ihno _ _ hc.1 r (fun l ↦ ⟨(hr l).1, fun hl ↦ ?_⟩) ht
      rcases (testBit_or_one_shiftLeft _ _ _).mp hl with hl | hl
      · exact (hr l).2 hl
      · rw [← Fin.ext hl, hi]
    | true =>
      refine ihyes _ _ hc.2 r (fun l ↦ ⟨fun hl ↦ ?_, (hr l).2⟩) ht
      rcases (testBit_or_one_shiftLeft _ _ _).mp hl with hl | hl
      · exact (hr l).1 hl
      · rw [← Fin.ext hl, hi]

/-- A certificate mask-checked at the empty assignment covers every model of the clauses. -/
theorem coversMask (projection : Fin p → Fin n) (rows : Fin m → Row p)
    (clauses : Fin k → List (Literal n))
    (cert : Certificate n m k) (h : checkMask projection rows clauses 0 0 cert = true)
    (r : Row n) (hr : ∀ j, Satisfies (clauses j) r) :
    ∃ j, (fun i ↦ r (projection i)) = rows j :=
  checkMask_sound projection rows clauses cert 0 0 h r (fun _ ↦ by simp) hr

/-- Assemble a mask check of a split node from mask checks of its two branches. The branch masks
are given explicitly, so that numerals can be supplied for them. -/
theorem checkMask_split (projection : Fin p → Fin n) (rows : Fin m → Row p)
    (clauses : Fin k → List (Literal n)) (pos neg pos' neg' : ℕ) (i : Fin n)
    (no yes : Certificate n m k)
    (hmask : (pos ||| 1 <<< i.val == pos' && neg ||| 1 <<< i.val == neg') = true)
    (hn : checkMask projection rows clauses pos neg' no = true)
    (hy : checkMask projection rows clauses pos' neg yes = true) :
    checkMask projection rows clauses pos neg (.split i no yes) = true := by
  simp only [Bool.and_eq_true, beq_iff_eq] at hmask
  simp only [checkMask, hmask.1, hmask.2, hn, hy, Bool.and_self]

/-- A small certificate family used to exercise the checker on many coordinates. -/
private def positiveCertificate (indices : List (Fin n)) : Certificate n 1 n :=
  indices.foldr (fun i rest ↦ .split i (.reject i) rest) (.accept 0)

-- Only 57 tree nodes are needed for 28 positive unit clauses.
example : check (id : Fin 28 → Fin 28) (fun _ : Fin 1 ↦ fun _ ↦ true)
    (fun i ↦ [(i, true)]) [] (positiveCertificate (List.finRange 28)) = true := by
  decide +kernel

-- Hidden coordinates need not be assigned when the selected coordinate is fixed.
example : check (fun _ : Fin 1 ↦ (0 : Fin 3)) (fun _ : Fin 1 ↦ fun _ ↦ true)
    (fun _ : Fin 1 ↦ [((0 : Fin 3), true)]) []
    (.split 0 (.reject 0) (.accept 0)) = true := by decide

-- An incorrect rejection cannot pass, even with no candidates to choose from.
example : check (id : Fin 1 → Fin 1) (fun i : Fin 0 ↦ i.elim0)
    (fun _ : Fin 1 ↦ [((0 : Fin 1), true)]) [] (.reject 0) = false := by decide

-- An incorrect candidate cannot pass without its coordinate being forced.
example : check (id : Fin 1 → Fin 1) (fun _ : Fin 1 ↦ fun _ ↦ true)
    (fun i : Fin 0 ↦ i.elim0) [] (.accept 0) = false := by decide

-- The mask checker accepts the same certificates.
example : checkMask (id : Fin 28 → Fin 28) (fun _ : Fin 1 ↦ fun _ ↦ true)
    (fun i ↦ [(i, true)]) 0 0 (positiveCertificate (List.finRange 28)) = true := by
  decide +kernel

example : checkMask (fun _ : Fin 1 ↦ (0 : Fin 3)) (fun _ : Fin 1 ↦ fun _ ↦ true)
    (fun _ : Fin 1 ↦ [((0 : Fin 3), true)]) 0 0
    (.split 0 (.reject 0) (.accept 0)) = true := by decide

example : checkMask (id : Fin 1 → Fin 1) (fun i : Fin 0 ↦ i.elim0)
    (fun _ : Fin 1 ↦ [((0 : Fin 1), true)]) 0 0 (.reject 0) = false := by decide

example : checkMask (id : Fin 1 → Fin 1) (fun _ : Fin 1 ↦ fun _ ↦ true)
    (fun i : Fin 0 ↦ i.elim0) 0 0 (.accept 0) = false := by decide

end Certificate
end TopologyByExample.Slices.Sparse
