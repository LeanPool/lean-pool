/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173Call41LiteralK4
public import LeanPool.C173.C173Call41CompressedRows
public import LeanPool.C173.C173Call35K4Factors

/-! Exact K4 signature states for the compressed literal recurrence. -/

@[expose] public section
namespace C173.Call41

open Call35 (Atom Row Color coloredRows quarticCenters)

/-- Exact remaining budgets for the selected literal K4 test. None ignores
the three scalar powers and simply counts every accepted complete row. -/
structure K4State where
  /-- The edge requirements not yet supplied by the selected row. -/
  missing : List (Fin 4 × Fin 4)
  /-- Optional remaining budgets for the three scalar powers. -/
  budget : Option (Nat × Nat × Nat)
deriving DecidableEq

/-- Remove an edge requirement when the selected adjacency factor has
these two endpoints, in either orientation. -/
def dropEdge (i j : Fin 4) (es : List (Fin 4 × Fin 4)) : List (Fin 4 × Fin 4) :=
  es.filter fun e ↦ !decide ((i = e.1 ∧ j = e.2) ∨ (i = e.2 ∧ j = e.1))

/-- Three budget updates for one mean, one A, and one J atom. -/
def spend (p : Nat × Nat × Nat) :
    Option (Nat × Nat × Nat) → Option (Option (Nat × Nat × Nat))
  | none => some none
  | some (m,a,c) =>
    if p.1 ≤ m ∧ p.2.1 ≤ a ∧ p.2.2 ≤ c then
      some (some (m-p.1,a-p.2.1,c-p.2.2)) else none

/-- Exact count powers carried by a literal row (mean, A, J). Identity
factors carry none of these three powers. -/
def rowSignature : Row (Fin 4) → Nat × Nat × Nat
  | [] => (0,0,0)
  | .mean _ :: r => let q := rowSignature r; (1+q.1,q.2.1,q.2.2)
  | .pair .identity _ _ :: r => rowSignature r
  | .pair .adjacency _ _ :: r => let q := rowSignature r; (q.1,1+q.2.1,q.2.2)
  | .pair .free _ _ :: r => let q := rowSignature r; (q.1,q.2.1,1+q.2.2)

/-- The state machine forbids cross-center identities and self adjacency.
It does not presume that self identities or self J are impossible in a
complete generated row; those alternatives are evaluated exactly. -/
def stepK4 (s : K4State) : Atom (Fin 4) → Option K4State
  | .mean _ => (spend (1,0,0) s.budget).map fun p ↦ ⟨s.missing,p⟩
  | .pair .identity i j => if i = j then some s else none
  | .pair .adjacency i j => if i = j then none else
      (spend (0,1,0) s.budget).map fun p ↦ ⟨dropEdge i j s.missing,p⟩
  | .pair .free _ _ => (spend (0,0,1) s.budget).map fun p ↦ ⟨s.missing,p⟩

/-- Accept once no edge is missing and any supplied exact budget is spent. -/
def acceptK4 (s : K4State) : Bool :=
  s.missing.isEmpty && decide (s.budget = none ∨ s.budget = some (0,0,0))

/-- The exact state-machine meaning on a remaining literal row. -/
def pendingK4 (s : K4State) (r : Row (Fin 4)) : Prop :=
  (∀ i j, Atom.pair .identity i j ∈ r → i = j) ∧
  (∀ i, Atom.pair .adjacency i i ∉ r) ∧
  (∀ e ∈ s.missing, originalEdge r e.1 e.2) ∧
  (s.budget = none ∨ s.budget = some (rowSignature r))

private theorem pending_drop (es : List (Fin 4 × Fin 4)) (i j : Fin 4) (r : Row (Fin 4)) :
    (∀ e ∈ dropEdge i j es, originalEdge r e.1 e.2) ↔
      ∀ e ∈ es, originalEdge (.pair .adjacency i j :: r) e.1 e.2 := by
  unfold dropEdge originalEdge
  simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not,
    List.mem_cons, Atom.pair.injEq, true_and]
  grind

private theorem spend_some_iff (p q : Nat × Nat × Nat) (x : Option (Nat × Nat × Nat)) :
    (∃ y, spend p x = some y ∧ (y = none ∨ y = some q)) ↔
      (x = none ∨ x = some (p.1+q.1,p.2.1+q.2.1,p.2.2+q.2.2)) := by
  cases x with
  | none => simp [spend]
  | some z =>
    obtain ⟨m,a,c⟩ := z
    obtain ⟨dm,da,dc⟩ := p
    obtain ⟨qm,qa,qc⟩ := q
    simp only [spend, Option.some_ne_none, false_or]
    split <;> simp_all <;> omega

private theorem row_test_spend (p : Nat × Nat × Nat) (s : K4State)
    (atom : Atom (Fin 4)) (r : Row (Fin 4)) (es : List (Fin 4 × Fin 4))
    (hstep : stepK4 s atom = (spend p s.budget).map (fun b ↦ ⟨es,b⟩)) :
    rowAccepted stepK4 acceptK4 s (atom :: r) = true ↔
      ∃ y, spend p s.budget = some y ∧ rowAccepted stepK4 acceptK4 ⟨es,y⟩ r = true := by
  rw [rowAccepted, hstep]
  cases h : spend p s.budget <;> simp

/-- Row-test semantics for every remaining state, not only initial states. -/
theorem k4_state_exact (s : K4State) (r : Row (Fin 4)) :
    rowAccepted stepK4 acceptK4 s r = true ↔ pendingK4 s r := by
  induction r generalizing s with
  | nil =>
    have hempty : s.missing.isEmpty = true ↔ ∀ e, e ∉ s.missing := by
      cases h : s.missing with
      | nil => simp
      | cons e es =>
        constructor
        · intro h'
          cases h'
        · intro hn
          exact (hn e List.mem_cons_self).elim
    simp only [rowAccepted, acceptK4, Bool.and_eq_true, decide_eq_true_eq, pendingK4,
      List.not_mem_nil, false_implies, implies_true, true_and, rowSignature,
      originalEdge, or_self, hempty, not_false_eq_true]
  | cons atom r ih =>
    cases s with
    | mk es budget =>
      cases atom with
      | mean i =>
        rw [row_test_spend (1,0,0) _ _ r es rfl]
        simp only [ih, pendingK4, rowSignature, List.mem_cons, reduceCtorEq,
          false_or, originalEdge]
        have hs := spend_some_iff (1,0,0) (rowSignature r) budget
        simp only [Nat.zero_add] at hs
        grind
      | pair k i j =>
        cases k with
        | identity =>
          by_cases hij : i = j
          · subst j
            simp only [rowAccepted, stepK4, ite_true, ih, pendingK4, rowSignature,
              List.mem_cons, Atom.pair.injEq, true_and, originalEdge, reduceCtorEq]
            grind
          · simp only [rowAccepted, stepK4, ite_eq_right hij, Bool.false_eq_true,
              pendingK4, List.mem_cons, Atom.pair.injEq, true_and]
            grind
        | adjacency =>
          by_cases hij : i = j
          · subst j
            simp only [rowAccepted, stepK4, ite_true, Bool.false_eq_true,
              pendingK4, List.mem_cons, Atom.pair.injEq, true_and]
            grind
          · rw [row_test_spend (0,1,0) (⟨es,budget⟩) (.pair .adjacency i j) r (dropEdge i j es) (by
              simp only [stepK4, ite_eq_right hij])]
            simp only [ih, pendingK4, rowSignature, pending_drop]
            have hs := spend_some_iff (0,1,0) (rowSignature r) budget
            simp only [Nat.zero_add] at hs
            grind [Atom.pair.injEq]
        | free =>
          rw [row_test_spend (0,0,1) _ _ r es rfl]
          simp only [ih, pendingK4, rowSignature, List.mem_cons, reduceCtorEq,
            originalEdge, Atom.pair.injEq, false_and, false_or]
          have hs := spend_some_iff (0,0,1) (rowSignature r) budget
          simp only [Nat.zero_add] at hs
          grind

/-- Six compulsory edges in precisely the frozen Call 35 bit order. -/
def initialEdges : List (Fin 4 × Fin 4) := [(0,1),(0,2),(1,2),(0,3),(1,3),(2,3)]

private theorem initialEdges_exact : ∀ i j : Fin 4, (i,j) ∈ initialEdges ↔ i < j := by
  decide +kernel

/-- The compressed state machine checks the actual literal selected rows
and their optional exact three powers. -/
theorem initial_k4_state_exact (b : Option (Nat × Nat × Nat)) (r : Row (Fin 4)) :
    rowAccepted stepK4 acceptK4 ⟨initialEdges,b⟩ r = true ↔
      literalK4 r ∧ (b = none ∨ b = some (rowSignature r)) := by
  rw [k4_state_exact, pendingK4, literalK4]
  have hh : (∀ e ∈ initialEdges, originalEdge r e.1 e.2) ↔
      ∀ i j, i < j → originalEdge r i j := by
    constructor
    · intro h i j hij
      exact h (i,j) ((initialEdges_exact i j).2 hij)
    · rintro h ⟨i,j⟩ hij
      exact h i j ((initialEdges_exact i j).1 hij)
  simp only [hh, and_assoc]

/-- The literal finite counts of K4 rows (optionally refined by signature)
are exactly the weighted partner-choice recurrence on quartic occurrences. -/
theorem compressed_k4_literal_count (b : Option (Nat × Nat × Nat)) :
    countRows stepK4 acceptK4 16 (quarticCenters 4) ⟨initialEdges,b⟩ =
      (coloredRows 16 (quarticCenters 4)).countP (fun r ↦
        @decide (literalK4 r ∧ (b = none ∨ b = some (rowSignature r)))
          (Classical.propDecidable _)) := by
  rw [countRows_exact]
  apply congrArg (fun f ↦ (coloredRows 16 (quarticCenters 4)).countP f)
  funext r
  exact Bool.eq_iff_iff.2 ((initial_k4_state_exact b r).trans
    ⟨@decide_eq_true _ (Classical.propDecidable _), @of_decide_eq_true _ (Classical.propDecidable _)⟩)

end C173.Call41
