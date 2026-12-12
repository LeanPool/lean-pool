/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173Call41K4Polynomial

/-! Verified early rejection when a missing compulsory edge has an
endpoint with no remaining original occurrence. -/

@[expose] public section
namespace C173.Call41

open Call35 (Atom coloredRows usedLabels)

/-- Grouped recurrence with an arbitrary early rejection certificate. -/
def countRowsGuarded [DecidableEq L] (step : S → Atom L → Option S)
    (accept : S → Bool) (ok : List L → S → Bool) : Nat → List L → S → Nat
  | _, [], s => if accept s then 1 else 0
  | 0, _ :: _, _ => 0
  | n+1, a :: as, s =>
    if ok (a :: as) s then
      let run := fun atom rest ↦
        match step s atom with
        | none => 0
        | some t => countRowsGuarded step accept ok n rest t
      run (.mean a) as +
        ((tallyChoices (Call17.chooseOne as)).map fun q ↦
          let j := q.1.1
          let rest := q.1.2
          q.2 * (run (.pair .identity a j) rest + run (.pair .adjacency a j) rest +
            run (.pair .free a j) rest)).sum
    else 0

/-- An early rejection predicate is valid if every accepted literal row
satisfies it, including at partial recurrence states. -/
theorem countRowsGuarded_eq [DecidableEq L] (step : S → Atom L → Option S)
    (accept : S → Bool) (ok : List L → S → Bool)
    (sound : ∀ n xs s r, r ∈ coloredRows n xs → rowAccepted step accept s r = true →
      ok xs s = true) (n : Nat) (xs : List L) (s : S) :
    countRowsGuarded step accept ok n xs s = countRows step accept n xs s := by
  induction n generalizing xs s with
  | zero => cases xs <;> rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons a as =>
      by_cases ho : ok (a :: as) s = true
      · rw [countRowsGuarded, ite_eq_left ho, countRows]
        have hrun (atom : Atom L) (rest : List L) :
            (match step s atom with
              | none => 0
              | some t => countRowsGuarded step accept ok n rest t) =
            (match step s atom with
              | none => 0
              | some t => countRows step accept n rest t) := by
          cases step s atom <;> simp only [ih]
        simp only [hrun]
        rfl
      · rw [countRowsGuarded, ite_eq_right ho, countRows_exact]
        apply Eq.symm
        by_cases he : (coloredRows (n+1) (a :: as)).countP (rowAccepted step accept s) = 0
        · exact he
        · have hp : 0 < (coloredRows (n+1) (a :: as)).countP (rowAccepted step accept s) := by omega
          obtain ⟨r,hr,hp⟩ := List.countP_pos_iff.1 hp
          exact (ho (sound _ _ _ _ hr hp)).elim

/-- A missing exact adjacency edge still needs both endpoints to occur
among the remaining original occurrences. No probabilistic or numerical
bound is hidden in this guard. -/
def endpointsAvailable (xs : List (Fin 4)) (s : K4State) : Bool :=
  s.missing.all fun e ↦ xs.contains e.1 && xs.contains e.2

private theorem adj_occurs_in_used {L : Type} (r : Call35.Row L) (i j : L)
    (h : Atom.pair .adjacency i j ∈ r) : i ∈ usedLabels r ∧ j ∈ usedLabels r := by
  induction r with
  | nil => simp at h
  | cons a r ih =>
    rcases List.mem_cons.1 h with he | ht
    · subst a
      exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
    · have hh := ih ht
      cases a with
      | mean k => exact ⟨List.mem_cons_of_mem _ hh.1,List.mem_cons_of_mem _ hh.2⟩
      | pair k l v => exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hh.1),
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hh.2)⟩

/-- The early endpoint check cannot discard a completable literal row. -/
theorem endpointsAvailable_sound (n : Nat) (xs : List (Fin 4)) (s : K4State)
    (r : Call35.Row (Fin 4)) (h : r ∈ coloredRows n xs)
    (hr : rowAccepted stepK4 acceptK4 s r = true) :
    endpointsAvailable xs s = true := by
  rw [endpointsAvailable, List.all_eq_true]
  have hp := (k4_state_exact s r).1 hr
  intro e he
  have hm := hp.2.2.1 e he
  have hperm := Call35.coloredRows_preserve_occurrences h
  have hb : e.1 ∈ usedLabels r ∧ e.2 ∈ usedLabels r := by
    rcases hm with hf | hb
    · exact adj_occurs_in_used r _ _ hf
    · exact (adj_occurs_in_used r _ _ hb).symm
  simpa only [Bool.and_eq_true, List.contains_iff_mem] using
    And.intro (hperm.mem_iff.1 hb.1) (hperm.mem_iff.1 hb.2)

/-- Pruned evaluation of the exact same six signature counts. -/
def guardedSignatureCounts : List Nat :=
  Call35.staticK4Signatures.map fun p ↦
    countRowsGuarded stepK4 acceptK4 endpointsAvailable 16 (Call35.quarticCenters 4)
      ⟨initialEdges,some p⟩

/-- The cheap guarded enumeration equals the previously defined literal
compression, before any numerical finite certificate. -/
theorem guardedSignatureCounts_exact : guardedSignatureCounts = literalK4SignatureCounts := by
  unfold guardedSignatureCounts literalK4SignatureCounts
  apply List.map_congr_left
  intro p _
  exact countRowsGuarded_eq _ _ _ endpointsAvailable_sound _ _ _

end C173.Call41
