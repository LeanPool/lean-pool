/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayGluing

/-! A relabelling of the active positions preserves the serialized reduced
pattern, including the case where an edge mark reverses its orientation. -/

@[expose] public section

namespace EN.Certificate

open scoped BigOperators

local notation "pairIndex" => LabelledPattern.pairIndex

private theorem pairIndex_after_markRel {a : ℕ} {p q : Fin a × Fin a}
    (s t : Equiv.Perm (Fin a)) (h : MarkRel s p q) :
    pairIndex (t q.1) (t q.2) = pairIndex ((s.trans t) p.1) ((s.trans t) p.2) := by
  rcases h with h | h
  · rw [← h]
    rfl
  · rw [← h]
    exact pairIndex_comm _ _

theorem labelledKey_of_relabelling {n : Fin 6} (T U : LabelledPattern (n.val + 2))
    (s t : Equiv.Perm (Fin (n.val + 2)))
    (hAdj : ∀ i j, T.adjacent i j = U.adjacent (s i) (s j))
    (hLeaves : ∀ i, T.leaves i = U.leaves (s i))
    (hp : MarkRel s T.firstMark U.firstMark) (hq : MarkRel s T.secondMark U.secondMark) :
    U.key t = T.key (s.trans t) := by
  have ha (i j : Fin (n.val + 2)) : (relabel T s).adjacent i j = U.adjacent i j := by
    obtain ⟨i, rfl⟩ := s.surjective i
    obtain ⟨j, rfl⟩ := s.surjective j
    rw [relabel_adj, hAdj]
  have hm := congrArg List.head? (relabel_key T s t)
  have hmask : (∑ i, ∑ j, if i < j ∧ U.adjacent i j = true then 2 ^ pairIndex (t i) (t j) else 0) =
      ∑ i, ∑ j, if i < j ∧ T.adjacent i j = true then
        2 ^ pairIndex ((s.trans t) i) ((s.trans t) j) else 0 := by
    simpa only [LabelledPattern.key, List.cons_append, List.head?_cons, Option.some.injEq, ha]
      using hm
  unfold LabelledPattern.key
  simp only [hmask, pairIndex_after_markRel s t hp, pairIndex_after_markRel s t hq]
  congr 1
  congr 1
  funext i
  change (U.leaves (t.symm i)).val = (T.leaves (s.symm (t.symm i))).val
  rw [hLeaves, Equiv.apply_symm_apply]

theorem replaySerializeData_of_relabelling {n : Fin 6} (T U : LabelledPattern (n.val + 2))
    (s : Equiv.Perm (Fin (n.val + 2)))
    (hAdj : ∀ i j, T.adjacent i j = U.adjacent (s i) (s j))
    (hLeaves : ∀ i, T.leaves i = U.leaves (s i))
    (hp : MarkRel s T.firstMark U.firstMark) (hq : MarkRel s T.secondMark U.secondMark) :
    replaySerializeData T = replaySerializeData U := by
  have h (p) := labelledKey_of_relabelling T U s p hAdj hLeaves hp hq
  have hkey : T.key (canonicalPerm T) = U.key (canonicalPerm U) := by
    apply le_antisymm
    · rw [h]
      exact canonicalPerm_min T _
    · have he := canonicalPerm_min U (s.symm.trans (canonicalPerm T))
      rwa [h (s.symm.trans (canonicalPerm T)), ← Equiv.trans_assoc,
        Equiv.self_trans_symm, Equiv.refl_trans] at he
  simp only [replaySerializeData, replayKey_eq, hkey]

end EN.Certificate
