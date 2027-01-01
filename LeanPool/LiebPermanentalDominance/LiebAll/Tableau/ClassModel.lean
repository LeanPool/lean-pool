/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.MachineStep
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Character
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-! # Character evaluation by a representative of each cycle type -/

public section

namespace Lieb.Tableau
namespace Machine

open Equiv LiebAll.Cycles

variable {n l : ℕ}

theorem cycleType_cycles (cs : List (List (Fin n))) (h : cs.flatten.Nodup) (hb : Blocks cs) :
    (cycles cs).cycleType = (lengths cs : Multiset ℕ) := by
  induction cs with
  | nil => simp [lengths]
  | cons a cs ih =>
    rw [List.flatten_cons, List.nodup_append'] at h
    have ha := hb a (by simp)
    have hd : Perm.Disjoint a.formPerm (cycles cs) := by
      intro i
      by_cases hi : i ∈ a
      · exact Or.inr (cycles_fixed (h.2.2 hi))
      · exact Or.inl (List.formPerm_apply_of_notMem hi)
    have hne : ∀ i, a ≠ [i] := by
      rintro i rfl
      simp at ha
    rw [cycles_cons, hd.cycleType_mul, (List.isCycle_formPerm h.1 ha).cycleType,
      List.supportFinset_formPerm_of_nodup _ h.1 hne, List.toFinset_card_of_nodup h.1,
      ih h.2.1 (fun _ hm => hb _ (List.mem_cons_of_mem _ hm)), Multiset.singleton_add]
    rfl

theorem realize (q : List ℕ) (xs : List (Fin n)) (h : q.sum = xs.length) :
    ∃ cs : List (List (Fin n)), lengths cs = q ∧ cs.flatten = xs := by
  induction q generalizing xs with
  | nil => exact ⟨[], rfl, (List.length_eq_zero_iff.mp h.symm).symm⟩
  | cons m q ih =>
    rw [List.sum_cons] at h
    obtain ⟨cs, hq, he⟩ := ih (xs.drop m) (by rw [List.length_drop]; omega)
    refine ⟨xs.take m :: cs, ?_, ?_⟩
    · change (xs.take m).length :: lengths cs = m :: q
      rw [hq, List.length_take, min_eq_left (by omega)]
    · rw [List.flatten_cons, he, List.take_append_drop]

theorem representative (p : Nat.Partition n) (hl : l ≤ n) (σ : Perm (Fin l)) (q : List ℕ)
    (hq : q.sum = l) (hb : ∀ a ∈ q, 2 ≤ a) (ht : σ.cycleType = (q : Multiset ℕ)) :
    ∃ cs : List (List (Fin n)), lengths cs = q ∧ cs.flatten.Nodup ∧ Blocks cs ∧
      spechtChar p (embedPerm hl σ) = spechtChar p (cycles cs) := by
  obtain ⟨bs, he, hf⟩ := realize q (List.finRange l) (by simpa using hq)
  have hn : bs.flatten.Nodup := hf.symm ▸ List.nodup_finRange l
  have hb' : Blocks bs := by
    intro b hm
    exact hb _ (he ▸ List.mem_map_of_mem (f := List.length) hm)
  have hconj : IsConj (cycles bs) σ :=
    Perm.isConj_iff_cycleType_eq.mpr (by rw [cycleType_cycles bs hn hb', he, ht])
  obtain ⟨τ, rfl⟩ := isConj_iff.mp hconj
  let cs := bs.map (List.map (Fin.castLE hl))
  have hlen : lengths cs = q := by
    simpa [cs, lengths, List.map_map, Function.comp_def] using he
  refine ⟨cs, hlen, ?_, ?_, ?_⟩
  · unfold cs
    rw [← List.map_flatten]
    exact hn.map (Fin.castLE_injective hl)
  · intro b hm
    apply hb
    rw [← hlen]
    exact List.mem_map_of_mem hm
  · rw [spechtChar_embedPerm_conj, cycles_map_castLE]

end Machine

end Lieb.Tableau
