/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.CycleBlocks

/-!
# Grouping marked insertions by cycles

The marked cycle starts at the distinguished label. Its remaining labels index
the splits. Each other cycle contributes one join with multiplicity its length.
-/

public section

namespace Lieb.Tableau

open Equiv Finset Polynomial

variable {n : ℕ}

/-- A marked trace indexed by an ordered list of cycles. The initial cycle is
`i :: xs` and the other cycles are the lists in `cs`. -/
@[expose] noncomputable def cycleTrace (p : Nat.Partition n) (z : ℂ) (i : Fin n)
    (Q : ℂ[X]) (xs : List (Fin n)) (cs : List (List (Fin n))) : ℂ :=
  markedTrace p z i Q ((i :: xs).formPerm * cycles cs)

theorem sum_cycle_splits (p : Nat.Partition n) (z : ℂ) (i : Fin n) (Q : ℂ[X])
    (xs : List (Fin n)) (cs : List (List (Fin n))) (hx : (i :: xs).Nodup) :
    ∑ a ∈ xs.toFinset,
      markedTrace p z i Q (swap a i * ((i :: xs).formPerm * cycles cs)) =
      ∑ j : Fin xs.length, cycleTrace p z i Q (xs.take j) (xs.drop j :: cs) := by
  symm
  refine sum_bij (fun j _ => xs[j]) ?_ ?_ ?_ ?_
  · exact fun j _ => List.mem_toFinset.mpr (List.getElem_mem _)
  · exact fun _ _ _ _ h => Fin.ext (hx.tail.getElem_inj_iff.mp h)
  · intro a ha
    obtain ⟨j, hj, he⟩ := List.getElem_of_mem (List.mem_toFinset.mp ha)
    exact ⟨⟨j, hj⟩, mem_univ _, he⟩
  · intro j _
    have he : xs.drop j = xs[j] :: xs.drop (j.val + 1) := List.drop_eq_getElem_cons j.isLt
    have hcat : xs.take j ++ xs[j] :: xs.drop (j.val + 1) = xs := by
      rw [← he, List.take_append_drop]
    have hnot : xs[j] ∉ i :: xs.take j := by
      have hd : ((i :: xs.take j) ++ xs[j] :: xs.drop (j.val + 1)).Nodup := by
        rw [List.cons_append, hcat]
        exact hx
      exact fun h => hd.disjoint h List.mem_cons_self
    rw [cycleTrace, cycles_cons, he, ← mul_assoc, ← formPerm_split i xs[j] _ _ hnot, hcat,
      mul_assoc]

theorem markedTrace_move (p : Nat.Partition n) (z : ℂ) (i : Fin n) (Q : ℂ[X])
    (σ τ : Perm (Fin n)) (hc : Commute τ σ) (hi : τ i = i) (a : Fin n) :
    markedTrace p z i Q (swap (τ a) i * σ) = markedTrace p z i Q (swap a i * σ) := by
  have h := markedTrace_relabel p z i Q (swap a i * σ) τ
  have hswap : τ * swap a i = swap (τ a) i * τ := by
    conv_rhs => rw [← show τ i = i from hi]
    rw [swap_apply_apply, inv_mul_cancel_right]
  rw [hi, ← mul_assoc, hswap, mul_assoc (swap _ _) τ σ, hc.eq, ← mul_assoc (swap _ _),
    mul_assoc _ τ,
    mul_inv_cancel, mul_one] at h
  exact h

theorem sum_cycle_join (p : Nat.Partition n) (z : ℂ) (i : Fin n) (Q : ℂ[X])
    (xs : List (Fin n)) (cs : List (List (Fin n))) (h : ((i :: xs) ++ cs.flatten).Nodup)
    (j : Fin cs.length) :
    ∑ a ∈ cs[j].toFinset,
      markedTrace p z i Q (swap a i * ((i :: xs).formPerm * cycles cs)) =
      (cs[j].length : ℂ) * cycleTrace p z i Q (xs ++ cs[j]) (cs.eraseIdx j) := by
  have hj : cs[j] ∈ cs := List.getElem_mem _
  obtain ⟨_, hc, hd⟩ := List.nodup_append'.mp h
  have hdis : (i :: xs).Disjoint cs[j] := fun _ hx hy =>
    hd hx (List.mem_flatten.2 ⟨cs[j], hj, hy⟩)
  have hcomm := (commute_formPerm hdis).symm.mul_right (cycles_commute cs hc hj)
  have he := cycles_extract cs hc j
  have hnd := (List.nodup_flatten.mp hc).1 _ hj
  generalize cs[j] = ys at hdis hcomm he hnd ⊢
  cases ys with
  | nil => simp
  | cons b ys =>
    have hi : (b :: ys).formPerm i = i := List.formPerm_apply_of_notMem (hdis List.mem_cons_self)
    have hm : ∀ a ∈ (b :: ys).toFinset,
        markedTrace p z i Q (swap a i * ((i :: xs).formPerm * cycles cs)) =
          cycleTrace p z i Q (xs ++ b :: ys) (cs.eraseIdx j) := by
      intro a ha
      obtain ⟨d, rfl⟩ := formPerm_moves_head hnd (List.mem_toFinset.mp ha)
      rw [markedTrace_move p z i Q _ _ (hcomm.pow_left d)
        (Perm.pow_apply_eq_self_of_apply_eq_self hi d) b, he, ← mul_assoc (i :: xs).formPerm,
        ← mul_assoc, formPerm_join i b _ _ (hdis.symm List.mem_cons_self), cycleTrace]
    rw [sum_congr rfl hm, sum_const, List.toFinset_card_of_nodup hnd, nsmul_eq_mul]

theorem sum_cycle_joins (p : Nat.Partition n) (z : ℂ) (i : Fin n) (Q : ℂ[X])
    (xs : List (Fin n)) (cs : List (List (Fin n))) (h : ((i :: xs) ++ cs.flatten).Nodup) :
    ∑ a ∈ cs.flatten.toFinset,
      markedTrace p z i Q (swap a i * ((i :: xs).formPerm * cycles cs)) =
      ∑ j : Fin cs.length,
        (cs[j].length : ℂ) * cycleTrace p z i Q (xs ++ cs[j]) (cs.eraseIdx j) := by
  rw [sum_over_flatten cs (List.nodup_append'.mp h).2.1]
  exact sum_congr rfl fun j _ => sum_cycle_join p z i Q xs cs h j

end Lieb.Tableau
