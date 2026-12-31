/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.CycleBranch

/-!
# Fixed-label averaging on normalized cycles

The cycle identity follows by collecting the summands of the central star
average on each cycle. The scale `z` is arbitrary. At inverse square root scale
the first coefficient is one and the second is the reciprocal order.
-/

public section

namespace Lieb.Tableau

open Equiv Finset Polynomial

variable {n : ℕ}

theorem sum_markedTrace_block (p : Nat.Partition n) (z : ℂ) (Q : ℂ[X])
    (cs : List (List (Fin n))) (hc : cs.flatten.Nodup) (j : Fin cs.length)
    (hne : cs[j] ≠ []) :
    ∑ a ∈ cs[j].toFinset, markedTrace p z a Q (cycles cs) =
      (cs[j].length : ℂ) * cycleTrace p z (cs[j].head hne) Q cs[j].tail (cs.eraseIdx j) := by
  have hcomm := cycles_commute cs hc (List.getElem_mem (l := cs) (n := j.val) j.isLt)
  have he := cycles_extract cs hc j
  have hnd := (List.nodup_flatten.mp hc).1 _ (List.getElem_mem (l := cs) (n := j.val) j.isLt)
  generalize cs[j] = ys at hcomm he hnd hne ⊢
  cases ys with
  | nil => exact False.elim (hne rfl)
  | cons i xs =>
    have hm : ∀ a ∈ (i :: xs).toFinset, markedTrace p z a Q (cycles cs) =
        markedTrace p z i Q (cycles cs) := by
      intro a ha
      obtain ⟨d, rfl⟩ := formPerm_moves_head hnd (List.mem_toFinset.mp ha)
      have h := markedTrace_relabel p z i Q (cycles cs) ((i :: xs).formPerm ^ d)
      rw [(hcomm.pow_left d).eq, mul_inv_cancel_right] at h
      exact h
    rw [sum_congr rfl hm, sum_const, List.toFinset_card_of_nodup hnd, nsmul_eq_mul, he]
    rfl

theorem markedY_block (p : Nat.Partition n) (z : ℂ) (Q : ℂ[X])
    (cs : List (List (Fin n))) (j : Fin cs.length) (hne : cs[j] ≠ []) :
    markedY p z (cs[j].head hne) Q cs[j].tail (cs.eraseIdx j) =
      (n.descFactorial cs.flatten.length : ℂ) * z ^ (cs.flatten.length + cs.length) *
        cycleTrace p z (cs[j].head hne) Q cs[j].tail (cs.eraseIdx j) := by
  unfold markedY
  dsimp only
  rw [List.cons_head_tail, List.length_append, length_eraseIdx_flatten,
    List.length_eraseIdx_of_lt j.isLt,
    show cs.flatten.length + 1 + (cs.length - 1) = cs.flatten.length + cs.length by
      have := j.isLt
      omega]

theorem markedY_fixed_average (p : Nat.Partition n) (z : ℂ) (Q : ℂ[X])
    (cs : List (List (Fin n))) (hc : cs.flatten.Nodup) (hne : ∀ j : Fin cs.length, cs[j] ≠ [])
    {i : Fin n} (hi : i ∉ cs.flatten) :
    markedY p z i Q [] cs =
      n * z ^ 2 * markedTrace p z i Q 1 * unmarkedY p z cs -
        z ^ 2 * ∑ j : Fin cs.length, (cs[j].length : ℂ) *
          markedY p z (cs[j].head (hne j)) Q cs[j].tail (cs.eraseIdx j) := by
  have hs : (cycles cs).supportFinset ⊆ cs.flatten.toFinset := by
    intro a ha
    by_contra h
    exact Perm.mem_supportFinset_iff.mp ha (cycles_fixed (fun he => h (List.mem_toFinset.mpr he)))
  have ha := markedTrace_fixed_average p z Q (cycles cs) _ hs (j := i)
    (fun e => hi (List.mem_toFinset.mp e))
  rw [List.toFinset_card_of_nodup hc, sum_over_flatten cs hc,
    sum_congr rfl (fun j _ => sum_markedTrace_block p z Q cs hc j (hne j))] at ha
  let d := (n.descFactorial cs.flatten.length : ℂ) * z ^ (cs.flatten.length + cs.length)
  have hmove : ∀ j : Fin cs.length, (cs[j].length : ℂ) *
      markedY p z (cs[j].head (hne j)) Q cs[j].tail (cs.eraseIdx j) =
      d * ((cs[j].length : ℂ) * cycleTrace p z (cs[j].head (hne j)) Q cs[j].tail
        (cs.eraseIdx j)) := by
    intro j
    rw [markedY_block, mul_left_comm]
  rw [sum_congr rfl (fun j _ => hmove j), ← mul_sum]
  simp only [markedY, unmarkedY, List.singleton_append, List.length_cons,
    cycleTrace, List.formPerm_singleton, one_mul, Nat.descFactorial_succ, Nat.cast_mul]
  rw [show cs.flatten.length + 1 + 1 + cs.length = cs.flatten.length + cs.length + 2 by omega,
    pow_add]
  unfold d
  simp only [cycleTrace] at ha
  linear_combination (n.descFactorial cs.flatten.length : ℂ) * z ^ (cs.flatten.length + cs.length) *
    z ^ 2 * ha

end Lieb.Tableau
