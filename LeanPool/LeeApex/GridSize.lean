/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import LeanPool.LeeApex.Grid

/-! The first two grid classes recover a block's parameters.
One squared length retains at least a fraction 1 / m³ of all blocks. -/

@[expose] public section

namespace Apex.Grid
open Finset

variable {k m : ℕ}

private theorem block_injective : Function.Injective (block (k:=k) (m:=m)) := by
  intro p q he
  have hp (i : Fin 4) : point p i = point q i := by
    have hi : point p i ∈ block q := he ▸ mem_image_of_mem _ (mem_univ i)
    obtain ⟨j, _, hj⟩ := mem_image.mp hi
    obtain rfl := eq_index hj
    exact hj.symm
  have h0 (u : Fin k) : (p.1 u).val = (q.1 u).val := by
    simpa using eq_coord (hp 0) u
  refine Prod.ext (funext fun u => Fin.ext (h0 u)) ?_
  funext u
  apply Fin.ext
  have h1 := eq_coord (hp 1) u
  simpa [h0 u] using h1

private theorem sq_lt (hm : k < m) (d : Vec k m) : sq d < m ^ 3 := by
  have hm0 : 0 < m := Nat.zero_lt_of_lt hm
  calc
    sq d ≤ ∑ _i : Fin k, m ^ 2 := sum_le_sum fun i _ => Nat.pow_le_pow_left (d i).isLt.le 2
    _ = k * m ^ 2 := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    _ < m * m ^ 2 := Nat.mul_lt_mul_of_pos_right hm (by positivity)
    _ = m ^ 3 := (pow_succ' m 2).symm

theorem size (k m : ℕ) (hk : 1 ≤ k) (hm : k + 1 ≤ m) :
    ∃ r : ℕ, m ^ (2 * k) ≤ (graph k m r).card * m ^ 3 ∧ (graph k m r).card ≤ m ^ (2 * k) := by
  have hm0 : 0 < m := lt_of_lt_of_le (show 0 < k from hk) (by omega)
  have hall : (univ : Finset (Param k m)).card = m ^ (2 * k) := by
    simp [Param, Vec, two_mul, pow_add]
  have hpart : m ^ (2 * k) = ∑ r ∈ range (m ^ 3), (params k m r).card := by
    have hmap : Set.MapsTo (fun p : Param k m => sq p.2)
        (↑(univ : Finset (Param k m))) (↑(range (m ^ 3))) :=
      fun p _ => mem_range.mpr (sq_lt hm p.2)
    rw [← hall, card_eq_sum_card_fiberwise hmap]
    refine sum_congr rfl fun r _ => congrArg card ?_
    ext p
    simp [mem_params]
  obtain ⟨r, _, hr⟩ := exists_max_image (range (m ^ 3)) (fun r => (params k m r).card)
    (nonempty_range_iff.mpr (by positivity))
  refine ⟨r, ?_⟩
  rw [graph, card_image_of_injective _ block_injective]
  refine ⟨hpart.trans_le ?_, (card_le_univ _).trans_eq ((card_univ).symm.trans hall)⟩
  simpa only [card_range, smul_eq_mul, Nat.mul_comm (m ^ 3)] using
    sum_le_card_nsmul _ _ _ hr

end Apex.Grid
