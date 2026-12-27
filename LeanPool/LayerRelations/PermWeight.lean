/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.LayerRelations.CostBlocks

/-!
# Weight of a permutation order

The order is the least common multiple of the lengths of the nontrivial cycles.
-/

namespace NP13

/-- The empty cycle type has lcm one and weight zero.
Each nontrivial cycle costs strictly less than its length. -/
private theorem weight_cycle_lengths (L : Multiset ℕ) (long : ∀ q ∈ L, 1 < q) :
    weight L.lcm ≤ L.sum - 1 := by
  induction L using Multiset.induction_on with
  | empty => simp [weight]
  | cons q L ih =>
    have hq := long q (Multiset.mem_cons_self _ _)
    have pos : 0 < q := by omega
    have tail : ∀ d ∈ L, 1 < d := fun d hd => long d (Multiset.mem_cons_of_mem hd)
    have rest : 0 < L.lcm := by
      apply Nat.pos_of_ne_zero
      rw [Multiset.lcm_ne_zero_iff]
      intro mem
      have := tail 0 mem
      omega
    have cost : weight q < q :=
      ((le_max_right 1 _).trans (weight_phi pos)).trans_lt (Nat.totient_lt q hq)
    have bound := ih tail
    rw [Multiset.lcm_cons, lcm_eq_nat_lcm, Multiset.sum_cons]
    exact (weight_lcm pos rest).trans (by omega)

/-- A permutation on n letters has order of weight at most n minus one,
with truncated subtraction for an empty alphabet. -/
public theorem weight_order {Q : Type} [Fintype Q] (σ : Equiv.Perm Q) :
    weight (orderOf σ) ≤ Fintype.card Q - 1 := by
  classical
  rw [← σ.lcm_cycleType]
  exact (weight_cycle_lengths σ.cycleType
    (fun _ h => Equiv.Perm.one_lt_of_mem_cycleType h)).trans
      (Nat.sub_le_sub_right σ.sum_cycleType_le 1)

end NP13
