/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.IndependentDominationExtremal.Pair
public import LeanPool.IndependentDominationExtremal.Mantel

/-!
# Counting ordered complement edges missed by a vertex

A triple consists of an oriented edge outside `M` and a vertex of `M`
adjacent to neither endpoint in the original graph. Counting first by
edge uses a uniform lower bound on the number of missed vertices.
Counting first by vertex uses a separate upper bound on its induced
edge count. Both counts include the same list multiplicities.
-/

namespace MaxInd

variable {V : Type}

/-- Attach a constant weight to each ordered edge in an induced graph. -/
private theorem weighted_arcs (L : List V) (H : V → V → Prop) (S : V → Prop) (w : Nat) :
    arcs L H S * w =
      tot L (fun x => tot L (fun y => gate (S x ∧ S y ∧ H x y) w)) := by
  unfold arcs
  rw [← tot_mul_right]
  apply tot_congr
  intro x
  rw [← gate_mul_right, ← tot_gate L (fun y => S y ∧ H x y) w, ← tot_gate_const]
  apply tot_congr
  intro y
  exact (gate_and (S x) (S y ∧ H x y) w).symm

/-- Move the last sum to the front without reversing the ordered edge. -/
private theorem last_sum_first (L : List V) (F : V → V → V → Nat) :
    tot L (fun x => tot L (fun y => tot L (fun z => F x y z))) =
      tot L (fun z => tot L (fun x => tot L (fun y => F x y z))) := by
  calc
    _ = tot L (fun x => tot L (fun z => tot L (fun y => F x y z))) := by
      apply tot_congr
      intro x
      exact tot_swap L L (F x)
    _ = _ := tot_swap L L (fun x z => tot L (fun y => F x y z))

/-- If every ordered complement edge misses at least `Q` vertices of `M`,
and each such vertex misses at most `d² / 2` ordered complement edges,
double counting gives the product bound. No division or positivity is needed. -/
public theorem miss_double_count (L : List V) (A : V → V → Prop) (M : V → Prop)
    (d Q : Nat)
    (hQ : ∀ x y, compEdge A M x y → Q ≤ sz L (miss A M x y))
    (hd : ∀ z, M z →
      2 * arcs L (compEdge A M) (fun x => ¬ M x ∧ ¬ A z x) ≤ d * d) :
    2 * arcs L (compEdge A M) (fun x => ¬ M x) * Q ≤ sz L M * (d * d) := by
  let B := fun x => ¬ M x
  let H := compEdge A M
  let S := fun z x => B x ∧ ¬ A z x
  let F := fun x y z => gate (B x ∧ B y ∧ H x y) (gate (miss A M x y z) 1)
  have lower : arcs L H B * Q ≤
      tot L (fun x => tot L (fun y => tot L (fun z => F x y z))) := by
    rw [weighted_arcs L H B Q]
    apply tot_mono
    intro x
    apply tot_mono
    intro y
    dsimp only [F]
    rw [tot_gate_const]
    by_cases h : B x ∧ B y ∧ H x y
    · exact gate_mono (fun e => e) (hQ x y h.2.2)
    · rw [gate_no h]
      exact Nat.zero_le _
  have regroup : ∀ x y z, F x y z =
      gate (M z) (gate (S z x ∧ S z y ∧ H x y) 1) := by
    intro x y z
    dsimp only [F, S, miss]
    rw [← gate_and, ← gate_and]
    apply congrArg (fun p : Prop => gate p 1)
    apply propext
    constructor
    · intro h
      obtain ⟨⟨hx, hy, hxy⟩, hz, hzx, hzy⟩ := h
      exact ⟨hz, ⟨hx, hzx⟩, ⟨hy, hzy⟩, hxy⟩
    · intro h
      obtain ⟨hz, ⟨hx, hzx⟩, ⟨hy, hzy⟩, hxy⟩ := h
      exact ⟨⟨hx, hy, hxy⟩, hz, hzx, hzy⟩
  have fiber : ∀ z, tot L (fun x => tot L (fun y => F x y z)) =
      gate (M z) (arcs L H (S z)) := by
    intro z
    have hw := weighted_arcs L H (S z) 1
    rw [Nat.mul_one] at hw
    simp only [regroup, tot_gate_const, hw]
  have upper : 2 * tot L (fun z => tot L (fun x => tot L (fun y => F x y z))) ≤
      sz L M * (d * d) := by
    rw [← tot_mul_left, ← tot_gate L M (d * d)]
    apply tot_mono
    intro z
    rw [fiber z, ← gate_mul_left]
    by_cases hz : M z
    · exact gate_mono (fun e => e) (hd z hz)
    · rw [gate_no hz]
      exact Nat.zero_le _
  calc
    2 * arcs L H B * Q = 2 * (arcs L H B * Q) := Nat.mul_assoc _ _ _
    _ ≤ 2 * tot L (fun x => tot L (fun y => tot L (fun z => F x y z))) :=
      Nat.mul_le_mul_left 2 lower
    _ = 2 * tot L (fun z => tot L (fun x => tot L (fun y => F x y z))) :=
      congrArg (fun t : Nat => 2 * t) (last_sum_first L F)
    _ ≤ sz L M * (d * d) := upper

end MaxInd
