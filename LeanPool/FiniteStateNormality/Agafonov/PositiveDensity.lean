/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.StreamBlockCounts
public import LeanPool.FiniteStateNormality.Agafonov.KamaeWeissTarget

/-!
# Positive Density
-/

@[expose] public section

namespace Agafonov.Selector

/-- Every infinite finite-state selection from a normal input has positive lower density.
The conclusion is proved from normality and infinitude, not added to Agafonov's hypotheses. -/
theorem normal_infinite_proper {b q : Nat} (M : Selector (Fin b) (Fin q))
    {x : Nat → Fin b} (hx : IsNormal x) (hI : M.InfiniteOutput x) : ProperOutput M x := by
  obtain ⟨N, u, hu, hforce⟩ := M.normal_infinite_reachable_selecting_word hx hI
  obtain ⟨N₀, hnormal⟩ := hx u 2 (by decide)
  let L := u.length
  let B := b ^ L
  let A := 2 * B * L
  let D := 2 * B * N + L
  refine ⟨2 * A + 1, by omega, N + L + N₀ + L + 2 * D, ?_⟩
  intro m hm
  have hbase : N + L ≤ m := by omega
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hbase
  let K := (M.select M.start (prefixList x (N + L + n))).length
  have hn₀ : N₀ ≤ N + n := by omega
  have hn := (hnormal (N + n) hn₀).2
  change 2 * (N + n) ≤ 2 * (B * blockCount x u (N + n)) + (N + n) at hn
  have hfreq : N + n ≤ 2 * (B * blockCount x u (N + n)) := by omega
  have hbridge := blockCount_le_wordOccurrences (fun i => x (N + i)) u n
  have hword := M.wordOccurrences_le_length_mul_select
    (M.run M.start (prefixList x N)) u hu hforce
    (M.run M.start (prefixList x N)) (Reaches.refl M _)
    (prefixList (fun i => x (N + i)) (n + L))
  have htail : (M.select (M.run M.start (prefixList x N))
      (prefixList (fun i => x (N + i)) (n + L))).length ≤ K := by
    dsimp [K]
    conv =>
      rhs
      rw [show N + L + n = N + (n + L) by omega, prefix_add,
        select_append, List.length_append]
    omega
  have hcount : blockCount x u (N + n) ≤ N + L * K := by
    calc
      blockCount x u (N + n) = blockCount x u N +
          blockCount (fun i => x (N + i)) u n := blockCount_add x u N n
      _ ≤ N + blockCount (fun i => x (N + i)) u n :=
        Nat.add_le_add_right (blockCount_le x u N) _
      _ ≤ N + wordOccurrences u (prefixList (fun i => x (N + i)) (n + L)) :=
        Nat.add_le_add_left hbridge N
      _ ≤ N + L * (M.select (M.run M.start (prefixList x N))
          (prefixList (fun i => x (N + i)) (n + L))).length :=
        Nat.add_le_add_left hword N
      _ ≤ N + L * K := Nat.add_le_add_left (Nat.mul_le_mul_left L htail) N
  have hbound : N + L + n ≤ D + A * K := by
    have h := Nat.le_trans hfreq (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left B hcount))
    dsimp [A, D]
    simp only [Nat.mul_add, Nat.mul_assoc] at h ⊢
    omega
  have hlarge : 2 * D ≤ N + L + n := by omega
  have hfinal : N + L + n ≤ 2 * (A * K) := by omega
  change N + L + n ≤ (2 * A + 1) * K
  apply Nat.le_trans hfinal
  simp only [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
  omega

end Agafonov.Selector

namespace Agafonov

/-- The integer positive-density formulation already guarantees infinite output. -/
theorem ProperOutput.infiniteOutput {α : Type u} {Q : Type v} {M : Selector α Q}
    {x : Nat → α} (h : ProperOutput M x) : M.InfiniteOutput x := by
  obtain ⟨c, hc, N, hN⟩ := h
  intro k
  refine ⟨N + c * k, ?_⟩
  have hb := hN (N + c * k) (Nat.le_add_right _ _)
  by_cases hk : k ≤ (M.select M.start (prefixList x (N + c * k))).length
  · exact hk
  · have hlt : (M.select M.start (prefixList x (N + c * k))).length < k := by omega
    have hmul := Nat.mul_lt_mul_of_pos_left hlt hc
    omega

end Agafonov
