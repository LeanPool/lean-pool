/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.StableMiddle

/-! # A family member's turn separates the remaining members on its two sides -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The middle member's stable bound pays for whichever of the two outside
members actually interact with it. This constructs isolated output neighbours
with their respective old outside endpoints in the fixed turn output B. -/
theorem exists_isolated_family_neighbours_after_middle_turn {ι : Type*} [LinearOrder ι]
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ s, s ≤ r - 1 → RankCoreHypotheses m n s triangles)
    {E : ι → ι → Prop} [DecidableRel E] {S : Finset ι} {lengths : ι → ℕ}
    {cores : ι → List (Fin m × Bool)} {coreRoots : ι → FreeGroup (Fin m)}
    {A : FreeGroup (Fin m)}
    {occ : ι → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {roots : ι → FreeGroup (Fin m)} {leftCaps rightCaps : ι → List (Fin m × Bool)}
    (h : RankTurnFamilyHypotheses m n r E S lengths cores coreRoots A occ roots leftCaps rightCaps)
    (i j k : ι) (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hji : j < i) (hik : i < k)
    (B : FreeGroup (Fin m)) (hB : B = rankCanonicalForm n (r - 1)
      (FreeGroup.mk (occ i).1 * (roots i ^ n)⁻¹ * FreeGroup.mk (occ i).2.1 * FreeGroup.mk
          (occ i).2.2)) :
    ∃ y z : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
      IsRankIsolatedToRight n r B y z ∧ y.1 = (occ j).1 ∧ z.2.2 = (occ k).2.2 := by
  classical
  let leftCount : ℕ := if E i j then 1 else 0
  let rightCount : ℕ := if E i k then 1 else 0
  let count := leftCount + rightCount
  let l := 16 * leftCount * (roots i).toWord.length
  let t := 16 * rightCount * (roots i).toWord.length
  have hcount : count ≤ (S.filter (E i)).card := by
    by_cases hej : E i j <;> by_cases hek : E i k
    · have htwo : 1 < (S.filter (E i)).card := Finset.one_lt_card.mpr
        ⟨j, Finset.mem_filter.mpr ⟨hj, hej⟩, k, Finset.mem_filter.mpr ⟨hk, hek⟩, ne_of_lt
            (lt_trans hji hik)⟩
      simp only [count, leftCount, rightCount, ite_eq_left hej, ite_eq_left hek]
      omega
    · have hone : 0 < (S.filter (E i)).card := Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj,
        hej⟩⟩
      simp only [count, leftCount, rightCount, ite_eq_left hej, ite_eq_right hek]
      omega
    · have hone : 0 < (S.filter (E i)).card := Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨hk,
        hek⟩⟩
      simp only [count, leftCount, rightCount, ite_eq_right hej, ite_eq_left hek]
      omega
    · simp only [count, leftCount, rightCount, ite_eq_right hej, ite_eq_right hek]
      omega
  have hcount₂ : count ≤ 2 := hcount.trans (h.degree_bound i hi)
  have hupper : (occ i).2.1.length ≤ (n - (60 + 31 * count)) * (roots i).toWord.length := by
    rw [h.period_length i hi]
    exact (h.upper i hi).trans (Nat.mul_le_mul_right (lengths i) (by omega))
  have hleft : (l = 0 ∧ ∃ M : List (Fin m × Bool), ∃ d : FreeGroup (Fin m),
        d ^ n ∈ relators n r ∧ (occ i).1 = (occ j).1 ++ (occ j).2.1 ++ M ∧
        (occ j).2.2 = M ++ (occ i).2.1 ++ (occ i).2.2 ∧ (List.replicate 15 d.toWord).flatten <:+:
            M) ∨
      (l = 16 * (roots i).toWord.length ∧ 47 * (roots j).toWord.length ≤ (occ j).2.1.length) := by
    by_cases hej : E i j
    · exact Or.inr ⟨by simp only [l, leftCount, ite_eq_left hej, Nat.mul_one],
        h.fortyseven_periods_of_adj hi hj hej⟩
    · have hnot : ¬E j i := fun hji' => hej (h.symmetric j i hji')
      obtain ⟨_, _, M, d, hd, hL, hR, hgap⟩ :=
        (isRankIsolatedToRight_iff n r A (occ j) (occ i)).mp (h.separated j hj i hi hji hnot)
      exact Or.inl ⟨by simp only [l, leftCount, ite_eq_right hej, Nat.mul_zero, Nat.zero_mul], M,
          d, hd, hL, hR, hgap⟩
  have hright : (t = 0 ∧ ∃ M : List (Fin m × Bool), ∃ d : FreeGroup (Fin m),
        d ^ n ∈ relators n r ∧ (occ k).1 = (occ i).1 ++ (occ i).2.1 ++ M ∧
        (occ i).2.2 = M ++ (occ k).2.1 ++ (occ k).2.2 ∧ (List.replicate 15 d.toWord).flatten <:+:
            M) ∨
      (t = 16 * (roots i).toWord.length ∧ 47 * (roots k).toWord.length ≤ (occ k).2.1.length) := by
    by_cases hek : E i k
    · exact Or.inr ⟨by simp only [t, rightCount, ite_eq_left hek, Nat.mul_one],
        h.fortyseven_periods_of_adj hi hk hek⟩
    · obtain ⟨_, _, M, d, hd, hL, hR, hgap⟩ :=
        (isRankIsolatedToRight_iff n r A (occ i) (occ k)).mp (h.separated i hi k hk hik hek)
      exact Or.inl ⟨by simp only [t, rightCount, ite_eq_right hek, Nat.mul_zero, Nat.zero_mul], M,
          d, hd, hL, hR, hgap⟩
  have hloss : l + t = 16 * count * (roots i).toWord.length := by
    dsimp only [l, t, count]
    ring
  obtain ⟨Kj, hpj⟩ := h.fractional j hj
  obtain ⟨Ki, hpi⟩ := h.fractional i hi
  obtain ⟨Kk, hpk⟩ := h.fractional k hk
  obtain ⟨C, uj, Rj, Lk, uk, M, d, _, hC, hnewj, hnewk, hL, hR, hd, _, hgap⟩ :=
    exists_stable_middle_turn_with_isolating_gap m n hm hn hbound r hr hprev A (roots j) (roots i)
        (roots k)
      h.canonical (h.relator j hj) (h.relator i hi) (h.relator k hk)
      (occ j).1 (occ j).2.1 (occ j).2.2 (occ i).1 (occ i).2.1 (occ i).2.2 (occ k).1 (occ k).2.1
          (occ k).2.2
      Kj Ki Kk count 15 l t (h.maximal j hj) (h.maximal i hi) (h.maximal k hk) hpj hpi hpk
      (h.ordered j hj i hi hji) (h.ordered i hi k hk hik) (h.sixteen_periods hi) hupper hcount₂
      hleft hright hloss (by omega) (by omega)
  have hCB : C = B := hC.trans hB.symm
  rw [hCB] at hnewj hnewk
  exact ⟨((occ j).1, uj, Rj), (Lk, uk, (occ k).2.2),
    (isRankIsolatedToRight_iff n r B _ _).mpr ⟨hnewj, hnewk, M, d, hd, hL, hR, hgap⟩, rfl, rfl⟩

end BurnsideX.Proof
