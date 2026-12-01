/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PeriodicWinnerPrefixGaps

/-! # Concatenating actual consecutive periodic winner gaps -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

theorem exists_rank_winner_periodic_final_prefix_chain (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hr : 2 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r - 1 → RankConstructionHypotheses m n i triangles)
    (A : FreeGroup (Fin m))
    (N : ℕ)
    (lengths : Fin N → ℕ)
    (cores : Fin N → List (Fin m × Bool)) (coreRoots : Fin N → FreeGroup (Fin m))
    (words : Finset (Fin N) → FreeGroup (Fin m))
    (familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool))
    (sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool))
    (sideCores : Fin N → Bool → List (Fin m × Bool))
    (sideCoreRoots : Fin N → Bool → FreeGroup (Fin m))
    (cost : Fin N → Bool → Bool → Bool → ℚ)
    (interacts : Fin N → Fin N → Prop)
    (allowedLeft allowedRight : Fin N → Bool → Prop)
    (minimum : Fin N → Bool → Bool × Bool)
    (corners : Fin N → Bool → Finset (Fin N))
    (choice : ℕ → Bool)
    (hRun : RankWinnerRunHypotheses m n r N A lengths cores coreRoots words familyOcc familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice)
    (hA : A ∈ canonicalWords n (r - 1))
    (a L R : FreeGroup (Fin m)) (Npow : ℕ) (hNpow : 15 ≤ Npow)
    (ha : IsPrimitive a) (hnot : a ^ n ∉ (⋃ i ≤ r, relators n i))
    (hAword : A.toWord = L.toWord ++ (List.replicate Npow a.toWord).flatten ++ R.toWord)
    (q phase count : ℕ) (hQ : 9 ≤ q) (hRoom : q + count + 20 ≤ Npow)
    (hPhase : 0 < phase) (hPhaseLe : phase ≤ a.toWord.length)
    (j : Fin (count + 2) → Fin N)
    (hStart : ∀ i, (familyOcc ∅ (j i)).1.length =
      L.toWord.length + (q + i.val) * a.toWord.length + phase)
    (hShort : ∀ i, (familyOcc ∅ (j i)).2.1.length < 2 * a.toWord.length)
    (T : Finset (Fin N)) (hSelected : ∀ i : Fin N, i ∈ T ↔ choice i.val = true) :
    ∃ G : List (Fin m × Bool), ∀ i : Fin (count + 2),
      (signedOcc T (j i)).1 = (signedOcc T (j 0)).1 ++ (List.replicate i.val G).flatten := by
  classical
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun hz => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz))
  have hj : StrictMono j := by
    intro i k hik
    apply hRun.family.ordered.lt_iff_lt.mp
    rw [hStart i, hStart k]
    have hMul := Nat.mul_lt_mul_of_pos_right (show q + i.val < q + k.val by omega) hapos
    omega
  have hFinalOrder : StrictMono (fun i => (signedOcc T (j i)).1.length) :=
    (hRun.signed.ordered T).comp hj
  have hFinalWord (i : Fin (count + 2)) :
      (words T).toWord = (signedOcc T (j i)).1 ++
        (signedOcc T (j i)).2.1 ++ (signedOcc T (j i)).2.2 :=
    ((isMaximalRankOccurrence_iff n r (words T) _ _ _).mp (hRun.signed.side T (j i)).maximal).2.1
  have hPrefix (i : Fin (count + 2)) : (signedOcc T (j i)).1 <+: (words T).toWord :=
    ⟨(signedOcc T (j i)).2.1 ++ (signedOcc T (j i)).2.2,
      by simpa only [List.append_assoc] using (hFinalWord i).symm⟩
  have hAppend (i : ℕ) (hi : i ≤ count) :
      (signedOcc T (j ⟨i + 1, by omega⟩)).1 =
        (signedOcc T (j ⟨i, by omega⟩)).1 ++
          (signedOcc T (j ⟨i + 1, by omega⟩)).1.drop (signedOcc T (j ⟨i, by omega⟩)).1.length := by
    obtain ⟨G, hG⟩ := List.prefix_of_prefix_length_le
      (hPrefix ⟨i, by omega⟩) (hPrefix ⟨i + 1, by omega⟩)
      (hFinalOrder (show (⟨i, by omega⟩ : Fin (count + 2)) < ⟨i + 1, by omega⟩ from
          Nat.lt_succ_self i)).le
    rw [← hG, List.drop_left]
  have hGapStep (i : ℕ) (hi : i < count) :
      (signedOcc T (j ⟨i + 1, by omega⟩)).1.drop (signedOcc T (j ⟨i, by omega⟩)).1.length =
        (signedOcc T (j ⟨i + 2, by omega⟩)).1.drop (signedOcc T (j ⟨i + 1,
            by omega⟩)).1.length := by
    have hPosition := hStart ⟨i, by omega⟩
    have hEndShort := hShort ⟨i, by omega⟩
    have hRoomMul := Nat.mul_le_mul_right a.toWord.length hRoom
    have hIMul := Nat.mul_le_mul_right a.toWord.length (show i + 1 ≤ count by omega)
    have hLeftMul := Nat.mul_le_mul_right a.toWord.length (show 8 < q + i by omega)
    have hN12 : (Npow - 12) * a.toWord.length + 12 * a.toWord.length = Npow * a.toWord.length := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 12 ≤ Npow)]
    simp only [Nat.add_mul, Nat.one_mul] at hPosition hRoomMul hIMul hLeftMul
    obtain ⟨next, nextNext, hNext, hNextNext, _hBody, _hBodyNext, _hRoot, _hRootNext, hGap,
        _hBalance⟩ :=
      exists_rank_winner_periodic_final_prefix_gaps
        (hm := hm) (hn := hn) (hbound := hbound) (hr := hr) (triangles := triangles)
            (hprev := hprev)
        (hRun := hRun) (hA := hA) (a := a) (L := L) (R := R) (Npow := Npow) (hNpow := hNpow)
        (ha := ha) (hnot := hnot) (hAword := hAword) (j := j ⟨i, by omega⟩)
        (q := q + i) (phase := phase) (hPhase := hPhase) (hPhaseLe := hPhaseLe)
        (hStart := hStart ⟨i, by omega⟩) (hDeepLeft := by omega) (hDeepRight := by omega)
        (T := T) (hSelected := hSelected)
    have hNextEq : next = j ⟨i + 1, by omega⟩ := hRun.family.ordered.injective (by
      rw [hStart ⟨i + 1, by omega⟩]
      have hPosition' := hStart ⟨i, by omega⟩
      simp only [Nat.add_mul, Nat.one_mul] at hPosition' ⊢
      omega)
    have hNextNextEq : nextNext = j ⟨i + 2, by omega⟩ := hRun.family.ordered.injective (by
      rw [hNextEq, hStart ⟨i + 1, by omega⟩] at hNextNext
      rw [hStart ⟨i + 2, by omega⟩]
      simp only [Nat.add_mul, Nat.one_mul] at hNextNext ⊢
      omega)
    simpa only [hNextEq, hNextNextEq] using hGap
  let G := (signedOcc T (j 1)).1.drop (signedOcc T (j 0)).1.length
  have hGap (i : ℕ) (hi : i ≤ count) :
      (signedOcc T (j ⟨i + 1, by omega⟩)).1.drop (signedOcc T (j ⟨i, by omega⟩)).1.length = G := by
    induction i with
    | zero => rfl
    | succ i ih =>
      exact (hGapStep i (by omega)).symm.trans (ih (by omega))
  have hChain (i : ℕ) (hi : i ≤ count + 1) :
      (signedOcc T (j ⟨i, by omega⟩)).1 =
        (signedOcc T (j 0)).1 ++ (List.replicate i G).flatten := by
    induction i with
    | zero =>
      have hz : (⟨0, by omega⟩ : Fin (count + 2)) = 0 := Fin.ext (by simp)
      simp only [hz, List.replicate_zero, List.flatten_nil, List.append_nil]
    | succ i ih =>
      rw [hAppend i (by omega), hGap i (by omega), ih (by omega),
        List.replicate_succ', List.flatten_append, List.flatten_singleton, List.append_assoc]
  exact ⟨G, fun i => hChain i.val (by have := i.isLt; omega)⟩

end BurnsideX.Proof
