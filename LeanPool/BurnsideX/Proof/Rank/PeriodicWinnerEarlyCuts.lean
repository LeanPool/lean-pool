/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PeriodicWinnerPrefixSides

/-! # An actual periodic side at a common early boundary

The owner and the immediate successor are constructed from actual periodic
translations. Thus the completed prefix, body and aligned root are fixed
before the exponent or the remote suffix varies.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

theorem exists_rank_winner_matching_early_periodic_side (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (A B : FreeGroup (Fin m))
    (N M : ℕ)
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
    (otherLengths : Fin M → ℕ)
    (otherCores : Fin M → List (Fin m × Bool)) (otherCoreRoots : Fin M → FreeGroup (Fin m))
    (otherWords : Finset (Fin M) → FreeGroup (Fin m))
    (otherFamilyOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (otherFamilyRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m))
    (otherFamilyLeft otherFamilyRight : Finset (Fin M) → Fin M → List (Fin m × Bool))
    (otherSideOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (otherSideRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m))
    (otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m))
    (otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool))
    (otherSideCores : Fin M → Bool → List (Fin m × Bool))
    (otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m))
    (otherCost : Fin M → Bool → Bool → Bool → ℚ)
    (otherInteracts : Fin M → Fin M → Prop)
    (otherAllowedLeft otherAllowedRight : Fin M → Bool → Prop)
    (otherMinimum : Fin M → Bool → Bool × Bool)
    (otherCorners : Fin M → Bool → Finset (Fin M))
    (choice otherChoice : ℕ → Bool)
    (hRun : RankWinnerRunHypotheses m n (r + 1) N A lengths cores coreRoots words familyOcc
        familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice)
    (hOtherRun : RankWinnerRunHypotheses m n (r + 1) M B otherLengths otherCores otherCoreRoots
        otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
          otherSignedLeft otherSignedRight
      otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
          otherAllowedRight otherMinimum otherCorners otherChoice)
    (a L R S : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hacyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (hnot : a ^ n ∉ (⋃ i ≤ r + 1, relators n i))
    (Npow Mpow q phase : ℕ) (hNpow : q + 20 ≤ Npow) (hMpow : q + 20 ≤ Mpow)
    (hAword : A.toWord = L.toWord ++ (List.replicate Npow a.toWord).flatten ++ R.toWord)
    (hBword : B.toWord = L.toWord ++ (List.replicate Mpow a.toWord).flatten ++ S.toWord)
    (j : Fin N) (hPhase : 0 < phase) (hPhaseLe : phase ≤ a.toWord.length)
    (hStart : (familyOcc ∅ j).1.length = L.toWord.length + q * a.toWord.length + phase)
    (hShort : (familyOcc ∅ j).2.1.length < 2 * a.toWord.length)
    (T : Finset (Fin N)) (U : Finset (Fin M))
    (hSelected : ∀ i : Fin N, i ∈ T ↔ choice i.val = true)
    (hOtherSelected : ∀ i : Fin M, i ∈ U ↔ otherChoice i.val = true) :
    ∃ otherJ : Fin M, otherJ.val = j.val ∧
      (otherFamilyOcc ∅ otherJ).1.length = (familyOcc ∅ j).1.length ∧
      (otherFamilyOcc ∅ otherJ).2.1 = (familyOcc ∅ j).2.1 ∧
      otherFamilyRoots ∅ otherJ = familyRoots ∅ j ∧
      choice j.val = otherChoice otherJ.val ∧
      (signedOcc T j).1 = (otherSignedOcc U otherJ).1 ∧
      (signedOcc T j).2.1 = (otherSignedOcc U otherJ).2.1 ∧
      signedRoots T j = otherSignedRoots U otherJ := by
  classical
  have hCore : ∀ i, i ≤ (r + 1) - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i (by omega)).toRankCoreHypotheses
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun hz => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz))
  have hNB := Nat.mul_le_mul_right a.toWord.length hNpow
  have hMB := Nat.mul_le_mul_right a.toWord.length hMpow
  simp only [Nat.add_mul] at hNB hMB
  have hInsideLeft : L.toWord.length < (familyOcc ∅ j).1.length := by omega
  have hInsideRight : (familyOcc ∅ j).1.length + (familyOcc ∅ j).2.1.length <
      L.toWord.length + Npow * a.toWord.length := by omega
  have hOffset : (familyOcc ∅ j).1.length - L.toWord.length = q * a.toWord.length +
      phase := by omega
  have hResidue (k : ℕ) : ((familyOcc ∅ j).1.length - L.toWord.length) % a.toWord.length =
      ((q + k) * a.toWord.length + phase) % a.toWord.length := by
    rw [hOffset]
    simp only [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod]
  obtain ⟨owner, hOwnerBody, _hOwnerRoot, _hOwnerLength, hOwnerStart⟩ :=
    exists_certification_original_label_at_periodic_position hm hn hbound hCore hRun.family
      a L.toWord R.toWord Npow hAword j hInsideLeft hInsideRight
      ((q + 10) * a.toWord.length + phase) (by omega)
      (by simp only [Nat.add_mul]; omega) (hResidue 10)
  obtain ⟨next, _hNextBody, _hNextRoot, _hNextLength, hNextStart⟩ :=
    exists_certification_original_label_at_periodic_position hm hn hbound hCore hRun.family
      a L.toWord R.toWord Npow hAword j hInsideLeft hInsideRight
      ((q + 1) * a.toWord.length + phase) (by omega)
      (by simp only [Nat.add_mul]; omega) (hResidue 1)
  have hjNext : j < next := hRun.family.ordered.lt_iff_lt.mp (by
    simp only [Nat.add_mul, Nat.one_mul] at hNextStart
    omega)
  have hNextOwner : next < owner := hRun.family.ordered.lt_iff_lt.mp (by
    simp only [Nat.add_mul, Nat.one_mul] at hNextStart hOwnerStart
    omega)
  have hjOwner : j < owner := hjNext.trans hNextOwner
  let immediate : Fin N := ⟨j.val + 1, by
    have := next.isLt
    change j.val < next.val at hjNext
    omega⟩
  have hImmediateNext : immediate ≤ next := by change j.val + 1 ≤ next.val; exact hjNext
  have hImmediateOwner : immediate < owner := hImmediateNext.trans_lt hNextOwner
  let common := L.toWord ++ (List.replicate (q + 13) a.toWord).flatten
  let oldTail := (List.replicate (Npow - (q + 13)) a.toWord).flatten ++ R.toWord
  let newTail := (List.replicate (Mpow - (q + 13)) a.toWord).flatten ++ S.toWord
  let P := L.toWord ++ (List.replicate (q + 3) a.toWord).flatten
  have hSplit (D k : ℕ) (hk : k ≤ D) :
      (List.replicate D a.toWord).flatten =
        (List.replicate k a.toWord).flatten ++ (List.replicate (D - k) a.toWord).flatten := by
    rw [← List.flatten_append, ← List.replicate_add, Nat.add_sub_of_le hk]
  have hCommonA : A.toWord = common ++ oldTail := by
    simpa only [common, oldTail, hSplit Npow (q + 13) (by omega), List.append_assoc] using hAword
  have hCommonB : B.toWord = common ++ newTail := by
    simpa only [common, newTail, hSplit Mpow (q + 13) (by omega), List.append_assoc] using hBword
  have hPower : A.toWord = P ++ (List.replicate (Npow - (q + 3)) a.toWord).flatten ++ R.toWord := by
    simpa only [P, hSplit Npow (q + 3) (by omega), List.append_assoc] using hAword
  have hOwnerFits : (familyOcc ∅ owner).1.length + (familyOcc ∅ owner).2.1.length <
      common.length := by
    rw [hOwnerBody, hOwnerStart]
    simp only [common, List.length_append, PowerRemainder.length_flatten_replicate, Nat.add_mul]
    omega
  have hOwnerLate : P.length + 4 * a.toWord.length < (familyOcc ∅ owner).1.length := by
    rw [hOwnerStart]
    simp only [P, List.length_append, PowerRemainder.length_flatten_replicate, Nat.add_mul]
    omega
  have hReferenceLeft : P.length < (familyOcc ∅ owner).1.length := by omega
  have hReferenceRight : (familyOcc ∅ owner).1.length + (familyOcc ∅ owner).2.1.length <
      P.length + (Npow - (q + 3)) * a.toWord.length := by
    have hCopies : (q + 3) * a.toWord.length + (Npow - (q + 3)) * a.toWord.length =
        Npow * a.toWord.length := by rw [← Nat.add_mul, Nat.add_sub_of_le (by omega : q + 3 ≤ Npow)]
    rw [hOwnerBody, hOwnerStart]
    simp only [P, List.length_append, PowerRemainder.length_flatten_replicate]
    simp only [Nat.add_mul] at hOwnerStart hCopies ⊢
    omega
  obtain ⟨hKM, hSide⟩ := rank_winner_final_side_before_periodic_common_cut_eq
    (hm := hm) (hn := hn) (hbound := hbound) (hr := hr) (triangles := triangles) (hprev := hprev)
    (hRun := hRun) (hOtherRun := hOtherRun) (a := a) (ha := ha) (hacyc := hacyc) (hnot := hnot)
    (P := P) (Q := R.toWord) (common := common) (oldTail := oldTail) (newTail := newTail)
    (D := Npow - (q + 3)) (hD := by omega) (hPower := hPower) (hA := hCommonA) (hB := hCommonB)
    (owner := owner) (reference := owner) (hOwnerFits := hOwnerFits) (hOwnerLate := hOwnerLate)
    (hReferenceLeft := hReferenceLeft) (hReferenceRight := hReferenceRight)
    (hReferenceShort := by simpa only [hOwnerBody] using hShort)
    (T := T) (U := U) (hSelected := hSelected) (hOtherSelected := hOtherSelected)
  let jj : Fin owner.val := ⟨j.val, hjOwner⟩
  let kk : Fin owner.val := ⟨immediate.val, hImmediateOwner⟩
  have hKN : owner.val + 1 ≤ N := by have := owner.isLt; omega
  have hJCast : Fin.castLE hKN jj.castSucc = j := Fin.ext rfl
  have hKCast : Fin.castLE hKN kk.castSucc = immediate := Fin.ext rfl
  have hEarly : (familyOcc ∅ j).1.length ≤ P.length := by
    rw [hStart]
    simp only [P, List.length_append, PowerRemainder.length_flatten_replicate, Nat.add_mul]
    omega
  have hNextEarly : (familyOcc ∅ immediate).1.length ≤ P.length := by
    have hLe := hRun.family.ordered.monotone hImmediateNext
    rw [hNextStart] at hLe
    simp only [P, List.length_append, PowerRemainder.length_flatten_replicate, Nat.add_mul,
        Nat.one_mul] at hLe ⊢
    omega
  have hSideResult := hSide jj kk (by simpa only [hJCast] using hEarly) rfl
    (by simpa only [hKCast] using hNextEarly)
  rw [hJCast] at hSideResult
  let otherJ := Fin.castLE hKM jj.castSucc
  have hJFits : (familyOcc ∅ j).1.length + (familyOcc ∅ j).2.1.length < common.length := by
    rw [hStart]
    simp only [common, List.length_append, PowerRemainder.length_flatten_replicate, Nat.add_mul]
    omega
  obtain ⟨matchedJ, _tail, hValue, _hCommon, _hTail, hMatched, hRoot, _hLength⟩ :=
    rank_original_label_value_in_common_prefix hRun.family hOtherRun.family hm hn hbound hCore
      common oldTail newTail hCommonA hCommonB j hJFits
  have hIdent : matchedJ = otherJ := Fin.ext hValue
  refine ⟨otherJ, rfl, ?_, ?_, ?_, hSideResult⟩
  · rw [← hIdent, hMatched]
  · exact congrArg (fun z => z.2.1) (hIdent ▸ hMatched)
  · exact hIdent ▸ hRoot

end BurnsideX.Proof
