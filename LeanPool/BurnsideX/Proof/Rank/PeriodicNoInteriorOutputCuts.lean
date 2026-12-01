/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PeriodicWinnerEndClass
public import LeanPool.BurnsideX.Proof.Rank.PeriodicInteriorLabelsPersistent

/-! # The actual periodic winner word when the ambient interior has no labels

The reference source fixes both boundary actions. Interior mark persistence
makes this one geometric case uniform in the exponent; old classification
then applies the existing literal fixed-context power theorem.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

theorem exists_periodic_no_interior_winner_template_sampled (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (a L R : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hnot : a ^ n ∉ (⋃ i ≤ r + 1, relators n i))
    (step : ℕ) (hStep : 0 < step) (Nbase : ℕ) (hbase : 15 ≤ Nbase)
    (hscan : ∀ N, Nbase ≤ N →
      FreeGroup.IsReduced (L.toWord ++ (List.replicate (step * N) a.toWord).flatten ++ R.toWord) ∧
        L * a ^ (step * N) * R ∈ canonicalWords n r ∧
          ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) (L * a ^ (step * N) * R))
    (hNoInterior : ∀ (P u Q : List (Fin m × Bool)) (b : FreeGroup (Fin m)) (K : ℕ),
      IsMaximalRankOccurrence n (r + 1) (L * a ^ (step * Nbase) * R) P u Q →
      b ^ n ∈ relators n (r + 1) → u <+: (List.replicate K b.toWord).flatten →
      78 * b.toWord.length ≤ u.length →
      ¬(L.toWord.length < P.length ∧ P.length + u.length < L.toWord.length + (step * Nbase) *
          a.toWord.length)) :
    ∃ P Q : FreeGroup (Fin m), ∃ Nseed : ℕ, Nbase ≤ Nseed ∧
      ∀ N, Nseed ≤ N → ∃ B : FreeGroup (Fin m),
        IsRankWinnerOutput n (r + 1) (L * a ^ (step * N) * R) B ∧
        B.toWord = P.toWord ++ (List.replicate (step * (N - Nseed)) a.toWord).flatten ++
            Q.toWord := by
  classical
  have hStepMul (k : ℕ) : k ≤ step * k := by
    have h := Nat.mul_le_mul_right k (show 1 ≤ step by omega)
    simpa only [Nat.one_mul] using h
  let A := L * a ^ (step * Nbase) * R
  obtain ⟨hRed, hA, hMuA⟩ := hscan Nbase le_rfl
  have hAword := toWord_mul_pow_mul_of_reduced L a R (step * Nbase) hRed
  have hprev' : ∀ i, i ≤ (r + 1) - 1 → RankConstructionHypotheses m n i triangles := by
    simpa only [Nat.add_sub_cancel] using hprev
  have hCore : ∀ i, i ≤ r → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hCore' : ∀ i, i ≤ (r + 1) - 1 → RankCoreHypotheses m n i triangles := by
    simpa only [Nat.add_sub_cancel] using hCore
  obtain ⟨J, lengths, cores, coreRoots, words, occ, roots, left, right, sideOcc, sideRoots,
    signedOcc, signedRoots, signedLeft, signedRight, sideCores, sideCoreRoots, cost,
    interacts, allowedLeft, allowedRight, minimum, corners, choice, hRun⟩ :=
    exists_rank_winner_run_succ m n hm hn hbound (r + 1) (by omega) triangles hprev' A hA hMuA
  have hNoRef (j : Fin J) : ¬(L.toWord.length < (occ ∅ j).1.length ∧
      (occ ∅ j).1.length + (occ ∅ j).2.1.length < L.toWord.length + (step * Nbase) *
          a.toWord.length) := by
    obtain ⟨hMax, hRel, _hLength, ⟨K, hFraction⟩, hLong, _hMeasure⟩ := hRun.original_mark j
    exact hNoInterior _ _ _ _ K hMax hRel hFraction hLong
  let leftMask := Finset.univ.filter (fun i : Fin J => choice i.val = true ∧
    (occ ∅ i).1.length + (occ ∅ i).2.1.length < L.toWord.length + 2 * a.toWord.length)
  let rightMask := Finset.univ.filter (fun i : Fin J => choice i.val = true ∧
    (occ ∅ i).2.2.length + (occ ∅ i).2.1.length < R.toWord.length + 2 * a.toWord.length)
  let X := words leftMask * A⁻¹
  let Y := A⁻¹ * words rightMask
  have hNotOld : a ^ n ∉ (⋃ i ≤ r, relators n i) := by
    rintro hOld
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hOld
    obtain ⟨hir, hai⟩ := Set.mem_iUnion.mp hi
    exact hnot (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨by omega, hai⟩⟩)
  have hOcc : ∃ W ∈ canonicalWords n r, (List.replicate 15 a.toWord).flatten <:+: W.toWord :=
    ⟨A, hA, (flatten_replicate_prefix a.toWord (hbase.trans (hStepMul Nbase))).isInfix.trans
        ⟨L.toWord, R.toWord, hAword.symm⟩⟩
  have hCan := isCyclicallyCanonical_of_power_occurrence a ha hNotOld hOcc
  obtain ⟨K, M₀, P₀, Q, hShape⟩ := canonical_power_shape_in_context
    m n hm hn hbound r hCore a ha hCan.cyclicallyReduced hNotOld hOcc (X * L) (R * Y)
  let Nseed := max Nbase (max M₀ K)
  have hSeedBase : Nbase ≤ Nseed := le_max_left _ _
  have hSeedM : M₀ ≤ Nseed := (le_max_left M₀ K).trans (le_max_right Nbase _)
  have hSeedK : K ≤ Nseed := (le_max_right M₀ K).trans (le_max_right Nbase _)
  let P := FreeGroup.mk (P₀.toWord ++ (List.replicate (step * Nseed - K) a.toWord).flatten)
  have hPRed : FreeGroup.IsReduced (P₀.toWord ++ (List.replicate (step * Nseed -
      K) a.toWord).flatten) := by
    have h := FreeGroup.isReduced_toWord (x := rankCanonicalForm n r ((X * L) * a ^ (step * Nseed)
        * (R * Y)))
    rw [hShape (step * Nseed) (hSeedM.trans (hStepMul Nseed))] at h
    exact h.left_of_append
  have hPWord : P.toWord = P₀.toWord ++ (List.replicate (step * Nseed - K) a.toWord).flatten :=
    FreeGroup.toWord_mk.trans hPRed.reduce_eq
  refine ⟨P, Q, Nseed, hSeedBase, ?_⟩
  intro N hN
  have hNB : Nbase ≤ N := hSeedBase.trans hN
  obtain ⟨hRedB, hB, hMuB⟩ := hscan N hNB
  let B₀ := L * a ^ (step * N) * R
  have hBword := toWord_mul_pow_mul_of_reduced L a R (step * N) hRedB
  obtain ⟨M, otherLengths, otherCores, otherCoreRoots, otherWords, otherOcc, otherRoots,
    otherLeft, otherRight, otherSideOcc, otherSideRoots, otherSignedOcc, otherSignedRoots,
    otherSignedLeft, otherSignedRight, otherSideCores, otherSideCoreRoots, otherCost,
    otherInteracts, otherAllowedLeft, otherAllowedRight, otherMinimum, otherCorners, otherChoice,
        hOtherRun⟩ :=
    exists_rank_winner_run_succ m n hm hn hbound (r + 1) (by omega) triangles hprev' B₀ hB hMuB
  have hNoOther (i : Fin M) : ¬(L.toWord.length < (otherOcc ∅ i).1.length ∧
      (otherOcc ∅ i).1.length + (otherOcc ∅ i).2.1.length < L.toWord.length + (step * N) *
          a.toWord.length) := by
    intro hInside
    obtain ⟨hMax, hRel, _hLength, ⟨Kpow, hFraction⟩, hLong, _hMeasure⟩ := hOtherRun.original_mark i
    obtain ⟨j, _phase, _hPhase, _hPhaseLe, _hBody, _hRoot, _hStart, _hShort, hLeft, hRight⟩ :=
      exists_rank_certification_interior_label_in_other_power hm hn hbound (by omega) hCore'
        hRun.family hA a ha hnot L.toWord R.toWord (step * Nbase) (hbase.trans (hStepMul Nbase))
            hAword B₀ (otherRoots ∅ i)
        (otherOcc ∅ i).1 (otherOcc ∅ i).2.1 (otherOcc ∅ i).2.2 L.toWord R.toWord (step * N) Kpow
        hBword hMax hRel hFraction hLong hInside.1 hInside.2
    exact hNoRef j ⟨hLeft, hRight⟩
  let T := Finset.univ.filter (fun i : Fin M => otherChoice i.val = true)
  let B := otherWords T
  have hOutput : IsRankWinnerOutput n (r + 1) B₀ B := by
    exact (isRankWinnerOutput_iff n (r + 1) B₀ B).mpr
      ⟨hB, hMuB, M, otherLengths, otherCores, otherCoreRoots, otherWords, otherOcc, otherRoots,
        otherLeft, otherRight, otherSideOcc, otherSideRoots, otherSignedOcc, otherSignedRoots,
        otherSignedLeft, otherSignedRight, otherSideCores, otherSideCoreRoots, otherCost,
        otherInteracts, otherAllowedLeft, otherAllowedRight, otherMinimum, otherCorners,
        otherChoice, hOtherRun, rfl⟩
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators (m := m) n i))
  have hClass := rank_no_interior_winner_old_quotient_eq
    (hm := hm) (hn := hn) (hbound := hbound) (hr := show 2 ≤ r + 1 by omega)
    (triangles := triangles) (hprev := hprev') (hRun := hRun) (hOtherRun := hOtherRun)
    (hA := hA) (hB := hB) (hMuA := hMuA) (hMuB := hMuB) (a := a) (ha := ha) (hnot := hnot)
    (P := L.toWord) (Q := R.toWord) (Npow := step * Nbase) (Mpow := step * N)
    (hNpow := hbase.trans (hStepMul Nbase)) (hMpow := hbase.trans (hNB.trans (hStepMul N)))
        (hAword := hAword) (hBword := hBword)
    (hNoInterior := hNoRef) (hOtherNoInterior := hNoOther)
  change f B = f (words leftMask) * (f A)⁻¹ * f B₀ * (f A)⁻¹ * f (words rightMask) at hClass
  have hFixedClass : f ((X * L) * a ^ (step * N) * (R * Y)) = f B := by
    rw [hClass]
    simp only [X, Y, B₀, map_mul, map_inv, mul_assoc]
  have hFixed : rankCanonicalForm n r ((X * L) * a ^ (step * N) * (R * Y)) = B :=
    ((hCore r le_rfl).classify _ _).mpr hFixedClass |>.trans
      ((hCore r le_rfl).fixed B (hOtherRun.family.stage T).canonical)
  refine ⟨B, hOutput, ?_⟩
  rw [← hFixed, hShape (step * N) (hSeedM.trans (hN.trans (hStepMul N))), hPWord]
  have hIndexSplit : step * N = step * Nseed + step * (N - Nseed) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hN]
  have hSplit : step * N - K = (step * Nseed - K) + step * (N - Nseed) := by
    have hSeedK' := hSeedK.trans (hStepMul Nseed)
    omega
  rw [hSplit, List.replicate_add, List.flatten_append]
  simp only [List.append_assoc]

end BurnsideX.Proof
