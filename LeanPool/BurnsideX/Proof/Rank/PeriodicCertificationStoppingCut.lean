/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PeriodicCertificationCoveredScan

/-! # The actual scan stops by the fourth subsequent physical period -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Retain a genuine periodic original beyond the terminal scan index.
Four full interior translates are impossible, so the terminal starts by the
fourth physical period. The short reference is an actual complete-family
mark; no arbitrary eligible sentinel or output-window assumption is used. -/
theorem exists_periodic_original_label_beyond_scan_stopping_cut
    {m n r J : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    {A : FreeGroup (Fin m)} {E : Fin J → Fin J → Prop} [DecidableRel E]
    {lengths : Fin J → ℕ} {cores : Fin J → List (Fin m × Bool)}
    {coreRoots : Fin J → FreeGroup (Fin m)}
    {words : Finset (Fin J) → FreeGroup (Fin m)}
    {familyOcc sideOcc signedOcc : Finset (Fin J) → Fin J →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots signedRoots : Finset (Fin J) → Fin J → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin J) → Fin J → List (Fin m × Bool)}
    {sideCores : Fin J → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin J → Bool → FreeGroup (Fin m)}
    (hFamily : RankCertificationFamilyHypotheses m n r J A E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hNarrow : ∀ p : Fin J, (familyOcc ∅ p).2.1.length ≤ (n - 123) * lengths p)
    (hSigned : RankCertificationSignedFamilyHypotheses m n r J E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    {cost : Fin J → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n J lengths signedOcc cost)
    {start t : ℕ} {hstart : start + 1 < J} {own : Bool}
    {g : ℕ → Bool} {mask : Finset (Fin J)} {T : FreeGroup (Fin m)}
    (hScan : RankCertificationScanWordHypotheses m n r J lengths words signedOcc signedRoots
      start t hstart own
      (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence q then 31 else 0) g mask T)
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hacyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (hnot : a ^ n ∉ (⋃ k ≤ r, relators n k))
    (P Q : List (Fin m × Bool)) (N : ℕ) (hN : 6 ≤ N)
    (hword : A.toWord = P ++ (List.replicate N a.toWord).flatten ++ Q)
    (reference : Fin J)
    (hLeft : P.length < (familyOcc ∅ reference).1.length)
    (hRight : (familyOcc ∅ reference).1.length + (familyOcc ∅ reference).2.1.length <
      P.length + N * a.toWord.length)
    (hShort : (familyOcc ∅ reference).2.1.length < 2 * a.toWord.length)
    (hOrigin : (familyOcc ∅ ⟨start, by have := hScan.end_bound; omega⟩).1.length ≤ P.length) :
    ∃ far : Fin J,
      (familyOcc ∅ far).2.1 = (familyOcc ∅ reference).2.1 ∧
      familyRoots ∅ far = familyRoots ∅ reference ∧ lengths far = lengths reference ∧
      (familyOcc ∅ far).1.length ≤ P.length + 4 * a.toWord.length ∧
      (⟨start + t, hScan.end_bound⟩ : Fin J) ≤ far := by
  classical
  have hBound := hScan.end_bound
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun hz => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz))
  let phase := ((familyOcc ∅ reference).1.length - P.length) % a.toWord.length
  let q := if phase = 0 then a.toWord.length else phase
  have hPhase : phase < a.toWord.length := Nat.mod_lt _ hapos
  have hqPositive : 0 < q := by
    dsimp only [q]
    split_ifs <;> omega
  have hqLe : q ≤ a.toWord.length := by
    dsimp only [q]
    split_ifs <;> omega
  have hqMod : phase = q % a.toWord.length := by
    dsimp only [q]
    split_ifs with hZero
    · simp only [hZero, Nat.mod_self]
    · exact (Nat.mod_eq_of_lt hPhase).symm
  have hFirstPhase : ((familyOcc ∅ reference).1.length - P.length) % a.toWord.length =
      q % a.toWord.length := hqMod
  have hFarPhase : ((familyOcc ∅ reference).1.length - P.length) % a.toWord.length =
      (q + 3 * a.toWord.length) % a.toWord.length := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.mul_zero, Nat.zero_mod, Nat.add_zero,
      Nat.mod_mod]
    exact hqMod
  have hCopies : 6 * a.toWord.length ≤ N * a.toWord.length :=
    Nat.mul_le_mul_right _ hN
  obtain ⟨first, hFirstBody, _hFirstRoot, _hFirstLength, hFirstStart⟩ :=
    exists_certification_original_label_at_periodic_position hm hn hbound hprev hFamily
      a P Q N hword reference hLeft hRight q hqPositive (by omega) hFirstPhase
  obtain ⟨far, hFarBody, hFarRoot, hFarLength, hFarStart⟩ :=
    exists_certification_original_label_at_periodic_position hm hn hbound hprev hFamily
      a P Q N hword reference hLeft hRight (q + 3 * a.toWord.length)
      (by omega) (by omega) hFarPhase
  have hFirstInterior : start < first.val := by
    have hPhysical : (familyOcc ∅ ⟨start, by omega⟩).1.length <
        (familyOcc ∅ first).1.length := by omega
    exact hFamily.ordered.lt_iff_lt.mp hPhysical
  have hStop : (⟨start + t, hBound⟩ : Fin J) ≤ far := by
    by_contra hBeyond
    have hFarInterior : far.val < start + t := lt_of_not_ge hBeyond
    exact rank_certification_scan_false_of_two_covered_periodic_anchors
      hm hn hbound hr hprev hFamily hNarrow hSigned hTables hScan a ha hacyc hnot P Q N hN hword
      first far hFirstInterior hFarInterior (hFarBody.trans hFirstBody.symm)
      (by omega) (by omega) (by rw [hFarBody]; omega) hOrigin
  exact ⟨far, hFarBody, hFarRoot, hFarLength, by omega, hStop⟩

/-- An early scan origin needs only one actual interior reference, anywhere
in the power. Use the checked stopping bound, then take a fixed fifth-phase
copy directly from that reference. In particular the reference need not lie
before the scanned label, and no new stopping argument is needed. -/
theorem exists_periodic_original_successor_after_scan_of_early_origin
    {m n r J : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    {A : FreeGroup (Fin m)} {E : Fin J → Fin J → Prop} [DecidableRel E]
    {lengths : Fin J → ℕ} {cores : Fin J → List (Fin m × Bool)}
    {coreRoots : Fin J → FreeGroup (Fin m)}
    {words : Finset (Fin J) → FreeGroup (Fin m)}
    {familyOcc sideOcc signedOcc : Finset (Fin J) → Fin J →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots signedRoots : Finset (Fin J) → Fin J → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin J) → Fin J → List (Fin m × Bool)}
    {sideCores : Fin J → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin J → Bool → FreeGroup (Fin m)}
    (hFamily : RankCertificationFamilyHypotheses m n r J A E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hNarrow : ∀ p : Fin J, (familyOcc ∅ p).2.1.length ≤ (n - 123) * lengths p)
    (hSigned : RankCertificationSignedFamilyHypotheses m n r J E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    {cost : Fin J → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n J lengths signedOcc cost)
    {start t : ℕ} {hstart : start + 1 < J} {own : Bool}
    {g : ℕ → Bool} {mask : Finset (Fin J)} {T : FreeGroup (Fin m)}
    (hScan : RankCertificationScanWordHypotheses m n r J lengths words signedOcc signedRoots
      start t hstart own
      (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence q then 31 else 0) g mask T)
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hacyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (hnot : a ^ n ∉ (⋃ k ≤ r, relators n k))
    (P Q : List (Fin m × Bool)) (N : ℕ) (hN : 15 ≤ N)
    (hword : A.toWord = P ++ (List.replicate N a.toWord).flatten ++ Q)
    (reference : Fin J)
    (hLeft : P.length < (familyOcc ∅ reference).1.length)
    (hRight : (familyOcc ∅ reference).1.length + (familyOcc ∅ reference).2.1.length <
      P.length + N * a.toWord.length)
    (hShort : (familyOcc ∅ reference).2.1.length < 2 * a.toWord.length)
    (hOrigin : (familyOcc ∅ ⟨start, by have := hScan.end_bound; omega⟩).1.length ≤ P.length) :
    ∃ next : Fin J,
      start + t < next.val ∧
      (familyOcc ∅ next).2.1 = (familyOcc ∅ reference).2.1 ∧
      familyRoots ∅ next = familyRoots ∅ reference ∧ lengths next = lengths reference ∧
      (familyOcc ∅ next).1.length + (familyOcc ∅ next).2.1.length <
        P.length + 7 * a.toWord.length := by
  classical
  obtain ⟨far, _hFarBody, _hFarRoot, _hFarLength, hFarStart, hStop⟩ :=
    exists_periodic_original_label_beyond_scan_stopping_cut hm hn hbound hr hprev
      hFamily hNarrow hSigned hTables hScan a ha hacyc hnot P Q N (by omega) hword
      reference hLeft hRight hShort hOrigin
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun hz => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz))
  let phase := ((familyOcc ∅ reference).1.length - P.length) % a.toWord.length
  let q := if phase = 0 then a.toWord.length else phase
  have hPhase : phase < a.toWord.length := Nat.mod_lt _ hapos
  have hqPositive : 0 < q := by dsimp only [q]; split_ifs <;> omega
  have hqLe : q ≤ a.toWord.length := by dsimp only [q]; split_ifs <;> omega
  have hqMod : phase = q % a.toWord.length := by
    dsimp only [q]
    split_ifs with hz
    · simp only [hz, Nat.mod_self]
    · exact (Nat.mod_eq_of_lt hPhase).symm
  have hNextPhase : ((familyOcc ∅ reference).1.length - P.length) % a.toWord.length =
      (q + 4 * a.toWord.length) % a.toWord.length := by
    simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.mul_zero, Nat.zero_mod,
      Nat.add_zero, Nat.mod_mod] using hqMod
  have hCopies : 15 * a.toWord.length ≤ N * a.toWord.length := Nat.mul_le_mul_right _ hN
  obtain ⟨next, hBody, hRoot, hLength, hStart⟩ :=
    exists_certification_original_label_at_periodic_position hm hn hbound hprev hFamily
      a P Q N hword reference hLeft hRight (q + 4 * a.toWord.length)
      (by omega) (by omega) hNextPhase
  have hFarNext : far < next := hFamily.ordered.lt_iff_lt.mp (by omega)
  have hStopNat : start + t ≤ far.val := hStop
  refine ⟨next, by change far.val < next.val at hFarNext; omega,
    hBody, hRoot, hLength, ?_⟩
  rw [hBody]
  omega

end BurnsideX.Proof
