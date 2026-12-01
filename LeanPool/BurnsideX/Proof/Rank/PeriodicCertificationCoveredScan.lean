/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PeriodicCertificationLongScan
public import LeanPool.BurnsideX.Proof.Rank.PeriodicCertificationPeriodOneScan
public import LeanPool.BurnsideX.Proof.Rank.PeriodicSharpOverlap

/-! # Actual periodic scan contradiction with the source origin retained -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Two equal actual interior originals spanning three physical periods
construct four consecutive translates in the SAME complete family. The
actual source-origin cut supplies the period-one boundary; no completed
winner run or unsigned-to-signed inference is used. -/
theorem rank_certification_scan_false_of_two_covered_periodic_anchors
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
    (first far : Fin J) (hFirstInterior : start < first.val) (hFarInterior : far.val < start + t)
    (hBodyFar : (familyOcc ∅ far).2.1 = (familyOcc ∅ first).2.1)
    (hSpan : (familyOcc ∅ first).1.length + 3 * a.toWord.length ≤ (familyOcc ∅ far).1.length)
    (hleft : P.length < (familyOcc ∅ first).1.length)
    (hright : (familyOcc ∅ far).1.length + (familyOcc ∅ far).2.1.length <
      P.length + N * a.toWord.length)
    (hOrigin : (familyOcc ∅ ⟨start, by omega⟩).1.length ≤ P.length) : False := by
  have hBound := hScan.end_bound
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun hz => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz))
  let U := (familyOcc ∅ first).2.1
  let q := (familyOcc ∅ first).1.length - P.length
  have hcut : (familyOcc ∅ first).1.length = P.length + q := by dsimp only [q]; omega
  have hFarLength := congrArg List.length hBodyFar
  have hFirstRight : (familyOcc ∅ first).1.length + (familyOcc ∅ first).2.1.length <
      P.length + N * a.toWord.length := by omega
  have hAt (k : Fin 4) : ∃ j : Fin J,
      (familyOcc ∅ j).2.1 = U ∧ familyRoots ∅ j = familyRoots ∅ first ∧
      lengths j = lengths first ∧
      (familyOcc ∅ j).1.length = (familyOcc ∅ first).1.length + k.val * a.toWord.length := by
    have hmul : k.val * a.toWord.length ≤ 3 * a.toWord.length :=
      Nat.mul_le_mul_right _ (by have := k.isLt; omega)
    have hphase : q % a.toWord.length = (q + k.val * a.toWord.length) % a.toWord.length := by
      simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.mul_zero, Nat.zero_mod, Nat.add_zero,
          Nat.mod_mod]
    obtain ⟨j, hjBody, hjRoot, hjLength, hjStart⟩ :=
      exists_certification_original_label_at_periodic_position hm hn hbound hprev hFamily a P Q N
          hword
        first hleft hFirstRight (q + k.val * a.toWord.length) (by omega) (by omega) hphase
    exact ⟨j, hjBody, hjRoot, hjLength, by omega⟩
  obtain ⟨i₁, hbody₁, hroot₁, _hlen₁, hpos₁⟩ := hAt ⟨1, by omega⟩
  obtain ⟨i₂, hbody₂, hroot₂, _hlen₂, hpos₂⟩ := hAt ⟨2, by omega⟩
  obtain ⟨i₃, hbody₃, hroot₃, _hlen₃, hpos₃⟩ := hAt ⟨3, by omega⟩
  change (familyOcc ∅ i₁).1.length = (familyOcc ∅ first).1.length + 1 * a.toWord.length at hpos₁
  change (familyOcc ∅ i₂).1.length = (familyOcc ∅ first).1.length + 2 * a.toWord.length at hpos₂
  change (familyOcc ∅ i₃).1.length = (familyOcc ∅ first).1.length + 3 * a.toWord.length at hpos₃
  simp only [one_mul] at hpos₁
  have hstep₂ : (familyOcc ∅ i₂).1.length = (familyOcc ∅ i₁).1.length + a.toWord.length := by omega
  have hstep₃ : (familyOcc ∅ i₃).1.length = (familyOcc ∅ i₂).1.length + a.toWord.length := by omega
  have hi₃far : i₃ ≤ far := hFamily.ordered.le_iff_le.mp (by omega)
  have hi₃Inside : i₃.val < start + t := lt_of_le_of_lt hi₃far hFarInterior
  have hi₃Right : (familyOcc ∅ i₃).1.length + (familyOcc ∅ i₃).2.1.length <
      P.length + N * a.toWord.length := by
    have hbodylen := congrArg List.length hbody₃
    change (familyOcc ∅ i₃).2.1.length = (familyOcc ∅ first).2.1.length at hbodylen
    omega
  obtain ⟨period, hperiod, hindex₁, hindex₂, hindex₃, hTranslate⟩ :=
    certification_original_label_period_of_four_positioned_marks hm hn hbound hprev hFamily a P Q
        N hword
      hapos first i₁ i₂ i₃ hpos₁ hstep₂ hstep₃ hbody₁ hbody₂ hbody₃ hleft hi₃Right
  have hLabelBound : first.val + 3 * period < J := by
    rw [← hindex₃]
    exact i₃.isLt
  have hactive (i : Fin J) : i ∈ Finset.univ \ (∅ : Finset (Fin J)) := by simp
  have hmax (i : Fin J) : IsMaximalRankOccurrence n r A (familyOcc ∅ i).1
      (familyOcc ∅ i).2.1 (familyOcc ∅ i).2.2 := by
    simpa only [hFamily.source] using (hFamily.stage ∅).maximal i (hactive i)
  by_cases hlong : 2 ≤ period
  · have hInside (v : ℕ) (hvlo : first.val ≤ v) (hvhi : v ≤ first.val + 3 * period) :
        P.length < (familyOcc ∅ ⟨v, by omega⟩).1.length ∧
        (familyOcc ∅ ⟨v, by omega⟩).1.length + (familyOcc ∅ ⟨v, by omega⟩).2.1.length <
          P.length + N * a.toWord.length := by
      let j : Fin J := ⟨v, by omega⟩
      have hjlo : first ≤ j := hvlo
      have hjhi : j ≤ i₃ := by change v ≤ i₃.val; omega
      have hleftj := hFamily.ordered.monotone hjlo
      constructor
      · exact hleft.trans_le hleftj
      · change (familyOcc ∅ j).1.length + (familyOcc ∅ j).2.1.length <
          P.length + N * a.toWord.length
        by_cases hj : j = i₃
        · simpa only [hj] using hi₃Right
        · have hstart := hFamily.ordered (lt_of_le_of_ne hjhi hj)
          exact ((hmax j).end_lt_of_start_lt A _ _ _ _ _ _ (hmax i₃) hstart).trans hi₃Right
    have hMove (v : ℕ) (hvlo : first.val ≤ v) (hvhi : v ≤ first.val + 2 * period) :
        (familyOcc ∅ ⟨v, by omega⟩).2.1 = (familyOcc ∅ ⟨v + period, by omega⟩).2.1 ∧
        familyRoots ∅ ⟨v, by omega⟩ = familyRoots ∅ ⟨v + period, by omega⟩ ∧
        lengths ⟨v, by omega⟩ = lengths ⟨v + period, by omega⟩ ∧
        (familyOcc ∅ ⟨v + period, by omega⟩).1.length =
          (familyOcc ∅ ⟨v, by omega⟩).1.length + a.toWord.length := by
      obtain ⟨j, hjval, hjBody, hjRoot, hjLength, hjStart⟩ := hTranslate ⟨v, by omega⟩
        (by change first.val ≤ v; exact hvlo) (by change v ≤ i₂.val; omega)
      have heq : j = ⟨v + period, by omega⟩ := Fin.ext hjval
      simpa only [heq] using And.intro hjBody.symm (And.intro hjRoot.symm (And.intro hjLength.symm
          hjStart))
    exact rank_certification_scan_false_of_long_physical_label_period
      hm hn hbound hr hprev hFamily hNarrow hSigned hTables hScan a P Q N hword
      first.val period hlong hFirstInterior (by omega) hInside hMove
  · have hp : period = 1 := by omega
    subst period
    have hb : familyRoots ∅ first ^ n ∈ relators n r := (hFamily.stage ∅).relator first
        (hactive first)
    obtain ⟨K, hFrac⟩ := (hFamily.stage ∅).fractional first (hactive first)
    have hmarkword := ((isMaximalRankOccurrence_iff n r A _ _ _).mp (hmax first)).2.1
    obtain ⟨L, R, _hL, _hR, hlocal⟩ := exists_pieces_of_literal_interval_containment A.toWord
      (familyOcc ∅ first).1 (familyOcc ∅ first).2.1 (familyOcc ∅ first).2.2
      P (List.replicate N a.toWord).flatten Q hmarkword hword hleft.le
      (by simpa only [PowerRemainder.length_flatten_replicate] using hFirstRight.le)
    have hsharp := new_relator_overlap_lt_sum_of_periods m n hm hn hbound r hr hprev
      a (familyRoots ∅ first) ha hacyc hnot hb N K (familyOcc ∅ first).2.1
      ⟨L, R, hlocal.symm⟩ hFrac.isInfix
    have hSourceWord : (words ∅).toWord = P ++ (List.replicate N a.toWord).flatten ++ Q := by
      simpa only [hFamily.source] using hword
    exact rank_certification_period_one_covered_scan_impossible
      hm hn hbound hr hprev hFamily hNarrow hSigned hTables hScan a P Q N hN hSourceWord
      (List.length_pos_iff.mp hapos)
      first i₁ i₂ i₃ (familyRoots ∅ first) U
      rfl hroot₁ hroot₂ hroot₃ rfl hbody₁ hbody₂ hbody₃
      hpos₁ hstep₂ hstep₃ hindex₁ hindex₂ hindex₃
      hFirstInterior hi₃Inside hleft hi₃Right hOrigin hsharp

end BurnsideX.Proof
