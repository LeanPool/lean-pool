/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PeriodicCertificationStoppingCut
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationGeometricPrefixCubes
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerCanonicalSourceMark
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerObservedMarkedRows
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationInteractionBodies
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationScanWindowTransport
public import LeanPool.BurnsideX.ART.Word.TallFractionLiteralMarker

/-! # Actual marked rows in the left periodic canonical end window -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

private theorem neighbor_mask_image_castLE {K N : ℕ} (hKN : K ≤ N)
    (j : Fin K) (hNext : j.val + 1 < K) (l q : Bool) :
    (Finset.univ.filter (fun i : Fin K => (i ⋖ j ∧ l = true) ∨ (j ⋖ i ∧ q = true))).image
        (Fin.castLE hKN) =
      Finset.univ.filter (fun i : Fin N =>
        (i ⋖ Fin.castLE hKN j ∧ l = true) ∨ (Fin.castLE hKN j ⋖ i ∧ q = true)) := by
  classical
  ext i
  constructor
  · intro hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases (Finset.mem_filter.mp hk).2 with ⟨hkj, hl⟩ | ⟨hjk, hq⟩
    · have hs := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hkj)
      exact Or.inl ⟨Fin.covBy_iff.mpr (Nat.covBy_iff_add_one_eq.mpr hs), hl⟩
    · have hs := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hjk)
      exact Or.inr ⟨Fin.covBy_iff.mpr (Nat.covBy_iff_add_one_eq.mpr hs), hq⟩
  · intro hi
    rcases (Finset.mem_filter.mp hi).2 with ⟨hij, hl⟩ | ⟨hji, hq⟩
    · have hstep := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hij)
      change i.val + 1 = j.val at hstep
      let k : Fin K := ⟨i.val, by omega⟩
      refine Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · exact Or.inl ⟨Fin.covBy_iff.mpr (Nat.covBy_iff_add_one_eq.mpr hstep), hl⟩
      · exact Fin.ext rfl
    · have hstep := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hji)
      change j.val + 1 = i.val at hstep
      let k : Fin K := ⟨i.val, by omega⟩
      refine Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · exact Or.inr ⟨Fin.covBy_iff.mpr (Nat.covBy_iff_add_one_eq.mpr hstep), hq⟩
      · exact Fin.ext rfl

private theorem toggle_image_of_injective {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (f : ι → κ) (hf : Function.Injective f) (T : Finset ι) (i : ι) :
    (if i ∈ T then T.erase i else insert i T).image f =
      if f i ∈ T.image f then (T.image f).erase (f i) else insert (f i) (T.image f) := by
  have hmem : f i ∈ T.image f ↔ i ∈ T := by
    constructor
    · rintro hi
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hi
      exact hf hji ▸ hj
    · intro hi
      exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
  by_cases hi : i ∈ T
  · simp only [hi, hmem.mpr hi, ite_true, Finset.image_erase hf]
  · simp only [hi, show f i ∉ T.image f from fun h => hi (hmem.mp h), ite_false,
      Finset.image_insert]
/-- The terminal comparison also reads the next original label.  Retain an
actual further translate after the stopping label, and bound that label's
whole body before the first separated guard. -/
theorem exists_periodic_original_beyond_scan_and_next_in_left_window_of_thirteen_copies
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
    (P Q : List (Fin m × Bool)) (N : ℕ) (hN : 13 ≤ N)
    (hword : A.toWord = P ++ (List.replicate N a.toWord).flatten ++ Q)
    (reference : Fin J)
    (hLeft : P.length < (familyOcc ∅ reference).1.length)
    (hRight : (familyOcc ∅ reference).1.length + (familyOcc ∅ reference).2.1.length <
      P.length + N * a.toWord.length)
    (hShort : (familyOcc ∅ reference).2.1.length <
      a.toWord.length + (familyRoots ∅ reference).toWord.length)
    (hBefore : reference.val ≤ start)
    (hOrigin : (familyOcc ∅ ⟨start, by have := hScan.end_bound; omega⟩).1.length ≤
      P.length + 6 * a.toWord.length) :
    ∃ next : Fin J,
      start + t < next.val ∧
      (familyOcc ∅ next).2.1 = (familyOcc ∅ reference).2.1 ∧
      familyRoots ∅ next = familyRoots ∅ reference ∧ lengths next = lengths reference ∧
      (familyOcc ∅ next).1.length + (familyOcc ∅ next).2.1.length <
        P.length + 12 * a.toWord.length + (familyRoots ∅ reference).toWord.length ∧
      ∀ i : Fin J, i ≤ next → (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length ≤
        (familyOcc ∅ next).1.length + (familyOcc ∅ next).2.1.length := by
  classical
  have hBound := hScan.end_bound
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun hz => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz))
  have hactive (i : Fin J) : i ∈ Finset.univ \ (∅ : Finset (Fin J)) := by simp
  have hLong : 78 * (familyRoots ∅ reference).toWord.length ≤
      (familyOcc ∅ reference).2.1.length := by
    simpa only [(hFamily.stage ∅).period_length reference (hactive reference)] using
      (hFamily.original_bounds reference).1
  have hTwo : (familyOcc ∅ reference).2.1.length < 2 * a.toWord.length := by omega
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
  have hRefPhase : ((familyOcc ∅ reference).1.length - P.length) % a.toWord.length =
      (6 * a.toWord.length + q) % a.toWord.length := by
    simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.mul_zero, Nat.zero_mod,
      Nat.zero_add, Nat.mod_mod] using hqMod
  have hCopies : 13 * a.toWord.length ≤ N * a.toWord.length := Nat.mul_le_mul_right _ hN
  have hRemainCopies : 7 * a.toWord.length ≤ (N - 6) * a.toWord.length :=
    Nat.mul_le_mul_right _ (by omega)
  obtain ⟨inside, hInsideBody, _hInsideRoot, _hInsideLength, hInsideStart⟩ :=
    exists_certification_original_label_at_periodic_position hm hn hbound hprev hFamily
      a P Q N hword reference hLeft hRight (6 * a.toWord.length + q)
      (by omega) (by omega) hRefPhase
  let P₆ := P ++ (List.replicate 6 a.toWord).flatten
  have hP₆ : P₆.length = P.length + 6 * a.toWord.length := by
    simp only [P₆, List.length_append, PowerRemainder.length_flatten_replicate]
  have hPower : (List.replicate N a.toWord).flatten =
      (List.replicate 6 a.toWord).flatten ++ (List.replicate (N - 6) a.toWord).flatten := by
    conv_lhs => rw [show N = 6 + (N - 6) by omega]
    rw [List.replicate_add, List.flatten_append]
  have hword₆ : A.toWord = P₆ ++ (List.replicate (N - 6) a.toWord).flatten ++ Q := by
    rw [hword, hPower]
    simp only [P₆, List.append_assoc]
  obtain ⟨far, hFarBody, hFarRoot, hFarLength, hFarStart, hStop⟩ :=
    exists_periodic_original_label_beyond_scan_stopping_cut hm hn hbound hr hprev
      hFamily hNarrow hSigned hTables hScan a ha hacyc hnot P₆ Q (N - 6) (by omega) hword₆
      inside (by omega) (by rw [hInsideBody]; omega)
      (by rw [hInsideBody]; exact hTwo) (by omega)
  have hStopVal : start + t ≤ far.val := hStop
  have hFarBody' : (familyOcc ∅ far).2.1 = (familyOcc ∅ reference).2.1 :=
    hFarBody.trans hInsideBody
  have hFarLeft : P.length < (familyOcc ∅ far).1.length := by
    have hrf : reference ≤ far := by change reference.val ≤ far.val; omega
    exact hLeft.trans_le (hFamily.ordered.monotone hrf)
  have hFarRight : (familyOcc ∅ far).1.length + (familyOcc ∅ far).2.1.length <
      P.length + N * a.toWord.length := by rw [hFarBody']; omega
  have hNextPhase : ((familyOcc ∅ far).1.length - P.length) % a.toWord.length =
      ((familyOcc ∅ far).1.length - P.length + a.toWord.length) % a.toWord.length := by
    simp only [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
  obtain ⟨next, hNextBody, hNextRoot, hNextLength, hNextStart⟩ :=
    exists_certification_original_label_at_periodic_position hm hn hbound hprev hFamily
      a P Q N hword far hFarLeft hFarRight
      ((familyOcc ∅ far).1.length - P.length + a.toWord.length) (by omega)
      (by rw [hFarBody']; omega) hNextPhase
  have hFarNext : far < next := hFamily.ordered.lt_iff_lt.mp (by omega)
  have hroot : familyRoots ∅ far = familyRoots ∅ reference := by
    exact hFarRoot.trans _hInsideRoot
  have hlength : lengths far = lengths reference := hFarLength.trans _hInsideLength
  refine ⟨next, by change start + t ≤ far.val at hStop; omega,
    hNextBody.trans hFarBody', hNextRoot.trans hroot, hNextLength.trans hlength, ?_, ?_⟩
  · rw [hNextBody, hFarBody']
    omega
  · intro i hi
    by_cases heq : i = next
    · subst i; exact le_rfl
    have hstart := hFamily.ordered (lt_of_le_of_ne hi heq)
    have hmax (j : Fin J) : IsMaximalRankOccurrence n r A (familyOcc ∅ j).1
        (familyOcc ∅ j).2.1 (familyOcc ∅ j).2.2 := by
      simpa only [hFamily.source] using (hFamily.stage ∅).maximal j (hactive j)
    exact ((hmax i).end_lt_of_start_lt A _ _ _ _ _ _ (hmax next) hstart).le

/-- The original fifteen-copy contract is a specialization of the sharp
thirteen-copy bound used by the actual interior window. -/
theorem exists_periodic_original_beyond_scan_and_next_in_left_window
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
    (hShort : (familyOcc ∅ reference).2.1.length <
      a.toWord.length + (familyRoots ∅ reference).toWord.length)
    (hBefore : reference.val ≤ start)
    (hOrigin : (familyOcc ∅ ⟨start, by have := hScan.end_bound; omega⟩).1.length ≤
      P.length + 6 * a.toWord.length) :
    ∃ next : Fin J,
      start + t < next.val ∧
      (familyOcc ∅ next).2.1 = (familyOcc ∅ reference).2.1 ∧
      familyRoots ∅ next = familyRoots ∅ reference ∧ lengths next = lengths reference ∧
      (familyOcc ∅ next).1.length + (familyOcc ∅ next).2.1.length <
        P.length + 12 * a.toWord.length + (familyRoots ∅ reference).toWord.length ∧
      ∀ i : Fin J, i ≤ next → (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length ≤
        (familyOcc ∅ next).1.length + (familyOcc ∅ next).2.1.length := by
  exact exists_periodic_original_beyond_scan_and_next_in_left_window_of_thirteen_copies hm hn
      hbound hr hprev
    hFamily hNarrow hSigned hTables hScan a ha hacyc hnot P Q N (by omega) hword
    reference hLeft hRight hShort hBefore hOrigin

section PrefixRows

variable {m n r N M K : ℕ}
    {E : Fin N → Fin N → Prop} {F : Fin M → Fin M → Prop}
    {lengths : Fin N → ℕ} {otherLengths : Fin M → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {otherWords : Finset (Fin M) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherFamilyOcc otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {otherFamilyRoots otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {otherSideCores : Fin M → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    {otherCost : Fin M → Bool → Bool → Bool → ℚ}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hOtherSigned : RankCertificationSignedFamilyHypotheses m n r M F otherLengths otherWords
      otherFamilyOcc otherFamilyRoots otherSignedOcc otherSignedRoots otherSignedLeft
          otherSignedRight
      otherSideCores otherSideCoreRoots)
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (hOtherTables : RankCertificationMeasureTablesHypotheses m n M otherLengths otherSignedOcc
        otherCost)

include hSigned hOtherSigned hTables hOtherTables in
/-- Reading all eight actual neighbour rows uses only the matched finite
cube, including the next label. The selected cores may be different. -/
theorem rank_neighbor_rows_eq_of_signed_prefix_cube_at_label
    (hKN : K ≤ N) (hKM : K ≤ M)
    (j : Fin K) (hNext : j.val + 1 < K)
    (hCube : ∀ T : Finset (Fin K),
      (signedOcc (T.image (Fin.castLE hKN)) (Fin.castLE hKN j)).2.1 =
        (otherSignedOcc (T.image (Fin.castLE hKM)) (Fin.castLE hKM j)).2.1 ∧
      signedRoots (T.image (Fin.castLE hKN)) (Fin.castLE hKN j) =
        otherSignedRoots (T.image (Fin.castLE hKM)) (Fin.castLE hKM j)) :
    lengths (Fin.castLE hKN j) = otherLengths (Fin.castLE hKM j) ∧
      ∀ own : Bool, ∀ p : Bool × Bool,
        (signedOcc (if own then insert (Fin.castLE hKN j)
          (Finset.univ.filter (fun i : Fin N =>
            (i ⋖ Fin.castLE hKN j ∧ p.1 = true) ∨ (Fin.castLE hKN j ⋖ i ∧ p.2 = true)))
          else Finset.univ.filter (fun i : Fin N =>
            (i ⋖ Fin.castLE hKN j ∧ p.1 = true) ∨ (Fin.castLE hKN j ⋖ i ∧ p.2 = true)))
          (Fin.castLE hKN j)).2.1 =
        (otherSignedOcc (if own then insert (Fin.castLE hKM j)
          (Finset.univ.filter (fun i : Fin M =>
            (i ⋖ Fin.castLE hKM j ∧ p.1 = true) ∨ (Fin.castLE hKM j ⋖ i ∧ p.2 = true)))
          else Finset.univ.filter (fun i : Fin M =>
            (i ⋖ Fin.castLE hKM j ∧ p.1 = true) ∨ (Fin.castLE hKM j ⋖ i ∧ p.2 = true)))
          (Fin.castLE hKM j)).2.1 ∧
        otherCost (Fin.castLE hKM j) p.1 own p.2 = cost (Fin.castLE hKN j) p.1 own p.2 := by
  classical
  have hRoot := (hCube ∅).2
  simp only [Finset.image_empty] at hRoot
  have hLength : lengths (Fin.castLE hKN j) = otherLengths (Fin.castLE hKM j) := by
    rw [← (hSigned.side ∅ (Fin.castLE hKN j)).period_length,
      ← (hOtherSigned.side ∅ (Fin.castLE hKM j)).period_length, hRoot]
  refine ⟨hLength, ?_⟩
  intro own p
  let T := Finset.univ.filter (fun i : Fin K => (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true))
  have hOld := neighbor_mask_image_castLE hKN j hNext p.1 p.2
  have hNew := neighbor_mask_image_castLE hKM j hNext p.1 p.2
  have hBody := (hCube (if own then insert j T else T)).1
  have hImageOld : (if own then insert j T else T).image (Fin.castLE hKN) =
      if own then insert (Fin.castLE hKN j) (T.image (Fin.castLE hKN))
        else T.image (Fin.castLE hKN) := by
    cases own
    · rfl
    · exact Finset.image_insert (Fin.castLE hKN) j T
  have hImageNew : (if own then insert j T else T).image (Fin.castLE hKM) =
      if own then insert (Fin.castLE hKM j) (T.image (Fin.castLE hKM))
        else T.image (Fin.castLE hKM) := by
    cases own
    · rfl
    · exact Finset.image_insert (Fin.castLE hKM) j T
  rw [hImageOld, hImageNew] at hBody
  dsimp only [T] at hBody
  rw [hOld, hNew] at hBody
  refine ⟨hBody, ?_⟩
  rw [← rank_certification_measure_at_neighbor_mask hOtherTables (Fin.castLE hKM j) own p,
    ← rank_certification_measure_at_neighbor_mask hTables (Fin.castLE hKN j) own p,
    hBody, hLength]

include hSigned hOtherSigned hTables hOtherTables in
/-- Preserve the original full-cube row projection. -/
theorem rank_neighbor_rows_eq_of_signed_prefix_cube
    (hKN : K ≤ N) (hKM : K ≤ M)
    (hCube : ∀ T : Finset (Fin K), ∀ q : Fin K,
      (signedOcc (T.image (Fin.castLE hKN)) (Fin.castLE hKN q)).2.1 =
        (otherSignedOcc (T.image (Fin.castLE hKM)) (Fin.castLE hKM q)).2.1 ∧
      signedRoots (T.image (Fin.castLE hKN)) (Fin.castLE hKN q) =
        otherSignedRoots (T.image (Fin.castLE hKM)) (Fin.castLE hKM q))
    (j : Fin K) (hNext : j.val + 1 < K) :
    lengths (Fin.castLE hKN j) = otherLengths (Fin.castLE hKM j) ∧
      ∀ own : Bool, ∀ p : Bool × Bool,
        (signedOcc (if own then insert (Fin.castLE hKN j)
          (Finset.univ.filter (fun i : Fin N =>
            (i ⋖ Fin.castLE hKN j ∧ p.1 = true) ∨ (Fin.castLE hKN j ⋖ i ∧ p.2 = true)))
          else Finset.univ.filter (fun i : Fin N =>
            (i ⋖ Fin.castLE hKN j ∧ p.1 = true) ∨ (Fin.castLE hKN j ⋖ i ∧ p.2 = true)))
          (Fin.castLE hKN j)).2.1 =
        (otherSignedOcc (if own then insert (Fin.castLE hKM j)
          (Finset.univ.filter (fun i : Fin M =>
            (i ⋖ Fin.castLE hKM j ∧ p.1 = true) ∨ (Fin.castLE hKM j ⋖ i ∧ p.2 = true)))
          else Finset.univ.filter (fun i : Fin M =>
            (i ⋖ Fin.castLE hKM j ∧ p.1 = true) ∨ (Fin.castLE hKM j ⋖ i ∧ p.2 = true)))
          (Fin.castLE hKM j)).2.1 ∧
        otherCost (Fin.castLE hKM j) p.1 own p.2 = cost (Fin.castLE hKN j) p.1 own p.2 := by
  exact rank_neighbor_rows_eq_of_signed_prefix_cube_at_label hSigned hOtherSigned hTables
      hOtherTables
    hKN hKM j hNext (fun T => hCube T j)

include hSigned hOtherSigned in
private theorem interaction_of_signed_prefix_cube
    (sequence : ℕ → Bool) (interacts : Fin N → Fin N → Prop)
    (otherInteracts : Fin M → Fin M → Prop)
    (allowedLeft allowedRight : Fin N → Bool → Prop)
    (otherAllowedLeft otherAllowedRight : Fin M → Bool → Prop)
    (hPolicy : RankWinnerCertifiedPolicyHypotheses m n r N sequence lengths words signedOcc
        signedRoots
      signedLeft signedRight interacts allowedLeft allowedRight)
    (hOtherPolicy : RankWinnerCertifiedPolicyHypotheses m n r M sequence otherLengths otherWords
      otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight otherInteracts
      otherAllowedLeft otherAllowedRight)
    (hKN : K ≤ N) (hKM : K ≤ M)
    (hCube : ∀ T : Finset (Fin K), ∀ q : Fin K,
      (signedOcc (T.image (Fin.castLE hKN)) (Fin.castLE hKN q)).2.1 =
        (otherSignedOcc (T.image (Fin.castLE hKM)) (Fin.castLE hKM q)).2.1)
    (i j : Fin K) (hInteraction : interacts (Fin.castLE hKN i) (Fin.castLE hKN j)) :
    otherInteracts (Fin.castLE hKM i) (Fin.castLE hKM j) := by
  classical
  let f : Fin K → Fin N := Fin.castLE hKN
  let g : Fin K → Fin M := Fin.castLE hKM
  have hf : Function.Injective f := (Fin.strictMono_castLE hKN).injective
  have hg : Function.Injective g := (Fin.strictMono_castLE hKM).injective
  obtain ⟨hne, T, hT, hchange⟩ := (rank_winner_interaction_iff_body_change
    hSigned sequence interacts allowedLeft allowedRight hPolicy (f i) (f j)).mp hInteraction
  let U := Finset.univ.filter (fun q : Fin K => f q ∈ T)
  have hU : U ⊆ {i, j} := by
    intro q hq
    have hmem := hT (Finset.mem_filter.mp hq).2
    rcases Finset.mem_insert.mp hmem with heq | heq
    · exact Finset.mem_insert.mpr (Or.inl (hf heq))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
        (hf (Finset.mem_singleton.mp heq))))
  have hImage : U.image f = T := by
    ext k
    constructor
    · intro hk
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
      exact (Finset.mem_filter.mp hq).2
    · intro hk
      rcases Finset.mem_insert.mp (hT hk) with heq | heq
      · subst k
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
      · have heq' := Finset.mem_singleton.mp heq
        subst k
        exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
  have hToggle (k : Fin K) :
      (if k ∈ U then U.erase k else insert k U).image f =
        if f k ∈ T then T.erase (f k) else insert (f k) T := by
    simpa only [hImage] using toggle_image_of_injective f hf U k
  apply (rank_winner_interaction_iff_body_change hOtherSigned sequence otherInteracts
    otherAllowedLeft otherAllowedRight hOtherPolicy (g i) (g j)).mpr
  refine ⟨fun heq => hne (congrArg f (hg heq)), U.image g, ?_, ?_⟩
  · simpa only [Finset.image_insert, Finset.image_singleton] using Finset.image_subset_image
      (f := g) hU
  · have hBase (k : Fin K) : (signedOcc T (f k)).2.1.length =
        (otherSignedOcc (U.image g) (g k)).2.1.length := by
      simpa only [f, g, hImage] using congrArg List.length (hCube U k)
    have hFlipped (k q : Fin K) :
        (signedOcc (if f k ∈ T then T.erase (f k) else insert (f k) T) (f q)).2.1.length =
        (otherSignedOcc (if g k ∈ U.image g then (U.image g).erase (g k)
          else insert (g k) (U.image g)) (g q)).2.1.length := by
      have hc := congrArg List.length (hCube (if k ∈ U then U.erase k else insert k U) q)
      change (signedOcc ((if k ∈ U then U.erase k else insert k U).image f) (f q)).2.1.length =
        (otherSignedOcc ((if k ∈ U then U.erase k else insert k U).image g) (g q)).2.1.length at hc
      rw [hToggle, toggle_image_of_injective g hg] at hc
      exact hc
    rcases hchange with hj | hi
    · exact Or.inl (by simpa only [hBase j, hFlipped i j] using hj)
    · exact Or.inr (by simpa only [hBase i, hFlipped j i] using hi)

include hSigned hOtherSigned in
/-- Essential interaction is transported by the actual finite prefix
cube. No correspondence of the independently selected caps is needed. -/
theorem rank_interactions_eq_of_signed_prefix_cube
    (sequence : ℕ → Bool) (interacts : Fin N → Fin N → Prop)
    (otherInteracts : Fin M → Fin M → Prop)
    (allowedLeft allowedRight : Fin N → Bool → Prop)
    (otherAllowedLeft otherAllowedRight : Fin M → Bool → Prop)
    (hPolicy : RankWinnerCertifiedPolicyHypotheses m n r N sequence lengths words signedOcc
        signedRoots
      signedLeft signedRight interacts allowedLeft allowedRight)
    (hOtherPolicy : RankWinnerCertifiedPolicyHypotheses m n r M sequence otherLengths otherWords
      otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight otherInteracts
      otherAllowedLeft otherAllowedRight)
    (hKN : K ≤ N) (hKM : K ≤ M)
    (hCube : ∀ T : Finset (Fin K), ∀ q : Fin K,
      (signedOcc (T.image (Fin.castLE hKN)) (Fin.castLE hKN q)).2.1 =
        (otherSignedOcc (T.image (Fin.castLE hKM)) (Fin.castLE hKM q)).2.1)
    (i j : Fin K) :
    interacts (Fin.castLE hKN i) (Fin.castLE hKN j) ↔
      otherInteracts (Fin.castLE hKM i) (Fin.castLE hKM j) := by
  constructor
  · exact interaction_of_signed_prefix_cube hSigned hOtherSigned sequence interacts otherInteracts
      allowedLeft allowedRight otherAllowedLeft otherAllowedRight hPolicy hOtherPolicy hKN hKM
          hCube i j
  · exact interaction_of_signed_prefix_cube hOtherSigned hSigned sequence otherInteracts interacts
      otherAllowedLeft otherAllowedRight allowedLeft allowedRight hOtherPolicy hPolicy hKM hKN
      (fun T q => (hCube T q).symm) i j

include hOtherSigned hTables hOtherTables in
private theorem right_allowed_of_matching_prefix_and_stopping_cut
    (sequence : ℕ → Bool) (interacts : Fin N → Fin N → Prop)
    (otherInteracts : Fin M → Fin M → Prop)
    (allowedLeft allowedRight : Fin N → Bool → Prop)
    (otherAllowedLeft otherAllowedRight : Fin M → Bool → Prop)
    (hPolicy : RankWinnerCertifiedPolicyHypotheses m n r N sequence lengths words signedOcc
        signedRoots
      signedLeft signedRight interacts allowedLeft allowedRight)
    (hOtherPolicy : RankWinnerCertifiedPolicyHypotheses m n r M sequence otherLengths otherWords
      otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight otherInteracts
      otherAllowedLeft otherAllowedRight)
    (hKN : K ≤ N) (hKM : K ≤ M)
    (hRows : ∀ j : Fin K, j.val + 1 < K → ∀ l own q,
      otherCost (Fin.castLE hKM j) l own q = cost (Fin.castLE hKN j) l own q)
    (hEdges : ∀ i j : Fin K, interacts (Fin.castLE hKN i) (Fin.castLE hKN j) ↔
      otherInteracts (Fin.castLE hKM i) (Fin.castLE hKM j))
    (j : Fin K) (hNext : j.val + 1 < K) (own : Bool)
    (hStop : ∀ (ha : j.val + 1 < N) (t : ℕ) (g : ℕ → Bool)
      (mask : Finset (Fin N)) (W : FreeGroup (Fin m)),
      RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
        j.val t ha own (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if sequence q then 31 else 0) g mask W →
        j.val + t + 1 < K)
    (hAllowed : allowedRight (Fin.castLE hKN j) own) :
    otherAllowedRight (Fin.castLE hKM j) own := by
  classical
  have ha : j.val + 1 < N := lt_of_lt_of_le hNext hKN
  have hb : j.val + 1 < M := lt_of_lt_of_le hNext hKM
  have hOldCover : (Fin.castLE hKN j) ⋖ (⟨j.val + 1, ha⟩ : Fin N) :=
    Fin.covBy_iff.mpr (Nat.covBy_iff_add_one_eq.mpr rfl)
  rcases (hPolicy.right (Fin.castLE hKN j) own).mp hAllowed with
      hnone | ⟨hfalse, hno⟩ | ⟨ha', t, g, mask, W, hScan, hEssential, hLow⟩
  · exact False.elim (hnone _ hOldCover)
  · apply (hOtherPolicy.right (Fin.castLE hKM j) own).mpr
    refine Or.inr (Or.inl ⟨hfalse, ?_⟩)
    intro k hjk hInteraction
    have hkval : k.val = j.val + 1 :=
      (Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hjk)).symm
    let next : Fin K := ⟨j.val + 1, hNext⟩
    have hk : k = Fin.castLE hKM next := Fin.ext hkval
    have hInteractionOld := (hEdges j next).mpr (by simpa only [hk] using hInteraction)
    have hOldNext : Fin.castLE hKN next = (⟨j.val + 1, ha⟩ : Fin N) := Fin.ext rfl
    exact hno _ hOldCover (by simpa only [hOldNext] using hInteractionOld)
  · have hCut := hStop ha' t g mask W hScan
    obtain ⟨g', mask', W', hTargetScan, _hChoices, hTerminal⟩ :=
      exists_rank_certification_scan_on_matching_row_window hTables hOtherSigned hOtherTables
        j.val j.val t ha' hb own
        (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if sequence q then 31 else 0) g mask W hScan
        (by omega) (by constructor <;> intro _ <;> omega)
        (fun q hq hqt l side next => by
          let k : Fin K := ⟨j.val + q, by omega⟩
          have hOldIndex : Fin.castLE hKN k = (⟨j.val + q, by omega⟩ : Fin N) := Fin.ext rfl
          have hNewIndex : Fin.castLE hKM k = (⟨j.val + q, by omega⟩ : Fin M) := Fin.ext rfl
          have h := hRows k (by change j.val + q + 1 < K; omega) l side next
          simpa only [hOldIndex, hNewIndex] using h)
    apply (hOtherPolicy.right (Fin.castLE hKM j) own).mpr
    refine Or.inr (Or.inr ⟨hb, t, g', mask', W', hTargetScan, ?_, hTerminal.trans_le hLow⟩)
    intro i k hik hstart hend
    change j.val ≤ i.val at hstart
    change k.val ≤ j.val + t at hend
    have hstep : i.val + 1 = k.val := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hik)
    let i₀ : Fin K := ⟨i.val, by omega⟩
    let k₀ : Fin K := ⟨k.val, by omega⟩
    have hOld : interacts (Fin.castLE hKN i₀) (Fin.castLE hKN k₀) := by
      apply hEssential
      · exact Fin.covBy_iff.mpr (Nat.covBy_iff_add_one_eq.mpr hstep)
      · exact hstart
      · exact hend
    have hNew := (hEdges i₀ k₀).mp hOld
    simpa only [show Fin.castLE hKM i₀ = i from Fin.ext rfl,
      show Fin.castLE hKM k₀ = k from Fin.ext rfl] using hNew

include hOtherSigned hTables hOtherTables in
/-- Actual complete-prefix row matching transports left certification,
including scans ending at the first original label. -/
theorem rank_left_allowed_of_matching_complete_prefix_at_any_label
    [DecidableRel F]
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    {B : FreeGroup (Fin m)} {otherCores : Fin M → List (Fin m × Bool)}
    {otherCoreRoots : Fin M → FreeGroup (Fin m)}
    {otherSideOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherSideRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {otherFamilyLeft otherFamilyRight : Finset (Fin M) → Fin M → List (Fin m × Bool)}
    (hOtherFamily : RankCertificationFamilyHypotheses m n r M B F otherLengths
      otherCores otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots)
    (sequence : ℕ → Bool) (interacts : Fin N → Fin N → Prop)
    (otherInteracts : Fin M → Fin M → Prop)
    (allowedLeft allowedRight : Fin N → Bool → Prop)
    (otherAllowedLeft otherAllowedRight : Fin M → Bool → Prop)
    (hPolicy : RankWinnerCertifiedPolicyHypotheses m n r N sequence lengths words signedOcc
        signedRoots
      signedLeft signedRight interacts allowedLeft allowedRight)
    (hOtherPolicy : RankWinnerCertifiedPolicyHypotheses m n r M sequence otherLengths otherWords
      otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight otherInteracts
      otherAllowedLeft otherAllowedRight)
    (hKN : K ≤ N) (hKM : K ≤ M)
    (hRows : ∀ j : Fin K, j.val + 1 < K → ∀ l own q,
      otherCost (Fin.castLE hKM j) l own q = cost (Fin.castLE hKN j) l own q)
    (hEdges : ∀ i j : Fin K, interacts (Fin.castLE hKN i) (Fin.castLE hKN j) ↔
      otherInteracts (Fin.castLE hKM i) (Fin.castLE hKM j))
    (j : Fin K) (own : Bool)
    (hAllowed : allowedLeft (Fin.castLE hKN j) own) :
    otherAllowedLeft (Fin.castLE hKM j) own := by
  classical
  have hjBound : j.val < K := j.isLt
  rcases (hPolicy.left (Fin.castLE hKN j) own).mp hAllowed with
      hnone | ⟨hfalse, hno⟩ | ⟨ha, t, g, mask, W, hScan, hEssential, hLow⟩
  · apply (hOtherPolicy.left (Fin.castLE hKM j) own).mpr
    refine Or.inl ?_
    intro i hij
    have hstep := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hij)
    change i.val + 1 = j.val at hstep
    exact hnone ⟨i.val, by omega⟩ (Fin.covBy_iff.mpr (Nat.covBy_iff_add_one_eq.mpr hstep))
  · apply (hOtherPolicy.left (Fin.castLE hKM j) own).mpr
    refine Or.inr (Or.inl ⟨hfalse, ?_⟩)
    intro i hij hInteraction
    have hstep := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hij)
    change i.val + 1 = j.val at hstep
    let i₀ : Fin K := ⟨i.val, by omega⟩
    have hi : i = Fin.castLE hKM i₀ := Fin.ext rfl
    exact hno (Fin.castLE hKN i₀)
      (Fin.covBy_iff.mpr (Nat.covBy_iff_add_one_eq.mpr hstep))
      ((hEdges i₀ j).mpr (by simpa only [hi] using hInteraction))
  · have hInv := rank_certification_signed_family_inv hm hn hbound hr hprev hOtherFamily
      hOtherSigned
    have hInvTables := rank_certification_measure_tables_inv hTables
    have hOtherInvTables := rank_certification_measure_tables_inv hOtherTables
    dsimp only at hInv hScan hLow
    have hEnd := hScan.end_bound
    have ht : t ≤ j.val := by
      change N - (j.val + 1) + t < N at hEnd
      omega
    have hb : (Fin.castLE hKM j).rev.val + 1 < M := by
      change M - (j.val + 1) + 1 < M
      change N - (j.val + 1) + 1 < N at ha
      omega
    obtain ⟨g', mask', W', hTarget, _hChoices, hTerminal⟩ :=
      exists_rank_certification_scan_on_matching_row_window hInvTables hInv hOtherInvTables
        (Fin.castLE hKN j).rev.val (Fin.castLE hKM j).rev.val t ha hb own
        (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if sequence q then 31 else 0) g mask W hScan
        (by change M - (j.val + 1) + t < M; omega)
        (by change (N - (j.val + 1) + t + 1 < N) ↔ (M - (j.val + 1) + t + 1 < M); omega)
        (by
          intro q hq hqt l side next
          let k : Fin K := ⟨j.val - q, by omega⟩
          have hOld : (⟨(Fin.castLE hKN j).rev.val + q,
              by change N - (j.val + 1) + q < N; omega⟩ : Fin N).rev =
              Fin.castLE hKN k := by
            apply Fin.ext
            change N - (N - (j.val + 1) + q + 1) = j.val - q
            omega
          have hNew : (⟨(Fin.castLE hKM j).rev.val + q,
              by change M - (j.val + 1) + q < M; omega⟩ : Fin M).rev =
              Fin.castLE hKM k := by
            apply Fin.ext
            change M - (M - (j.val + 1) + q + 1) = j.val - q
            omega
          simpa only [hOld, hNew] using hRows k (by change j.val - q + 1 < K; omega) next side l)
    apply (hOtherPolicy.left (Fin.castLE hKM j) own).mpr
    refine Or.inr (Or.inr ⟨hb, t, g', mask', W', hTarget, ?_, hTerminal.trans_le hLow⟩)
    intro i k hik hstart hend
    change M - (j.val + 1) ≤ i.val at hstart
    change k.val ≤ M - (j.val + 1) + t at hend
    have hstep : i.val + 1 = k.val := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hik)
    let i₀ : Fin K := ⟨i.rev.val, by change M - (i.val + 1) < K; omega⟩
    let k₀ : Fin K := ⟨k.rev.val, by change M - (k.val + 1) < K; have := k.isLt; omega⟩
    let iOld : Fin N := (Fin.castLE hKN i₀).rev
    let kOld : Fin N := (Fin.castLE hKN k₀).rev
    have hOldCover : iOld ⋖ kOld := by
      apply Fin.covBy_iff.mpr
      apply Nat.covBy_iff_add_one_eq.mpr
      change N - (M - (i.val + 1) + 1) + 1 = N - (M - (k.val + 1) + 1)
      have hiM := i.isLt
      have hkM := k.isLt
      omega
    have hOldStart : (Fin.castLE hKN j).rev.val ≤ iOld.val := by
      change N - (j.val + 1) ≤ N - (M - (i.val + 1) + 1)
      have hiM := i.isLt
      omega
    have hOldEnd : kOld.val ≤ (Fin.castLE hKN j).rev.val + t := by
      change N - (M - (k.val + 1) + 1) ≤ N - (j.val + 1) + t
      have hkM := k.isLt
      omega
    have hOld := hEssential iOld kOld hOldCover hOldStart hOldEnd
    have hNew := (hEdges k₀ i₀).mp (by simpa only [iOld, kOld, Fin.rev_rev] using hOld)
    have hiCast : Fin.castLE hKM i₀ = i.rev := Fin.ext rfl
    have hkCast : Fin.castLE hKM k₀ = k.rev := Fin.ext rfl
    simpa only [hiCast, hkCast] using hNew

include hOtherSigned hTables hOtherTables in
/-- The previous strict-next contract is retained as a specialization. -/
theorem rank_left_allowed_of_matching_complete_prefix
    [DecidableRel F]
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    {B : FreeGroup (Fin m)} {otherCores : Fin M → List (Fin m × Bool)}
    {otherCoreRoots : Fin M → FreeGroup (Fin m)}
    {otherSideOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherSideRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {otherFamilyLeft otherFamilyRight : Finset (Fin M) → Fin M → List (Fin m × Bool)}
    (hOtherFamily : RankCertificationFamilyHypotheses m n r M B F otherLengths
      otherCores otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots)
    (sequence : ℕ → Bool) (interacts : Fin N → Fin N → Prop)
    (otherInteracts : Fin M → Fin M → Prop)
    (allowedLeft allowedRight : Fin N → Bool → Prop)
    (otherAllowedLeft otherAllowedRight : Fin M → Bool → Prop)
    (hPolicy : RankWinnerCertifiedPolicyHypotheses m n r N sequence lengths words signedOcc
        signedRoots
      signedLeft signedRight interacts allowedLeft allowedRight)
    (hOtherPolicy : RankWinnerCertifiedPolicyHypotheses m n r M sequence otherLengths otherWords
      otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight otherInteracts
      otherAllowedLeft otherAllowedRight)
    (hKN : K ≤ N) (hKM : K ≤ M)
    (hRows : ∀ j : Fin K, j.val + 1 < K → ∀ l own q,
      otherCost (Fin.castLE hKM j) l own q = cost (Fin.castLE hKN j) l own q)
    (hEdges : ∀ i j : Fin K, interacts (Fin.castLE hKN i) (Fin.castLE hKN j) ↔
      otherInteracts (Fin.castLE hKM i) (Fin.castLE hKM j))
    (j : Fin K) (hNext : j.val + 1 < K) (own : Bool)
    (hAllowed : allowedLeft (Fin.castLE hKN j) own) :
    otherAllowedLeft (Fin.castLE hKM j) own := by
  let k : Fin K := ⟨j.val, (Nat.lt_succ_self j.val).trans hNext⟩
  have hk : k = j := Fin.ext rfl
  have h := rank_left_allowed_of_matching_complete_prefix_at_any_label hOtherSigned hTables
      hOtherTables
    hm hn hbound hr hprev hOtherFamily sequence interacts otherInteracts
    allowedLeft allowedRight otherAllowedLeft otherAllowedRight hPolicy hOtherPolicy
    hKN hKM hRows hEdges k own (by simpa only [hk] using hAllowed)
  simpa only [hk] using h

end PrefixRows

section LeftPeriodicEnd

variable {m n s N : ℕ} {A : FreeGroup (Fin m)}
    {lengths : Fin N → ℕ}
    {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc sideOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ} {interacts : Fin N → Fin N → Prop}
    {allowedLeft allowedRight : Fin N → Bool → Prop}
    {minimum : Fin N → Bool → Bool × Bool} {corners : Fin N → Bool → Finset (Fin N)}
    (hData : RankWinnerComparisonDataHypotheses m n s N A lengths cores coreRoots words
      familyOcc familyRoots familyLeft familyRight sideOcc sideRoots signedOcc signedRoots
      signedLeft signedRight sideCores sideCoreRoots cost interacts allowedLeft allowedRight
          minimum corners)

include hData in
/-- Actual prefix cubes and constructed terminal-next bounds transport the
same bit pairs in both directions without choosing another realizing run. -/
theorem rank_winner_matching_prefix_rows_and_admissibility
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    {M : ℕ} {B : FreeGroup (Fin m)}
    {otherLengths : Fin M → ℕ}
    {otherCores : Fin M → List (Fin m × Bool)} {otherCoreRoots : Fin M → FreeGroup (Fin m)}
    {otherWords : Finset (Fin M) → FreeGroup (Fin m)}
    {otherOcc otherSideOcc otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherRoots otherSideRoots otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {otherLeft otherRight otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List
        (Fin m × Bool)}
    {otherSideCores : Fin M → Bool → List (Fin m × Bool)}
    {otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m)}
    {otherCost : Fin M → Bool → Bool → Bool → ℚ} {otherInteracts : Fin M → Fin M → Prop}
    {otherAllowedLeft otherAllowedRight : Fin M → Bool → Prop}
    {otherMinimum : Fin M → Bool → Bool × Bool} {otherCorners : Fin M → Bool → Finset (Fin M)}
    (hOtherData : RankWinnerComparisonDataHypotheses m n s M B otherLengths otherCores
        otherCoreRoots otherWords
      otherOcc otherRoots otherLeft otherRight otherSideOcc otherSideRoots otherSignedOcc
          otherSignedRoots
      otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots otherCost otherInteracts
          otherAllowedLeft otherAllowedRight otherMinimum otherCorners)
    {K : ℕ} (hKN : K ≤ N) (hKM : K ≤ M)
    (hCube : ∀ T : Finset (Fin K), ∀ i : Fin K,
      (signedOcc (T.image (Fin.castLE hKN)) (Fin.castLE hKN i)).2.1 =
        (otherSignedOcc (T.image (Fin.castLE hKM)) (Fin.castLE hKM i)).2.1 ∧
      signedRoots (T.image (Fin.castLE hKN)) (Fin.castLE hKN i) =
        otherSignedRoots (T.image (Fin.castLE hKM)) (Fin.castLE hKM i))
    (j : Fin K) (hNext : j.val + 1 < K)
    (hStopOld : ∀ (own : Bool) (ha : j.val + 1 < N) (t : ℕ) (g : ℕ → Bool)
      (mask : Finset (Fin N)) (W : FreeGroup (Fin m)),
      RankCertificationScanWordHypotheses m n s N lengths words signedOcc signedRoots
        j.val t ha own (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence q then 31
            else 0)
        g mask W → j.val + t + 1 < K)
    (hStopNew : ∀ (own : Bool) (ha : j.val + 1 < M) (t : ℕ) (g : ℕ → Bool)
      (mask : Finset (Fin M)) (W : FreeGroup (Fin m)),
      RankCertificationScanWordHypotheses m n s M otherLengths otherWords otherSignedOcc
          otherSignedRoots
        j.val t ha own (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence q then 31
            else 0)
        g mask W → j.val + t + 1 < K) :
    lengths (Fin.castLE hKN j) = otherLengths (Fin.castLE hKM j) ∧
    (∀ (own : Bool) (p : Bool × Bool),
      (signedOcc (if own then insert (Fin.castLE hKN j) (Finset.univ.filter (fun i : Fin N =>
        (i ⋖ Fin.castLE hKN j ∧ p.1 = true) ∨ (Fin.castLE hKN j ⋖ i ∧ p.2 = true)))
        else Finset.univ.filter (fun i : Fin N =>
          (i ⋖ Fin.castLE hKN j ∧ p.1 = true) ∨ (Fin.castLE hKN j ⋖ i ∧ p.2 = true))) (Fin.castLE
              hKN j)).2.1 =
      (otherSignedOcc (if own then insert (Fin.castLE hKM j) (Finset.univ.filter (fun i : Fin M =>
        (i ⋖ Fin.castLE hKM j ∧ p.1 = true) ∨ (Fin.castLE hKM j ⋖ i ∧ p.2 = true)))
        else Finset.univ.filter (fun i : Fin M =>
          (i ⋖ Fin.castLE hKM j ∧ p.1 = true) ∨ (Fin.castLE hKM j ⋖ i ∧ p.2 = true))) (Fin.castLE
              hKM j)).2.1) ∧
    ∀ bit, (allowedLeft (Fin.castLE hKN j) bit ↔ otherAllowedLeft (Fin.castLE hKM j) bit) ∧
      (allowedRight (Fin.castLE hKN j) bit ↔ otherAllowedRight (Fin.castLE hKM j) bit) := by
  have hRows := rank_neighbor_rows_eq_of_signed_prefix_cube hData.signed hOtherData.signed
    hData.tables hOtherData.tables hKN hKM hCube
  have hRowCosts (i : Fin K) (hi : i.val + 1 < K) (l own q : Bool) :
      otherCost (Fin.castLE hKM i) l own q = cost (Fin.castLE hKN i) l own q :=
    ((hRows i hi).2 own (l, q)).2
  have hEdges := rank_interactions_eq_of_signed_prefix_cube hData.signed hOtherData.signed
    rankCertificationSequence interacts otherInteracts allowedLeft allowedRight otherAllowedLeft
        otherAllowedRight
    hData.policy hOtherData.policy hKN hKM (fun T i => (hCube T i).1)
  refine ⟨(hRows j hNext).1, fun own p => ((hRows j hNext).2 own p).1, ?_⟩
  intro bit
  constructor
  · constructor
    · exact rank_left_allowed_of_matching_complete_prefix hOtherData.signed hData.tables
        hOtherData.tables
        hm hn hbound hs hprev hOtherData.family rankCertificationSequence
        interacts otherInteracts allowedLeft allowedRight otherAllowedLeft otherAllowedRight
        hData.policy hOtherData.policy hKN hKM hRowCosts hEdges j hNext bit
    · exact rank_left_allowed_of_matching_complete_prefix hData.signed hOtherData.tables
        hData.tables
        hm hn hbound hs hprev hData.family rankCertificationSequence
        otherInteracts interacts otherAllowedLeft otherAllowedRight allowedLeft allowedRight
        hOtherData.policy hData.policy hKM hKN (fun i hi l own q => (hRowCosts i hi l own q).symm)
        (fun i k => (hEdges i k).symm) j hNext bit
  · constructor
    · exact right_allowed_of_matching_prefix_and_stopping_cut hOtherData.signed hData.tables
        hOtherData.tables
        rankCertificationSequence interacts otherInteracts allowedLeft allowedRight
            otherAllowedLeft otherAllowedRight
        hData.policy hOtherData.policy hKN hKM hRowCosts hEdges j hNext bit (hStopOld bit)
    · exact right_allowed_of_matching_prefix_and_stopping_cut hData.signed hOtherData.tables
        hData.tables
        rankCertificationSequence otherInteracts interacts otherAllowedLeft otherAllowedRight
            allowedLeft allowedRight
        hOtherData.policy hData.policy hKM hKN (fun i hi l own q => (hRowCosts i hi l own q).symm)
        (fun i k => (hEdges i k).symm) j hNext bit (hStopNew bit)

include hData in
/-- A tall original fully inside the first six periodic copies has all its
admissible marked rows in the actual left canonical end run. The complete
prefix and both directions of certification are constructed from the source
cuts; no row, policy, guard-profile or history correspondence is assumed. -/
theorem exists_rank_left_periodic_canonical_end_matched_run
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (hA : A ∈ canonicalWords n (s - 1))
    (a L R endR : FreeGroup (Fin m)) (Npow : ℕ) (hNpow : 15 ≤ Npow)
    (ha : IsPrimitive a) (hnot : a ^ n ∉ (⋃ i ≤ s, relators n i))
    (hAword : A.toWord = L.toWord ++ (List.replicate Npow a.toWord).flatten ++ R.toWord)
    (hEndWord : (L * a ^ 15 * endR).toWord =
      L.toWord ++ (List.replicate 15 a.toWord).flatten ++ endR.toWord)
    (hEndCanonical : L * a ^ 15 * endR ∈ canonicalWords n s)
    (j : Fin N) (htall : (n : ℚ) / 2 - 77 < cost j false false false)
    (hLeft : L.toWord.length < (familyOcc ∅ j).1.length)
    (hRight : (familyOcc ∅ j).1.length + (familyOcc ∅ j).2.1.length <
      L.toWord.length + Npow * a.toWord.length)
    (hNear : (familyOcc ∅ j).1.length ≤ L.toWord.length + 6 * a.toWord.length) :
    ∃ (M : ℕ) (otherLengths : Fin M → ℕ),
    ∃ otherCores : Fin M → List (Fin m × Bool), ∃ otherCoreRoots : Fin M → FreeGroup (Fin m),
    ∃ otherWords : Finset (Fin M) → FreeGroup (Fin m),
    ∃ otherOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ otherRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m),
    ∃ otherLeft otherRight : Finset (Fin M) → Fin M → List (Fin m × Bool),
    ∃ otherSideOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ otherSideRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m),
    ∃ otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m),
    ∃ otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool),
    ∃ otherSideCores : Fin M → Bool → List (Fin m × Bool),
    ∃ otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m),
    ∃ otherCost : Fin M → Bool → Bool → Bool → ℚ,
    ∃ otherInteracts : Fin M → Fin M → Prop,
    ∃ otherAllowedLeft otherAllowedRight : Fin M → Bool → Prop,
    ∃ otherMinimum : Fin M → Bool → Bool × Bool,
    ∃ otherCorners : Fin M → Bool → Finset (Fin M), ∃ otherChoice : ℕ → Bool, ∃ otherJ : Fin M,
      RankWinnerRunHypotheses m n s M (L * a ^ 15 * endR) otherLengths otherCores otherCoreRoots
          otherWords otherOcc otherRoots
        otherLeft otherRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
            otherSignedLeft otherSignedRight
        otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
            otherAllowedRight otherMinimum otherCorners otherChoice ∧
      lengths j = otherLengths otherJ ∧
      (∀ (own : Bool) (p : Bool × Bool),
        (signedOcc (if own then insert j (Finset.univ.filter (fun i : Fin N =>
          (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true)))
          else Finset.univ.filter (fun i : Fin N =>
            (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true))) j).2.1 =
        (otherSignedOcc (if own then insert otherJ (Finset.univ.filter (fun i : Fin M =>
          (i ⋖ otherJ ∧ p.1 = true) ∨ (otherJ ⋖ i ∧ p.2 = true)))
          else Finset.univ.filter (fun i : Fin M =>
            (i ⋖ otherJ ∧ p.1 = true) ∨ (otherJ ⋖ i ∧ p.2 = true))) otherJ).2.1) ∧
      (∀ bit, (allowedLeft j bit ↔ otherAllowedLeft otherJ bit) ∧
        (allowedRight j bit ↔ otherAllowedRight otherJ bit)) ∧
      ∃ (K : ℕ) (hKN : K ≤ N) (hKM : K ≤ M) (jK : Fin K),
        Fin.castLE hKN jK = j ∧ Fin.castLE hKM jK = otherJ ∧ jK.val + 1 < K ∧
        ∃ (c : FreeGroup (Fin m)) (oldTail newTail : List (Fin m × Bool)),
          c = familyRoots ∅ j ∧ c ^ n ∈ relators n s ∧
          ∀ T : Finset (Fin K), ∃ outputHead : List (Fin m × Bool),
            (words (T.image (Fin.castLE hKN))).toWord =
              outputHead ++ (List.replicate 15 c.toWord).flatten ++ oldTail ∧
            (otherWords (T.image (Fin.castLE hKM))).toWord =
              outputHead ++ (List.replicate 15 c.toWord).flatten ++ newTail ∧
            ∀ q : Fin K,
              (signedOcc (T.image (Fin.castLE hKN)) (Fin.castLE hKN q)).1 =
                (otherSignedOcc (T.image (Fin.castLE hKM)) (Fin.castLE hKM q)).1 ∧
              (signedOcc (T.image (Fin.castLE hKN)) (Fin.castLE hKN q)).2.1 =
                (otherSignedOcc (T.image (Fin.castLE hKM)) (Fin.castLE hKM q)).2.1 ∧
              signedRoots (T.image (Fin.castLE hKN)) (Fin.castLE hKN q) =
                otherSignedRoots (T.image (Fin.castLE hKM)) (Fin.castLE hKM q) := by
  classical
  have hprevCore : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  obtain ⟨hmax, hb, hbLength, ⟨Kpow, hFraction⟩, hLong, hMeasure⟩ := hData.original_mark j
  let b := familyRoots ∅ j
  let u := (familyOcc ∅ j).2.1
  have huLength : u.length = (familyOcc ∅ j).2.1.length := rfl
  have hbLength' : (familyRoots ∅ j).toWord.length = b.toWord.length := rfl
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun hz => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz))
  have hbpos : 0 < b.toWord.length := by
    rw [show b.toWord.length = lengths j from hbLength]
    exact hData.tables.period_pos j
  have hnotOld : a ^ n ∉ (⋃ i ≤ s - 1, relators n i) := by
    rintro hOld
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hOld
    obtain ⟨his, hai⟩ := Set.mem_iUnion.mp hi
    exact hnot (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨by omega, hai⟩⟩)
  have hPeriod : (List.replicate Npow a.toWord).flatten <:+: A.toWord :=
    ⟨L.toWord, R.toWord, hAword.symm⟩
  have haCan := isCyclicallyCanonical_of_power_occurrence a ha hnotOld
    ⟨A, hA, (flatten_replicate_prefix a.toWord hNpow).isInfix.trans hPeriod⟩
  have hacyc := haCan.cyclicallyReduced
  have hActualWord := ((isMaximalRankOccurrence_iff n s A _ _ _).mp hmax).2.1
  obtain ⟨pu, qu, _hPrefix, _hSuffix, hInside⟩ := exists_pieces_of_literal_interval_containment
    A.toWord (familyOcc ∅ j).1 u (familyOcc ∅ j).2.2
    L.toWord (List.replicate Npow a.toWord).flatten R.toWord hActualWord hAword hLeft.le
    (by simpa only [PowerRemainder.length_flatten_replicate] using hRight.le)
  have hShort : u.length < a.toWord.length + b.toWord.length :=
    new_relator_overlap_lt_sum_of_periods m n hm hn hbound s (by omega) hprevCore
      a b ha hacyc hnot hb Npow Kpow u ⟨pu, qu, hInside.symm⟩ hFraction.isInfix
  have hTwo : u.length < 2 * a.toWord.length := by
    change 78 * b.toWord.length ≤ u.length at hLong
    omega
  have hTall := hData.original_mark_measure_gt j ((n : ℚ) / 2 - 77) htall
  have hTallLiteral : 93 * b.toWord.length < u.length := by
    have hbQ : (0 : ℚ) < b.toWord.length := Nat.cast_pos.mpr hbpos
    have hnQ : (491 : ℚ) ≤ n := by exact_mod_cast hbound
    have ht : (93 : ℚ) * b.toWord.length < (u.length : ℚ) := by
      change ((n : ℚ) / 2 - 77) * (b.toWord.length : ℚ) < (u.length : ℚ) at hTall
      have hcoefficient : (93 : ℚ) < (n : ℚ) / 2 - 77 := by linarith
      exact (mul_lt_mul_of_pos_right hcoefficient hbQ).trans hTall
    exact_mod_cast ht
  have hThirty := replicate_infix_period_of_long_short_fraction a.toWord b.toWord u
    Npow Kpow 30 ⟨pu, qu, hInside.symm⟩ hFraction.isInfix hTwo.le (by omega)
  obtain ⟨p, q, hpq⟩ := hThirty
  let phase := p ++ (List.replicate 15 b.toWord).flatten
  have hSplit : a.toWord = phase ++ (List.replicate 15 b.toWord).flatten ++ q := by
    have hThirtySplit : (List.replicate 30 b.toWord).flatten =
        (List.replicate 15 b.toWord).flatten ++ (List.replicate 15 b.toWord).flatten := by
      rw [show 30 = 15 + 15 by omega, List.replicate_add, List.flatten_append]
    simpa only [phase, hThirtySplit, List.append_assoc] using hpq.symm
  have hPhaseLong : 15 * b.toWord.length ≤ phase.length := by
    simp only [phase, List.length_append, PowerRemainder.length_flatten_replicate]
    omega
  let initial := L.toWord ++ (List.replicate 12 a.toWord).flatten ++ phase
  let between := q ++ a.toWord ++ phase
  let oldTail := q ++ (List.replicate (Npow - 15) a.toWord).flatten ++ R.toWord
  let newTail := q ++ endR.toWord
  let common := L.toWord ++ (List.replicate 15 a.toWord).flatten
  have hInitialLength : initial.length = L.toWord.length + 12 * a.toWord.length + phase.length := by
    simp only [initial, List.length_append, PowerRemainder.length_flatten_replicate]
  have hSplitPower : (List.replicate Npow a.toWord).flatten =
      (List.replicate 15 a.toWord).flatten ++ (List.replicate (Npow - 15) a.toWord).flatten := by
    rw [← List.flatten_append, ← List.replicate_add, Nat.add_sub_of_le hNpow]
  have hAcommon : A.toWord = common ++ ((List.replicate (Npow - 15) a.toWord).flatten ++
      R.toWord) := by
    rw [hAword, hSplitPower]
    simp only [common, List.append_assoc]
  have hBcommon : (L * a ^ 15 * endR).toWord = common ++ endR.toWord := by
    simpa only [common] using hEndWord
  have hjInside : (familyOcc ∅ j).1.length + u.length < common.length := by
    simp only [common, List.length_append, PowerRemainder.length_flatten_replicate]
    omega
  obtain ⟨tail, _hCommonCut, _hTailNonempty, _hOldTail, hEndMax⟩ :=
    hmax.in_common_prefix m n hm hn hbound s hprevCore A (L * a ^ 15 * endR)
      (familyOcc ∅ j).1 u (familyOcc ∅ j).2.2 common
      ((List.replicate (Npow - 15) a.toWord).flatten ++ R.toWord) endR.toWord
      hAcommon hBcommon hjInside
  obtain ⟨M, otherLengths, otherCores, otherCoreRoots, otherWords, otherOcc, otherRoots,
    otherLeft, otherRight, otherSideOcc, otherSideRoots, otherSignedOcc, otherSignedRoots,
    otherSignedLeft, otherSignedRight, otherSideCores, otherSideCoreRoots, otherCost,
    otherInteracts, otherAllowedLeft, otherAllowedRight, otherMinimum, otherCorners, otherChoice,
    otherJ, hRun, _hOtherJ, _hOtherJRoot, _hOtherJLength, _hOtherJCost⟩ :=
    exists_canonical_source_run_containing_actual_mark m n hm hn hbound s hs triangles hprev
      (L * a ^ 15 * endR) b hEndCanonical (familyOcc ∅ j).1 u (tail ++ endR.toWord) Kpow
      hEndMax hb hFraction hLong
  have hOtherData := hRun.toRankWinnerComparisonDataHypotheses
  have hCuts := (separated_marker_cuts_at_twelve_fourteen a.toWord phase
    (List.replicate 15 b.toWord).flatten q L.toWord R.toWord (Npow - 15) hSplit).1
  have hAcuts : A.toWord = initial ++ (List.replicate 15 b.toWord).flatten ++ between ++
      (List.replicate 15 b.toWord).flatten ++ oldTail := by
    have hCuts' : L.toWord ++ (List.replicate Npow a.toWord).flatten ++ R.toWord =
        initial ++ (List.replicate 15 b.toWord).flatten ++ between ++
          (List.replicate 15 b.toWord).flatten ++ oldTail := by
      simpa only [initial, between, oldTail, Nat.add_sub_of_le hNpow, List.append_assoc] using hCuts
    exact hAword.trans hCuts'
  have hBcuts : (L * a ^ 15 * endR).toWord = initial ++ (List.replicate 15 b.toWord).flatten ++
      between ++
      (List.replicate 15 b.toWord).flatten ++ newTail := by
    simpa only [initial, between, newTail, Nat.add_zero, List.replicate_zero, List.flatten_nil,
      List.nil_append, List.append_assoc] using hEndWord.trans
        (separated_marker_cuts_at_twelve_fourteen a.toWord phase
          (List.replicate 15 b.toWord).flatten q L.toWord endR.toWord 0 hSplit).1
  have hSpan := separated_marker_span_in_three_copies a.toWord phase
    (List.replicate 15 b.toWord).flatten q hSplit
  have hSpanLength : (between ++ (List.replicate 15 b.toWord).flatten).length =
      2 * a.toWord.length := by
    simpa only [between, List.append_assoc] using hSpan.2
  let selected := Finset.univ.filter (fun i : Fin N =>
    (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length ≤ initial.length)
  have hjSelected : j ∈ selected := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change (familyOcc ∅ j).1.length + u.length ≤ initial.length
    omega
  have hSelectedNonempty : selected.Nonempty := ⟨j, hjSelected⟩
  let last := selected.max' hSelectedNonempty
  have hLastSelected : last ∈ selected := Finset.max'_mem selected hSelectedNonempty
  let K := last.val + 1
  have hKN : K ≤ N := by dsimp only [K]; exact last.isLt
  have hCutIndex (i : Fin N) (hi : (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length ≤
      initial.length) :
      i.val < K := by
    have hiLast := Finset.le_max' selected i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    change i.val ≤ last.val at hiLast
    dsimp only [K]
    omega
  have hAllEnds (i : Fin K) : (familyOcc ∅ (Fin.castLE hKN i)).1.length +
      (familyOcc ∅ (Fin.castLE hKN i)).2.1.length ≤ initial.length := by
    have hiLast : Fin.castLE hKN i ≤ last := by
      change i.val ≤ last.val
      have hi := i.isLt
      dsimp only [K] at hi
      omega
    have hLastEnd := (Finset.mem_filter.mp hLastSelected).2
    rcases eq_or_lt_of_le hiLast with heq | hlt
    · simpa only [heq] using hLastEnd
    · have hend := (show IsMaximalRankOccurrence _ _ _ _ _ _ from (hData.family.stage ∅).maximal
        (Fin.castLE hKN i) (by simp)).end_lt_of_start_lt
        (words ∅) _ _ _ _ _ _ ((hData.family.stage ∅).maximal last (by simp))
            (hData.family.ordered hlt)
      omega
  obtain ⟨hKM, hCubeFull⟩ := rank_signed_prefix_cubes_eq_of_original_separated_marker_geometry
    hData.family hRun.family hData.signed hRun.signed hm hn hbound hs hprevCore
    b b a hb hb ha haCan hnot initial between oldTail newTail 3 hAcuts hBcuts
    (by simpa only [between, List.append_assoc] using hSpan.1)
    (by rw [hSpanLength])
    K hKN hAllEnds
  have hCube (T : Finset (Fin K)) (i : Fin K) := (hCubeFull T).choose_spec.2.2 i
  have hInitial (i : Fin K) :
      (otherOcc ∅ (Fin.castLE hKM i)).1 = (familyOcc ∅ (Fin.castLE hKN i)).1 ∧
      (otherOcc ∅ (Fin.castLE hKM i)).2.1 = (familyOcc ∅ (Fin.castLE hKN i)).2.1 ∧
      otherRoots ∅ (Fin.castLE hKM i) = familyRoots ∅ (Fin.castLE hKN i) := by
    have hOld := (hData.signed.side ∅ (Fin.castLE hKN i)).unprocessed (by simp)
    have hNew := (hRun.signed.side ∅ (Fin.castLE hKM i)).unprocessed (by simp)
    have hMatch := hCube ∅ i
    simp only [Finset.image_empty, hOld.1, hOld.2, hNew.1, hNew.2] at hMatch
    exact ⟨hMatch.1.symm, hMatch.2.1.symm, hMatch.2.2.symm⟩
  exact matched_run_of_cut_bounds hprevCore hb hbLength hLong huLength hbLength' hapos hbpos
    hPeriod hacyc hShort hTwo hTallLiteral p q hSplit hPhaseLong hInitialLength hAcommon
    hBcommon M otherLengths otherCores otherCoreRoots otherWords otherOcc otherRoots otherLeft
    otherRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots otherSignedLeft
    otherSignedRight otherSideCores otherSideCoreRoots otherCost otherInteracts
    otherAllowedLeft otherAllowedRight otherMinimum otherCorners otherChoice otherJ hRun
    _hOtherJLength hOtherData hjSelected hSelectedNonempty hKN hCutIndex hKM hCubeFull hCube
    hInitial
where
  matched_run_of_cut_bounds
      (hprevCore : ∀ i ≤ s - 1, RankCoreHypotheses m n i triangles)
      (hb : familyRoots ∅ j ^ n ∈ relators n s)
      (_ : (familyRoots ∅ j).toWord.length = lengths j)
      (_ : 78 * (familyRoots ∅ j).toWord.length ≤ (familyOcc ∅ j).2.1.length) :
      let b : FreeGroup (Fin m) := familyRoots ∅ j
      let u : List (Fin m × Bool) := (familyOcc ∅ j).2.1
      ∀ (_ : u.length = (familyOcc ∅ j).2.1.length),
      ∀ (_ : (familyRoots ∅ j).toWord.length = b.toWord.length),
      ∀ (_ : 0 < a.toWord.length),
      ∀ (_ : 0 < b.toWord.length),
      ∀ (_ : (List.replicate Npow a.toWord).flatten <:+: A.toWord),
      ∀ (_ : FreeGroup.IsCyclicallyReduced a.toWord),
      ∀ (_ : u.length < a.toWord.length + b.toWord.length),
      ∀ (_ : u.length < 2 * a.toWord.length),
      ∀ (_ : 93 * b.toWord.length < u.length),
      ∀ (p : List (Fin m × Bool)),
      ∀ (q : List (Fin m × Bool)),
      let phase : List (Fin m × Bool) := p ++ (List.replicate 15 b.toWord).flatten
      ∀ (_ : a.toWord = phase ++ (List.replicate 15 b.toWord).flatten ++ q),
      ∀ (_ : 15 * b.toWord.length ≤ phase.length),
      let initial : List (Fin m × Bool) := L.toWord ++ (List.replicate 12 a.toWord).flatten ++
        phase
      let oldTail : List (Fin m × Bool) := q ++ (List.replicate (Npow - 15) a.toWord).flatten ++
        R.toWord
      let newTail : List (Fin m × Bool) := q ++ endR.toWord
      let common : List (Fin m × Bool) := L.toWord ++ (List.replicate 15 a.toWord).flatten
      ∀ (_ : initial.length = L.toWord.length + 12 * a.toWord.length + phase.length),
      ∀ (_ : A.toWord = common ++ ((List.replicate (Npow - 15) a.toWord).flatten ++ R.toWord)),
      ∀ (_ : (L * a ^ 15 * endR).toWord = common ++ endR.toWord),
      ∀ (M : ℕ),
      ∀ (otherLengths : Fin M → ℕ),
      ∀ (otherCores : Fin M → List (Fin m × Bool)),
      ∀ (otherCoreRoots : Fin M → FreeGroup (Fin m)),
      ∀ (otherWords : Finset (Fin M) → FreeGroup (Fin m)),
      ∀ (otherOcc : Finset (Fin M) → Fin M → List (Fin m × Bool) × List (Fin m × Bool) × List
        (Fin m × Bool)),
      ∀ (otherRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)),
      ∀ (otherLeft : Finset (Fin M) → Fin M → List (Fin m × Bool)),
      ∀ (otherRight : Finset (Fin M) → Fin M → List (Fin m × Bool)),
      ∀ (otherSideOcc : Finset (Fin M) → Fin M → List (Fin m × Bool) × List (Fin m × Bool) ×
        List (Fin m × Bool)),
      ∀ (otherSideRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)),
      ∀ (otherSignedOcc : Finset (Fin M) → Fin M → List (Fin m × Bool) × List (Fin m × Bool) ×
        List (Fin m × Bool)),
      ∀ (otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)),
      ∀ (otherSignedLeft : Finset (Fin M) → Fin M → List (Fin m × Bool)),
      ∀ (otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool)),
      ∀ (otherSideCores : Fin M → Bool → List (Fin m × Bool)),
      ∀ (otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m)),
      ∀ (otherCost : Fin M → Bool → Bool → Bool → ℚ),
      ∀ (otherInteracts : Fin M → Fin M → Prop),
      ∀ (otherAllowedLeft : Fin M → Bool → Prop),
      ∀ (otherAllowedRight : Fin M → Bool → Prop),
      ∀ (otherMinimum : Fin M → Bool → Bool × Bool),
      ∀ (otherCorners : Fin M → Bool → Finset (Fin M)),
      ∀ (otherChoice : ℕ → Bool),
      ∀ (otherJ : Fin M),
      ∀ (_ : RankWinnerRunHypotheses m n s M (L * a ^ 15 * endR) otherLengths otherCores
        otherCoreRoots otherWords otherOcc
        otherRoots otherLeft otherRight otherSideOcc otherSideRoots otherSignedOcc
        otherSignedRoots otherSignedLeft
        otherSignedRight otherSideCores otherSideCoreRoots otherCost otherInteracts
        otherAllowedLeft otherAllowedRight
        otherMinimum otherCorners otherChoice),
      ∀ (_ : otherLengths otherJ = b.toWord.length),
      ∀ (_ : RankWinnerComparisonDataHypotheses m n s M (L * a ^ 15 * endR) otherLengths
        otherCores otherCoreRoots otherWords
        otherOcc otherRoots otherLeft otherRight otherSideOcc otherSideRoots otherSignedOcc
        otherSignedRoots otherSignedLeft
        otherSignedRight otherSideCores otherSideCoreRoots otherCost otherInteracts
        otherAllowedLeft otherAllowedRight
        otherMinimum otherCorners),
      let selected : Finset (Fin N) := {i | (familyOcc ∅ i).1.length + (familyOcc ∅
        i).2.1.length ≤ initial.length}
      ∀ (_ : j ∈ selected),
      ∀ (hSelectedNonempty : selected.Nonempty),
      let last : Fin N := selected.max' hSelectedNonempty
      let K : ℕ := (↑last : ℕ) + 1
      ∀ (hKN : K ≤ N),
      ∀ (_ : ∀ (i : Fin N), (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length ≤
        initial.length → (↑i : ℕ) < K),
      ∀ (hKM : K ≤ M),
      ∀ (_ : ∀ (T : Finset (Fin K)),
        ∃ outputHead,
          (words (Finset.image (Fin.castLE hKN) T)).toWord = outputHead ++ (List.replicate 15
        b.toWord).flatten ++ oldTail ∧
            (otherWords (Finset.image (Fin.castLE hKM) T)).toWord =
                outputHead ++ (List.replicate 15 b.toWord).flatten ++ newTail ∧
              ∀ (q : Fin K),
                (signedOcc (Finset.image (Fin.castLE hKN) T) (Fin.castLE hKN q)).1 =
                    (otherSignedOcc (Finset.image (Fin.castLE hKM) T) (Fin.castLE hKM q)).1 ∧
                  (signedOcc (Finset.image (Fin.castLE hKN) T) (Fin.castLE hKN q)).2.1 =
                      (otherSignedOcc (Finset.image (Fin.castLE hKM) T) (Fin.castLE hKM q)).2.1
        ∧
                    signedRoots (Finset.image (Fin.castLE hKN) T) (Fin.castLE hKN q) =
                      otherSignedRoots (Finset.image (Fin.castLE hKM) T) (Fin.castLE hKM q)),
      ∀ (_ : ∀ (T : Finset (Fin K)) (i : Fin K),
        (signedOcc (Finset.image (Fin.castLE hKN) T) (Fin.castLE hKN i)).1 =
            (otherSignedOcc (Finset.image (Fin.castLE hKM) T) (Fin.castLE hKM i)).1 ∧
          (signedOcc (Finset.image (Fin.castLE hKN) T) (Fin.castLE hKN i)).2.1 =
              (otherSignedOcc (Finset.image (Fin.castLE hKM) T) (Fin.castLE hKM i)).2.1 ∧
            signedRoots (Finset.image (Fin.castLE hKN) T) (Fin.castLE hKN i) =
              otherSignedRoots (Finset.image (Fin.castLE hKM) T) (Fin.castLE hKM i)),
      ∀ (_ : ∀ (i : Fin K),
        (otherOcc ∅ (Fin.castLE hKM i)).1 = (familyOcc ∅ (Fin.castLE hKN i)).1 ∧
          (otherOcc ∅ (Fin.castLE hKM i)).2.1 = (familyOcc ∅ (Fin.castLE hKN i)).2.1 ∧
            otherRoots ∅ (Fin.castLE hKM i) = familyRoots ∅ (Fin.castLE hKN i)),
      ∃ (M : ℕ) (otherLengths : Fin M → ℕ),
      ∃ otherCores : Fin M → List (Fin m × Bool), ∃ otherCoreRoots : Fin M → FreeGroup (Fin m),
      ∃ otherWords : Finset (Fin M) → FreeGroup (Fin m),
      ∃ otherOcc : Finset (Fin M) → Fin M →
        List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
      ∃ otherRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m),
      ∃ otherLeft otherRight : Finset (Fin M) → Fin M → List (Fin m × Bool),
      ∃ otherSideOcc : Finset (Fin M) → Fin M →
        List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
      ∃ otherSideRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m),
      ∃ otherSignedOcc : Finset (Fin M) → Fin M →
        List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
      ∃ otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m),
      ∃ otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool),
      ∃ otherSideCores : Fin M → Bool → List (Fin m × Bool),
      ∃ otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m),
      ∃ otherCost : Fin M → Bool → Bool → Bool → ℚ,
      ∃ otherInteracts : Fin M → Fin M → Prop,
      ∃ otherAllowedLeft otherAllowedRight : Fin M → Bool → Prop,
      ∃ otherMinimum : Fin M → Bool → Bool × Bool,
      ∃ otherCorners : Fin M → Bool → Finset (Fin M), ∃ otherChoice : ℕ → Bool, ∃ otherJ : Fin M,
        RankWinnerRunHypotheses m n s M (L * a ^ 15 * endR) otherLengths otherCores otherCoreRoots
            otherWords otherOcc otherRoots
          otherLeft otherRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
              otherSignedLeft otherSignedRight
          otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
              otherAllowedRight otherMinimum otherCorners otherChoice ∧
        lengths j = otherLengths otherJ ∧
        (∀ (own : Bool) (p : Bool × Bool),
          (signedOcc (if own then insert j (Finset.univ.filter (fun i : Fin N =>
            (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true)))
            else Finset.univ.filter (fun i : Fin N =>
              (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true))) j).2.1 =
          (otherSignedOcc (if own then insert otherJ (Finset.univ.filter (fun i : Fin M =>
            (i ⋖ otherJ ∧ p.1 = true) ∨ (otherJ ⋖ i ∧ p.2 = true)))
            else Finset.univ.filter (fun i : Fin M =>
              (i ⋖ otherJ ∧ p.1 = true) ∨ (otherJ ⋖ i ∧ p.2 = true))) otherJ).2.1) ∧
        (∀ bit, (allowedLeft j bit ↔ otherAllowedLeft otherJ bit) ∧
          (allowedRight j bit ↔ otherAllowedRight otherJ bit)) ∧
        ∃ (K : ℕ) (hKN : K ≤ N) (hKM : K ≤ M) (jK : Fin K),
          Fin.castLE hKN jK = j ∧ Fin.castLE hKM jK = otherJ ∧ jK.val + 1 < K ∧
          ∃ (c : FreeGroup (Fin m)) (oldTail newTail : List (Fin m × Bool)),
            c = familyRoots ∅ j ∧ c ^ n ∈ relators n s ∧
            ∀ T : Finset (Fin K), ∃ outputHead : List (Fin m × Bool),
              (words (T.image (Fin.castLE hKN))).toWord =
                outputHead ++ (List.replicate 15 c.toWord).flatten ++ oldTail ∧
              (otherWords (T.image (Fin.castLE hKM))).toWord =
                outputHead ++ (List.replicate 15 c.toWord).flatten ++ newTail ∧
              ∀ q : Fin K,
                (signedOcc (T.image (Fin.castLE hKN)) (Fin.castLE hKN q)).1 =
                  (otherSignedOcc (T.image (Fin.castLE hKM)) (Fin.castLE hKM q)).1 ∧
                (signedOcc (T.image (Fin.castLE hKN)) (Fin.castLE hKN q)).2.1 =
                  (otherSignedOcc (T.image (Fin.castLE hKM)) (Fin.castLE hKM q)).2.1 ∧
                signedRoots (T.image (Fin.castLE hKN)) (Fin.castLE hKN q) =
                  otherSignedRoots (T.image (Fin.castLE hKM)) (Fin.castLE hKM q) := by
    classical
    intro b u huLength hbLength' hapos hbpos hPeriod hacyc hShort hTwo hTallLiteral p q phase
      hSplit hPhaseLong initial oldTail newTail common hInitialLength hAcommon hBcommon M
      otherLengths otherCores otherCoreRoots otherWords otherOcc otherRoots otherLeft otherRight
      otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots otherSignedLeft
      otherSignedRight otherSideCores otherSideCoreRoots otherCost otherInteracts
      otherAllowedLeft otherAllowedRight otherMinimum otherCorners otherChoice otherJ hRun
      _hOtherJLength hOtherData selected hjSelected hSelectedNonempty last K hKN hCutIndex hKM
      hCubeFull hCube hInitial
    have hjK : j.val < K := hCutIndex j (Finset.mem_filter.mp hjSelected).2
    let jK : Fin K := ⟨j.val, hjK⟩
    have hjKValue : jK.val = j.val := rfl
    have hjCastValue : (Fin.castLE hKN jK).val = j.val := rfl
    have hjCast : Fin.castLE hKN jK = j := Fin.ext rfl
    have hJNext : j.val + 1 < K := by
      have hphase : ((familyOcc ∅ j).1.length - L.toWord.length) % a.toWord.length =
          ((familyOcc ∅ j).1.length - L.toWord.length + a.toWord.length) % a.toWord.length := by
        simp only [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
      obtain ⟨next, hBody, _hRoot, _hLength, hStart⟩ :=
        exists_certification_original_label_at_periodic_position hm hn hbound hprevCore hData.family
          a L.toWord R.toWord Npow hAword j hLeft hRight
          ((familyOcc ∅ j).1.length - L.toWord.length + a.toWord.length) (by omega)
          (by have := Nat.mul_le_mul_right a.toWord.length hNpow; omega) hphase
      have hjNext : j < next := hData.family.ordered.lt_iff_lt.mp (by omega)
      have hNextSelected : next.val < K := hCutIndex next (by rw [hBody]; omega)
      change j.val < next.val at hjNext
      omega
    have hOtherCutIndex (i : Fin M)
        (hi : (otherOcc ∅ i).1.length + (otherOcc ∅ i).2.1.length ≤ initial.length) :
        i.val < K := by
      have hInitialCommon : initial.length < common.length := by
        have hlen := congrArg List.length hSplit
        simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hlen
        simp only [common, List.length_append, PowerRemainder.length_flatten_replicate]
        omega
      obtain ⟨i', _tail, hvalue, _hCommon, _hTail, hMark, _hRoot, _hLength⟩ :=
        rank_original_label_value_in_common_prefix hRun.family hData.family hm hn hbound hprevCore
          common endR.toWord ((List.replicate (Npow - 15) a.toWord).flatten ++ R.toWord)
          hBcommon hAcommon i (hi.trans_lt hInitialCommon)
      have hi' : i'.val < K := hCutIndex i' (by simpa only [hMark] using hi)
      omega
    have hStopOld (own : Bool) (ha' : jK.val + 1 < N) (t : ℕ) (g : ℕ → Bool)
        (mask : Finset (Fin N)) (W : FreeGroup (Fin m))
        (hScan : RankCertificationScanWordHypotheses m n s N lengths words signedOcc signedRoots
          jK.val t ha' own (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence q then 31
              else 0) g mask W) :
        jK.val + t + 1 < K := by
      obtain ⟨next, hNext, _hBody, _hRoot, _hLength, hEnd, _hEarlier⟩ :=
        exists_periodic_original_beyond_scan_and_next_in_left_window hm hn hbound
          (by omega) hprevCore
          hData.family hData.original_upper hData.signed hData.tables hScan a ha hacyc hnot L.toWord
              R.toWord Npow hNpow
          hAword j hLeft hRight hShort le_rfl hNear
      have hNextK := hCutIndex next (by omega)
      omega
    have hStopNew (own : Bool) (ha' : jK.val + 1 < M) (t : ℕ) (g : ℕ → Bool)
        (mask : Finset (Fin M)) (W : FreeGroup (Fin m))
        (hScan : RankCertificationScanWordHypotheses m n s M otherLengths otherWords otherSignedOcc
            otherSignedRoots
          jK.val t ha' own (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence q then 31
              else 0) g mask W) :
        jK.val + t + 1 < K := by
      have hJ := hInitial jK
      rw [hjCast] at hJ
      have hRightNew : (otherOcc ∅ (Fin.castLE hKM jK)).1.length +
          (otherOcc ∅ (Fin.castLE hKM jK)).2.1.length < L.toWord.length + 15 * a.toWord.length := by
        rw [hJ.1, hJ.2.1]
        omega
      obtain ⟨next, hNext, _hBody, _hRoot, _hLength, hEnd, _hEarlier⟩ :=
        exists_periodic_original_beyond_scan_and_next_in_left_window hm hn hbound
          (by omega) hprevCore
          hRun.family hRun.original_upper hRun.signed hRun.tables hScan a ha hacyc hnot L.toWord
              endR.toWord 15 le_rfl
          hEndWord (Fin.castLE hKM jK) (by rw [hJ.1]; exact hLeft) hRightNew
          (by rw [hJ.2.1, hJ.2.2]; exact hShort) le_rfl (by
            change (otherOcc ∅ (Fin.castLE hKM jK)).1.length ≤ L.toWord.length + 6 * a.toWord.length
            rw [hJ.1]
            exact hNear)
      have hNextK := hOtherCutIndex next (by rw [hJ.2.2] at hEnd; omega)
      omega
    obtain ⟨hPeriod, hMatchingRows, hAllowed⟩ :=
      rank_winner_matching_prefix_rows_and_admissibility hData hm hn hbound (by omega) hprevCore
        hOtherData hKN hKM (fun T i => ⟨(hCube T i).2.1, (hCube T i).2.2⟩)
        jK hJNext hStopOld hStopNew
    refine ⟨M, otherLengths, otherCores, otherCoreRoots, otherWords, otherOcc, otherRoots,
      otherLeft, otherRight, otherSideOcc, otherSideRoots, otherSignedOcc, otherSignedRoots,
      otherSignedLeft, otherSignedRight, otherSideCores, otherSideCoreRoots, otherCost,
      otherInteracts, otherAllowedLeft, otherAllowedRight, otherMinimum, otherCorners, otherChoice,
      Fin.castLE hKM jK, hRun, ?_, ?_, ?_, ?_⟩
    · simpa only [hjCast] using hPeriod
    · simpa only [hjCast] using hMatchingRows
    · simpa only [hjCast] using hAllowed
    · exact ⟨K, hKN, hKM, jK, hjCast, rfl, hJNext, b, oldTail, newTail, rfl, hb, hCubeFull⟩

include hData in
/-- Project the retained actual matched run to the original marked-row
contract, using the same bit pair in both directions. -/
theorem rank_left_periodic_canonical_end_marked_rows
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (hA : A ∈ canonicalWords n (s - 1))
    (a L R endR : FreeGroup (Fin m)) (Npow : ℕ) (hNpow : 15 ≤ Npow)
    (ha : IsPrimitive a) (hnot : a ^ n ∉ (⋃ i ≤ s, relators n i))
    (hAword : A.toWord = L.toWord ++ (List.replicate Npow a.toWord).flatten ++ R.toWord)
    (hEndWord : (L * a ^ 15 * endR).toWord =
      L.toWord ++ (List.replicate 15 a.toWord).flatten ++ endR.toWord)
    (hEndCanonical : L * a ^ 15 * endR ∈ canonicalWords n s)
    (j : Fin N) (htall : (n : ℚ) / 2 - 77 < cost j false false false)
    (hLeft : L.toWord.length < (familyOcc ∅ j).1.length)
    (hRight : (familyOcc ∅ j).1.length + (familyOcc ∅ j).2.1.length <
      L.toWord.length + Npow * a.toWord.length)
    (hNear : (familyOcc ∅ j).1.length ≤ L.toWord.length + 6 * a.toWord.length) :
    RankWinnerObservedMarkedRowsHypotheses m n s (L * a ^ 15 * endR) (lengths j)
      (fun own p => (signedOcc (if own then insert j (Finset.univ.filter (fun i : Fin N =>
          (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true)))
        else Finset.univ.filter (fun i : Fin N =>
          (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true))) j).2.1)
      (fun p => allowedLeft j p.1 ∧ allowedRight j p.2) := by
  obtain ⟨M, otherLengths, otherCores, otherCoreRoots, otherWords, otherOcc, otherRoots,
    otherLeft, otherRight, otherSideOcc, otherSideRoots, otherSignedOcc, otherSignedRoots,
    otherSignedLeft, otherSignedRight, otherSideCores, otherSideCoreRoots, otherCost,
    otherInteracts, otherAllowedLeft, otherAllowedRight, otherMinimum, otherCorners, otherChoice,
    otherJ, hRun, hPeriod, hRows, hAllowed, _hPhysical⟩ :=
    exists_rank_left_periodic_canonical_end_matched_run hData hm hn hbound hs hprev hA
      a L R endR Npow hNpow ha hnot hAword hEndWord hEndCanonical j htall hLeft hRight hNear
  refine ⟨⟨M, otherLengths, otherCores, otherCoreRoots, otherWords, otherOcc, otherRoots,
    otherLeft, otherRight, otherSideOcc, otherSideRoots, otherSignedOcc, otherSignedRoots,
    otherSignedLeft, otherSignedRight, otherSideCores, otherSideCoreRoots, otherCost,
    otherInteracts, otherAllowedLeft, otherAllowedRight, otherMinimum, otherCorners, otherChoice,
    otherJ, hRun, hPeriod, ?_⟩⟩
  intro own
  constructor
  · intro p hp
    exact ⟨p, (hAllowed p.1).1.mp hp.1, (hAllowed p.2).2.mp hp.2, (hRows own p).symm⟩
  · intro p hp
    exact ⟨p, ⟨(hAllowed p.1).1.mpr hp.1, (hAllowed p.2).2.mpr hp.2⟩, hRows own p⟩

end LeftPeriodicEnd

end BurnsideX.Proof
