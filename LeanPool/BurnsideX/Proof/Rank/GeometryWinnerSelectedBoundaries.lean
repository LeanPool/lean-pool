/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.GeometryWinnerFrameInterface
public import LeanPool.BurnsideX.Proof.Turns.SelectedTypeTwo

/-! # One selected singleton boundary, with its actual marked complementary core -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Construct the selected two-triangle boundary of an original family
label and identify its maximal complement with the prescribed signed mark.
The same witnesses retain their rank-one shape and their short physical
offsets, before any choice of first or last changed label. -/
theorem exists_rank_selected_singleton_boundaries_with_selected_marked_caps {m n : ℕ} (hm : 2 ≤ m)
    (hn : Odd n)
    (hbound : 491 ≤ n) {s : ℕ} (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    {A : FreeGroup (Fin m)} {N : ℕ} {E : Fin N → Fin N → Prop} [DecidableRel E]
    {lengths : Fin N → ℕ}
    {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hFamily : RankCertificationFamilyHypotheses m n s N A
      E
      lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hSigned : RankCertificationSignedFamilyHypotheses m n s N
      E
      lengths words familyOcc familyRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots)
    (j : Fin N) :
    ∃ p q : FreeGroup (Fin m),
      RankChosenTurnBoundaryHypotheses (triangles := triangles) m n s (words {j})
        (familyOcc ∅ j).1 (familyOcc ∅ j).2.1 (familyOcc ∅ j).2.2
        (familyRoots ∅ j) p q ∧
      p.toWord <+: (signedOcc {j} j).1 ++ signedLeft {j} j ++ sideCores j true ∧
      q.toWord <:+ sideCores j true ++ signedRight {j} j ++ (signedOcc {j} j).2.2 ∧
      p.toWord.length < (signedOcc {j} j).1.length + 15 * lengths j ∧
      q.toWord.length < (signedOcc {j} j).2.2.length + 15 * lengths j ∧
      ∃ d₁ d₂ d₃ e : FreeGroup (Fin m), ∃ middle tail capLeft : List (Fin m × Bool),
        RankComplementDiagramHypotheses m n s (familyOcc ∅ j).1
          ((familyRoots ∅ j ^ n)⁻¹ * FreeGroup.mk (familyOcc ∅ j).2.1).toWord
          (words {j}) p d₁ d₂ d₃ e (signedRoots {j} j) middle tail
          (signedOcc {j} j) (lengths j) ∧
        p.toWord ++ d₃.toWord = (signedOcc {j} j).1 ++ capLeft ∧
        capLeft.length < 15 * lengths j ∧
        (∃ H K p₁ q₁ X : FreeGroup (Fin m),
          H ∈ canonicalWords n (s - 1) ∧ K ∈ canonicalWords n (s - 1) ∧
          triangles (s - 1) H K = (p₁, q₁, X, d₁, d₂, d₃)) := by
  classical
  have hcores : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  let C := words ∅
  let a := familyRoots ∅ j
  let L := (familyOcc ∅ j).1
  let u := (familyOcc ∅ j).2.1
  let R := (familyOcc ∅ j).2.2
  let v := (a ^ n)⁻¹ * FreeGroup.mk u
  have hj : j ∈ Finset.univ \ (∅ : Finset (Fin N)) := by simp
  have hstage := hFamily.stage ∅
  have ha : a ^ n ∈ relators n s := hstage.relator j hj
  have hperiodLength : a.toWord.length = lengths j := hstage.period_length j hj
  have hmark : IsMaximalRankOccurrence n s C L u R := hstage.maximal j hj
  obtain ⟨K, hu⟩ := hstage.fractional j hj
  have hlo : 15 * a.toWord.length ≤ u.length := by
    rw [hperiodLength]
    exact (Nat.mul_le_mul_right (lengths j) (by omega : 15 ≤ 78)).trans
      (hFamily.original_bounds j).1
  have hupper : u.length ≤ (n - 122) * a.toWord.length := by
    simpa only [hperiodLength] using (hFamily.original_bounds j).2
  have hhi : u.length ≤ (n - 30) * a.toWord.length :=
    hupper.trans (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨B, p, q, d₁, d₂, d₃, e₁, e₂, e₃, middle, _, hB, hD, hE,
    hshapes, _, hL, hR, hraw, hword, hmiddleBudget, hDselected, hEselected⟩ :=
    exists_selected_type_two_rank_turn_of_length_bounds m n hm hn hbound s (by omega)
      hprev a C v ha hstage.canonical L u R hmark K hu hlo hhi rfl
  have htarget : B = words {j} := hB.trans (by
    simpa only [Finset.insert_empty, v, a, L, u, R, mul_assoc] using
      (hFamily.face ∅ j hj).2.1.symm)
  rw [htarget] at hword
  have hroot := root_properties_of_pow_mem_relators n s (by omega) (by omega) a ha
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun hz => hroot.1.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz))
  have huN : u.length ≤ n * a.toWord.length :=
    hupper.trans (Nat.mul_le_mul_right _ (Nat.sub_le n 122))
  obtain ⟨hVprefix, hVlength⟩ := complement_prefix_and_length
    a hroot.2 n u K hu huN v rfl
  have hsplitLength : n * a.toWord.length =
      (n - 122) * a.toWord.length + 122 * a.toWord.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel ((Nat.le_add_right 122 369).trans hbound)]
  have hVlong : 122 * a.toWord.length ≤ v.toWord.length :=
    Nat.le_of_add_le_add_left (calc
      (n - 122) * a.toWord.length + 122 * a.toWord.length = n * a.toWord.length :=
        hsplitLength.symm
      _ = u.length + v.toWord.length := hVlength.symm
      _ ≤ (n - 122) * a.toWord.length + v.toWord.length := Nat.add_le_add_right hupper _)
  have hmiddleLong : 16 * a.toWord.length ≤ middle.length := by omega
  have hsourceWord : C.toWord =
      p.toWord ++ d₁.toWord ++ u ++ e₂.toWord ++ q.toWord := by
    have h := ((isMaximalRankOccurrence_iff n s C L u R).mp hmark).2.1
    simpa only [hL, hR, List.append_assoc] using h
  have huPrefix : u <+: (List.replicate n a.toWord).flatten :=
    prefix_replicate_of_prefix_length_le a.toWord u K n hu huN
  obtain ⟨M, capLeft, capRight, T, b, J, hnewMax, hb, hnewPeriod, hbLength,
    hprefix, hsuffix, hcapLeft, hcapRight, _, _⟩ :=
    exists_bounded_maximal_complement_prolongation m n hm hn hbound s (by omega)
      hcores C (words {j}) a v p q d₁ d₂ d₃ e₁ e₂ e₃ hstage.canonical ha hD hE
      u middle hsourceWord hword huPrefix rfl hraw hlo hmiddleLong
  have hprefixLength := congrArg List.length hprefix
  have hsuffixLength := congrArg List.length hsuffix
  simp only [List.length_append] at hprefixLength hsuffixLength
  have hFresh : RankComplementDiagramHypotheses m n s L v.toWord
      (words {j}) p d₁ d₂ d₃ e₁ b middle (e₃.toWord ++ q.toWord)
      (M, capLeft ++ middle ++ capRight, T) a.toWord.length := {
    triangle := hD
    free_right := hE.free.1
    left := hL
    raw := hraw
    word := by simpa only [List.append_assoc] using hword
    maximal := hnewMax
    relator := hb
    fractional := ⟨J, hnewPeriod⟩
    period_length := hbLength
    contains_start := by dsimp only; omega
    contains_end := by dsimp only; simp only [List.length_append]; omega }
  obtain ⟨p₀, d₁₀, d₂₀, d₃₀, e₀, middle₀, tail₀, hOld⟩ :=
    hSigned.processed_diagram {j} j (by simp)
  simp only [Finset.erase_singleton] at hOld
  have hainv : a⁻¹ ^ n ∈ relators n s := by
    simpa only [inv_pow] using relators_inv_of_core n s (by omega) (by omega)
      hcores (a ^ n) ha
  obtain ⟨hsame, hrootSame⟩ := rank_complement_witness_data_eq m n hm hn hbound s (by omega)
    hcores a⁻¹ hainv L v.toWord n
    (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hVprefix)
    (by simp only [FreeGroup.toWord_inv, FreeGroup.invRev_length]; omega)
    (words {j}) (hSigned.side {j} j).canonical
    p₀ d₁₀ d₂₀ d₃₀ e₀ (signedRoots {j} j) p d₁ d₂ d₃ e₁ b
    middle₀ tail₀ middle (e₃.toWord ++ q.toWord)
    (signedOcc {j} j) (M, capLeft ++ middle ++ capRight, T)
    (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length, hperiodLength] using hOld)
    (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hFresh)
  have hleftContext : (signedOcc {j} j).1 = M := congrArg (fun t => t.1) hsame
  have hrightContext : (signedOcc {j} j).2.2 = T := congrArg (fun t => t.2.2) hsame
  have hPshort : p.toWord.length < (signedOcc {j} j).1.length + 15 * lengths j := by
    rw [hleftContext, ← hperiodLength]
    omega
  have hQshort : q.toWord.length < (signedOcc {j} j).2.2.length + 15 * lengths j := by
    rw [hrightContext, ← hperiodLength]
    omega
  have hPword : p.toWord <+: (words {j}).toWord := by
    refine ⟨d₃.toWord ++ middle ++ e₃.toWord ++ q.toWord, ?_⟩
    simpa only [List.append_assoc] using hword.symm
  have hQword : q.toWord <:+ (words {j}).toWord :=
    ⟨p.toWord ++ d₃.toWord ++ middle ++ e₃.toWord, hword.symm⟩
  have hcoreWord := hSigned.core_decomposition {j} j
  simp only [Finset.mem_singleton_self, ↓reduceIte] at hcoreWord
  have hmarkedWord := ((isMaximalRankOccurrence_iff n s (words {j})
    (signedOcc {j} j).1 (signedOcc {j} j).2.1 (signedOcc {j} j).2.2).mp
      (hSigned.side {j} j).maximal).2.1
  have hprotectedPrefix :
      (signedOcc {j} j).1 ++ signedLeft {j} j ++ sideCores j true <+: (words {j}).toWord := by
    refine ⟨signedRight {j} j ++ (signedOcc {j} j).2.2, ?_⟩
    rw [hmarkedWord, hcoreWord]
    simp only [List.append_assoc]
  have hprotectedSuffix :
      sideCores j true ++ signedRight {j} j ++ (signedOcc {j} j).2.2 <:+ (words {j}).toWord := by
    refine ⟨(signedOcc {j} j).1 ++ signedLeft {j} j, ?_⟩
    rw [hmarkedWord, hcoreWord]
    simp only [List.append_assoc]
  have hcoreLong := hSigned.core_long j true
  refine ⟨p, q, ⟨⟨d₁, d₂, d₃, e₁, e₂, e₃, middle,
    hD, hE, hshapes, hL, hR, hraw, hword, hDselected, hEselected⟩⟩, ?_, ?_, hPshort, hQshort, ?_⟩
  · apply List.prefix_of_prefix_length_le hPword hprotectedPrefix
    simp only [List.length_append]
    omega
  · apply List.suffix_of_suffix_length_le hQword hprotectedSuffix
    simp only [List.length_append]
    omega
  · refine ⟨d₁, d₂, d₃, e₁, middle, e₃.toWord ++ q.toWord, capLeft, ?_, ?_, ?_, hDselected⟩
    · simpa only [hsame, hrootSame, hperiodLength] using hFresh
    · simpa only [hleftContext] using hprefix
    · simpa only [hperiodLength] using hcapLeft

/-- Preserve the original marked-cap API by projection. -/
theorem exists_rank_selected_singleton_boundaries_with_marked_caps {m n : ℕ} (hm : 2 ≤ m)
    (hn : Odd n)
    (hbound : 491 ≤ n) {s : ℕ} (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    {A : FreeGroup (Fin m)} {N : ℕ} {E : Fin N → Fin N → Prop} [DecidableRel E]
    {lengths : Fin N → ℕ}
    {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hFamily : RankCertificationFamilyHypotheses m n s N A
      E
      lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hSigned : RankCertificationSignedFamilyHypotheses m n s N
      E
      lengths words familyOcc familyRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots)
    (j : Fin N) :
    ∃ p q : FreeGroup (Fin m),
      RankChosenTurnBoundaryHypotheses (triangles := triangles) m n s (words {j})
        (familyOcc ∅ j).1 (familyOcc ∅ j).2.1 (familyOcc ∅ j).2.2
        (familyRoots ∅ j) p q ∧
      p.toWord <+: (signedOcc {j} j).1 ++ signedLeft {j} j ++ sideCores j true ∧
      q.toWord <:+ sideCores j true ++ signedRight {j} j ++ (signedOcc {j} j).2.2 ∧
      p.toWord.length < (signedOcc {j} j).1.length + 15 * lengths j ∧
      q.toWord.length < (signedOcc {j} j).2.2.length + 15 * lengths j ∧
      ∃ d₁ d₂ d₃ e : FreeGroup (Fin m), ∃ middle tail capLeft : List (Fin m × Bool),
        RankComplementDiagramHypotheses m n s (familyOcc ∅ j).1
          ((familyRoots ∅ j ^ n)⁻¹ * FreeGroup.mk (familyOcc ∅ j).2.1).toWord
          (words {j}) p d₁ d₂ d₃ e (signedRoots {j} j) middle tail
          (signedOcc {j} j) (lengths j) ∧
        p.toWord ++ d₃.toWord = (signedOcc {j} j).1 ++ capLeft ∧
        capLeft.length < 15 * lengths j := by
  obtain ⟨p, q, hChosen, hP, hQ, hPshort, hQshort,
      d₁, d₂, d₃, e, middle, tail, capLeft, hActual, hCap, hShort, _hSelected⟩ :=
    exists_rank_selected_singleton_boundaries_with_selected_marked_caps hm hn hbound hs hprev
      hFamily hSigned j
  exact ⟨p, q, hChosen, hP, hQ, hPshort, hQshort,
    d₁, d₂, d₃, e, middle, tail, capLeft, hActual, hCap, hShort⟩

/-- The selected boundary interface is the projection of the SAME marked
cap construction. Its original statement and argument order are preserved. -/
theorem exists_rank_selected_singleton_boundaries {m n : ℕ} (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) {s : ℕ} (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    {A : FreeGroup (Fin m)} {N : ℕ} {E : Fin N → Fin N → Prop} [DecidableRel E]
    {lengths : Fin N → ℕ}
    {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hFamily : RankCertificationFamilyHypotheses m n s N A
      E
      lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hSigned : RankCertificationSignedFamilyHypotheses m n s N
      E
      lengths words familyOcc familyRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots)
    (j : Fin N) :
    ∃ p q : FreeGroup (Fin m),
      RankChosenTurnBoundaryHypotheses (triangles := triangles) m n s (words {j})
        (familyOcc ∅ j).1 (familyOcc ∅ j).2.1 (familyOcc ∅ j).2.2
        (familyRoots ∅ j) p q ∧
      p.toWord <+: (signedOcc {j} j).1 ++ signedLeft {j} j ++ sideCores j true ∧
      q.toWord <:+ sideCores j true ++ signedRight {j} j ++ (signedOcc {j} j).2.2 ∧
      p.toWord.length < (signedOcc {j} j).1.length + 15 * lengths j ∧
      q.toWord.length < (signedOcc {j} j).2.2.length + 15 * lengths j := by
  obtain ⟨p, q, hboundary, hP, hQ, hPshort, hQshort, _⟩ :=
    exists_rank_selected_singleton_boundaries_with_marked_caps hm hn hbound hs
      hprev hFamily hSigned j
  exact ⟨p, q, hboundary, hP, hQ, hPshort, hQshort⟩

end BurnsideX.Proof
