/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.GeometryWinnerSelectedBoundaries
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationProcessedReserves
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerExtremePersistence
public import LeanPool.BurnsideX.Proof.Turns.MaximalOrder

/-! # Singleton extremal diagrams and their protected outside cuts -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

variable (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
  (r : ℕ) (hr : 1 ≤ r)
  (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
    FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
  (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)

include hm hn hbound hr hprev in
/-- Select the two actual singleton diagrams with their outside cuts
inside the protected singleton core prefixes/suffixes. Retain disjoint final
outside ends and the aligned no-change law. Finite persistence through partial
masks is a separate proved consequence of the signed face laws. At rank two
the same chosen diagrams must retain the derived selected rank-one shape;
the strengthened construction follows from the selected old triangles. -/
theorem exists_rank_product_winner_extremal_singleton_diagrams
    (_hnormal : RankNormalizationHypotheses m n (r + 1))
    (_hgluing : RankPeriodicGluingHypotheses m n (r + 1))
    (A B p₀ q₀ X C L Q R U V : FreeGroup (Fin m))
    (_hA : A ∈ canonicalWords n (r + 1)) (_hB : B ∈ canonicalWords n (r + 1))
    (hprepared : RankPreparedProductHypotheses m n (r + 1) ((n : ℚ) / 2 + 46)
      A B p₀ q₀ X C L Q R U V)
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
    (corners : Fin N → Bool → Finset (Fin N)) (choice : ℕ → Bool)
    (hRun : RankWinnerRunHypotheses m n (r + 1) N C lengths cores coreRoots words familyOcc
        familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice)
    (i j : Fin N)
    (hi : i ∈ Finset.univ.filter (fun k : Fin N => choice k.val = true))
    (hj : j ∈ Finset.univ.filter (fun k : Fin N => choice k.val = true))
    (hextreme : ∀ k ∈ Finset.univ.filter (fun k : Fin N => choice k.val = true),
      i ≤ k ∧ k ≤ j) :
    ∃ p q P Qᵢ Pⱼ Q' : FreeGroup (Fin m),
      RankChosenTurnBoundaryHypotheses (triangles := triangles) m n (r + 1) (words {i})
        (familyOcc ∅ i).1 (familyOcc ∅ i).2.1 (familyOcc ∅ i).2.2
        (familyRoots ∅ i) P Qᵢ ∧
      RankChosenTurnBoundaryHypotheses (triangles := triangles) m n (r + 1) (words {j})
        (familyOcc ∅ j).1 (familyOcc ∅ j).2.1 (familyOcc ∅ j).2.2
        (familyRoots ∅ j) Pⱼ Q' ∧
      P.toWord <+: (signedOcc {i} i).1 ++ signedLeft {i} i ++ sideCores i true ∧
      Q'.toWord <:+ sideCores j true ++ signedRight {j} j ++ (signedOcc {j} j).2.2 ∧
      p.toWord <+: L.toWord ∧ p.toWord <+: P.toWord ∧ (p = L ∨ p = P) ∧
      q.toWord <:+ R.toWord ∧ q.toWord <:+ Q'.toWord ∧ (q = R ∨ q = Q') ∧
      p.toWord.length + q.toWord.length ≤
        (words (Finset.univ.filter (fun k : Fin N => choice k.val = true))).toWord.length ∧
      (p = p₀ → q = q₀ →
        words (Finset.univ.filter (fun k : Fin N => choice k.val = true)) =
          rankCanonicalForm n r (A * B)) := by
  classical
  have hprev' : ∀ k, k ≤ (r + 1) - 1 → RankConstructionHypotheses m n k triangles := by
    simpa only [Nat.add_sub_cancel] using hprev
  obtain ⟨P, Qᵢ, hdi, hP, _, hPshort, _⟩ :=
    exists_rank_selected_singleton_boundaries hm hn hbound (by omega : 2 ≤ r + 1)
      hprev' hRun.family hRun.signed i
  obtain ⟨Pⱼ, Q', hdj, _, hQ, _, hQshort⟩ :=
    exists_rank_selected_singleton_boundaries hm hn hbound (by omega : 2 ≤ r + 1)
      hprev' hRun.family hRun.signed j
  obtain ⟨d₁, d₂, d₃, e₁, e₂, e₃, middleᵢ, _, _, _, hLi, _, _, _, _, _⟩ := hdi.diagram
  obtain ⟨f₁, f₂, f₃, g₁, g₂, g₃, middleⱼ, _, _, _, _, hRj, _, _, _, _⟩ := hdj.diagram
  have hstage := hRun.family.stage ∅
  have hi0 : i ∈ Finset.univ \ (∅ : Finset (Fin N)) := by simp
  have hj0 : j ∈ Finset.univ \ (∅ : Finset (Fin N)) := by simp
  have hwordi := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
    (hstage.maximal i hi0)).2.1
  have hwordj := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
    (hstage.maximal j hj0)).2.1
  rw [hRun.family.source] at hwordi hwordj
  have hPsource : P.toWord <+: C.toWord := by
    refine (show P.toWord <+: (familyOcc ∅ i).1 from ⟨d₁.toWord, hLi.symm⟩).trans ?_
    exact ⟨(familyOcc ∅ i).2.1 ++ (familyOcc ∅ i).2.2,
      by simpa only [List.append_assoc] using hwordi.symm⟩
  have hQsource : Q'.toWord <:+ C.toWord := by
    refine (show Q'.toWord <:+ (familyOcc ∅ j).2.2 from ⟨g₂.toWord, hRj.symm⟩).trans ?_
    exact ⟨(familyOcc ∅ j).1 ++ (familyOcc ∅ j).2.1, hwordj.symm⟩
  have hLsource : L.toWord <+: C.toWord :=
    ⟨Q.toWord ++ R.toWord, by simpa only [List.append_assoc] using hprepared.word.symm⟩
  have hRsource : R.toWord <:+ C.toWord := ⟨L.toWord ++ Q.toWord, hprepared.word.symm⟩
  obtain ⟨p, hpL, hpP, hp⟩ : ∃ p : FreeGroup (Fin m),
      p.toWord <+: L.toWord ∧ p.toWord <+: P.toWord ∧ (p = L ∨ p = P) := by
    by_cases hlen : L.toWord.length ≤ P.toWord.length
    · exact ⟨L, List.prefix_refl _, List.prefix_of_prefix_length_le hLsource hPsource hlen,
        Or.inl rfl⟩
    · exact ⟨P, List.prefix_of_prefix_length_le hPsource hLsource (by omega),
        List.prefix_refl _, Or.inr rfl⟩
  obtain ⟨q, hqR, hqQ, hq⟩ : ∃ q : FreeGroup (Fin m),
      q.toWord <:+ R.toWord ∧ q.toWord <:+ Q'.toWord ∧ (q = R ∨ q = Q') := by
    by_cases hlen : R.toWord.length ≤ Q'.toWord.length
    · exact ⟨R, List.suffix_refl _, List.suffix_of_suffix_length_le hRsource hQsource hlen,
        Or.inl rfl⟩
    · exact ⟨Q', List.suffix_of_suffix_length_le hQsource hRsource (by omega),
        List.suffix_refl _, Or.inr rfl⟩
  let T := Finset.univ.filter (fun k : Fin N => choice k.val = true)
  have hij : i ≤ j := (hextreme i hi).2
  have hleft := hRun.signed.left_context_eq_singleton_of_first_processed i T hi
    (fun k hk => (hextreme k hk).1)
  have hright := hRun.signed.right_context_eq_singleton_of_last_processed j T hj
    (fun k hk => (hextreme k hk).2)
  have hlongi := rank_certification_processed_reserve hRun.family hRun.original_upper hRun.signed
      hRun.tables
    (by omega : 123 ≤ n) T i hi
  have hlongj := rank_certification_processed_reserve hRun.family hRun.original_upper hRun.signed
      hRun.tables
    (by omega : 123 ≤ n) T j hj
  have hstarts := (hRun.signed.ordered T).monotone hij
  have hends : (signedOcc T i).1.length + (signedOcc T i).2.1.length ≤
      (signedOcc T j).1.length + (signedOcc T j).2.1.length := by
    rcases hij.eq_or_lt with heq | hlt
    · subst j; exact le_rfl
    · exact ((show IsMaximalRankOccurrence _ _ _ _ _ _ from (hRun.signed.side T
        i).maximal).end_lt_of_start_lt (words T)
        (signedOcc T i).1 (signedOcc T i).2.1 (signedOcc T i).2.2
        (signedOcc T j).1 (signedOcc T j).2.1 (signedOcc T j).2.2
        (hRun.signed.side T j).maximal ((hRun.signed.ordered T) hlt)).le
  have htotalj := congrArg List.length
    ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp (hRun.signed.side T j).maximal).2.1
  simp only [List.length_append] at htotalj
  have hpLen := hpP.length_le
  have hqLen := hqQ.length_le
  rw [← hleft] at hPshort
  rw [← hright] at hQshort
  have hdisjoint : p.toWord.length + q.toWord.length ≤ (words T).toWord.length := by
    by_cases hlen : lengths i ≤ lengths j <;> omega
  refine ⟨p, q, P, Qᵢ, Pⱼ, Q', hdi, hdj, hP, hQ, hpL, hpP, hp, hqR, hqQ, hq,
    hdisjoint, ?_⟩
  intro hp0 hq0
  have hLeq : L = p₀ := by
    have hlen := (show p₀.toWord <+: L.toWord from by simpa only [hp0] using hpL).length_le
    obtain ⟨tail, htail⟩ := hprepared.retained_prefix
    have hlength := congrArg List.length htail
    simp only [List.length_append] at hlength
    have hnil : tail = [] := List.length_eq_zero_iff.mp (by omega)
    exact FreeGroup.toWord_injective (by simpa only [hnil, List.append_nil] using htail)
  have hReq : R = q₀ := by
    have hlen := (show q₀.toWord <:+ R.toWord from by simpa only [hq0] using hqR).length_le
    obtain ⟨head, hhead⟩ := hprepared.suffix
    have hlength := congrArg List.length hhead
    simp only [List.length_append] at hlength
    have hnil : head = [] := List.length_eq_zero_iff.mp (by omega)
    exact FreeGroup.toWord_injective (by simpa only [hnil, List.nil_append] using hhead)
  have hC := hprepared.aligned hLeq hReq
  obtain ⟨z₁, z₂, z₃, htriangle⟩ := hprepared.old_triangle
  have ht := (triangleRealizes_iff n r A B p₀ q₀ X z₁ z₂ z₃).mp (by
    simpa only [Nat.add_sub_cancel] using htriangle)
  have hQeq : Q.toWord = z₃.toWord := by
    apply List.append_cancel_left (as := L.toWord)
    apply List.append_cancel_right (bs := R.toWord)
    have hw := hprepared.word
    rw [hC] at hw
    simpa only [hLeq, hReq, List.append_assoc] using hw.symm.trans ht.2.2.2.2
  have hiEnd : (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length ≤
      (familyOcc ∅ j).1.length + (familyOcc ∅ j).2.1.length := by
    rcases hij.eq_or_lt with heq | hlt
    · subst j; exact le_rfl
    · exact ((show IsMaximalRankOccurrence _ _ _ _ _ _ from hstage.maximal i
        hi0).end_lt_of_start_lt (words ∅)
        (familyOcc ∅ i).1 (familyOcc ∅ i).2.1 (familyOcc ∅ i).2.2
        (familyOcc ∅ j).1 (familyOcc ∅ j).2.1 (familyOcc ∅ j).2.2
        (hstage.maximal j hj0) (hRun.family.ordered hlt)).le
  have hLlen := (show p₀.toWord <+: (familyOcc ∅ i).1 from
    (show p₀.toWord <+: P.toWord from by simpa only [hp0] using hpP).trans
      ⟨d₁.toWord, hLi.symm⟩).length_le
  have hRlen := (show q₀.toWord <:+ (familyOcc ∅ j).2.2 from
    (show q₀.toWord <:+ Q'.toWord from by simpa only [hq0] using hqQ).trans
      ⟨g₂.toWord, hRj.symm⟩).length_le
  have htotalold := congrArg List.length (hwordj.symm.trans hprepared.word)
  simp only [List.length_append, hLeq, hReq] at htotalold
  have hsub : (familyOcc ∅ i).2.1 <:+: Q.toWord :=
    isInfix_of_literal_interval_containment C.toWord
      (familyOcc ∅ i).1 (familyOcc ∅ i).2.1 (familyOcc ∅ i).2.2
      L.toWord Q.toWord R.toWord hwordi hprepared.word
      (by simpa only [hLeq] using hLlen) (by rw [hLeq]; omega)
  obtain ⟨K, hperiod⟩ := hstage.fractional i hi0
  have hperiodLength := hstage.period_length i hi0
  have hperiodPrefix : (List.replicate 15 (familyRoots ∅ i).toWord).flatten <+:
      (familyOcc ∅ i).2.1 := by
    apply List.prefix_of_prefix_length_le
      (flatten_replicate_prefix (familyRoots ∅ i).toWord (by omega : 15 ≤ K + 15))
      (hperiod.trans (flatten_replicate_prefix _ (by omega : K ≤ K + 15)))
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id, hperiodLength]
    exact (Nat.mul_le_mul_right (lengths i) (by omega : 15 ≤ 78)).trans
      (hRun.family.original_bounds i).1
  have hfree := not_rank_power_fifteen_in_free_fragment n (r + 1) (by omega) (by omega)
    z₃ (by simpa only [Nat.add_sub_cancel] using ht.1.free.2.2)
    Q.toWord (by rw [hQeq]) (familyRoots ∅ i) (hstage.relator i hi0)
  exact False.elim (hfree (hperiodPrefix.isInfix.trans hsub))

end BurnsideX.Proof
