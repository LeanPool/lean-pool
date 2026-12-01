/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FiniteOccurrences
public import LeanPool.BurnsideX.Proof.Turns.PeriodOverlap
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationInversion
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationFamilyInversion
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationScanWords
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationToggleBounds

/-! # Period-dependent actual signed face bounds -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The overlap part of the signed face budget, measured in letters of the
observer. When the turned root is large enough, same-rank nonnesting cuts off
the overlap at the forbidden power size. -/
def rankCertificationNeighbourOverlapBudget (cutoff d e : ℕ) : ℕ :=
  if cutoff * d ≤ e then min (d + e - Nat.gcd d e) (cutoff * d) else d + e - Nat.gcd d e

theorem rank_certification_neighbour_overlap_budget_le_fine_wilf (cutoff d e : ℕ) :
    rankCertificationNeighbourOverlapBudget cutoff d e ≤ d + e - Nat.gcd d e := by
  unfold rankCertificationNeighbourOverlapBudget
  split
  · exact min_le_left _ _
  · exact le_rfl

theorem rank_certification_neighbour_overlap_budget_le_of_long_period
    {cutoff d e : ℕ} (h : cutoff * d ≤ e) :
    rankCertificationNeighbourOverlapBudget cutoff d e ≤ cutoff * d := by
  rw [rankCertificationNeighbourOverlapBudget, ite_eq_left h]
  exact min_le_right _ _

/-- The actual ordered overlap satisfies both Fine--Wilf and the same-rank
nonnesting cutoff in its respective period-ratio range. -/
theorem IsMaximalRankOccurrence.end_lt_start_add_neighbour_overlap_budget
    {m n r : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ r - 1 → RankCoreHypotheses m n k triangles)
    (A : FreeGroup (Fin m)) (L u R M v S : List (Fin m × Bool))
    (huMax : IsMaximalRankOccurrence n r A L u R)
    (hvMax : IsMaximalRankOccurrence n r A M v S)
    (a b : FreeGroup (Fin m))
    (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (K J : ℕ) (hu : u <+: (List.replicate K a.toWord).flatten)
    (hv : v <+: (List.replicate J b.toWord).flatten)
    (hstart : L.length < M.length) :
    L.length + u.length < M.length +
      rankCertificationNeighbourOverlapBudget 15 a.toWord.length b.toWord.length := by
  have hFine := huMax.end_lt_start_add_fine_wilf hm hn hbound hr hprev
    A L u R M v S hvMax a b ha hb K J hu hv hstart
  by_cases hLarge : 15 * a.toWord.length ≤ b.toWord.length
  · have hShort := huMax.end_lt_start_add_of_long_neighbour_period hm hn hbound hr hprev
      A L u R M v S hvMax a b ha hb K J hu hv hstart hLarge
    rw [rankCertificationNeighbourOverlapBudget, ite_eq_left hLarge]
    rcases le_total (a.toWord.length + b.toWord.length -
        Nat.gcd a.toWord.length b.toWord.length) (15 * a.toWord.length) with h | h
    · rw [min_eq_left h]
      exact hFine
    · rw [min_eq_right h]
      exact hShort
  · simpa only [rankCertificationNeighbourOverlapBudget, ite_eq_right hLarge] using hFine

section

variable {m n r : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
  {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
    FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
  (hprev : ∀ k, k ≤ r - 1 → RankCoreHypotheses m n k triangles)

include hm hn hbound hr hprev in
/-- A free correcting fragment and an actual overlap estimate bound the
part of an observer beyond the unchanged prefix. -/
theorem IsMaximalRankOccurrence.end_lt_at_free_cut_of_overlap_bound
    (A D a : FreeGroup (Fin m)) (P S L u R M : List (Fin m × Bool))
    (hword : A.toWord = P ++ D.toWord ++ S)
    (q : ℕ) (hq : 0 < q)
    (hfree : ∀ c : FreeGroup (Fin m), c ^ n ∈ relators n r →
      ¬(List.replicate q c.toWord).flatten <:+: D.toWord)
    (huMax : IsMaximalRankOccurrence n r A L u R)
    (ha : a ^ n ∈ relators n r)
    (K : ℕ) (hu : u <+: (List.replicate K a.toWord).flatten)
    (hbefore : L.length < M.length) (hcentral : M.length ≤ P.length + D.toWord.length)
    (hreach : P.length ≤ L.length + u.length)
    (charge : ℕ) (hOverlap : L.length + u.length < M.length + charge) :
    L.length + u.length < max L.length P.length + (q * a.toWord.length + charge) := by
  have hwordU := ((isMaximalRankOccurrence_iff n r A L u R).mp huMax).2.1
  have hcut := rank_fractional_interval_intersection_lt m n hm hn hbound r hr hprev
    a ha K q hq A.toWord L u R P D.toWord S hwordU hword hu hfree
  have hshort := hOverlap.trans_le (Nat.add_le_add_right hcentral charge)
  have hloEnd : max L.length P.length ≤ L.length + u.length :=
    max_le (Nat.le_add_right _ _) hreach
  have hloCut : max L.length P.length ≤ P.length + D.toWord.length :=
    max_le (hbefore.le.trans hcentral) (Nat.le_add_right _ _)
  rcases le_total (L.length + u.length) (P.length + D.toWord.length) with hend | hend
  · rw [min_eq_left hend] at hcut
    calc
      L.length + u.length = max L.length P.length +
          (L.length + u.length - max L.length P.length) := (Nat.add_sub_of_le hloEnd).symm
      _ < max L.length P.length + q * a.toWord.length := Nat.add_lt_add_left hcut _
      _ ≤ _ := Nat.add_le_add_left (Nat.le_add_right _ _) _
  · rw [min_eq_right hend] at hcut
    have hfreeEnd : P.length + D.toWord.length < max L.length P.length + q * a.toWord.length := calc
      P.length + D.toWord.length = max L.length P.length +
          (P.length + D.toWord.length - max L.length P.length) := (Nat.add_sub_of_le hloCut).symm
      _ < _ := Nat.add_lt_add_left hcut _
    exact hshort.trans ((Nat.add_lt_add_right hfreeEnd _).trans_eq (Nat.add_assoc _ _ _))

include hm hn hbound hr hprev in
/-- Fine--Wilf gives a bound at a free cut for any positive excluded power. -/
theorem IsMaximalRankOccurrence.end_lt_of_fine_wilf_at_free_cut
    (A D a b : FreeGroup (Fin m)) (P S L u R M v T : List (Fin m × Bool))
    (hword : A.toWord = P ++ D.toWord ++ S)
    (q : ℕ) (hq : 0 < q)
    (hfree : ∀ c : FreeGroup (Fin m), c ^ n ∈ relators n r →
      ¬(List.replicate q c.toWord).flatten <:+: D.toWord)
    (huMax : IsMaximalRankOccurrence n r A L u R)
    (hvMax : IsMaximalRankOccurrence n r A M v T)
    (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (K J : ℕ) (hu : u <+: (List.replicate K a.toWord).flatten)
    (hv : v <+: (List.replicate J b.toWord).flatten)
    (hbefore : L.length < M.length) (hcentral : M.length ≤ P.length + D.toWord.length)
    (hreach : P.length ≤ L.length + u.length) :
    L.length + u.length < max L.length P.length +
      (q * a.toWord.length +
        (a.toWord.length + b.toWord.length - Nat.gcd a.toWord.length b.toWord.length)) :=
  IsMaximalRankOccurrence.end_lt_at_free_cut_of_overlap_bound hm hn hbound hr hprev
    A D a P S L u R M hword q hq hfree huMax ha K hu hbefore hcentral hreach _
    (huMax.end_lt_start_add_fine_wilf hm hn hbound hr hprev
      A L u R M v T hvMax a b ha hb K J hu hv hbefore)

include hm hn hbound hr hprev in
/-- The full period-dependent bound at a free cut, with the overlap bounded
by Fine--Wilf and the actual same-rank exclusion. -/
private theorem end_lt_of_neighbour_overlap_at_free_cut
    (A D a b : FreeGroup (Fin m)) (P S L u R M v T : List (Fin m × Bool))
    (hword : A.toWord = P ++ D.toWord ++ S)
    (hfree : IsPowerFreeModulo n (r - 1) 15 D)
    (huMax : IsMaximalRankOccurrence n r A L u R)
    (hvMax : IsMaximalRankOccurrence n r A M v T)
    (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (K J : ℕ) (hu : u <+: (List.replicate K a.toWord).flatten)
    (hv : v <+: (List.replicate J b.toWord).flatten)
    (hbefore : L.length < M.length) (hcentral : M.length ≤ P.length + D.toWord.length)
    (hreach : P.length ≤ L.length + u.length) :
    L.length + u.length < max L.length P.length +
      (15 * a.toWord.length + rankCertificationNeighbourOverlapBudget 15 a.toWord.length
          b.toWord.length) :=
  IsMaximalRankOccurrence.end_lt_at_free_cut_of_overlap_bound hm hn hbound hr hprev
    A D a P S L u R M hword 15 (Nat.succ_pos 14)
    (not_rank_power_fifteen_in_free_fragment n r ((Nat.succ_pos 490).trans_le hbound)
      hr D hfree D.toWord (List.infix_refl _))
    huMax ha K hu hbefore hcentral hreach _
    (huMax.end_lt_start_add_neighbour_overlap_budget hm hn hbound hr hprev
      A L u R M v T hvMax a b ha hb K J hu hv hbefore)

include hm hn hbound hprev in
private theorem body_lengths_eq_of_end_in_common_prefix
    (A B : FreeGroup (Fin m)) (P T₁ T₂ L u R L' v S : List (Fin m × Bool))
    (hwordA : A.toWord = P ++ T₁) (hwordB : B.toWord = P ++ T₂)
    (hmaxA : IsMaximalRankOccurrence n r A L u R)
    (hmaxB : IsMaximalRankOccurrence n r B L' v S)
    (hstart : L' = L) (hinside : L.length + u.length < P.length) : u.length = v.length := by
  obtain ⟨tail, _, _, _, htransfer⟩ := exists_maximalRankOccurrence_in_common_prefix
    m n hm hn hbound r hprev A B P T₁ T₂ L u R hwordA hwordB hmaxA hinside
  have heq := maximalRankOccurrence_start_injOn n r B
    (x₁ := (L, u, tail ++ T₂)) (x₂ := (L', v, S)) htransfer hmaxB
    (congrArg List.length hstart.symm)
  exact congrArg (fun o => o.2.1.length) heq

end

section

variable {m n r N : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
  {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
    FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
  (hprev : ∀ k, k ≤ r - 1 → RankCoreHypotheses m n k triangles)
  {A : FreeGroup (Fin m)} {E : Fin N → Fin N → Prop} [DecidableRel E]
  {lengths : Fin N → ℕ} {cores : Fin N → List (Fin m × Bool)}
  {coreRoots : Fin N → FreeGroup (Fin m)}
  {words : Finset (Fin N) → FreeGroup (Fin m)}
  {familyOcc sideOcc signedOcc : Finset (Fin N) → Fin N →
    List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
  {familyRoots sideRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
  {familyLeft familyRight signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
  {sideCores : Fin N → Bool → List (Fin m × Bool)}
  {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
  (hFamily : RankCertificationFamilyHypotheses m n r N A E lengths cores coreRoots
    words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
  (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
    signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)

include hm hn hbound hr hprev hFamily hSigned in
/-- A turn to the right changes the length of its left observer
within the strict period-dependent budget. The observer may already be processed. -/
theorem rank_certification_signed_insert_length_bounds_of_neighbour_overlap_when_observer_lt
    (T : Finset (Fin N)) (i j : Fin N) (hi : i ∉ T) (hji : j < i) :
    (signedOcc T j).2.1.length < (signedOcc (insert i T) j).2.1.length +
        (15 * lengths j + rankCertificationNeighbourOverlapBudget 15 (lengths j) (lengths i)) ∧
      (signedOcc (insert i T) j).2.1.length < (signedOcc T j).2.1.length +
        (15 * lengths j + rankCertificationNeighbourOverlapBudget 15 (lengths j) (lengths i)) := by
  let U := insert i T
  let old := signedOcc T j
  let new := signedOcc U j
  have hiActive : i ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
  have hiU : i ∈ U := Finset.mem_insert_self _ _
  have hstage := hFamily.stage T
  have hcenterOld := (hSigned.side T i).unprocessed hi
  have hcenterNew := hSigned.side U i
  have hOld := hSigned.side T j
  have hNew := hSigned.side U j
  have hLeft : new.1 = old.1 := (hSigned.face T i hi j (ne_of_lt hji)).before_context hji |>.1
  obtain ⟨K, hfrac⟩ := hstage.fractional i hiActive
  obtain ⟨J₁, hfracOld⟩ := hOld.fractional
  obtain ⟨J₂, hfracNew⟩ := hNew.fractional
  obtain ⟨J₃, hfracCenter⟩ := hcenterNew.fractional
  obtain ⟨p₀, d₀₁, d₀₂, d₀₃, e₀, middle₀, tail₀, hdiag₀⟩ := hSigned.processed_diagram U i hiU
  have hPeriodOld := hstage.period_length i hiActive
  obtain ⟨p, q, d₁, d₂, d₃, e₁, e₂, e₃, middle, hD, _, hL, hR, _, hwordU, hCenterStart, _⟩ :=
    exists_full_rank_complement_diagram m n hm hn hbound r hr hprev
      (words T) (words U) (familyRoots T i) hstage.canonical (hstage.relator i hiActive)
      (familyOcc T i).1 (familyOcc T i).2.1 (familyOcc T i).2.2 K
      (hstage.maximal i hiActive) hfrac (hstage.sixteen_periods hiActive)
      (hstage.upper_le_n_sub_fortysix hiActive) (hFamily.face T i hiActive).2.1
      p₀ d₀₁ d₀₂ d₀₃ e₀ (signedRoots U i) middle₀ tail₀ (signedOcc U i)
      (by simpa only [U, Finset.erase_insert hi, hPeriodOld] using hdiag₀)
  let suffixOld := (familyOcc T i).2.1 ++ e₂.toWord ++ q.toWord
  let suffixNew := middle ++ e₃.toWord ++ q.toWord
  have hwordT : (words T).toWord = p.toWord ++ d₁.toWord ++ suffixOld := by
    simpa only [hL, hR, suffixOld, List.append_assoc] using
      ((isMaximalRankOccurrence_iff n r (words T) _ _ _).mp (hstage.maximal i hiActive)).2.1
  have hwordU' : (words U).toWord = p.toWord ++ d₃.toWord ++ suffixNew := by
    simpa only [suffixNew, List.append_assoc] using hwordU
  have hprefixT : (words T).toWord = p.toWord ++ (d₁.toWord ++ suffixOld) :=
    hwordT.trans (List.append_assoc _ _ _)
  have hprefixU : (words U).toWord = p.toWord ++ (d₃.toWord ++ suffixNew) :=
    hwordU'.trans (List.append_assoc _ _ _)
  have hpos : 0 < lengths j := by
    rw [← hOld.period_length]
    exact List.length_pos_iff.mpr (fun h =>
      (root_properties_of_pow_mem_relators n r ((Nat.succ_pos 490).trans_le hbound) hr
        (signedRoots T j) hOld.relator).1.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
  have same_length (h : old.2.1.length = new.2.1.length) :
      old.2.1.length < new.2.1.length +
        (15 * lengths j + rankCertificationNeighbourOverlapBudget 15 (lengths j) (lengths i)) ∧
      new.2.1.length < old.2.1.length +
        (15 * lengths j + rankCertificationNeighbourOverlapBudget 15 (lengths j) (lengths i)) := by
    rw [h]
    have hpositive : 0 < 15 * lengths j + rankCertificationNeighbourOverlapBudget 15 (lengths j)
        (lengths i) :=
      (Nat.mul_pos (Nat.succ_pos 14) hpos).trans_le (Nat.le_add_right _ _)
    have hlt := Nat.add_lt_add_left hpositive new.2.1.length
    simpa only [Nat.add_zero] using And.intro hlt hlt
  by_cases hinOld : old.1.length + old.2.1.length < p.toWord.length
  · exact same_length (body_lengths_eq_of_end_in_common_prefix hm hn hbound hprev
      (words T) (words U) p.toWord _ _ old.1 old.2.1 old.2.2 new.1 new.2.1 new.2.2
      hprefixT hprefixU hOld.maximal hNew.maximal hLeft hinOld)
  by_cases hinNew : new.1.length + new.2.1.length < p.toWord.length
  · exact same_length (body_lengths_eq_of_end_in_common_prefix hm hn hbound hprev
      (words U) (words T) p.toWord _ _ new.1 new.2.1 new.2.2 old.1 old.2.1 old.2.2
      hprefixU hprefixT hNew.maximal hOld.maximal hLeft.symm hinNew).symm
  have hBeforeOld : old.1.length < (familyOcc T i).1.length := by
    simpa only [hcenterOld.1] using hSigned.ordered T hji
  have hCutOld : (familyOcc T i).1.length ≤ p.toWord.length + d₁.toWord.length := by
    rw [hL, List.length_append]
  have hShortOld := end_lt_of_neighbour_overlap_at_free_cut hm hn hbound hr hprev
    (words T) d₁ (signedRoots T j) (familyRoots T i)
    p.toWord suffixOld old.1 old.2.1 old.2.2 (familyOcc T i).1 (familyOcc T i).2.1 (familyOcc T
        i).2.2
    hwordT hD.free.1
    hOld.maximal (hstage.maximal i hiActive) hOld.relator
    (hstage.relator i hiActive) J₁ K hfracOld hfrac hBeforeOld hCutOld (Nat.le_of_not_gt hinOld)
  have hShortNew := end_lt_of_neighbour_overlap_at_free_cut hm hn hbound hr hprev
    (words U) d₃ (signedRoots U j) (signedRoots U i)
    p.toWord suffixNew new.1 new.2.1 new.2.2 (signedOcc U i).1 (signedOcc U i).2.1 (signedOcc U
        i).2.2
    hwordU' hD.free.2.2
    hNew.maximal hcenterNew.maximal hNew.relator
    hcenterNew.relator J₂ J₃ hfracNew hfracCenter (hSigned.ordered U hji) hCenterStart
        (Nat.le_of_not_gt hinNew)
  have hloOld : max old.1.length p.toWord.length ≤ old.1.length + old.2.1.length :=
    max_le (Nat.le_add_right _ _) (Nat.le_of_not_gt hinOld)
  have hloNew : max old.1.length p.toWord.length ≤ old.1.length + new.2.1.length := by
    rw [hLeft] at hinNew
    exact max_le (Nat.le_add_right _ _) (Nat.le_of_not_gt hinNew)
  rw [hOld.period_length, hPeriodOld] at hShortOld
  rw [hNew.period_length, hcenterNew.period_length, hLeft] at hShortNew
  constructor
  · apply Nat.lt_of_add_lt_add_left (n := old.1.length)
    exact hShortOld.trans_le ((Nat.add_le_add_right hloNew _).trans_eq (Nat.add_assoc _ _ _))
  · apply Nat.lt_of_add_lt_add_left (n := old.1.length)
    exact hShortNew.trans_le ((Nat.add_le_add_right hloOld _).trans_eq (Nat.add_assoc _ _ _))

include hm hn hbound hr hprev hFamily hSigned in
/-- The actual signed insertion satisfies the period-dependent length budget in either order. -/
theorem rank_certification_signed_insert_length_bounds_of_neighbour_overlap
    (T : Finset (Fin N)) (i j : Fin N) (hi : i ∉ T) (hne : i ≠ j) :
    (signedOcc T j).2.1.length < (signedOcc (insert i T) j).2.1.length +
        (15 * lengths j + rankCertificationNeighbourOverlapBudget 15 (lengths j) (lengths i)) ∧
      (signedOcc (insert i T) j).2.1.length < (signedOcc T j).2.1.length +
        (15 * lengths j + rankCertificationNeighbourOverlapBudget 15 (lengths j) (lengths i)) := by
  rcases lt_or_gt_of_ne hne with hij | hji
  · classical
    have hFamilyInv := rank_certification_family_inv hm hn hbound hr hprev hFamily
    have hSignedInv := rank_certification_signed_family_inv hm hn hbound hr hprev hFamily hSigned
    have hMirror (S : Finset (Fin N)) : (S.image Fin.rev).image Fin.rev = S := by
      rw [Finset.image_image]
      simp only [Function.comp_def, Fin.rev_rev, Finset.image_id']
    have hiInv : i.rev ∉ T.image Fin.rev := by
      intro hmem
      obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hmem
      exact hi (Fin.rev_injective heq ▸ hk)
    have hInv :=
      rank_certification_signed_insert_length_bounds_of_neighbour_overlap_when_observer_lt
        hm hn hbound hr hprev hFamilyInv hSignedInv (T.image Fin.rev) i.rev j.rev hiInv
      (Fin.rev_lt_rev.mpr hij)
    dsimp only at hInv
    simpa only [← Finset.image_insert, hMirror, Fin.rev_rev, FreeGroup.invRev_length] using hInv
  · exact rank_certification_signed_insert_length_bounds_of_neighbour_overlap_when_observer_lt
      hm hn hbound hr hprev hFamily hSigned T i j hi hji

include hm hn hbound hr hprev hFamily hSigned in
/-- The actual signed toggle satisfies the period-dependent length budget for either mask direction.
-/
theorem rank_certification_signed_toggle_length_bounds_of_neighbour_overlap
    (T : Finset (Fin N)) (i j : Fin N) (hne : i ≠ j) :
    let U := if i ∈ T then T.erase i else insert i T
    (signedOcc T j).2.1.length < (signedOcc U j).2.1.length +
        (15 * lengths j + rankCertificationNeighbourOverlapBudget 15 (lengths j) (lengths i)) ∧
      (signedOcc U j).2.1.length < (signedOcc T j).2.1.length +
        (15 * lengths j + rankCertificationNeighbourOverlapBudget 15 (lengths j) (lengths i)) := by
  by_cases hi : i ∈ T
  · have h := rank_certification_signed_insert_length_bounds_of_neighbour_overlap hm hn hbound hr
      hprev
      hFamily hSigned (T.erase i) i j (Finset.notMem_erase i T) hne
    simpa only [ite_eq_left hi, Finset.insert_erase hi] using And.intro h.2 h.1
  · have h := rank_certification_signed_insert_length_bounds_of_neighbour_overlap hm hn hbound hr
      hprev
      hFamily hSigned T i j hi hne
    simpa only [ite_eq_right hi] using h

include hm hn hbound hr hprev hFamily hSigned in
/-- The Fine--Wilf bound is available regardless of the period ratio. -/
theorem rank_certification_signed_toggle_length_bounds_of_fine_wilf
    (T : Finset (Fin N)) (i j : Fin N) (hne : i ≠ j) :
    let U := if i ∈ T then T.erase i else insert i T
    let d := lengths j
    let e := lengths i
    let budget := 15 * d + (d + e - Nat.gcd d e)
    (signedOcc T j).2.1.length < (signedOcc U j).2.1.length + budget ∧
      (signedOcc U j).2.1.length < (signedOcc T j).2.1.length + budget := by
  have h := rank_certification_signed_toggle_length_bounds_of_neighbour_overlap
    hm hn hbound hr hprev hFamily hSigned T i j hne
  have hBudget := Nat.add_le_add_left
    (rank_certification_neighbour_overlap_budget_le_fine_wilf 15 (lengths j) (lengths i))
    (15 * lengths j)
  exact ⟨h.1.trans_le (Nat.add_le_add_left hBudget _),
    h.2.trans_le (Nat.add_le_add_left hBudget _)⟩

include hm hn hbound hr hprev hFamily hSigned in
/-- A turned period at least fifteen times larger than the observer's
gives the strict thirty-period letter bound, by same-rank nonnesting. -/
theorem rank_certification_signed_toggle_length_bounds_of_long_neighbour_period
    (T : Finset (Fin N)) (i j : Fin N) (hne : i ≠ j) (hLarge : 15 * lengths j ≤ lengths i) :
    let U := if i ∈ T then T.erase i else insert i T
    (signedOcc T j).2.1.length < (signedOcc U j).2.1.length + 30 * lengths j ∧
      (signedOcc U j).2.1.length < (signedOcc T j).2.1.length + 30 * lengths j := by
  have h := rank_certification_signed_toggle_length_bounds_of_neighbour_overlap
    hm hn hbound hr hprev hFamily hSigned T i j hne
  have hBudget := (Nat.add_le_add_left
    (rank_certification_neighbour_overlap_budget_le_of_long_period hLarge) (15 * lengths
        j)).trans_eq
      (Nat.add_mul 15 15 (lengths j)).symm
  exact ⟨h.1.trans_le (Nat.add_le_add_left hBudget _),
    h.2.trans_le (Nat.add_le_add_left hBudget _)⟩

/-- Convert the letter budget into periods of the observer. -/
private theorem div_length_lt_add_overlap_budget {x y d charge : ℕ} (hd : 0 < d)
    (h : x < y + (15 * d + charge)) :
    (x : ℚ) / d < (y : ℚ) / d + (15 + (charge : ℚ) / d) := by
  have hdQ : (0 : ℚ) < d := Nat.cast_pos.mpr hd
  apply (div_lt_iff₀ hdQ).mpr
  have hcast := (Nat.cast_lt (α := ℚ)).mpr h
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_mul,
    div_mul_cancel₀ _ (ne_of_gt hdQ)] using hcast

include hm hn hbound hr hprev hFamily hSigned in
/-- The actual signed corners satisfy the combined period-dependent bound,
with the ordinary one-turn bound as a cap. -/
theorem rank_certification_signed_toggle_measure_bounds_of_neighbour_overlap
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (T : Finset (Fin N)) (i j : Fin N) (hne : i ≠ j) :
    let U := if i ∈ T then T.erase i else insert i T
    let d := lengths j
    let e := lengths i
    let budget : ℚ := min (15 + (rankCertificationNeighbourOverlapBudget 15 d e : ℚ) / d) 31
    ((signedOcc T j).2.1.length : ℚ) / d < ((signedOcc U j).2.1.length : ℚ) / d + budget ∧
      ((signedOcc U j).2.1.length : ℚ) / d < ((signedOcc T j).2.1.length : ℚ) / d + budget := by
  have h := rank_certification_signed_toggle_length_bounds_of_neighbour_overlap
    hm hn hbound hr hprev hFamily hSigned T i j hne
  have hd := hTables.period_pos j
  have hord := rank_certification_signed_toggle_measure_bounds hSigned hTables T i j hne
  dsimp only
  rcases le_total (15 + (rankCertificationNeighbourOverlapBudget 15 (lengths j) (lengths i) : ℚ) /
    lengths j) 31 with hmin | hmin
  · rw [min_eq_left hmin]
    exact ⟨div_length_lt_add_overlap_budget hd h.1, div_length_lt_add_overlap_budget hd h.2⟩
  · rw [min_eq_right hmin]
    exact hord

private theorem neighbour_overlap_measure_budget_le_of_long_period
    {d e : ℕ} (hd : 0 < d) (hLarge : 15 * d ≤ e) :
    min (15 + (rankCertificationNeighbourOverlapBudget 15 d e : ℚ) / d) 31 ≤ 30 := by
  have hdQ := (Nat.cast_pos (α := ℚ)).mpr hd
  have h15 : (15 : ℚ) + 15 = 30 := by
    have h : ((15 + 15 : ℕ) : ℚ) = ((30 : ℕ) : ℚ) := rfl
    simpa only [Nat.cast_add, Nat.cast_ofNat] using h
  have hCharge : (rankCertificationNeighbourOverlapBudget 15 d e : ℚ) ≤ 15 * (d : ℚ) := by
    have h := (Nat.cast_le (α := ℚ)).mpr
      (rank_certification_neighbour_overlap_budget_le_of_long_period hLarge)
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
  exact (min_le_left _ _).trans (calc
    _ ≤ 15 + (15 * (d : ℚ)) / d :=
      add_le_add le_rfl (div_le_div_of_nonneg_right hCharge hdQ.le)
    _ = 30 := by rw [mul_div_cancel_right₀ _ (ne_of_gt hdQ), h15])

include hm hn hbound hr hprev hFamily hSigned in
/-- If the turned period is at least fifteen times larger, either actual
signed corner is within strictly fewer than thirty observer periods. -/
theorem rank_certification_signed_toggle_measure_bounds_of_long_neighbour_period
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (T : Finset (Fin N)) (i j : Fin N) (hne : i ≠ j) (hLarge : 15 * lengths j ≤ lengths i) :
    let U := if i ∈ T then T.erase i else insert i T
    let d := lengths j
    ((signedOcc T j).2.1.length : ℚ) / d < ((signedOcc U j).2.1.length : ℚ) / d + 30 ∧
      ((signedOcc U j).2.1.length : ℚ) / d < ((signedOcc T j).2.1.length : ℚ) / d + 30 := by
  have h := rank_certification_signed_toggle_measure_bounds_of_neighbour_overlap
    hm hn hbound hr hprev hFamily hSigned hTables T i j hne
  have hBudget := neighbour_overlap_measure_budget_le_of_long_period (hTables.period_pos j) hLarge
  exact ⟨h.1.trans_le (add_le_add le_rfl hBudget), h.2.trans_le (add_le_add le_rfl hBudget)⟩

include hm hn hbound hr hprev hFamily hSigned in
/-- Both signed corners differ by strictly less than the Fine--Wilf
period budget and by strictly less than the ordinary one-turn budget. -/
theorem rank_certification_signed_toggle_measure_bounds_of_fine_wilf
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (T : Finset (Fin N)) (i j : Fin N) (hne : i ≠ j) :
    let U := if i ∈ T then T.erase i else insert i T
    let d := lengths j
    let e := lengths i
    let budget : ℚ := min (15 + ((d + e - Nat.gcd d e : ℕ) : ℚ) / d) 31
    ((signedOcc T j).2.1.length : ℚ) / d < ((signedOcc U j).2.1.length : ℚ) / d + budget ∧
      ((signedOcc U j).2.1.length : ℚ) / d < ((signedOcc T j).2.1.length : ℚ) / d + budget := by
  have h := rank_certification_signed_toggle_length_bounds_of_fine_wilf
    hm hn hbound hr hprev hFamily hSigned T i j hne
  have hd := hTables.period_pos j
  have hord := rank_certification_signed_toggle_measure_bounds hSigned hTables T i j hne
  dsimp only
  rcases le_total (15 + ((lengths j + lengths i - Nat.gcd (lengths j) (lengths i) : ℕ) : ℚ) /
    lengths j) 31 with hmin | hmin
  · rw [min_eq_left hmin]
    exact ⟨div_length_lt_add_overlap_budget hd h.1, div_length_lt_add_overlap_budget hd h.2⟩
  · rw [min_eq_right hmin]
    exact hord

include hm hn hbound hr hprev hFamily hSigned in
/-- The ratio of the neighbour period to the observer period bounds the
Fine--Wilf contribution, with the ordinary one-turn bound as a cap. -/
theorem rank_certification_signed_toggle_measure_bounds_of_period_ratio
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (T : Finset (Fin N)) (i j : Fin N) (hne : i ≠ j) :
    let U := if i ∈ T then T.erase i else insert i T
    let d := lengths j
    let e := lengths i
    let budget : ℚ := min (16 + (e : ℚ) / d) 31
    ((signedOcc T j).2.1.length : ℚ) / d < ((signedOcc U j).2.1.length : ℚ) / d + budget ∧
      ((signedOcc U j).2.1.length : ℚ) / d < ((signedOcc T j).2.1.length : ℚ) / d + budget := by
  let d := lengths j
  let e := lengths i
  have hd : (0 : ℚ) < d := Nat.cast_pos.mpr (hTables.period_pos j)
  have h16 : (15 : ℚ) + 1 = 16 := by
    have h : ((15 + 1 : ℕ) : ℚ) = ((16 : ℕ) : ℚ) := rfl
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using h
  have hbudget : 15 + ((d + e - Nat.gcd d e : ℕ) : ℚ) / d ≤ 16 + (e : ℚ) / d := calc
    _ ≤ 15 + ((d + e : ℕ) : ℚ) / d := add_le_add le_rfl
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hd.le)
    _ = _ := by rw [Nat.cast_add, add_div, div_self (ne_of_gt hd), ← add_assoc, h16]
  have h := rank_certification_signed_toggle_measure_bounds_of_fine_wilf
    hm hn hbound hr hprev hFamily hSigned hTables T i j hne
  have hbudget' := min_le_min hbudget (le_refl (31 : ℚ))
  exact ⟨h.1.trans_le (add_le_add le_rfl hbudget'), h.2.trans_le (add_le_add le_rfl hbudget')⟩

include hm hn hbound hr hprev hFamily hSigned in
/-- For an integral period ratio bound, the actual toggle fits inside an
integral number of observer periods. -/
theorem rank_certification_signed_toggle_length_bounds_of_period_le_mul
    (T : Finset (Fin N)) (i j : Fin N) (hne : i ≠ j) (k : ℕ)
    (hRatio : lengths i ≤ k * lengths j) :
    let U := if i ∈ T then T.erase i else insert i T
    (signedOcc T j).2.1.length < (signedOcc U j).2.1.length + (15 + (k + 1)) * lengths j ∧
      (signedOcc U j).2.1.length < (signedOcc T j).2.1.length + (15 + (k + 1)) * lengths j := by
  let d := lengths j
  let e := lengths i
  have hcharge : 15 * d + (d + e - Nat.gcd d e) ≤ (15 + (k + 1)) * d := calc
    _ ≤ 15 * d + (d + e) := Nat.add_le_add_left (Nat.sub_le _ _) _
    _ ≤ 15 * d + (d + k * d) := Nat.add_le_add_left (Nat.add_le_add_left hRatio _) _
    _ = _ := by rw [Nat.add_mul 15 (k + 1) d, Nat.succ_mul k d, Nat.add_comm (k * d) d]
  have h := rank_certification_signed_toggle_length_bounds_of_fine_wilf
    hm hn hbound hr hprev hFamily hSigned T i j hne
  exact ⟨h.1.trans_le (Nat.add_le_add_left hcharge _),
    h.2.trans_le (Nat.add_le_add_left hcharge _)⟩

private theorem exists_toggle_choice_with_prescribed_bits (j : ℕ) (hj : 0 < j) (l o q : Bool) :
    ∃ g : ℕ → Bool, g (j - 1) = l ∧ g j = o ∧ g (j + 1) = q := by
  let g (k : ℕ) := if k = j then o else if k = j - 1 then l else q
  have hl : j - 1 < j := Nat.sub_lt hj (Nat.succ_pos 0)
  have hq : j - 1 < j + 1 := hl.trans (Nat.lt_succ_self j)
  refine ⟨g, ?_, ?_, ?_⟩
  · simp only [g, ne_of_lt hl, ite_false, ite_true]
  · simp only [g, ite_true]
  · simp only [g, Nat.succ_ne_self j, ne_of_gt hq, ite_false]

include hm hn hbound hr hprev hFamily hSigned in
/-- The right-neighbour edge of an actual cost table has the capped period-dependent budget. -/
theorem rank_certification_cost_right_flip_bounds_of_neighbour_overlap
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (j i : Fin N) (hj : 0 < j.val) (hi : i.val = j.val + 1)
    (l o q : Bool) :
    let d := lengths j
    let e := lengths i
    let budget : ℚ := min (15 + (rankCertificationNeighbourOverlapBudget 15 d e : ℚ) / d) 31
    cost j l o q < cost j l o (!q) + budget ∧ cost j l o (!q) < cost j l o q + budget := by
  obtain ⟨g, hl, ho, hq⟩ := exists_toggle_choice_with_prescribed_bits j.val hj l o q
  let T := Finset.univ.filter (fun k : Fin N => g k.val = true)
  have hij : i ≠ j := fun h => Nat.succ_ne_self j.val (hi.symm.trans (congrArg Fin.val h))
  have hbounds := rank_certification_signed_toggle_measure_bounds_of_neighbour_overlap
    hm hn hbound hr hprev hFamily hSigned hTables T i j hij
  have hcurrent := rank_certification_measure_of_choice hTables g j
  have hflip := rank_certification_measure_after_next_choice_toggle hTables g j i hi
  dsimp only at hbounds hflip
  rw [hcurrent, hflip, hl, ho, hq] at hbounds
  exact hbounds

include hm hn hbound hr hprev hFamily hSigned in
/-- The left-neighbour edge of an actual cost table has the capped period-dependent budget. -/
theorem rank_certification_cost_left_flip_bounds_of_neighbour_overlap
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (i j : Fin N) (hi : i.val + 1 = j.val)
    (l o q : Bool) :
    let d := lengths j
    let e := lengths i
    let budget : ℚ := min (15 + (rankCertificationNeighbourOverlapBudget 15 d e : ℚ) / d) 31
    cost j l o q < cost j (!l) o q + budget ∧ cost j (!l) o q < cost j l o q + budget := by
  have hj : 0 < j.val := hi ▸ Nat.succ_pos i.val
  have hpred : j.val - 1 = i.val := by rw [← hi, Nat.add_sub_cancel]
  obtain ⟨g, hl, ho, hq⟩ := exists_toggle_choice_with_prescribed_bits j.val hj l o q
  rw [hpred] at hl
  let T := Finset.univ.filter (fun k : Fin N => g k.val = true)
  have hij : i ≠ j := fun h => Nat.succ_ne_self i.val (hi.trans (congrArg Fin.val h).symm)
  have hbounds := rank_certification_signed_toggle_measure_bounds_of_neighbour_overlap
    hm hn hbound hr hprev hFamily hSigned hTables T i j hij
  have hcurrent := rank_certification_measure_of_choice hTables g j
  have hflip := rank_certification_measure_after_previous_choice_toggle hTables g i j hi
  dsimp only at hbounds hflip
  rw [hcurrent, hflip, hpred, hl, ho, hq] at hbounds
  exact hbounds

end

end BurnsideX.Proof
