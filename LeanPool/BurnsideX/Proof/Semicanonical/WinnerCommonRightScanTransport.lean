/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CommonCubeEndpointRows
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationCommonEndpointBounds
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationCommonScanWindow
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationOrientationTransport
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationScanRealization
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationScanEssentialEdges

/-! # Transport a successful actual right scan across adjacent common labels -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

open scoped symmDiff

section MatchingRows

variable
    (m n r N M K : ℕ) (words : Finset (Fin N) → FreeGroup (Fin m))
    (otherWords : Finset (Fin M) → FreeGroup (Fin m))
    (signedOcc : Finset (Fin N) → Fin N → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m ×
      Bool))
    (otherFamilyOcc otherSignedOcc : Finset (Fin M) → Fin M → List (Fin m × Bool) × List (Fin m ×
      Bool) × List (Fin m × Bool))
    (signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (otherFamilyRoots otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m))
    (otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool))
    (otherSideCores : Fin M → Bool → List (Fin m × Bool))
    (otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m)) (lengths : Fin N → ℕ)
    (otherLengths : Fin M → ℕ)
    (cost : Fin N → Bool → Bool → Bool → ℚ) (otherCost : Fin M → Bool → Bool → Bool → ℚ)
    (oldIndex : Fin K → Fin N)
    (newIndex : Fin K → Fin M) (baseNew : Finset (Fin M)) (sequence : ℕ → Bool)
    (interacts : Fin M → Fin M → Prop)
    (allowedLeft allowedRight : Fin M → Bool → Prop)
    (hComparison : RankWinnerMarkedCubeComparisonHypotheses m N M K words otherWords signedOcc
      otherSignedOcc signedRoots otherSignedRoots
      lengths otherLengths cost otherCost oldIndex newIndex baseNew)
    (hOtherTables : RankCertificationMeasureTablesHypotheses m n M otherLengths otherSignedOcc
      otherCost)
    (hlocal : ∀ (S : Finset (Fin N)) (i j : Fin N),
      i ≠ j →
        ¬((↑i : ℕ) + 1 = (↑j : ℕ) ∨ (↑j : ℕ) + 1 = (↑i : ℕ)) →
          (signedOcc (if i ∈ S then S.erase i else insert i S) j).2.1.length = (signedOcc S
      j).2.1.length)
    (hSigned : RankCertificationSignedFamilyHypotheses m n r M (fun i j => (↑i : ℕ) + 1 = (↑j : ℕ)
      ∨ (↑j : ℕ) + 1 = (↑i : ℕ))
      otherLengths otherWords otherFamilyOcc otherFamilyRoots otherSignedOcc otherSignedRoots
      otherSignedLeft
      otherSignedRight otherSideCores otherSideCoreRoots)
    (hPolicy : RankWinnerCertifiedPolicyHypotheses m n r M sequence otherLengths otherWords
      otherSignedOcc otherSignedRoots
      otherSignedLeft otherSignedRight interacts allowedLeft allowedRight)
    (hrows : ∀ (i k : Fin M), i ⋖ k → ¬interacts i k → ∀ (l own q : Bool), otherCost i l own q =
      otherCost i l own false)
    (j i : Fin K) (hNewCover : newIndex j ⋖ newIndex i)
    (hessential : interacts (newIndex j) (newIndex i))
    (t : ℕ) (ha : (↑(oldIndex j) : ℕ) + 1 < N) (b : Bool) (g : ℕ → Bool) (mask : Finset (Fin N))
    (W : FreeGroup (Fin m))
    (hScan : RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
      (↑(oldIndex j) : ℕ) t ha b
      (fun q => (↑(n / 2) : ℚ) + 46 + if sequence q = true then 31 else 0) g mask W)
    (hterminalLow : ((signedOcc mask ⟨(oldIndex j).val + t, hScan.end_bound⟩).2.1.length : ℚ) /
          (lengths ⟨(oldIndex j).val + t, hScan.end_bound⟩ : ℚ) ≤
          ((n / 2 : ℕ) : ℚ) + 46 + if sequence t then 31 else 0)

include hComparison hlocal j i t hScan hterminalLow in
private theorem original_right_scan_endpoint_bounds
    (hOldStep : (oldIndex j).val + 1 = (oldIndex i).val)
    (T : Finset (Fin K)) (first : Fin K)
    (hmask : T.image oldIndex = mask) (hfirst : (oldIndex first).val = (oldIndex j).val + 1) :
    let a := (oldIndex j).val
    let θ := fun q => ((n / 2 : ℕ) : ℚ) + 46 + if sequence q then 31 else 0
    let terminalPresent := ∃ k, (oldIndex k).val = a + t
    let L := open scoped Classical in if terminalPresent then t else t - 1
    ∀ (_ : 1 ≤ L) (_ : L = t ∧ terminalPresent ∨ L + 1 = t ∧ ¬terminalPresent)
      (index : ℕ → Fin K) (_ : ∀ q ≤ L, (oldIndex (index q)).val = a + q),
    (((signedOcc (T.image oldIndex) (oldIndex (index L))).2.1.length : ℚ) /
      (lengths (oldIndex (index L)) : ℚ) ≤ θ L) ∧
    ∀ k, index L < k →
      ((signedOcc (if oldIndex k ∈ T.image oldIndex then (T.image oldIndex).erase (oldIndex k)
        else insert (oldIndex k) (T.image oldIndex)) (oldIndex (index L))).2.1.length : ℚ) /
          (lengths (oldIndex (index L)) : ℚ) ≤ θ L := by
  classical
  intro a θ terminalPresent L hLpos hLcases index hindex
  rcases hLcases with ⟨hLtEq, _⟩ | ⟨hLstep, hmissing⟩
  · have hEndIndex : oldIndex (index L) = ⟨a + t, hScan.end_bound⟩ :=
      Fin.ext (by
        change (oldIndex (index L)).val = a + t
        have := hindex L le_rfl
        omega)
    have hlow : ((signedOcc mask (oldIndex (index L))).2.1.length : ℚ) /
        (lengths (oldIndex (index L)) : ℚ) ≤ θ t := by
      rw [hEndIndex]
      exact hterminalLow
    refine ⟨?_, ?_⟩
    · rw [hmask]
      simpa only [hLtEq] using hlow
    · intro k hlt
      rw [hmask]
      have h := rank_certification_low_terminal_right_toggle_le hScan hlocal
        (oldIndex (index L)) (by have := hindex L le_rfl; omega) hlow
        (oldIndex k) (hComparison.old_order hlt)
      simpa only [hLtEq] using h
  · apply rank_certification_continuing_common_gap_right_toggle_le hScan hlocal
      oldIndex hComparison.old_order T hmask L hLpos (by omega) (index L) (hindex L le_rfl)
    intro k hk
    exact hmissing ⟨k, by omega⟩

include m n r N M K words otherWords signedOcc otherFamilyOcc otherSignedOcc signedRoots
    otherFamilyRoots otherSignedRoots otherSignedLeft otherSignedRight otherSideCores
    otherSideCoreRoots lengths otherLengths cost otherCost oldIndex newIndex baseNew sequence
    interacts allowedLeft allowedRight hComparison hOtherTables hlocal hSigned hPolicy hrows j i
    hNewCover hessential t ha b g mask W hScan hterminalLow in
private theorem right_scan_of_matching_rows :
    let a := (↑(oldIndex j) : ℕ)
    let c := (↑(newIndex j) : ℕ)
    let θ := fun q => (↑(n / 2) : ℚ) + 46 + if sequence q = true then 31 else 0
    ∀ (_ : ∀ (q : ℕ), 140 ≤ θ q),
    ∀ (_ : ∀ (q : ℕ), θ q ≤ (↑n : ℚ) - 169),
    ∀ (_ : a + 1 = (↑(oldIndex i) : ℕ)),
    ∀ (_ : c + 1 = (↑(newIndex i) : ℕ)),
    ∀ (T : Finset (Fin K)),
    ∀ (first : Fin K),
    ∀ (_ : Finset.image oldIndex T = mask),
    ∀ (_ : (↑(oldIndex first) : ℕ) = (↑(oldIndex j) : ℕ) + 1),
    let terminalPresent := ∃ k, (↑(oldIndex k) : ℕ) = a + t
    let L := open scoped Classical in if terminalPresent then t else t - 1
    ∀ (_ : 1 ≤ L),
    ∀ (_ : L = t ∧ terminalPresent ∨ L + 1 = t ∧ ¬terminalPresent),
    ∀ (index : ℕ → Fin K),
    ∀ (_ : ∀ q ≤ L, (↑(oldIndex (index q)) : ℕ) = a + q),
    ∀ (_ : index 1 = i),
    ∀ (_ : ∀ q ≤ L, (↑(newIndex (index q)) : ℕ) = c + q),
    ∀ (_ : ∀ q < L, newIndex (index q) ⋖ newIndex (index (q + 1))),
    ∀ (_ : c + L < M),
    ∀ (_ : c + 1 < M),
    let oldCost := fun q l own right => if h : a + q < N then cost ⟨a + q, h⟩ l own right else 0
    let newCost := fun q l own right => if h : c + q < M then otherCost ⟨c + q, h⟩ l own right else
      0
    let choice := fun q => g (a + q)
    let flip := fun q => if newIndex (index q) ∈ baseNew then true else false
    ∀ (_ : ∀ (q : ℕ) (hq : c + q < M) (l own right : Bool), newCost q l own right = otherCost ⟨c +
      q, hq⟩ l own right),
    ∀ (_ : ∀ q ≤ L, ∀ (l own right : Bool), newCost q l own right = otherCost (newIndex (index q))
      l own right),
    ∀ (_ : ∀ (own : Bool),
      oldCost 1 false own false + oldCost 1 true own true = oldCost 1 true own false + oldCost 1
      false own true),
    ∀ (_ : ∀ (own : Bool),
      newCost 1 false own false + newCost 1 true own true = newCost 1 true own false + newCost 1
      false own true),
    ∀ (_ : ∀ (q : ℕ),
      1 ≤ q →
        q < L →
          ∀ (l own right : Bool),
            newCost q l own right =
              oldCost q (if flip (q - 1) = true then !l else l) (if flip q = true then !own else
      own)
                (if flip (q + 1) = true then !right else right)),
    ∀ (_ : oldCost 1 (choice 0) (choice 1) (g (a + 2)) ≤ oldCost 1 (!choice 0) (choice 1) (g (a +
      2)) ∧
      (oldCost 1 (choice 0) (choice 1) (g (a + 2)) = oldCost 1 (!choice 0) (choice 1) (g (a + 2)) →
      choice 0 = false)),
    ∀ (_ : ∀ (q : ℕ),
      1 ≤ q →
        q < L →
          oldCost q (choice (q - 1)) (choice q) (choice (q + 1)) ≤ θ q ∧
            θ q < oldCost q (choice (q - 1)) (choice q) !choice (q + 1)),
    allowedRight (newIndex j) (if newIndex i ∈ baseNew then !b else b) := by
  classical
  intro a c θ hθlow hθhigh hOldStep hNewStep T first hmask hfirst terminalPresent L hLpos hLcases
    index hindex hindexOne hnewPosition hNewNext hnewBound hnewHa oldCost newCost choice flip
    hnewCost hnewCostIndex hrectangle hotherRectangle hreindex hinitial hOldRows
  obtain ⟨other, hselected, htail, hOtherInitial, hOtherRows⟩ :=
    exists_reindexed_threshold_scan_prefix_history oldCost newCost θ choice flip L hLpos
      hrectangle hotherRectangle hreindex (g (a + 2)) hinitial hOldRows
  have hselectedPhysical (q : ℕ) (hq : 1 ≤ q) (hqL : q ≤ L) :
      other q = if newIndex (index q) ∈ baseNew then !(choice q) else choice q := by
    simpa [flip] using hselected q hq hqL
  let S := baseNew ∆ T.image newIndex
  have hOldBit (q : ℕ) (hq : q ≤ L) : index q ∈ T ↔ choice q = true := by
    have hImage : oldIndex (index q) ∈ T.image oldIndex ↔ index q ∈ T :=
      hComparison.old_order.injective.mem_finset_image
    apply hImage.symm.trans
    rw [hmask, hScan.mask_eq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hindex q hq, choice]
  have hNewBit (q : ℕ) (hq : 1 ≤ q) (hqL : q ≤ L) :
      newIndex (index q) ∈ S ↔ other q = true := by
    have h := mem_rebased_image_iff_toggle_bit newIndex hComparison.new_order.injective
      baseNew T (index q) (choice q) (hOldBit q hqL)
    rw [← hselectedPhysical q hq hqL] at h
    exact h
  have hOldEndpoint := original_right_scan_endpoint_bounds m n r N M K words otherWords signedOcc
    otherSignedOcc signedRoots otherSignedRoots lengths otherLengths cost otherCost oldIndex
    newIndex baseNew sequence hComparison hlocal j i t ha b g mask W hScan hterminalLow hOldStep
    T first
    hmask hfirst hLpos hLcases index hindex
  obtain ⟨left, hleft, hEndpointLow, hEndpointNext⟩ :=
    exists_rank_common_endpoint_low_rows hComparison hOtherTables T (index L) (θ L) (other L)
      (hNewBit L hLpos le_rfl) hOldEndpoint.1 hOldEndpoint.2
  have boolEq (x y : Bool) (h : x = true ↔ y = true) : x = y := by
    cases x <;> cases y <;> simp at h ⊢
  have hleftDominates (right : Bool) :
      newCost L (other (L - 1)) (other L) right ≤ newCost L left (other L) right := by
    by_cases hone : L = 1
    · rw [hone]
      simp only [Nat.sub_self]
      by_cases heq : left = other 0
      · rw [heq]
      · have hopposite : left = !(other 0) := by
          cases left <;> cases ho : other 0
          · exact False.elim (heq (by rw [ho]))
          · simp only [Bool.not_true]
          · simp only [Bool.not_false]
          · exact False.elim (heq (by rw [ho]))
        rw [hopposite]
        exact (hOtherInitial right).1
    · have hpred : newIndex (index (L - 1)) ⋖ newIndex (index L) := by
        simpa only [show L - 1 + 1 = L by omega] using hNewNext (L - 1) (by omega)
      have heq : left = other (L - 1) := boolEq left (other (L - 1))
        ((hleft _ hpred).symm.trans (hNewBit (L - 1) (by omega) (by omega)))
      rw [heq]
  have hlastLow : newCost L (other (L - 1)) (other L) false ≤ θ L := by
    apply (hleftDominates false).trans
    rw [hnewCostIndex L le_rfl]
    exact hEndpointLow
  have hEndpoint : ∀ hnext : c + L + 1 < M,
      newCost L (other (L - 1)) (other L) true ≤ θ L ∨
      ∀ l q, otherCost ⟨c + L + 1, hnext⟩ l false q ≤ θ (L + 1) := by
    intro hnext
    have hcover : newIndex (index L) ⋖ (⟨c + L + 1, hnext⟩ : Fin M) := by
      rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq, hnewPosition L le_rfl]
    rcases hEndpointNext _ hcover with hlow | ⟨l, q, hsmall⟩
    · left
      apply (hleftDominates true).trans
      rw [hnewCostIndex L le_rfl]
      exact hlow
    · right
      have hshort := (rank_certification_marginal_side_threshold_bounds hOtherTables
        ⟨c + L + 1, hnext⟩ l false q hsmall (θ (L + 1))
        (hθlow _) (hθhigh _)).1
      exact fun l q => (hshort l q).le
  let newb := if newIndex i ∈ baseNew then !b else b
  have hfirstChoice : choice 1 = b := hScan.first
  have hfirstOther : other 1 = newb := by
    have h := hselectedPhysical 1 le_rfl hLpos
    simpa only [hindexOne, hfirstChoice, newb] using h
  let g' := fun p => if p < c then false else other (p - c)
  have hshift (q : ℕ) : g' (c + q) = other q := by
    simp only [g', show ¬c + q < c by omega, ite_false, Nat.add_sub_cancel_left]
  have hzero : g' c = other 0 := by simpa only [Nat.add_zero] using hshift 0
  have hfirstNew : g' (c + 1) = newb := (hshift 1).trans hfirstOther
  have hbefore : ∀ p, p < c → g' p = false := by
    intro p hp
    simp only [g', ite_eq_left hp]
  have hafter : ∀ p, c + L < p → g' p = false := by
    intro p hp
    rw [show g' p = other (p - c) by simp only [g', show ¬p < c by omega, ite_false]]
    exact htail _ (by omega)
  obtain ⟨t', _ht', hNewScan, hNewLow⟩ := exists_rank_certification_scan_of_low_prefix
    hSigned hOtherTables c hnewHa newb θ L hLpos hnewBound g' hfirstNew hbefore hafter
    (by
      rw [hzero, hshift 2, ← hfirstOther]
      simpa only [hnewCost 1 hnewHa] using hOtherInitial (other 2))
    (by
      intro q hq hqL
      rw [show c + q - 1 = c + (q - 1) by omega,
        show c + q + 1 = c + (q + 1) by omega, hshift, hshift, hshift]
      simpa only [hnewCost q (by omega)] using hOtherRows q hq hqL)
    (by
      rw [show c + L - 1 = c + (L - 1) by omega, hshift, hshift,
        ← hnewCost L hnewBound]
      exact hlastLow)
    (by
      intro hnext
      rw [show c + L - 1 = c + (L - 1) by omega, hshift, hshift,
        ← hnewCost L hnewBound]
      exact hEndpoint hnext)
  have hedges := rank_certification_scan_essential_edges_of_initial_edge hOtherTables
    interacts hrows (newIndex j) hNewScan (by
      intro k hk
      have heq : k = newIndex i := hk.unique_right hNewCover
      simpa only [heq] using hessential)
  apply (hPolicy.right (newIndex j) newb).mpr
  right
  right
  exact ⟨hnewHa, t', g', _, _, hNewScan, hedges, hNewLow⟩

end MatchingRows

section CommonRightScan

variable
    {m n r N M K : ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {otherWords : Finset (Fin M) → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherFamilyOcc otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {otherFamilyRoots otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool)}
    {otherSideCores : Fin M → Bool → List (Fin m × Bool)}
    {otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m)}
    {lengths : Fin N → ℕ} {otherLengths : Fin M → ℕ}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    {otherCost : Fin M → Bool → Bool → Bool → ℚ}
    {oldIndex : Fin K → Fin N} {newIndex : Fin K → Fin M}
    {baseNew : Finset (Fin M)} {sequence : ℕ → Bool}
    {interacts : Fin M → Fin M → Prop}
    {allowedLeft allowedRight : Fin M → Bool → Prop}
    (hComparison : RankWinnerMarkedCubeComparisonHypotheses m N M K words otherWords
      signedOcc otherSignedOcc signedRoots otherSignedRoots lengths otherLengths cost otherCost
      oldIndex newIndex baseNew)
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (hOtherTables : RankCertificationMeasureTablesHypotheses m n M otherLengths otherSignedOcc
        otherCost)
    (hlocal : ∀ S i j, i ≠ j → ¬(i.val + 1 = j.val ∨ j.val + 1 = i.val) →
      (signedOcc (if i ∈ S then S.erase i else insert i S) j).2.1.length =
        (signedOcc S j).2.1.length)
    (hSigned : RankCertificationSignedFamilyHypotheses m n r M
      (fun i j : Fin M => i.val + 1 = j.val ∨ j.val + 1 = i.val)
      otherLengths otherWords otherFamilyOcc otherFamilyRoots otherSignedOcc otherSignedRoots
      otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots)
    (hPolicy : RankWinnerCertifiedPolicyHypotheses m n r M sequence otherLengths
      otherWords otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight
      interacts allowedLeft allowedRight)
    (hrows : ∀ i k, i ⋖ k → ¬interacts i k → ∀ l own q,
      otherCost i l own q = otherCost i l own false)
    (hbound : 491 ≤ n) (j i : Fin K)
    (hOldCover : oldIndex j ⋖ oldIndex i) (hNewCover : newIndex j ⋖ newIndex i)
    (hessential : interacts (newIndex j) (newIndex i))
    {t : ℕ} {ha : (oldIndex j).val + 1 < N} {b : Bool}
    {g : ℕ → Bool} {mask : Finset (Fin N)} {W : FreeGroup (Fin m)}
    (hScan : RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
      (oldIndex j).val t ha b (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if sequence q then 31 else 0)
      g mask W)
    (hterminalLow : ((signedOcc mask ⟨(oldIndex j).val + t, hScan.end_bound⟩).2.1.length : ℚ) /
      (lengths ⟨(oldIndex j).val + t, hScan.end_bound⟩ : ℚ) ≤
        ((n / 2 : ℕ) : ℚ) + 46 + if sequence t then 31 else 0)

include hSigned in
private theorem right_scan_unchanged_nonadjacent (S : Finset (Fin M)) (x y : Fin M) (hne : x ≠ y)
      (hnot : ¬(x.val + 1 = y.val ∨ y.val + 1 = x.val)) :
      (otherSignedOcc (if x ∈ S then S.erase x else insert x S) y).2.1.length =
        (otherSignedOcc S y).2.1.length := by
  classical
  by_cases hx : x ∈ S
  · have h := congrArg List.length
      (((hSigned.face (S.erase x) x (Finset.notMem_erase x S) y hne.symm).noninteracting hnot).1)
    simpa only [Finset.insert_erase hx, ite_eq_left hx] using h.symm
  · simpa only [ite_eq_right hx] using congrArg List.length
      (((hSigned.face S x hx y hne.symm).noninteracting hnot).1)

include hComparison hTables hOtherTables hlocal hSigned hPolicy hrows hbound j i hOldCover hNewCover
    hessential hScan hterminalLow in
/-- A successful actual scan starting across an adjacent common pair gives
the same physical certified side in the other cube. Interior marked rows are
reindexed exactly; a missing or displaced terminal is handled at its actual
common mask, including the one-label initial-minimum case. -/
theorem rank_winner_common_adjacent_right_scan_allowed :
    allowedRight (newIndex j) (if newIndex i ∈ baseNew then !b else b) := by
  classical
  let a := (oldIndex j).val
  let c := (newIndex j).val
  let θ := fun q => ((n / 2 : ℕ) : ℚ) + 46 + if sequence q then 31 else 0
  have hθlow (q : ℕ) : 140 ≤ θ q :=
    (rank_certification_marginal_threshold_band hbound (sequence q)).1
  have hθhigh (q : ℕ) : θ q ≤ (n : ℚ) - 169 :=
    (rank_certification_marginal_threshold_band hbound (sequence q)).2
  have hOldStep : a + 1 = (oldIndex i).val :=
    Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hOldCover)
  have hNewStep : c + 1 = (newIndex i).val :=
    Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hNewCover)
  obtain ⟨T, first, hmask, hfirst, hinterior, hposition⟩ :=
    exists_rank_low_scan_common_interior_window hTables hScan
      (fun S k => (otherSignedOcc S k).2.1.length) oldIndex newIndex
      hComparison.old_order hComparison.new_order baseNew
      (fun U k => congrArg (fun o => o.2.1.length) (hComparison.marks U k))
      (right_scan_unchanged_nonadjacent hSigned) hComparison.old_marginal
      ⟨j, Fin.ext rfl⟩ ⟨i, hOldStep.symm⟩
      hθlow hθhigh hterminalLow
  have hfirstEq : first = i := hComparison.old_order.injective
    (Fin.ext (hfirst.trans hOldStep))
  let terminalPresent : Prop := ∃ k, (oldIndex k).val = a + t
  let L := if terminalPresent then t else t - 1
  have hmissingTwo (hmissing : ¬terminalPresent) : 2 ≤ t := by
    have htpos := hScan.end_pos
    by_contra hnot
    have htone : t = 1 := by omega
    exact hmissing ⟨i, by simpa only [htone] using hOldStep.symm⟩
  have hLpos : 1 ≤ L := by
    by_cases hp : terminalPresent
    · simpa only [L, ite_eq_left hp] using hScan.end_pos
    · have := hmissingTwo hp
      simp only [L, ite_eq_right hp]
      omega
  have hLt : L ≤ t := by
    by_cases hp : terminalPresent
    · simpa only [L, ite_eq_left hp] using (le_rfl : t ≤ t)
    · simpa only [L, ite_eq_right hp] using (Nat.sub_le t 1)
  have hLcases : (L = t ∧ terminalPresent) ∨ (L + 1 = t ∧ ¬terminalPresent) := by
    by_cases hp : terminalPresent
    · exact Or.inl ⟨by simp only [L, ite_eq_left hp], hp⟩
    · have := hmissingTwo hp
      exact Or.inr ⟨by simp only [L, ite_eq_right hp]; omega, hp⟩
  have hcovered (q : ℕ) (hq : q ≤ L) : ∃ k, (oldIndex k).val = a + q := by
    by_cases hz : q = 0
    · exact ⟨j, by simp only [hz, Nat.add_zero, a]⟩
    by_cases hqt : q < t
    · obtain ⟨k, hk, _⟩ := hinterior q (by omega) hqt
      exact ⟨k, hk⟩
    · have hqeq : q = t := by omega
      have hp : terminalPresent := by
        rcases hLcases with ⟨_, hp⟩ | ⟨hstep, hp⟩
        · exact hp
        · omega
      obtain ⟨k, hk⟩ := hp
      exact ⟨k, by simpa only [hqeq] using hk⟩
  have hindexExists : ∀ q : ℕ, ∃ k : Fin K, q ≤ L → (oldIndex k).val = a + q := by
    intro q
    by_cases hq : q ≤ L
    · obtain ⟨k, hk⟩ := hcovered q hq
      exact ⟨k, fun _ => hk⟩
    · exact ⟨j, fun h => False.elim (hq h)⟩
  choose index hindex using hindexExists
  have hindexZero : index 0 = j := by
    apply hComparison.old_order.injective
    apply Fin.ext
    simpa only [Nat.add_zero] using hindex 0 (by omega)
  have hindexOne : index 1 = i := hComparison.old_order.injective
    (Fin.ext ((hindex 1 hLpos).trans hOldStep))
  have hnewPosition (q : ℕ) (hq : q ≤ L) : (newIndex (index q)).val = c + q := by
    by_cases hz : q = 0
    · simp only [hz, hindexZero, Nat.add_zero, c]
    · have hp := hposition q (by omega) (hq.trans hLt) (index q) (hindex q hq)
      rw [hfirstEq] at hp
      omega
  have hOldNext (q : ℕ) (hq : q < L) :
      oldIndex (index q) ⋖ oldIndex (index (q + 1)) := by
    rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
    rw [hindex q (by omega), hindex (q + 1) (by omega)]
    omega
  have hNewNext (q : ℕ) (hq : q < L) :
      newIndex (index q) ⋖ newIndex (index (q + 1)) := by
    rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
    rw [hnewPosition q (by omega), hnewPosition (q + 1) (by omega)]
    omega
  have hnewBound : c + L < M := by
    have h := (newIndex (index L)).isLt
    rw [hnewPosition L le_rfl] at h
    exact h
  have hnewHa : c + 1 < M := by have := (newIndex i).isLt; omega
  let oldCost := fun q l own right =>
    if h : a + q < N then cost ⟨a + q, h⟩ l own right else 0
  let newCost := fun q l own right =>
    if h : c + q < M then otherCost ⟨c + q, h⟩ l own right else 0
  let choice := fun q => g (a + q)
  let flip := fun q => if newIndex (index q) ∈ baseNew then true else false
  have hcost (q : ℕ) (hq : a + q < N) (l own right : Bool) :
      oldCost q l own right = cost ⟨a + q, hq⟩ l own right := by
    simp only [oldCost, dite_eq_left hq]
  have hnewCost (q : ℕ) (hq : c + q < M) (l own right : Bool) :
      newCost q l own right = otherCost ⟨c + q, hq⟩ l own right := by
    simp only [newCost, dite_eq_left hq]
  have hcostIndex (q : ℕ) (hq : q ≤ L) (l own right : Bool) :
      oldCost q l own right = cost (oldIndex (index q)) l own right := by
    rw [hcost q (by have := hScan.end_bound; omega)]
    congr 1
    exact Fin.ext (hindex q hq).symm
  have hnewCostIndex (q : ℕ) (hq : q ≤ L) (l own right : Bool) :
      newCost q l own right = otherCost (newIndex (index q)) l own right := by
    rw [hnewCost q (by omega)]
    congr 1
    exact Fin.ext (hnewPosition q hq).symm
  have hrectangle (own : Bool) : oldCost 1 false own false + oldCost 1 true own true =
      oldCost 1 true own false + oldCost 1 false own true := by
    simp only [hcost 1 ha]
    exact hTables.rectangle _ own
  have hotherRectangle (own : Bool) : newCost 1 false own false + newCost 1 true own true =
      newCost 1 true own false + newCost 1 false own true := by
    simp only [hnewCost 1 hnewHa]
    exact hOtherTables.rectangle _ own
  have hreindex (q : ℕ) (hq : 1 ≤ q) (hql : q < L) (l own right : Bool) :
      newCost q l own right = oldCost q
        (if flip (q - 1) then !l else l) (if flip q then !own else own)
        (if flip (q + 1) then !right else right) := by
    rw [hnewCostIndex q (by omega), hcostIndex q (by omega)]
    have hleftOld : oldIndex (index (q - 1)) ⋖ oldIndex (index q) := by
      simpa only [show q - 1 + 1 = q by omega] using hOldNext (q - 1) (by omega)
    have hleftNew : newIndex (index (q - 1)) ⋖ newIndex (index q) := by
      simpa only [show q - 1 + 1 = q by omega] using hNewNext (q - 1) (by omega)
    have h := rank_common_adjacent_triple_measure_rows hTables hOtherTables oldIndex newIndex
      hComparison.old_order.injective hComparison.new_order.injective baseNew
      (index (q - 1)) (index q) (index (q + 1)) hleftOld (hOldNext q hql)
      hleftNew (hNewNext q hql) (hComparison.periods (index q))
      (fun U => congrArg (fun o => o.2.1) (hComparison.marks U (index q))) l own right
    simpa [flip] using h
  have hread (q : ℕ) (hq : 1 ≤ q) (hqN : a + q < N) :
      ((signedOcc mask ⟨a + q, hqN⟩).2.1.length : ℚ) / (lengths ⟨a + q, hqN⟩ : ℚ) =
        oldCost q (choice (q - 1)) (choice q) (choice (q + 1)) := by
    rw [hcost q hqN]
    have h := rank_certification_measure_of_choice hTables g ⟨a + q, hqN⟩
    rw [← hScan.mask_eq] at h
    simpa only [choice, show a + q - 1 = a + (q - 1) by omega,
      show a + q + 1 = a + (q + 1) by omega] using h
  have hreadNext (q : ℕ) (hq : 1 ≤ q) (hqN : a + q < N) (hnext : a + q + 1 < N) :
      ((signedOcc (if (⟨a + q + 1, hnext⟩ : Fin N) ∈ mask then mask.erase ⟨a + q + 1, hnext⟩
        else insert ⟨a + q + 1, hnext⟩ mask) ⟨a + q, hqN⟩).2.1.length : ℚ) /
          (lengths ⟨a + q, hqN⟩ : ℚ) =
        oldCost q (choice (q - 1)) (choice q) (!(choice (q + 1))) := by
    rw [hcost q hqN]
    have h := rank_certification_measure_after_next_choice_toggle hTables g
      ⟨a + q, hqN⟩ ⟨a + q + 1, hnext⟩ rfl
    dsimp only at h
    rw [← hScan.mask_eq] at h
    simpa only [choice, show a + q - 1 = a + (q - 1) by omega,
      show a + q + 1 = a + (q + 1) by omega] using h
  have hinitial : oldCost 1 (choice 0) (choice 1) (g (a + 2)) ≤
      oldCost 1 (!(choice 0)) (choice 1) (g (a + 2)) ∧
      (oldCost 1 (choice 0) (choice 1) (g (a + 2)) =
        oldCost 1 (!(choice 0)) (choice 1) (g (a + 2)) → choice 0 = false) := by
    have h := hScan.initial
    dsimp only at h
    have hcur := rank_certification_measure_of_choice hTables g ⟨a + 1, ha⟩
    have hprev := rank_certification_measure_after_previous_choice_toggle hTables g
      ⟨a, by omega⟩ ⟨a + 1, ha⟩ rfl
    dsimp only at hprev
    rw [← hScan.mask_eq] at hcur hprev
    rw [hcur, hprev] at h
    simpa only [hcost 1 ha, choice, Nat.add_zero,
      show a + 1 - 1 = a by omega, show a + 1 + 1 = a + 2 by omega] using h
  have hOldRows (q : ℕ) (hq : 1 ≤ q) (hql : q < L) :
      oldCost q (choice (q - 1)) (choice q) (choice (q + 1)) ≤ θ q ∧
        θ q < oldCost q (choice (q - 1)) (choice q) (!(choice (q + 1))) := by
    have h := hScan.rows q hq (lt_of_lt_of_le hql hLt)
    dsimp only at h
    rw [hread q hq (by have := hScan.end_bound; omega),
      hreadNext q hq (by have := hScan.end_bound; omega) (by have := hScan.end_bound; omega)] at h
    exact h
  exact right_scan_of_matching_rows m n r N M K words otherWords signedOcc otherFamilyOcc
    otherSignedOcc signedRoots otherFamilyRoots otherSignedRoots otherSignedLeft otherSignedRight
    otherSideCores otherSideCoreRoots lengths otherLengths cost otherCost oldIndex newIndex baseNew
    sequence interacts allowedLeft allowedRight hComparison hOtherTables hlocal hSigned hPolicy
    hrows j i hNewCover hessential t ha b g mask W hScan hterminalLow hθlow hθhigh hOldStep
    hNewStep T first hmask hfirst hLpos hLcases index hindex hindexOne hnewPosition hNewNext
    hnewBound hnewHa hnewCost hnewCostIndex hrectangle hotherRectangle hreindex hinitial hOldRows

end CommonRightScan

end BurnsideX.Proof
