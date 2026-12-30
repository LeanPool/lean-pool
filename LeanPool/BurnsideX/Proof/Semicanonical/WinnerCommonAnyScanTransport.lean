/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CommonCubeEndpointRows
public import LeanPool.BurnsideX.Proof.Semicanonical.CommonInitialReferenceMinimum
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationCommonProperWindow
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationOrientationTransport
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationHighScanRealization
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationScanEssentialEdges

/-! # Transport actual right scans with either terminal status -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

open scoped symmDiff

section

variable
    {m n r N M K : ℕ} {words : Finset (Fin N) → FreeGroup (Fin m)}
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
    (hOldOrder : StrictMono oldIndex) (hNewOrder : StrictMono newIndex)
    (hMarks : ∀ (U : Finset (Fin K)) (j : Fin K),
      signedOcc (U.image oldIndex) (oldIndex j) =
        otherSignedOcc (baseNew ∆ U.image newIndex) (newIndex j))
    (hPeriods : ∀ j, lengths (oldIndex j) = otherLengths (newIndex j))
    (hOldMarginal : ∀ i : Fin N, (∀ j, oldIndex j ≠ i) → ∃ l q, cost i l false q < 78)
    (hNewMarginal : ∀ i : Fin M, (∀ j, newIndex j ≠ i) → ∃ l q, otherCost i l false q < 78)
    (hBaseCovered : baseNew ⊆ Finset.univ.image newIndex)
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
    (interacts : Fin M → Fin M → Prop)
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

namespace
  exists_rank_common_adjacent_right_scan_any_status_of_base_image_coverage_with_missing_terminal

include hOldOrder hNewOrder hMarks hPeriods hNewMarginal hBaseCovered hOtherTables hSigned
    interacts hrows j i hNewCover hessential hScan in
private theorem transport_of_proper_rows :
    let a : ℕ := (↑(oldIndex j) : ℕ)
    let c : ℕ := (↑(newIndex j) : ℕ)
    let θ : ℕ → ℚ := open scoped Classical in fun q => (↑(n / 2) : ℚ) + 46 + if sequence q =
      true then 31 else 0
    ∀ (_ : ∀ (q : ℕ), 140 ≤ θ q),
    ∀ (_ : ∀ (q : ℕ), θ q ≤ (↑n : ℚ) - 169),
    ∀ (_ : c + 1 = (↑(newIndex i) : ℕ)),
    ∀ (T : Finset (Fin K)),
    ∀ (_ : Fin K),
    ∀ (L : ℕ),
    ∀ (_ : 1 ≤ L),
    ∀ (_ : L = t ∨ L + 1 = t),
    ∀ (_ : L = t ∧ Finset.image oldIndex T = mask ∨
      L + 1 = t ∧
        Finset.image oldIndex T = mask.erase ⟨(↑(oldIndex j) : ℕ) + t, hScan.end_bound⟩ ∧
          ∀ (k : Fin K), (↑(oldIndex k) : ℕ) ≠ (↑(oldIndex j) : ℕ) + t),
    ∀ (index : ℕ → Fin K),
    ∀ (_ : ∀ q ≤ L, (↑(oldIndex (index q)) : ℕ) = a + q),
    ∀ (_ : ∀ q ≤ L, (↑(newIndex (index q)) : ℕ) = c + q),
    ∀ (_ : c + L < M),
    ∀ (hnewHa : c + 1 < M),
    let newCost : ℕ → Bool → Bool → Bool → ℚ := open scoped Classical in fun q l own right =>
      if h : c + q < M then otherCost ⟨c + q, h⟩ l own right else 0
    ∀ (_ : ∀ (q : ℕ) (hq : c + q < M) (l own right : Bool), newCost q l own right = otherCost
      ⟨c + q, hq⟩ l own right),
    ∀ (other : ℕ → Bool),
    let S : Finset (Fin M) := baseNew ∆ Finset.image newIndex T
    ∀ (_ : ∀ (q : ℕ), 1 ≤ q → q ≤ L → (newIndex (index q) ∈ S ↔ other q = true)),
    ∀ (_ : ∀ (left : Bool),
      (∀ (k : Fin M), k ⋖ newIndex (index L) → (k ∈ S ↔ left = true)) →
        ∀ (right : Bool), newCost L (other (L - 1)) (other L) right = otherCost (newIndex
      (index L)) left (other L) right),
    ∀ (_ : ∀ (k : Fin K),
      index L < k →
        ((↑(signedOcc (Finset.image oldIndex T) (oldIndex (index L))).2.1.length : ℚ) /
              (↑(lengths (oldIndex (index L))) : ℚ) ≤
            θ L ↔
          (↑(signedOcc
                          (if oldIndex k ∈ Finset.image oldIndex T then (Finset.image oldIndex
      T).erase (oldIndex k)
                          else insert (oldIndex k) (Finset.image oldIndex T))
                          (oldIndex (index L))).2.1.length :
                ℚ) /
              (↑(lengths (oldIndex (index L))) : ℚ) ≤
            θ L)),
    let newb : Bool := open scoped Classical in if newIndex i ∈ baseNew then !b else b
    let g' : ℕ → Bool := open scoped Classical in fun p => if p < c then false else other (p -
      c)
    ∀ (_ : ∀ (q : ℕ), g' (c + q) = other q),
    ∀ (_ : g' (c + 1) = newb),
    ∀ (_ : ∀ p < c, g' p = false),
    ∀ (_ : ∀ (p : ℕ), c + L < p → g' p = false),
    ∀ (_ : ∀ (right : Bool),
      otherCost ⟨c + 1, hnewHa⟩ (g' c) newb right ≤ otherCost ⟨c + 1, hnewHa⟩ (!g' c) newb
      right ∧
        (otherCost ⟨c + 1, hnewHa⟩ (g' c) newb right = otherCost ⟨c + 1, hnewHa⟩ (!g' c) newb
      right → g' c = false)),
    ∀ (_ : ∀ (q : ℕ),
      1 ≤ q →
        ∀ (hqt : q < L),
          otherCost ⟨c + q, (by have := hScan.end_bound; omega)⟩ (g' (c + q - 1)) (g' (c + q))
      (g' (c + q + 1)) ≤ θ q ∧
            θ q < otherCost ⟨c + q, (by have := hScan.end_bound; omega)⟩ (g' (c + q - 1)) (g'
      (c + q)) !g' (c + q + 1)),
    ∃ (hStart : (↑(newIndex j) : ℕ) + 1 < M),
      ∃ t' g' mask' W',
        ∃ (_ :
          RankCertificationScanWordHypotheses m n r M otherLengths otherWords otherSignedOcc
      otherSignedRoots
            (↑(newIndex j) : ℕ) t' hStart (if newIndex i ∈ baseNew then !b else b)
            (fun q => (↑(n / 2) : ℚ) + 46 + if sequence q = true then 31 else 0) g' mask' W'),
          (∀ (x y : Fin M), x ⋖ y → (↑(newIndex j) : ℕ) ≤ (↑x : ℕ) → (↑y : ℕ) ≤ (↑(newIndex j)
      : ℕ) + t' → interacts x y) ∧
            ∃ L endpoint,
              (L = t ∨ L + 1 = t) ∧
                (↑(oldIndex endpoint) : ℕ) = (↑(oldIndex j) : ℕ) + L ∧
                  (↑(newIndex endpoint) : ℕ) = (↑(newIndex j) : ℕ) + L ∧
                    (t' = L ∨ t' = L + 1) ∧ (L + 1 = t → ∀ (k : Fin K), (↑(oldIndex k) : ℕ) ≠
      (↑(oldIndex j) : ℕ) + t) := by
  classical
  intro a c θ hθlow hθhigh hNewStep T first L hLpos hLlengths hmaskCases index hindex
    hnewPosition hnewBound hnewHa newCost hnewCost other S hNewBit hChosenLeftValue
    hEndpointStatus newb g' hshift hfirstNew hbefore hafter hinitialNew hproperNew
  have finish (t' : ℕ) (gNew : ℕ → Bool)
      (hLengths : t' = L ∨ t' = L + 1)
      (hNewScan : RankCertificationScanWordHypotheses m n r M otherLengths otherWords
        otherSignedOcc otherSignedRoots c t' hnewHa newb θ gNew
        (Finset.univ.filter (fun k : Fin M => gNew k.val = true))
        (otherWords (Finset.univ.filter (fun k : Fin M => gNew k.val = true)))) :
      ∃ (hStart : (newIndex j).val + 1 < M) (t' : ℕ) (gNew : ℕ → Bool)
        (mask' : Finset (Fin M)) (W' : FreeGroup (Fin m)),
      ∃ hNewScan : RankCertificationScanWordHypotheses m n r M otherLengths otherWords
        otherSignedOcc otherSignedRoots (newIndex j).val t' hStart
        (if newIndex i ∈ baseNew then !b else b) θ gNew mask' W',
        (∀ x y : Fin M, x ⋖ y → (newIndex j).val ≤ x.val →
          y.val ≤ (newIndex j).val + t' → interacts x y) ∧
        ∃ (L : ℕ) (endpoint : Fin K),
          (L = t ∨ L + 1 = t) ∧
          (oldIndex endpoint).val = (oldIndex j).val + L ∧
          (newIndex endpoint).val = (newIndex j).val + L ∧
          (t' = L ∨ t' = L + 1) ∧
          (L + 1 = t → ∀ k, (oldIndex k).val ≠ (oldIndex j).val + t) := by
    have hedges := rank_certification_scan_essential_edges_of_initial_edge hOtherTables
      interacts hrows (newIndex j) hNewScan (by
        intro k hk
        have heq : k = newIndex i := hk.unique_right hNewCover
        simpa only [heq] using hessential)
    refine ⟨hnewHa, t', gNew, _, _, hNewScan, hedges, L, index L,
      hLlengths, hindex L le_rfl, hnewPosition L le_rfl, hLengths, ?_⟩
    intro hDrop k
    rcases hmaskCases with ⟨hSame, _⟩ | ⟨_, _, hAbsent⟩
    · omega
    · exact hAbsent k
  by_cases hlow : ((signedOcc (T.image oldIndex) (oldIndex (index L))).2.1.length : ℚ) /
      (lengths (oldIndex (index L)) : ℚ) ≤ θ L
  · obtain ⟨left, hleft, hEndpointLow, hEndpointNext⟩ :=
      exists_rank_common_endpoint_rows_in_set_of_base_image_coverage
        hOldOrder hNewOrder hMarks hPeriods hNewMarginal hBaseCovered hOtherTables
        T (index L) (Set.Iic (θ L)) (other L) (hNewBit L hLpos le_rfl) hlow
        (fun k hk => (hEndpointStatus k hk).mp hlow)
    have hlastLow : newCost L (other (L - 1)) (other L) false ≤ θ L := by
      rw [hChosenLeftValue left hleft false]
      exact hEndpointLow
    have hEndpoint : ∀ hnext : c + L + 1 < M,
        newCost L (other (L - 1)) (other L) true ≤ θ L ∨
          ∀ l q, otherCost ⟨c + L + 1, hnext⟩ l false q ≤ θ (L + 1) := by
      intro hnext
      have hcover : newIndex (index L) ⋖ (⟨c + L + 1, hnext⟩ : Fin M) := by
        rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq, hnewPosition L le_rfl]
      rcases hEndpointNext _ hcover with hnextLow | ⟨l, q, hsmall⟩
      · left
        rw [hChosenLeftValue left hleft true]
        exact hnextLow
      · right
        have hshort := (rank_certification_marginal_side_threshold_bounds hOtherTables
          ⟨c + L + 1, hnext⟩ l false q hsmall (θ (L + 1)) (hθlow _) (hθhigh _)).1
        exact fun l q => (hshort l q).le
    obtain ⟨t', hLengths, hNewScan, _hLow⟩ := exists_rank_certification_scan_of_low_prefix
      hSigned hOtherTables c hnewHa newb θ L hLpos hnewBound g' hfirstNew hbefore hafter
      (by simpa only [hshift 2] using hinitialNew (g' (c + 2))) hproperNew
      (by
        rw [show c + L - 1 = c + (L - 1) by omega, hshift, hshift,
          ← hnewCost L hnewBound]
        exact hlastLow)
      (by
        intro hnext
        rw [show c + L - 1 = c + (L - 1) by omega, hshift, hshift,
          ← hnewCost L hnewBound]
        exact hEndpoint hnext)
    exact finish t' g' hLengths hNewScan
  · have hhigh := lt_of_not_ge hlow
    obtain ⟨left, hleft, hEndpointHigh, hEndpointNext⟩ :=
      exists_rank_common_endpoint_rows_in_set_of_base_image_coverage
        hOldOrder hNewOrder hMarks hPeriods hNewMarginal hBaseCovered hOtherTables
        T (index L) (Set.Ioi (θ L)) (other L) (hNewBit L hLpos le_rfl) hhigh
        (fun k hk => lt_of_not_ge (fun h => hlow ((hEndpointStatus k hk).mpr h)))
    have hlastHigh : θ L < newCost L (other (L - 1)) (other L) false := by
      rw [hChosenLeftValue left hleft false]
      exact hEndpointHigh
    have hEndpoint : ∀ hnext : c + L + 1 < M,
        θ L < newCost L (other (L - 1)) (other L) true ∨
          ∀ l q, θ (L + 1) < otherCost ⟨c + L + 1, hnext⟩ l true q := by
      intro hnext
      have hcover : newIndex (index L) ⋖ (⟨c + L + 1, hnext⟩ : Fin M) := by
        rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq, hnewPosition L le_rfl]
      rcases hEndpointNext _ hcover with hnextHigh | ⟨l, q, hsmall⟩
      · left
        rw [hChosenLeftValue left hleft true]
        exact hnextHigh
      · exact Or.inr (rank_certification_marginal_side_threshold_bounds hOtherTables
          ⟨c + L + 1, hnext⟩ l false q hsmall (θ (L + 1)) (hθlow _) (hθhigh _)).2
    obtain ⟨t', gNew, hLengths, hNewScan, _hHigh⟩ := exists_rank_certification_scan_of_high_prefix
      hSigned hOtherTables c hnewHa newb θ L hLpos hnewBound g' hfirstNew hbefore hafter
      hinitialNew hproperNew
      (by
        rw [show c + L - 1 = c + (L - 1) by omega, hshift, hshift,
          ← hnewCost L hnewBound]
        exact hlastHigh)
      (by
        intro hnext
        rw [show c + L - 1 = c + (L - 1) by omega, hshift, hshift,
          ← hnewCost L hnewBound]
        exact hEndpoint hnext)
    exact finish t' gNew hLengths hNewScan

include hOldOrder hlocal hScan in
private theorem endpoint_status_of_later_toggle (T : Finset (Fin K)) (L : ℕ)
    (index : ℕ → Fin K) (hindex : ∀ q ≤ L, (oldIndex (index q)).val = (oldIndex j).val + q)
    (hmaskCases : L = t ∧ T.image oldIndex = mask ∨
      L + 1 = t ∧ T.image oldIndex = mask.erase ⟨(oldIndex j).val + t, hScan.end_bound⟩ ∧
        ∀ k, (oldIndex k).val ≠ (oldIndex j).val + t)
    (k : Fin K) (hk : index L < k) :
    let θ := fun q => ((n / 2 : ℕ) : ℚ) + 46 + if sequence q then 31 else 0
    (((signedOcc (T.image oldIndex) (oldIndex (index L))).2.1.length : ℚ) /
        (lengths (oldIndex (index L)) : ℚ) ≤ θ L ↔
      ((signedOcc (if oldIndex k ∈ T.image oldIndex then
        (T.image oldIndex).erase (oldIndex k) else insert (oldIndex k) (T.image oldIndex))
        (oldIndex (index L))).2.1.length : ℚ) /
        (lengths (oldIndex (index L)) : ℚ) ≤ θ L) := by
  intro θ
  rcases hmaskCases with ⟨hLtEq, hmaskT⟩ | ⟨hLstep, _hmaskT, hmissing⟩
  · rw [hmaskT]
    have h := rank_certification_terminal_right_toggle_status_iff hScan hlocal
      (oldIndex (index L)) (by have := hindex L le_rfl; omega)
      (oldIndex k) (hOldOrder hk)
    simpa only [hLtEq] using h
  · have hEndpointIndex := hindex L le_rfl
    have hLater : (oldIndex (index L)).val < (oldIndex k).val := hOldOrder hk
    have hMissing := hmissing k
    rw [hlocal (T.image oldIndex) (oldIndex k) (oldIndex (index L))
      (ne_of_gt (hOldOrder hk)) (by
        rintro (hback | hforward) <;> omega)]

include hOldOrder hNewOrder hMarks hPeriods hNewMarginal hBaseCovered hTables hOtherTables hlocal
    hSigned interacts hrows j i hOldCover hNewCover hessential hScan in
private theorem scan_of_matching_rows :
    let a : ℕ := (↑(oldIndex j) : ℕ)
    let c : ℕ := (↑(newIndex j) : ℕ)
    let θ : ℕ → ℚ := open scoped Classical in fun q => (↑(n / 2) : ℚ) + 46 + if sequence q =
      true then 31 else 0
    ∀ (_ : ∀ (q : ℕ), 140 ≤ θ q),
    ∀ (_ : ∀ (q : ℕ), θ q ≤ (↑n : ℚ) - 169),
    ∀ (_ : a + 1 = (↑(oldIndex i) : ℕ)),
    ∀ (_ : c + 1 = (↑(newIndex i) : ℕ)),
    ∀ (T : Finset (Fin K)),
    ∀ (first : Fin K),
    ∀ (L : ℕ),
    ∀ (_ : 1 ≤ L),
    ∀ (_ : L = t ∨ L + 1 = t),
    ∀ (_ : (↑(oldIndex first) : ℕ) = (↑(oldIndex j) : ℕ) + 1),
    ∀ (_ : L = t ∧ Finset.image oldIndex T = mask ∨
      L + 1 = t ∧
        Finset.image oldIndex T = mask.erase ⟨(↑(oldIndex j) : ℕ) + t, hScan.end_bound⟩ ∧
          ∀ (k : Fin K), (↑(oldIndex k) : ℕ) ≠ (↑(oldIndex j) : ℕ) + t),
    ∀ (_ : ∀ q ≤ L, ∀ (k : Fin K), (↑(oldIndex k) : ℕ) = (↑(oldIndex j) : ℕ) + q → (k ∈ T ↔ g
      ((↑(oldIndex j) : ℕ) + q) = true)),
    ∀ (index : ℕ → Fin K),
    ∀ (_ : ∀ q ≤ L, (↑(oldIndex (index q)) : ℕ) = a + q),
    ∀ (_ : index 0 = j),
    ∀ (_ : index 1 = i),
    ∀ (_ : ∀ q ≤ L, (↑(newIndex (index q)) : ℕ) = c + q),
    ∀ (_ : ∀ q < L, newIndex (index q) ⋖ newIndex (index (q + 1))),
    ∀ (_ : c + L < M),
    ∀ (_ : c + 1 < M),
    let oldCost : ℕ → Bool → Bool → Bool → ℚ := open scoped Classical in fun q l own right =>
      if h : a + q < N then cost ⟨a + q, h⟩ l own right else 0
    let newCost : ℕ → Bool → Bool → Bool → ℚ := open scoped Classical in fun q l own right =>
      if h : c + q < M then otherCost ⟨c + q, h⟩ l own right else 0
    let choice : ℕ → Bool := fun q => g (a + q)
    let flip : ℕ → Bool := open scoped Classical in fun q => if newIndex (index q) ∈ baseNew
      then true else false
    ∀ (_ : ∀ (q : ℕ) (hq : c + q < M) (l own right : Bool), newCost q l own right = otherCost
      ⟨c + q, hq⟩ l own right),
    ∀ (_ : ∀ q ≤ L, ∀ (l own right : Bool), oldCost q l own right = cost (oldIndex (index q))
      l own right),
    ∀ (_ : ∀ q ≤ L, ∀ (l own right : Bool), newCost q l own right = otherCost (newIndex (index
      q)) l own right),
    ∀ (_ : ∀ (own : Bool),
      oldCost 1 false own false + oldCost 1 true own true = oldCost 1 true own false + oldCost
      1 false own true),
    ∀ (_ : ∀ (own : Bool),
      newCost 1 false own false + newCost 1 true own true = newCost 1 true own false + newCost
      1 false own true),
    ∀ (_ : ∀ (q : ℕ),
      1 ≤ q →
        q < L →
          ∀ (l own right : Bool),
            newCost q l own right =
              oldCost q (if flip (q - 1) = true then !l else l) (if flip q = true then !own
      else own)
                (if flip (q + 1) = true then !right else right)),
    ∀ (_ : oldCost 1 (choice 0) (choice 1) (g (a + 2)) ≤ oldCost 1 (!choice 0) (choice 1) (g
      (a + 2)) ∧
      (oldCost 1 (choice 0) (choice 1) (g (a + 2)) = oldCost 1 (!choice 0) (choice 1) (g (a +
      2)) → choice 0 = false)),
    ∀ (_ : ∀ (q : ℕ),
      1 ≤ q →
        q < L →
          oldCost q (choice (q - 1)) (choice q) (choice (q + 1)) ≤ θ q ∧
            θ q < oldCost q (choice (q - 1)) (choice q) !choice (q + 1)),
    ∃ (hStart : (↑(newIndex j) : ℕ) + 1 < M),
      ∃ t' g' mask' W',
        ∃ (_ :
          RankCertificationScanWordHypotheses m n r M otherLengths otherWords otherSignedOcc
      otherSignedRoots
            (↑(newIndex j) : ℕ) t' hStart (if newIndex i ∈ baseNew then !b else b)
            (fun q => (↑(n / 2) : ℚ) + 46 + if sequence q = true then 31 else 0) g' mask' W'),
          (∀ (x y : Fin M), x ⋖ y → (↑(newIndex j) : ℕ) ≤ (↑x : ℕ) → (↑y : ℕ) ≤ (↑(newIndex j)
      : ℕ) + t' → interacts x y) ∧
            ∃ L endpoint,
              (L = t ∨ L + 1 = t) ∧
                (↑(oldIndex endpoint) : ℕ) = (↑(oldIndex j) : ℕ) + L ∧
                  (↑(newIndex endpoint) : ℕ) = (↑(newIndex j) : ℕ) + L ∧
                    (t' = L ∨ t' = L + 1) ∧ (L + 1 = t → ∀ (k : Fin K), (↑(oldIndex k) : ℕ) ≠
      (↑(oldIndex j) : ℕ) + t) := by
  classical
  intro a c θ hθlow hθhigh hOldStep hNewStep T first L hLpos hLlengths hfirst hmaskCases hBits
    index hindex hindexZero hindexOne hnewPosition hNewNext hnewBound hnewHa oldCost newCost
    choice flip hnewCost hcostIndex hnewCostIndex hrectangle hotherRectangle hreindex hinitial
    hOldRows
  obtain ⟨other, hselected, htail, hOtherInitial, hOtherRows⟩ :=
    exists_reindexed_threshold_scan_prefix_history oldCost newCost θ choice flip L hLpos
      hrectangle hotherRectangle hreindex (g (a + 2)) hinitial hOldRows
  have hselectedPhysical (q : ℕ) (hq : 1 ≤ q) (hqL : q ≤ L) :
      other q = if newIndex (index q) ∈ baseNew then !(choice q) else choice q := by
    simpa [flip] using hselected q hq hqL
  let S := baseNew ∆ T.image newIndex
  have hOldBit (q : ℕ) (hq : q ≤ L) : index q ∈ T ↔ choice q = true := by
    exact hBits q hq (index q) (hindex q hq)
  have hNewBit (q : ℕ) (hq : 1 ≤ q) (hqL : q ≤ L) :
      newIndex (index q) ∈ S ↔ other q = true := by
    have h := mem_rebased_image_iff_toggle_bit newIndex hNewOrder.injective
      baseNew T (index q) (choice q) (hOldBit q hqL)
    rw [← hselectedPhysical q hq hqL] at h
    exact h
  have boolEq (x y : Bool) (h : x = true ↔ y = true) : x = y := by
    cases x <;> cases y <;> simp at h ⊢
  obtain ⟨oldReference, hOldLeft, hOldRight, _hOldReference⟩ :=
    exists_rank_certification_mask_reference_row hTables (T.image oldIndex) (oldIndex i)
  have hOldAnchor : oldIndex j ∈ T.image oldIndex ↔ choice 0 = true := by
    simpa only [Finset.mem_image, hOldOrder.injective.eq_iff, exists_eq_right,
      hindexZero] using hOldBit 0 (by omega)
  have hOldOwn : oldIndex i ∈ T.image oldIndex ↔ choice 1 = true := by
    simpa only [Finset.mem_image, hOldOrder.injective.eq_iff, exists_eq_right,
      hindexOne] using hOldBit 1 hLpos
  have hOldReferenceLeft : oldReference.1 = choice 0 :=
    boolEq _ _ ((hOldLeft _ hOldCover).symm.trans hOldAnchor)
  have hSourceMin :
      ((signedOcc (T.image oldIndex) (oldIndex i)).2.1.length : ℚ) /
          (lengths (oldIndex i) : ℚ) ≤
        ((signedOcc ((if j ∈ T then T.erase j else insert j T).image oldIndex)
          (oldIndex i)).2.1.length : ℚ) / (lengths (oldIndex i) : ℚ) := by
    have hvalue := rank_certification_measure_of_mask hTables (T.image oldIndex)
      (oldIndex i) oldReference.1 (choice 1) oldReference.2 hOldOwn hOldLeft hOldRight
    have hturned := rank_certification_measure_after_previous_mask_toggle hTables
      (T.image oldIndex) (oldIndex j) (oldIndex i) hOldCover oldReference (choice 1)
      hOldOwn hOldLeft hOldRight
    rw [image_signed_toggle oldIndex hOldOrder.injective, hvalue, hturned,
      hOldReferenceLeft]
    have hmin := rational_rectangle_initial_choice_minimal
      (fun l right => oldCost 1 l (choice 1) right) (hrectangle (choice 1))
      (choice 0) (g (a + 2)) hinitial oldReference.2
    simpa only [hcostIndex 1 hLpos, hindexOne] using hmin
  obtain ⟨newReference, hReferenceLeft, _hReferenceRight, hReferenceMin⟩ :=
    exists_rank_common_initial_minimizing_reference hNewOrder.injective hMarks hPeriods
      hOtherTables T j i hNewCover (other 1)
      (by simpa only [hindexOne] using hNewBit 1 le_rfl hLpos) hSourceMin
  have hChosenLeftValue (left : Bool)
      (hleft : ∀ k, k ⋖ newIndex (index L) → (k ∈ S ↔ left = true)) (right : Bool) :
      newCost L (other (L - 1)) (other L) right =
        otherCost (newIndex (index L)) left (other L) right := by
    by_cases hone : L = 1
    · have hleftEq : left = newReference.1 := boolEq _ _
        ((hleft _ (by simpa only [hone, hindexOne] using hNewCover)).symm.trans
          (hReferenceLeft _ hNewCover))
      have hmin : otherCost (newIndex i) (other 0) (other 1) false ≤
          otherCost (newIndex i) (!(other 0)) (other 1) false := by
        simpa only [hnewCostIndex 1 hLpos, hindexOne] using (hOtherInitial false).1
      have heq := rational_rectangle_row_values_eq_of_weak_minima
        (fun l right => otherCost (newIndex i) l (other 1) right)
        (hOtherTables.rectangle _ (other 1)) (other 0) newReference.1 false false
        hmin (hReferenceMin false) right
      simpa only [hone, Nat.sub_self, hnewCostIndex 1 hLpos, hindexOne, hleftEq] using heq
    · have hpred : newIndex (index (L - 1)) ⋖ newIndex (index L) := by
        simpa only [show L - 1 + 1 = L by omega] using hNewNext (L - 1) (by omega)
      have heq : left = other (L - 1) := boolEq _ _
        ((hleft _ hpred).symm.trans (hNewBit (L - 1) (by omega) (by omega)))
      rw [heq, hnewCostIndex L le_rfl]
  have hEndpointStatus := endpoint_status_of_later_toggle hOldOrder hlocal j hScan
    T L index hindex hmaskCases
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
  have hinitialNew (right : Bool) :
      otherCost ⟨c + 1, hnewHa⟩ (g' c) newb right ≤
          otherCost ⟨c + 1, hnewHa⟩ (!(g' c)) newb right ∧
        (otherCost ⟨c + 1, hnewHa⟩ (g' c) newb right =
          otherCost ⟨c + 1, hnewHa⟩ (!(g' c)) newb right → g' c = false) := by
    rw [hzero, ← hfirstOther]
    simpa only [hnewCost 1 hnewHa] using hOtherInitial right
  have hproperNew : ∀ q (_hq : 1 ≤ q) (hqt : q < L),
      otherCost ⟨c + q, by omega⟩ (g' (c + q - 1)) (g' (c + q)) (g' (c + q + 1)) ≤ θ q ∧
        θ q < otherCost ⟨c + q, by omega⟩
          (g' (c + q - 1)) (g' (c + q)) (!(g' (c + q + 1))) := by
    intro q hq hqt
    rw [show c + q - 1 = c + (q - 1) by omega,
      show c + q + 1 = c + (q + 1) by omega, hshift, hshift, hshift]
    simpa only [hnewCost q (by omega)] using hOtherRows q hq hqt
  exact transport_of_proper_rows hOldOrder hNewOrder hMarks hPeriods hNewMarginal hBaseCovered
    hOtherTables hSigned interacts hrows j i hNewCover hessential hScan hθlow hθhigh hNewStep
    T first L hLpos hLlengths hmaskCases
    index hindex hnewPosition hnewBound hnewHa hnewCost other hNewBit hChosenLeftValue
    hEndpointStatus hshift hfirstNew hbefore hafter hinitialNew hproperNew

end exists_rank_common_adjacent_right_scan_any_status_of_base_image_coverage_with_missing_terminal

open exists_rank_common_adjacent_right_scan_any_status_of_base_image_coverage_with_missing_terminal

include hOldOrder hNewOrder hMarks hPeriods hOldMarginal hNewMarginal hBaseCovered hTables
    hOtherTables hlocal hSigned interacts hrows hbound j i hOldCover hNewCover hessential hScan
    in
/-- An actual scan rebases across an arbitrary covered common base.
The omitted or born terminal is handled by its actual marginal side; the
result is a full terminating scan with at most one endpoint label changed. -/
theorem
  exists_rank_common_adjacent_right_scan_any_status_of_base_image_coverage_with_missing_terminal :
    ∃ (hStart : (newIndex j).val + 1 < M) (t' : ℕ) (g' : ℕ → Bool)
      (mask' : Finset (Fin M)) (W' : FreeGroup (Fin m)),
    ∃ _hNewScan : RankCertificationScanWordHypotheses m n r M otherLengths otherWords
      otherSignedOcc otherSignedRoots (newIndex j).val t' hStart
      (if newIndex i ∈ baseNew then !b else b)
      (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if sequence q then 31 else 0) g' mask' W',
      (∀ x y : Fin M, x ⋖ y → (newIndex j).val ≤ x.val →
        y.val ≤ (newIndex j).val + t' → interacts x y) ∧
      ∃ (L : ℕ) (endpoint : Fin K),
        (L = t ∨ L + 1 = t) ∧
        (oldIndex endpoint).val = (oldIndex j).val + L ∧
        (newIndex endpoint).val = (newIndex j).val + L ∧
        (t' = L ∨ t' = L + 1) ∧
        (L + 1 = t → ∀ k, (oldIndex k).val ≠ (oldIndex j).val + t) := by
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
  have hnewlocal (S : Finset (Fin M)) (x y : Fin M) (hne : x ≠ y)
      (hnot : ¬(x.val + 1 = y.val ∨ y.val + 1 = x.val)) :
      (otherSignedOcc (if x ∈ S then S.erase x else insert x S) y).2.1.length =
        (otherSignedOcc S y).2.1.length := by
    by_cases hx : x ∈ S
    · have h := congrArg List.length
        (((hSigned.face (S.erase x) x (Finset.notMem_erase x S) y hne.symm).noninteracting hnot).1)
      simpa only [Finset.insert_erase hx, ite_eq_left hx] using h.symm
    · simpa only [ite_eq_right hx] using congrArg List.length
        (((hSigned.face S x hx y hne.symm).noninteracting hnot).1)
  obtain ⟨T, first, L, hLpos, hLlengths, hfirst, hmaskCases, hBits, hplaced⟩ :=
    exists_rank_scan_common_proper_window hTables hScan
      (fun S k => (otherSignedOcc S k).2.1.length) oldIndex newIndex
      hOldOrder hNewOrder baseNew
      (fun U k => congrArg (fun o => o.2.1.length) (hMarks U k))
      hlocal hnewlocal hOldMarginal ⟨j, Fin.ext rfl⟩ ⟨i, hOldStep.symm⟩ hθlow hθhigh
  have hfirstEq : first = i := hOldOrder.injective (Fin.ext (hfirst.trans hOldStep))
  have hLt : L ≤ t := by rcases hLlengths with h | h <;> omega
  have hcovered (q : ℕ) (hq : q ≤ L) : ∃ k, (oldIndex k).val = a + q := by
    by_cases hz : q = 0
    · exact ⟨j, by simp only [hz, Nat.add_zero, a]⟩
    · obtain ⟨k, hk, _⟩ := hplaced q (by omega) hq
      exact ⟨k, hk⟩
  have hindexExists : ∀ q : ℕ, ∃ k : Fin K, q ≤ L → (oldIndex k).val = a + q := by
    intro q
    by_cases hq : q ≤ L
    · obtain ⟨k, hk⟩ := hcovered q hq
      exact ⟨k, fun _ => hk⟩
    · exact ⟨j, fun h => False.elim (hq h)⟩
  choose index hindex using hindexExists
  have hindexZero : index 0 = j := by
    apply hOldOrder.injective
    apply Fin.ext
    simpa only [Nat.add_zero] using hindex 0 (by omega)
  have hindexOne : index 1 = i := hOldOrder.injective
    (Fin.ext ((hindex 1 hLpos).trans hOldStep))
  have hnewPosition (q : ℕ) (hq : q ≤ L) : (newIndex (index q)).val = c + q := by
    by_cases hz : q = 0
    · simp only [hz, hindexZero, Nat.add_zero, c]
    · obtain ⟨k, hk, hpos⟩ := hplaced q (by omega) hq
      have heq : k = index q := hOldOrder.injective (Fin.ext (hk.trans (hindex q hq).symm))
      rw [heq, hfirstEq] at hpos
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
      hOldOrder.injective hNewOrder.injective baseNew
      (index (q - 1)) (index q) (index (q + 1)) hleftOld (hOldNext q hql)
      hleftNew (hNewNext q hql) (hPeriods (index q))
      (fun U => congrArg (fun o => o.2.1) (hMarks U (index q))) l own right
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
  exact scan_of_matching_rows hOldOrder hNewOrder hMarks hPeriods hNewMarginal hBaseCovered
    hTables hOtherTables hlocal hSigned interacts hrows j i hOldCover hNewCover hessential hScan
    hθlow hθhigh hOldStep hNewStep T first L hLpos hLlengths hfirst
    hmaskCases hBits index hindex hindexZero hindexOne hnewPosition hNewNext hnewBound hnewHa
    hnewCost hcostIndex hnewCostIndex hrectangle hotherRectangle hreindex hinitial hOldRows

end

end BurnsideX.Proof
