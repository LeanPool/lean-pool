/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CommonCubeBodyAdjacency
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationHighScan

/-! # A successful scan's actual common processing mask and interior window -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

open scoped symmDiff

/-- A successful scan whose first side is common has an
actual common processing mask and an uninterrupted interior interval in
the other family. The omitted labels are only marginal labels. -/
theorem exists_rank_low_scan_common_interior_window {m n r N M K : ℕ}
    {lengths : Fin N → ℕ} {words : Finset (Fin N) → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    {a t : ℕ} {ha : a + 1 < N} {b : Bool} {threshold : ℕ → ℚ}
    {g : ℕ → Bool} {mask : Finset (Fin N)} {W : FreeGroup (Fin m)}
    (hScan : RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
      a t ha b threshold g mask W)
    (newBodyLength : Finset (Fin M) → Fin M → ℕ)
    (oldIndex : Fin K → Fin N) (newIndex : Fin K → Fin M)
    (hold : StrictMono oldIndex) (hnew : StrictMono newIndex) (base : Finset (Fin M))
    (hmarks : ∀ (T : Finset (Fin K)) (j : Fin K),
      (signedOcc (T.image oldIndex) (oldIndex j)).2.1.length =
        newBodyLength (base ∆ T.image newIndex) (newIndex j))
    (hlocal : ∀ S i j, i ≠ j → ¬(i.val + 1 = j.val ∨ j.val + 1 = i.val) →
      newBodyLength (if i ∈ S then S.erase i else insert i S) j = newBodyLength S j)
    (hmarginal : ∀ i : Fin N, (∀ j, oldIndex j ≠ i) → ∃ l q, cost i l false q < 78)
    (hstart : ∃ j, oldIndex j = ⟨a, by have := hScan.end_bound; omega⟩)
    (hfirstCommon : ∃ j, (oldIndex j).val = a + 1)
    (hlow : ∀ q, 140 ≤ threshold q) (hhigh : ∀ q, threshold q ≤ (n : ℚ) - 169)
    (hterminalLow : ((signedOcc mask ⟨a + t, hScan.end_bound⟩).2.1.length : ℚ) /
      (lengths ⟨a + t, hScan.end_bound⟩ : ℚ) ≤ threshold t) :
    ∃ (T : Finset (Fin K)) (first : Fin K), T.image oldIndex = mask ∧
      (oldIndex first).val = a + 1 ∧
      (∀ q, 1 ≤ q → q < t → ∃ k,
        (oldIndex k).val = a + q ∧
          (newIndex k).val = (newIndex first).val + (q - 1)) ∧
      ∀ q, 1 ≤ q → q ≤ t → ∀ k, (oldIndex k).val = a + q →
        (newIndex k).val = (newIndex first).val + (q - 1) := by
  classical
  have hmaskCommon := rank_certification_low_scan_mask_mem_common hTables hScan
    oldIndex hmarginal hstart hlow hhigh hterminalLow
  have hsubset : mask ⊆ Finset.univ.image oldIndex := by
    intro i hi
    obtain ⟨k, hk⟩ := hmaskCommon i hi
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩
  obtain ⟨T, hT⟩ := Finset.subset_univ_image_iff.mp hsubset
  have hcovered : ∀ q, 1 ≤ q → q < t → ∃ k, (oldIndex k).val = a + q := by
    intro q hq hqt
    obtain ⟨k, hk⟩ := rank_certification_scan_interior_mem_common hTables hScan oldIndex
      hmarginal q hq hqt (hlow q) (hhigh q)
    exact ⟨k, congrArg Fin.val hk⟩
  obtain ⟨first, hfirst⟩ := hfirstCommon
  have hsuccessors : ∀ i j, a + 1 ≤ (oldIndex i).val → (oldIndex j).val ≤ a + t →
      (oldIndex i).val + 1 = (oldIndex j).val →
        (newIndex i).val + 1 = (newIndex j).val := by
    intro i j hi hj hij
    let q := (oldIndex i).val - a
    have hq : 1 ≤ q := by dsimp only [q]; omega
    have hqt : q < t := by dsimp only [q]; omega
    apply rank_scan_common_continuation_preserves_successor hScan newBodyLength oldIndex newIndex
      hold hnew base hmarks hlocal T hT q hq hqt i j
    · dsimp only [q]; omega
    · dsimp only [q]; omega
  have hposition := common_ordered_interval_position_of_preserved_successors oldIndex newIndex
    hold.injective a t first hfirst hcovered hsuccessors
  refine ⟨T, first, hT, hfirst, ?_, hposition⟩
  intro q hq hqt
  obtain ⟨k, hk⟩ := hcovered q hq hqt
  exact ⟨k, hk, hposition q hq hqt.le k hk⟩

end BurnsideX.Proof
