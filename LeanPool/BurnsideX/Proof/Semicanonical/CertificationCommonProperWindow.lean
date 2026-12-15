/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationCommonScanWindow

/-! # Common proper scan labels when a processed terminal is omitted -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

open scoped symmDiff

/-- Erasing one different label commutes with a signed toggle. -/
theorem erase_signed_toggle_of_ne {α : Type*} [DecidableEq α]
    (S : Finset α) (i j : α) (hne : i ≠ j) :
    (if i ∈ S then S.erase i else insert i S).erase j =
      if i ∈ S.erase j then (S.erase j).erase i else insert i (S.erase j) := by
  ext x
  by_cases hi : i ∈ S <;> by_cases hxi : x = i <;> by_cases hxj : x = j <;>
    simp [hi, hxi, hxj, hne, hne.symm]

/-- Every actual scan has a common proper interval. Only a noncommon
terminal is erased from its actual mask; all earlier chosen common bits are
retained. This includes high terminals and supplies actual target positions. -/
theorem exists_rank_scan_common_proper_window {m n r N M K : ℕ}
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
    (hlocalOld : ∀ S i j, i ≠ j → ¬(i.val + 1 = j.val ∨ j.val + 1 = i.val) →
      (signedOcc (if i ∈ S then S.erase i else insert i S) j).2.1.length =
        (signedOcc S j).2.1.length)
    (hlocalNew : ∀ S i j, i ≠ j → ¬(i.val + 1 = j.val ∨ j.val + 1 = i.val) →
      newBodyLength (if i ∈ S then S.erase i else insert i S) j = newBodyLength S j)
    (hmarginal : ∀ i : Fin N, (∀ j, oldIndex j ≠ i) → ∃ l q, cost i l false q < 78)
    (hstart : ∃ j, oldIndex j = ⟨a, by have := hScan.end_bound; omega⟩)
    (hfirstCommon : ∃ j, (oldIndex j).val = a + 1)
    (hlow : ∀ q, 140 ≤ threshold q) (hhigh : ∀ q, threshold q ≤ (n : ℚ) - 169) :
    ∃ (T : Finset (Fin K)) (first : Fin K) (L : ℕ),
      1 ≤ L ∧ (L = t ∨ L + 1 = t) ∧
      (oldIndex first).val = a + 1 ∧
      ((L = t ∧ T.image oldIndex = mask) ∨
        (L + 1 = t ∧ T.image oldIndex = mask.erase ⟨a + t, hScan.end_bound⟩ ∧
          ∀ k, (oldIndex k).val ≠ a + t)) ∧
      (∀ q, q ≤ L → ∀ k, (oldIndex k).val = a + q →
        (k ∈ T ↔ g (a + q) = true)) ∧
      (∀ q, 1 ≤ q → q ≤ L → ∃ k,
        (oldIndex k).val = a + q ∧
          (newIndex k).val = (newIndex first).val + (q - 1)) := by
  classical
  let terminal : Fin N := ⟨a + t, hScan.end_bound⟩
  let present : Prop := ∃ k, oldIndex k = terminal
  let clear := fun S : Finset (Fin N) => if present then S else S.erase terminal
  let L := if present then t else t - 1
  have htpos := hScan.end_pos
  have hmissingTwo (hp : ¬present) : 2 ≤ t := by
    by_contra hnot
    have htone : t = 1 := by omega
    obtain ⟨k, hk⟩ := hfirstCommon
    exact hp ⟨k, Fin.ext (by simpa only [terminal, htone] using hk)⟩
  have hLpos : 1 ≤ L := by
    by_cases hp : present
    · simpa only [L, ite_eq_left hp] using htpos
    · have := hmissingTwo hp
      simp only [L, ite_eq_right hp]
      omega
  have hLt : L ≤ t := by dsimp only [L]; split_ifs <;> omega
  have hmaskCommon : ∀ i ∈ clear mask, ∃ k, oldIndex k = i := by
    intro i hi
    have hiMask : i ∈ mask := by
      by_cases hp : present
      · simpa only [clear, ite_eq_left hp] using hi
      · exact (Finset.mem_erase.mp (by simpa only [clear, ite_eq_right hp] using hi)).2
    have hbit : g i.val = true := by rw [hScan.mask_eq] at hiMask; exact (Finset.mem_filter.mp
        hiMask).2
    have hbefore : a ≤ i.val := by
      by_contra hnot
      have hf := hScan.before i.val (by omega)
      rw [hbit] at hf
      contradiction
    have hafter : i.val ≤ a + t := by
      by_contra hnot
      have hf := hScan.after i.val (by omega)
      rw [hbit] at hf
      contradiction
    by_cases hz : i.val = a
    · obtain ⟨k, hk⟩ := hstart
      exact ⟨k, hk.trans (Fin.ext hz.symm)⟩
    by_cases he : i.val = a + t
    · by_cases hp : present
      · obtain ⟨k, hk⟩ := hp
        exact ⟨k, hk.trans (Fin.ext he.symm)⟩
      · have hiNe := (Finset.mem_erase.mp (by simpa only [clear, ite_eq_right hp] using hi)).1
        exact False.elim (hiNe (Fin.ext he))
    · obtain ⟨k, hk⟩ := rank_certification_scan_interior_mem_common hTables hScan oldIndex
        hmarginal (i.val - a) (by omega) (by omega) (hlow _) (hhigh _)
      exact ⟨k, hk.trans (Fin.ext (by change a + (i.val - a) = i.val; omega))⟩
  obtain ⟨T, hT⟩ := Finset.subset_univ_image_iff.mp (show clear mask ⊆ Finset.univ.image oldIndex by
    intro i hi
    obtain ⟨k, hk⟩ := hmaskCommon i hi
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
  obtain ⟨first, hfirst⟩ := hfirstCommon
  have hcovered (q : ℕ) (hq : 1 ≤ q) (hqL : q ≤ L) : ∃ k, (oldIndex k).val = a + q := by
    by_cases hqt : q < t
    · obtain ⟨k, hk⟩ := rank_certification_scan_interior_mem_common hTables hScan oldIndex
        hmarginal q hq hqt (hlow _) (hhigh _)
      exact ⟨k, congrArg Fin.val hk⟩
    · have heq : q = t := by omega
      have hp : present := by
        by_contra hp
        have := hmissingTwo hp
        simp only [L, ite_eq_right hp] at hqL
        omega
      obtain ⟨k, hk⟩ := hp
      exact ⟨k, by simpa only [terminal, heq] using congrArg Fin.val hk⟩
  have hclearBody (S : Finset (Fin N)) (i : Fin N)
      (hfar : ¬present → i.val + 1 < a + t) :
      (signedOcc (clear S) i).2.1.length = (signedOcc S i).2.1.length := by
    by_cases hp : present
    · simp only [clear, ite_eq_left hp]
    · by_cases ht : terminal ∈ S
      · have hf := hfar hp
        have heq := hlocalOld S terminal i (by
          intro h
          have := congrArg Fin.val h
          dsimp only [terminal] at this
          omega)
          (by dsimp only [terminal]; omega)
        simpa only [clear, ite_eq_right hp, ite_eq_left ht] using heq
      · simp only [clear, ite_eq_right hp, Finset.erase_eq_of_notMem ht]
  have hclearToggle (k : Fin K) :
      (if oldIndex k ∈ clear mask then (clear mask).erase (oldIndex k) else insert (oldIndex k)
          (clear mask)) =
        clear (if oldIndex k ∈ mask then mask.erase (oldIndex k) else insert (oldIndex k)
            mask) := by
    by_cases hp : present
    · simp only [clear, ite_eq_left hp]
    · have hne : oldIndex k ≠ terminal := fun heq => hp ⟨k, heq⟩
      simpa only [clear, ite_eq_right hp] using (erase_signed_toggle_of_ne mask (oldIndex k)
          terminal hne).symm
  have hsuccessors : ∀ i j, a + 1 ≤ (oldIndex i).val → (oldIndex j).val ≤ a + L →
      (oldIndex i).val + 1 = (oldIndex j).val →
        (newIndex i).val + 1 = (newIndex j).val := by
    intro i j hi hj hij
    have hlt : i < j := hold.lt_iff_lt.mp (show oldIndex i < oldIndex j by
      change (oldIndex i).val < (oldIndex j).val
      omega)
    let q := (oldIndex i).val - a
    have hq : 1 ≤ q := by dsimp only [q]; omega
    have hqL : q < L := by dsimp only [q]; omega
    have hcross := hScan.rows q hq (lt_of_lt_of_le hqL hLt)
    dsimp only at hcross
    have hiFin : oldIndex i = ⟨a + q, by have := hScan.end_bound; omega⟩ := Fin.ext (by
      dsimp only [q]
      omega)
    have hjFin : oldIndex j = ⟨a + q + 1, by have := hScan.end_bound; omega⟩ := Fin.ext (by
      dsimp only [q]
      omega)
    have hfar : ¬present → (oldIndex i).val + 1 < a + t := by
      intro hp
      simp only [L, ite_eq_right hp] at hqL
      dsimp only [q] at hqL
      omega
    have hchange : (signedOcc ((if j ∈ T then T.erase j else insert j T).image oldIndex) (oldIndex
        i)).2.1.length ≠
        (signedOcc (T.image oldIndex) (oldIndex i)).2.1.length := by
      rw [image_signed_toggle oldIndex hold.injective, hT, hclearToggle,
        hclearBody _ _ hfar, hclearBody _ _ hfar, hiFin, hjFin]
      intro heq
      rw [heq] at hcross
      exact (not_lt_of_ge hcross.1) hcross.2
    have hadj := neighbour_of_common_cube_body_toggle_change
      (fun S k => (signedOcc S k).2.1.length) newBodyLength oldIndex newIndex hnew.injective
      base hmarks hlocalNew T j i (ne_of_gt hlt) hchange
    have hltNew := hnew hlt
    change (newIndex i).val < (newIndex j).val at hltNew
    omega
  have hposition := common_ordered_interval_position_of_preserved_successors oldIndex newIndex
    hold.injective a L first hfirst (fun q hq hqL => hcovered q hq hqL.le) hsuccessors
  refine ⟨T, first, L, hLpos, ?_, hfirst, ?_, ?_, ?_⟩
  · by_cases hp : present
    · exact Or.inl (by simp only [L, ite_eq_left hp])
    · exact Or.inr (by have := hmissingTwo hp; simp only [L, ite_eq_right hp]; omega)
  · by_cases hp : present
    · exact Or.inl ⟨by simp only [L, ite_eq_left hp],
        by simpa only [clear, ite_eq_left hp] using hT⟩
    · refine Or.inr ⟨by have := hmissingTwo hp; simp only [L, ite_eq_right hp]; omega,
        by simpa only [clear, ite_eq_right hp] using hT, ?_⟩
      intro k hk
      exact hp ⟨k, Fin.ext hk⟩
  · intro q hq k hk
    have hmem : oldIndex k ∈ clear mask ↔ oldIndex k ∈ mask := by
      by_cases hp : present
      · simp only [clear, ite_eq_left hp]
      · have hne : oldIndex k ≠ terminal := fun heq => hp ⟨k, heq⟩
        simp only [clear, ite_eq_right hp]
        exact ⟨fun h => (Finset.mem_erase.mp h).2,
          fun h => Finset.mem_erase.mpr ⟨hne, h⟩⟩
    rw [← hold.injective.mem_finset_image, hT, hmem, hScan.mask_eq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hk]
  · intro q hq hqL
    obtain ⟨k, hk⟩ := hcovered q hq hqL
    exact ⟨k, hk, hposition q hq hqL k hk⟩

/-- The actual terminal test preserves its low/high status under every
later toggle. A nonadjacent toggle preserves the literal measured body. -/
theorem rank_certification_terminal_right_toggle_status_iff {m n r N : ℕ}
    {lengths : Fin N → ℕ} {words : Finset (Fin N) → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {a t : ℕ} {ha : a + 1 < N} {b : Bool} {threshold : ℕ → ℚ}
    {g : ℕ → Bool} {mask : Finset (Fin N)} {W : FreeGroup (Fin m)}
    (hScan : RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
      a t ha b threshold g mask W)
    (hlocal : ∀ S i j, i ≠ j → ¬(i.val + 1 = j.val ∨ j.val + 1 = i.val) →
      (signedOcc (if i ∈ S then S.erase i else insert i S) j).2.1.length =
        (signedOcc S j).2.1.length)
    (j : Fin N) (hj : j.val = a + t) (i : Fin N) (hji : j < i) :
    (((signedOcc mask j).2.1.length : ℚ) / (lengths j : ℚ) ≤ threshold t ↔
      ((signedOcc (if i ∈ mask then mask.erase i else insert i mask) j).2.1.length : ℚ) /
        (lengths j : ℚ) ≤ threshold t) := by
  have hjiVal : j.val < i.val := hji
  by_cases hnext : i.val = j.val + 1
  · have hnextBound : a + t + 1 < N := by have := i.isLt; omega
    have hterminal := hScan.terminal hnextBound
    dsimp only at hterminal
    have hterminalIndex : (⟨a + t, hScan.end_bound⟩ : Fin N) = j := Fin.ext hj.symm
    have hnextIndex : (⟨a + t + 1, hnextBound⟩ : Fin N) = i := Fin.ext (by
      change a + t + 1 = i.val
      omega)
    simpa only [hterminalIndex, hnextIndex] using hterminal
  · rw [hlocal mask i j (ne_of_gt hji) (by
      rintro (hback | hforward)
      · omega
      · exact hnext hforward.symm)]

end BurnsideX.Proof
