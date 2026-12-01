/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.SignedSideLengthWord
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationNeighborMask

/-! # Literal rows at the last label of a common prefix -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

private theorem neighbor_mask_false_image_castLE {K N : ℕ} (hKN : K ≤ N)
    (j : Fin K) (l : Bool) :
    (Finset.univ.filter (fun i : Fin K => (i ⋖ j ∧ l = true) ∨ (j ⋖ i ∧ false = true))).image
        (Fin.castLE hKN) =
      Finset.univ.filter (fun i : Fin N =>
        (i ⋖ Fin.castLE hKN j ∧ l = true) ∨ (Fin.castLE hKN j ⋖ i ∧ false = true)) := by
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
    · cases hq
  · intro hi
    rcases (Finset.mem_filter.mp hi).2 with ⟨hij, hl⟩ | ⟨hji, hq⟩
    · have hstep := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hij)
      change i.val + 1 = j.val at hstep
      let k : Fin K := ⟨i.val, by omega⟩
      refine Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · exact Or.inl ⟨Fin.covBy_iff.mpr (Nat.covBy_iff_add_one_eq.mpr hstep), hl⟩
      · exact Fin.ext rfl
    · cases hq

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
/-- The original right bit reads only the common prefix, including its last
label. This is the existing prefix-cube row proof with no next label needed. -/
theorem rank_neighbor_rows_eq_of_signed_prefix_cube_with_original_right_bit
    (hKN : K ≤ N) (hKM : K ≤ M)
    (hCube : ∀ T : Finset (Fin K), ∀ q : Fin K,
      (signedOcc (T.image (Fin.castLE hKN)) (Fin.castLE hKN q)).2.1 =
        (otherSignedOcc (T.image (Fin.castLE hKM)) (Fin.castLE hKM q)).2.1 ∧
      signedRoots (T.image (Fin.castLE hKN)) (Fin.castLE hKN q) =
        otherSignedRoots (T.image (Fin.castLE hKM)) (Fin.castLE hKM q))
    (j : Fin K) :
    lengths (Fin.castLE hKN j) = otherLengths (Fin.castLE hKM j) ∧
      ∀ own : Bool, ∀ l : Bool,
        (signedOcc (if own then insert (Fin.castLE hKN j)
          (Finset.univ.filter (fun i : Fin N =>
            (i ⋖ Fin.castLE hKN j ∧ l = true) ∨ (Fin.castLE hKN j ⋖ i ∧ false = true)))
          else Finset.univ.filter (fun i : Fin N =>
            (i ⋖ Fin.castLE hKN j ∧ l = true) ∨ (Fin.castLE hKN j ⋖ i ∧ false = true)))
          (Fin.castLE hKN j)).2.1 =
        (otherSignedOcc (if own then insert (Fin.castLE hKM j)
          (Finset.univ.filter (fun i : Fin M =>
            (i ⋖ Fin.castLE hKM j ∧ l = true) ∨ (Fin.castLE hKM j ⋖ i ∧ false = true)))
          else Finset.univ.filter (fun i : Fin M =>
            (i ⋖ Fin.castLE hKM j ∧ l = true) ∨ (Fin.castLE hKM j ⋖ i ∧ false = true)))
          (Fin.castLE hKM j)).2.1 ∧
        otherCost (Fin.castLE hKM j) l own false = cost (Fin.castLE hKN j) l own false := by
  classical
  have hRoot := (hCube ∅ j).2
  simp only [Finset.image_empty] at hRoot
  have hLength : lengths (Fin.castLE hKN j) = otherLengths (Fin.castLE hKM j) := by
    rw [← (hSigned.side ∅ (Fin.castLE hKN j)).period_length,
      ← (hOtherSigned.side ∅ (Fin.castLE hKM j)).period_length, hRoot]
  refine ⟨hLength, ?_⟩
  intro own l
  let T := Finset.univ.filter (fun i : Fin K => (i ⋖ j ∧ l = true) ∨ (j ⋖ i ∧ false = true))
  have hOld := neighbor_mask_false_image_castLE hKN j l
  have hNew := neighbor_mask_false_image_castLE hKM j l
  have hBody := (hCube (if own then insert j T else T) j).1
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
  rw [← rank_certification_measure_at_neighbor_mask hOtherTables (Fin.castLE hKM j) own (l, false),
    ← rank_certification_measure_at_neighbor_mask hTables (Fin.castLE hKN j) own (l, false),
    hBody, hLength]

include hSigned hTables in
/-- A flat right measure axis has the same literal side words. The actual
right-neighbour face preserves the left cap, so the existing fixed-core word
lemma applies; no scalar equality is treated as word equality on its own. -/
theorem rank_signed_right_rows_eq_of_flat_measures
    (hn : 16 ≤ n) (hr : 0 < r) (j : Fin N)
    (hFlat : ∀ l own q, cost j l own q = cost j l own false)
    (l own q : Bool) :
    (signedOcc (if own then insert j (Finset.univ.filter (fun i : Fin N =>
        (i ⋖ j ∧ l = true) ∨ (j ⋖ i ∧ q = true)))
      else Finset.univ.filter (fun i : Fin N =>
        (i ⋖ j ∧ l = true) ∨ (j ⋖ i ∧ q = true))) j).2.1 =
    (signedOcc (if own then insert j (Finset.univ.filter (fun i : Fin N =>
        (i ⋖ j ∧ l = true) ∨ (j ⋖ i ∧ false = true)))
      else Finset.univ.filter (fun i : Fin N =>
        (i ⋖ j ∧ l = true) ∨ (j ⋖ i ∧ false = true))) j).2.1 := by
  classical
  cases q with
  | false => rfl
  | true =>
    let mask := fun q : Bool => Finset.univ.filter (fun i : Fin N =>
      (i ⋖ j ∧ l = true) ∨ (j ⋖ i ∧ q = true))
    let row := fun q : Bool => if own then insert j (mask q) else mask q
    change (signedOcc (row true) j).2.1 = (signedOcc (row false) j).2.1
    by_cases hNext : ∃ i : Fin N, j ⋖ i
    · obtain ⟨i, hji⟩ := hNext
      have hiNot : i ∉ mask false := by
        intro hi
        rcases (Finset.mem_filter.mp hi).2 with ⟨hij, _⟩ | ⟨_, hfalse⟩
        · exact lt_asymm hij.lt hji.lt
        · cases hfalse
      have hMasks : mask true = insert i (mask false) := by
        ext k
        simp only [mask, Finset.mem_filter, Finset.mem_univ, true_and,
          Bool.false_eq_true, and_false, or_false, and_true, Finset.mem_insert]
        constructor
        · rintro (hLeft | hRight)
          · exact Or.inr hLeft
          · exact Or.inl (hRight.unique_right hji)
        · rintro (rfl | hLeft)
          · exact Or.inr hji
          · exact Or.inl hLeft
      have hRows : row true = insert i (row false) := by
        dsimp only [row]
        rw [hMasks]
        cases own <;> simp only [Bool.false_eq_true, ite_false, ite_true, Finset.insert_comm j i]
      have hiNotRow : i ∉ row false := by
        dsimp only [row]
        cases own <;> simp only [Bool.false_eq_true, ite_false, ite_true,
          Finset.mem_insert, ne_of_gt hji.lt, false_or, hiNot, not_false_eq_true]
      have hLeft : signedLeft (row true) j = signedLeft (row false) j := by
        rw [hRows]
        exact ((hSigned.face (row false) i hiNotRow j (ne_of_lt hji.lt)).before_context hji.lt).2
      have hOwn : j ∈ row true ↔ j ∈ row false := by
        rw [hRows]
        simp only [Finset.mem_insert, ne_of_lt hji.lt, false_or]
      have hRatio : ((signedOcc (row true) j).2.1.length : ℚ) / (lengths j : ℚ) =
          ((signedOcc (row false) j).2.1.length : ℚ) / (lengths j : ℚ) := by
        exact (rank_certification_measure_at_neighbor_mask hTables j own (l, true)).trans
          ((hFlat l own true).trans
            (rank_certification_measure_at_neighbor_mask hTables j own (l, false)).symm)
      have hDen : (lengths j : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.ne_of_gt (hTables.period_pos j))
      have hLength : (signedOcc (row true) j).2.1.length =
          (signedOcc (row false) j).2.1.length := Nat.cast_injective ((div_left_inj₀ hDen).mp
              hRatio)
      exact (rank_signed_side_words_eq_of_left_cap_and_length hn hr hSigned
        (row true) (row false) j hOwn hLeft hLength).1
    · have hMasks : mask true = mask false := by
        ext i
        simp only [mask, Finset.mem_filter, Finset.mem_univ, true_and,
          Bool.false_eq_true, and_false, or_false, and_true]
        constructor
        · rintro (hLeft | hRight)
          · exact hLeft
          · exact False.elim (hNext ⟨i, hRight⟩)
        · exact Or.inl
      dsimp only [row]
      rw [hMasks]

end PrefixRows

end BurnsideX.Proof
