/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerRunIngredients
public import LeanPool.BurnsideX.Proof.Semicanonical.PreparedSingletonEffects
public import LeanPool.BurnsideX.Proof.Semicanonical.PreparedSingletonSource
public import Mathlib.Order.Fin.Basic
public import Mathlib.Data.Fintype.Card

/-! # Stable decisions on ineligible occurrences in a prepared word -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

open scoped symmDiff

/-- Synchronize all eligible labels at a common source while leaving each
ineligible label in its actual state. An omitted old label has a marginal
row in its actual orientation. -/
theorem exists_rank_winner_frozen_ineligible_base_cube (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A B : FreeGroup (Fin m))
    (N M : ℕ)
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
    (corners : Fin N → Bool → Finset (Fin N))
    (otherLengths : Fin M → ℕ)
    (otherCores : Fin M → List (Fin m × Bool)) (otherCoreRoots : Fin M → FreeGroup (Fin m))
    (otherWords : Finset (Fin M) → FreeGroup (Fin m))
    (otherFamilyOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (otherFamilyRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m))
    (otherFamilyLeft otherFamilyRight : Finset (Fin M) → Fin M → List (Fin m × Bool))
    (otherSideOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (otherSideRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m))
    (otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m))
    (otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool))
    (otherSideCores : Fin M → Bool → List (Fin m × Bool))
    (otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m))
    (otherCost : Fin M → Bool → Bool → Bool → ℚ)
    (otherInteracts : Fin M → Fin M → Prop)
    (otherAllowedLeft otherAllowedRight : Fin M → Bool → Prop)
    (otherMinimum : Fin M → Bool → Bool × Bool)
    (otherCorners : Fin M → Bool → Finset (Fin M))
    (hData : RankWinnerComparisonDataHypotheses m n s N A lengths cores coreRoots words familyOcc
        familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners)
    (hOtherData : RankWinnerComparisonDataHypotheses m n s M B otherLengths otherCores
        otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
          otherSignedLeft otherSignedRight
      otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
          otherAllowedRight otherMinimum otherCorners)
    (base : Finset (Fin N)) (hforward : words base = B) :
    ∃ (K : ℕ) (oldIndex : Fin K → Fin N) (newIndex : Fin K → Fin M)
      (frozen : Finset (Fin N)) (S : Finset (Fin K)),
      StrictMono oldIndex ∧ StrictMono newIndex ∧
      frozen = base \ Finset.univ.image oldIndex ∧
      S.image oldIndex = base ∩ Finset.univ.image oldIndex ∧
      (∀ T : Finset (Fin K),
        words (frozen ∪ T.image oldIndex) = otherWords (S.image newIndex ∆ T.image newIndex) ∧
        ∀ k, signedOcc (frozen ∪ T.image oldIndex) (oldIndex k) =
            otherSignedOcc (S.image newIndex ∆ T.image newIndex) (newIndex k) ∧
          signedRoots (frozen ∪ T.image oldIndex) (oldIndex k) =
            otherSignedRoots (S.image newIndex ∆ T.image newIndex) (newIndex k)) ∧
      (∀ k, lengths (oldIndex k) = otherLengths (newIndex k)) ∧
      (∀ i : Fin N, i ∈ Set.range oldIndex ↔
        78 * lengths i ≤ (signedOcc base i).2.1.length) ∧
      (∀ i : Fin N, (∀ k, oldIndex k ≠ i) →
        ∃ l q, cost i l (if i ∈ base then true else false) q < 78) := by
  classical
  have hcores : ∀ t, t ≤ s - 1 → RankCoreHypotheses m n t triangles :=
    fun t ht => (hprev t ht).toRankCoreHypotheses
  let eligible := Finset.univ.filter
    (fun j : Fin N => 78 * lengths j ≤ (signedOcc base j).2.1.length)
  have heligible : ∀ j ∈ eligible,
      78 * (signedRoots base j).toWord.length ≤ (signedOcc base j).2.1.length := by
    intro j hj
    rw [(hData.signed.side base j).period_length]
    exact (Finset.mem_filter.mp hj).2
  obtain ⟨f, hf, hmap, _⟩ := exists_rank_certification_common_label_map
    ((Nat.le_add_right 16 475).trans hbound) hData.signed base eligible heligible
    (by simpa only [hforward] using hOtherData.family)
  let e := eligible.orderIsoOfFin rfl
  let oldIndex : Fin eligible.card → Fin N := fun k => (e k).val
  let newIndex : Fin eligible.card → Fin M := fun k => f (e k)
  have hold : StrictMono oldIndex := fun _ _ h => e.strictMono h
  have hnew : StrictMono newIndex := hf.comp e.strictMono
  have hrange (i : Fin N) : i ∈ Set.range oldIndex ↔
      78 * lengths i ≤ (signedOcc base i).2.1.length := by
    constructor
    · rintro ⟨k, rfl⟩
      exact (Finset.mem_filter.mp (e k).property).2
    · intro hi
      have hiE : i ∈ eligible := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      exact ⟨e.symm ⟨i, hiE⟩, congrArg Subtype.val (e.apply_symm_apply ⟨i, hiE⟩)⟩
  obtain ⟨S, hS⟩ := Finset.subset_univ_image_iff.mp
    (Finset.inter_subset_right : base ∩ Finset.univ.image oldIndex ⊆ Finset.univ.image oldIndex)
  let frozen := base \ Finset.univ.image oldIndex
  have hupper (T : Finset (Fin N)) (k : Fin N) (hk : k ∉ T) :=
    (hData.family.stage T).upper_le_n_sub_fortysix
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩)
  have hotherUpper (T : Finset (Fin M)) (k : Fin M) (hk : k ∉ T) :=
    (hOtherData.family.stage T).upper_le_n_sub_fortysix
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩)
  have hinitial (k : Fin eligible.card) :
      signedOcc base (oldIndex k) = otherSignedOcc ∅ (newIndex k) ∧
      signedRoots base (oldIndex k) = otherSignedRoots ∅ (newIndex k) := by
    have hside := (hOtherData.signed.side ∅ (newIndex k)).unprocessed (by simp)
    exact ⟨(hmap (e k)).1.symm.trans hside.1.symm, (hmap (e k)).2.1.symm.trans hside.2.symm⟩
  have hcube := rank_signed_cubes_eq_of_marked_base hData.signed hOtherData.signed
    hupper hotherUpper hm hn hbound ((Nat.zero_lt_succ 1).trans_le hs) hcores
    oldIndex newIndex hold hnew base ∅
    (hforward.trans hOtherData.family.source.symm) hinitial
  refine ⟨eligible.card, oldIndex, newIndex, frozen, S, hold, hnew, rfl, hS, ?_,
    fun k => (hmap (e k)).2.2.symm, hrange, ?_⟩
  · intro T
    have hLeft : base ∆ ((S ∆ T).image oldIndex) = frozen ∪ T.image oldIndex := by
      have hT : T.image oldIndex ⊆ Finset.univ.image oldIndex :=
        Finset.image_subset_image (Finset.subset_univ T)
      rw [Finset.image_symmDiff _ _ hold.injective, hS]
      ext j
      by_cases he : j ∈ Finset.univ.image oldIndex
      · by_cases hj : j ∈ base <;> by_cases ht : j ∈ T.image oldIndex <;>
          simp [frozen, Finset.symmDiff_def, hj, he, ht]
      · have ht : j ∉ T.image oldIndex := fun hj => he (hT hj)
        simp [frozen, Finset.symmDiff_def, he, ht]
    have hRight : (∅ : Finset (Fin M)) ∆ ((S ∆ T).image newIndex) =
        S.image newIndex ∆ T.image newIndex := by
      rw [Finset.image_symmDiff _ _ hnew.injective]
      simp [Finset.symmDiff_def]
    simpa only [hLeft, hRight] using hcube (S ∆ T)
  · intro i hnot
    have hsmall : (signedOcc base i).2.1.length < 78 * lengths i := by
      apply lt_of_not_ge
      intro hlarge
      obtain ⟨k, hk⟩ := (hrange i).mpr hlarge
      exact hnot k hk
    obtain ⟨l, q, hRow⟩ := hData.tables.exists_row_at_corner base i
    refine ⟨l, q, ?_⟩
    rw [← hRow]
    apply (div_lt_iff₀ (Nat.cast_pos.mpr (hData.tables.period_pos i))).mpr
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (Nat.cast_lt.mpr hsmall :
        ((signedOcc base i).2.1.length : ℚ) < ((78 * lengths i : ℕ) : ℚ))

end BurnsideX.Proof

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Complete comparison data on the fixed index type of the prepared source.
Keeping the index type fixed lets a source scan keep its actual positions. -/
structure RankRephasedScanSource (m n s N : ℕ) where
  /-- The source word after rephasing. -/
  source : FreeGroup (Fin m)
  /-- The period length of each label. -/
  lengths : Fin N → ℕ
  /-- The core word of each label. -/
  cores : Fin N → List (Fin m × Bool)
  /-- The period root of each core. -/
  coreRoots : Fin N → FreeGroup (Fin m)
  /-- The normalized word for each set of processed labels. -/
  words : Finset (Fin N) → FreeGroup (Fin m)
  /-- The marked occurrence and its two contexts in the underlying family. -/
  familyOcc : Finset (Fin N) → Fin N →
    List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)
  /-- The root of each marked occurrence in the underlying family. -/
  familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)
  /-- The left correction at a label in the underlying family. -/
  familyLeft : Finset (Fin N) → Fin N → List (Fin m × Bool)
  /-- The right correction at a label in the underlying family. -/
  familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool)
  /-- The occurrence data used to compare individual turn sides. -/
  sideOcc : Finset (Fin N) → Fin N →
    List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)
  /-- The period roots for the individual turn sides. -/
  sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)
  /-- The occurrence with the side determined by the label's own choice. -/
  signedOcc : Finset (Fin N) → Fin N →
    List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)
  /-- The period root of the chosen side. -/
  signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)
  /-- The left correction on the chosen side. -/
  signedLeft : Finset (Fin N) → Fin N → List (Fin m × Bool)
  /-- The right correction on the chosen side. -/
  signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)
  /-- The core word for each of the label's two own choices. -/
  sideCores : Fin N → Bool → List (Fin m × Bool)
  /-- The period root of each of the two possible cores. -/
  sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)
  /-- The measure at each combination of left, own and right choices. -/
  cost : Fin N → Bool → Bool → Bool → ℚ
  /-- Whether two labels influence each other's choices. -/
  interacts : Fin N → Fin N → Prop
  /-- The admissible left-neighbor choices for each own choice. -/
  allowedLeft : Fin N → Bool → Prop
  /-- The admissible right-neighbor choices for each own choice. -/
  allowedRight : Fin N → Bool → Prop
  /-- The selected minimizing neighbor choices for each own choice. -/
  minimum : Fin N → Bool → Bool × Bool
  /-- The masks realizing the selected measure-table corners. -/
  corners : Fin N → Bool → Finset (Fin N)
  data : RankWinnerComparisonDataHypotheses m n s N source lengths cores coreRoots words familyOcc
    familyRoots familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft
        signedRight
    sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners

end BurnsideX.Proof

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

private theorem fin_val_le_of_strictMono {N M : ℕ} (f : Fin N → Fin M) (hf : StrictMono f) :
    ∀ j, j.val ≤ (f j).val := by
  have aux : ∀ k (hk : k < N), k ≤ (f ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hprev : k < N := (Nat.lt_succ_self k).trans hk
      have hstep : f ⟨k, hprev⟩ < f ⟨k + 1, hk⟩ := hf (Nat.lt_succ_self k)
      exact (Nat.succ_le_succ (ih hprev)).trans (Nat.succ_le_of_lt hstep)
  exact fun j => aux j.val j.isLt

/-- A complete increasing reindexing of a finite ordered label list
preserves the actual natural-number positions. -/
theorem strictMono_fin_surjective_values_eq {N M : ℕ} (f : Fin N → Fin M)
    (hf : StrictMono f) (hSurj : Function.Surjective f) :
    N = M ∧ ∀ j, (f j).val = j.val := by
  classical
  let e : Fin N ≃ Fin M := Equiv.ofBijective f ⟨hf.injective, hSurj⟩
  have hg : StrictMono e.symm := by
    intro i j hij
    apply hf.lt_iff_lt.mp
    simpa only [show f (e.symm i) = i from e.apply_symm_apply i,
      show f (e.symm j) = j from e.apply_symm_apply j] using hij
  have hc := Fintype.card_congr e
  rw [Fintype.card_fin, Fintype.card_fin] at hc
  refine ⟨hc, fun j => le_antisymm ?_ (fin_val_le_of_strictMono f hf j)⟩
  have hBack : e.symm (f j) = j := e.symm_apply_apply j
  simpa only [hBack] using fin_val_le_of_strictMono e.symm hg (f j)

end BurnsideX.Proof

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

open scoped symmDiff

section

variable
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A B : FreeGroup (Fin m))
    (N M : ℕ)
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
    (corners : Fin N → Bool → Finset (Fin N))
    (otherLengths : Fin M → ℕ)
    (otherCores : Fin M → List (Fin m × Bool)) (otherCoreRoots : Fin M → FreeGroup (Fin m))
    (otherWords : Finset (Fin M) → FreeGroup (Fin m))
    (otherFamilyOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (otherFamilyRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m))
    (otherFamilyLeft otherFamilyRight : Finset (Fin M) → Fin M → List (Fin m × Bool))
    (otherSideOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (otherSideRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m))
    (otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m))
    (otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool))
    (otherSideCores : Fin M → Bool → List (Fin m × Bool))
    (otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m))
    (otherCost : Fin M → Bool → Bool → Bool → ℚ)
    (otherInteracts : Fin M → Fin M → Prop)
    (otherAllowedLeft otherAllowedRight : Fin M → Bool → Prop)
    (otherMinimum : Fin M → Bool → Bool × Bool)
    (otherCorners : Fin M → Bool → Finset (Fin M))
    (hData : RankWinnerComparisonDataHypotheses m n s N A lengths cores coreRoots words familyOcc
        familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners)
    (hOtherData : RankWinnerComparisonDataHypotheses m n s M B otherLengths otherCores
        otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
          otherSignedLeft otherSignedRight
      otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
          otherAllowedRight otherMinimum otherCorners)
    (base : Finset (Fin N)) (hforward : words base = B)
    (hSourceSmall : ¬HasLargeRankPower n s ((n : ℚ) - 123) A)
    (hSourceCost : ∀ j, cost j false false false ≤ (n : ℚ) / 2 + 92)
    (hUniqueLarge : ∀ i j, (n : ℚ) - 169 < cost i false false false →
      (n : ℚ) - 169 < cost j false false false → i = j)
    (hWinnerRows : ∀ j ∈ base, ∀ l q, 78 ≤ cost j l false q)

namespace exists_rank_winner_frozen_base_cube_with_missing_labels

include m n hm hn hbound s hs triangles hprev B N M lengths words signedOcc signedRoots cost
    otherLengths otherCores otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
    otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
    otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots otherCost otherInteracts
    otherAllowedLeft otherAllowedRight otherMinimum otherCorners hOtherData base hforward in
private theorem transport_singleton_rebase
    (K : ℕ) (f : Fin K → Fin N) (g : Fin K → Fin M) (frozen : Finset (Fin N))
    (S : Finset (Fin K))
    (hFrozen : frozen = base \ Finset.image f Finset.univ)
    (hRange : ∀ (i : Fin N), i ∈ Set.range f ↔ 78 * lengths i ≤ (signedOcc base i).2.1.length)
    (hImg : ∀ (i : Fin N), i ∈ Finset.image f Finset.univ ↔ i ∈ Set.range f)
    (hNewSmallOfRoundtrip : ∀ {P H : ℕ} {midBase : Finset (Fin P)}
      {middleOcc : Finset (Fin P) → Fin P → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool)}
      (α : Fin H → Fin P) (β : Fin H → Fin M) (T : Finset (Fin H)),
      Finset.image α T = midBase →
        ∀ (q : Fin P → Fin N),
          (∀ (i : Fin P), middleOcc midBase i = signedOcc base (q i)) →
            (∀ (j : Fin P), q j ∈ base ∧ q j ∉ frozen ↔ j ∈ midBase) →
              (∀ (k : Fin H), middleOcc midBase (α k) = otherFamilyOcc ∅ (β k)) →
                (∀ i ∉ frozen, 78 * lengths i ≤ (signedOcc base i).2.1.length → ∃ j ∈
      Set.range α, q j = i) →
                  (∀ (k : Fin H), 78 * lengths (q (α k)) ≤ (signedOcc base (q (α
      k))).2.1.length) →
                    (∀ (y : Fin M),
                        (∀ (k : Fin H), β k ≠ y) → (otherSignedOcc (Finset.image β T)
      y).2.1.length < 78 * otherLengths y) →
                      ∀ (y : Fin M),
                        (∀ (k : Fin K), g k ≠ y) → (otherSignedOcc (Finset.image g S)
      y).2.1.length < 78 * otherLengths y)
    (e : Fin N) (he : frozen = {e}) (heBase : e ∈ base) (l : Fin N) (q : Fin N) :
    let fresh : FreeGroup (Fin m) := words {e}
    ∀ (_ : ¬HasLargeRankPower n s ((↑n : ℚ) - 123) fresh),
    ∀ (P : ℕ),
    ∀ (midLengths : Fin P → ℕ),
    ∀ (midCores : Fin P → List (Fin m × Bool)),
    ∀ (midCoreRoots : Fin P → FreeGroup (Fin m)),
    ∀ (midWords : Finset (Fin P) → FreeGroup (Fin m)),
    ∀ (midOcc : Finset (Fin P) → Fin P → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin
      m × Bool)),
    ∀ (midRoots : Finset (Fin P) → Fin P → FreeGroup (Fin m)),
    ∀ (midLeft : Finset (Fin P) → Fin P → List (Fin m × Bool)),
    ∀ (midRight : Finset (Fin P) → Fin P → List (Fin m × Bool)),
    ∀ (midSideOcc : Finset (Fin P) → Fin P → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool)),
    ∀ (midSideRoots : Finset (Fin P) → Fin P → FreeGroup (Fin m)),
    ∀ (midSigned : Finset (Fin P) → Fin P → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool)),
    ∀ (midSignedRoots : Finset (Fin P) → Fin P → FreeGroup (Fin m)),
    ∀ (midSignedLeft : Finset (Fin P) → Fin P → List (Fin m × Bool)),
    ∀ (midSignedRight : Finset (Fin P) → Fin P → List (Fin m × Bool)),
    ∀ (midSideCores : Fin P → Bool → List (Fin m × Bool)),
    ∀ (midSideCoreRoots : Fin P → Bool → FreeGroup (Fin m)),
    ∀ (midCost : Fin P → Bool → Bool → Bool → ℚ),
    ∀ (midInteracts : Fin P → Fin P → Prop),
    ∀ (midAllowedLeft : Fin P → Bool → Prop),
    ∀ (midAllowedRight : Fin P → Bool → Prop),
    ∀ (midMinimum : Fin P → Bool → Bool × Bool),
    ∀ (midCorners : Fin P → Bool → Finset (Fin P)),
    ∀ (midChoice : ℕ → Bool),
    ∀ (_ : RankWinnerRunHypotheses m n s P fresh midLengths midCores midCoreRoots midWords
      midOcc midRoots midLeft midRight
      midSideOcc midSideRoots midSigned midSignedRoots midSignedLeft midSignedRight
      midSideCores midSideCoreRoots midCost
      midInteracts midAllowedLeft midAllowedRight midMinimum midCorners midChoice),
    ∀ (J : ℕ),
    ∀ (a : Fin J → Fin N),
    ∀ (b : Fin J → Fin P),
    ∀ (back : Finset (Fin P)),
    ∀ (_ : StrictMono a),
    ∀ (_ : StrictMono b),
    ∀ (U : Finset (Fin J)),
    ∀ (_ : Finset.image a U = {e}),
    ∀ (_ : Finset.image b U = back),
    ∀ (_ : ∀ (T : Finset (Fin J)),
      words (Finset.image a T) = midWords (back ∆ Finset.image b T) ∧
        ∀ (k : Fin J),
          signedOcc (Finset.image a T) (a k) = midSigned (back ∆ Finset.image b T) (b k) ∧
            signedRoots (Finset.image a T) (a k) = midSignedRoots (back ∆ Finset.image b T) (b
      k)),
    ∀ (_ : ∀ (k : Fin J), lengths (a k) = midLengths (b k)),
    ∀ (_ : ∀ (i : Fin N), (∀ (k : Fin J), a k ≠ i) → ∃ l q, cost i l false q < 78),
    ∀ (_ : ∀ (i : Fin P), (∀ (k : Fin J), b k ≠ i) → ∃ l q, midCost i l false q < 78),
    ∀ (_ : ∀ (i : Fin N), i ∈ Set.range a ↔ 78 * lengths i ≤ (signedOcc {e} i).2.1.length),
    ∀ (_ : ∀ (i : Fin P), (∀ (k : Fin J), b k ≠ i) → (midSigned back i).2.1.length < 78 *
      midLengths i),
    ∀ (_ : Function.Surjective a),
    ∀ (c : Fin J),
    ∀ (_ : a c = e),
    ∀ (lc : Fin J),
    ∀ (_ : a lc = l),
    ∀ (qc : Fin J),
    ∀ (_ : a qc = q),
    ∀ (_ : U = {c}),
    ∀ (_ : back = {b c}),
    ∀ (_ : ∀ i ∈ ({lc, qc} : Finset (Fin J)),
      ∃ V,
        i ∉ V ∧ (signedOcc (Finset.image a (insert i V)) (a c)).2.1.length ≠ (signedOcc
      (Finset.image a V) (a c)).2.1.length),
    ∀ (_ : RankCertificationSignedFamilyHypotheses m n s P (fun x y => x ⋖ y ∨ y ⋖ x)
      midLengths midWords midOcc midRoots midSigned
      midSignedRoots midSignedLeft midSignedRight midSideCores midSideCoreRoots),
    ∀ (_ : Function.Surjective b),
    (∀ (y : Fin M), (∀ (k : Fin K), g k ≠ y) → (otherSignedOcc (Finset.image g S)
      y).2.1.length < 78 * otherLengths y) ∧
      (frozen = ∅ ∨ ∃ e : Fin N, frozen = {e}) ∧
        ∃ mid : RankRephasedScanSource m n s N,
          ¬HasLargeRankPower n s ((↑n : ℚ) - 123) mid.source ∧
            (∀ (j : Fin N), lengths j = mid.lengths j) ∧
              ∀ (T : Finset (Fin N)),
                words T = mid.words (frozen ∆ T) ∧
                  ∀ (j : Fin N),
                    signedOcc T j = mid.signedOcc (frozen ∆ T) j ∧ signedRoots T j =
      mid.signedRoots (frozen ∆ T) j := by
  classical
  intro fresh hFreshSmall P midLengths midCores midCoreRoots midWords midOcc midRoots midLeft
    midRight midSideOcc midSideRoots midSigned midSignedRoots midSignedLeft midSignedRight
    midSideCores midSideCoreRoots midCost midInteracts midAllowedLeft midAllowedRight
    midMinimum midCorners midChoice midRun J a b back ha hb U hU hU' hTransport hPeriodA _ _
    hRangeA hMissingA haSurj c hc lc hlc qc hqc hUMap hBack hEffects hAdj hbSurj
  let iota : Fin P → Fin J := fun y => Classical.choose (hbSurj y)
  have hbIota (y : Fin P) : b (iota y) = y := Classical.choose_spec (hbSurj y)
  have hIotaB (i : Fin J) : iota (b i) = i := hb.injective (hbIota (b i))
  let qOld := fun y => a (iota y)
  have hBaseSub : base ⊆ Finset.univ.image a := by
    intro j _
    obtain ⟨k, rfl⟩ := haSurj j
    exact Finset.mem_image_of_mem a (Finset.mem_univ k)
  let baseIdx := Classical.choose (Finset.subset_univ_image_iff.mp hBaseSub)
  have hBaseIdx : baseIdx.image a = base :=
    Classical.choose_spec (Finset.subset_univ_image_iff.mp hBaseSub)
  have hcIdx : c ∈ baseIdx := by
    obtain ⟨c', hc', heq⟩ := Finset.mem_image.mp (hBaseIdx.symm ▸ (hc.symm ▸ heBase))
    exact ha.injective heq ▸ hc'
  let midBase : Finset (Fin P) := (baseIdx.erase c).image b
  have hMidMask : back ∆ baseIdx.image b = midBase := by
    have hMidMem : b c ∈ baseIdx.image b := Finset.mem_image_of_mem b hcIdx
    change back ∆ baseIdx.image b = (baseIdx.erase c).image b
    rw [hBack, symmDiff_of_le (Finset.singleton_subset_iff.mpr hMidMem),
      Finset.sdiff_singleton_eq_erase, Finset.image_erase hb.injective]
  have hMidWord : midWords midBase = B := by
    simpa only [hBaseIdx, hMidMask, hforward] using (hTransport baseIdx).1.symm
  have hMidOcc (y : Fin P) : midSigned midBase y = signedOcc base (qOld y) := by
    have hx := ((hTransport baseIdx).2 (iota y)).1
    rw [hBaseIdx, hMidMask, hbIota] at hx
    exact hx.symm
  have hMidLen (y : Fin P) : midLengths y = lengths (qOld y) := by
    simpa only [qOld, hbIota] using (hPeriodA (iota y)).symm
  have hMidBit (y : Fin P) : qOld y ∈ base ∧ qOld y ∉ frozen ↔ y ∈ midBase := by
    have hy : b (iota y) ∈ midBase ↔ iota y ∈ baseIdx.erase c :=
      hb.injective.mem_finset_image
    rw [hbIota] at hy
    rw [he, ← hBaseIdx, hy, Finset.mem_erase, Finset.mem_singleton, ← hc]
    simp only [qOld, ha.injective.mem_finset_image, ha.injective.eq_iff, and_comm]
  have hMidBase (i : Fin P) (hi : i ∈ midBase) : 78 * midLengths i ≤ (midSigned midBase
      i).2.1.length := by
    rw [hMidLen, hMidOcc]
    obtain ⟨hB, hNot⟩ := (hMidBit i).mpr hi
    apply (hRange _).mp
    apply (hImg _).mp
    by_contra hOut
    exact hNot (hFrozen.symm ▸ Finset.mem_sdiff.mpr ⟨hB, hOut⟩)
  obtain ⟨H, α, β, revBase, _, _, ⟨T, hT, hT'⟩, hLast, _, _, _, hLastRange, hSmall⟩ :=
    exists_rank_prepared_base_rebased_corners_with_eligible_ranges m n hm hn hbound s hs
        triangles hprev
      (hData := midRun.toRankWinnerComparisonDataHypotheses) (hOtherData := hOtherData)
      (base := midBase) (hforward := hMidWord) (hbase := hMidBase)
  have hMark (k : Fin H) : midSigned midBase (α k) = otherFamilyOcc ∅ (β k) := by
    have hMark := ((hLast T).2 k).1
    rw [hT, hT', symmDiff_self] at hMark
    exact hMark.trans ((hOtherData.signed.side ∅ (β k)).unprocessed (Finset.notMem_empty _)).1
  refine ⟨?_, Or.inr ⟨e, he⟩, ?_⟩
  · apply hNewSmallOfRoundtrip (middleOcc := midSigned) α β T hT qOld hMidOcc hMidBit
    · exact hMark
    · intro i _ hi
      obtain ⟨k, hk⟩ := haSurj i
      have hMatch : qOld (b k) = i := by simpa only [qOld, hIotaB] using hk
      refine ⟨b k, (hLastRange _).mpr ?_, hMatch⟩
      rwa [hMidLen, hMidOcc, hMatch]
    · intro k
      have h := (hLastRange _).mp ⟨k, rfl⟩
      rwa [hMidLen, hMidOcc] at h
    · simpa only [hT'] using hSmall
  · obtain ⟨hJN, haVal⟩ := strictMono_fin_surjective_values_eq a ha haSurj
    obtain ⟨hJP, hbVal⟩ := strictMono_fin_surjective_values_eq b hb hbSurj
    subst J
    subst P
    have haId : a = id := funext (fun j => Fin.ext (haVal j))
    have hbId : b = id := funext (fun j => Fin.ext (hbVal j))
    have hBackE : back = {e} := by
      simpa only [hbId, id_eq, show c = e from by simpa only [haId, id_eq] using hc] using hBack
    refine ⟨⟨fresh, midLengths, midCores, midCoreRoots, midWords, midOcc, midRoots, midLeft,
        midRight,
        midSideOcc, midSideRoots, midSigned, midSignedRoots, midSignedLeft, midSignedRight,
        midSideCores, midSideCoreRoots, midCost, midInteracts, midAllowedLeft, midAllowedRight,
        midMinimum, midCorners, midRun.toRankWinnerComparisonDataHypotheses⟩, hFreshSmall, ?_, ?_⟩
    · simpa only [haId, hbId, id_eq] using hPeriodA
    · intro T
      simpa only [haId, hbId, id_eq, Finset.image_id, hBackE, he] using hTransport T

include m n hm hn hbound s hs triangles hprev A B N M lengths cores coreRoots words familyOcc
    familyRoots familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft
    signedRight sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners
    otherLengths otherCores otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
    otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
    otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots otherCost otherInteracts
    otherAllowedLeft otherAllowedRight otherMinimum otherCorners hData hOtherData base hforward
    hSourceSmall hSourceCost hUniqueLarge hWinnerRows in
private theorem frozen_cube_of_at_most_one_exception
    (K : ℕ) (f : Fin K → Fin N) (g : Fin K → Fin M) (frozen : Finset (Fin N))
    (S : Finset (Fin K))
    (hFrozen : frozen = base \ Finset.image f Finset.univ)
    (hRange : ∀ (i : Fin N), i ∈ Set.range f ↔ 78 * lengths i ≤ (signedOcc base i).2.1.length)
    (hImg : ∀ (i : Fin N), i ∈ Finset.image f Finset.univ ↔ i ∈ Set.range f)
    (hNewSmallOfRoundtrip : ∀ {P H : ℕ} {midBase : Finset (Fin P)}
      {middleOcc : Finset (Fin P) → Fin P → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool)}
      (α : Fin H → Fin P) (β : Fin H → Fin M) (T : Finset (Fin H)),
      Finset.image α T = midBase →
        ∀ (q : Fin P → Fin N),
          (∀ (i : Fin P), middleOcc midBase i = signedOcc base (q i)) →
            (∀ (j : Fin P), q j ∈ base ∧ q j ∉ frozen ↔ j ∈ midBase) →
              (∀ (k : Fin H), middleOcc midBase (α k) = otherFamilyOcc ∅ (β k)) →
                (∀ i ∉ frozen, 78 * lengths i ≤ (signedOcc base i).2.1.length → ∃ j ∈
      Set.range α, q j = i) →
                  (∀ (k : Fin H), 78 * lengths (q (α k)) ≤ (signedOcc base (q (α
      k))).2.1.length) →
                    (∀ (y : Fin M),
                        (∀ (k : Fin H), β k ≠ y) → (otherSignedOcc (Finset.image β T)
      y).2.1.length < 78 * otherLengths y) →
                      ∀ (y : Fin M),
                        (∀ (k : Fin K), g k ≠ y) → (otherSignedOcc (Finset.image g S)
      y).2.1.length < 78 * otherLengths y)
    (hFrozenSmall : ∀ j ∈ frozen, j ∈ base ∧ (signedOcc base j).2.1.length < 78 * lengths j)
    (hFrozenEmptyOrSingleton : frozen = ∅ ∨ ∃ e, frozen = {e}) :
    (∀ (y : Fin M), (∀ (k : Fin K), g k ≠ y) → (otherSignedOcc (Finset.image g S)
      y).2.1.length < 78 * otherLengths y) ∧
      (frozen = ∅ ∨ ∃ e : Fin N, frozen = {e}) ∧
        ∃ mid : RankRephasedScanSource m n s N,
          ¬HasLargeRankPower n s ((↑n : ℚ) - 123) mid.source ∧
            (∀ (j : Fin N), lengths j = mid.lengths j) ∧
              ∀ (T : Finset (Fin N)),
                words T = mid.words (frozen ∆ T) ∧
                  ∀ (j : Fin N),
                    signedOcc T j = mid.signedOcc (frozen ∆ T) j ∧ signedRoots T j =
      mid.signedRoots (frozen ∆ T) j := by
  classical
  rcases hFrozenEmptyOrSingleton with hZero | ⟨e, he⟩
  · have hbase : ∀ i ∈ base, 78 * lengths i ≤ (signedOcc base i).2.1.length := by
      intro i hi
      by_contra hNo
      have hMem : i ∈ frozen := by
        rw [hFrozen]
        exact Finset.mem_sdiff.mpr ⟨hi, fun h => hNo ((hRange i).mp ((hImg i).mp h))⟩
      rw [hZero] at hMem
      exact Finset.notMem_empty _ hMem
    obtain ⟨H, α, β, revBase, _, _, ⟨T, hT, hT'⟩, hComparison, _, _, _, hRange', hSmall⟩ :=
      exists_rank_prepared_base_rebased_corners_with_eligible_ranges m n hm hn hbound s hs
          triangles hprev
        (hData := hData) (hOtherData := hOtherData) (base := base) (hforward := hforward)
            (hbase := hbase)
    have hStart (k : Fin H) : signedOcc base (α k) = otherFamilyOcc ∅ (β k) := by
      have hMark := ((hComparison T).2 k).1
      rw [hT, hT', symmDiff_self] at hMark
      exact hMark.trans ((hOtherData.signed.side ∅ (β k)).unprocessed (Finset.notMem_empty _)).1
    refine ⟨?_, Or.inl hZero, ?_⟩
    · apply hNewSmallOfRoundtrip (middleOcc := signedOcc) α β T hT id (fun _ => rfl)
      · intro j
        simp only [id_eq, hZero, Finset.notMem_empty, not_false_eq_true, and_true]
      · exact hStart
      · intro i _ hi
        exact ⟨i, (hRange' i).mpr hi, rfl⟩
      · exact fun k => (hRange' _).mp ⟨k, rfl⟩
      · simpa only [hT'] using hSmall
    · refine ⟨⟨A, lengths, cores, coreRoots, words, familyOcc, familyRoots, familyLeft,
        familyRight,
          sideOcc, sideRoots, signedOcc, signedRoots, signedLeft, signedRight, sideCores,
              sideCoreRoots,
          cost, interacts, allowedLeft, allowedRight, minimum, corners, hData⟩, hSourceSmall,
              fun _ => rfl, ?_⟩
      intro T
      have hEmpty : (∅ : Finset (Fin N)) ∆ T = T := by
        simp only [Finset.symmDiff_def, Finset.empty_sdiff, Finset.sdiff_empty,
            Finset.empty_union]
      rw [hZero, hEmpty]
      exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
  · have heFrozen : e ∈ frozen := he.symm ▸ Finset.mem_singleton_self e
    obtain ⟨heBase, heSmall⟩ := hFrozenSmall e heFrozen
    have heLarge := rank_ineligible_processed_original_gt hData.tables base e heBase heSmall false
        false
    have hInit (i : Fin N) : 78 * lengths i ≤ (signedOcc ∅ i).2.1.length := by
      rw [((hData.signed.side ∅ i).unprocessed (Finset.notMem_empty _)).1]
      exact (hData.family.original_bounds i).1
    have hNeighbors : ∀ i j : Fin N, (i.val + 1 = j.val ∨ j.val + 1 = i.val) ↔ i ⋖ j ∨ j ⋖ i := by
      intro i j
      simp only [Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
    have hAll := prepared_singleton_exception_all_source_labels_eligible hData.signed hData.tables
        hNeighbors
      hbound e (hSourceCost e) base heBase heSmall hInit hWinnerRows
    obtain ⟨l, hl, q, hq, hLeft, hRight, hLeftChange, hRightChange⟩ :=
      prepared_ineligible_processed_has_two_effective_neighbours hData.signed hData.tables
          hNeighbors
        hbound e (hSourceCost e) base heBase heSmall
    let fresh := words ({e} : Finset (Fin N))
    have hCores : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles := fun i hi =>
      (hprev i hi).toRankCoreHypotheses
    have hFreshSmall : ¬HasLargeRankPower n s ((n : ℚ) - 123) fresh :=
      rank_prepared_singleton_source_bounded hm hn hbound ((Nat.zero_lt_succ 1).trans_le hs)
          hCores
        hData.family hData.signed hData.tables e hUniqueLarge heLarge
    obtain ⟨P, midLengths, midCores, midCoreRoots, midWords, midOcc, midRoots,
      midLeft, midRight, midSideOcc, midSideRoots, midSigned, midSignedRoots,
      midSignedLeft, midSignedRight, midSideCores, midSideCoreRoots, midCost, midInteracts,
      midAllowedLeft, midAllowedRight, midMinimum, midCorners, midChoice, midRun⟩ :=
      exists_rank_winner_run_succ m n hm hn hbound s hs triangles hprev fresh
        (hData.family.stage {e}).canonical hFreshSmall
    obtain ⟨J, a, b, back, ha, hb, ⟨U, hU, hU'⟩, hTransport, hPeriodA, _, _, hRangeA, hMissingA⟩
        :=
      exists_rank_prepared_base_rebased_corners_with_eligible_ranges m n hm hn hbound s hs
          triangles hprev
        (hData := hData) (hOtherData := midRun.toRankWinnerComparisonDataHypotheses)
        (base := ({e} : Finset (Fin N))) (hforward := rfl) (hbase := fun j _ => hAll j)
    have haSurj : Function.Surjective a := fun j => (hRangeA j).mpr (hAll j)
    obtain ⟨c, hc⟩ := haSurj e
    obtain ⟨lc, hlc⟩ := haSurj l
    obtain ⟨qc, hqc⟩ := haSurj q
    have hUMap : U = {c} := by
      apply Finset.image_injective ha.injective
      rw [hU, Finset.image_singleton, hc]
    have hBack : back = {b c} := by rw [← hU', hUMap, Finset.image_singleton]
    have hEffects (i : Fin J) (hi : i ∈ ({lc, qc} : Finset (Fin J))) :
        ∃ V : Finset (Fin J), i ∉ V ∧
          (signedOcc ((insert i V).image a) (a c)).2.1.length ≠ (signedOcc (V.image a)
              (a c)).2.1.length := by
      have hB : base ⊆ Finset.univ.image a := by
        intro j _
        obtain ⟨k, rfl⟩ := haSurj j
        exact Finset.mem_image_of_mem a (Finset.mem_univ k)
      obtain ⟨B', hB'⟩ := Finset.subset_univ_image_iff.mp hB
      have hMem : a i ∈ base ∧
          (signedOcc (base.erase (a i)) e).2.1.length ≠ (signedOcc base e).2.1.length := by
        rcases Finset.mem_insert.mp hi with hiL | hiR
        · rw [hiL, hlc]; exact ⟨hl, hLeftChange⟩
        · rw [Finset.mem_singleton.mp hiR, hqc]; exact ⟨hq, hRightChange⟩
      have hiB : i ∈ B' := by
        obtain ⟨i', hi', heq⟩ := Finset.mem_image.mp (hB'.symm ▸ hMem.1)
        exact ha.injective heq ▸ hi'
      refine ⟨B'.erase i, Finset.notMem_erase _ _, ?_⟩
      rw [Finset.insert_erase hiB, hB', Finset.image_erase ha.injective, hB', hc]
      exact Ne.symm hMem.2
    have hAdj : RankCertificationSignedFamilyHypotheses m n s P (fun x y => x ⋖ y ∨ y ⋖ x)
        midLengths midWords midOcc midRoots midSigned midSignedRoots midSignedLeft midSignedRight
            midSideCores midSideCoreRoots := by
      convert midRun.signed using 1
      funext i j
      apply propext
      simp only [Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
    have hbSurj :=
      rank_singleton_rebase_surjective_of_two_effective_neighbours hAdj a b hb lc c qc
      (ha.lt_iff_lt.mp (by rw [hlc, hc]; exact hLeft.lt))
      (ha.lt_iff_lt.mp (by rw [hc, hqc]; exact hRight.lt))
      (fun V k => by rw [← hBack]; exact ((hTransport V).2 k).1) hEffects
      (fun j => by
        rw [((midRun.signed.side ∅ j).unprocessed (Finset.notMem_empty _)).1]
        exact (midRun.family.original_bounds j).1)
      (by rw [← hBack]; exact hMissingA)
    exact transport_singleton_rebase
      m n hm hn hbound s hs triangles hprev B N M lengths words signedOcc signedRoots cost
      otherLengths otherCores otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc
      otherSignedRoots otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots
      otherCost otherInteracts otherAllowedLeft otherAllowedRight otherMinimum otherCorners
      hOtherData base hforward K f g frozen S hFrozen hRange hImg hNewSmallOfRoundtrip e
      he heBase l q hFreshSmall P midLengths midCores midCoreRoots midWords midOcc midRoots
      midLeft midRight midSideOcc midSideRoots midSigned midSignedRoots midSignedLeft
      midSignedRight midSideCores midSideCoreRoots midCost midInteracts midAllowedLeft
      midAllowedRight midMinimum midCorners midChoice midRun J a b back ha hb U hU hU'
      hTransport hPeriodA (by assumption) (by assumption) hRangeA hMissingA haSurj c hc lc hlc
      qc hqc hUMap hBack hEffects hAdj hbSurj

end exists_rank_winner_frozen_base_cube_with_missing_labels

open exists_rank_winner_frozen_base_cube_with_missing_labels

include m n hm hn hbound s hs triangles hprev A B N M lengths cores coreRoots words familyOcc
    familyRoots familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft
    signedRight sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners
    otherLengths otherCores otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
    otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
    otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots otherCost otherInteracts
    otherAllowedLeft otherAllowedRight otherMinimum otherCorners hData hOtherData base hforward
    hSourceSmall hSourceCost hUniqueLarge hWinnerRows in
theorem exists_rank_winner_frozen_base_cube_with_missing_labels :
    ∃ (K : ℕ) (oldIndex : Fin K → Fin N) (newIndex : Fin K → Fin M)
      (frozen : Finset (Fin N)) (S : Finset (Fin K)),
      StrictMono oldIndex ∧ StrictMono newIndex ∧
      frozen = base \ Finset.univ.image oldIndex ∧
      S.image oldIndex = base ∩ Finset.univ.image oldIndex ∧
      (∀ T : Finset (Fin K),
        words (frozen ∪ T.image oldIndex) = otherWords (S.image newIndex ∆ T.image newIndex) ∧
        ∀ k, signedOcc (frozen ∪ T.image oldIndex) (oldIndex k) =
            otherSignedOcc (S.image newIndex ∆ T.image newIndex) (newIndex k) ∧
          signedRoots (frozen ∪ T.image oldIndex) (oldIndex k) =
            otherSignedRoots (S.image newIndex ∆ T.image newIndex) (newIndex k)) ∧
      (∀ k, lengths (oldIndex k) = otherLengths (newIndex k)) ∧
      (∀ i : Fin N, i ∈ Set.range oldIndex ↔
        78 * lengths i ≤ (signedOcc base i).2.1.length) ∧
      (∀ i : Fin N, (∀ k, oldIndex k ≠ i) →
        ∃ l q, cost i l (if i ∈ base then true else false) q < 78) ∧
      ((∀ y : Fin M, (∀ k, newIndex k ≠ y) →
        (otherSignedOcc (S.image newIndex) y).2.1.length < 78 * otherLengths y) ∧
      (frozen = ∅ ∨ ∃ e, frozen = {e}) ∧
      ∃ mid : RankRephasedScanSource m n s N,
        ¬HasLargeRankPower n s ((n : ℚ) - 123) mid.source ∧
        (∀ j, lengths j = mid.lengths j) ∧
        ∀ T : Finset (Fin N), words T = mid.words (frozen ∆ T) ∧
          ∀ j, signedOcc T j = mid.signedOcc (frozen ∆ T) j ∧
            signedRoots T j = mid.signedRoots (frozen ∆ T) j) := by
  classical
  obtain ⟨K, f, g, frozen, S, hf, hg, hFrozen, hS, hCube, hPeriods, hRange, hOldSmall⟩ :=
    exists_rank_winner_frozen_ineligible_base_cube m n hm hn hbound s hs triangles hprev
      (hData := hData) (hOtherData := hOtherData) (base := base) (hforward := hforward)
  refine ⟨K, f, g, frozen, S, hf, hg, hFrozen, hS, hCube, hPeriods, hRange, hOldSmall, ?_⟩
  have hImg (i : Fin N) : i ∈ Finset.univ.image f ↔ i ∈ Set.range f := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]
  have hFirstWord : frozen ∪ S.image f = base := by
    rw [hS, hFrozen]
    exact Finset.sdiff_union_inter _ _
  have hDirect (k : Fin K) :
      signedOcc base (f k) = otherFamilyOcc ∅ (g k) := by
    have h := ((hCube S).2 k).1
    rw [hFirstWord] at h
    simp only [symmDiff_self] at h
    exact h.trans ((hOtherData.signed.side ∅ (g k)).unprocessed (Finset.notMem_empty _)).1
  have hDirectBit (k : Fin K) : g k ∈ S.image g ↔ f k ∈ base := by
    constructor
    · intro hk
      obtain ⟨k', hk', heq⟩ := Finset.mem_image.mp hk
      have hMem := Finset.mem_image_of_mem f (hg.injective heq ▸ hk')
      rw [hS] at hMem
      exact (Finset.mem_inter.mp hMem).1
    · intro hk
      have hMem : f k ∈ S.image f := by
        rw [hS]
        exact Finset.mem_inter.mpr ⟨hk, Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
      obtain ⟨k', hk', heq⟩ := Finset.mem_image.mp hMem
      exact Finset.mem_image_of_mem g (hf.injective heq ▸ hk')
  have hNewSmallOfRoundtrip
      {P H : ℕ} {midBase : Finset (Fin P)}
      {middleOcc : Finset (Fin P) → Fin P →
        List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
      (α : Fin H → Fin P) (β : Fin H → Fin M) (T : Finset (Fin H))
      (hT : T.image α = midBase)
      (q : Fin P → Fin N) (hqOcc : ∀ i,
        middleOcc midBase i = signedOcc base (q i))
      (hqBit : ∀ j, q j ∈ base ∧ q j ∉ frozen ↔ j ∈ midBase)
      (hMk : ∀ k, middleOcc midBase (α k) = otherFamilyOcc ∅ (β k))
      (hWide : ∀ i : Fin N, i ∉ frozen → 78 * lengths i ≤ (signedOcc base i).2.1.length →
        ∃ j, j ∈ Set.range α ∧ q j = i)
      (hEligible : ∀ k, 78 * lengths (q (α k)) ≤ (signedOcc base (q (α k))).2.1.length)
      (hSmall : ∀ y : Fin M, (∀ k, β k ≠ y) →
        (otherSignedOcc (T.image β) y).2.1.length < 78 * otherLengths y) :
      ∀ y : Fin M, (∀ k, g k ≠ y) →
        (otherSignedOcc (S.image g) y).2.1.length < 78 * otherLengths y := by
      have hMapTo (k : Fin H) : ∃ j, f j = q (α k) ∧ g j = β k := by
        obtain ⟨j, hj⟩ := (hRange _).mpr (hEligible k)
        refine ⟨j, hj, ?_⟩
        apply hOtherData.family.ordered.injective
        exact congrArg (fun t => t.1.length)
          ((hDirect j).symm.trans ((congrArg (signedOcc base) hj).trans ((hqOcc (α k)).symm.trans
              (hMk k))))
      have hBoth : S.image g = T.image β := by
        ext y
        constructor
        · intro hy
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
          have hOld : f j ∈ base := (hDirectBit j).mp (Finset.mem_image_of_mem g hj)
          have hNot : f j ∉ frozen := by
            rw [hFrozen]
            intro h
            exact (Finset.mem_sdiff.mp h).2 (Finset.mem_image_of_mem f (Finset.mem_univ _))
          obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hWide (f j) hNot ((hRange _).mp ⟨j, rfl⟩)
          have hTk : α k ∈ T.image α := by
            rw [hT]
            exact (hqBit (α k)).mp ⟨hk ▸ hOld, fun h => hNot (hk ▸ h)⟩
          obtain ⟨k', hk', hkα⟩ := Finset.mem_image.mp hTk
          have hMk' := hMk k'
          rw [hkα, hqOcc, hk, hDirect] at hMk'
          exact Finset.mem_image.mpr ⟨k', hk',
            hOtherData.family.ordered.injective (congrArg (fun t => t.1.length) hMk'.symm)⟩
        · intro hy
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
          obtain ⟨j, hj, hj'⟩ := hMapTo k
          have hMid : α k ∈ midBase := by rw [← hT]; exact Finset.mem_image_of_mem α hk
          exact hj' ▸ (hDirectBit j).mpr (hj ▸ ((hqBit (α k)).mpr hMid).1)
      intro y hy
      rw [hBoth]
      apply hSmall y
      intro k hky
      obtain ⟨j, _, hj⟩ := hMapTo k
      exact hy j (hj.trans hky)
  have hFrozenSmall (j : Fin N) (hj : j ∈ frozen) :
      j ∈ base ∧ (signedOcc base j).2.1.length < 78 * lengths j := by
    rw [hFrozen] at hj
    obtain ⟨hIn, hOut⟩ := Finset.mem_sdiff.mp hj
    exact ⟨hIn, lt_of_not_ge (fun h => hOut ((hImg _).mpr ((hRange _).mpr h)))⟩
  have hFrozenEmptyOrSingleton : frozen = ∅ ∨ ∃ e, frozen = {e} := by
    by_cases hZero : frozen = ∅
    · exact Or.inl hZero
    · right
      have hOne : frozen.card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro i hi j hj
        obtain ⟨hiBase, hiSmall⟩ := hFrozenSmall i hi
        obtain ⟨hjBase, hjSmall⟩ := hFrozenSmall j hj
        exact hUniqueLarge i j (rank_ineligible_processed_original_gt hData.tables base i hiBase
            hiSmall false false)
          (rank_ineligible_processed_original_gt hData.tables base j hjBase hjSmall false false)
      exact Finset.card_eq_one.mp (le_antisymm hOne
        (Nat.succ_le_of_lt (Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hZero))))
  exact frozen_cube_of_at_most_one_exception
    m n hm hn hbound s hs triangles hprev A B N M lengths cores coreRoots words familyOcc
    familyRoots familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft
    signedRight sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum
    corners otherLengths otherCores otherCoreRoots otherWords otherFamilyOcc
    otherFamilyRoots otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots
    otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight otherSideCores
    otherSideCoreRoots otherCost otherInteracts otherAllowedLeft otherAllowedRight
    otherMinimum otherCorners hData hOtherData base hforward hSourceSmall hSourceCost
    hUniqueLarge hWinnerRows K f g frozen S hFrozen hRange hImg
    hNewSmallOfRoundtrip hFrozenSmall hFrozenEmptyOrSingleton

end

end BurnsideX.Proof
