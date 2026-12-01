/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationCommonLabels
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationMeasureInterface
public import Mathlib.Data.Finset.Sort

/-! # Enumerating the actual eligible labels at one signed base corner -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Any corner in which the observed label is unprocessed is represented
by one actual original-side row. Missing neighbours cause no ambiguity. -/
theorem RankCertificationMeasureTablesHypotheses.exists_original_row_at_corner
    {m n N : ℕ} {lengths : Fin N → ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (h : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (T : Finset (Fin N)) (j : Fin N) (hj : j ∉ T) :
    ∃ l q : Bool, ((signedOcc T j).2.1.length : ℚ) / (lengths j : ℚ) = cost j l false q := by
  classical
  let l : Bool := if ∃ k : Fin N, k ⋖ j ∧ k ∈ T then true else false
  let q : Bool := if ∃ k : Fin N, j ⋖ k ∧ k ∈ T then true else false
  have hsub : T ⊆ Finset.univ.erase j := by
    intro k hk
    exact Finset.mem_erase.mpr ⟨fun hkj => hj (hkj ▸ hk), Finset.mem_univ k⟩
  refine ⟨l, q, h.represents j false T l q hsub ?_ ?_⟩
  · intro k hkj
    constructor
    · intro hk
      simpa [l] using (show ∃ a : Fin N, a ⋖ j ∧ a ∈ T from ⟨k, hkj, hk⟩)
    · intro hl
      have hex : ∃ a : Fin N, a ⋖ j ∧ a ∈ T := by simpa [l] using hl
      obtain ⟨a, haj, ha⟩ := hex
      have hka : k = a := hkj.unique_left haj
      simpa only [hka] using ha
  · intro k hjk
    constructor
    · intro hk
      simpa [q] using (show ∃ a : Fin N, j ⋖ a ∧ a ∈ T from ⟨k, hjk, hk⟩)
    · intro hq
      have hex : ∃ a : Fin N, j ⋖ a ∧ a ∈ T := by simpa [q] using hq
      obtain ⟨a, hja, ha⟩ := hex
      have hka : k = a := hjk.unique_right hja
      simpa only [hka] using ha

/-- Sort exactly the old labels still eligible at the actual base corner,
then identify them in the other complete enumeration. Every omitted old
label has an actual original-side measure row below seventy-eight. -/
theorem exists_rank_certification_eligible_label_enumeration
    {m n r N M : ℕ} (hn : 16 ≤ n)
    {E : Fin N → Fin N → Prop} {lengths : Fin N → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (base : Finset (Fin N))
    (hbase : ∀ i ∈ base, 78 * lengths i ≤ (signedOcc base i).2.1.length)
    {otherE : Fin M → Fin M → Prop} [DecidableRel otherE]
    {otherLengths : Fin M → ℕ} {otherCores : Fin M → List (Fin m × Bool)}
    {otherCoreRoots : Fin M → FreeGroup (Fin m)}
    {otherWords : Finset (Fin M) → FreeGroup (Fin m)}
    {otherOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {otherLeft otherRight : Finset (Fin M) → Fin M → List (Fin m × Bool)}
    {otherSideOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherSideRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    (hOther : RankCertificationFamilyHypotheses m n r M (words base) otherE otherLengths
      otherCores otherCoreRoots otherWords otherOcc otherRoots otherLeft otherRight otherSideOcc
          otherSideRoots) :
    ∃ (K : ℕ) (oldIndex : Fin K → Fin N) (newIndex : Fin K → Fin M),
      StrictMono oldIndex ∧ StrictMono newIndex ∧
      (∀ i, i ∈ Set.range oldIndex ↔ 78 * lengths i ≤ (signedOcc base i).2.1.length) ∧
      (∀ k, otherOcc ∅ (newIndex k) = signedOcc base (oldIndex k) ∧
        otherRoots ∅ (newIndex k) = signedRoots base (oldIndex k)) ∧
      (∀ k, lengths (oldIndex k) = otherLengths (newIndex k)) ∧
      (∀ i, (∀ k, oldIndex k ≠ i) → ∃ l q : Bool, cost i l false q < 78) := by
  classical
  let S := Finset.univ.filter (fun i : Fin N => 78 * lengths i ≤ (signedOcc base i).2.1.length)
  have heligible : ∀ i ∈ S,
      78 * (signedRoots base i).toWord.length ≤ (signedOcc base i).2.1.length := by
    intro i hi
    rw [(hSigned.side base i).period_length]
    exact (Finset.mem_filter.mp hi).2
  obtain ⟨f, hf, hmap, _⟩ := exists_rank_certification_common_label_map hn hSigned base S
      heligible hOther
  let e := S.orderIsoOfFin rfl
  let oldIndex : Fin S.card → Fin N := fun k => (e k).val
  let newIndex : Fin S.card → Fin M := fun k => f (e k)
  have hrange (i : Fin N) : i ∈ Set.range oldIndex ↔ 78 * lengths i ≤ (signedOcc base
      i).2.1.length := by
    constructor
    · rintro ⟨k, rfl⟩
      exact (Finset.mem_filter.mp (e k).property).2
    · intro hi
      have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      exact ⟨e.symm ⟨i, hiS⟩, congrArg Subtype.val (e.apply_symm_apply ⟨i, hiS⟩)⟩
  refine ⟨S.card, oldIndex, newIndex, (fun _ _ h => e.strictMono h), hf.comp e.strictMono,
    hrange, (fun k => ⟨(hmap (e k)).1, (hmap (e k)).2.1⟩),
    (fun k => (hmap (e k)).2.2.symm), ?_⟩
  intro i hnot
  have hsmall : (signedOcc base i).2.1.length < 78 * lengths i := by
    apply lt_of_not_ge
    intro hlarge
    obtain ⟨k, hk⟩ := (hrange i).mpr hlarge
    exact hnot k hk
  have hiBase : i ∉ base := fun hi => hsmall.not_ge (hbase i hi)
  obtain ⟨l, q, hrow⟩ := hTables.exists_original_row_at_corner base i hiBase
  refine ⟨l, q, ?_⟩
  rw [← hrow]
  apply (div_lt_iff₀ (by exact_mod_cast hTables.period_pos i : (0 : ℚ) < lengths i)).mpr
  exact_mod_cast hsmall

end BurnsideX.Proof
