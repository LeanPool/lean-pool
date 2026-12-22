/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Flags.Defs

/-! # Rank and threshold characterizations of top sets -/

@[expose] public section

namespace Halving.Flags

open Finset

variable {N : ℕ}

variable {x y : Fin N → ℝ} {k : ℕ} {s : ℝ}

open Classical in
theorem mem_topSet {i : Fin N} :
    i ∈ topSet x y k s ↔ (univ.filter fun j => vl x y i s < vl x y j s).card < k := by
  unfold topSet; simp

theorem topSet_of_le {i j : Fin N} (hi : i ∈ topSet x y k s) (h : vl x y i s ≤ vl x y j s) :
    j ∈ topSet x y k s := by
  classical
  rw [mem_topSet] at hi ⊢
  refine lt_of_le_of_lt (card_le_card ?_) hi
  intro r hr
  simp only [mem_filter, mem_univ, true_and] at hr ⊢
  exact lt_of_le_of_lt h hr

theorem lt_of_not_top {i j : Fin N} (hi : i ∉ topSet x y k s) (hj : j ∈ topSet x y k s) :
    vl x y i s < vl x y j s := by
  by_contra h
  exact hi (topSet_of_le hj (not_lt.mp h))

theorem card_topSet (hs : GenAt x y s) (hk : k ≤ N) : (topSet x y k s).card = k := by
  classical
  set rk : Fin N → ℕ := fun i => (univ.filter fun j => vl x y i s < vl x y j s).card with hrk
  have hlt : ∀ i, rk i < N := by
    intro i
    have : (univ.filter fun j => vl x y i s < vl x y j s) ⊂ univ :=
      filter_ssubset.2 ⟨i, mem_univ _, lt_irrefl _⟩
    have := card_lt_card this
    simpa using this
  have hanti : ∀ i j, vl x y i s < vl x y j s → rk j < rk i := by
    intro i j hij
    apply card_lt_card
    rw [ssubset_iff_of_subset]
    · exact ⟨j, by simp [hij], by simp⟩
    · intro r hr
      simp only [mem_filter, mem_univ, true_and] at hr ⊢
      exact hij.trans hr
  have hinj : Function.Injective rk := by
    intro i j hij
    by_contra hne
    have hv : vl x y i s ≠ vl x y j s := fun h => hne (hs h)
    rcases lt_or_gt_of_ne hv with h | h
    · exact (hanti i j h).ne hij.symm
    · exact (hanti j i h).ne hij
  have himg : univ.image rk = range N := by
    apply eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨i, _, rfl⟩ := mem_image.mp hr
      exact mem_range.mpr (hlt i)
    · rw [card_image_of_injective _ hinj]; simp
  have htop : topSet x y k s = univ.filter (fun i => rk i < k) := by
    ext i; rw [mem_topSet]; simp [hrk]
  rw [htop]
  have : (univ.filter (fun i => rk i < k)).image rk = range k := by
    ext r
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hr
      have : r ∈ univ.image rk := by rw [himg]; exact mem_range.mpr (by omega)
      obtain ⟨i, _, hi⟩ := mem_image.mp this
      exact ⟨i, hi ▸ hr, hi⟩
  rw [← card_image_of_injective _ hinj, this, card_range]

theorem exists_sep_top (k : ℕ) (s : ℝ) :
    ∃ θ : ℝ, ∀ i, (i ∈ topSet x y k s ↔ θ < vl x y i s) ∧ vl x y i s ≠ θ := by
  classical
  set A := topSet x y k s
  set B := univ \ A
  set VA := A.image (fun i => vl x y i s)
  set VB := B.image (fun i => vl x y i s)
  by_cases hA : A.Nonempty <;> by_cases hB : B.Nonempty
  · have hVA : VA.Nonempty := hA.image _
    have hVB : VB.Nonempty := hB.image _
    set a := VA.min' hVA with ha
    set b := VB.max' hVB with hb
    have hba : b < a := by
      obtain ⟨j, hj, hjb⟩ := Finset.mem_image.mp (VB.max'_mem hVB)
      obtain ⟨i, hi, hia⟩ := Finset.mem_image.mp (VA.min'_mem hVA)
      rw [ha, hb, ← hjb, ← hia]
      exact lt_of_not_top (Finset.mem_sdiff.mp hj).2 hi
    refine ⟨(a + b) / 2, fun i => ?_⟩
    by_cases hi : i ∈ A
    · have : a ≤ vl x y i s := VA.min'_le _ (Finset.mem_image_of_mem _ hi)
      exact ⟨iff_of_true hi (by linarith), by linarith⟩
    · have hiB : i ∈ B := Finset.mem_sdiff.mpr ⟨mem_univ _, hi⟩
      have : vl x y i s ≤ b := VB.le_max' _ (Finset.mem_image_of_mem _ hiB)
      exact ⟨iff_of_false hi (by linarith), by linarith⟩
  · have hVA : VA.Nonempty := hA.image _
    refine ⟨VA.min' hVA - 1, fun i => ?_⟩
    have hi : i ∈ A := by
      by_contra hi; exact hB ⟨i, Finset.mem_sdiff.mpr ⟨mem_univ _, hi⟩⟩
    have : VA.min' hVA ≤ vl x y i s := VA.min'_le _ (Finset.mem_image_of_mem _ hi)
    exact ⟨iff_of_true hi (by linarith), by linarith⟩
  · have hVB : VB.Nonempty := hB.image _
    refine ⟨VB.max' hVB + 1, fun i => ?_⟩
    have hi : i ∉ A := fun hi => hA ⟨i, hi⟩
    have hiB : i ∈ B := Finset.mem_sdiff.mpr ⟨mem_univ _, hi⟩
    have : vl x y i s ≤ VB.max' hVB := VB.le_max' _ (Finset.mem_image_of_mem _ hiB)
    exact ⟨iff_of_false hi (by linarith), by linarith⟩
  · refine ⟨0, fun i => ?_⟩
    exfalso
    exact hB ⟨i, Finset.mem_sdiff.mpr ⟨mem_univ _, fun h => hA ⟨_, h⟩⟩⟩

theorem topSet_eq_of_card {θ : ℝ} (hno : ∀ i, vl x y i s ≠ θ)
    (hcard : (univ.filter fun i => θ < vl x y i s).card = k) :
    topSet x y k s = univ.filter fun i => θ < vl x y i s := by
  classical
  ext i
  rw [mem_topSet, mem_filter]
  simp only [mem_univ, true_and]
  constructor
  · intro h
    by_contra hi
    have hlt : vl x y i s < θ := lt_of_le_of_ne (not_lt.mp hi) (hno i)
    have hsub : (univ.filter fun i => θ < vl x y i s) ⊆ univ.filter fun j => vl x y i s < vl x y
        j s := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      linarith
    have := card_le_card hsub
    omega
  · intro hi
    have hsub : (univ.filter fun j => vl x y i s < vl x y j s) ⊆
        (univ.filter fun i => θ < vl x y i s).erase i := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and, mem_erase] at hj ⊢
      exact ⟨fun e => by rw [e] at hj; exact lt_irrefl _ hj, by linarith⟩
    have h1 := card_le_card hsub
    have h2 := card_erase_of_mem (s := univ.filter fun i => θ < vl x y i s)
      (a := i) (by simp [hi])
    have h3 : 0 < (univ.filter fun i => θ < vl x y i s).card := card_pos.mpr ⟨i, by simp [hi]⟩
    omega

end Halving.Flags
