/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187SectorFilling

/-! Every exact pair of populations' occupation fillings has a native labeled representative. -/

@[expose] public section

noncomputable section

namespace C187.PassB

variable {N M : ℕ}

theorem exists_distinctOccupation_of_fillings
    {s t : Finset C187.Occupation.Orbital} (hs : s.card = N) (ht : t.card = M) :
    ∃ a : Fin (N + M) → C187.Occupation.Orbital,
      Function.Injective (firstOccupation a) ∧ Function.Injective (secondOccupation a) ∧
      firstFilling a = s ∧ secondFilling a = t := by
  let e := (Finset.equivFinOfCardEq hs).symm
  let g := (Finset.equivFinOfCardEq ht).symm
  let a : Fin (N + M) → C187.Occupation.Orbital :=
    Fin.addCases (fun i ↦ (e i).val) (fun j ↦ (g j).val)
  have h₁ (i : Fin N) : firstOccupation a i = (e i).val := by simp [a, firstOccupation]
  have h₂ (j : Fin M) : secondOccupation a j = (g j).val := by simp [a, secondOccupation]
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    apply e.injective
    apply Subtype.ext
    simpa only [h₁] using hij
  · intro i j hij
    apply g.injective
    apply Subtype.ext
    simpa only [h₂] using hij
  · ext z
    simp only [firstFilling, Finset.mem_image, Finset.mem_univ, true_and, h₁]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).property, fun hz ↦
      ⟨e.symm ⟨z, hz⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩⟩
  · ext z
    simp only [secondFilling, Finset.mem_image, Finset.mem_univ, true_and, h₂]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (g j).property, fun hz ↦
      ⟨g.symm ⟨z, hz⟩, congrArg Subtype.val (g.apply_symm_apply _)⟩⟩

/-- The checked minimum promotion is realized among the exact labeled occupation tensors. -/
theorem exists_labeledOccupation_gap (ωx ωy : ℝ) (hN : 2 ≤ N) (hM : 2 ≤ M) :
    ∃ a : Fin (N + M) → C187.Occupation.Orbital,
      Function.Injective (firstOccupation a) ∧ Function.Injective (secondOccupation a) ∧
      (firstFilling a ≠ C187.Occupation.groundFilling N ∨
        secondFilling a ≠ C187.Occupation.groundFilling M) ∧
      labeledOccupationEnergy ωx ωy a =
        C187.Occupation.sectorFillingEnergy ωx ωy (C187.Occupation.groundFilling N)
          (C187.Occupation.groundFilling M) + C187.Occupation.fillingGap ωx ωy (max N M) := by
  obtain ⟨s, t, hs, ht, hne, hgap⟩ :=
    C187.Occupation.sector_filling_gap_attained ωx ωy hN hM
  obtain ⟨a, ha₁, ha₂, hsa, hta⟩ := exists_distinctOccupation_of_fillings hs ht
  refine ⟨a, ha₁, ha₂, ?_, ?_⟩
  · simpa only [hsa, hta] using hne
  · rw [labeledOccupationEnergy_eq_fillingEnergy ωx ωy ha₁ ha₂, hsa, hta, hgap]


end C187.PassB
