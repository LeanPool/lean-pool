/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.EquivFin

/-! # Gluing two finite Boolean decisions along common labels -/

@[expose] public section

namespace ART

open scoped symmDiff

/-- Decisions agreeing along two injective label maps, with original bits
outside their images, give one common mask. The second source's base face
reverses precisely its recorded bits. -/
theorem exists_common_decision_mask {ι κ η : Type*}
    [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (oldIndex : η → ι) (newIndex : η → κ)
    (hold : Function.Injective oldIndex) (hnew : Function.Injective newIndex)
    (oldChoice : ι → Bool) (newChoice : κ → Bool) (base : Finset κ)
    (hbase : ∀ k ∈ base, ∃ j, newIndex j = k)
    (hagree : ∀ j, oldChoice (oldIndex j) =
      if newIndex j ∈ base then !(newChoice (newIndex j)) else newChoice (newIndex j))
    (holdOutside : ∀ i, (∀ j, oldIndex j ≠ i) → oldChoice i = false)
    (hnewOutside : ∀ k, (∀ j, newIndex j ≠ k) → newChoice k = false) :
    ∃ T : Finset η,
      Finset.univ.filter (fun i => oldChoice i = true) = T.image oldIndex ∧
      Finset.univ.filter (fun k => newChoice k = true) = base ∆ T.image newIndex := by
  classical
  let : Finite η := Finite.of_injective oldIndex hold
  let : Fintype η := Fintype.ofFinite η
  let T := Finset.univ.filter (fun j => oldChoice (oldIndex j) = true)
  have hT (j : η) : j ∈ T ↔ oldChoice (oldIndex j) = true := by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
  have hOldImage (j : η) : oldIndex j ∈ T.image oldIndex ↔ j ∈ T := by
    rw [Finset.mem_image]
    exact ⟨fun ⟨k, hk, hkj⟩ => hold hkj ▸ hk, fun hj => ⟨j, hj, rfl⟩⟩
  have hNewImage (j : η) : newIndex j ∈ T.image newIndex ↔ j ∈ T := by
    rw [Finset.mem_image]
    exact ⟨fun ⟨k, hk, hkj⟩ => hnew hkj ▸ hk, fun hj => ⟨j, hj, rfl⟩⟩
  refine ⟨T, ?_, ?_⟩
  · ext i
    by_cases hi : ∃ j, oldIndex j = i
    · obtain ⟨j, rfl⟩ := hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hOldImage, hT]
    · have hnone : ∀ j, oldIndex j ≠ i := fun j hj => hi ⟨j, hj⟩
      have hfalse := holdOutside i hnone
      have hout : i ∉ T.image oldIndex := by
        rintro h
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
        exact hnone j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfalse,
        Bool.false_eq_true, hout]
  · ext k
    by_cases hk : ∃ j, newIndex j = k
    · obtain ⟨j, rfl⟩ := hk
      rw [Finset.mem_filter, Finset.mem_symmDiff, hNewImage, hT]
      have hmatch := hagree j
      by_cases hb : newIndex j ∈ base
      · simp only [ite_eq_left hb] at hmatch
        cases ho : oldChoice (oldIndex j) <;> cases hn : newChoice (newIndex j) <;>
          simp_all only [Finset.mem_univ, Bool.not_false, Bool.not_true,
            Bool.false_eq_true, Bool.true_eq_false, not_true_eq_false, not_false_eq_true,
            and_true, and_false, or_false, iff_self]
      · simp only [ite_eq_right hb] at hmatch
        simp only [hb, false_and, false_or, not_false_eq_true, and_true,
          Finset.mem_univ, true_and, hmatch]
    · have hnone : ∀ j, newIndex j ≠ k := fun j hj => hk ⟨j, hj⟩
      have hfalse := hnewOutside k hnone
      have hout : k ∉ T.image newIndex := by
        rintro h
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
        exact hnone j hj
      have hb : k ∉ base := fun h => hk (hbase k h)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfalse,
        Bool.false_eq_true, Finset.mem_symmDiff, hb, hout, false_and, false_or]

end ART
