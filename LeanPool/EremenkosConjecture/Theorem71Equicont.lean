/-
Copyright (c) 2026 Lasse Rempe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lasse Rempe
-/
module

public import LeanPool.EremenkosConjecture.RayEquicontinuity
public import LeanPool.EremenkosConjecture.RayCounterexample
public import LeanPool.EremenkosConjecture.ComplexDynamics.EquicontinuousConjugacy

/-! # Theorem71Equicont -/

@[expose] public section

open Set Function ComplexDynamics
open scoped Topology Uniformity

namespace EremenkosConjecture

theorem mapsTo_equicontFatouSet_conjugate (H : ℂ ≃ₜ ℂ) (f : ℂ → ℂ) :
    MapsTo H (equicontFatouSet f) (equicontFatouSet (conjugate H f)) := by
  rintro z ⟨U, hU, hz, he⟩
  exact ⟨H '' U, H.isOpenMap _ hU, mem_image_of_mem H hz,
    equicontinuousOn_conjugate H f hU he⟩

theorem mem_equicontFatouSet_conjugate_iff (H : ℂ ≃ₜ ℂ) (f : ℂ → ℂ) (z : ℂ) :
    H z ∈ equicontFatouSet (conjugate H f) ↔ z ∈ equicontFatouSet f := by
  constructor
  · intro hz
    simpa only [conjugate_symm, H.symm_apply_apply] using
      mapsTo_equicontFatouSet_conjugate H.symm (conjugate H f) hz
  · exact fun hz => mapsTo_equicontFatouSet_conjugate H f hz

theorem mem_equicontJuliaSet_conjugate_iff (H : ℂ ≃ₜ ℂ) (f : ℂ → ℂ) (z : ℂ) :
    H z ∈ equicontJuliaSet (conjugate H f) ↔ z ∈ equicontJuliaSet f := by
  simp only [equicontJuliaSet, mem_compl_iff, mem_equicontFatouSet_conjugate_iff]

theorem image_equicontJuliaSet_conjugate (H : ℂ ≃ₜ ℂ) (f : ℂ → ℂ) :
    H '' equicontJuliaSet f = equicontJuliaSet (conjugate H f) := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (mem_equicontJuliaSet_conjugate_iff H f w).mpr hw
  · intro hz
    exact ⟨H.symm z, (mem_equicontJuliaSet_conjugate_iff H f (H.symm z)).mp
      (by simpa only [H.apply_symm_apply] using hz), H.apply_symm_apply z⟩

theorem theorem7_1_translated_equicont : ∃ f : ℂ → ℂ,
    IsTranscendentalEntire f ∧ horizontalRay rayBase ⊆ equicontJuliaSet f ∧
    rayBase ∈ escapingSet f ∧ horizontalRay rayBase \ {rayBase} ⊆ bungeeSet f ∧
    connectedComponentIn (equicontJuliaSet f ∪ escapingSet f ∪ bungeeSet f)
      rayBase = horizontalRay rayBase ∧
    connectedComponentIn (escapingSet f) rayBase = {rayBase} := by
  obtain ⟨f, D⟩ := exists_rayConstructionData
  exact ⟨f, D.equicontConclusions⟩

theorem theorem7_1_equicont : ∃ f : ℂ → ℂ,
    IsTranscendentalEntire f ∧ horizontalRay 0 ⊆ equicontJuliaSet f ∧ (0 : ℂ) ∈ escapingSet f ∧
    horizontalRay 0 \ {0} ⊆ bungeeSet f ∧
    connectedComponentIn (equicontJuliaSet f ∪ escapingSet f ∪ bungeeSet f) 0 = horizontalRay 0 ∧
    connectedComponentIn (escapingSet f) 0 = {0} := by
  obtain ⟨f, hf, hJ, hI, hB, hcomponent, hsingleton⟩ := theorem7_1_translated_equicont
  let H : ℂ ≃ₜ ℂ := (translation rayBase).symm
  let g := conjugate H f
  have hH (z : ℂ) : H z = z - rayBase := rfl
  have hzero : H rayBase = 0 := sub_self rayBase
  have hg (z : ℂ) : g z = f (z + rayBase) - rayBase := rfl
  have hg_entire : IsEntire g :=
    (hf.1.comp (differentiable_id.add_const rayBase)).sub_const rayBase
  have hg_trans : IsTranscendentalEntire g := by
    refine ⟨hg_entire, ?_⟩
    rintro ⟨p, hp⟩
    apply hf.2
    refine ⟨p.comp (Polynomial.X - Polynomial.C rayBase) + Polynomial.C rayBase, fun z => ?_⟩
    have he := hp (z - rayBase)
    rw [hg, sub_add_cancel] at he
    simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    exact sub_eq_iff_eq_add.mp he
  have hray : H '' horizontalRay rayBase = horizontalRay 0 := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨sub_nonneg.mpr hw.1, sub_eq_zero.mpr hw.2⟩
    · intro hz
      refine ⟨z + rayBase, ⟨?_, ?_⟩, ?_⟩
      · change rayBase.re ≤ z.re + rayBase.re
        have hr : 0 ≤ z.re := hz.1
        linarith
      · change z.im + rayBase.im = rayBase.im
        have hi : z.im = 0 := hz.2
        simp only [hi, zero_add]
      · exact add_sub_cancel_right z rayBase
  have hJ' : horizontalRay 0 ⊆ equicontJuliaSet g := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := hray.symm ▸ hz
    exact (mem_equicontJuliaSet_conjugate_iff H f w).mpr (hJ hw)
  have hI' : (0 : ℂ) ∈ escapingSet g := by
    simpa only [hzero] using (mem_escapingSet_conjugate_iff H f rayBase).mpr hI
  refine ⟨g, hg_trans, hJ', hI', ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨w, hw, he⟩ := hray.symm ▸ hz.1
    have hne : w ≠ rayBase := by
      intro h
      apply hz.2
      rw [← he, h, hzero]
      exact mem_singleton 0
    rw [← he]
    exact (mem_bungeeSet_conjugate_iff H f w).mpr (hB ⟨hw, hne⟩)
  · have he := H.image_connectedComponentIn
      (show rayBase ∈ equicontJuliaSet f ∪ escapingSet f ∪ bungeeSet f from Or.inl (Or.inr hI))
    rw [hcomponent, image_union, image_union, image_equicontJuliaSet_conjugate,
      image_escapingSet_conjugate, image_bungeeSet_conjugate, hzero, hray] at he
    exact he.symm
  · have he := H.image_connectedComponentIn hI
    rw [hsingleton, image_singleton, hzero, image_escapingSet_conjugate] at he
    exact he.symm


end EremenkosConjecture
