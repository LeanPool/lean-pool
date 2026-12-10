/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.Realcompact
public import Mathlib.Topology.DenseEmbedding

/-!
# The Hewitt realcompactification by real evaluation

The closure of the real evaluation image is always realcompact. For Tychonoff
spaces the evaluation map embeds the original space densely in this closure.
A dense C-embedding into a realcompact space identifies that space with this
closure, with the original points preserved.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample

universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- Evaluation is an embedding for every Tychonoff space. -/
theorem isEmbedding_realEvaluation [T35Space X] : IsEmbedding (realEvaluation (X := X)) := by
  refine ⟨isInducing_iff_nhds.2 ?_, ?_⟩
  · intro x
    apply le_antisymm
    · rw [← map_le_iff_le_comap]
      exact continuous_realEvaluation.continuousAt
    · simp_rw [le_nhds_iff, ((nhds_basis_opens _).comap _).mem_iff, and_assoc]
      intro U hxU hU
      obtain ⟨f, hf, hfx, hfU⟩ :=
        CompletelyRegularSpace.completely_regular_isOpen x U hU hxU
      let g : C(X, ℝ) := ⟨fun y ↦ (f y : ℝ), continuous_subtype_val.comp hf⟩
      refine ⟨{z | z g ≠ 1}, ?_, isOpen_ne_fun (continuous_apply g) continuous_const, ?_⟩
      · change (f x : ℝ) ≠ 1
        rw [hfx]
        norm_num
      · intro y hy
        by_contra hyU
        apply hy
        change (f y : ℝ) = 1
        rw [hfU hyU]
        rfl
  · intro x y hxy
    by_contra hn
    obtain ⟨f, hf, hne⟩ := separatesPoints_continuous_of_t35Space hn
    exact hne (congrFun hxy ⟨f, hf⟩)

/-- The closure of the image under evaluation at all continuous real functions. -/
def HewittRealcompactification (X : Type u) [TopologicalSpace X] : Type u :=
  ↥(closure (range (realEvaluation (X := X))))

namespace HewittRealcompactification

instance : TopologicalSpace (HewittRealcompactification X) := inferInstanceAs
  (TopologicalSpace ↥(closure (range (realEvaluation (X := X)))))

instance : RealcompactSpace (HewittRealcompactification X) :=
  IsClosed.realcompactSpace isClosed_closure

/-- The canonical map into the closure of real evaluation. -/
def unit (x : X) : HewittRealcompactification X :=
  ⟨realEvaluation x, subset_closure (mem_range_self x)⟩

/-- The canonical map is continuous. -/
theorem continuous_unit : Continuous (unit : X → HewittRealcompactification X) :=
  continuous_realEvaluation.subtype_mk _

/-- A Tychonoff space embeds into its Hewitt realcompactification. -/
theorem isEmbedding_unit [T35Space X] :
    IsEmbedding (unit : X → HewittRealcompactification X) :=
  IsEmbedding.of_comp continuous_unit continuous_subtype_val isEmbedding_realEvaluation

/-- The canonical image is dense. -/
theorem denseRange_unit : DenseRange (unit : X → HewittRealcompactification X) := by
  have hd : DenseRange (inclusion subset_closure : range (realEvaluation (X := X)) →
      closure (range (realEvaluation (X := X)))) :=
    (denseRange_inclusion_iff subset_closure).2 subset_rfl
  exact hd.comp rangeFactorization_surjective.denseRange (continuous_inclusion subset_closure)

/-- Real coordinates extend every original continuous real-valued function. -/
def extend (f : C(X, ℝ)) : C(HewittRealcompactification X, ℝ) :=
  ⟨fun z ↦ z.val f, (continuous_apply f).comp continuous_subtype_val⟩

/-- A coordinate extension takes the prescribed values on original points. -/
theorem extend_unit (f : C(X, ℝ)) (x : X) : extend f (unit x) = f x := rfl

section Identification

variable (i : X → Y) (hi : Continuous i) (hd : DenseRange i)
    (E : C(X, ℝ) → C(Y, ℝ)) (hE : ∀ f x, E f (i x) = f x)

/-- Evaluate all chosen extensions on the candidate realcompactification. -/
def comparison (y : Y) (f : C(X, ℝ)) : ℝ := E f y

/-- The comparison map is continuous coordinatewise. -/
theorem continuous_comparison : Continuous (comparison E) :=
  continuous_pi fun f ↦ (E f).continuous

include hE in
/-- The comparison agrees with original evaluation on the dense subspace. -/
theorem comparison_comp : comparison E ∘ i = realEvaluation := by
  funext x f
  exact hE f x

include hi hd hE in
/-- A realcompact candidate with continuous real extensions embeds as a closed
subspace of the original evaluation power. -/
theorem isClosedEmbedding_comparison [RealcompactSpace Y] :
    IsClosedEmbedding (comparison E) := by
  let restrict (f : C(Y, ℝ)) : C(X, ℝ) := f.comp ⟨i, hi⟩
  have hext (f : C(Y, ℝ)) : E (restrict f) = f := by
    apply ContinuousMap.coe_injective
    exact hd.equalizer (E (restrict f)).continuous f.continuous
      (funext fun x ↦ hE (restrict f) x)
  let g : (C(X, ℝ) → ℝ) → C(Y, ℝ) → ℝ := fun z f ↦ z (restrict f)
  have hg : Continuous g := continuous_pi fun f ↦ continuous_apply (restrict f)
  have he : g ∘ comparison E = realEvaluation (X := Y) := by
    funext y f
    exact congrArg (fun k : C(Y, ℝ) ↦ k y) (hext f)
  have hgf : IsClosedEmbedding (g ∘ comparison E) :=
    he ▸ RealcompactSpace.isClosedEmbedding_realEvaluation
  have hp := isProperMap_of_comp_of_t2 (continuous_comparison E) hg hgf.isProperMap
  exact .of_continuous_injective_isClosedMap (continuous_comparison E)
    (Function.Injective.of_comp hgf.injective) hp.isClosedMap

include hi hd hE in
/-- The comparison image is exactly the closure of original evaluation. -/
theorem range_comparison [RealcompactSpace Y] :
    range (comparison E) = closure (range (realEvaluation (X := X))) := by
  apply Subset.antisymm
  · have h := (continuous_comparison E).range_subset_closure_image_dense hd
    simpa only [← range_comp, comparison_comp i E hE] using h
  · apply closure_minimal
    · rw [← comparison_comp i E hE]
      exact range_comp_subset_range _ _
    · exact (isClosedEmbedding_comparison i hi hd E hE).isClosed_range

/-- A dense C-embedding into a realcompact space identifies the candidate with
the Hewitt realcompactification. -/
def homeomorph [RealcompactSpace Y] : Y ≃ₜ HewittRealcompactification X :=
  (isClosedEmbedding_comparison i hi hd E hE).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_comparison i hi hd E hE))

/-- The identification fixes every original point. -/
theorem homeomorph_apply_inclusion [RealcompactSpace Y] (x : X) :
    homeomorph i hi hd E hE (i x) = unit x := by
  apply Subtype.ext
  exact congrFun (comparison_comp i E hE) x

end Identification
end HewittRealcompactification
end TopologyByExample
