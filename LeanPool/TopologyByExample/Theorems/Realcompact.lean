/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.CompactnessVariants
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Realcompact spaces

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology

namespace TopologyByExample

universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- Evaluation at a point, with one coordinate for each continuous real function. -/
def realEvaluation (x : X) (f : C(X, ℝ)) : ℝ := f x

/-- The evaluation map into the product of real lines is continuous. -/
theorem continuous_realEvaluation : Continuous (realEvaluation (X := X)) :=
  continuous_pi fun f => f.continuous

/-- A space is realcompact when its evaluation map into a power of the reals
is a closed embedding. -/
class RealcompactSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- The canonical evaluation map is a closed embedding. -/
  isClosedEmbedding_realEvaluation : IsClosedEmbedding (realEvaluation (X := X))

/-- A closed embedding into any power of the reals makes a space realcompact. -/
theorem RealcompactSpace.of_isClosedEmbedding {ι : Type*} {f : X → ι → ℝ}
    (hf : IsClosedEmbedding f) : RealcompactSpace X := by
  let g : (C(X, ℝ) → ℝ) → ι → ℝ := fun z i => z ⟨fun x => f x i,
    (continuous_apply i).comp hf.continuous⟩
  have hg : Continuous g := continuous_pi fun i => continuous_apply _
  have hgf : IsClosedEmbedding (g ∘ realEvaluation) := hf
  have hp := isProperMap_of_comp_of_t2 continuous_realEvaluation hg hgf.isProperMap
  exact ⟨.of_continuous_injective_isClosedMap continuous_realEvaluation
    (Function.Injective.of_comp hgf.injective) hp.isClosedMap⟩

/-- A space is realcompact exactly when it embeds as a closed subspace of a power of ℝ. -/
theorem realcompactSpace_iff_exists_closedEmbedding :
    RealcompactSpace X ↔ ∃ (ι : Type u) (f : X → ι → ℝ), IsClosedEmbedding f := by
  constructor
  · intro h
    exact ⟨C(X, ℝ), realEvaluation, h.isClosedEmbedding_realEvaluation⟩
  · rintro ⟨ι, f, hf⟩
    exact RealcompactSpace.of_isClosedEmbedding hf

/-- Realcompact spaces are completely regular and T₀. -/
instance RealcompactSpace.t35Space [RealcompactSpace X] : T35Space X :=
  RealcompactSpace.isClosedEmbedding_realEvaluation.isEmbedding.t35Space

/-- A closed subspace of a realcompact space is realcompact. -/
theorem RealcompactSpace.of_closedEmbedding [RealcompactSpace Y] {f : X → Y}
    (hf : IsClosedEmbedding f) : RealcompactSpace X :=
  RealcompactSpace.of_isClosedEmbedding
    (RealcompactSpace.isClosedEmbedding_realEvaluation.comp hf)

/-- Realcompactness is invariant under homeomorphisms. -/
theorem Homeomorph.realcompactSpace_iff (h : X ≃ₜ Y) :
    RealcompactSpace X ↔ RealcompactSpace Y := by
  constructor
  · intro hx
    let := hx
    exact RealcompactSpace.of_closedEmbedding h.symm.isClosedEmbedding
  · intro hy
    let := hy
    exact RealcompactSpace.of_closedEmbedding h.isClosedEmbedding

/-- A closed subset of a realcompact space is realcompact. -/
theorem IsClosed.realcompactSpace [RealcompactSpace X] {s : Set X} (hs : IsClosed s) :
    RealcompactSpace s :=
  RealcompactSpace.of_closedEmbedding hs.isClosedEmbedding_subtypeVal

/-- Every power of the real line is realcompact. -/
instance RealcompactSpace.realPower {ι : Type*} : RealcompactSpace (ι → ℝ) :=
  RealcompactSpace.of_isClosedEmbedding IsClosedEmbedding.id

/-- The real line is realcompact. -/
instance RealcompactSpace.real : RealcompactSpace ℝ := by
  let f : ℝ → Unit → ℝ := fun x _ => x
  have hf : Continuous f := continuous_pi fun _ => continuous_id
  have hg : Continuous (fun z : Unit → ℝ => z ()) := continuous_apply ()
  have hinv : Function.LeftInverse (fun z : Unit → ℝ => z ()) f := fun _ => rfl
  exact RealcompactSpace.of_isClosedEmbedding (hinv.isClosedEmbedding hg hf)

/-- Arbitrary products of realcompact spaces are realcompact. -/
instance RealcompactSpace.pi {ι : Type*} {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)]
    [∀ i, RealcompactSpace (Z i)] : RealcompactSpace (∀ i, Z i) := by
  let e : (∀ i, C(Z i, ℝ) → ℝ) ≃ₜ ((Σ i, C(Z i, ℝ)) → ℝ) :=
    { toFun := fun z p => z p.1 p.2
      invFun := fun z i f => z ⟨i, f⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_pi fun p =>
        (continuous_apply p.2).comp (continuous_apply p.1)
      continuous_invFun := continuous_pi fun i => continuous_pi fun f =>
        continuous_apply (⟨i, f⟩ : Σ i, C(Z i, ℝ)) }
  exact RealcompactSpace.of_isClosedEmbedding (e.isClosedEmbedding.comp
    (IsClosedEmbedding.piMap fun i => RealcompactSpace.isClosedEmbedding_realEvaluation))

/-- A binary product of realcompact spaces is realcompact. -/
instance RealcompactSpace.prod [RealcompactSpace X] [RealcompactSpace Y] :
    RealcompactSpace (X × Y) := by
  have hx := RealcompactSpace.isClosedEmbedding_realEvaluation (X := X)
  have hy := RealcompactSpace.isClosedEmbedding_realEvaluation (X := Y)
  have hp := hx.isProperMap.prodMap hy.isProperMap
  have he := hx.isEmbedding.prodMap hy.isEmbedding
  have hc := IsClosedEmbedding.of_isEmbedding_isClosedMap he hp.isClosedMap
  exact RealcompactSpace.of_isClosedEmbedding
    (Homeomorph.sumArrowHomeomorphProdArrow.symm.isClosedEmbedding.comp hc)

/-- Compact Hausdorff spaces are realcompact. -/
instance RealcompactSpace.of_compactSpace [CompactSpace X] [T2Space X] : RealcompactSpace X := by
  refine ⟨continuous_realEvaluation.isClosedEmbedding ?_⟩
  intro x y hxy
  by_contra hn
  obtain ⟨f, hf, hne⟩ := separatesPoints_continuous_of_t35Space hn
  exact hne (congrFun hxy ⟨f, hf⟩)

/-- A pseudocompact realcompact space is compact. -/
theorem RealcompactSpace.compactSpace [RealcompactSpace X] [PseudocompactSpace X] :
    CompactSpace X := by
  classical
  choose a ha using fun f : C(X, ℝ) => PseudocompactSpace.bddBelow_range f
  choose b hb using fun f : C(X, ℝ) => PseudocompactSpace.bddAbove_range f
  let K : Set (C(X, ℝ) → ℝ) := Set.pi univ fun f => Icc (a f) (b f)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hpre : realEvaluation (X := X) ⁻¹' K = univ := by
    ext x
    simp only [K, mem_preimage, mem_pi, mem_univ, true_implies, mem_Icc, iff_true]
    intro f
    exact ⟨ha f (mem_range_self x), hb f (mem_range_self x)⟩
  apply isCompact_univ_iff.mp
  rw [← hpre]
  exact RealcompactSpace.isClosedEmbedding_realEvaluation.isCompact_preimage hK

/-- For a realcompact space, compactness is equivalent to pseudocompactness. -/
theorem RealcompactSpace.compactSpace_iff_pseudocompactSpace [RealcompactSpace X] :
    CompactSpace X ↔ PseudocompactSpace X := by
  constructor
  · intro h
    let := h
    infer_instance
  · intro h
    let := h
    exact RealcompactSpace.compactSpace

end TopologyByExample
