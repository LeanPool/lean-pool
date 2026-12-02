/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.GlobalCohomologyThomCup
public import LeanPool.AtiyahSinger.Topology.SimplexLocalHomology
public import Mathlib.Topology.VectorBundle.Constructions

/-!
# The complete Thom cup comparison on a restricted total space

Public module ID: M2103.

The original total space over any subset is canonically homeomorphic to the
native pullback bundle. This identification preserves its fibers and its
specified relative cocycle. Right-cup naturality transports the full cochain
quasi-isomorphism, including every degree below the bundle rank.

Source: naturality of relative cup and the pullback-bundle Thom theorem,
Hatcher, Algebraic Topology, Sections 3.2 and 4.D.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle CategoryTheory Limits HomologicalComplex Opposite

universe u

variable (R : Type) [CommRing R]

variable {X : Type u} [TopologicalSpace X]

variable (r : ℕ) (E : X → Type u)
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin r)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin r)) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E]

/-- A fiberwise generator on any restricted total space gives the full actual cup comparison. -/
theorem relativeSingularCochainCupMap_bijective_of_bundleTotalOver_generator
    (S : Set X) (c : relativeSingularCocycles R (bundleNonzeroOver r E S) r)
    (hgen : ∀ (x : X) (hx : x ∈ S), Function.Bijective (fun a : R ↦ a •
      relativeSingularCohomologyPullback R (bundleFiberInclusionOver r E S x hx)
        (A := {v : E x | v ≠ 0}) (B := bundleNonzeroOver r E S) (fun _ hv ↦ hv) r
        (relativeSingularCocycleClass R (bundleNonzeroOver r E S) r c)))
    (n : ℕ) : Function.Bijective
      (homologyMap (relativeSingularCochainCupMap R (bundleNonzeroOver r E S) r c) n) := by
  let F := EuclideanSpace ℝ (Fin r)
  let j := ContinuousMap.subtypeVal S
  let E' := (j : S → X) *ᵖ E
  let normed : ∀ x : S, NormedAddCommGroup (E' x) :=
    fun x ↦ (inferInstance : NormedAddCommGroup (E x.val))
  let normedSpace : ∀ x : S, NormedSpace ℝ (E' x) :=
    fun x ↦ (inferInstance : NormedSpace ℝ (E x.val))
  let fiber : FiberBundle (EuclideanSpace ℝ (Fin r)) E' := FiberBundle.pullback (F := F) (E := E) j
  let vector : VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E' :=
    VectorBundle.pullback (𝕜 := ℝ) (F := F) (E := E) j
  let Y := TotalSpace F E'
  let V := BundleTotalOver r E S
  let A := bundleNonzero r E'
  let B := bundleNonzeroOver r E S
  -- The native pullback topology gives the evident inverse maps over the same base points.
  let f : C(Y, V) :=
    ⟨fun y ↦ ⟨⟨y.proj.val, y.snd⟩, y.proj.property⟩,
      (Pullback.continuous_lift F E j).subtype_mk _⟩
  let g : C(V, Y) :=
    ⟨fun y ↦ ⟨⟨y.val.proj, y.property⟩, y.val.snd⟩, by
      rw [(inducing_pullbackTotalSpaceEmbedding F E (j : S → X)).continuous_iff]
      exact (((bundleProjection r E).continuous.comp continuous_subtype_val).subtype_mk _)
        |>.prodMk continuous_subtype_val⟩
  have hgf : g.comp f = ContinuousMap.id Y := by
    apply ContinuousMap.ext
    rintro ⟨⟨x, hx⟩, v⟩
    rfl
  have hfg : f.comp g = ContinuousMap.id V := by
    apply ContinuousMap.ext
    rintro ⟨⟨x, v⟩, hx⟩
    rfl
  have hf : Set.MapsTo f A B := fun _ hv ↦ hv
  have hg : Set.MapsTo g B A := fun _ hv ↦ hv
  let P := (singularCochainDualFunctor R).map (relativeSingularChainsMap R f hf).op
  let c' : relativeSingularCocycles R A r := mapCochainCocycle R P r c
  have hgen' (x : S) : Function.Bijective (fun a : R ↦ a •
      relativeSingularCohomologyPullback R (@bundleFiberInclusion r S _ E' normed _ fiber x)
        (A := {v : E' x | v ≠ 0}) (B := A) (fun _ hv ↦ hv) r
        (relativeSingularCocycleClass R A r c')) := by
    have hclass := homologyMap_cycleClass R _ _ P r c
      (mapCochainCocycle R P r c) rfl
    change relativeSingularCohomologyPullback R f hf r
      (relativeSingularCocycleClass R B r c) = relativeSingularCocycleClass R A r c' at hclass
    rw [← hclass]
    erw [← ModuleCat.comp_apply, ← relativeSingularCohomologyPullback_comp]
    exact hgen x.val x.property
  have hglobal := @relativeSingularCochainCupMap_bijective_of_bundle_generator
    R _ r S _ E' normed normedSpace _ fiber vector c' hgen' n
  let eTop : TopCat.of Y ≅ TopCat.of V :=
    { hom := TopCat.ofHom f
      inv := TopCat.ofHom g
      hom_inv_id := congrArg TopCat.ofHom hgf
      inv_hom_id := congrArg TopCat.ofHom hfg }
  let Q := (singularCochainsFunctor R).map (TopCat.ofHom f).op
  let e : (ComplexShape.up ℕ).Embedding (ComplexShape.up ℕ) :=
    ComplexShape.embeddingUp'Add (1 : ℕ) r
  have hfTop : IsIso (TopCat.ofHom f) :=
    ⟨TopCat.ofHom g, eTop.hom_inv_id, eTop.inv_hom_id⟩
  have hQ : IsIso Q := by
    dsimp only [Q]
    infer_instance
  have hQe : IsIso (extendMap Q e) := by
    change IsIso ((e.extendFunctor (ModuleCat.{u} R)).map Q)
    infer_instance
  have hP : IsIso (homologyMap P n) :=
    isIso_relativeSingularCohomologyPullback_of_inverse R f g hf hg hgf hfg n
  have hPb := ConcreteCategory.bijective_of_isIso (homologyMap P n)
  have hsquare := relativeSingularCochainCupMap_natural R f A B hf r c
  have hcomp : Function.Bijective
      ((homologyMap P n) ∘ homologyMap (relativeSingularCochainCupMap R B r c) n) := by
    change Function.Bijective
      (homologyMap (relativeSingularCochainCupMap R B r c) n ≫ homologyMap P n)
    erw [← homologyMap_comp, ← hsquare, homologyMap_comp]
    exact hglobal.comp (ConcreteCategory.bijective_of_isIso (homologyMap (extendMap Q e) n))
  -- Cancel the genuine pullback isomorphism in the natural square, retaining the original cup map.
  exact ⟨fun x y h ↦ hcomp.injective (congrArg (homologyMap P n) h), fun y ↦ by
    obtain ⟨x, hx⟩ := hcomp.surjective (homologyMap P n y)
    exact ⟨x, hPb.injective hx⟩⟩

end AtiyahSinger
