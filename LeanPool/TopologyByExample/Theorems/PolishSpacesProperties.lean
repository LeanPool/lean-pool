/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Prelude
public import LeanPool.TopologyByExample.Theorems.HomeomorphInvariance

/-!
# Properties for the Polish spaces study

This file defines thirteen topological properties central to the structure theory of Polish
spaces (joining Mathlib's `ContractibleSpace` to complete the fourteen new coordinates of the
thirty-one-property Polish spaces study), together with their invariance under homeomorphism
across arbitrary universes:

* `TopologyByExample.PunctiformSpace`: every compact connected subset has at most one point.
* `TopologyByExample.FixedPointProperty`: every continuous self-map has a fixed point.
* `TopologyByExample.NowhereLocallyCompactSpace`: every compact subset has empty interior
  (equivalently, no point has a compact neighbourhood).
* `TopologyByExample.HomogeneousSpace`: the autohomeomorphism group acts transitively on points.
* `TopologyByExample.BihomogeneousSpace`: every pair of points can be swapped by an
  autohomeomorphism.
* `TopologyByExample.CountableDenseHomogeneousSpace`: any two countable dense subsets are
  equivalent under an autohomeomorphism.
* `TopologyByExample.AdmitsTopologicalGroupStructure`: the space admits a compatible topological
  group structure.
* `TopologyByExample.RigidSpace`: the identity is the only autohomeomorphism.
* `TopologyByExample.EmbeddableInRealLine`: the space embeds topologically into `ℝ`.
* `TopologyByExample.CoveringDimLe`: finite-cover shrinking formulation of covering dimension
  `dim X ≤ n`.
* `TopologyByExample.DimAtMostOneSpace`: covering dimension at most `1`.
* `TopologyByExample.FiniteDimensionalSpace`: finite covering dimension.
* `TopologyByExample.CountableDimensionalSpace`: countable union of zero-dimensional subspaces.
* `TopologyByExample.WeaklyInfiniteDimensionalSpace`: Alexandroff weakly infinite-dimensional
  (every sequence of pairs of disjoint closed sets has closed partitions with empty intersection).

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Function

namespace TopologyByExample

universe u v

/-! ### Definitions -/

/-- A space is punctiform if every compact connected subset has at most one point. -/
class PunctiformSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Every compact preconnected subset is a subsingleton. -/
  out : ∀ K : Set X, IsCompact K → IsPreconnected K → K.Subsingleton

/-- A space has the fixed-point property if every continuous self-map has a fixed point. -/
class FixedPointProperty (X : Type u) [TopologicalSpace X] : Prop where
  /-- Every continuous self-map has a fixed point. -/
  out : ∀ f : X → X, Continuous f → ∃ x : X, f x = x

/-- A space is nowhere locally compact if every compact subset has empty interior (equivalently,
no point has a compact neighbourhood). -/
class NowhereLocallyCompactSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Every compact subset has empty interior. -/
  out : ∀ K : Set X, IsCompact K → interior K = ∅

/-- A space is homogeneous if for any two points `x` and `y` there is an autohomeomorphism
mapping `x` to `y`. -/
class HomogeneousSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Transitive action of the autohomeomorphism group. -/
  out : ∀ x y : X, ∃ h : X ≃ₜ X, h x = y

/-- A space is bihomogeneous if for any two points `x` and `y` there is an autohomeomorphism
mapping `x` to `y` and `y` to `x`. -/
class BihomogeneousSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Any pair of points can be interchanged by an autohomeomorphism. -/
  out : ∀ x y : X, ∃ h : X ≃ₜ X, h x = y ∧ h y = x

/-- A space is countable dense homogeneous (CDH) if for any two countable dense subsets `D₁` and
`D₂` there is an autohomeomorphism mapping `D₁` onto `D₂`. -/
class CountableDenseHomogeneousSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Any two countable dense subsets are equivalent under an autohomeomorphism. -/
  out : ∀ D₁ D₂ : Set X, D₁.Countable → Dense D₁ → D₂.Countable → Dense D₂ →
    ∃ h : X ≃ₜ X, h '' D₁ = D₂

/-- A space admits a topological group structure if there exists a group structure on its
underlying type making multiplication and inversion continuous. -/
class AdmitsTopologicalGroupStructure (X : Type u) [TopologicalSpace X] : Prop where
  /-- Witness compatible group structure. -/
  out : ∃ (_ : Group X), IsTopologicalGroup X

/-- A space is rigid if its only autohomeomorphism is the identity. -/
class RigidSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Every autohomeomorphism is the identity. -/
  out : ∀ h : X ≃ₜ X, h = Homeomorph.refl X

/-- A space is embeddable in the real line if there exists a topological embedding into `ℝ`. -/
class EmbeddableInRealLine (X : Type u) [TopologicalSpace X] : Prop where
  /-- Witness topological embedding into `ℝ`. -/
  out : ∃ f : X → ℝ, Topology.IsEmbedding f

/-- Covering dimension at most `n`: every finite open cover `(U i)_{i : Fin m}` admits an open
shrinking `(V i)_{i : Fin m}` covering `X` such that every point lies in at most `n + 1`
members of `V`. -/
def CoveringDimLe (X : Type u) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∀ (m : ℕ) (U : Fin m → Set X), (∀ i, IsOpen (U i)) → (⋃ i, U i) = univ →
    ∃ V : Fin m → Set X, (∀ i, IsOpen (V i)) ∧ (∀ i, V i ⊆ U i) ∧ (⋃ i, V i) = univ ∧
      ∀ x : X, {i : Fin m | x ∈ V i}.ncard ≤ n + 1

/-- Monotonicity of `CoveringDimLe` in the dimension bound. -/
theorem CoveringDimLe.mono {X : Type u} [TopologicalSpace X] {n k : ℕ}
    (h : CoveringDimLe X n) (hnk : n ≤ k) : CoveringDimLe X k := by
  intro m U hUo hUcov
  obtain ⟨V, hVo, hVU, hVcov, hord⟩ := h m U hUo hUcov
  exact ⟨V, hVo, hVU, hVcov, fun x ↦ (hord x).trans (Nat.add_le_add_right hnk 1)⟩

/-- A space has dimension at most one if its covering dimension is at most `1`. -/
class DimAtMostOneSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Covering dimension is at most `1`. -/
  out : CoveringDimLe X 1

/-- A space is finite-dimensional if it has finite covering dimension. -/
class FiniteDimensionalSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Covering dimension is finite. -/
  out : ∃ n : ℕ, CoveringDimLe X n

/-- A space is countable-dimensional if it is a countable union of zero-dimensional subspaces. -/
class CountableDimensionalSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Countable cover by zero-dimensional subspaces. -/
  out : ∃ A : ℕ → Set X, (⋃ n, A n) = univ ∧ ∀ n, ZeroDimensionalSpace (A n)

/-- A closed set `L` is a partition between `A` and `B` if its complement splits into disjoint
open sets `U` and `V` containing `A` and `B` respectively. -/
def IsPartitionBetween {X : Type u} [TopologicalSpace X] (L A B : Set X) : Prop :=
  IsClosed L ∧ ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧
    A ⊆ U ∧ B ⊆ V ∧ U ∪ V = Lᶜ

/-- A space is (Alexandroff) weakly infinite-dimensional if for every sequence of pairs of
disjoint closed sets there exist closed partitions between them whose total intersection is
empty. -/
class WeaklyInfiniteDimensionalSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Every sequence of disjoint closed pairs admits partitions with empty intersection. -/
  out : ∀ (A B : ℕ → Set X), (∀ n, IsClosed (A n) ∧ IsClosed (B n) ∧ Disjoint (A n) (B n)) →
    ∃ L : ℕ → Set X, (∀ n, IsPartitionBetween (L n) (A n) (B n)) ∧ (⋂ n, L n) = ∅

/-! ### Basic equivalences -/

/-- A space is nowhere locally compact iff no point has a compact neighbourhood. -/
theorem nowhereLocallyCompactSpace_iff_no_compact_nhds {X : Type u} [TopologicalSpace X] :
    NowhereLocallyCompactSpace X ↔ ∀ x : X, ¬∃ K ∈ 𝓝 x, IsCompact K := by
  constructor
  · rintro ⟨h⟩ x ⟨K, hKnhds, hKcmp⟩
    have hx : x ∈ interior K := mem_interior_iff_mem_nhds.2 hKnhds
    rw [h K hKcmp] at hx
    exact hx
  · intro h
    refine ⟨fun K hKcmp ↦ eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_⟩
    exact h x ⟨K, mem_interior_iff_mem_nhds.1 hx, hKcmp⟩

/-! ### Homeomorphism invariance -/

namespace Homeomorph

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- `PunctiformSpace` is preserved by homeomorphisms. -/
theorem punctiformSpace_of_homeomorph (e : X ≃ₜ Y) [PunctiformSpace X] :
    PunctiformSpace Y := by
  refine ⟨fun K hKcmp hKconn ↦ ?_⟩
  have hsub : (e.symm '' K).Subsingleton :=
    PunctiformSpace.out (e.symm '' K) (hKcmp.image e.symm.continuous)
      (hKconn.image e.symm e.symm.continuous.continuousOn)
  intro y₁ hy₁ y₂ hy₂
  have h1 : e.symm y₁ = e.symm y₂ := hsub ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
  exact e.symm.injective h1

/-- `PunctiformSpace` is a topological invariant. -/
theorem punctiformSpace_iff (e : X ≃ₜ Y) :
    PunctiformSpace X ↔ PunctiformSpace Y :=
  ⟨fun _ ↦ punctiformSpace_of_homeomorph e, fun _ ↦ punctiformSpace_of_homeomorph e.symm⟩

/-- `ContractibleSpace` is a topological invariant (wrapper in `TopologyByExample.Homeomorph`). -/
theorem contractibleSpace_iff (e : X ≃ₜ Y) :
    ContractibleSpace X ↔ ContractibleSpace Y :=
  _root_.Homeomorph.contractibleSpace_iff e

/-- `FixedPointProperty` is preserved by homeomorphisms. -/
theorem fixedPointProperty_of_homeomorph (e : X ≃ₜ Y) [FixedPointProperty X] :
    FixedPointProperty Y := by
  refine ⟨fun f hf ↦ ?_⟩
  obtain ⟨x, hx⟩ := FixedPointProperty.out (fun x ↦ e.symm (f (e x)))
    (e.symm.continuous.comp (hf.comp e.continuous))
  refine ⟨e x, ?_⟩
  simpa using congrArg e hx

/-- `FixedPointProperty` is a topological invariant. -/
theorem fixedPointProperty_iff (e : X ≃ₜ Y) :
    FixedPointProperty X ↔ FixedPointProperty Y :=
  ⟨fun _ ↦ fixedPointProperty_of_homeomorph e, fun _ ↦ fixedPointProperty_of_homeomorph e.symm⟩

/-- `NowhereLocallyCompactSpace` is preserved by homeomorphisms. -/
theorem nowhereLocallyCompactSpace_of_homeomorph (e : X ≃ₜ Y) [NowhereLocallyCompactSpace X] :
    NowhereLocallyCompactSpace Y := by
  refine ⟨fun K hK ↦ ?_⟩
  have hint : interior (e.symm '' K) = ∅ :=
    NowhereLocallyCompactSpace.out _ (hK.image e.symm.continuous)
  have heq : e.symm '' interior K = interior (e.symm '' K) := e.symm.image_interior K
  rw [hint] at heq
  exact (image_eq_empty (f := e.symm)).1 heq

/-- `NowhereLocallyCompactSpace` is a topological invariant. -/
theorem nowhereLocallyCompactSpace_iff (e : X ≃ₜ Y) :
    NowhereLocallyCompactSpace X ↔ NowhereLocallyCompactSpace Y :=
  ⟨fun _ ↦ nowhereLocallyCompactSpace_of_homeomorph e,
   fun _ ↦ nowhereLocallyCompactSpace_of_homeomorph e.symm⟩

/-- `HomogeneousSpace` is preserved by homeomorphisms. -/
theorem homogeneousSpace_of_homeomorph (e : X ≃ₜ Y) [HomogeneousSpace X] :
    HomogeneousSpace Y := by
  refine ⟨fun y₁ y₂ ↦ ?_⟩
  obtain ⟨h, hh⟩ := HomogeneousSpace.out (e.symm y₁) (e.symm y₂)
  refine ⟨e.symm.trans (h.trans e), ?_⟩
  simp [hh]

/-- `HomogeneousSpace` is a topological invariant. -/
theorem homogeneousSpace_iff (e : X ≃ₜ Y) :
    HomogeneousSpace X ↔ HomogeneousSpace Y :=
  ⟨fun _ ↦ homogeneousSpace_of_homeomorph e, fun _ ↦ homogeneousSpace_of_homeomorph e.symm⟩

/-- `BihomogeneousSpace` is preserved by homeomorphisms. -/
theorem bihomogeneousSpace_of_homeomorph (e : X ≃ₜ Y) [BihomogeneousSpace X] :
    BihomogeneousSpace Y := by
  refine ⟨fun y₁ y₂ ↦ ?_⟩
  obtain ⟨h, h1, h2⟩ := BihomogeneousSpace.out (e.symm y₁) (e.symm y₂)
  refine ⟨e.symm.trans (h.trans e), ?_, ?_⟩ <;> simp [h1, h2]

/-- `BihomogeneousSpace` is a topological invariant. -/
theorem bihomogeneousSpace_iff (e : X ≃ₜ Y) :
    BihomogeneousSpace X ↔ BihomogeneousSpace Y :=
  ⟨fun _ ↦ bihomogeneousSpace_of_homeomorph e, fun _ ↦ bihomogeneousSpace_of_homeomorph e.symm⟩

/-- `CountableDenseHomogeneousSpace` is preserved by homeomorphisms. -/
theorem countableDenseHomogeneousSpace_of_homeomorph (e : X ≃ₜ Y)
    [CountableDenseHomogeneousSpace X] :
    CountableDenseHomogeneousSpace Y := by
  refine ⟨fun D₁ D₂ hD₁c hD₁d hD₂c hD₂d ↦ ?_⟩
  obtain ⟨h, hh⟩ := CountableDenseHomogeneousSpace.out (e.symm '' D₁) (e.symm '' D₂)
    (hD₁c.image _) (e.symm.surjective.denseRange.dense_image e.symm.continuous hD₁d)
    (hD₂c.image _) (e.symm.surjective.denseRange.dense_image e.symm.continuous hD₂d)
  refine ⟨e.symm.trans (h.trans e), ?_⟩
  ext y
  simp only [mem_image, Homeomorph.trans_apply]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hw : h (e.symm z) ∈ e.symm '' D₂ := hh ▸ ⟨e.symm z, ⟨z, hz, rfl⟩, rfl⟩
    rcases hw with ⟨w, hw, hw'⟩
    simpa [← hw'] using hw
  · intro hy
    have : e.symm y ∈ h '' (e.symm '' D₁) := hh.symm ▸ ⟨y, hy, rfl⟩
    rcases this with ⟨x, ⟨z, hz, rfl⟩, hxy⟩
    exact ⟨z, hz, by simpa using congrArg e hxy⟩

/-- `CountableDenseHomogeneousSpace` is a topological invariant. -/
theorem countableDenseHomogeneousSpace_iff (e : X ≃ₜ Y) :
    CountableDenseHomogeneousSpace X ↔ CountableDenseHomogeneousSpace Y :=
  ⟨fun _ ↦ countableDenseHomogeneousSpace_of_homeomorph e,
   fun _ ↦ countableDenseHomogeneousSpace_of_homeomorph e.symm⟩

/-- `AdmitsTopologicalGroupStructure` is preserved by homeomorphisms. -/
theorem admitsTopologicalGroupStructure_of_homeomorph (e : X ≃ₜ Y)
    [AdmitsTopologicalGroupStructure X] :
    AdmitsTopologicalGroupStructure Y := by
  obtain ⟨gX, hgX⟩ := AdmitsTopologicalGroupStructure.out (X := X)
  let _ : Group X := gX
  have _ : IsTopologicalGroup X := hgX
  let gY : Group Y :=
    { mul := fun a b ↦ e (e.symm a * e.symm b)
      one := e 1
      inv := fun a ↦ e (e.symm a)⁻¹
      mul_assoc := fun a b c ↦ by
        change e (e.symm (e (e.symm a * e.symm b)) * e.symm c) =
          e (e.symm a * e.symm (e (e.symm b * e.symm c)))
        simp [mul_assoc]
      one_mul := fun a ↦ by
        change e (e.symm (e 1) * e.symm a) = a
        simp
      mul_one := fun a ↦ by
        change e (e.symm a * e.symm (e 1)) = a
        simp
      inv_mul_cancel := fun a ↦ by
        change e (e.symm (e (e.symm a)⁻¹) * e.symm a) = e 1
        simp }
  refine ⟨gY, ?_⟩
  refine { continuous_mul := ?_, continuous_inv := ?_ }
  · have hmul : Continuous (fun p : Y × Y ↦ e (e.symm p.1 * e.symm p.2)) :=
      e.continuous.comp ((continuous_mul.comp
        ((e.symm.continuous.comp continuous_fst).prodMk
          (e.symm.continuous.comp continuous_snd))))
    exact hmul
  · have hinv : Continuous (fun a : Y ↦ e (e.symm a)⁻¹) :=
      e.continuous.comp (continuous_inv.comp e.symm.continuous)
    exact hinv

/-- `AdmitsTopologicalGroupStructure` is a topological invariant. -/
theorem admitsTopologicalGroupStructure_iff (e : X ≃ₜ Y) :
    AdmitsTopologicalGroupStructure X ↔ AdmitsTopologicalGroupStructure Y :=
  ⟨fun _ ↦ admitsTopologicalGroupStructure_of_homeomorph e,
   fun _ ↦ admitsTopologicalGroupStructure_of_homeomorph e.symm⟩

/-- `RigidSpace` is preserved by homeomorphisms. -/
theorem rigidSpace_of_homeomorph (e : X ≃ₜ Y) [RigidSpace X] :
    RigidSpace Y := by
  refine ⟨fun h ↦ ?_⟩
  have hx : e.trans (h.trans e.symm) = Homeomorph.refl X := RigidSpace.out _
  ext y
  have := congrArg (fun f : X ≃ₜ X ↦ e (f (e.symm y))) hx
  simpa using this

/-- `RigidSpace` is a topological invariant. -/
theorem rigidSpace_iff (e : X ≃ₜ Y) :
    RigidSpace X ↔ RigidSpace Y :=
  ⟨fun _ ↦ rigidSpace_of_homeomorph e, fun _ ↦ rigidSpace_of_homeomorph e.symm⟩

/-- `EmbeddableInRealLine` is preserved by homeomorphisms. -/
theorem embeddableInRealLine_of_homeomorph (e : X ≃ₜ Y) [EmbeddableInRealLine X] :
    EmbeddableInRealLine Y := by
  obtain ⟨f, hf⟩ := EmbeddableInRealLine.out (X := X)
  exact ⟨f ∘ e.symm, hf.comp e.symm.isEmbedding⟩

/-- `EmbeddableInRealLine` is a topological invariant. -/
theorem embeddableInRealLine_iff (e : X ≃ₜ Y) :
    EmbeddableInRealLine X ↔ EmbeddableInRealLine Y :=
  ⟨fun _ ↦ embeddableInRealLine_of_homeomorph e,
   fun _ ↦ embeddableInRealLine_of_homeomorph e.symm⟩

/-- `CoveringDimLe` is preserved by homeomorphisms. -/
theorem coveringDimLe_of_homeomorph (e : X ≃ₜ Y) {n : ℕ} (h : CoveringDimLe X n) :
    CoveringDimLe Y n := by
  intro m U hUo hUcov
  have hpre_open : ∀ i, IsOpen (e ⁻¹' U i) := fun i ↦ (hUo i).preimage e.continuous
  have hpre_cov : (⋃ i, e ⁻¹' U i) = univ := by
    rw [← preimage_iUnion, hUcov, preimage_univ]
  obtain ⟨V, hVo, hVU, hVcov, hord⟩ := h m (fun i ↦ e ⁻¹' U i) hpre_open hpre_cov
  refine ⟨fun i ↦ e '' V i, fun i ↦ e.isOpenMap _ (hVo i), ?_, ?_, ?_⟩
  · intro i y hy
    rcases hy with ⟨x, hx, rfl⟩
    exact hVU i hx
  · ext y
    simp only [mem_iUnion, mem_image, mem_univ, iff_true]
    have hx : e.symm y ∈ ⋃ i, V i := by rw [hVcov]; trivial
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact ⟨i, e.symm y, hi, e.apply_symm_apply y⟩
  · intro y
    have heq : {i : Fin m | y ∈ e '' V i} = {i : Fin m | e.symm y ∈ V i} := by
      ext i
      simp only [mem_ofPred_eq, mem_image]
      refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ by simpa using hx, ?_⟩
      exact fun h ↦ ⟨e.symm y, h, e.apply_symm_apply y⟩
    rw [heq]
    exact hord (e.symm y)

/-- `DimAtMostOneSpace` is a topological invariant. -/
theorem dimAtMostOneSpace_iff (e : X ≃ₜ Y) :
    DimAtMostOneSpace X ↔ DimAtMostOneSpace Y :=
  ⟨fun ⟨h⟩ ↦ ⟨coveringDimLe_of_homeomorph e h⟩,
   fun ⟨h⟩ ↦ ⟨coveringDimLe_of_homeomorph e.symm h⟩⟩

/-- `FiniteDimensionalSpace` is a topological invariant. -/
theorem finiteDimensionalSpace_iff (e : X ≃ₜ Y) :
    FiniteDimensionalSpace X ↔ FiniteDimensionalSpace Y :=
  ⟨fun ⟨n, h⟩ ↦ ⟨n, coveringDimLe_of_homeomorph e h⟩,
   fun ⟨n, h⟩ ↦ ⟨n, coveringDimLe_of_homeomorph e.symm h⟩⟩

/-- `CountableDimensionalSpace` is preserved by homeomorphisms. -/
theorem countableDimensionalSpace_of_homeomorph (e : X ≃ₜ Y) [CountableDimensionalSpace X] :
    CountableDimensionalSpace Y := by
  obtain ⟨A, hAcov, hAzd⟩ := CountableDimensionalSpace.out (X := X)
  refine ⟨fun n ↦ e '' A n, ?_, fun n ↦ ?_⟩
  · rw [← image_iUnion, hAcov, image_univ, e.surjective.range_eq]
  · have _ : ZeroDimensionalSpace (A n) := hAzd n
    have hmem : ∀ y : { y // y ∈ e '' A n }, e.symm y.val ∈ A n := fun y ↦ by
      rcases y.property with ⟨x, hx, hxy⟩
      simpa [← hxy] using hx
    let en : A n ≃ₜ (e '' A n) :=
      { toFun := fun x ↦ ⟨e x.val, ⟨x.val, x.property, rfl⟩⟩
        invFun := fun y ↦ ⟨e.symm y.val, hmem y⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val)
        continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk hmem }
    exact (zeroDimensionalSpace_iff en).1 inferInstance

/-- `CountableDimensionalSpace` is a topological invariant. -/
theorem countableDimensionalSpace_iff (e : X ≃ₜ Y) :
    CountableDimensionalSpace X ↔ CountableDimensionalSpace Y :=
  ⟨fun _ ↦ countableDimensionalSpace_of_homeomorph e,
   fun _ ↦ countableDimensionalSpace_of_homeomorph e.symm⟩

/-- `WeaklyInfiniteDimensionalSpace` is preserved by homeomorphisms. -/
theorem weaklyInfiniteDimensionalSpace_of_homeomorph (e : X ≃ₜ Y)
    [WeaklyInfiniteDimensionalSpace X] :
    WeaklyInfiniteDimensionalSpace Y := by
  refine ⟨fun A B hAB ↦ ?_⟩
  have hpre : ∀ n, IsClosed (e ⁻¹' A n) ∧ IsClosed (e ⁻¹' B n) ∧
      Disjoint (e ⁻¹' A n) (e ⁻¹' B n) := fun n ↦
    ⟨(hAB n).1.preimage e.continuous, (hAB n).2.1.preimage e.continuous,
     (hAB n).2.2.preimage e⟩
  obtain ⟨L, hLpart, hLempty⟩ := WeaklyInfiniteDimensionalSpace.out _ _ hpre
  refine ⟨fun n ↦ e '' L n, fun n ↦ ?_, ?_⟩
  · obtain ⟨hLc, U, V, hUo, hVo, hUV, hAU, hBV, hUVL⟩ := hLpart n
    refine ⟨e.isClosedMap _ hLc, e '' U, e '' V, e.isOpenMap _ hUo, e.isOpenMap _ hVo,
      disjoint_image_of_injective e.injective hUV, ?_, ?_, ?_⟩
    · rintro y hy
      exact ⟨e.symm y, hAU (by simpa using hy), e.apply_symm_apply y⟩
    · rintro y hy
      exact ⟨e.symm y, hBV (by simpa using hy), e.apply_symm_apply y⟩
    · rw [← image_union, hUVL, image_compl_eq e.bijective]
  · rw [← image_iInter e.bijective, hLempty, image_empty]

/-- `WeaklyInfiniteDimensionalSpace` is a topological invariant. -/
theorem weaklyInfiniteDimensionalSpace_iff (e : X ≃ₜ Y) :
    WeaklyInfiniteDimensionalSpace X ↔ WeaklyInfiniteDimensionalSpace Y :=
  ⟨fun _ ↦ weaklyInfiniteDimensionalSpace_of_homeomorph e,
   fun _ ↦ weaklyInfiniteDimensionalSpace_of_homeomorph e.symm⟩

end Homeomorph

end TopologyByExample
