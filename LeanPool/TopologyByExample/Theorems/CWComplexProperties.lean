/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.HomeomorphContinuousMap
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.CWComplex.Classical.Basic
public import Mathlib.Topology.Homotopy.HSpaces
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import LeanPool.TopologyByExample.Prelude
public import LeanPool.TopologyByExample.Theorems.HomeomorphInvariance

/-!
# CW-complex and algebraic topology properties

This file defines the ambient property `TopologyByExample.CWComplexSpace` and thirteen algebraic
topology properties (joining Mathlib's `ContractibleSpace` and `SimplyConnectedSpace` and our
existing topological and homeomorphism-group properties to form the connected CW-complexes study),
together with their invariance under homeomorphism across arbitrary universes:

* `TopologyByExample.CWComplexSpace`: Hausdorff space admitting a classical CW-complex structure.
* `TopologyByExample.AbelianFundamentalGroupSpace`: `π₁(X, x)` is abelian for every `x : X`.
* `TopologyByExample.FiniteFundamentalGroupSpace`: `π₁(X, x)` is finite for every `x : X`.
* `TopologyByExample.FinitelyGeneratedFundamentalGroupSpace`: `π₁(X, x)` is finitely generated for
  every `x : X`.
* `TopologyByExample.TorsionFreeFundamentalGroupSpace`: `π₁(X, x)` is torsion-free for every
  `x : X`.
* `TopologyByExample.AsphericalSpace`: `π_n(X, x)` is trivial for every `n ≥ 2` and `x : X`.
* `TopologyByExample.AdmitsHSpaceStructure`: `X` admits an H-space structure
  (`Nonempty (HSpace X)`).
* `TopologyByExample.AcyclicSpace`: reduced integral singular homology vanishes
  (`PathConnectedSpace` and `H_n(X; ℤ) = 0` for all `n ≥ 1`).
* `TopologyByExample.RationallyAcyclicSpace`: reduced rational singular homology vanishes
  (`PathConnectedSpace` and `H_n(X; ℚ) = 0` for all `n ≥ 1`).
* `TopologyByExample.TrivialFirstHomologySpace`: `H_1(X; ℤ) = 0`.
* `TopologyByExample.TorsionFreeHomologySpace`: `H_n(X; ℤ)` is torsion-free for every `n : ℕ`.
* `TopologyByExample.FinitelyGeneratedHomologySpace`: `H_n(X; ℤ)` vanishes in sufficiently high
  degrees and is finitely generated in every degree.
* `TopologyByExample.EulerCharacteristicZeroSpace`: `H_n(X; ℚ)` vanishes in sufficiently high
  degrees, is finite-dimensional in every degree, and has alternating dimension sum `0`.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Function CategoryTheory Limits AlgebraicTopology
open scoped unitInterval

namespace TopologyByExample

universe u v

/-! ### Singular homology wrapper -/

/-- The `n`-th singular homology of `X` with coefficients in a commutative ring `R : Type`,
constructed via Mathlib's `AlgebraicTopology.singularHomologyFunctor` in `ModuleCat.{u} R`. -/
abbrev SingularHomology (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] (n : ℕ) :
    ModuleCat.{u} R :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj
    (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)

/-! ### Definitions -/

/-- A space is a CW-complex if it is Hausdorff and admits a classical CW-complex structure on
`Set.univ`. -/
class CWComplexSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- CW-complexes are Hausdorff. -/
  t2 : T2Space X
  /-- Witness classical CW-complex structure on `Set.univ`. -/
  cw : Nonempty (Topology.CWComplex (Set.univ : Set X))

/-- A space has abelian fundamental group if `π₁(X, x)` is abelian at every basepoint `x : X`. -/
class AbelianFundamentalGroupSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Commutativity of `π₁(X, x)` at every basepoint `x`. -/
  out : ∀ (x : X) (a b : FundamentalGroup X x), a * b = b * a

/-- A space has finite fundamental group if `π₁(X, x)` is finite at every basepoint `x : X`. -/
class FiniteFundamentalGroupSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Finiteness of `π₁(X, x)` at every basepoint `x`. -/
  out : ∀ x : X, Finite (FundamentalGroup X x)

/-- A space has finitely generated fundamental group if `π₁(X, x)` is finitely generated at every
basepoint `x : X`. -/
class FinitelyGeneratedFundamentalGroupSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Finite generation of `π₁(X, x)` at every basepoint `x`. -/
  out : ∀ x : X, Group.FG (FundamentalGroup X x)

/-- A space has torsion-free fundamental group if `π₁(X, x)` has no nontrivial elements of finite
order at any basepoint `x : X`. -/
class TorsionFreeFundamentalGroupSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Torsion-freeness of `π₁(X, x)` at every basepoint `x`. -/
  out : ∀ (x : X) (g : FundamentalGroup X x) (n : ℕ), n ≠ 0 → g ^ n = 1 → g = 1

/-- A space is aspherical if all higher homotopy groups `π_n(X, x)` (`n ≥ 2`) are trivial at every
basepoint `x : X`. -/
class AsphericalSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Vanishing of `π_n(X, x)` for all `n ≥ 2` and all `x : X`. -/
  out : ∀ (x : X) (n : ℕ), 2 ≤ n → Subsingleton (HomotopyGroup.Pi n X x)

/-- A space admits an H-space structure if `HSpace X` is nonempty. -/
class AdmitsHSpaceStructure (X : Type u) [TopologicalSpace X] : Prop where
  /-- Witness H-space structure. -/
  out : Nonempty (HSpace X)

/-- A space is integrally acyclic if its reduced integral singular homology vanishes in all degrees:
equivalently, it is path-connected (so `H_0(X; ℤ) ≅ ℤ`) and `H_n(X; ℤ) = 0` for all `n ≥ 1`. -/
class AcyclicSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- `X` is nonempty and path-connected (`H_0(X; ℤ) ≅ ℤ`). -/
  pathConnected : PathConnectedSpace X
  /-- All positive-degree integral singular homology groups vanish. -/
  vanish : ∀ n : ℕ, 1 ≤ n → Subsingleton (SingularHomology ℤ X n)

/-- A space is rationally acyclic if its reduced rational singular homology vanishes in all degrees:
equivalently, it is path-connected (so `H_0(X; ℚ) ≅ ℚ`) and `H_n(X; ℚ) = 0` for all `n ≥ 1`. -/
class RationallyAcyclicSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- `X` is nonempty and path-connected (`H_0(X; ℚ) ≅ ℚ`). -/
  pathConnected : PathConnectedSpace X
  /-- All positive-degree rational singular homology groups vanish. -/
  vanish : ∀ n : ℕ, 1 ≤ n → Subsingleton (SingularHomology ℚ X n)

/-- A space has trivial first homology if `H_1(X; ℤ) = 0`. -/
class TrivialFirstHomologySpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Vanishing of `H_1(X; ℤ)`. -/
  out : Subsingleton (SingularHomology ℤ X 1)

/-- A space has torsion-free homology if `H_n(X; ℤ)` is torsion-free for every `n : ℕ`. -/
class TorsionFreeHomologySpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Torsion-freeness of `H_n(X; ℤ)` for all `n : ℕ`. -/
  out : ∀ (n : ℕ) (x : SingularHomology ℤ X n) (k : ℕ), k ≠ 0 → k • x = 0 → x = 0

/-- A space has finitely generated total homology if `H_n(X; ℤ) = 0` for all sufficiently large `n`
and `H_n(X; ℤ)` is finitely generated as a `ℤ`-module for every `n : ℕ`. -/
class FinitelyGeneratedHomologySpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Vanishing of `H_n(X; ℤ)` above some finite degree. -/
  bounded : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Subsingleton (SingularHomology ℤ X n)
  /-- Finite generation of `H_n(X; ℤ)` in every degree. -/
  fg : ∀ n : ℕ, Module.Finite ℤ (SingularHomology ℤ X n)

/-- A space has vanishing Euler characteristic if its total rational homology is finite-dimensional
(vanishes above some degree `N` and is finite-dimensional in every degree) and the alternating sum
of its rational Betti numbers equals `0`. -/
class EulerCharacteristicZeroSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Witness degree bound `N` with vanishing rational homology above `N`, finite Betti numbers,
  and alternating sum `0`. -/
  out : ∃ N : ℕ,
    (∀ n : ℕ, N ≤ n → Subsingleton (SingularHomology ℚ X n)) ∧
    (∀ n : ℕ, Module.Finite ℚ (SingularHomology ℚ X n)) ∧
    (∑ n ∈ Finset.range N, (-1 : ℤ) ^ n * (Module.finrank ℚ (SingularHomology ℚ X n) : ℤ)) = 0

/-! ### Homeomorphism invariance: CW-complexes -/

section CWInvariance

/-- Transport a classical CW-complex structure along a homeomorphism across arbitrary universes,
using disjointness of nonempty open cells to shrink the cell index types. -/
theorem cwComplexSpace_of_homeomorph {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) [hX : CWComplexSpace X] : CWComplexSpace Y := by
  have : T2Space X := hX.t2
  have : T2Space Y := e.symm.isEmbedding.t2Space
  obtain ⟨hCW⟩ := hX.cw
  let : Topology.CWComplex (Set.univ : Set X) := hCW
  refine ⟨inferInstance, ⟨?_⟩⟩
  have hsmall : ∀ n : ℕ, Small.{v} (Topology.CWComplex.cell (Set.univ : Set X) n) := fun n ↦ by
    refine small_of_injective
      (f := fun i : Topology.CWComplex.cell (Set.univ : Set X) n ↦
        e (Topology.CWComplex.map (C := (Set.univ : Set X)) n i 0)) ?_
    intro i j hij
    have h0 : Topology.CWComplex.map (C := (Set.univ : Set X)) n i 0 =
        Topology.CWComplex.map (C := (Set.univ : Set X)) n j 0 := e.injective hij
    by_contra hne
    have hdisj := hCW.pairwiseDisjoint' (Set.mem_univ (⟨n, i⟩ : Σ k, _))
      (Set.mem_univ (⟨n, j⟩ : Σ k, _)) (by intro heq; exact hne (eq_of_heq (Sigma.mk.inj heq).2))
    have h0b : (0 : Fin n → ℝ) ∈ Metric.ball (0 : Fin n → ℝ) 1 := Metric.mem_ball_self zero_lt_one
    have hi : hCW.map n i 0 ∈ hCW.map n i '' Metric.ball 0 1 := ⟨0, h0b, rfl⟩
    have hj : hCW.map n j 0 ∈ hCW.map n j '' Metric.ball 0 1 := ⟨0, h0b, rfl⟩
    exact Set.disjoint_left.mp hdisj hi (h0 ▸ hj)
  let eCell (n : ℕ) :
      hCW.cell n ≃ Shrink.{v} (hCW.cell n) :=
    @equivShrink _ (hsmall n)
  let newMap (n : ℕ) (i : Shrink.{v} (hCW.cell n)) : PartialEquiv (Fin n → ℝ) Y :=
    (hCW.map n ((eCell n).symm i)).transEquiv e.toEquiv
  exact
    { cell := fun n ↦ Shrink.{v} (hCW.cell n)
      map := newMap
      source_eq := fun n i ↦ by simp [newMap, hCW.source_eq]
      continuousOn := fun n i ↦ by
        simpa [newMap] using e.continuous.comp_continuousOn (hCW.continuousOn n ((eCell n).symm i))
      continuousOn_symm := fun n i ↦ by
        have htarget : (newMap n i).target = e '' (hCW.map n ((eCell n).symm i)).target := by
          ext y
          simp only [newMap, PartialEquiv.transEquiv_target, Set.mem_preimage, Set.mem_image]
          refine ⟨fun hy ↦ ⟨e.symm y, hy, by simp⟩, fun ⟨x, hx, hxy⟩ ↦ ?_⟩
          have : e.toEquiv.symm y = x := by
            change e.symm y = x
            rw [← hxy, e.symm_apply_apply]
          rwa [this]
        rw [htarget]
        have hmaps : Set.MapsTo e.symm (e '' (hCW.map n ((eCell n).symm i)).target)
            (hCW.map n ((eCell n).symm i)).target := by
          rintro y ⟨x, hx, rfl⟩
          simpa using hx
        have hcomp := (hCW.continuousOn_symm n ((eCell n).symm i)).comp
          e.symm.continuous.continuousOn hmaps
        exact hcomp.congr fun y _ ↦ rfl
      pairwiseDisjoint' := by
        intro ⟨n, i⟩ _ ⟨m, j⟩ _ hne
        have hne' : (⟨n, (eCell n).symm i⟩ : Σ k, hCW.cell k) ≠ ⟨m, (eCell m).symm j⟩ := by
          intro heq
          apply hne
          rcases Sigma.mk.inj_iff.mp heq with ⟨rfl, hij⟩
          congr 1
          exact (eCell n).symm.injective (eq_of_heq hij)
        have hdisj := hCW.pairwiseDisjoint' (Set.mem_univ _) (Set.mem_univ _) hne'
        change Disjoint (newMap n i '' Metric.ball 0 1) (newMap m j '' Metric.ball 0 1)
        have himg : ∀ k (c : Shrink.{v} (hCW.cell k)),
            newMap k c '' Metric.ball 0 1 =
              e '' (hCW.map k ((eCell k).symm c) '' Metric.ball 0 1) := by
          intro k c
          ext y
          simp [newMap, Set.mem_image]
        rw [himg, himg]
        exact Set.disjoint_image_of_injective e.injective hdisj
      mapsTo' := by
        intro n i
        obtain ⟨J, hJ⟩ := hCW.mapsTo' n ((eCell n).symm i)
        refine ⟨fun m ↦ (J m).map (eCell m).toEmbedding, ?_⟩
        intro v hv
        have hmem := hJ hv
        simp only [Set.mem_iUnion, exists_prop] at hmem ⊢
        obtain ⟨m, hmn, j, hj, hxj⟩ := hmem
        refine ⟨m, hmn, eCell m j, Finset.mem_map.mpr ⟨j, hj, rfl⟩, ?_⟩
        rcases hxj with ⟨w, hw, hwm⟩
        exact ⟨w, hw, by simp [newMap, hwm]⟩
      closed' := by
        intro A _ hA
        have hpre : IsClosed (e ⁻¹' A) := by
          refine hCW.closed' (e ⁻¹' A) (Set.subset_univ _) fun n j ↦ ?_
          have hEq : (e ⁻¹' A) ∩ hCW.map n j '' Metric.closedBall 0 1 =
              e ⁻¹' (A ∩ newMap n (eCell n j) '' Metric.closedBall 0 1) := by
            ext x
            simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, newMap,
              PartialEquiv.transEquiv_apply, Homeomorph.coe_toEquiv, Equiv.symm_apply_apply]
            constructor
            · rintro ⟨hxA, w, hw, rfl⟩
              exact ⟨hxA, w, hw, rfl⟩
            · rintro ⟨hxA, w, hw, heq⟩
              exact ⟨hxA, w, hw, e.injective heq⟩
          rw [hEq]
          exact (hA n (eCell n j)).preimage e.continuous
        have hAeq : A = e.symm ⁻¹' (e ⁻¹' A) := by ext y; simp
        rw [hAeq]
        exact hpre.preimage e.symm.continuous
      union' := by
        ext y
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        have hx : e.symm y ∈ (Set.univ : Set X) := Set.mem_univ _
        rw [← hCW.union'] at hx
        simp only [Set.mem_iUnion] at hx
        obtain ⟨n, j, w, hw, hwm⟩ := hx
        refine ⟨n, eCell n j, w, hw, ?_⟩
        simp [newMap, hwm] }

/-- `CWComplexSpace` is invariant under homeomorphism across arbitrary universes. -/
theorem Homeomorph.cwComplexSpace_iff {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    CWComplexSpace X ↔ CWComplexSpace Y :=
  ⟨fun _ ↦ cwComplexSpace_of_homeomorph e, fun _ ↦ cwComplexSpace_of_homeomorph e.symm⟩

end CWInvariance

/-! ### Homeomorphism invariance: fundamental group, higher homotopy, and H-spaces -/

section HomotopyInvariance

/-- A homeomorphism induces an isomorphism of fundamental groups across arbitrary universes. -/
def Homeomorph.fundamentalGroupMulEquiv {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    FundamentalGroup X x ≃* FundamentalGroup Y (e x) where
  toFun := FundamentalGroup.mapOfEq e.asContinuousMap (rfl : e.asContinuousMap x = e x)
  invFun := FundamentalGroup.mapOfEq e.symm.asContinuousMap
    (e.symm_apply_apply x : e.symm.asContinuousMap (e x) = x)
  left_inv g := by
    have h1 := FundamentalGroup.mapOfEq_apply e.asContinuousMap (rfl : e.asContinuousMap x = e x) g
    have h2 := FundamentalGroup.mapOfEq_apply e.symm.asContinuousMap
      (e.symm_apply_apply x : e.symm.asContinuousMap (e x) = x)
      (FundamentalGroup.mapOfEq e.asContinuousMap (rfl : e.asContinuousMap x = e x) g)
    change FundamentalGroup.mapOfEq e.symm.asContinuousMap
      (e.symm_apply_apply x : e.symm.asContinuousMap (e x) = x)
      (FundamentalGroup.mapOfEq e.asContinuousMap (rfl : e.asContinuousMap x = e x) g) = g
    rw [h2, h1]
    rcases g with ⟨p⟩
    refine Quotient.inductionOn p fun γ ↦ ?_
    apply congrArg End.of
    apply Quotient.sound
    exact ⟨(Path.Homotopy.refl γ).cast
      (by ext t; exact (e.symm_apply_apply (γ t)).symm) rfl⟩
  right_inv g := by
    have h1 := FundamentalGroup.mapOfEq_apply e.symm.asContinuousMap
      (e.symm_apply_apply x : e.symm.asContinuousMap (e x) = x) g
    have h2 := FundamentalGroup.mapOfEq_apply e.asContinuousMap (rfl : e.asContinuousMap x = e x)
      (FundamentalGroup.mapOfEq e.symm.asContinuousMap
        (e.symm_apply_apply x : e.symm.asContinuousMap (e x) = x) g)
    change FundamentalGroup.mapOfEq e.asContinuousMap (rfl : e.asContinuousMap x = e x)
      (FundamentalGroup.mapOfEq e.symm.asContinuousMap
        (e.symm_apply_apply x : e.symm.asContinuousMap (e x) = x) g) = g
    rw [h2, h1]
    rcases g with ⟨p⟩
    refine Quotient.inductionOn p fun γ ↦ ?_
    apply congrArg End.of
    apply Quotient.sound
    exact ⟨(Path.Homotopy.refl γ).cast
      (by ext t; exact (e.apply_symm_apply (γ t)).symm) rfl⟩
  map_mul' g₁ g₂ :=
    map_mul (FundamentalGroup.mapOfEq e.asContinuousMap (rfl : e.asContinuousMap x = e x)) g₁ g₂

/-- `SimplyConnectedSpace` is invariant under homeomorphism across arbitrary universes. -/
theorem Homeomorph.simplyConnectedSpace_iff {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    SimplyConnectedSpace X ↔ SimplyConnectedSpace Y :=
  e.toHomotopyEquiv.simplyConnectedSpace_iff

/-- Transport `AbelianFundamentalGroupSpace` along a homeomorphism. -/
theorem abelianFundamentalGroupSpace_of_homeomorph {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    [hX : AbelianFundamentalGroupSpace X] : AbelianFundamentalGroupSpace Y := by
  refine ⟨fun y a b ↦ ?_⟩
  let φ := Homeomorph.fundamentalGroupMulEquiv e.symm y
  apply φ.injective
  rw [map_mul, map_mul]
  exact hX.out (e.symm y) (φ a) (φ b)

/-- `AbelianFundamentalGroupSpace` is invariant under homeomorphism across arbitrary universes. -/
theorem Homeomorph.abelianFundamentalGroupSpace_iff {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    AbelianFundamentalGroupSpace X ↔ AbelianFundamentalGroupSpace Y :=
  ⟨fun _ ↦ abelianFundamentalGroupSpace_of_homeomorph e,
   fun _ ↦ abelianFundamentalGroupSpace_of_homeomorph e.symm⟩

/-- Transport `FiniteFundamentalGroupSpace` along a homeomorphism. -/
theorem finiteFundamentalGroupSpace_of_homeomorph {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    [hX : FiniteFundamentalGroupSpace X] : FiniteFundamentalGroupSpace Y := by
  refine ⟨fun y ↦ ?_⟩
  have := hX.out (e.symm y)
  exact Finite.of_equiv _ (Homeomorph.fundamentalGroupMulEquiv e.symm y).toEquiv.symm

/-- `FiniteFundamentalGroupSpace` is invariant under homeomorphism across arbitrary universes. -/
theorem Homeomorph.finiteFundamentalGroupSpace_iff {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    FiniteFundamentalGroupSpace X ↔ FiniteFundamentalGroupSpace Y :=
  ⟨fun _ ↦ finiteFundamentalGroupSpace_of_homeomorph e,
   fun _ ↦ finiteFundamentalGroupSpace_of_homeomorph e.symm⟩

/-- Transport `FinitelyGeneratedFundamentalGroupSpace` along a homeomorphism. -/
theorem finitelyGeneratedFundamentalGroupSpace_of_homeomorph {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    [hX : FinitelyGeneratedFundamentalGroupSpace X] :
    FinitelyGeneratedFundamentalGroupSpace Y := by
  refine ⟨fun y ↦ ?_⟩
  have := hX.out (e.symm y)
  let φ := (Homeomorph.fundamentalGroupMulEquiv e.symm y).symm
  exact Group.fg_of_surjective (f := φ.toMonoidHom) φ.surjective

/-- `FinitelyGeneratedFundamentalGroupSpace` is invariant under homeomorphism across arbitrary
universes. -/
theorem Homeomorph.finitelyGeneratedFundamentalGroupSpace_iff {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    FinitelyGeneratedFundamentalGroupSpace X ↔ FinitelyGeneratedFundamentalGroupSpace Y :=
  ⟨fun _ ↦ finitelyGeneratedFundamentalGroupSpace_of_homeomorph e,
   fun _ ↦ finitelyGeneratedFundamentalGroupSpace_of_homeomorph e.symm⟩

/-- Transport `TorsionFreeFundamentalGroupSpace` along a homeomorphism. -/
theorem torsionFreeFundamentalGroupSpace_of_homeomorph {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    [hX : TorsionFreeFundamentalGroupSpace X] : TorsionFreeFundamentalGroupSpace Y := by
  refine ⟨fun y g n hn hgn ↦ ?_⟩
  let φ := Homeomorph.fundamentalGroupMulEquiv e.symm y
  apply φ.injective
  rw [map_one]
  refine hX.out (e.symm y) (φ g) n hn ?_
  rw [← map_pow, hgn, map_one]

/-- `TorsionFreeFundamentalGroupSpace` is invariant under homeomorphism across arbitrary
universes. -/
theorem Homeomorph.torsionFreeFundamentalGroupSpace_iff {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    TorsionFreeFundamentalGroupSpace X ↔ TorsionFreeFundamentalGroupSpace Y :=
  ⟨fun _ ↦ torsionFreeFundamentalGroupSpace_of_homeomorph e,
   fun _ ↦ torsionFreeFundamentalGroupSpace_of_homeomorph e.symm⟩

/-- A homeomorphism induces a bijection of `n`-th homotopy groups across arbitrary universes. -/
def Homeomorph.homotopyGroupEquiv {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (n : ℕ) (x : X) :
    HomotopyGroup.Pi n X x ≃ HomotopyGroup.Pi n Y (e x) where
  toFun := Quotient.map'
    (fun f ↦ ⟨e.asContinuousMap.comp f.val, fun t ht ↦ by simp [f.property t ht]⟩)
    (fun f g ⟨H⟩ ↦ ⟨{
      toContinuousMap := e.asContinuousMap.comp H.toContinuousMap
      map_zero_left := fun t ↦ by simp
      map_one_left := fun t ↦ by simp
      prop' := fun s t ht ↦ by
        change e (H (s, t)) = e (f t)
        exact congrArg e (H.prop' s t ht)
    }⟩)
  invFun := Quotient.map'
    (fun f ↦ ⟨e.symm.asContinuousMap.comp f.val, fun t ht ↦ by simp [f.property t ht]⟩)
    (fun f g ⟨H⟩ ↦ ⟨{
      toContinuousMap := e.symm.asContinuousMap.comp H.toContinuousMap
      map_zero_left := fun t ↦ by simp
      map_one_left := fun t ↦ by simp
      prop' := fun s t ht ↦ by
        change e.symm (H (s, t)) = e.symm (f t)
        exact congrArg e.symm (H.prop' s t ht)
    }⟩)
  left_inv q := by
    refine Quotient.inductionOn q fun f ↦ ?_
    apply Quotient.sound
    refine ⟨{
      toContinuousMap := ContinuousMap.comp f.val ContinuousMap.snd
      map_zero_left := fun t ↦ by simp
      map_one_left := fun t ↦ by simp
      prop' := fun s t ht ↦ by
        change f t = e.symm (e (f t))
        simp
    }⟩
  right_inv q := by
    refine Quotient.inductionOn q fun f ↦ ?_
    apply Quotient.sound
    refine ⟨{
      toContinuousMap := ContinuousMap.comp f.val ContinuousMap.snd
      map_zero_left := fun t ↦ by simp
      map_one_left := fun t ↦ by simp
      prop' := fun s t ht ↦ by
        change f t = e (e.symm (f t))
        simp
    }⟩

/-- Transport `AsphericalSpace` along a homeomorphism. -/
theorem asphericalSpace_of_homeomorph {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    [hX : AsphericalSpace X] : AsphericalSpace Y := by
  refine ⟨fun y n hn ↦ ?_⟩
  have := hX.out (e.symm y) n hn
  exact (Homeomorph.homotopyGroupEquiv e.symm n y).subsingleton

/-- `AsphericalSpace` is invariant under homeomorphism across arbitrary universes. -/
theorem Homeomorph.asphericalSpace_iff {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    AsphericalSpace X ↔ AsphericalSpace Y :=
  ⟨fun _ ↦ asphericalSpace_of_homeomorph e, fun _ ↦ asphericalSpace_of_homeomorph e.symm⟩

/-- Transport `AdmitsHSpaceStructure` along a homeomorphism. -/
theorem admitsHSpaceStructure_of_homeomorph {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    [hX : AdmitsHSpaceStructure X] : AdmitsHSpaceStructure Y := by
  obtain ⟨⟨hA⟩⟩ := hX
  refine ⟨⟨{
    hmul := ⟨fun p ↦ e (hA.hmul (e.symm p.1, e.symm p.2)), by fun_prop⟩
    e := e hA.e
    hmul_e_e := by simp [hA.hmul_e_e]
    eHmul := {
      toContinuousMap := ⟨fun p ↦ e (hA.eHmul (p.1, e.symm p.2)), by fun_prop⟩
      map_zero_left := fun b ↦ by simp
      map_one_left := fun b ↦ by simp
      prop' := fun t b hb ↦ by
        have hb' : e.symm b = hA.e := by
          rw [Set.mem_singleton_iff] at hb
          simp [hb]
        have hrel : hA.eHmul (t, e.symm b) = hA.hmul (hA.e, e.symm b) :=
          hA.eHmul.prop' t (e.symm b) (by simpa using hb')
        exact congrArg e (by simpa [hb', hA.hmul_e_e] using hrel)
    }
    hmulE := {
      toContinuousMap := ⟨fun p ↦ e (hA.hmulE (p.1, e.symm p.2)), by fun_prop⟩
      map_zero_left := fun b ↦ by simp
      map_one_left := fun b ↦ by simp
      prop' := fun t b hb ↦ by
        have hb' : e.symm b = hA.e := by
          rw [Set.mem_singleton_iff] at hb
          simp [hb]
        have hrel : hA.hmulE (t, e.symm b) = hA.hmul (e.symm b, hA.e) :=
          hA.hmulE.prop' t (e.symm b) (by simpa using hb')
        exact congrArg e (by simpa [hb', hA.hmul_e_e] using hrel)
    }
  }⟩⟩

/-- `AdmitsHSpaceStructure` is invariant under homeomorphism across arbitrary universes. -/
theorem Homeomorph.admitsHSpaceStructure_iff {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    AdmitsHSpaceStructure X ↔ AdmitsHSpaceStructure Y :=
  ⟨fun _ ↦ admitsHSpaceStructure_of_homeomorph e,
   fun _ ↦ admitsHSpaceStructure_of_homeomorph e.symm⟩

end HomotopyInvariance

/-! ### Homeomorphism invariance: singular homology -/

section HomologyInvariance

/-- For any `u`-small discrete diagram, `ModuleCat.uliftFunctor` preserves its colimit. -/
noncomputable instance moduleCat_uliftFunctor_preservesDiscreteColimit
    (R : Type) [CommRing R] {J : Type u} (F : Discrete J ⥤ ModuleCat.{u} R) :
    PreservesColimit F (ModuleCat.uliftFunctor.{v, u} R) := by
  classical
  let eF : Discrete.functor (fun j ↦ F.obj ⟨j⟩) ≅ F := Discrete.natIso fun ⟨j⟩ ↦ Iso.refl _
  have : PreservesColimit (Discrete.functor fun j ↦ F.obj ⟨j⟩)
      (ModuleCat.uliftFunctor.{v, u} R) := by
    refine preservesColimit_of_preserves_colimit_cocone
      (ModuleCat.coproductCoconeIsColimit fun j ↦ F.obj ⟨j⟩) ?_
    refine IsColimit.mk (fun s ↦ ModuleCat.ofHom ?_) ?_ ?_
    · exact (DirectSum.toModule R J _ fun j ↦
        (s.ι.app ⟨j⟩).hom.comp
          (ULift.moduleEquiv (R := R) (M := F.obj ⟨j⟩)).symm.toLinearMap).comp
        (ULift.moduleEquiv (R := R) (M := DirectSum J fun j ↦ F.obj ⟨j⟩)).toLinearMap
    · intro s ⟨j⟩
      ext ⟨x⟩
      change ((DirectSum.toModule R J _ fun j ↦
        (s.ι.app ⟨j⟩).hom.comp
          (ULift.moduleEquiv (R := R) (M := F.obj ⟨j⟩)).symm.toLinearMap)
        (DirectSum.lof R J (fun i ↦ F.obj ⟨i⟩) j x)) = (s.ι.app ⟨j⟩).hom ⟨x⟩
      rw [DirectSum.toModule_lof]
      rfl
    · intro s m hm
      let m' : (DirectSum J fun i ↦ F.obj ⟨i⟩) →ₗ[R] s.pt :=
        m.hom.comp
          (ULift.moduleEquiv (R := R) (M := DirectSum J fun i ↦ F.obj ⟨i⟩)).symm.toLinearMap
      have hm' : m' = DirectSum.toModule R J _ fun j ↦
          (s.ι.app ⟨j⟩).hom.comp
            (ULift.moduleEquiv (R := R) (M := F.obj ⟨j⟩)).symm.toLinearMap := by
        refine DirectSum.linearMap_ext R fun j ↦ LinearMap.ext fun y ↦ ?_
        have hjm := congrArg (fun f : (ModuleCat.uliftFunctor.{v, u} R).obj (F.obj ⟨j⟩) ⟶ s.pt ↦
          f.hom (ULift.up y)) (hm ⟨j⟩)
        change m.hom (ULift.up (DirectSum.lof R J (fun i ↦ F.obj ⟨i⟩) j y)) =
          (DirectSum.toModule R J _ fun j ↦
            (s.ι.app ⟨j⟩).hom.comp
              (ULift.moduleEquiv (R := R) (M := F.obj ⟨j⟩)).symm.toLinearMap)
            (DirectSum.lof R J (fun i ↦ F.obj ⟨i⟩) j y)
        rw [DirectSum.toModule_lof]
        exact hjm
      ext ⟨x⟩
      exact LinearMap.congr_fun hm' x
  exact preservesColimit_of_iso_diagram (ModuleCat.uliftFunctor.{v, u} R) eF

/-- `ModuleCat.uliftFunctor` preserves `u`-small coproducts. -/
noncomputable instance moduleCat_uliftFunctor_preservesCoproducts
    (R : Type) [CommRing R] (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (ModuleCat.uliftFunctor.{v, u} R) where
  preservesColimit {F} := moduleCat_uliftFunctor_preservesDiscreteColimit R F

/-- Singular homology in `Type u` is linearly equivalent to singular homology of `ULift.{v} X` in
`Type (max u v)`. -/
noncomputable def singularHomologyULiftEquiv (R : Type) [CommRing R]
    (X : Type u) [TopologicalSpace X] (n : ℕ) :
    SingularHomology.{u} R X n ≃ₗ[R] SingularHomology.{max u v} R (ULift.{v} X) n := by
  let F := ModuleCat.uliftFunctor.{v, u} R
  let C₁ : ChainComplex (ModuleCat.{u} R) ℕ :=
    ((singularChainComplexFunctor (ModuleCat.{u} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)
  let C₂ : ChainComplex (ModuleCat.{max u v} R) ℕ :=
    ((singularChainComplexFunctor (ModuleCat.{max u v} R)).obj
      (ModuleCat.of R (ULift.{max u v} R))).obj (TopCat.of (ULift.{v} X))
  let R₁ : ModuleCat.{u} R := ModuleCat.of R (ULift.{u} R)
  let R₂ : ModuleCat.{max u v} R := ModuleCat.of R (ULift.{max u v} R)
  let isoR : F.obj R₁ ≅ R₂ :=
    LinearEquiv.toModuleIso
      (ULift.moduleEquiv.trans (ULift.moduleEquiv.trans ULift.moduleEquiv.symm))
  let simpEquiv (m : SimplexCategoryᵒᵖ) :
      (TopCat.toSSet.{u}.obj (TopCat.of X)).obj m ≃
        (TopCat.toSSet.{max u v}.obj (TopCat.of (ULift.{v} X))).obj m :=
    (TopCat.toSSetObjEquiv (TopCat.of X) m).trans <|
      ((Homeomorph.refl _).continuousMapCongr Homeomorph.ulift.symm).trans
        (TopCat.toSSetObjEquiv (TopCat.of (ULift.{v} X)) m).symm
  let isoObj (m : SimplexCategoryᵒᵖ) :
      F.obj (((sigmaConst.obj R₁).obj ((TopCat.toSSet.{u}.obj (TopCat.of X)).obj m))) ≅
        ((sigmaConst.obj R₂).obj
          ((TopCat.toSSet.{max u v}.obj (TopCat.of (ULift.{v} X))).obj m)) :=
    (PreservesCoproduct.iso F _).trans <|
      Sigma.mapIso (fun _ ↦ isoR) ≪≫
        Sigma.reindex (simpEquiv m) (fun _ ↦ R₂)
  let isoSimp :
      ((TopCat.toSSet.{u}.obj (TopCat.of X)) ⋙ sigmaConst.obj R₁) ⋙ F ≅
        (TopCat.toSSet.{max u v}.obj (TopCat.of (ULift.{v} X))) ⋙ sigmaConst.obj R₂ :=
    NatIso.ofComponents isoObj fun {m₁ m₂} φ ↦ by
      apply (isColimitOfPreserves F (coproductIsCoproduct _)).hom_ext
      intro ⟨sx⟩
      have hnat : simpEquiv m₂ ((TopCat.toSSet.{u}.obj (TopCat.of X)).map φ sx) =
          (TopCat.toSSet.{max u v}.obj (TopCat.of (ULift.{v} X))).map φ (simpEquiv m₁ sx) := by
        apply (TopCat.toSSetObjEquiv (TopCat.of (ULift.{v} X)) m₂).injective
        ext t
        rfl
      have hι : ∀ (m : SimplexCategoryᵒᵖ) (s : (TopCat.toSSet.{u}.obj (TopCat.of X)).obj m),
          F.map (Sigma.ι (fun _ ↦ R₁) s) ≫ (PreservesCoproduct.iso F (fun _ ↦ R₁)).hom =
            Sigma.ι (fun _ ↦ F.obj R₁) s := by
        intro m s
        rw [← cancel_mono (PreservesCoproduct.iso F (fun _ ↦ R₁)).inv, Category.assoc,
          Iso.hom_inv_id, Category.comp_id, PreservesCoproduct.inv_hom, ι_comp_sigmaComparison]
      dsimp [isoObj, sigmaConst]
      rw [← Functor.map_comp_assoc]
      simp only [Sigma.ι_comp_map', Category.id_comp]
      rw [← Category.assoc, hι, ← Category.assoc, ← Category.assoc, ← Category.assoc, hι]
      dsimp only [Sigma.mapIso]
      have hcol : ∀ (m : SimplexCategoryᵒᵖ) (s : (TopCat.toSSet.{u}.obj (TopCat.of X)).obj m),
          Sigma.ι (fun _ ↦ F.obj R₁) s ≫ (colim.mapIso (Discrete.natIso fun _ ↦ isoR)).hom =
            isoR.hom ≫ Sigma.ι (fun _ ↦ R₂) s := by
        intro m s
        exact ι_colimMap (Discrete.natIso (F := Discrete.functor fun _ ↦ F.obj R₁)
          (G := Discrete.functor fun _ ↦ R₂) fun _ ↦ isoR).hom ⟨s⟩
      have hre : ∀ (m : SimplexCategoryᵒᵖ) (s : (TopCat.toSSet.{u}.obj (TopCat.of X)).obj m),
          Sigma.ι (fun _ ↦ R₂) s ≫ (Sigma.reindex (simpEquiv m) fun _ ↦ R₂).hom =
            Sigma.ι (fun _ ↦ R₂) (simpEquiv m s) :=
        fun m s ↦ Sigma.ι_reindex_hom (simpEquiv m) (fun _ ↦ R₂) s
      rw [hcol, Category.assoc, ← Category.assoc, ← Category.assoc, hcol, Category.assoc,
        Category.assoc, hre, Category.assoc, ← Category.assoc (Sigma.ι (fun _ ↦ R₂) sx), hre,
        Sigma.ι_comp_map', Category.id_comp, hnat]
  let isoChain : (F.mapHomologicalComplex _).obj C₁ ≅ C₂ :=
    ((AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso F).app _) ≪≫
      (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{max u v} R)).mapIso isoSimp
  let isoH : F.obj (C₁.homology n) ≅ C₂.homology n :=
    ((C₁.sc n).mapHomologyIso F).symm ≪≫ HomologicalComplex.homologyMapIso isoChain n
  exact ULift.moduleEquiv.symm.trans isoH.toLinearEquiv

/-- A homeomorphism induces a linear equivalence of singular homology across arbitrary universes. -/
noncomputable def Homeomorph.singularHomologyEquiv (R : Type) [CommRing R]
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (n : ℕ) :
    SingularHomology.{u} R X n ≃ₗ[R] SingularHomology.{v} R Y n := by
  let eLift : ULift.{v} X ≃ₜ ULift.{u} Y :=
    Homeomorph.ulift.trans (e.trans Homeomorph.ulift.symm)
  let topIso : TopCat.of (ULift.{v} X) ≅ TopCat.of (ULift.{u} Y) :=
    TopCat.isoOfHomeo eLift
  let sameUnivIso :
      SingularHomology.{max u v} R (ULift.{v} X) n ≅
        SingularHomology.{max u v} R (ULift.{u} Y) n :=
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{max u v} R) n).obj
      (ModuleCat.of R (ULift.{max u v} R))).mapIso topIso
  exact (singularHomologyULiftEquiv.{u, v} R X n).trans <|
    sameUnivIso.toLinearEquiv.trans
      (singularHomologyULiftEquiv.{v, u} R Y n).symm

/-- Transport `AcyclicSpace` along a homeomorphism. -/
theorem acyclicSpace_of_homeomorph {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    [hX : AcyclicSpace X] : AcyclicSpace Y := by
  have := hX.pathConnected
  refine ⟨e.surjective.pathConnectedSpace e.continuous, fun n hn ↦ ?_⟩
  have := hX.vanish n hn
  exact (Homeomorph.singularHomologyEquiv ℤ e n).toEquiv.symm.subsingleton

/-- `AcyclicSpace` is invariant under homeomorphism across arbitrary universes. -/
theorem Homeomorph.acyclicSpace_iff {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    AcyclicSpace X ↔ AcyclicSpace Y :=
  ⟨fun _ ↦ acyclicSpace_of_homeomorph e, fun _ ↦ acyclicSpace_of_homeomorph e.symm⟩

/-- Transport `RationallyAcyclicSpace` along a homeomorphism. -/
theorem rationallyAcyclicSpace_of_homeomorph {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    [hX : RationallyAcyclicSpace X] : RationallyAcyclicSpace Y := by
  have := hX.pathConnected
  refine ⟨e.surjective.pathConnectedSpace e.continuous, fun n hn ↦ ?_⟩
  have := hX.vanish n hn
  exact (Homeomorph.singularHomologyEquiv ℚ e n).toEquiv.symm.subsingleton

/-- `RationallyAcyclicSpace` is invariant under homeomorphism across arbitrary universes. -/
theorem Homeomorph.rationallyAcyclicSpace_iff {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    RationallyAcyclicSpace X ↔ RationallyAcyclicSpace Y :=
  ⟨fun _ ↦ rationallyAcyclicSpace_of_homeomorph e,
   fun _ ↦ rationallyAcyclicSpace_of_homeomorph e.symm⟩

/-- Transport `TrivialFirstHomologySpace` along a homeomorphism. -/
theorem trivialFirstHomologySpace_of_homeomorph {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    [hX : TrivialFirstHomologySpace X] : TrivialFirstHomologySpace Y := by
  have := hX.out
  exact ⟨(Homeomorph.singularHomologyEquiv ℤ e 1).toEquiv.symm.subsingleton⟩

/-- `TrivialFirstHomologySpace` is invariant under homeomorphism across arbitrary universes. -/
theorem Homeomorph.trivialFirstHomologySpace_iff {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    TrivialFirstHomologySpace X ↔ TrivialFirstHomologySpace Y :=
  ⟨fun _ ↦ trivialFirstHomologySpace_of_homeomorph e,
   fun _ ↦ trivialFirstHomologySpace_of_homeomorph e.symm⟩

/-- Transport `TorsionFreeHomologySpace` along a homeomorphism. -/
theorem torsionFreeHomologySpace_of_homeomorph {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    [hX : TorsionFreeHomologySpace X] : TorsionFreeHomologySpace Y := by
  refine ⟨fun n y k hk hky ↦ ?_⟩
  let φ := (Homeomorph.singularHomologyEquiv ℤ e n).symm
  apply φ.injective
  rw [map_zero]
  refine hX.out n (φ y) k hk ?_
  rw [← map_nsmul, hky, map_zero]

/-- `TorsionFreeHomologySpace` is invariant under homeomorphism across arbitrary universes. -/
theorem Homeomorph.torsionFreeHomologySpace_iff {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    TorsionFreeHomologySpace X ↔ TorsionFreeHomologySpace Y :=
  ⟨fun _ ↦ torsionFreeHomologySpace_of_homeomorph e,
   fun _ ↦ torsionFreeHomologySpace_of_homeomorph e.symm⟩

/-- Transport `FinitelyGeneratedHomologySpace` along a homeomorphism. -/
theorem finitelyGeneratedHomologySpace_of_homeomorph {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    [hX : FinitelyGeneratedHomologySpace X] : FinitelyGeneratedHomologySpace Y := by
  obtain ⟨N, hN⟩ := hX.bounded
  refine ⟨⟨N, fun n hn ↦ ?_⟩, fun n ↦ ?_⟩
  · have := hN n hn
    exact (Homeomorph.singularHomologyEquiv ℤ e n).toEquiv.symm.subsingleton
  · have := hX.fg n
    exact Module.Finite.equiv (Homeomorph.singularHomologyEquiv ℤ e n)

/-- `FinitelyGeneratedHomologySpace` is invariant under homeomorphism across arbitrary universes. -/
theorem Homeomorph.finitelyGeneratedHomologySpace_iff {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    FinitelyGeneratedHomologySpace X ↔ FinitelyGeneratedHomologySpace Y :=
  ⟨fun _ ↦ finitelyGeneratedHomologySpace_of_homeomorph e,
   fun _ ↦ finitelyGeneratedHomologySpace_of_homeomorph e.symm⟩

/-- Transport `EulerCharacteristicZeroSpace` along a homeomorphism. -/
theorem eulerCharacteristicZeroSpace_of_homeomorph {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    [hX : EulerCharacteristicZeroSpace X] : EulerCharacteristicZeroSpace Y := by
  obtain ⟨N, hvan, hfin, hsum⟩ := hX.out
  refine ⟨N, fun n hn ↦ ?_, fun n ↦ ?_, ?_⟩
  · have := hvan n hn
    exact (Homeomorph.singularHomologyEquiv ℚ e n).toEquiv.symm.subsingleton
  · have := hfin n
    exact Module.Finite.equiv (Homeomorph.singularHomologyEquiv ℚ e n)
  · rw [← hsum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [(Homeomorph.singularHomologyEquiv ℚ e n).finrank_eq]

/-- `EulerCharacteristicZeroSpace` is invariant under homeomorphism across arbitrary universes. -/
theorem Homeomorph.eulerCharacteristicZeroSpace_iff {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    EulerCharacteristicZeroSpace X ↔ EulerCharacteristicZeroSpace Y :=
  ⟨fun _ ↦ eulerCharacteristicZeroSpace_of_homeomorph e,
   fun _ ↦ eulerCharacteristicZeroSpace_of_homeomorph e.symm⟩

end HomologyInvariance

end TopologyByExample
