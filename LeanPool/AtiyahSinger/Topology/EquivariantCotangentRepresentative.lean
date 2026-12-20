/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.CotangentSupport
public import LeanPool.AtiyahSinger.Geometry.EquivariantCotangentRadial
public import LeanPool.AtiyahSinger.Geometry.InvariantCotangentMetric
public import LeanPool.AtiyahSinger.Topology.EquivariantBundleHomotopy
import LeanPool.AtiyahSinger.Topology.EquivariantCotangentStabilization
public import LeanPool.AtiyahSinger.Topology.EquivariantSupportTripleKZero
import LeanPool.AtiyahSinger.Topology.EquivariantSupportTripleCongr

import LeanPool.AtiyahSinger.Topology.RealBundleSupport
import LeanPool.AtiyahSinger.Topology.SupportTripleTransport

/-!
# Equivariant homogeneous representatives on the original cotangent space

Public module ID: M1776.

Every original equivariant support K class over the cotangent space of a
compact smooth manifold has a continuous degree-zero representative whose
bundles are actual projection pullbacks. The base bundles retain locally
finite, possibly varying ranks, and the boundary is defined off exactly the
zero section. The same pulled actions certify its class in the original
equivariant support group, not merely its image after forgetting the action.

This is the compact-base equivariant extension of SG III.13 Lemma 13.3,
pp.245--246. The book states the ordinary result for a more general real
bundle and a finite-topological-type base. The original equivariant triple
framework is ASI I Section 2. Equivariant homotopy invariance and invariant
metric averaging supply the additional constructions here. The full
equivariant radial statement is an explicit project supplement; the ordinary
lemma alone does not establish it.

The fiber contraction is used only to compare actual bundles. It need not
be proper, and no compact-support K pullback along it is used. Compactness
of the base makes the zero section and one uniform invariant disk compact.
No smoothness of the resulting complex bundles or boundary is asserted.
The proof retains the actual zero-section bundle comparisons and the invariant
radial boundary homotopy on those same pullbacks.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle
open scoped Manifold ContDiff

variable {V HG : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [hDim : FiniteDimensional ℝ V]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ V HG)
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [ChartedSpace HG G] [hG : IsManifold IG ∞ G]
  [hGC : CompactSpace G] [hGT : T2Space G]
  {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [hM : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [hT : T2Space M] [hSC : SecondCountableTopology M] [hC : CompactSpace M]
  [MulAction G M] [ContinuousSMul G M]
  [hAction : ContMDiffSMul IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G M]

attribute [local instance] t2Space_cotangent locallyCompactSpace_cotangent isFiniteRank_pullback

include hG hGC hGT hM hT hSC hC hAction

-- Retain the actual nested pullbacks throughout contraction and class transport.
omit hDim in
/-- Every original equivariant cotangent K class has a degree-zero pullback representative. -/
theorem exists_equivariant_homogeneous_cotangent_representative :
    letI := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
    letI := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
    letI : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
      ContMDiffSMul.continuousSMul (I := IG)
        (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
    ∀ z : EquivariantSupportTripleKZero G (CotangentTotalSpace (n := n) (M := M)),
      ∃ E F : FiniteBundle M,
        ∃ (ρE : EquivariantStructure G E.Fiber) (ρF : EquivariantStructure G F.Fiber),
          ∃ a : CompactSupportTriple
            ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ E.Fiber)
            ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ F.Fiber),
            ∃ ha : a.IsEquivariant
              (ρE.pullback cotangentProjection (fun _ _ ↦ rfl))
              (ρF.pullback cotangentProjection (fun _ _ ↦ rfl)),
              a.control = cotangentZeroSet ∧
              (∀ (x : M) (ξ : CotangentFiber (n := n) x) (t : ℝ), 0 < t →
                ∀ (hξ : (⟨x, ξ⟩ : CotangentTotalSpace) ∈ a.controlᶜ)
                  (htξ : (⟨x, t • ξ⟩ : CotangentTotalSpace) ∈ a.controlᶜ),
                  a.boundary.linearEquiv ⟨⟨x, t • ξ⟩, htξ⟩ =
                    a.boundary.linearEquiv ⟨⟨x, ξ⟩, hξ⟩) ∧
              (EquivariantSupportBundleTriple.ofBoundary
                (E.pullback cotangentProjection) (F.pullback cotangentProjection) a
                (ρE.pullback cotangentProjection (fun _ _ ↦ rfl))
                (ρF.pullback cotangentProjection (fun _ _ ↦ rfl)) ha).kZeroClass = z :=
  by
  classical
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
  let := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
  let : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
    ContMDiffSMul.continuousSMul (I := IG)
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
  intro z
  let Z := CotangentTotalSpace (n := n) (M := M)
  let C := CotangentModel n
  let W := CotangentFiber (n := n) (M := M)
  let πV := cotangentProjection (n := n) (M := M)
  let z₀ : C(M, Z) := ⟨cotangentZeroSection, continuous_cotangentZeroSection⟩
  let : RealBundle.IsFiniteRank C W := RealBundle.isFiniteRank_of_vectorBundle C W
  let : SecondCountableTopology Z := RealBundle.secondCountableTopology_totalSpace C W
  let : ParacompactSpace Z := inferInstance
  have hz₀ (g : G) (x : M) : z₀ (g • x) = g • z₀ x := by
    rfl
  have hπ (g : G) (v : Z) : πV (g • v) = g • πV v := rfl
  obtain ⟨a, ha⟩ := equivariantSupportBundleTriple_kZeroClass_surjective (G := G) z
  let sourceComparison :=
    exists_equivariant_cotangent_zeroSection_iso IG a.1.source a.2.sourceAction
  let targetComparison :=
    exists_equivariant_cotangent_zeroSection_iso IG a.1.target a.2.targetAction
  let e := sourceComparison.choose
  let f := targetComparison.choose
  have he := sourceComparison.choose_spec
  have hf := targetComparison.choose_spec
  let E := a.1.source.pullback z₀
  let F := a.1.target.pullback z₀
  let ρE := a.2.sourceAction.pullback z₀ hz₀
  let ρF := a.2.targetAction.pullback z₀ hz₀
  let σE := ρE.pullback πV hπ
  let σF := ρF.pullback πV hπ
  let a' := a.1.datum.congr e f
  let transport := a.exists_equivariant_congr
    (E.pullback πV) (F.pullback πV) σE σF e f he hf
  let ha' := transport.choose
  have hA := transport.choose_spec
  -- Normalize the same transported boundary, and retain its fixed-action homotopy witness.
  obtain ⟨b, hb, hzero, hhom, Hrad⟩ :=
    exists_equivariant_radial_cotangent_representative IG E F ρE ρF a' ha'
  refine ⟨E, F, ρE, ρF, b, hb, hzero, hhom, ?_⟩
  exact (equivariantSupportBundleTriple_kZeroClass_eq_of_homotopic
    (E.pullback πV) (F.pullback πV) σE σF a' b ha' hb Hrad).symm.trans (hA.trans ha)

end AtiyahSinger
