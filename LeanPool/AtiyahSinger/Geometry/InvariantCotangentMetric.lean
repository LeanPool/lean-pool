/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.InvariantCotangentMetricOfCompactAction

/-!
# Invariant smooth metrics on the original cotangent bundle

Public module ID: M1283.

A compact Hausdorff group with a smooth model, acting
smoothly on a Hausdorff second-countable finite-dimensional manifold, admits
an invariant smooth metric on its original cotangent bundle. The conclusion fixes
the existing inverse-differential lift and the native Riemannian metric type;
it does not replace the cotangent topology or choose a new fiber norm.

This is the real cotangent version of the compact-group averaging in SG III.9,
pp.211--214. It supplies invariant radial coordinates for the equivariant
extension of III.13 Lemma 13.3. The precise native-bundle formulation is a
standard supplement, not a separately numbered theorem in the book.
The base need not be compact. Smoothness of group inversion is unnecessary:
the given jointly smooth action already gives the smooth cotangent lift.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle MeasureTheory Set
open scoped Manifold ContDiff Topology

variable {V HG : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace HG]
  (IG : ModelWithCorners ℝ V HG)
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [hTG : T2Space G] [hCG : CompactSpace G] [ChartedSpace HG G]
  [hG : IsManifold IG ∞ G]
  {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [hM : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [hT : T2Space M] [hS : SecondCountableTopology M]
  [MulAction G M] [ContinuousSMul G M]
  [ContMDiffSMul IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G M]


include hTG hCG hG hM hT hS in
omit hTG in
/-- A smooth cotangent metric invariant under the given original inverse-differential action. -/
theorem exists_invariant_smoothCotangentMetric :
    ∃ h : SmoothCotangentMetric (n := n) (M := M),
      ∀ (g : G) (x : M) (ξ η : CotangentFiber (n := n) x),
        h.inner (g • x)
            (cotangentDiffeomorphMap
              (Diffeomorph.smul (M := M) IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ g)
              ⟨x, ξ⟩).snd
            (cotangentDiffeomorphMap
              (Diffeomorph.smul (M := M) IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ g)
              ⟨x, η⟩).snd = h.inner x ξ η :=
  exists_invariant_smoothCotangentMetric_of_compact_action IG

end AtiyahSinger
