/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.SmoothBundleMapContinuity
public import LeanPool.AtiyahSinger.Geometry.SmoothBundlePullback
public import LeanPool.AtiyahSinger.Geometry.SmoothFiniteComplexBundle
public import LeanPool.AtiyahSinger.Topology.BundlePullback

/-!
# The actual bundle isomorphism along a base map into an open subset

Public module ID: M1318.

A continuous base map into an open subset and a smooth fiberwise linear
equivalence give a continuous isomorphism to the single pullback along
the composed base map. Native model retyping and pullback associativity
preserve every fiber vector. This supplies the bundle comparison used
in relative compact-support symbol excision.
-/

@[expose] public noncomputable section
namespace AtiyahSinger

open Bundle ComplexBundle TopologicalSpace
open scoped Manifold ContDiff

variable {n m : ℕ} {O M : Type*}
  [TopologicalSpace O] [ChartedSpace (EuclideanSpace ℝ (Fin n)) O]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]

/-- A native smooth fiber comparison induces the same isomorphism over the actual base map. -/
theorem IsSmoothBundleMap.exists_iso_openEmbedding
    (E : SmoothFiniteComplexBundle (n := n) O)
    (G : SmoothFiniteComplexBundle (n := m) M) (U : Opens M)
    (e : C(O, U)) (a : ∀ x : O, E.Fiber x ≃ₗ[ℂ] G.Fiber (e x).val)
    (ha : IsSmoothBundleMap (n := n) (r := E.rank) (q := G.rank)
      (E := E.Fiber)
      (F := (e : O → U) *ᵖ ((ContinuousMap.subtypeVal (U : Set M) : U → M) *ᵖ G.Fiber))
      (fun x ↦ (a x).toLinearMap)) :
    letI := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin G.rank)) G.Fiber
    ∃ b : Iso E.Fiber
        (((ContinuousMap.subtypeVal (U : Set M)).comp e : O → M) *ᵖ G.Fiber),
      ∀ (x : O) (v : E.Fiber x), b.linearEquiv x v = a x v := by
  let := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin G.rank)) G.Fiber
  let i : C(U, M) := ContinuousMap.subtypeVal (U : Set M)
  let GU := (i : U → M) *ᵖ G.Fiber
  let GO := (e : O → U) *ᵖ GU
  let tU : TopologicalSpace (TotalSpace Unit GU) :=
    @Pullback.TotalSpace.topologicalSpace M Unit G.Fiber U (i : U → M) _
      (modelTopology (EuclideanSpace ℂ (Fin G.rank)) G.Fiber)
  let t : TopologicalSpace (TotalSpace Unit GO) :=
    @Pullback.TotalSpace.topologicalSpace U Unit GU O (e : O → U) _ tU
  have ht : modelTopology (EuclideanSpace ℂ (Fin G.rank)) GO = t := by
    simp only [modelTopology, pullbackTotalSpaceTopology_eq,
      induced_inf, induced_compose, t, tU, modelTopology]
    rfl
  let V := EuclideanSpace ℂ (Fin G.rank)
  let : ∀ u : U, NormedAddCommGroup (GU u) :=
    fun u ↦ inferInstanceAs (NormedAddCommGroup (G.Fiber (i u)))
  let : ∀ u : U, NormedSpace ℂ (GU u) :=
    fun u ↦ inferInstanceAs (NormedSpace ℂ (G.Fiber (i u)))
  let : ∀ x : O, NormedAddCommGroup (GO x) :=
    fun x ↦ inferInstanceAs (NormedAddCommGroup (GU (e x)))
  let : ∀ x : O, NormedSpace ℂ (GO x) :=
    fun x ↦ inferInstanceAs (NormedSpace ℂ (GU (e x)))
  let : VectorBundle ℂ V GU := VectorBundle.pullback (𝕜 := ℂ) (F := V) (E := G.Fiber) i
  let bundle : VectorBundle ℂ V GO := VectorBundle.pullback (𝕜 := ℂ) (F := V) (E := GU) e
  -- Only the topology presentation changes; the original fiber equivalences are retained.
  have h := @IsSmoothBundleMap.exists_iso n E.rank G.rank O _ _ E.Fiber GO
    _ _ _ _ _ _ _ _ _ bundle a ha
  change letI := modelTopology (EuclideanSpace ℂ (Fin G.rank)) GO;
    ∃ b : Iso E.Fiber GO, ∀ x v, b.linearEquiv x v = a x v at h
  rw [ht] at h
  obtain ⟨b, hb⟩ := h
  refine ⟨b.trans (pullbackCompIso (E := G.Fiber) i e), ?_⟩
  intro x v
  change (pullbackCompIso (E := G.Fiber) i e).linearEquiv x (b.linearEquiv x v) = a x v
  exact (pullbackCompIso_apply (E := G.Fiber) i e x (b.linearEquiv x v)).trans (hb x v)

end AtiyahSinger
