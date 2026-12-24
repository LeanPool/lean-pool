/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.EquivariantClopenAnalyticIndex
public import LeanPool.AtiyahSinger.Topology.EquivariantCotangentClopenExtension

/-!
# The full index of a native clopen cotangent extension

Public module ID: M0482.

A class supported on one actual clopen piece is the inverse clopen restriction
of a family with that class in one coordinate and zero elsewhere. Native open
reconstruction and full index additivity therefore retain its original index.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle TopologicalSpace
open scoped Manifold ContDiff


variable {VG G : Type*} [NormedAddCommGroup VG] [NormedSpace ℝ VG]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace VG G]
  [LieGroup 𝓘(ℝ, VG) ∞ G]
  {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [MulAction G M] [ContinuousSMul G M]
  [ContMDiffSMul 𝓘(ℝ, VG) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G M]

variable [CompactSpace M] [T2Space M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

variable [FiniteDimensional ℝ VG]

attribute [local instance] t2Space_cotangent locallyCompactSpace_cotangent

private theorem sum_hom_apply_single {Index : Type*} [Fintype Index] [DecidableEq Index]
    {A : Index → Type*} [∀ i, AddCommMonoid (A i)] {B : Type*} [AddCommMonoid B]
    (f : ∀ i, A i →+ B) (i : Index) (v : A i) :
    (∑ j, f j (Pi.single i v j)) = f i v := by
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji, map_zero]
  · simp

private theorem map_push_of_sum_restrictions {Index : Type*} [Fintype Index]
    {A : Index → Type*} [∀ i, AddCommMonoid (A i)]
    {B C : Type*} [AddCommMonoid B] [AddCommMonoid C]
    (restrict : B ≃+ ∀ i, A i) (push : ∀ i, A i →+ B)
    (global : B →+ C) (localMap : ∀ i, A i →+ C)
    (reconstruct : ∀ u, u = ∑ i, push i (restrict u i))
    (indexSum : ∀ u, global u = ∑ i, localMap i (restrict u i))
    (i : Index) (v : A i) : global (push i v) = localMap i v := by
  classical
  let w := Pi.single i v
  let u := restrict.symm w
  have hu : restrict u = w := restrict.apply_symm_apply w
  have hpush : u = push i v := (reconstruct u).trans
    ((congrArg (fun t : ∀ j, A j ↦ ∑ j, push j (t j)) hu).trans (sum_hom_apply_single push i v))
  exact (congrArg global hpush).symm.trans ((indexSum u).trans
    ((congrArg (fun t : ∀ j, A j ↦ ∑ j, localMap j (t j)) hu).trans
      (sum_hom_apply_single localMap i v)))

-- Keep the dependent one-coordinate K class in the specified native clopen decomposition.
/-- Extending a class from one invariant clopen piece preserves its full original index. -/
theorem equivariantAnalyticIndexMap_clopen_openPushforward
    (Q : EquivariantClopenPartition (G := G) (M := M)) :
    letI := Q.mulAction
    letI := Q.continuousSMul
    letI := Q.contMDiffSMul (n := n) (VG := VG)
    letI := Q.compactSpace
    letI := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    letI := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    letI : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
      ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, VG))
        (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
    letI : ∀ i, MulAction G (CotangentTotalSpace (n := n) (M := Q.piece i)) :=
      fun i ↦ smoothCotangentMulAction (n := n) (G := G) (M := Q.piece i) 𝓘(ℝ, VG)
    letI : ∀ i, ContMDiffSMul 𝓘(ℝ, VG)
        (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞ G
        (CotangentTotalSpace (n := n) (M := Q.piece i)) :=
      fun i ↦ contMDiffSMul_smoothCotangent (n := n) (G := G) (M := Q.piece i) 𝓘(ℝ, VG)
    letI : ∀ i, ContinuousSMul G (CotangentTotalSpace (n := n) (M := Q.piece i)) :=
      fun _ ↦ ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, VG))
        (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
    ∀ (i : Fin Q.size)
      (v : EquivariantSupportTripleKZero G (CotangentTotalSpace (n := n) (M := Q.piece i))),
      equivariantAnalyticIndexMap (n := n) (M := M) (VG := VG) (G := G)
        (equivariantSupportTripleKZeroOpenPushforward
          ⟨cotangentOpenInclusion (Q.piece i),
            (isOpenEmbedding_cotangentOpenInclusion (Q.piece i)).continuous⟩
          (isOpenEmbedding_cotangentOpenInclusion (Q.piece i))
          (cotangentOpenInclusion_smul 𝓘(ℝ, VG) (Q.piece i) (Q.equivariant i)) v) =
      equivariantAnalyticIndexMap (n := n) (M := Q.piece i) (VG := VG) (G := G) v := by
  classical
  let IG := 𝓘(ℝ, VG)
  let := Q.mulAction
  let := Q.continuousSMul
  let := Q.contMDiffSMul (n := n) (VG := VG)
  let := Q.compactSpace
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
  let := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
  let : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
    ContMDiffSMul.continuousSMul (I := IG)
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
  let : ∀ i, MulAction G (CotangentTotalSpace (n := n) (M := Q.piece i)) :=
    fun i ↦ smoothCotangentMulAction (n := n) (G := G) (M := Q.piece i) IG
  let : ∀ i, ContMDiffSMul IG
      (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞ G
      (CotangentTotalSpace (n := n) (M := Q.piece i)) :=
    fun i ↦ contMDiffSMul_smoothCotangent (n := n) (G := G) (M := Q.piece i) IG
  let : ∀ i, ContinuousSMul G (CotangentTotalSpace (n := n) (M := Q.piece i)) :=
    fun _i ↦ ContMDiffSMul.continuousSMul (I := IG)
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
  intro i v
  let Φ := equivariantCotangentClopenEquiv (n := n) IG Q.piece Q.isClosed
    Q.equivariant Q.disjoint Q.cover
  let push (j : Fin Q.size) := equivariantSupportTripleKZeroOpenPushforward
    ⟨cotangentOpenInclusion (n := n) (Q.piece j),
      (isOpenEmbedding_cotangentOpenInclusion (Q.piece j)).continuous⟩
    (isOpenEmbedding_cotangentOpenInclusion (Q.piece j))
    (cotangentOpenInclusion_smul IG (Q.piece j) (Q.equivariant j))
  let global := equivariantAnalyticIndexMap (n := n) (M := M) (VG := VG) (G := G)
  let localMap (j : Fin Q.size) :=
    equivariantAnalyticIndexMap (n := n) (M := Q.piece j) (VG := VG) (G := G)
  exact map_push_of_sum_restrictions Φ push global localMap
    (equivariantCotangentKZero_eq_sum_clopen_openPushforward (n := n) (VG := VG) Q)
    (equivariantAnalyticIndexMap_eq_sum_clopen (n := n) (VG := VG) Q) i v

end AtiyahSinger
