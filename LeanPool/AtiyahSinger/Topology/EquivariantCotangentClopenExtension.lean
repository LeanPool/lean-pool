/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.EquivariantCotangentActionContinuity
public import LeanPool.AtiyahSinger.Geometry.EquivariantClopenPartition
public import LeanPool.AtiyahSinger.Topology.EquivariantCotangentClopen
public import LeanPool.AtiyahSinger.Topology.EquivariantOpenHomeomorph

/-!
# Reconstruction by native clopen cotangent extensions

Public module ID: M1775.

The same original proper cotangent restrictions reconstruct every support
class through the actual open inclusions. The point and covector identify
native cotangent spaces with the corresponding open subsets of the ambient
cotangent space; no alternate K presentation is introduced.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle TopologicalSpace Topology
open scoped Manifold ContDiff


variable {VG G : Type*} [NormedAddCommGroup VG] [NormedSpace ℝ VG]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace VG G]
  [LieGroup 𝓘(ℝ, VG) ∞ G]
  {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [MulAction G M] [ContinuousSMul G M]
  [ContMDiffSMul 𝓘(ℝ, VG) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G M]

variable [T2Space M] [CompactSpace G] [T2Space G]

attribute [local instance] t2Space_cotangent locallyCompactSpace_cotangent

private def homeomorphOfEmbeddingInto {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    {P : Set X} (f : A → X) (hf : IsEmbedding f) (hm : ∀ a, f a ∈ P)
    (inverse : P → A) (hl : ∀ a, inverse ⟨f a, hm a⟩ = a)
    (hr : ∀ p : P, f (inverse p) = p.val) : A ≃ₜ P where
  toFun a := ⟨f a, hm a⟩
  invFun := inverse
  left_inv := hl
  right_inv p := Subtype.ext (hr p)
  continuous_toFun := hf.continuous.subtype_mk hm
  continuous_invFun := hf.continuous_iff.mpr (continuous_subtype_val.congr (fun p ↦ (hr p).symm))

private theorem openPushforward_pullback_homeomorph {K A B X : Type*}
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
    [LocallyCompactSpace A] [LocallyCompactSpace B] [LocallyCompactSpace X]
    [T2Space A] [T2Space B] [T2Space X]
    [MulAction K A] [ContinuousSMul K A] [MulAction K B] [ContinuousSMul K B]
    [MulAction K X] [ContinuousSMul K X]
    (e : A ≃ₜ B) (he : ∀ (g : K) a, e (g • a) = g • e a)
    (hes : ∀ (g : K) b, e.symm (g • b) = g • e.symm b)
    (j : C(A, X)) (hj : IsOpenEmbedding j) (hje : ∀ (g : K) a, j (g • a) = g • j a)
    (u : EquivariantSupportTripleKZero K B) :
    let forward : C(A, B) := ⟨e, e.continuous⟩
    let backward : C(B, A) := ⟨e.symm, e.symm.continuous⟩
    equivariantSupportTripleKZeroOpenPushforward (j.comp backward)
        (hj.comp e.symm.isOpenEmbedding) (fun g b ↦ (congrArg j (hes g b)).trans (hje g _)) u =
      equivariantSupportTripleKZeroOpenPushforward j hj hje
        (equivariantSupportTripleKZeroPullback forward he e.isProperMap u) := by
  intro forward backward
  rw [equivariantSupportTripleKZeroPullback_eq_openPushforward_symm e he hes]
  exact DFunLike.congr_fun (equivariantSupportTripleKZeroOpenPushforward_functoriality.2
    backward e.symm.isOpenEmbedding hes j hj hje) u

-- Compare the original native inclusions through their exact open-subset homeomorphisms.
/-- The native clopen cotangent restrictions reconstruct a class by the same open extensions. -/
theorem equivariantCotangentKZero_eq_sum_clopen_openPushforward
    (Q : EquivariantClopenPartition (G := G) (M := M)) :
    letI := Q.mulAction
    letI := Q.continuousSMul
    letI := Q.contMDiffSMul (n := n) (VG := VG)
    letI := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    letI := continuousSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    letI : ∀ i, MulAction G (CotangentTotalSpace (n := n) (M := Q.piece i)) :=
      fun i ↦ smoothCotangentMulAction (n := n) (G := G) (M := Q.piece i) 𝓘(ℝ, VG)
    letI : ∀ i, ContinuousSMul G (CotangentTotalSpace (n := n) (M := Q.piece i)) :=
      fun i ↦ continuousSMul_smoothCotangent (n := n) (G := G) (M := Q.piece i) 𝓘(ℝ, VG)
    ∀ z : EquivariantSupportTripleKZero G (CotangentTotalSpace (n := n) (M := M)),
      z = ∑ i, equivariantSupportTripleKZeroOpenPushforward
        ⟨cotangentOpenInclusion (Q.piece i),
          (isOpenEmbedding_cotangentOpenInclusion (Q.piece i)).continuous⟩
        (isOpenEmbedding_cotangentOpenInclusion (Q.piece i))
        (cotangentOpenInclusion_smul 𝓘(ℝ, VG) (Q.piece i) (Q.equivariant i))
        (equivariantCotangentClopenRestrict 𝓘(ℝ, VG) Q.piece Q.isClosed Q.equivariant z i) := by
  classical
  let := Q.mulAction
  let := Q.continuousSMul
  let := Q.contMDiffSMul (n := n) (VG := VG)
  let ambientAction := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
  let := ambientAction
  let := continuousSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
  let cotangentAction (i : Fin Q.size) :
      MulAction G (CotangentTotalSpace (n := n) (M := Q.piece i)) :=
    smoothCotangentMulAction (n := n) (G := G) (M := Q.piece i) 𝓘(ℝ, VG)
  let := cotangentAction
  let cotangentContinuous (i : Fin Q.size) :
      @ContinuousSMul G (CotangentTotalSpace (n := n) (M := Q.piece i))
        (cotangentAction i).toSMul _ _ :=
    continuousSMul_smoothCotangent (n := n) (G := G) (M := Q.piece i) 𝓘(ℝ, VG)
  let := cotangentContinuous
  intro z
  -- Pull the original partition back along the native cotangent projection.
  let P : Fin Q.size → Opens (CotangentTotalSpace (n := n) (M := M)) := fun i ↦
    ⟨{z | z.proj ∈ Q.piece i}, (Q.piece i).isOpen.preimage cotangentProjection.continuous⟩
  have hpclosed (i : Fin Q.size) : IsClosed (P i : Set (CotangentTotalSpace (n := n) (M := M))) :=
    (Q.isClosed i).preimage cotangentProjection.continuous
  have hpinv (i : Fin Q.size) (g : G) (z : P i) : g • z.val ∈ P i := by
    change g • z.val.proj ∈ Q.piece i
    rw [← Q.equivariant i g ⟨z.val.proj, z.property⟩]
    exact (g • (⟨z.val.proj, z.property⟩ : Q.piece i)).property
  let pieceAction (i : Fin Q.size) : MulAction G (P i) :=
    { smul g z := ⟨g • z.val, hpinv i g z⟩
      one_smul z := Subtype.ext (one_smul G z.val)
      mul_smul g k z := Subtype.ext (mul_smul g k z.val) }
  let := pieceAction
  let pieceContinuous (i : Fin Q.size) : @ContinuousSMul G (P i) (pieceAction i).toSMul _ _ := by
    let := pieceAction i
    exact IsInducing.subtypeVal.continuousSMul (f := id) continuous_id rfl
  let := pieceContinuous
  have hpeq (i : Fin Q.size) (g : G) (z : P i) :
      ((pieceAction i).smul g z).val = g • z.val := rfl
  have hpdisjoint : Pairwise (fun i j ↦ Disjoint
      (P i : Set (CotangentTotalSpace (n := n) (M := M))) (P j)) := by
    intro i j hij
    exact (Q.disjoint hij).preimage _
  have hpcover : (⋃ i, (P i : Set (CotangentTotalSpace (n := n) (M := M)))) =
      Set.univ := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hz : z.proj ∈ ⋃ i, (Q.piece i : Set M) := by rw [Q.cover]; trivial
    exact (Set.mem_iUnion.mp hz).imp fun i hi ↦ hi
  -- The identification retains exactly the original base point and covector.
  let e (i : Fin Q.size) : CotangentTotalSpace (n := n) (M := Q.piece i) ≃ₜ P i :=
    homeomorphOfEmbeddingInto (cotangentOpenInclusion (Q.piece i))
      (isOpenEmbedding_cotangentOpenInclusion (Q.piece i)).isEmbedding
      (fun z ↦ z.proj.property) (fun z ↦ ⟨⟨z.val.proj, z.property⟩, z.val.snd⟩)
      (fun z ↦ by cases z; rfl) (fun z ↦ by cases z; rfl)
  have he (i : Fin Q.size) (g : G) (z : CotangentTotalSpace (n := n) (M := Q.piece i)) :
      e i ((cotangentAction i).smul g z) = (pieceAction i).smul g (e i z) := by
    apply Subtype.ext
    exact cotangentOpenInclusion_smul 𝓘(ℝ, VG) (Q.piece i) (Q.equivariant i) g z
  have hes (i : Fin Q.size) (g : G) (z : P i) :
      (e i).symm ((pieceAction i).smul g z) = (cotangentAction i).smul g ((e i).symm z) := by
    apply (e i).injective
    exact ((e i).apply_symm_apply _).trans ((he i g ((e i).symm z)).trans
      (congrArg ((pieceAction i).smul g) ((e i).apply_symm_apply z))).symm
  -- Proper pullback along each actual homeomorphism has its specified inverse pullback.
  let ef (i : Fin Q.size) : C(CotangentTotalSpace (n := n) (M := Q.piece i), P i) :=
    ⟨e i, (e i).continuous⟩
  let F (i : Fin Q.size) :=
    letI := pieceAction i
    letI := pieceContinuous i
    letI := cotangentAction i
    letI := cotangentContinuous i
    equivariantSupportTripleKZeroPullback (ef i) (he i) (e i).isProperMap
  let R := equivariantSupportTripleKZeroClopenRestrict P hpclosed hpeq
  -- Contravariant composition identifies the resulting forward map with the declared restriction.
  have hforward (x : EquivariantSupportTripleKZero G
      (CotangentTotalSpace (n := n) (M := M))) (i : Fin Q.size) :
      equivariantCotangentClopenRestrict 𝓘(ℝ, VG) Q.piece Q.isClosed Q.equivariant x i =
        F i (R x i) := by
    have hcomp := equivariantSupportTripleKZeroPullback_comp
      (⟨Subtype.val, continuous_subtype_val⟩ : C(P i, CotangentTotalSpace (n := n) (M := M)))
      (ef i) (hpeq i) (he i) (hpclosed i).isProperMap_subtypeVal
      (e i).isProperMap
    exact DFunLike.congr_fun hcomp x
  let : ∀ i, LocallyCompactSpace (P i) := fun i ↦ (P i).isOpen.locallyCompactSpace
  have hrec := equivariantSupportTripleKZero_eq_sum_clopen_openPushforward
    P hpclosed hpeq hpdisjoint hpcover z
  apply hrec.trans
  apply Finset.sum_congr rfl
  intro i _
  rw [hforward]
  let j : C(CotangentTotalSpace (n := n) (M := Q.piece i),
      CotangentTotalSpace (n := n) (M := M)) :=
    ⟨cotangentOpenInclusion (Q.piece i),
      (isOpenEmbedding_cotangentOpenInclusion (Q.piece i)).continuous⟩
  have hj := isOpenEmbedding_cotangentOpenInclusion (n := n) (Q.piece i)
  have hje := cotangentOpenInclusion_smul (n := n) 𝓘(ℝ, VG) (Q.piece i) (Q.equivariant i)
  exact openPushforward_pullback_homeomorph (e i) (he i) (hes i) j hj hje (R z i)

end AtiyahSinger
