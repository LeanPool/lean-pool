/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.EquivariantClopenSymbolFamily
public import LeanPool.AtiyahSinger.Analysis.EquivariantSymbolDiffeomorphTransport
public import LeanPool.AtiyahSinger.Geometry.OpenRefinementSwap
import LeanPool.AtiyahSinger.Geometry.EquivariantCotangentActionContinuity

/-!
# Restricting complete symbol families to a clopen partition

Public module ID: M0480.

Each original local symbol is restricted to the actual intersections. The
same point and cotangent covector identify the two orders of restriction.
The resulting families preserve the original K restrictions and their sum
of full representation-valued indices, including varying ranks.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle TopologicalSpace
open scoped Manifold ContDiff

private theorem pullback_through_refinement_square {G X Y W Z V : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
    [TopologicalSpace Z] [TopologicalSpace V]
    [MulAction G X] [ContinuousSMul G X] [MulAction G Y] [ContinuousSMul G Y]
    [MulAction G W] [ContinuousSMul G W] [MulAction G Z] [ContinuousSMul G Z]
    [MulAction G V] [ContinuousSMul G V]
    (f : C(Y, X)) (k : C(W, Y)) (l : C(Z, W)) (m : C(V, X)) (n : C(Z, V))
    (hf : ∀ (g : G) x, f (g • x) = g • f x) (hk : ∀ (g : G) x, k (g • x) = g • k x)
    (hl : ∀ (g : G) x, l (g • x) = g • l x) (hm : ∀ (g : G) x, m (g • x) = g • m x)
    (hn : ∀ (g : G) x, n (g • x) = g • n x)
    (pf : IsProperMap f) (pk : IsProperMap k) (pl : IsProperMap l)
    (pm : IsProperMap m) (pn : IsProperMap n)
    (commutes : ∀ z, f (k (l z)) = m (n z))
    (a : EquivariantSupportTripleKZero G X) (a₁ : EquivariantSupportTripleKZero G Y)
    (a₂ : EquivariantSupportTripleKZero G W) (b : EquivariantSupportTripleKZero G Z)
    (ha₁ : a₁ = equivariantSupportTripleKZeroPullback f hf pf a)
    (ha₂ : a₂ = equivariantSupportTripleKZeroPullback k hk pk a₁)
    (hb : b = equivariantSupportTripleKZeroPullback l hl pl a₂) :
    b = equivariantSupportTripleKZeroPullback n hn pn
      (equivariantSupportTripleKZeroPullback m hm pm a) := by
  subst a₁ a₂ b
  have hmaps : f.comp (k.comp l) = m.comp n := ContinuousMap.ext commutes
  exact (equivariantSupportTripleKZeroPullback_three_eq f k l (m.comp n)
      hf hk hl (smul_eq_of_comp m n hm hn) pf pk pl (pm.comp pn) hmaps a).trans
    (DFunLike.congr_fun (equivariantSupportTripleKZeroPullback_comp m n hm hn pm pn) a)

variable {VG G : Type*} [NormedAddCommGroup VG] [NormedSpace ℝ VG]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace VG G]
  [LieGroup 𝓘(ℝ, VG) ∞ G]
  {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [MulAction G M] [ContinuousSMul G M]
  [ContMDiffSMul 𝓘(ℝ, VG) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G M]

private def cotangentRefinementSwapMap (U V : Opens M) :
    C(CotangentTotalSpace (n := n) (M := openRefinementPiece U V),
      CotangentTotalSpace (n := n) (M := openRefinementPiece V U)) :=
  let e := cotangentDiffeomorph (openRefinementSwapDiffeomorph (n := n) U V)
  ⟨e, e.continuous⟩

private theorem isProperMap_cotangentRefinementSwapMap (U V : Opens M) :
    IsProperMap (cotangentRefinementSwapMap (n := n) U V) :=
  (cotangentDiffeomorph (openRefinementSwapDiffeomorph (n := n) U V)).isProperMap

variable [CompactSpace M] [T2Space M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

attribute [local instance] t2Space_cotangent locallyCompactSpace_cotangent

omit [IsTopologicalGroup G] [LieGroup 𝓘(ℝ, VG) ∞ G] [CompactSpace M] [T2Space M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] [CompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
private theorem cotangentRefinementSwap_smul
    (P Q : EquivariantClopenPartition (G := G) (M := M)) (i : Fin P.size) (j : Fin Q.size) :
    let IG := 𝓘(ℝ, VG)
    let U := openRefinementPiece (P.piece i) (Q.piece j)
    let V := openRefinementPiece (Q.piece j) (P.piece i)
    let := P.mulAction i
    let := Q.mulAction j
    let := P.contMDiffSMul (VG := VG) (n := n) i
    let := Q.contMDiffSMul (VG := VG) (n := n) j
    let := openRefinementMulAction (P.piece i) (Q.piece j) (P.equivariant i) (Q.equivariant j)
    let := openRefinementMulAction (Q.piece j) (P.piece i) (Q.equivariant j) (P.equivariant i)
    let : ContMDiffSMul IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G U :=
      contMDiffSMul_openRefinement IG (P.piece i) (Q.piece j)
      (P.equivariant i) (Q.equivariant j)
    let : ContMDiffSMul IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G V :=
      contMDiffSMul_openRefinement IG (Q.piece j) (P.piece i)
      (Q.equivariant j) (P.equivariant i)
    let := smoothCotangentMulAction (n := n) (G := G) (M := U) IG
    let := smoothCotangentMulAction (n := n) (G := G) (M := V) IG
    ∀ (g : G) (z : CotangentTotalSpace (n := n) (M := V)),
      cotangentDiffeomorph (openRefinementSwapDiffeomorph (n := n)
        (Q.piece j) (P.piece i)) (g • z) =
        g • cotangentDiffeomorph (openRefinementSwapDiffeomorph (n := n)
          (Q.piece j) (P.piece i)) z := by
  intro IG U V _ _ _ _ _ _ _ _ _ _
  let := P.continuousSMul i
  let := Q.continuousSMul j
  let : ContinuousSMul G U := continuousSMul_openRefinement (P.piece i) (Q.piece j)
    (P.equivariant i) (Q.equivariant j)
  let : ContinuousSMul G V := continuousSMul_openRefinement (Q.piece j) (P.piece i)
    (Q.equivariant j) (P.equivariant i)
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
  let := smoothCotangentMulAction (n := n) (G := G) (M := P.piece i) IG
  let := smoothCotangentMulAction (n := n) (G := G) (M := Q.piece j) IG
  let d := openRefinementSwapDiffeomorph (n := n) (Q.piece j) (P.piece i)
  let f₁ : C(CotangentTotalSpace (n := n) (M := P.piece i),
      CotangentTotalSpace (n := n) (M := M)) :=
    ⟨cotangentOpenInclusion (P.piece i),
      (isOpenEmbedding_cotangentOpenInclusion (P.piece i)).continuous⟩
  let f₂ : C(CotangentTotalSpace (n := n) (M := U),
      CotangentTotalSpace (n := n) (M := P.piece i)) :=
    ⟨cotangentOpenInclusion U, (isOpenEmbedding_cotangentOpenInclusion U).continuous⟩
  let g₁ : C(CotangentTotalSpace (n := n) (M := Q.piece j),
      CotangentTotalSpace (n := n) (M := M)) :=
    ⟨cotangentOpenInclusion (Q.piece j),
      (isOpenEmbedding_cotangentOpenInclusion (Q.piece j)).continuous⟩
  let g₂ : C(CotangentTotalSpace (n := n) (M := V),
      CotangentTotalSpace (n := n) (M := Q.piece j)) :=
    ⟨cotangentOpenInclusion V, (isOpenEmbedding_cotangentOpenInclusion V).continuous⟩
  have h₁ := cotangentOpenInclusion_smul (n := n) IG (P.piece i) (P.equivariant i)
  have hU (g : G) (x : U) : ((g • x : U) : P.piece i) = g • x.val := rfl
  have h₂ := cotangentOpenInclusion_smul (n := n) IG U hU
  have hg₁ := cotangentOpenInclusion_smul (n := n) IG (Q.piece j) (Q.equivariant j)
  have hV (g : G) (x : V) : ((g • x : V) : Q.piece j) = g • x.val := rfl
  have hg₂ := cotangentOpenInclusion_smul (n := n) IG V hV
  have hsquare (z : CotangentTotalSpace (n := n) (M := V)) :
      f₁ (f₂ (cotangentDiffeomorph d z)) = g₁ (g₂ z) := by
    have hdz := cotangentDiffeomorph_openRefinementSwap (Q.piece j) (P.piece i) z
    change f₁ (f₂ (cotangentDiffeomorph d z)) = _
    rw [hdz]
    rfl
  let dCot : CotangentTotalSpace (n := n) (M := V) →
      CotangentTotalSpace (n := n) (M := U) := cotangentDiffeomorph d
  have hf₁ : Function.Injective f₁ := (isOpenEmbedding_cotangentOpenInclusion (P.piece i)).injective
  have hf₂ : Function.Injective f₂ := (isOpenEmbedding_cotangentOpenInclusion U).injective
  have hinjective : Function.Injective (f₁ ∘ f₂) := hf₁.comp hf₂
  exact @smul_eq_of_injective_commuting_square G
    (CotangentTotalSpace (n := n) (M := V))
    (CotangentTotalSpace (n := n) (M := U))
    (CotangentTotalSpace (n := n) (M := M)) _ _ _ dCot (f₁ ∘ f₂) (g₁ ∘ g₂)
    hinjective hsquare (smul_eq_of_comp f₁ f₂ h₁ h₂)
    (smul_eq_of_comp g₁ g₂ hg₁ hg₂)

omit [IsTopologicalGroup G] [LieGroup 𝓘(ℝ, VG) ∞ G] [CompactSpace M] [T2Space M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] [CompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [TopologicalSpace G]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M] [ContinuousSMul G M] in
private theorem openRefinementSwap_symm_smul
    (P Q : EquivariantClopenPartition (G := G) (M := M)) (i : Fin P.size) (j : Fin Q.size) :
    let := P.mulAction i
    let := Q.mulAction j
    let := openRefinementMulAction (P.piece i) (Q.piece j) (P.equivariant i) (Q.equivariant j)
    let := openRefinementMulAction (Q.piece j) (P.piece i) (Q.equivariant j) (P.equivariant i)
    let d := openRefinementSwapDiffeomorph (n := n) (Q.piece j) (P.piece i)
    ∀ (g : G) (x : openRefinementPiece (P.piece i) (Q.piece j)),
      d.symm (g • x) = g • d.symm x := by
  intro _ _ _ _ d g x
  apply Subtype.ext
  apply Subtype.ext
  change (g • x.val : P.piece i).val =
    (g • (⟨x.val.val, x.property⟩ : Q.piece j) : Q.piece j).val
  exact (P.equivariant i g x.val).trans
    (Q.equivariant j g ⟨x.val.val, x.property⟩).symm

private theorem sum_nested_restriction_indices {R : Type*} [AddCommMonoid R]
    {m k : ℕ} (restricted : Fin k → Fin m → R)
    (refined : Fin m → Fin k → R) (original : Fin m → R)
    (hrestricted : ∀ j i, restricted j i = refined i j)
    (hrefined : ∀ i, original i = ∑ j, refined i j) :
    (∑ j, ∑ i, restricted j i) = ∑ i, original i := by
  calc
    (∑ j, ∑ i, restricted j i) = ∑ j, ∑ i, refined i j :=
      Finset.sum_congr rfl (fun j _ ↦ Finset.sum_congr rfl (fun i _ ↦ hrestricted j i))
    _ = ∑ i, ∑ j, refined i j := Finset.sum_comm
    _ = ∑ i, original i := Finset.sum_congr rfl (fun i _ ↦ (hrefined i).symm)

-- Both orders of native restriction retain their own charts until the explicit swap.
/-- Restriction to a finite clopen partition preserves the original class and index sum. -/
theorem EquivariantClopenSymbolFamily.exists_clopen_restriction
    (a : EquivariantClopenSymbolFamily (n := n) (M := M) (VG := VG) (G := G))
    (Q : EquivariantClopenPartition (G := G) (M := M)) :
    letI := Q.mulAction
    letI := Q.continuousSMul
    letI := Q.contMDiffSMul (n := n) (VG := VG)
    letI := Q.compactSpace
    ∃ b : ∀ j, EquivariantClopenSymbolFamily
        (n := n) (M := Q.piece j) (VG := VG) (G := G),
      (∀ j, (b j).kClass = equivariantCotangentClopenRestrict 𝓘(ℝ, VG)
        Q.piece Q.isClosed Q.equivariant a.kClass j) ∧
      (∑ j, (b j).index) = a.index := by
  classical
  let IG := 𝓘(ℝ, VG)
  let P := a.partition
  let := P.mulAction
  let := P.continuousSMul
  let := P.contMDiffSMul (VG := VG) (n := n)
  let := P.compactSpace
  let := Q.mulAction
  let := Q.continuousSMul
  let := Q.contMDiffSMul (VG := VG) (n := n)
  let := Q.compactSpace
  let U (i : Fin P.size) (j : Fin Q.size) := openRefinementPiece (P.piece i) (Q.piece j)
  let V (j : Fin Q.size) (i : Fin P.size) := openRefinementPiece (Q.piece j) (P.piece i)
  let : ∀ i j, MulAction G (U i j) := fun i j ↦
    openRefinementMulAction (P.piece i) (Q.piece j) (P.equivariant i) (Q.equivariant j)
  let : ∀ i j, ContinuousSMul G (U i j) := fun i j ↦
    continuousSMul_openRefinement (P.piece i) (Q.piece j)
      (P.equivariant i) (Q.equivariant j)
  let : ∀ i j, ContMDiffSMul IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G (U i j) :=
    fun i j ↦ contMDiffSMul_openRefinement IG (P.piece i) (Q.piece j)
      (P.equivariant i) (Q.equivariant j)
  let : ∀ i j, CompactSpace (U i j) := fun i j ↦
    compactSpace_openRefinementPiece (P.piece i) (Q.piece j) (Q.isClosed j)
  let : ∀ j i, MulAction G (V j i) := fun j i ↦
    openRefinementMulAction (Q.piece j) (P.piece i) (Q.equivariant j) (P.equivariant i)
  let : ∀ j i, ContinuousSMul G (V j i) := fun j i ↦
    continuousSMul_openRefinement (Q.piece j) (P.piece i)
      (Q.equivariant j) (P.equivariant i)
  let : ∀ j i, ContMDiffSMul IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G (V j i) :=
    fun j i ↦ contMDiffSMul_openRefinement IG (Q.piece j) (P.piece i)
      (Q.equivariant j) (P.equivariant i)
  let : ∀ j i, CompactSpace (V j i) := fun j i ↦
    compactSpace_openRefinementPiece (Q.piece j) (P.piece i) (P.isClosed i)
  have hclosed (i : Fin P.size) (j : Fin Q.size) : IsClosed (U i j : Set (P.piece i)) :=
    isClosed_openRefinementPiece (P.piece i) (Q.piece j) (Q.isClosed j)
  have hpart (i : Fin P.size) := openRefinementPiece_partition
    (P.piece i) Q.piece Q.disjoint Q.cover
  have heq (i : Fin P.size) (j : Fin Q.size) (g : G) (x : U i j) :
      ((g • x : U i j) : P.piece i) = g • x.val := rfl
  have hvclosed (j : Fin Q.size) (i : Fin P.size) : IsClosed (V j i : Set (Q.piece j)) :=
    isClosed_openRefinementPiece (Q.piece j) (P.piece i) (P.isClosed i)
  have hvpart (j : Fin Q.size) := openRefinementPiece_partition
    (Q.piece j) P.piece P.disjoint P.cover
  have hveq (j : Fin Q.size) (i : Fin P.size) (g : G) (x : V j i) :
      ((g • x : V j i) : Q.piece j) = g • x.val := rfl
  let R (j : Fin Q.size) : EquivariantClopenPartition (G := G) (M := Q.piece j) := {
    size := P.size
    piece := V j
    isClosed := hvclosed j
    disjoint := (hvpart j).1
    cover := (hvpart j).2
    invariant := fun i g x ↦ by
      change (g • x).val ∈ P.piece i ↔ x.val ∈ P.piece i
      rw [Q.equivariant]
      exact P.invariant i g x.val
    mulAction := fun i ↦ inferInstance
    equivariant := hveq j }
  -- Decompose each original symbol before changing the order of the intersections.
  choose c hc hsum using fun i ↦ (a.symbols i).exists_clopen_decomposition
    (U i) (hclosed i) (hpart i).1 (hpart i).2 (heq i)
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
  let := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
  let : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
    ContMDiffSMul.continuousSMul (I := IG)
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
  let : ∀ i, MulAction G (CotangentTotalSpace (n := n) (M := P.piece i)) :=
    fun i ↦ smoothCotangentMulAction (n := n) (G := G) (M := P.piece i) IG
  let : ∀ i, ContMDiffSMul IG
      (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞ G
      (CotangentTotalSpace (n := n) (M := P.piece i)) :=
    fun i ↦ contMDiffSMul_smoothCotangent (n := n) (G := G) (M := P.piece i) IG
  let : ∀ i, ContinuousSMul G (CotangentTotalSpace (n := n) (M := P.piece i)) :=
    fun i ↦ continuousSMul_smoothCotangent (n := n) (M := P.piece i) IG
  let : ∀ j, MulAction G (CotangentTotalSpace (n := n) (M := Q.piece j)) :=
    fun j ↦ smoothCotangentMulAction (n := n) (G := G) (M := Q.piece j) IG
  let : ∀ j, ContMDiffSMul IG
      (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞ G
      (CotangentTotalSpace (n := n) (M := Q.piece j)) :=
    fun j ↦ contMDiffSMul_smoothCotangent (n := n) (G := G) (M := Q.piece j) IG
  let : ∀ j, ContinuousSMul G (CotangentTotalSpace (n := n) (M := Q.piece j)) :=
    fun j ↦ continuousSMul_smoothCotangent (n := n) (M := Q.piece j) IG
  let : ∀ i j, MulAction G (CotangentTotalSpace (n := n) (M := U i j)) :=
    fun i j ↦ smoothCotangentMulAction (n := n) (G := G) (M := U i j) IG
  let : ∀ i j, ContMDiffSMul IG
      (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞ G
      (CotangentTotalSpace (n := n) (M := U i j)) :=
    fun i j ↦ contMDiffSMul_smoothCotangent (n := n) (G := G) (M := U i j) IG
  let : ∀ i j, ContinuousSMul G (CotangentTotalSpace (n := n) (M := U i j)) :=
    fun i j ↦ continuousSMul_smoothCotangent (n := n) (M := U i j) IG
  let : ∀ j i, MulAction G (CotangentTotalSpace (n := n) (M := V j i)) :=
    fun j i ↦ smoothCotangentMulAction (n := n) (G := G) (M := V j i) IG
  let : ∀ j i, ContMDiffSMul IG
      (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞ G
      (CotangentTotalSpace (n := n) (M := V j i)) :=
    fun j i ↦ contMDiffSMul_smoothCotangent (n := n) (G := G) (M := V j i) IG
  let : ∀ j i, ContinuousSMul G (CotangentTotalSpace (n := n) (M := V j i)) :=
    fun j i ↦ continuousSMul_smoothCotangent (n := n) (M := V j i) IG
  let Φ := equivariantCotangentClopenEquiv (n := n) IG P.piece P.isClosed
    P.equivariant P.disjoint P.cover
  have ha (i : Fin P.size) : (a.symbols i).kClass =
      equivariantCotangentClopenRestrict IG P.piece P.isClosed P.equivariant a.kClass i := by
    change (a.symbols i).kClass = Φ (Φ.symm (fun j ↦ (a.symbols j).kClass)) i
    exact (congrFun (Φ.apply_symm_apply (fun j ↦ (a.symbols j).kClass)) i).symm
  have hlocal (j : Fin Q.size) (i : Fin P.size) :
      ∃ b : EquivariantEllipticSymbolData (n := n) (M := V j i) (VG := VG) (G := G),
        b.kClass = equivariantCotangentClopenRestrict IG (V j) (hvclosed j) (hveq j)
          (equivariantCotangentClopenRestrict IG Q.piece Q.isClosed Q.equivariant
            a.kClass j) i ∧ b.index = (c i j).index := by
    let d := openRefinementSwapDiffeomorph (n := n) (Q.piece j) (P.piece i)
    let f₁ : C(CotangentTotalSpace (n := n) (M := P.piece i),
        CotangentTotalSpace (n := n) (M := M)) :=
      ⟨cotangentOpenInclusion (P.piece i),
        (isOpenEmbedding_cotangentOpenInclusion (P.piece i)).continuous⟩
    let f₂ : C(CotangentTotalSpace (n := n) (M := U i j),
        CotangentTotalSpace (n := n) (M := P.piece i)) :=
      ⟨cotangentOpenInclusion (U i j), (isOpenEmbedding_cotangentOpenInclusion (U i j)).continuous⟩
    let g₁ : C(CotangentTotalSpace (n := n) (M := Q.piece j),
        CotangentTotalSpace (n := n) (M := M)) :=
      ⟨cotangentOpenInclusion (Q.piece j),
        (isOpenEmbedding_cotangentOpenInclusion (Q.piece j)).continuous⟩
    let g₂ : C(CotangentTotalSpace (n := n) (M := V j i),
        CotangentTotalSpace (n := n) (M := Q.piece j)) :=
      ⟨cotangentOpenInclusion (V j i), (isOpenEmbedding_cotangentOpenInclusion (V j i)).continuous⟩
    have h₁ := cotangentOpenInclusion_smul (n := n) IG (P.piece i) (P.equivariant i)
    have h₂ := cotangentOpenInclusion_smul (n := n) IG (U i j) (heq i j)
    have hg₁ := cotangentOpenInclusion_smul (n := n) IG (Q.piece j) (Q.equivariant j)
    have hg₂ := cotangentOpenInclusion_smul (n := n) IG (V j i) (hveq j i)
    have hsquare (z : CotangentTotalSpace (n := n) (M := V j i)) :
        f₁ (f₂ (cotangentDiffeomorph d z)) = g₁ (g₂ z) := by
      have hdz := cotangentDiffeomorph_openRefinementSwap (Q.piece j) (P.piece i) z
      change f₁ (f₂ (cotangentDiffeomorph d z)) = _
      rw [hdz]
      rfl
    have hd := cotangentRefinementSwap_smul (VG := VG) (n := n) P Q i j
    have hbase := openRefinementSwap_symm_smul (n := n) P Q i j
    let pullback := EquivariantEllipticSymbolData.exists_diffeomorph_pullback
      (M := U i j) (N := V j i) (c i j) d.symm hbase hd
    let b := pullback.choose
    have hindex := pullback.choose_spec.1
    have hclass := pullback.choose_spec.2
    refine ⟨b, ?_, hindex⟩
    let D := cotangentRefinementSwapMap (n := n) (Q.piece j) (P.piece i)
    have hpd := isProperMap_cotangentRefinementSwapMap (n := n) (Q.piece j) (P.piece i)
    have hp₂ : IsProperMap f₂ := isProperMap_cotangentOpenInclusion (n := n) (U i j) (hclosed i j)
    have hp₁ : IsProperMap f₁ :=
      isProperMap_cotangentOpenInclusion (n := n) (P.piece i) (P.isClosed i)
    have hq₁ : IsProperMap g₁ :=
      isProperMap_cotangentOpenInclusion (n := n) (Q.piece j) (Q.isClosed j)
    have hq₂ : IsProperMap g₂ :=
      isProperMap_cotangentOpenInclusion (n := n) (V j i) (hvclosed j i)
    exact pullback_through_refinement_square (G := G) f₁ f₂ D g₁ g₂ h₁ h₂ hd hg₁ hg₂
      hp₁ hp₂ hpd hq₁ hq₂ hsquare _ _ _ _ (ha i) (hc i j) hclass
  choose b hb hindex using hlocal
  let families (j : Fin Q.size) : EquivariantClopenSymbolFamily
      (n := n) (M := Q.piece j) (VG := VG) (G := G) := ⟨R j, b j⟩
  refine ⟨families, ?_, ?_⟩
  · intro j
    exact (families j).kClass_eq_of_restrict _ (hb j)
  · let restricted (j : Fin Q.size) (i : Fin P.size) := (b j i).index
    let refined (i : Fin P.size) (j : Fin Q.size) := (c i j).index
    let original (i : Fin P.size) := (a.symbols i).index
    change (∑ j, ∑ i, restricted j i) = ∑ i, original i
    change (∀ j i, restricted j i = refined i j) at hindex
    change (∀ i, original i = ∑ j, refined i j) at hsum
    exact sum_nested_restriction_indices restricted refined original hindex hsum

end AtiyahSinger
