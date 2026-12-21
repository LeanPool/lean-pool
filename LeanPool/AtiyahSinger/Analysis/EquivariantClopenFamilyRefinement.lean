/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.EquivariantClopenSymbolFamily
public import LeanPool.AtiyahSinger.Analysis.EquivariantSymbolDiffeomorphTransport
public import LeanPool.AtiyahSinger.Geometry.OpenIntersectionDiffeomorph
import LeanPool.AtiyahSinger.Geometry.EquivariantCotangentActionContinuity

/-!
# Refinement of the actual equivariant clopen symbol families

Public module ID: M0478.

Restrict each actual symbol to its native nested-open pieces, then transport
those same data to the flat intersections. Proper cotangent composition keeps
the original K class, and the same finite defect representations keep the sum
index. No independence of arbitrary symbol choices is presumed.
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

attribute [local instance] t2Space_cotangent locallyCompactSpace_cotangent

private theorem sum_refinement_indices {I J K A : Type*} [Fintype I] [Fintype J] [Fintype K]
    [AddCommMonoid A] (e : K ≃ I × J) (flat : K → A) (nested : I → J → A) (original : I → A)
    (hflat : ∀ t, flat t = nested (e t).1 (e t).2)
    (hnested : ∀ i, original i = ∑ j, nested i j) :
    ∑ t, flat t = ∑ i, original i := by
  calc
    _ = ∑ t, nested (e t).1 (e t).2 := Finset.sum_congr rfl fun t _ ↦ hflat t
    _ = ∑ i, ∑ j, nested i j := by
      rw [← Fintype.sum_prod_type (fun ij : I × J ↦ nested ij.1 ij.2)]
      exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
    _ = _ := Finset.sum_congr rfl fun i _ ↦ (hnested i).symm

-- Keep the native iterated actions and flat-intersection actions distinct until the actual map.
/-- Common refinement preserves the original class and full representation-valued sum index. -/
theorem EquivariantClopenSymbolFamily.exists_refinement
    (a : EquivariantClopenSymbolFamily (n := n) (M := M) (VG := VG) (G := G))
    (Q : EquivariantClopenPartition (G := G) (M := M)) :
    ∃ b : (a.partition.refinement Q).Symbols (n := n) (VG := VG),
      ({ partition := a.partition.refinement Q, symbols := b } :
        EquivariantClopenSymbolFamily (n := n) (M := M) (VG := VG) (G := G)).kClass =
          a.kClass ∧
      ({ partition := a.partition.refinement Q, symbols := b } :
        EquivariantClopenSymbolFamily (n := n) (M := M) (VG := VG) (G := G)).index =
          a.index := by
  classical
  let IG := 𝓘(ℝ, VG)
  let P := a.partition
  let W := P.refinement Q
  let e := (Fintype.equivFin (Fin P.size × Fin Q.size)).symm
  let := P.mulAction
  let := P.continuousSMul
  let := P.contMDiffSMul (VG := VG) (n := n)
  let := P.compactSpace
  let := Q.mulAction
  let := Q.continuousSMul
  let := Q.contMDiffSMul (VG := VG) (n := n)
  let := Q.compactSpace
  let := W.mulAction
  let := W.continuousSMul
  let := W.contMDiffSMul (VG := VG) (n := n)
  let := W.compactSpace
  let U (i : Fin P.size) (j : Fin Q.size) := openRefinementPiece (P.piece i) (Q.piece j)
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
  have hclosed (i : Fin P.size) (j : Fin Q.size) : IsClosed (U i j : Set (P.piece i)) :=
    isClosed_openRefinementPiece (P.piece i) (Q.piece j) (Q.isClosed j)
  have hpart (i : Fin P.size) := openRefinementPiece_partition
    (P.piece i) Q.piece Q.disjoint Q.cover
  have heq (i : Fin P.size) (j : Fin Q.size) (g : G) (x : U i j) :
      ((g • x : U i j) : P.piece i) = g • x.val := rfl
  -- First restrict the actual local symbols, retaining their full indices and K restrictions.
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
  let : ∀ i j, MulAction G (CotangentTotalSpace (n := n) (M := U i j)) :=
    fun i j ↦ smoothCotangentMulAction (n := n) (G := G) (M := U i j) IG
  let : ∀ i j, ContMDiffSMul IG
      (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞ G
      (CotangentTotalSpace (n := n) (M := U i j)) :=
    fun i j ↦ contMDiffSMul_smoothCotangent (n := n) (G := G) (M := U i j) IG
  let : ∀ i j, ContinuousSMul G (CotangentTotalSpace (n := n) (M := U i j)) :=
    fun i j ↦ continuousSMul_smoothCotangent (n := n) (M := U i j) IG
  let : ∀ t, MulAction G (CotangentTotalSpace (n := n) (M := W.piece t)) :=
    fun t ↦ smoothCotangentMulAction (n := n) (G := G) (M := W.piece t) IG
  let : ∀ t, ContMDiffSMul IG
      (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞ G
      (CotangentTotalSpace (n := n) (M := W.piece t)) :=
    fun t ↦ contMDiffSMul_smoothCotangent (n := n) (G := G) (M := W.piece t) IG
  let : ∀ t, ContinuousSMul G (CotangentTotalSpace (n := n) (M := W.piece t)) :=
    fun t ↦ continuousSMul_smoothCotangent (n := n) (M := W.piece t) IG
  let Φ := equivariantCotangentClopenEquiv (n := n) IG P.piece P.isClosed
    P.equivariant P.disjoint P.cover
  have ha (i : Fin P.size) : (a.symbols i).kClass =
      equivariantCotangentClopenRestrict IG P.piece P.isClosed P.equivariant a.kClass i := by
    change (a.symbols i).kClass = Φ (Φ.symm (fun j ↦ (a.symbols j).kClass)) i
    rw [Φ.apply_symm_apply]
  -- Flatten the actual nested carriers using the same point and cotangent covector.
  have hflat (t : Fin W.size) :
      ∃ b : EquivariantEllipticSymbolData (n := n) (M := W.piece t) (VG := VG) (G := G),
        b.kClass = equivariantCotangentClopenRestrict IG W.piece W.isClosed
          W.equivariant a.kClass t ∧ b.index = (c (e t).1 (e t).2).index := by
    let i := (e t).1
    let j := (e t).2
    let := P.mulAction i
    let := W.mulAction t
    let := P.continuousSMul i
    let := W.continuousSMul t
    let := P.contMDiffSMul (VG := VG) (n := n) i
    let := W.contMDiffSMul (VG := VG) (n := n) t
    let := openRefinementMulAction (P.piece i) (Q.piece j) (P.equivariant i) (Q.equivariant j)
    let d : W.piece t ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ U i j :=
      openIntersectionDiffeomorph (n := n) (P.piece i) (Q.piece j)
    let f : C(CotangentTotalSpace (n := n) (M := W.piece t),
        CotangentTotalSpace (n := n) (M := M)) :=
      ⟨cotangentOpenInclusion (W.piece t),
        (isOpenEmbedding_cotangentOpenInclusion (W.piece t)).continuous⟩
    let f₁ : C(CotangentTotalSpace (n := n) (M := P.piece i),
        CotangentTotalSpace (n := n) (M := M)) :=
      ⟨cotangentOpenInclusion (P.piece i),
        (isOpenEmbedding_cotangentOpenInclusion (P.piece i)).continuous⟩
    let f₂ : C(CotangentTotalSpace (n := n) (M := U i j),
        CotangentTotalSpace (n := n) (M := P.piece i)) :=
      ⟨cotangentOpenInclusion (U i j), (isOpenEmbedding_cotangentOpenInclusion (U i j)).continuous⟩
    have h₁ := cotangentOpenInclusion_smul (n := n) IG (P.piece i) (P.equivariant i)
    have h₂ := cotangentOpenInclusion_smul (n := n) IG (U i j) (heq i j)
    have hf := cotangentOpenInclusion_smul (n := n) IG (W.piece t) (W.equivariant t)
    have hsquare (z : CotangentTotalSpace (n := n) (M := W.piece t)) :
        f₁ (f₂ (cotangentDiffeomorph d z)) = f z := by
      change cotangentOpenInclusion (P.piece i)
        (cotangentOpenInclusion (U i j) (cotangentDiffeomorph d z)) = _
      have hdz : cotangentDiffeomorph d z = ⟨d z.proj, z.snd⟩ :=
        cotangentDiffeomorph_openIntersection (P.piece i) (Q.piece j) z
      rw [hdz]
      rfl
    let dCot : CotangentTotalSpace (n := n) (M := W.piece t) →
        CotangentTotalSpace (n := n) (M := U i j) := cotangentDiffeomorph d
    have hd := @smul_eq_of_injective_commuting_square G
      (CotangentTotalSpace (n := n) (M := W.piece t))
      (CotangentTotalSpace (n := n) (M := U i j))
      (CotangentTotalSpace (n := n) (M := M)) _ _ _ dCot (f₁ ∘ f₂) f
      ((isOpenEmbedding_cotangentOpenInclusion (P.piece i)).comp
        (isOpenEmbedding_cotangentOpenInclusion (U i j))).injective hsquare
      (smul_eq_of_comp f₁ f₂ h₁ h₂) hf
    have hbase (g : G) (x : U i j) : d.symm (g • x) = g • d.symm x := by
      apply Subtype.ext
      exact P.equivariant i g x.val
    have pullback := EquivariantEllipticSymbolData.exists_diffeomorph_pullback
      (M := U i j) (N := W.piece t) (c i j) d.symm hbase hd
    let b := pullback.choose
    refine ⟨b, ?_, pullback.choose_spec.1⟩
    let D : C(CotangentTotalSpace (n := n) (M := W.piece t),
        CotangentTotalSpace (n := n) (M := U i j)) :=
      ⟨dCot, (cotangentDiffeomorph d).continuous⟩
    have hpd : IsProperMap D := (cotangentDiffeomorph d).isProperMap
    have hp₂ : IsProperMap f₂ := isProperMap_cotangentOpenInclusion (n := n) (U i j) (hclosed i j)
    let pullD := equivariantSupportTripleKZeroPullback D hd hpd
    let pull₂ := equivariantSupportTripleKZeroPullback f₂ h₂ hp₂
    refine pullback.choose_spec.2.trans ((congrArg pullD (hc i j)).trans ?_)
    refine (congrArg (pullD ∘ pull₂) (ha i)).trans ?_
    have hp₁ : IsProperMap f₁ :=
      isProperMap_cotangentOpenInclusion (n := n) (P.piece i) (P.isClosed i)
    have hp : IsProperMap f :=
      isProperMap_cotangentOpenInclusion (n := n) (W.piece t) (W.isClosed t)
    exact equivariantSupportTripleKZeroPullback_three_eq f₁ f₂ D f h₁ h₂ hd hf
      hp₁ hp₂ hpd hp (ContinuousMap.ext hsquare) a.kClass
  choose b hb hindex using hflat
  let family : EquivariantClopenSymbolFamily (n := n) (M := M) (VG := VG) (G := G) := ⟨W, b⟩
  refine ⟨b, family.kClass_eq_of_restrict a.kClass hb, ?_⟩
  let flat (t : Fin W.size) : RepresentationGrothendieckGroup G := (b t).index
  let nested (i : Fin P.size) (j : Fin Q.size) : RepresentationGrothendieckGroup G := (c i j).index
  let original (i : Fin P.size) : RepresentationGrothendieckGroup G := (a.symbols i).index
  change (∑ t, flat t) = ∑ i, original i
  change (∀ t, flat t = nested (e t).1 (e t).2) at hindex
  change (∀ i, original i = ∑ j, nested i j) at hsum
  clear_value flat nested original
  exact sum_refinement_indices e flat nested original hindex hsum

end AtiyahSinger
