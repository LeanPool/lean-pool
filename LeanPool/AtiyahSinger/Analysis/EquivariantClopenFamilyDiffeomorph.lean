/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.EquivariantClopenSymbolFamily
public import LeanPool.AtiyahSinger.Analysis.EquivariantSymbolDiffeomorphTransport
public import LeanPool.AtiyahSinger.Geometry.EquivariantClopenDiffeomorph
import LeanPool.AtiyahSinger.Geometry.EquivariantCotangentActionContinuity

/-!
# Actual equivariant symbol families under a diffeomorphism

Public module ID: M0477.

The inverse-image partition has the same finite indexing. On each piece the
same diffeomorphism transports the original symbol data and full index. The
actual cotangent inclusion square and proper pullback composition identify the
reconstructed original K class. This permits arbitrary varying ranks.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle TopologicalSpace
open scoped Manifold ContDiff


variable {VG G : Type*} [NormedAddCommGroup VG] [NormedSpace ℝ VG]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace VG G]
  [LieGroup 𝓘(ℝ, VG) ∞ G] [CompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]
  {n : ℕ} {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [CompactSpace M] [T2Space M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M]
  [MulAction G M] [ContinuousSMul G M]
  [ContMDiffSMul 𝓘(ℝ, VG) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ N]
  [CompactSpace N] [T2Space N] [SecondCountableTopology N]
  [MeasurableSpace N] [BorelSpace N]
  [MulAction G N] [ContinuousSMul G N]
  [ContMDiffSMul 𝓘(ℝ, VG) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G N]

attribute [local instance] t2Space_cotangent locallyCompactSpace_cotangent

omit [IsTopologicalGroup G] [LieGroup 𝓘(ℝ, VG) ∞ G] [CompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace M] [T2Space M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M] [ContinuousSMul G M] [CompactSpace N] [T2Space N]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N] [ContinuousSMul G N] in
private theorem cotangentDiffeomorph_openPreimage_smul
    (e : N ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)), 𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ M)
    (U : Opens M)
    (V : Opens N)
    [MulAction G U]
    [ContMDiffSMul 𝓘(ℝ, VG) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G U]
    [MulAction G V]
    [ContMDiffSMul 𝓘(ℝ, VG) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G V]
    (hu : ∀ (g : G) (x : U), (g • x : U).val = g • x.val)
    (hv : ∀ (g : G) (x : V), (g • x : V).val = g • x.val)
    (d : V ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)), 𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ U)
    (hsquare : ∀ z, cotangentOpenInclusion U (cotangentDiffeomorph d z) =
      cotangentDiffeomorph e (cotangentOpenInclusion V z))
    (he : letI := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
      letI := smoothCotangentMulAction (n := n) (G := G) (M := N) 𝓘(ℝ, VG)
      ∀ (g : G) (z : CotangentTotalSpace (n := n) (M := N)),
        cotangentDiffeomorph e (g • z) = g • cotangentDiffeomorph e z) :
    letI := smoothCotangentMulAction (n := n) (G := G) (M := U) 𝓘(ℝ, VG)
    letI := smoothCotangentMulAction (n := n) (G := G) (M := V) 𝓘(ℝ, VG)
    ∀ (g : G) (z : CotangentTotalSpace (n := n) (M := V)),
      cotangentDiffeomorph d (g • z) = g • cotangentDiffeomorph d z := by
  let IG := 𝓘(ℝ, VG)
  let := smoothCotangentMulAction (n := n) (G := G) (M := U) IG
  let := smoothCotangentMulAction (n := n) (G := G) (M := V) IG
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
  let := smoothCotangentMulAction (n := n) (G := G) (M := N) IG
  exact smul_eq_of_injective_commuting_square (cotangentDiffeomorph d)
    (cotangentOpenInclusion U) (cotangentDiffeomorph e ∘ cotangentOpenInclusion _)
    (isOpenEmbedding_cotangentOpenInclusion U).injective hsquare
    (cotangentOpenInclusion_smul IG U hu)
    (smul_eq_of_comp (cotangentDiffeomorph e) (cotangentOpenInclusion _) he
      (cotangentOpenInclusion_smul IG _ hv))

private def cotangentInverseMap
    (e : M ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)), 𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ N) :
    C(CotangentTotalSpace (n := n) (M := N), CotangentTotalSpace (n := n) (M := M)) :=
  ⟨cotangentDiffeomorph e.symm, (cotangentDiffeomorph e.symm).continuous⟩

omit [CompactSpace M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace N] [T2Space N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N] in
private theorem isProperMap_cotangentInverseMap
    (e : M ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)), 𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ N) :
    IsProperMap (cotangentInverseMap e) :=
  (cotangentDiffeomorph (n := n) (m := n) (M := N) (N := M) e.symm).isProperMap

private theorem exists_clopenSymbolPiece_diffeomorph_pullback
    (a : EquivariantClopenSymbolFamily (n := n) (M := M) (VG := VG) (G := G))
    (e : M ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)), 𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ N)
    (he : ∀ (g : G) (x : M), e (g • x) = g • e x)
    (hcot : letI := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
      letI := smoothCotangentMulAction (n := n) (G := G) (M := N) 𝓘(ℝ, VG)
      ∀ (g : G) (z : CotangentTotalSpace (n := n) (M := N)),
        cotangentDiffeomorph e.symm (g • z) = g • cotangentDiffeomorph e.symm z)
    (hf : ∀ (g : G) (x : N), e.symm (g • x) = g • e.symm x)
    (i : Fin a.partition.size) :
    let IG := 𝓘(ℝ, VG)
    let P := EquivariantClopenSymbolFamily.partition (M := M) (VG := VG) (G := G) a
    let original : P.Symbols (VG := VG) (n := n) :=
      EquivariantClopenSymbolFamily.symbols (M := M) (VG := VG) (G := G) a
    let f : C(N, M) := ⟨e.symm, e.symm.continuous⟩
    let Q := P.pullback f hf
    let j : Fin Q.size := i
    letI := P.mulAction i
    letI := P.continuousSMul i
    letI := P.contMDiffSMul (VG := VG) (n := n) i
    letI := P.compactSpace i
    letI := Q.mulAction
    letI := Q.continuousSMul
    letI := Q.contMDiffSMul (VG := VG) (n := n)
    letI := Q.mulAction j
    letI := Q.continuousSMul j
    letI := Q.contMDiffSMul (VG := VG) (n := n) j
    letI := Q.compactSpace j
    letI := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
    letI := continuousSMul_smoothCotangent (n := n) (G := G) (M := M) IG
    letI := smoothCotangentMulAction (n := n) (G := G) (M := N) IG
    letI := continuousSMul_smoothCotangent (n := n) (G := G) (M := N) IG
    let F := cotangentInverseMap e
    let pull := equivariantSupportTripleKZeroPullback (G := G) F hcot
      (isProperMap_cotangentInverseMap e)
    let input := EquivariantClopenSymbolFamily.kClass (M := M) (VG := VG) (G := G) a
    let restrict := equivariantCotangentClopenRestrict (M := N) (G := G) IG
      Q.piece Q.isClosed Q.equivariant
    ∃ b : EquivariantEllipticSymbolData (n := n) (M := Q.piece j) (VG := VG) (G := G),
      EquivariantEllipticSymbolData.index (M := Q.piece j) b =
        EquivariantEllipticSymbolData.index (M := P.piece i) (original i) ∧
      EquivariantEllipticSymbolData.kClass (M := Q.piece j) b =
        restrict (pull input) j := by
  classical
  let IG := 𝓘(ℝ, VG)
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
  let := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
  let : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
    ContMDiffSMul.continuousSMul (I := IG)
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
  let := smoothCotangentMulAction (n := n) (G := G) (M := N) IG
  let := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := N) IG
  let : ContinuousSMul G (CotangentTotalSpace (n := n) (M := N)) :=
    ContMDiffSMul.continuousSMul (I := IG)
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
  let f : C(N, M) := ⟨e.symm, e.symm.continuous⟩
  let P := a.partition
  let Q := P.pullback f hf
  let := P.mulAction
  let := P.continuousSMul
  let := P.contMDiffSMul (VG := VG) (n := n)
  let := P.compactSpace
  let := Q.mulAction
  let := Q.continuousSMul
  let := Q.contMDiffSMul (VG := VG) (n := n)
  let := Q.compactSpace
  let : ∀ i, MulAction G (CotangentTotalSpace (n := n) (M := P.piece i)) :=
    fun i ↦ smoothCotangentMulAction (n := n) (G := G) (M := P.piece i) IG
  let : ∀ i, ContinuousSMul G (CotangentTotalSpace (n := n) (M := P.piece i)) :=
    fun i ↦ continuousSMul_smoothCotangent (n := n) (G := G) (M := P.piece i) IG
  let : ∀ i, MulAction G (CotangentTotalSpace (n := n) (M := Q.piece i)) :=
    fun i ↦ smoothCotangentMulAction (n := n) (G := G) (M := Q.piece i) IG
  let : ∀ i, ContinuousSMul G (CotangentTotalSpace (n := n) (M := Q.piece i)) :=
    fun i ↦ continuousSMul_smoothCotangent (n := n) (G := G) (M := Q.piece i) IG
  let F : C(CotangentTotalSpace (n := n) (M := N),
      CotangentTotalSpace (n := n) (M := M)) :=
    ⟨cotangentDiffeomorph e.symm, (cotangentDiffeomorph e.symm).continuous⟩
  let pull := equivariantSupportTripleKZeroPullback F hcot
    (cotangentDiffeomorph e.symm).isProperMap
  let Φ := equivariantCotangentClopenEquiv (n := n) IG P.piece P.isClosed
    P.equivariant P.disjoint P.cover
  have ha (i : Fin P.size) : (a.symbols i).kClass =
      equivariantCotangentClopenRestrict IG P.piece P.isClosed P.equivariant a.kClass i := by
    change (a.symbols i).kClass = Φ (Φ.symm (fun j ↦ (a.symbols j).kClass)) i
    rw [Φ.apply_symm_apply]
  let d : Q.piece i ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ P.piece i :=
    openPreimageDiffeomorph e.symm (P.piece i)
  let := P.mulAction i
  let := P.compactSpace i
  let := Q.compactSpace i
  let := Q.mulAction i
  let := P.continuousSMul (i : Fin P.size)
  let := Q.continuousSMul i
  let := P.contMDiffSMul (VG := VG) (n := n) (i : Fin P.size)
  let := Q.contMDiffSMul (VG := VG) (n := n) i
  let := smoothCotangentMulAction (n := n) (G := G) (M := P.piece i) IG
  let := smoothCotangentMulAction (n := n) (G := G) (M := Q.piece i) IG
  let := continuousSMul_smoothCotangent (n := n) (G := G) (M := P.piece i) IG
  let := continuousSMul_smoothCotangent (n := n) (G := G) (M := Q.piece i) IG
  let p : C(CotangentTotalSpace (n := n) (M := P.piece i),
      CotangentTotalSpace (n := n) (M := M)) :=
    ⟨cotangentOpenInclusion (P.piece i),
      (isOpenEmbedding_cotangentOpenInclusion (P.piece i)).continuous⟩
  let q : C(CotangentTotalSpace (n := n) (M := Q.piece i),
      CotangentTotalSpace (n := n) (M := N)) :=
    ⟨cotangentOpenInclusion (Q.piece i),
      (isOpenEmbedding_cotangentOpenInclusion (Q.piece i)).continuous⟩
  have hp (g : G) (z : CotangentTotalSpace (n := n) (M := P.piece i)) :
      p (g • z) = g • p z := cotangentOpenInclusion_smul IG (P.piece i) (P.equivariant i) g z
  have hq (g : G) (z : CotangentTotalSpace (n := n) (M := Q.piece i)) :
      q (g • z) = g • q z := cotangentOpenInclusion_smul IG (Q.piece i) (Q.equivariant i) g z
  have hsquare (z : CotangentTotalSpace (n := n) (M := Q.piece i)) :
      p (cotangentDiffeomorph d z) = F (q z) :=
    cotangentDiffeomorph_openPreimage e.symm (P.piece i) z
  have hd := cotangentDiffeomorph_openPreimage_smul e.symm (P.piece i) (Q.piece i)
    (P.equivariant i) (Q.equivariant i) d hsquare hcot
  have hbase (g : G) (x : P.piece i) : d.symm (g • x) = g • d.symm x := by
    apply Subtype.ext
    change e ((g • x : P.piece i).val) = g • e x.val
    exact (congrArg e (P.equivariant i g x)).trans (he g x.val)
  have pullback := EquivariantEllipticSymbolData.exists_diffeomorph_pullback
    (M := P.piece i) (N := Q.piece i) (a.symbols i) d.symm hbase hd
  let b := pullback.choose
  refine ⟨b, pullback.choose_spec.1, ?_⟩
  have hb := pullback.choose_spec.2
  let D : C(CotangentTotalSpace (n := n) (M := Q.piece i),
      CotangentTotalSpace (n := n) (M := P.piece i)) :=
    ⟨cotangentDiffeomorph d, (cotangentDiffeomorph d).continuous⟩
  have hleft := congrArg
    (equivariantSupportTripleKZeroPullback D hd (cotangentDiffeomorph d).isProperMap) (ha i)
  have hcommute := equivariantSupportTripleKZeroPullback_square p D F q hp hd hcot hq
    (isProperMap_cotangentOpenInclusion _ (P.isClosed i)) (cotangentDiffeomorph d).isProperMap
    (cotangentDiffeomorph e.symm).isProperMap (isProperMap_cotangentOpenInclusion _ (Q.isClosed i))
    (ContinuousMap.ext hsquare) a.kClass
  exact hb.trans (hleft.trans hcommute)

-- Preserve each original local operator through the same native cotangent square.
/-- Diffeomorphisms transport whole families with their original class and full sum index. -/
theorem EquivariantClopenSymbolFamily.exists_diffeomorph_pullback
    (a : EquivariantClopenSymbolFamily (n := n) (M := M) (VG := VG) (G := G))
    (e : M ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)), 𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ N)
    (he : ∀ (g : G) (x : M), e (g • x) = g • e x)
    (hcot : letI := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
      letI := smoothCotangentMulAction (n := n) (G := G) (M := N) 𝓘(ℝ, VG)
      ∀ (g : G) (z : CotangentTotalSpace (n := n) (M := N)),
        cotangentDiffeomorph e.symm (g • z) = g • cotangentDiffeomorph e.symm z) :
    letI := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    letI := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    letI : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
      ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, VG))
        (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
    letI := smoothCotangentMulAction (n := n) (G := G) (M := N) 𝓘(ℝ, VG)
    letI := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := N) 𝓘(ℝ, VG)
    letI : ContinuousSMul G (CotangentTotalSpace (n := n) (M := N)) :=
      ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, VG))
        (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
    ∃ b : EquivariantClopenSymbolFamily (n := n) (M := N) (VG := VG) (G := G),
      b.index = a.index ∧ b.kClass = equivariantSupportTripleKZeroPullback
        ⟨cotangentDiffeomorph e.symm, (cotangentDiffeomorph e.symm).continuous⟩
        hcot (cotangentDiffeomorph e.symm).isProperMap a.kClass := by
  classical
  let IG := 𝓘(ℝ, VG)
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
  let := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
  let : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
    ContMDiffSMul.continuousSMul (I := IG)
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
  let := smoothCotangentMulAction (n := n) (G := G) (M := N) IG
  let := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := N) IG
  let : ContinuousSMul G (CotangentTotalSpace (n := n) (M := N)) :=
    ContMDiffSMul.continuousSMul (I := IG)
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
  let f : C(N, M) := ⟨e.symm, e.symm.continuous⟩
  have hf (g : G) (x : N) : f (g • x) = g • f x := by
    apply e.injective
    change e (e.symm (g • x)) = e (g • e.symm x)
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  let P := a.partition
  let Q := P.pullback f hf
  let := P.mulAction
  let := P.continuousSMul
  let := P.contMDiffSMul (VG := VG) (n := n)
  let := P.compactSpace
  let := Q.mulAction
  let := Q.continuousSMul
  let := Q.contMDiffSMul (VG := VG) (n := n)
  let := Q.compactSpace
  let : ∀ i, MulAction G (CotangentTotalSpace (n := n) (M := Q.piece i)) :=
    fun i ↦ smoothCotangentMulAction (n := n) (G := G) (M := Q.piece i) IG
  let : ∀ i, ContMDiffSMul IG
      (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞ G
      (CotangentTotalSpace (n := n) (M := Q.piece i)) :=
    fun i ↦ contMDiffSMul_smoothCotangent (n := n) (G := G) (M := Q.piece i) IG
  let : ∀ i, ContinuousSMul G (CotangentTotalSpace (n := n) (M := Q.piece i)) :=
    fun i ↦ continuousSMul_smoothCotangent (n := n) (G := G) (M := Q.piece i) IG
  let F : C(CotangentTotalSpace (n := n) (M := N),
      CotangentTotalSpace (n := n) (M := M)) :=
    ⟨cotangentDiffeomorph e.symm, (cotangentDiffeomorph e.symm).continuous⟩
  let pull := equivariantSupportTripleKZeroPullback F hcot
    (cotangentDiffeomorph e.symm).isProperMap
  let symbols : ∀ i : Fin P.size,
      EquivariantEllipticSymbolData (n := n) (M := P.piece i) (VG := VG) (G := G) :=
    a.symbols
  let indices (i : Fin P.size) := (symbols i).index
  -- Pull back each original symbol along the same restricted diffeomorphism.
  have hlocal (i : Fin P.size) :
      letI := Q.mulAction i
      letI := Q.continuousSMul i
      letI := Q.contMDiffSMul (VG := VG) (n := n) i
      letI := Q.compactSpace i
      ∃ b : EquivariantEllipticSymbolData (n := n) (M := Q.piece i) (VG := VG) (G := G),
        b.index = (a.symbols i).index ∧ b.kClass =
          equivariantCotangentClopenRestrict IG Q.piece Q.isClosed Q.equivariant
            (pull a.kClass) i :=
    exists_clopenSymbolPiece_diffeomorph_pullback a e he hcot hf i
  choose b hi hb using hlocal
  let bQ (i : Fin Q.size) :
      letI := Q.mulAction i
      letI := Q.continuousSMul i
      letI := Q.contMDiffSMul (VG := VG) (n := n) i
      EquivariantEllipticSymbolData (n := n) (M := Q.piece i) (VG := VG) (G := G) := b i
  refine ⟨⟨Q, bQ⟩, ?_, ?_⟩
  · let resultIndex (i : Fin Q.size) : RepresentationGrothendieckGroup G := by
      let := Q.mulAction i
      let := Q.continuousSMul i
      let := Q.contMDiffSMul (VG := VG) (n := n) i
      let := Q.compactSpace i
      exact (bQ i).index
    change (∑ i, resultIndex i) = ∑ i, (symbols i).index
    exact Finset.sum_congr rfl (fun i _ ↦ hi i)
  · let Ψ := equivariantCotangentClopenEquiv (n := n) IG Q.piece Q.isClosed
      Q.equivariant Q.disjoint Q.cover
    apply Ψ.injective
    change Ψ (Ψ.symm (fun i ↦ (bQ i).kClass)) = Ψ (pull a.kClass)
    rw [Ψ.apply_symm_apply]
    funext i
    exact hb i

end AtiyahSinger
