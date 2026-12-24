/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.EquivariantCompactSourceExcision
public import LeanPool.AtiyahSinger.Geometry.OpenProductCoordinates
import LeanPool.AtiyahSinger.Geometry.EquivariantCotangentActionContinuity
public import LeanPool.AtiyahSinger.Topology.EquivariantDifferentGroupProduct
public import LeanPool.AtiyahSinger.Topology.EquivariantDifferentGroupOpen
public import LeanPool.AtiyahSinger.Topology.EquivariantOpenHomeomorph

/-!
# The index of a product supported on two clopen pieces

Public module ID: M0483.

The actual open product diffeomorphism and its inverse-dual cotangent map
commute with the specified cotangent splitting. Open extension naturality of
the independent-group support product therefore identifies the same class
on the ambient product. Compact-source excision preserves its full index.
This is the clopen assembly step for the analytic external-product formula;
no fixed rank, nonempty base or positive dimension is required.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle TopologicalSpace Topology
open scoped Manifold ContDiff


private theorem equivariantExternalProduct_openPushforward_commutes
    {K L Source Target U V X Y : Type*}
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
    [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [CompactSpace L] [T2Space L]
    [TopologicalSpace Source] [MulAction (K × L) Source] [ContinuousSMul (K × L) Source]
    [LocallyCompactSpace Source] [T2Space Source]
    [TopologicalSpace Target] [MulAction (K × L) Target] [ContinuousSMul (K × L) Target]
    [LocallyCompactSpace Target] [T2Space Target]
    [TopologicalSpace U] [MulAction K U] [ContinuousSMul K U] [LocallyCompactSpace U] [T2Space U]
    [TopologicalSpace V] [MulAction L V] [ContinuousSMul L V] [LocallyCompactSpace V] [T2Space V]
    [TopologicalSpace X] [MulAction K X] [ContinuousSMul K X] [LocallyCompactSpace X] [T2Space X]
    [TopologicalSpace Y] [MulAction L Y] [ContinuousSMul L Y] [LocallyCompactSpace Y] [T2Space Y]
    (c : Target ≃ₜ X × Y) (d : Source ≃ₜ U × V)
    (j : C(Source, Target)) (f : C(U, X)) (g : C(V, Y))
    (hj : IsOpenEmbedding j) (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (hfe : ∀ (k : K) u, f (k • u) = k • f u)
    (hge : ∀ (l : L) v, g (l • v) = l • g v)
    (hje : ∀ (k : K × L) z, j (k • z) = k • j z)
    (hsquare : ∀ z, c (j z) = (f.prodMap g) (d z))
    (a : EquivariantSupportTripleKZero K U) (b : EquivariantSupportTripleKZero L V) :
    letI : MulAction (K × L) U :=
      MulAction.compHom U (ContinuousMonoidHom.fst K L).toMonoidHom
    letI : ContinuousSMul (K × L) U :=
      MulAction.continuousSMul_compHom (ContinuousMonoidHom.fst K L).continuous
    letI : MulAction (K × L) V :=
      MulAction.compHom V (ContinuousMonoidHom.snd K L).toMonoidHom
    letI : ContinuousSMul (K × L) V :=
      MulAction.continuousSMul_compHom (ContinuousMonoidHom.snd K L).continuous
    letI : MulAction (K × L) X :=
      MulAction.compHom X (ContinuousMonoidHom.fst K L).toMonoidHom
    letI : ContinuousSMul (K × L) X :=
      MulAction.continuousSMul_compHom (ContinuousMonoidHom.fst K L).continuous
    letI : MulAction (K × L) Y :=
      MulAction.compHom Y (ContinuousMonoidHom.snd K L).toMonoidHom
    letI : ContinuousSMul (K × L) Y :=
      MulAction.continuousSMul_compHom (ContinuousMonoidHom.snd K L).continuous
    ∀ (hc : ∀ (k : K × L) x, c (k • x) = k • c x)
      (hd : ∀ (k : K × L) z, d (k • z) = k • d z),
    equivariantSupportTripleKZeroPullback ⟨c, c.continuous⟩ hc c.isProperMap
        (equivariantSupportKZeroDifferentGroupExternalProduct
          (equivariantSupportTripleKZeroOpenPushforward f hf hfe a)
          (equivariantSupportTripleKZeroOpenPushforward g hg hge b)) =
      equivariantSupportTripleKZeroOpenPushforward j hj hje
        (equivariantSupportTripleKZeroPullback ⟨d, d.continuous⟩ hd d.isProperMap
          (equivariantSupportKZeroDifferentGroupExternalProduct a b)) := by
  let : MulAction (K × L) U :=
    MulAction.compHom U (ContinuousMonoidHom.fst K L).toMonoidHom
  let : ContinuousSMul (K × L) U :=
    MulAction.continuousSMul_compHom (ContinuousMonoidHom.fst K L).continuous
  let : MulAction (K × L) V :=
    MulAction.compHom V (ContinuousMonoidHom.snd K L).toMonoidHom
  let : ContinuousSMul (K × L) V :=
    MulAction.continuousSMul_compHom (ContinuousMonoidHom.snd K L).continuous
  let : MulAction (K × L) X :=
    MulAction.compHom X (ContinuousMonoidHom.fst K L).toMonoidHom
  let : ContinuousSMul (K × L) X :=
    MulAction.continuousSMul_compHom (ContinuousMonoidHom.fst K L).continuous
  let : MulAction (K × L) Y :=
    MulAction.compHom Y (ContinuousMonoidHom.snd K L).toMonoidHom
  let : ContinuousSMul (K × L) Y :=
    MulAction.continuousSMul_compHom (ContinuousMonoidHom.snd K L).continuous
  intro hc hd
  have hproduct := equivariantSupportKZeroDifferentGroupExternalProduct_openPushforward
    f hf hfe g hg hge a b
  exact (congrArg (equivariantSupportTripleKZeroPullback ⟨c, c.continuous⟩ hc c.isProperMap)
    hproduct.symm).trans
      (equivariantSupportTripleKZeroPullback_openPushforward_commutes c d j (f.prodMap g)
        hj (hf.prodMap hg) hc hd hje
        (fun k z ↦ Prod.ext (hfe k.1 z.1) (hge k.2 z.2)) hsquare
        (equivariantSupportKZeroDifferentGroupExternalProduct a b))

variable {VG VH G H : Type*}
  [NormedAddCommGroup VG] [NormedSpace ℝ VG] [FiniteDimensional ℝ VG]
  [NormedAddCommGroup VH] [NormedSpace ℝ VH] [FiniteDimensional ℝ VH]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace VG G]
  [LieGroup 𝓘(ℝ, VG) ∞ G] [CompactSpace G] [T2Space G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [ChartedSpace VH H]
  [LieGroup 𝓘(ℝ, VH) ∞ H] [CompactSpace H] [T2Space H]
  {n m : ℕ} {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ N]
  [T2Space N] [SecondCountableTopology N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N]
  [MulAction G M] [ContinuousSMul G M]
  [MulAction H N] [ContinuousSMul H N]
  [ContMDiffSMul 𝓘(ℝ, VG) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G M]
  [ContMDiffSMul 𝓘(ℝ, VH) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ H N]

attribute [local instance] t2Space_cotangent locallyCompactSpace_cotangent

/-- The original two support classes pulled back to the actual cotangent of the product. -/
def equivariantCotangentKZeroExternalProduct :
    letI : ChartedSpace (VG × VH) (G × H) := prodChartedSpace VG G VH H
    letI : LieGroup 𝓘(ℝ, VG × VH) ∞ (G × H) := by
      rw [modelWithCornersSelf_prod]
      exact Prod.instLieGroup
        (I := 𝓘(ℝ, VG)) (I' := 𝓘(ℝ, VH))
    letI : MulAction (G × H) M :=
      MulAction.compHom M (ContinuousMonoidHom.fst G H).toMonoidHom
    letI : ContinuousSMul (G × H) M :=
      MulAction.continuousSMul_compHom (ContinuousMonoidHom.fst G H).continuous
    letI : MulAction (G × H) N :=
      MulAction.compHom N (ContinuousMonoidHom.snd G H).toMonoidHom
    letI : ContinuousSMul (G × H) N :=
      MulAction.continuousSMul_compHom (ContinuousMonoidHom.snd G H).continuous
    letI := euclideanProductChartedSpace (n := n) (m := m) M N
    letI := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
    letI := contMDiffSMul_euclideanProduct (n := n) (m := m)
      (VG := VG) (VH := VH) (G := G) (H := H) M N
    letI := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    letI := continuousSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    letI := smoothCotangentMulAction (n := m) (G := H) (M := N) 𝓘(ℝ, VH)
    letI := continuousSMul_smoothCotangent (n := m) (G := H) (M := N) 𝓘(ℝ, VH)
    letI := smoothCotangentMulAction (n := n + m) (G := G × H) (M := M × N) 𝓘(ℝ, VG × VH)
    letI := continuousSMul_smoothCotangent (n := n + m) (G := G × H) (M := M × N) 𝓘(ℝ, VG × VH)
    EquivariantSupportTripleKZero G (CotangentTotalSpace (n := n) (M := M)) →+
      EquivariantSupportTripleKZero H (CotangentTotalSpace (n := m) (M := N)) →+
        EquivariantSupportTripleKZero (G × H)
          (CotangentTotalSpace (n := n + m) (M := M × N)) := by
  letI : ChartedSpace (VG × VH) (G × H) := prodChartedSpace VG G VH H
  letI : LieGroup 𝓘(ℝ, VG × VH) ∞ (G × H) := by
    rw [modelWithCornersSelf_prod]
    exact Prod.instLieGroup
      (I := 𝓘(ℝ, VG)) (I' := 𝓘(ℝ, VH))
  letI : MulAction (G × H) M :=
    MulAction.compHom M (ContinuousMonoidHom.fst G H).toMonoidHom
  letI : ContinuousSMul (G × H) M :=
    MulAction.continuousSMul_compHom (ContinuousMonoidHom.fst G H).continuous
  letI : MulAction (G × H) N :=
    MulAction.compHom N (ContinuousMonoidHom.snd G H).toMonoidHom
  letI : ContinuousSMul (G × H) N :=
    MulAction.continuousSMul_compHom (ContinuousMonoidHom.snd G H).continuous
  letI := euclideanProductChartedSpace (n := n) (m := m) M N
  letI := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
  letI := contMDiffSMul_euclideanProduct (n := n) (m := m)
    (VG := VG) (VH := VH) (G := G) (H := H) M N
  letI := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
  letI := continuousSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
  letI := smoothCotangentMulAction (n := m) (G := H) (M := N) 𝓘(ℝ, VH)
  letI := continuousSMul_smoothCotangent (n := m) (G := H) (M := N) 𝓘(ℝ, VH)
  letI := smoothCotangentMulAction (n := n + m) (G := G × H) (M := M × N) 𝓘(ℝ, VG × VH)
  letI := continuousSMul_smoothCotangent (n := n + m) (G := G × H) (M := M × N) 𝓘(ℝ, VG × VH)
  letI : MulAction (G × H) (CotangentTotalSpace (n := n) (M := M)) :=
    MulAction.compHom _ (ContinuousMonoidHom.fst G H).toMonoidHom
  letI : ContinuousSMul (G × H) (CotangentTotalSpace (n := n) (M := M)) :=
    MulAction.continuousSMul_compHom (ContinuousMonoidHom.fst G H).continuous
  letI : MulAction (G × H) (CotangentTotalSpace (n := m) (M := N)) :=
    MulAction.compHom _ (ContinuousMonoidHom.snd G H).toMonoidHom
  letI : ContinuousSMul (G × H) (CotangentTotalSpace (n := m) (M := N)) :=
    MulAction.continuousSMul_compHom (ContinuousMonoidHom.snd G H).continuous
  -- Keep the original independent-group product and its original compact support.
  let μ := equivariantSupportKZeroDifferentGroupExternalProduct
    (G := G) (H := H)
    (X := CotangentTotalSpace (n := n) (M := M))
    (Y := CotangentTotalSpace (n := m) (M := N))
  let c := cotangentProductHomeomorph (n := n) (m := m) M N
  -- This is proper pullback through the specified inverse-dual and splitting map.
  let p := equivariantSupportTripleKZeroPullback ⟨c, c.continuous⟩
    (cotangentProductHomeomorph_equivariant (n := n) (m := m)
      (VG := VG) (VH := VH) (G := G) (H := H) M N) c.isProperMap
  exact
    { toFun := fun u ↦ p.comp (μ u)
      map_zero' := by
        apply AddMonoidHom.ext
        intro v
        simp
      map_add' := by
        intro u w
        apply AddMonoidHom.ext
        intro v
        simp }

/-- The analytic index of two classes through the original cotangent product. -/
def equivariantCotangentProductIndex :
    letI := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    letI := continuousSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    letI := smoothCotangentMulAction (n := m) (G := H) (M := N) 𝓘(ℝ, VH)
    letI := continuousSMul_smoothCotangent (n := m) (G := H) (M := N) 𝓘(ℝ, VH)
    EquivariantSupportTripleKZero G (CotangentTotalSpace (n := n) (M := M)) →
    EquivariantSupportTripleKZero H (CotangentTotalSpace (n := m) (M := N)) →
      RepresentationGrothendieckGroup (G × H) := by
  letI : ChartedSpace (VG × VH) (G × H) := prodChartedSpace VG G VH H
  letI : LieGroup 𝓘(ℝ, VG × VH) ∞ (G × H) := by
    rw [modelWithCornersSelf_prod]
    exact Prod.instLieGroup
      (I := 𝓘(ℝ, VG)) (I' := 𝓘(ℝ, VH))
  letI : MulAction (G × H) M :=
    MulAction.compHom M (ContinuousMonoidHom.fst G H).toMonoidHom
  letI : ContinuousSMul (G × H) M :=
    MulAction.continuousSMul_compHom (ContinuousMonoidHom.fst G H).continuous
  letI : MulAction (G × H) N :=
    MulAction.compHom N (ContinuousMonoidHom.snd G H).toMonoidHom
  letI : ContinuousSMul (G × H) N :=
    MulAction.continuousSMul_compHom (ContinuousMonoidHom.snd G H).continuous
  letI := euclideanProductChartedSpace (n := n) (m := m) M N
  letI := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
  letI := contMDiffSMul_euclideanProduct (n := n) (m := m)
    (VG := VG) (VH := VH) (G := G) (H := H) M N
  letI : MeasurableSpace (G × H) := borel (G × H)
  letI : BorelSpace (G × H) := ⟨rfl⟩
  intro a b
  exact equivariantAnalyticIndexMap (n := n + m) (VG := VG × VH) (G := G × H) (M := M × N)
    (equivariantCotangentKZeroExternalProduct (VG := VG) (VH := VH) (G := G) (H := H)
      (M := M) (N := N) a b)

-- Keep both product atlases and their native action dictionaries in the same cotangent square.
/-- Two compact open pieces retain the full index of their original cotangent product. -/
theorem equivariantAnalyticIndexMap_clopen_product
    (U : Opens M) (V : Opens N)
    [MulAction G U] [ContinuousSMul G U]
    [ContMDiffSMul 𝓘(ℝ, VG) (𝓡 n) ∞ G U]
    [MulAction H V] [ContinuousSMul H V]
    [ContMDiffSMul 𝓘(ℝ, VH) (𝓡 m) ∞ H V]
    [CompactSpace U] [CompactSpace V]
    (hU : ∀ (g : G) (x : U), ((g • x : U) : M) = g • x.val)
    (hV : ∀ (g : H) (x : V), ((g • x : V) : N) = g • x.val) :
    letI := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    letI := continuousSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    letI := smoothCotangentMulAction (n := m) (G := H) (M := N) 𝓘(ℝ, VH)
    letI := continuousSMul_smoothCotangent (n := m) (G := H) (M := N) 𝓘(ℝ, VH)
    letI := smoothCotangentMulAction (n := n) (G := G) (M := U) 𝓘(ℝ, VG)
    letI := continuousSMul_smoothCotangent (n := n) (G := G) (M := U) 𝓘(ℝ, VG)
    letI := smoothCotangentMulAction (n := m) (G := H) (M := V) 𝓘(ℝ, VH)
    letI := continuousSMul_smoothCotangent (n := m) (G := H) (M := V) 𝓘(ℝ, VH)
    let extensionU : C(CotangentTotalSpace (n := n) (M := U),
        CotangentTotalSpace (n := n) (M := M)) :=
      ⟨cotangentOpenInclusion U, (isOpenEmbedding_cotangentOpenInclusion U).continuous⟩
    let extensionV : C(CotangentTotalSpace (n := m) (M := V),
        CotangentTotalSpace (n := m) (M := N)) :=
      ⟨cotangentOpenInclusion V, (isOpenEmbedding_cotangentOpenInclusion V).continuous⟩
    ∀ (a : EquivariantSupportTripleKZero G (CotangentTotalSpace (n := n) (M := U)))
      (b : EquivariantSupportTripleKZero H (CotangentTotalSpace (n := m) (M := V))),
      let a' := equivariantSupportTripleKZeroOpenPushforward extensionU
        (isOpenEmbedding_cotangentOpenInclusion U) (cotangentOpenInclusion_smul 𝓘(ℝ, VG) U hU) a
      let b' := equivariantSupportTripleKZeroOpenPushforward extensionV
        (isOpenEmbedding_cotangentOpenInclusion V) (cotangentOpenInclusion_smul 𝓘(ℝ, VH) V hV) b
      equivariantCotangentProductIndex (VG := VG) (VH := VH) (G := G) (H := H)
          (M := M) (N := N) a' b' =
        equivariantCotangentProductIndex (VG := VG) (VH := VH) (G := G) (H := H)
          (M := U) (N := V) a b := by
  let : ChartedSpace (VG × VH) (G × H) := prodChartedSpace VG G VH H
  let : LieGroup 𝓘(ℝ, VG × VH) ∞ (G × H) := by
    rw [modelWithCornersSelf_prod]
    exact Prod.instLieGroup
      (I := 𝓘(ℝ, VG)) (I' := 𝓘(ℝ, VH))
  let : MulAction (G × H) M :=
    MulAction.compHom M (ContinuousMonoidHom.fst G H).toMonoidHom
  let : ContinuousSMul (G × H) M :=
    MulAction.continuousSMul_compHom (ContinuousMonoidHom.fst G H).continuous
  let : MulAction (G × H) N :=
    MulAction.compHom N (ContinuousMonoidHom.snd G H).toMonoidHom
  let : ContinuousSMul (G × H) N :=
    MulAction.continuousSMul_compHom (ContinuousMonoidHom.snd G H).continuous
  let := euclideanProductChartedSpace (n := n) (m := m) M N
  let := isManifold_euclideanProductChartedSpace (n := n) (m := m) M N
  let := contMDiffSMul_euclideanProduct (n := n) (m := m)
    (VG := VG) (VH := VH) (G := G) (H := H) M N
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
  let := continuousSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
  let := smoothCotangentMulAction (n := m) (G := H) (M := N) 𝓘(ℝ, VH)
  let := continuousSMul_smoothCotangent (n := m) (G := H) (M := N) 𝓘(ℝ, VH)
  let := smoothCotangentMulAction (n := n + m) (G := G × H) (M := M × N) 𝓘(ℝ, VG × VH)
  let := continuousSMul_smoothCotangent (n := n + m) (G := G × H) (M := M × N) 𝓘(ℝ, VG × VH)
  let : MulAction (G × H) (CotangentTotalSpace (n := n) (M := M)) :=
    MulAction.compHom _ (ContinuousMonoidHom.fst G H).toMonoidHom
  let : ContinuousSMul (G × H) (CotangentTotalSpace (n := n) (M := M)) :=
    MulAction.continuousSMul_compHom (ContinuousMonoidHom.fst G H).continuous
  let : MulAction (G × H) (CotangentTotalSpace (n := m) (M := N)) :=
    MulAction.compHom _ (ContinuousMonoidHom.snd G H).toMonoidHom
  let : ContinuousSMul (G × H) (CotangentTotalSpace (n := m) (M := N)) :=
    MulAction.continuousSMul_compHom (ContinuousMonoidHom.snd G H).continuous
  let : MulAction (G × H) U :=
    MulAction.compHom U (ContinuousMonoidHom.fst G H).toMonoidHom
  let : ContinuousSMul (G × H) U :=
    MulAction.continuousSMul_compHom (ContinuousMonoidHom.fst G H).continuous
  let : MulAction (G × H) V :=
    MulAction.compHom V (ContinuousMonoidHom.snd G H).toMonoidHom
  let : ContinuousSMul (G × H) V :=
    MulAction.continuousSMul_compHom (ContinuousMonoidHom.snd G H).continuous
  let := euclideanProductChartedSpace (n := n) (m := m) U V
  let := isManifold_euclideanProductChartedSpace (n := n) (m := m) U V
  let := contMDiffSMul_euclideanProduct (n := n) (m := m)
    (VG := VG) (VH := VH) (G := G) (H := H) U V
  let := smoothCotangentMulAction (n := n) (G := G) (M := U) 𝓘(ℝ, VG)
  let := continuousSMul_smoothCotangent (n := n) (G := G) (M := U) 𝓘(ℝ, VG)
  let := smoothCotangentMulAction (n := m) (G := H) (M := V) 𝓘(ℝ, VH)
  let := continuousSMul_smoothCotangent (n := m) (G := H) (M := V) 𝓘(ℝ, VH)
  let := smoothCotangentMulAction (n := n + m) (G := G × H) (M := U × V) 𝓘(ℝ, VG × VH)
  let := continuousSMul_smoothCotangent (n := n + m) (G := G × H) (M := U × V) 𝓘(ℝ, VG × VH)
  let : MulAction (G × H) (CotangentTotalSpace (n := n) (M := U)) :=
    MulAction.compHom _ (ContinuousMonoidHom.fst G H).toMonoidHom
  let : ContinuousSMul (G × H) (CotangentTotalSpace (n := n) (M := U)) :=
    MulAction.continuousSMul_compHom (ContinuousMonoidHom.fst G H).continuous
  let : MulAction (G × H) (CotangentTotalSpace (n := m) (M := V)) :=
    MulAction.compHom _ (ContinuousMonoidHom.snd G H).toMonoidHom
  let : ContinuousSMul (G × H) (CotangentTotalSpace (n := m) (M := V)) :=
    MulAction.continuousSMul_compHom (ContinuousMonoidHom.snd G H).continuous
  let : MeasurableSpace (G × H) := borel (G × H)
  let : BorelSpace (G × H) := ⟨rfl⟩
  dsimp only
  intro a b
  let : MulAction (G × H) (CotangentTotalSpace (n := n) (M := M) ×
      CotangentTotalSpace (n := m) (M := N)) := Prod.mulAction
  let : SMul (G × H) (CotangentTotalSpace (n := n) (M := M) ×
      CotangentTotalSpace (n := m) (M := N)) :=
    (Prod.mulAction : MulAction (G × H) (CotangentTotalSpace (n := n) (M := M) ×
      CotangentTotalSpace (n := m) (M := N))).toSMul
  let : MulAction (G × H) (CotangentTotalSpace (n := n) (M := U) ×
      CotangentTotalSpace (n := m) (M := V)) := Prod.mulAction
  let : SMul (G × H) (CotangentTotalSpace (n := n) (M := U) ×
      CotangentTotalSpace (n := m) (M := V)) :=
    (Prod.mulAction : MulAction (G × H) (CotangentTotalSpace (n := n) (M := U) ×
      CotangentTotalSpace (n := m) (M := V))).toSMul
  let W : Opens (M × N) := ⟨(U : Set M) ×ˢ (V : Set N), U.isOpen.prod V.isOpen⟩
  let f := openProductDiffeomorph (n := n) (m := m) U V
  let c : CotangentTotalSpace (n := n + m) (M := M × N) ≃ₜ
      (CotangentTotalSpace (n := n) (M := M) ×
      CotangentTotalSpace (n := m) (M := N)) :=
    cotangentProductHomeomorph (n := n) (m := m) M N
  let d : CotangentTotalSpace (n := n + m) (M := U × V) ≃ₜ
      (CotangentTotalSpace (n := n) (M := U) ×
      CotangentTotalSpace (n := m) (M := V)) :=
    cotangentProductHomeomorph (n := n) (m := m) U V
  have hc := cotangentProductHomeomorph_equivariant
    (n := n) (m := m) (VG := VG) (VH := VH) (G := G) (H := H) M N
  have hd := cotangentProductHomeomorph_equivariant
    (n := n) (m := m) (VG := VG) (VH := VH) (G := G) (H := H) U V
  let jU : C(CotangentTotalSpace (n := n) (M := U),
      CotangentTotalSpace (n := n) (M := M)) :=
    ⟨cotangentOpenInclusion U, (isOpenEmbedding_cotangentOpenInclusion U).continuous⟩
  let jV : C(CotangentTotalSpace (n := m) (M := V),
      CotangentTotalSpace (n := m) (M := N)) :=
    ⟨cotangentOpenInclusion V, (isOpenEmbedding_cotangentOpenInclusion V).continuous⟩
  have hjU := isOpenEmbedding_cotangentOpenInclusion (n := n) U
  have hjV := isOpenEmbedding_cotangentOpenInclusion (n := m) V
  have heU := cotangentOpenInclusion_smul (n := n) 𝓘(ℝ, VG) U hU
  have heV := cotangentOpenInclusion_smul (n := m) 𝓘(ℝ, VH) V hV
  let k := jU.prodMap jV
  have hke (g : G × H) (z : CotangentTotalSpace (n := n) (M := U) ×
      CotangentTotalSpace (n := m) (M := V)) : k (g • z) = g • k z :=
    Prod.ext (heU g.1 z.1) (heV g.2 z.2)
  let j : C(CotangentTotalSpace (n := n + m) (M := U × V),
      CotangentTotalSpace (n := n + m) (M := M × N)) :=
    ⟨fun z ↦ cotangentOpenInclusion W (cotangentDiffeomorph f z),
      (isOpenEmbedding_cotangentOpenInclusion W).continuous.comp
        (cotangentDiffeomorph f).continuous⟩
  have hj : IsOpenEmbedding j :=
    (isOpenEmbedding_cotangentOpenInclusion W).comp (cotangentDiffeomorph f).isOpenEmbedding
  -- Compare the actual cotangent maps before invoking any support-class identity.
  have hsquare (z : CotangentTotalSpace (n := n + m) (M := U × V)) :
      c (j z) = k (d z) := cotangent_openProductDiffeomorph_split U V z
  have hje (g : G × H) (z : CotangentTotalSpace (n := n + m) (M := U × V)) :
      j (g • z) = g • j z := by
    apply c.injective
    rw [hsquare, hc, hsquare, hd, hke]
  let a' := equivariantSupportTripleKZeroOpenPushforward jU hjU heU a
  let b' := equivariantSupportTripleKZeroOpenPushforward jV hjV heV b
  let ambientClass := equivariantCotangentKZeroExternalProduct
    (VG := VG) (VH := VH) (G := G) (H := H) (M := M) (N := N) a' b'
  let openClass := equivariantCotangentKZeroExternalProduct
    (VG := VG) (VH := VH) (G := G) (H := H) (M := U) (N := V) a b
  have hclass : ambientClass =
      equivariantSupportTripleKZeroOpenPushforward j hj hje openClass :=
    equivariantExternalProduct_openPushforward_commutes c d j jU jV hj hjU hjV
      heU heV hje hsquare a b hc hd
  change equivariantAnalyticIndexMap (n := n + m) (VG := VG × VH) (G := G × H) (M := M × N)
      ambientClass =
    equivariantAnalyticIndexMap (n := n + m) (VG := VG × VH) (G := G × H) (M := U × V) openClass
  -- Compact-source excision evaluates this same product class on its native open product.
  exact (congrArg (equivariantAnalyticIndexMap (n := n + m) (VG := VG × VH)
    (G := G × H) (M := M × N)) hclass).trans
      (equivariantAnalyticIndexMap_compactSource_openPushforward
        (n := n + m) (VG := VG × VH) (G := G × H) W f
        (fun g x ↦ Prod.ext (hU g.1 x.1) (hV g.2 x.2)) hje openClass)

end AtiyahSinger
