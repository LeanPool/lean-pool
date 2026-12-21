/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.EquivariantCotangentAction
public import LeanPool.AtiyahSinger.Geometry.OpenCotangent
public import LeanPool.AtiyahSinger.Topology.EquivariantClopenKZero

/-!
# Equivariant cotangent K theory on an invariant clopen partition

Public module ID: M1774.

The original cotangent inclusion of an invariant open submanifold intertwines
the native inverse-differential lifts of the same base action. A finite clopen
partition then decomposes the original equivariant support K group by actual
proper pullbacks to the native cotangent spaces of its pieces. The additive
equivalence has exactly those pullbacks as its forward map.

Sources: SG III.1 (1.6), III.3 coordinate covariance, and III.13.4 provide the
geometric cotangent identifications; KA II.1.26 gives the ordinary compact-space
finite decomposition. The equivariant compact-support specialization is the original
presentation argument already recorded in EquivariantClopenKZero, combined
with the actual cotangent inclusion. It is a project supplement, not a claim
that those book passages separately state this native-carrier formulation.

Properness follows from closedness of the base pieces, not compactness of the
cotangent fibers. No compactness of the group or base, Lie-group inversion,
Hausdorffness, globally constant rank, or nonempty-piece condition is used.
The supplied actions on the pieces must agree with the original base action.
The original action comparison and finite decomposition are proved below.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle TopologicalSpace
open scoped Manifold ContDiff Topology


variable {V HG : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ V HG)
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [ChartedSpace HG G]
  {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [hM : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [MulAction G M] [ContinuousSMul G M]
  [ContMDiffSMul IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G M]

include hM in
omit [IsTopologicalGroup G] [ContinuousSMul G M] in
/-- The actual open cotangent inclusion intertwines the native inverse-differential actions. -/
theorem cotangentOpenInclusion_smul (U : Opens M)
    [MulAction G U]
    [ContMDiffSMul IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G U]
    (heq : ∀ (g : G) (x : U), ((g • x : U) : M) = g • (x : M)) :
    letI := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
    letI := smoothCotangentMulAction (n := n) (G := G) (M := U) IG
    ∀ (g : G) (z : CotangentTotalSpace (n := n) (M := U)),
      cotangentOpenInclusion U (g • z) = g • cotangentOpenInclusion U z := by
  classical
  let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
  let H := EuclideanSpace ℝ (Fin n)
  -- Compare the same action in the inherited charts of the open submanifold.
  have hderiv (k : G) (x : U) :
      mfderiv I I (fun y : U ↦ k • y) x =
        mfderiv I I (fun y : M ↦ k • y) x.val := by
    have hchart : (chartAt H x.val).symm =ᶠ[𝓝 (chartAt H x x)]
        Subtype.val ∘ (chartAt H x).symm := by
      filter_upwards [(chartAt H x).open_target.mem_nhds
        ((chartAt H x).map_source (mem_chart_source H x))] with w hw
      exact ((chartAt H x.val).subtypeRestr_symm_eqOn ⟨x⟩) hw
    have hlocal : writtenInExtChartAt I I x (fun y : U ↦ k • y) =ᶠ[
        𝓝 (extChartAt I x x)]
        writtenInExtChartAt I I x.val (fun y : M ↦ k • y) := by
      filter_upwards [hchart] with w hw
      simp only [writtenInExtChartAt, extChartAt_coe, extChartAt_coe_symm,
        I, Function.comp_def]
      change chartAt H (k • x).val ((k • ((chartAt H x).symm w) : U) : M) =
        chartAt H (k • x.val) (k • ((chartAt H x.val).symm w))
      rw [heq, heq, hw]
      rfl
    have hu : MDifferentiableAt I I (fun y : U ↦ k • y) x :=
      (Diffeomorph.smul IG I ∞ k).contMDiff.mdifferentiable (by simp) x
    have hm : MDifferentiableAt I I (fun y : M ↦ k • y) x.val :=
      (Diffeomorph.smul IG I ∞ k).contMDiff.mdifferentiable (by simp) x.val
    exact hu.mfderiv_abuse.trans (hlocal.fderivWithin_eq_of_nhds.trans hm.mfderiv_abuse.symm)
  -- The original covector is precomposed with these equal inverse differentials.
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
  let := smoothCotangentMulAction (n := n) (G := G) (M := U) IG
  intro g z
  apply Bundle.TotalSpace.ext (heq g z.proj)
  apply heq_of_eq
  change z.snd.comp (mfderiv I I (fun y : U ↦ g⁻¹ • y) (g • z.proj)) =
    z.snd.comp (mfderiv I I (fun y : M ↦ g⁻¹ • y) (g • z.proj.val))
  rw [hderiv, heq]
  rfl

variable [hG : IsManifold IG ∞ G]
  {ι : Type*} (U : ι → Opens M)
  [∀ i, MulAction G (U i)] [∀ i, ContinuousSMul G (U i)]
  [∀ i, ContMDiffSMul IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G (U i)]
  (hclosed : ∀ i : ι, IsClosed (U i : Set M))
  (heq : ∀ (i : ι) (g : G) (x : U i), ((g • x : U i) : M) = g • (x : M))

/-- Restrict along the actual proper cotangent inclusions with their native lifted actions. -/
def equivariantCotangentClopenRestrict :
    letI := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
    letI := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
    letI : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
      ContMDiffSMul.continuousSMul (I := IG)
        (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
    letI : ∀ i, MulAction G (CotangentTotalSpace (n := n) (M := U i)) :=
      fun i ↦ smoothCotangentMulAction (n := n) (G := G) (M := U i) IG
    letI : ∀ i, ContMDiffSMul IG
        (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞ G
        (CotangentTotalSpace (n := n) (M := U i)) :=
      fun i ↦ contMDiffSMul_smoothCotangent (n := n) (G := G) (M := U i) IG
    letI : ∀ i, ContinuousSMul G (CotangentTotalSpace (n := n) (M := U i)) :=
      fun _i ↦ ContMDiffSMul.continuousSMul (I := IG)
        (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
    EquivariantSupportTripleKZero G (CotangentTotalSpace (n := n) (M := M)) →+
      (∀ i : ι, EquivariantSupportTripleKZero G
        (CotangentTotalSpace (n := n) (M := U i))) :=
  letI := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
  letI := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
  letI : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
    ContMDiffSMul.continuousSMul (I := IG)
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
  letI : ∀ i, MulAction G (CotangentTotalSpace (n := n) (M := U i)) :=
    fun i ↦ smoothCotangentMulAction (n := n) (G := G) (M := U i) IG
  letI : ∀ i, ContMDiffSMul IG
      (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞ G
      (CotangentTotalSpace (n := n) (M := U i)) :=
    fun i ↦ contMDiffSMul_smoothCotangent (n := n) (G := G) (M := U i) IG
  letI : ∀ i, ContinuousSMul G (CotangentTotalSpace (n := n) (M := U i)) :=
    fun _i ↦ ContMDiffSMul.continuousSMul (I := IG)
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
  AddMonoidHom.pi fun i ↦
    equivariantSupportTripleKZeroPullback
      ⟨cotangentOpenInclusion (U i),
        (isOpenEmbedding_cotangentOpenInclusion (U i)).continuous⟩
      (cotangentOpenInclusion_smul IG (U i) (heq i))
      (isProperMap_cotangentOpenInclusion (U i) (hclosed i))


private def cotangentOpenInclusionHomeomorph (W : Opens M) :
    CotangentTotalSpace (n := n) (M := W) ≃ₜ
      {z : CotangentTotalSpace (n := n) (M := M) // z.proj ∈ W} where
  toFun z := ⟨cotangentOpenInclusion W z, z.proj.property⟩
  invFun z := ⟨⟨z.val.proj, z.property⟩, z.val.snd⟩
  left_inv z := by cases z; rfl
  right_inv z := by cases z; rfl
  continuous_toFun := (isOpenEmbedding_cotangentOpenInclusion W).continuous.subtype_mk _
  continuous_invFun := by
    apply (isOpenEmbedding_cotangentOpenInclusion W).isEmbedding.continuous_iff.mpr
    change Continuous (Subtype.val :
      {z : CotangentTotalSpace (n := n) (M := M) // z.proj ∈ W} → CotangentTotalSpace)
    exact continuous_subtype_val

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem equivariant_into_subtype {X Y : Type*} [SMul G X] [SMul G Y]
    {S : Set Y} [SMul G S] (e : X → S)
    (he : ∀ (g : G) (x : X), (e (g • x)).val = g • (e x).val)
    (hS : ∀ (g : G) (y : S), (g • y : S).val = g • y.val) :
    ∀ (g : G) (x : X), e (g • x) = g • e x :=
  fun g x ↦ Subtype.ext ((he g x).trans (hS g (e x)).symm)

private theorem equivariantSupportTripleKZeroPullback_bijective_of_homeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G X] [ContinuousSMul G X] [MulAction G Y] [ContinuousSMul G Y]
    (e : X ≃ₜ Y) (he : ∀ (g : G) (x : X), e (g • x) = g • e x) :
    Function.Bijective (equivariantSupportTripleKZeroPullback
      ⟨e, e.continuous⟩ he e.isProperMap) := by
  have hes (g : G) (y : Y) : e.symm (g • y) = g • e.symm y := by
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  let f : C(X, Y) := ⟨e, e.continuous⟩
  let b : C(Y, X) := ⟨e.symm, e.symm.continuous⟩
  let forward := equivariantSupportTripleKZeroPullback f he e.isProperMap
  let backward := equivariantSupportTripleKZeroPullback b hes e.symm.isProperMap
  have hBF : backward.comp forward = AddMonoidHom.id _ := by
    dsimp only [backward, forward]
    rw [← equivariantSupportTripleKZeroPullback_comp]
    have hid : f.comp b = ContinuousMap.id Y := ContinuousMap.ext e.apply_symm_apply
    simp only [hid, equivariantSupportTripleKZeroPullback_id]
  have hFB : forward.comp backward = AddMonoidHom.id _ := by
    dsimp only [backward, forward]
    rw [← equivariantSupportTripleKZeroPullback_comp]
    have hid : b.comp f = ContinuousMap.id X := ContinuousMap.ext e.symm_apply_apply
    simp only [hid, equivariantSupportTripleKZeroPullback_id]
  change Function.Bijective forward
  constructor
  · intro x y hxy
    have h : (backward.comp forward) x = (backward.comp forward) y := congrArg backward hxy
    rw [hBF] at h
    exact h
  · intro y
    exact ⟨backward y, DFunLike.congr_fun hFB y⟩

private theorem bijective_of_equivariant_clopen_factorization
    {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    {J : Type*} [Finite J] (P : J → Opens X)
    [∀ i, MulAction G (P i)] [∀ i, ContinuousSMul G (P i)]
    {Y : J → Type*} [∀ i, TopologicalSpace (Y i)]
    [∀ i, MulAction G (Y i)] [∀ i, ContinuousSMul G (Y i)]
    (hpclosed : ∀ i, IsClosed (P i : Set X))
    (hpeq : ∀ i (g : G) (z : P i), (g • z : P i).val = g • z.val)
    (hpdisjoint : Pairwise (fun i j ↦ Disjoint (P i : Set X) (P j)))
    (hpcover : (⋃ i, (P i : Set X)) = Set.univ)
    (e : ∀ i, Y i ≃ₜ P i) (he : ∀ i (g : G) (z : Y i), e i (g • z) = g • e i z)
    (T : EquivariantSupportTripleKZero G X → ∀ i, EquivariantSupportTripleKZero G (Y i))
    (hT : ∀ x i, T x i = equivariantSupportTripleKZeroPullback
      ⟨e i, (e i).continuous⟩ (he i) (e i).isProperMap
      (equivariantSupportTripleKZeroClopenRestrict P hpclosed hpeq x i)) :
    Function.Bijective T := by
  let R := equivariantSupportTripleKZeroClopenRestrict P hpclosed hpeq
  let F (i : J) := equivariantSupportTripleKZeroPullback
    ⟨e i, (e i).continuous⟩ (he i) (e i).isProperMap
  have heq : T = Pi.map (fun i ↦ ⇑(F i)) ∘ R := funext (fun x ↦ funext (hT x))
  rw [heq]
  exact (Function.Bijective.piMap (fun i ↦
    equivariantSupportTripleKZeroPullback_bijective_of_homeomorph (e i) (he i))).comp
    (equivariantSupportTripleKZeroClopenRestrict_bijective P hpclosed hpeq hpdisjoint hpcover)

private theorem bijective_clopenPullback_of_homeomorphs
    {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    {J : Type*} [Finite J] (P : J → Opens X)
    {Y : J → Type*} [∀ i, TopologicalSpace (Y i)]
    [∀ i, MulAction G (Y i)] [∀ i, ContinuousSMul G (Y i)]
    (hclosed : ∀ i, IsClosed (P i : Set X))
    (hinvariant : ∀ i (g : G) (z : P i), g • z.val ∈ P i)
    (hdisjoint : Pairwise (fun i j ↦ Disjoint (P i : Set X) (P j)))
    (hcover : (⋃ i, (P i : Set X)) = Set.univ)
    (e : ∀ i, Y i ≃ₜ P i)
    (he : ∀ i (g : G) (y : Y i), (e i (g • y)).val = g • (e i y).val)
    (T : EquivariantSupportTripleKZero G X → ∀ i, EquivariantSupportTripleKZero G (Y i))
    (hT : ∀ x i, T x i = equivariantSupportTripleKZeroPullback
      ⟨fun y ↦ (e i y).val, continuous_subtype_val.comp (e i).continuous⟩
      (he i) ((hclosed i).isProperMap_subtypeVal.comp (e i).isProperMap) x) :
    Function.Bijective T := by
  let action (i : J) : MulAction G (P i) :=
    { smul g z := ⟨g • z.val, hinvariant i g z⟩
      one_smul z := Subtype.ext (one_smul G z.val)
      mul_smul g h z := Subtype.ext (mul_smul g h z.val) }
  let _ : ∀ i, MulAction G (P i) := action
  let : ∀ i, ContinuousSMul G (P i) := fun _ ↦
    ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  have hsub (i : J) (g : G) (z : P i) : (g • z : P i).val = g • z.val := rfl
  have hequiv (i : J) := equivariant_into_subtype (e i) (he i) (hsub i)
  refine bijective_of_equivariant_clopen_factorization P hclosed hsub hdisjoint hcover e hequiv T ?_
  intro x i
  let inclusion : C(P i, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let component : C(Y i, P i) := ⟨e i, (e i).continuous⟩
  have hcomp := equivariantSupportTripleKZeroPullback_comp inclusion component
    (hsub i) (hequiv i) (hclosed i).isProperMap_subtypeVal (e i).isProperMap
  exact (hT x i).trans (DFunLike.congr_fun hcomp x)

/-- A finite invariant clopen partition gives a bijective actual cotangent restriction. -/
theorem equivariantCotangentClopenRestrict_bijective [Finite ι]
    (hdisjoint : Pairwise (fun i j ↦ Disjoint (U i : Set M) (U j : Set M)))
    (hcover : (⋃ i : ι, (U i : Set M)) = Set.univ) :
    letI := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
    letI := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
    letI : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
      ContMDiffSMul.continuousSMul (I := IG)
        (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
    letI : ∀ i, MulAction G (CotangentTotalSpace (n := n) (M := U i)) :=
      fun i ↦ smoothCotangentMulAction (n := n) (G := G) (M := U i) IG
    letI : ∀ i, ContMDiffSMul IG
        (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞ G
        (CotangentTotalSpace (n := n) (M := U i)) :=
      fun i ↦ contMDiffSMul_smoothCotangent (n := n) (G := G) (M := U i) IG
    letI : ∀ i, ContinuousSMul G (CotangentTotalSpace (n := n) (M := U i)) :=
      fun _i ↦ ContMDiffSMul.continuousSMul (I := IG)
        (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
    Function.Bijective (equivariantCotangentClopenRestrict (n := n) IG U hclosed heq) := by
  classical
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
  let := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
  let : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
    ContMDiffSMul.continuousSMul (I := IG)
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
  let : ∀ i, MulAction G (CotangentTotalSpace (n := n) (M := U i)) :=
    fun i ↦ smoothCotangentMulAction (n := n) (G := G) (M := U i) IG
  let : ∀ i, ContMDiffSMul IG
      (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞ G
      (CotangentTotalSpace (n := n) (M := U i)) :=
    fun i ↦ contMDiffSMul_smoothCotangent (n := n) (G := G) (M := U i) IG
  let : ∀ i, ContinuousSMul G (CotangentTotalSpace (n := n) (M := U i)) :=
    fun _i ↦ ContMDiffSMul.continuousSMul (I := IG)
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
  have heNative (i : ι) := cotangentOpenInclusion_smul (n := n) (M := M)
    IG (U i) (heq i)
  -- Pull the original partition back along the native cotangent projection.
  let P : ι → Opens (CotangentTotalSpace (n := n) (M := M)) := fun i ↦
    ⟨{z | z.proj ∈ U i}, (U i).isOpen.preimage cotangentProjection.continuous⟩
  have hpclosed (i : ι) : IsClosed (P i : Set (CotangentTotalSpace (n := n) (M := M))) :=
    (hclosed i).preimage cotangentProjection.continuous
  have hpinv (i : ι) (g : G) (z : P i) : g • z.val ∈ P i := by
    change g • z.val.proj ∈ U i
    rw [← heq i g ⟨z.val.proj, z.property⟩]
    exact (g • (⟨z.val.proj, z.property⟩ : U i)).property
  -- The identification retains exactly the original base point and covector.
  let e (i : ι) : CotangentTotalSpace (n := n) (M := U i) ≃ₜ P i :=
    cotangentOpenInclusionHomeomorph (U i)
  have hpdisjoint : Pairwise (fun i j ↦ Disjoint
      (P i : Set (CotangentTotalSpace (n := n) (M := M))) (P j)) := by
    intro i j hij
    exact (hdisjoint hij).preimage _
  have hpcover : (⋃ i, (P i : Set (CotangentTotalSpace (n := n) (M := M)))) =
      Set.univ := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hz : z.proj ∈ ⋃ i, (U i : Set M) := by rw [hcover]; trivial
    exact (Set.mem_iUnion.mp hz).imp fun i hi ↦ hi
  exact bijective_clopenPullback_of_homeomorphs P hpclosed hpinv hpdisjoint hpcover e heNative
    (equivariantCotangentClopenRestrict IG U hclosed heq) (fun _ _ ↦ rfl)


/-- The cotangent decomposition whose forward map is the specified proper restriction. -/
def equivariantCotangentClopenEquiv [Finite ι]
    (hdisjoint : Pairwise (fun i j ↦ Disjoint (U i : Set M) (U j : Set M)))
    (hcover : (⋃ i : ι, (U i : Set M)) = Set.univ) :
    letI := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
    letI := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
    letI : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
      ContMDiffSMul.continuousSMul (I := IG)
        (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
    letI : ∀ i, MulAction G (CotangentTotalSpace (n := n) (M := U i)) :=
      fun i ↦ smoothCotangentMulAction (n := n) (G := G) (M := U i) IG
    letI : ∀ i, ContMDiffSMul IG
        (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞ G
        (CotangentTotalSpace (n := n) (M := U i)) :=
      fun i ↦ contMDiffSMul_smoothCotangent (n := n) (G := G) (M := U i) IG
    letI : ∀ i, ContinuousSMul G (CotangentTotalSpace (n := n) (M := U i)) :=
      fun _i ↦ ContMDiffSMul.continuousSMul (I := IG)
        (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
    EquivariantSupportTripleKZero G (CotangentTotalSpace (n := n) (M := M)) ≃+
      (∀ i : ι, EquivariantSupportTripleKZero G
        (CotangentTotalSpace (n := n) (M := U i))) :=
  letI := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
  letI := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
  letI : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
    ContMDiffSMul.continuousSMul (I := IG)
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
  letI : ∀ i, MulAction G (CotangentTotalSpace (n := n) (M := U i)) :=
    fun i ↦ smoothCotangentMulAction (n := n) (G := G) (M := U i) IG
  letI : ∀ i, ContMDiffSMul IG
      (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞ G
      (CotangentTotalSpace (n := n) (M := U i)) :=
    fun i ↦ contMDiffSMul_smoothCotangent (n := n) (G := G) (M := U i) IG
  letI : ∀ i, ContinuousSMul G (CotangentTotalSpace (n := n) (M := U i)) :=
    fun _i ↦ ContMDiffSMul.continuousSMul (I := IG)
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
  AddEquiv.ofBijective _
    (equivariantCotangentClopenRestrict_bijective (n := n) IG U hclosed heq hdisjoint hcover)

end AtiyahSinger
