/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.FrameSphereVerticalDerivative
public import LeanPool.AtiyahSinger.Geometry.PositiveRieszComparison
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The positive vertical metric comparison in the original frame chart

Public module ID: M1256.

Pull the supplied ambient metric back along the actual affine vertical
stereographic derivative. Compare its Riesz map with the original fiber inner
product, keeping both native bundle topologies. The resulting smooth positive
fiber equivalence depends on the actual real chart coordinate.

The only left inverse chosen in the argument is pointwise and is used to bound
a metric unit ball. No smoothly chosen complement, horizontal lift, compact
base or uniform spectral bound is assumed.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle Function Manifold Topology
open scoped ContDiff

private theorem contMDiffAt_bundleFrameVector
    {H HM M F : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [TopologicalSpace HM]
    [TopologicalSpace M] [ChartedSpace HM M] {I : ModelWithCorners ℝ H HM}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (W : M → Type*) [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
    [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace F W)]
    [FiberBundle F W] [VectorBundle ℝ F W] [ContMDiffVectorBundle ∞ F W I]
    (z : M) (u : F) : ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F y ((trivializationAt F W z).symmL ℝ y u)) z := by
  let t := trivializationAt F W z
  have hz := mem_baseSet_trivializationAt F W z
  apply (t.contMDiffAt_iff (t.mem_source.mpr hz)).mpr
  refine ⟨contMDiffAt_id, ?_⟩
  apply (contMDiffAt_const (c := u)).congr_of_eventuallyEq
  filter_upwards [t.open_baseSet.mem_nhds hz] with y hy
  rw [← t.continuousLinearMapAt_apply_of_mem ℝ hy]
  exact t.continuousLinearMapAt_symmL hy u

private theorem contMDiff_bilinearBundleForm_of_local_coordinates
    {H HM M : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [TopologicalSpace HM]
    [TopologicalSpace M] [ChartedSpace HM M] {I : ModelWithCorners ℝ H HM}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (W : M → Type*) [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
    [∀ x, TopologicalSpace (W x)] [∀ x, IsNormableSpace ℝ (W x)]
    [TopologicalSpace (TotalSpace F W)] [FiberBundle F W] [VectorBundle ℝ F W]
    (b : ∀ z : M, W z →L[ℝ] W z →L[ℝ] ℝ)
    (heval : ∀ (z : M) (u v : F),
      let t := trivializationAt F W z
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ b y (t.symmL ℝ y u) (t.symmL ℝ y v)) z) :
    ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
      (fun z ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) z (b z)) := by
  intro z
  let t := trivializationAt F W z
  let s := trivializationAt ℝ (Bundle.Trivial (M) ℝ) z
  let tDual := t.continuousLinearMap (RingHom.id ℝ) s
  have hz : z ∈ t.baseSet := mem_baseSet_trivializationAt F W z
  let B (y : M) : F →L[ℝ] F →L[ℝ] ℝ :=
    (b y).bilinearComp (t.symmL ℝ y) (t.symmL ℝ y)
  have hB : ContMDiffAt I 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) ∞ B z := by
    rw [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt]
    apply contDiffWithinAt_clm_apply.mpr
    intro u
    apply contDiffWithinAt_clm_apply.mpr
    intro v
    have h := heval z u v
    rw [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt] at h
    apply h.congr (fun x _ ↦ ?_) ?_
    · exact ContinuousLinearMap.bilinearComp_apply _ _ _ u v |>.symm
    · exact ContinuousLinearMap.bilinearComp_apply _ _ _ u v |>.symm
  apply (contMDiffAt_hom_bundle (fun y : M ↦ TotalSpace.mk'
    (F →L[ℝ] F →L[ℝ] ℝ) y (b y))).mpr
  refine ⟨contMDiffAt_id, hB.congr_of_eventuallyEq ?_⟩
  filter_upwards [t.open_baseSet.mem_nhds hz] with y hy
  ext u v
  change ((tDual.continuousLinearMapAt ℝ y) (b y (t.symmL ℝ y u))) v = _
  rw [tDual.continuousLinearMapAt_apply_of_mem ℝ ⟨hy, by simp [s]⟩]
  change (s.continuousLinearMapAt ℝ y) (b y (t.symmL ℝ y u) (t.symmL ℝ y v)) = _
  dsimp only [s, Bundle.Trivial.fiberBundle_trivializationAt']
  rw [Bundle.Trivial.continuousLinearMapAt_trivialization]
  simp only [B, ContinuousLinearMap.id_apply, ContinuousLinearMap.bilinearComp_apply]

private theorem isVonNBounded_bilinearComp_unitBall
    {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (b : E →L[ℝ] E →L[ℝ] ℝ) (k : D →L[ℝ] E) (hk : Injective k)
    (hb : Bornology.IsVonNBounded ℝ {v : E | b v v < 1}) :
    Bornology.IsVonNBounded ℝ {v : D | b (k v) (k v) < 1} := by
  obtain ⟨l, hl⟩ := k.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hk)
  let lC : E →L[ℝ] D := l.toContinuousLinearMap
  apply (hb.image lC).subset
  intro v hv
  exact ⟨k v, hv, DFunLike.congr_fun hl v⟩

private theorem isVonNBounded_innerSL_unitBall
    (D : Type*) [NormedAddCommGroup D] [InnerProductSpace ℝ D] :
    Bornology.IsVonNBounded ℝ {v : D | innerSL ℝ v v < 1} := by
  apply (NormedSpace.isVonNBounded_of_isBounded ℝ
    (Metric.isBounded_ball (x := (0 : D)) (r := 1))).subset
  intro v hv
  change dist v 0 < (1 : ℝ)
  rw [dist_zero_right]
  have hv' : innerSL ℝ v v < (1 : ℝ) := hv
  have hsq : ‖v‖ ^ 2 < (1 : ℝ) :=
    ((innerSL_apply_apply (𝕜 := ℝ) v v).trans (real_inner_self_eq_norm_sq v)) ▸ hv'
  nlinarith [norm_nonneg v]

private theorem contMDiff_pullback_lift
    {X Y EX EY HX HY F : Type*}
    [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
    [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace X] [ChartedSpace HX X] [TopologicalSpace Y] [ChartedSpace HY Y]
    {IX : ModelWithCorners ℝ EX HX} {IY : ModelWithCorners ℝ EY HY}
    {E : Y → Type*} [∀ y, Nonempty (E y)] [∀ y, TopologicalSpace (E y)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    (f : ContMDiffMap IX IY X Y ∞) :
    let W := (f : X → Y) *ᵖ E
    let := FiberBundle.pullback (F := F) (E := E) (⟨f, f.contMDiff.continuous⟩ : C(X, Y))
    ContMDiff (IX.prod 𝓘(ℝ, F)) (IY.prod 𝓘(ℝ, F)) ∞
      (Pullback.lift (f : X → Y) : TotalSpace F W → TotalSpace F E) := by
  intro W _ z
  apply Bundle.contMDiffAt_totalSpace_iff.mpr
  refine ⟨f.contMDiff.contMDiffAt.comp z (Bundle.contMDiffAt_proj W), ?_⟩
  exact (Bundle.contMDiffAt_totalSpace_iff.mp
    (contMDiffAt_id : ContMDiffAt (IX.prod 𝓘(ℝ, F)) (IX.prod 𝓘(ℝ, F)) ∞ id z)).2

variable (r : ℕ) {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [FiniteDimensional ℝ EB]
  {B : Type*} [TopologicalSpace B] [ChartedSpace EB B]
  [IsManifold 𝓘(ℝ, EB) ∞ B]
  (V : B → Type*) [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin r)) V)]
  [FiberBundle (EuclideanSpace ℝ (Fin r)) V]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) V]
  [ContMDiffVectorBundle ∞ (EuclideanSpace ℝ (Fin r)) V 𝓘(ℝ, EB)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, EB) ∞ (EuclideanSpace ℝ (Fin r)) V]

attribute [local instance] orthogonalFrameTopology continuousSMul_orthogonalSphere
  verticalTangentTopology

local notation "R" => EuclideanSpace ℝ (Fin r)
local notation "G" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "P" => OrthogonalFrameBundle r V
local notation "Z" => AssociatedBundle G P (OrthogonalSphere r)

-- Compare the original fiber metric with the metric of the same actual affine derivative.
/-- The original chart has a smooth positive inverse-Riesz comparison on its vector fibers. -/
theorem exists_frameSphere_verticalRieszComparison
    (g : letI := continuousSMul_orthogonalFrame r V 𝓘(ℝ, EB)
      let S := smoothOrthogonalFrameAtlas r V 𝓘(ℝ, EB)
      letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      ContMDiffRiemannianMetric 𝓘(ℝ, EB × R) ∞ (EB × R)
        (TangentSpace 𝓘(ℝ, EB × R) : Z → Type _)) :
    let := continuousSMul_orthogonalFrame r V 𝓘(ℝ, EB)
    let S := smoothOrthogonalFrameAtlas r V 𝓘(ℝ, EB)
    let := associatedSphereChartedSpace S
    let := associatedSphereIsManifold S
    let I := 𝓘(ℝ, EB)
    let J := 𝓘(ℝ, EB × R)
    let A := I.prod 𝓘(ℝ, R)
    let g' : ContMDiffRiemannianMetric J ∞ (EB × R) (TangentSpace J : Z → Type _) := g
    let a := frameSphereStereographic (EB := EB) r V
    let L := (exists_frameSphere_verticalDerivativeEquiv (EB := EB) r V).choose
    let pr : ContMDiffMap A I (TotalSpace R V) B ∞ :=
      ⟨Bundle.TotalSpace.proj, Bundle.contMDiff_proj V⟩
    let W := (pr : TotalSpace R V → B) *ᵖ V
    ∃ C : ∀ z : TotalSpace R V, V z.proj ≃L[ℝ] V z.proj,
      (∀ (z : TotalSpace R V) (v w : V z.proj),
        g'.inner (a.symm z) (L z (C z v)).val (L z w).val = inner ℝ v w) ∧
      ContMDiff (A.prod 𝓘(ℝ, R)) (A.prod 𝓘(ℝ, R)) ∞
        (fun z : TotalSpace R W ↦ (⟨z.proj, C z.proj z.snd⟩ : TotalSpace R W)) ∧
      ContMDiff (A.prod 𝓘(ℝ, R)) (A.prod 𝓘(ℝ, R)) ∞
        (fun z : TotalSpace R W ↦ (⟨z.proj, (C z.proj).symm z.snd⟩ : TotalSpace R W)) ∧
      ∀ (z : TotalSpace R V) (v : V z.proj), v ≠ 0 → 0 < inner ℝ v (C z v) := by
  classical
  intro _ S _ _ I J A _ a L pr W
  let q := smoothAssociatedSphereProjection S
  let hq := associatedSphereProjection_isSubmersion S
  let := verticalTangentFiberBundle q hq
  let := verticalTangentVectorBundle q hq
  let := verticalTangentContMDiffVectorBundle q hq
  let K := VerticalTangentFiber J I q
  let VM := VerticalTangentModel (EB × R) EB
  let : ∀ z, NormedAddCommGroup (W z) :=
    fun z ↦ inferInstanceAs (NormedAddCommGroup (V z.proj))
  let : ∀ z, NormedSpace ℝ (W z) :=
    fun z ↦ inferInstanceAs (NormedSpace ℝ (V z.proj))
  let : ∀ z, IsNormableSpace ℝ (W z) := fun z ↦
    (VectorBundle.continuousLinearEquivAt ℝ R W z).isNormableSpace
  let : ∀ z, IsTopologicalAddGroup (W z) :=
    fun z ↦ inferInstanceAs (IsTopologicalAddGroup (V z.proj))
  let : ∀ z, ContinuousSMul ℝ (W z) :=
    fun z ↦ inferInstanceAs (ContinuousSMul ℝ (V z.proj))
  let aInv : ContMDiffMap A J (TotalSpace R V) Z ∞ :=
    ⟨a.symm, (frameSphereStereographic_spec (EB := EB) r V).2.2.2.2.2⟩
  let Y := (aInv : TotalSpace R V → Z) *ᵖ K
  have hL : ContMDiff (A.prod 𝓘(ℝ, R)) (A.prod 𝓘(ℝ, VM)) ∞
      (fun z : TotalSpace R W ↦ (⟨z.proj, L z.proj z.snd⟩ : TotalSpace VM Y)) :=
    (exists_frameSphere_verticalDerivativeEquiv (EB := EB) r V).choose_spec.2.1
  let k (z : TotalSpace R V) : W z →L[ℝ] (EB × R) :=
    (LinearMap.ker (mfderiv J I q (a.symm z)).toLinearMap).subtypeL.comp
      (L z).toContinuousLinearMap
  have hk (z : TotalSpace R V) : Injective (k z) := by
    intro v w hvw
    apply (L z).injective
    exact Subtype.ext hvw
  have hdrop : ContMDiff (A.prod 𝓘(ℝ, VM)) (J.prod 𝓘(ℝ, VM)) ∞
      (fun z : TotalSpace VM Y ↦ (⟨aInv z.proj, z.snd⟩ : TotalSpace VM K)) :=
    contMDiff_pullback_lift (F := VM) (E := K) aInv
  have hktotal : ContMDiff (A.prod 𝓘(ℝ, R)) (J.prod 𝓘(ℝ, EB × R)) ∞
      (fun z : TotalSpace R W ↦
        (⟨a.symm z.proj, k z.proj z.snd⟩ : TangentBundle J Z)) :=
    (smoothVerticalTangentInclusion q hq).contMDiff.comp (hdrop.comp hL)
  have hforget : ContMDiff (A.prod 𝓘(ℝ, R)) (I.prod 𝓘(ℝ, R)) ∞
      (fun z : TotalSpace R W ↦ (⟨z.proj.proj, z.snd⟩ : TotalSpace R V)) :=
    contMDiff_pullback_lift (F := R) (E := V) pr
  let b₀ (z : TotalSpace R V) : W z →L[ℝ] W z →L[ℝ] ℝ :=
    (innerSL ℝ : V z.proj →L[ℝ] V z.proj →L[ℝ] ℝ)
  let b₁ (z : TotalSpace R V) : W z →L[ℝ] W z →L[ℝ] ℝ :=
    let fiberMetric : (EB × R) →L[ℝ] (EB × R) →L[ℝ] ℝ := g.inner (a.symm z)
    fiberMetric.bilinearComp (k z) (k z)
  have b₁_eval (z : TotalSpace R V) (v w : W z) :
      b₁ z v w = g.inner (a.symm z) (k z v) (k z w) := by
    let fiberMetric : (EB × R) →L[ℝ] (EB × R) →L[ℝ] ℝ := g.inner (a.symm z)
    exact ContinuousLinearMap.bilinearComp_apply fiberMetric (k z) (k z) v w
  have hframe (z : TotalSpace R V) (u : R) :
      ContMDiffAt A (A.prod 𝓘(ℝ, R)) ∞
        (fun y ↦ (⟨y, (trivializationAt R W z).symmL ℝ y u⟩ : TotalSpace R W)) z :=
    contMDiffAt_bundleFrameVector W z u
  have hb₀ : ContMDiff A (A.prod 𝓘(ℝ, R →L[ℝ] R →L[ℝ] ℝ)) ∞
      (fun z ↦ TotalSpace.mk' (R →L[ℝ] R →L[ℝ] ℝ) z (b₀ z)) := by
    apply contMDiff_bilinearBundleForm_of_local_coordinates W
    intro z u v
    exact (hforget.contMDiffAt.comp z (hframe z u)).inner_bundle
      (hforget.contMDiffAt.comp z (hframe z v))
  have hb₁ : ContMDiff A (A.prod 𝓘(ℝ, R →L[ℝ] R →L[ℝ] ℝ)) ∞
      (fun z ↦ TotalSpace.mk' (R →L[ℝ] R →L[ℝ] ℝ) z (b₁ z)) := by
    apply contMDiff_bilinearBundleForm_of_local_coordinates W
    intro z u v
    have h : ContMDiffAt A (J.prod 𝓘(ℝ, ℝ)) ∞
        (fun y ↦ (⟨a.symm y, b₁ y ((trivializationAt R W z).symmL ℝ y u)
          ((trivializationAt R W z).symmL ℝ y v)⟩ : TotalSpace ℝ (Bundle.Trivial Z ℝ))) z := by
      have metric := g.contMDiff.contMDiffAt.comp z aInv.contMDiff.contMDiffAt
      have hu := hktotal.contMDiffAt.comp z (hframe z u)
      have hv := hktotal.contMDiffAt.comp z (hframe z v)
      apply (metric.clm_bundle_apply₂ hu hv).congr_of_eventuallyEq
      filter_upwards [] with y
      exact congrArg (TotalSpace.mk (a.symm y)) (b₁_eval y _ _)
    exact (Bundle.contMDiffAt_totalSpace_iff.mp h).2
  have hb₀bounded (z : TotalSpace R V) :
      Bornology.IsVonNBounded ℝ {v : W z | b₀ z v v < 1} :=
    isVonNBounded_innerSL_unitBall (V z.proj)
  -- A pointwise linear left inverse proves boundedness; it is never asserted to vary smoothly.
  have hb₁bounded (z : TotalSpace R V) :
      Bornology.IsVonNBounded ℝ {v : W z | b₁ z v v < 1} := by
    let : FiniteDimensional ℝ (W z) := VectorBundle.finiteDimensional ℝ R W z
    apply (isVonNBounded_bilinearComp_unitBall (g.inner (a.symm z))
      (k z) (hk z) (g.isVonNBounded (a.symm z))).subset
    intro v hv
    change g.inner (a.symm z) (k z v) (k z v) < (1 : ℝ)
    exact (b₁_eval z v v) ▸ (show b₁ z v v < (1 : ℝ) from hv)
  let g₀ : ContMDiffRiemannianMetric A ∞ R W :=
    { inner := b₀
      symm := fun _ _ _ ↦ real_inner_comm _ _
      pos := fun _ _ hv ↦ real_inner_self_pos.mpr hv
      isVonNBounded := hb₀bounded
      contMDiff := hb₀ }
  let g₁ : ContMDiffRiemannianMetric A ∞ R W :=
    { inner := b₁
      symm := by
        intro z v w
        exact (b₁_eval z v w).trans
          ((g.symm (a.symm z) (k z v) (k z w)).trans (b₁_eval z w v).symm)
      pos := by
        intro z v hv
        have hkv : k z v ≠ 0 := fun h ↦ hv ((hk z) (h.trans (map_zero (k z)).symm))
        exact (b₁_eval z v v).symm ▸ g.pos (a.symm z) (k z v) hkv
      isVonNBounded := hb₁bounded
      contMDiff := hb₁ }
  obtain ⟨C, hC, hforward, hinverse, hpos⟩ := exists_positiveRieszComparison A W g₀ g₁
  refine ⟨C, ?_, hforward, hinverse, ?_⟩
  · intro z v w
    have h := (b₁_eval z (C z v) w).symm.trans (hC z v w)
    exact h.trans (innerSL_apply_apply (𝕜 := ℝ) (v : V z.proj) w)
  · intro z v hv
    have h : 0 < (innerSL ℝ : V z.proj →L[ℝ] V z.proj →L[ℝ] ℝ) v (C z v) :=
      hpos z v hv
    exact h.trans_eq (innerSL_apply_apply (𝕜 := ℝ) v (C z v))

end AtiyahSinger
