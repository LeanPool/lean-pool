/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.BundleRescaling
public import LeanPool.AtiyahSinger.Geometry.BundleRescalingCoordinates
public import LeanPool.AtiyahSinger.Geometry.BundleVaryingRadius
public import LeanPool.AtiyahSinger.Geometry.LocalCoefficientInverseRescaling
public import LeanPool.AtiyahSinger.Geometry.LocalCoefficientRescalingContinuity
public import LeanPool.AtiyahSinger.Geometry.NormalizedBundleReferenceDerivative
public import LeanPool.AtiyahSinger.Geometry.SmoothRiemannianMetric
public import LeanPool.AtiyahSinger.Geometry.TangentNestedTubeCoordinates
public import LeanPool.AtiyahSinger.Geometry.TangentNestedTubeReference
public import LeanPool.AtiyahSinger.Topology.BundleRescalingIsotopy
public import LeanPool.AtiyahSinger.Topology.OpenEmbeddingTransition

/-!
# Open isotopy from the reference composite tube to the actual nested tube

Public module ID: M2239.

The reference tube and the actual transported nested tube determine their
precise overlap. In each original normal product chart, the overlap is smooth
normalized geometry after the actual continuous coefficient shear. Both
rescalings are continuous, including the inverse of this same overlap.
Radial compression then extends the comparison to an open isotopy on the
whole original normal sum, fixed on its zero section.

The reference fiber comparison and its quotient-normal derivative are supplied
explicitly, so the same witnesses can be used in the complex-orientation path.
No smoothness is imposed on the actual coefficient transport.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle Filter Manifold Set Topology
open scoped ContDiff unitInterval

attribute [local instance] normalBundleTopology tangentBundleFullChartedSpace
  tangentBundle_full_isManifold

private theorem exists_contMDiffOn_lift_of_open_preimage
    {E F G H K L X Y Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace L]
    {sourceModel : ModelWithCorners ℝ E H} {middleModel : ModelWithCorners ℝ F K}
    {targetModel : ModelWithCorners ℝ G L}
    [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace Y] [ChartedSpace K Y]
    [TopologicalSpace Z] [ChartedSpace L Z]
    (U : TopologicalSpace.Opens X) (A : TopologicalSpace.Opens Y) (f : X → Y) (q : A → Z) (z₀ : Z)
    (hf : ContMDiffOn sourceModel middleModel ∞ f U) (hq : ContMDiff middleModel targetModel ∞ q)
    (τ : Z → Y) (hτ : ∀ y : A, τ (q y) = y) :
    ∃ Γ : X → Z, (∀ x, f x ∈ (A : Set Y) → τ (Γ x) = f x) ∧
      ContMDiffOn sourceModel targetModel ∞ Γ ((U : Set X) ∩ f ⁻¹' (A : Set Y)) := by
  classical
  let D : TopologicalSpace.Opens X := ⟨_, hf.continuousOn.isOpen_inter_preimage U.isOpen A.isOpen⟩
  let k : D → A := fun x ↦ ⟨f x, x.property.2⟩
  have hk : ContMDiff sourceModel middleModel ∞ k := by
    apply (ContMDiff.subtypeVal_comp_iff A k).mp
    intro x
    exact ((hf x x.property.1).contMDiffAt
      (U.isOpen.mem_nhds x.property.1)).comp x contMDiff_subtype_val.contMDiffAt
  let extended (x : X) := if hx : f x ∈ (A : Set Y) then q ⟨f x, hx⟩ else z₀
  have h : ContMDiff sourceModel targetModel ∞ (fun x : D ↦ extended x) := by
    apply (hq.comp hk).congr
    intro x
    exact dite_eq_left (show f (x : X) ∈ (A : Set Y) from x.property.2)
  refine ⟨extended, ?_, ?_⟩
  · intro x hx
    exact (congrArg τ (dite_eq_left hx)).trans (hτ ⟨f x, hx⟩)
  · intro x hx
    exact ((contMDiffAt_subtype_iff (U := D) (f := extended)
      (x := ⟨x, hx⟩)).mp (h ⟨x, hx⟩)).contMDiffWithinAt

private theorem exists_contMDiff_inverse_on_open_target
    {E F G H K L X Y Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace L]
    {sourceModel : ModelWithCorners ℝ E H} {middleModel : ModelWithCorners ℝ F K}
    {targetModel : ModelWithCorners ℝ G L}
    [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace Y] [ChartedSpace K Y]
    [TopologicalSpace Z] [ChartedSpace L Z]
    (U : TopologicalSpace.Opens Z)
    (first : X ≃ₘ⟮sourceModel, middleModel⟯ Y)
    (second : Y ≃ₘ⟮middleModel, targetModel⟯ U) :
    ∃ q : U → X, ContMDiff targetModel sourceModel ∞ q ∧
      ∀ y : U, (second (first (q y)) : Z) = y := by
  refine ⟨first.symm ∘ second.symm, first.symm.contMDiff.comp second.symm.contMDiff, ?_⟩
  intro y
  exact congrArg (fun z : Y ↦ (second z : Z)) (first.apply_symm_apply (second.symm y)) |>.trans
    (congrArg Subtype.val (second.apply_symm_apply y))

private theorem continuousAt_rescaleOfLocalCoefficient {X V W : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (A : X × V → W ≃L[ℝ] W) (S : Set (X × V)) (hS : IsOpen S)
    (hA : ContinuousOn (fun p : (X × V) × W ↦ A p.1 p.2) (S ×ˢ univ))
    (hAi : ContinuousOn (fun p : (X × V) × W ↦ (A p.1).symm p.2) (S ×ˢ univ))
    (hAzero : ∀ x : X, (x, (0 : V)) ∈ S → A (x, 0) = ContinuousLinearEquiv.refl ℝ W)
    (e : OpenPartialHomeomorph (X × (V × W)) (X × (V × W)))
    (g : X × (V × W) → X × (V × W)) {U : Set (X × (V × W))}
    (hg : ContDiffOn ℝ ∞ g U) (hU : IsOpen U)
    (hgzero : ∀ x : X, (x, (0 : V × W)) ∈ U → g (x, 0) = (x, 0))
    (x : X) (w : V × W) (hxS : (x, (0 : V)) ∈ S) (hxU : (x, (0 : V × W)) ∈ U)
    (he : (x, (0 : V × W)) ∈ e.source) (hezero : e (x, 0) = (x, 0))
    (hlocal : (e : X × (V × W) → X × (V × W)) =ᶠ[𝓝 (x, (0 : V × W))]
      g ∘ continuousCoefficientShear A S hS hA hAi)
    (hnormal : (fderiv ℝ (fun p ↦ (g p).2) (x, 0)).comp
      (ContinuousLinearMap.inr ℝ X (V × W)) = ContinuousLinearMap.id ℝ (V × W)) :
    ContinuousAt (rescaleAlongFibers e) (0, x, w) ∧
      ContinuousAt (rescaleAlongFibers e.symm) (0, x, w) := by
  have hf := (continuousAt_rescaleAlongFibers_coefficient_comp A S hS hA hAi hAzero
    g hg hU hgzero x w.1 w.2 hxS hxU hnormal).1
  have hf' : ContinuousAt (rescaleAlongFibers e) (0, x, w) :=
    hf.congr_of_eventuallyEq (eventuallyEq_rescaleAlongFibers_zero e _ x w hlocal)
  exact ⟨hf', continuousAt_rescaleAlongFibers_symm_of_coefficient A S hS hA hAi hAzero
    e g hg hU hgzero x w.1 w.2 hxS hxU he hezero hlocal hnormal⟩

private theorem overlapChart_eventuallyEq {X V Y : Type*}
    [TopologicalSpace X] [TopologicalSpace V]
    (c : OpenPartialHomeomorph X V) (e : OpenPartialHomeomorph X X)
    (C : V → V) (Γ : V → X) (Ψ : V → Y) (τ NR : X → Y)
    (hτ : Function.Injective τ) (p₀ : V)
    (hemap : ∀ z ∈ e.source, τ (e z) = NR z)
    (hnearE : ∀ᶠ p in 𝓝 p₀, c.symm p ∈ e.source)
    (hfactor : ∀ᶠ p in 𝓝 p₀, NR (c.symm p) = Ψ (C p))
    (hinverse : ∀ᶠ p in 𝓝 p₀, τ (Γ (C p)) = Ψ (C p)) :
    ((c.symm.trans (e.trans c)) : V → V) =ᶠ[𝓝 p₀] (c ∘ Γ) ∘ C := by
  filter_upwards [hnearE, hfactor, hinverse] with p hpe hp hΓ
  have heq := hτ ((hemap (c.symm p) hpe).trans (hp.trans hΓ.symm))
  exact congrArg c heq

private theorem local_lift_eventually_eq {X V Y : Type*} [TopologicalSpace V]
    (C : V → V) (Γ : V → X) (Ψ : V → Y) (τ : X → Y)
    (U : Set V) (A : Set Y) (z : V)
    (lift : ∀ p, Ψ p ∈ A → τ (Γ p) = Ψ p)
    (near : ∀ᶠ p in 𝓝 z, C p ∈ U ∩ Ψ ⁻¹' A) :
    ∀ᶠ p in 𝓝 z, τ (Γ (C p)) = Ψ (C p) :=
  near.mono fun p hp ↦ lift (C p) hp.2

private theorem liftChart_maps_zero {X V Y : Type*}
    [TopologicalSpace X] [TopologicalSpace V] {γ : V → V}
    (c : OpenPartialHomeomorph X V) (lift : V → X) (reference : X → Y) (map : V → Y)
    (hinj : Function.Injective reference) (hγ : γ = c ∘ lift) (z : V)
    (hz : z ∈ c.target) (hlift : reference (lift z) = map z)
    (hzero : reference (c.symm z) = map z) : γ z = z := by
  rw [hγ]
  exact (congrArg c (hinj (hlift.trans hzero.symm))).trans (c.right_inv hz)

private theorem local_origin_chart_data {X V W : Type*}
    [TopologicalSpace X] [TopologicalSpace V] [TopologicalSpace W] [Zero W]
    (c : OpenPartialHomeomorph X (V × W)) (z : X) (x : V) (w : W)
    (hz : z ∈ c.source) (h : c z = (x, w)) (hw : w = 0) :
    c z = (x, 0) ∧ c.symm (x, 0) = z ∧ (x, 0) ∈ c.target := by
  have hp := h.trans (congrArg (Prod.mk x) hw)
  exact ⟨hp, (congrArg c.symm hp).symm.trans (c.left_inv hz), hp ▸ c.map_source hz⟩

private def zeroSection_bundleChart
    {E W B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace B] [ChartedSpace E B]
    {V : B → Type*} [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
    [TopologicalSpace (TotalSpace W V)] [FiberBundle W V]
    (x : B) :
    OpenPartialHomeomorph (TotalSpace W V) (E × W) := by
  let model := 𝓘(ℝ, E).prod 𝓘(ℝ, W)
  let z₀ : TotalSpace W V := ⟨x, 0⟩
  exact
    { toPartialEquiv := extChartAt model z₀
      open_source := isOpen_extChartAt_source z₀
      open_target := isOpen_extChartAt_target z₀
      continuousOn_toFun := continuousOn_extChartAt z₀
      continuousOn_invFun := continuousOn_extChartAt_symm z₀ }

private theorem zeroSection_bundleChart_properties
    {E W B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ, E) ∞ B]
    {V : B → Type*} [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [TopologicalSpace (TotalSpace W V)] [FiberBundle W V] [VectorBundle ℝ W V]
    [ContMDiffVectorBundle ∞ W V 𝓘(ℝ, E)] (x : B) :
    let κ := chartAt E x
    let tr := trivializationAt W V x
    let er := tr.continuousLinearEquivAt ℝ x (mem_baseSet_trivializationAt W V x)
    let c := zeroSection_bundleChart (E := E) (W := W) (V := V) x
    (⟨x, 0⟩ : TotalSpace W V) ∈ c.source ∧
      (∀ v : V x, c ⟨x, v⟩ = (κ x, er v)) ∧
      ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, W)) 𝓘(ℝ, E × W) ∞ c c.source ∧
      (∀ y : E, (y, (0 : W)) ∈ c.target → c.symm (y, 0) = ⟨κ.symm y, 0⟩) ∧
      (∀ (t : ℝ) (z : TotalSpace W V), bundleFiberScale t z ∈ c.source ↔ z ∈ c.source) ∧
      ∀ (t : ℝ) (z : TotalSpace W V), z ∈ c.source →
        c (bundleFiberScale t z) = ((c z).1, t • (c z).2) := by
  intro κ tr er c
  let model := 𝓘(ℝ, E).prod 𝓘(ℝ, W)
  let z₀ : TotalSpace W V := ⟨x, 0⟩
  refine ⟨mem_extChartAt_source z₀, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    change (extChartAt model z₀) ⟨x, v⟩ = _
    rw [FiberBundle.extChartAt]
    exact congrArg (fun p : B × W ↦ (κ p.1, p.2))
      (tr.apply_eq_prod_continuousLinearEquivAt ℝ x (mem_baseSet_trivializationAt W V x) v)
  · change ContMDiffOn model 𝓘(ℝ, E × W) ∞ (extChartAt model z₀) (extChartAt model z₀).source
    simpa only [extChartAt_source] using! (contMDiffOn_extChartAt («I» := model) (x := z₀))
  · intro y hy
    have htr : κ.symm y ∈ tr.baseSet := by
      change (y, (0 : W)) ∈ (extChartAt model z₀).target at hy
      rw [FiberBundle.extChartAt_target] at hy
      exact hy.1.2
    change (extChartAt model z₀).symm (y, 0) = _
    rw [FiberBundle.extChartAt]
    change tr.toOpenPartialHomeomorph.symm (κ.symm y, 0) = _
    rw [tr.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℝ) _ htr, map_zero]
  · exact bundleFiberScale_mem_extChartAt_source (EB := E) x
  · exact extChartAt_bundleFiberScale (EB := E) x

private theorem exists_openIsotopy_of_smooth_bundle_overlap {EB F B P : Type*}
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace B] [ChartedSpace EB B] [IsManifold 𝓘(ℝ, EB) ∞ B]
    [T2Space B] [ParacompactSpace B] [TopologicalSpace P] {V : B → Type*}
    [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousConstSMul ℝ (V x)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, EB)]
    (τ NR : C(TotalSpace F V, P)) (hτ : IsOpenEmbedding τ) (hNR : IsOpenEmbedding NR)
    (e : OpenPartialHomeomorph (TotalSpace F V) (TotalSpace F V))
    (hezero : ∀ x : B, (⟨x, 0⟩ : TotalSpace F V) ∈ e.source)
    (hefix : ∀ x : B, e ⟨x, 0⟩ = ⟨x, 0⟩)
    (hemap : ∀ z : TotalSpace F V, z ∈ e.source → τ (e z) = NR z)
    (hrescale : ∀ (x : B) (v : V x),
      ContinuousAt (rescaleBundleMap e) (0, (⟨x, v⟩ : TotalSpace F V)) ∧
      ContinuousAt (rescaleBundleMap e.symm) (0, (⟨x, v⟩ : TotalSpace F V))) :
    ∃ H : ContinuousMap.Homotopy τ NR,
      IsOpenEmbedding (fun p : I × TotalSpace F V ↦ (p.1, H p)) ∧
        ∀ (t : I) (x : B), H (t, ⟨x, 0⟩) = τ ⟨x, 0⟩ := by
  let NB := TotalSpace F V
  let m := smoothRiemannianMetric (EB := EB) F V
  let : RiemannianBundle V := ⟨m.toRiemannianMetric⟩
  -- Derive both the norm and inner product from this metric on the original topology.
  let (x : B) : NormedAddCommGroup (V x) :=
    (m.toRiemannianMetric.toCore x).toNormedAddCommGroupOfTopology
      (m.toRiemannianMetric.continuousAt x) (m.toRiemannianMetric.isVonNBounded x)
  let (x : B) : InnerProductSpace ℝ (V x) :=
    .ofCoreOfTopology (m.toRiemannianMetric.toCore x)
      (m.toRiemannianMetric.continuousAt x) (m.toRiemannianMetric.isVonNBounded x)
  let : IsContinuousRiemannianBundle F V :=
    ⟨⟨m.inner, m.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : IsContMDiffRiemannianBundle 𝓘(ℝ, EB) ∞ F V :=
    ⟨m.inner, m.contMDiff, fun _ _ _ ↦ rfl⟩
  obtain ⟨ε, hεpos, hεsub⟩ :=
    exists_contMDiff_radius_subset (EB := EB) e.open_source hezero
  let q (z : NB) : ℝ := inner ℝ z.snd z.snd / (ε z.proj) ^ 2
  have hq : ContMDiff (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) 𝓘(ℝ) ∞ q := by
    have hi : ContMDiff (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) 𝓘(ℝ) ∞ (fun z : NB ↦ inner ℝ z.snd z.snd) :=
      contMDiff_id.inner_bundle contMDiff_id
    exact hi.mul (((ε.contMDiff.comp (contMDiff_proj V)).pow 2).inv₀
      (fun z ↦ pow_ne_zero 2 (hεpos z.proj).ne'))
  have hqnonneg (z : NB) : 0 ≤ q z := div_nonneg real_inner_self_nonneg (sq_nonneg _)
  have hquad (t : ℝ) (z : NB) : q ⟨z.proj, t • z.snd⟩ = t ^ 2 * q z := by
    simp only [q, real_inner_smul_left, real_inner_smul_right]
    ring
  have hqsub (z : NB) (hz : q z < 1) : z ∈ e.source := by
    apply hεsub z.proj z.snd
    have h := (div_lt_one (sq_pos_of_pos (hεpos z.proj))).mp hz
    rw [real_inner_self_eq_norm_sq] at h
    exact (sq_lt_sq₀ (norm_nonneg z.snd) (hεpos z.proj).le).mp h
  exact exists_openIsotopy_of_rescaling τ NR hτ hNR e hezero hefix hemap
    (continuousOn_rescaleBundleMap_of_continuousAt_zero e e.continuousOn
      e.open_source (fun x v _ ↦ (hrescale x v).1))
    (continuousOn_rescaleBundleMap_of_continuousAt_zero e.symm e.continuousOn_symm
      e.open_target (fun x v _ ↦ (hrescale x v).2))
    q hq.continuous hqnonneg hquad hqsub

private theorem exists_openIsotopy_of_matching_bundle_embeddings {EB F B P : Type*}
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace B] [ChartedSpace EB B] [IsManifold 𝓘(ℝ, EB) ∞ B]
    [T2Space B] [ParacompactSpace B] [TopologicalSpace P] {V : B → Type*}
    [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousConstSMul ℝ (V x)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, EB)]
    (τ NR : C(TotalSpace F V, P)) (hτ : IsOpenEmbedding τ) (hNR : IsOpenEmbedding NR)
    (fixed : B → P) (hτzero : ∀ x, τ ⟨x, 0⟩ = fixed x)
    (hNRzero : ∀ x, NR ⟨x, 0⟩ = fixed x)
    (hrescale : ∀ (e : OpenPartialHomeomorph (TotalSpace F V) (TotalSpace F V)),
      (∀ x : B, (⟨x, 0⟩ : TotalSpace F V) ∈ e.source) →
      (∀ x : B, e ⟨x, 0⟩ = ⟨x, 0⟩) →
      (∀ z : TotalSpace F V, z ∈ e.source → τ (e z) = NR z) →
      ∀ (x : B) (v : V x),
        ContinuousAt (rescaleBundleMap e) (0, (⟨x, v⟩ : TotalSpace F V)) ∧
        ContinuousAt (rescaleBundleMap e.symm) (0, (⟨x, v⟩ : TotalSpace F V))) :
    ∃ H : ContinuousMap.Homotopy τ NR,
      IsOpenEmbedding (fun p : I × TotalSpace F V ↦ (p.1, H p)) ∧
        ∀ (t : I) (x : B), H (t, ⟨x, 0⟩) = fixed x := by
  obtain ⟨e, _, _, hezero, hefix, hemap⟩ := exists_openEmbeddingTransition τ NR hτ hNR
    (fun x : B ↦ (⟨x, 0⟩ : TotalSpace F V))
    (fun x ↦ (hτzero x).trans (hNRzero x).symm)
  obtain ⟨H, hOpen, hZero⟩ := exists_openIsotopy_of_smooth_bundle_overlap
    (EB := EB) τ NR hτ hNR e hezero hefix hemap (hrescale e hezero hefix hemap)
  exact ⟨H, hOpen, fun t x ↦ (hZero t x).trans (hτzero x)⟩


variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {M N P : Type*}
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
  [TopologicalSpace P] [ChartedSpace G P] [IsManifold 𝓘(ℝ, G) ∞ P]
  [T2Space M] [SecondCountableTopology M]
  (f : ContMDiffMap 𝓘(ℝ, E) 𝓘(ℝ, F) M N ∞)
  (g : ContMDiffMap 𝓘(ℝ, F) 𝓘(ℝ, G) N P ∞)
  (hf : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
  (hg : IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, G) ∞ g)
  (hgf : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, G) ∞ (g.comp f))
  (Tf : TubularNeighborhood (smoothTangentMap f) (isImmersion_smoothTangentMap f hf))
  (Tg : TubularNeighborhood (smoothTangentMap g) (isImmersion_smoothTangentMap g hg))
  (Tgf : TubularNeighborhood (smoothTangentMap (g.comp f))
    (isImmersion_smoothTangentMap (g.comp f) hgf))
  (Sg : TangentNormalSplitting g hg)

local notation "TM" => TangentBundle 𝓘(ℝ, E) M
local notation "TN" => TangentBundle 𝓘(ℝ, F) N
local notation "TP" => TangentBundle 𝓘(ℝ, G) P
local notation "TfMap" => smoothTangentMap f
local notation "TgMap" => smoothTangentMap g
local notation "TgfMap" => smoothTangentMap (g.comp f)
local notation "νTf" => NormalBundle 𝓘(ℝ, E × E) 𝓘(ℝ, F × F) TfMap
local notation "νTgf" => NormalBundle 𝓘(ℝ, E × E) 𝓘(ℝ, G × G) TgfMap
local notation "VTf" => NormalModel (E × E) (F × F)
local notation "VTgf" => NormalModel (E × E) (G × G)
local notation "Vg" => NormalModel F G
local notation "Bg" => (smoothTangentBundleProjection F N : TN → N) *ᵖ
  (NormalBundle 𝓘(ℝ, F) 𝓘(ℝ, G) g)
local notation "Dg" => Bg ×ᵇ Bg
local notation "Wg" => Vg × Vg
local notation "W" => VTf × Wg
local notation "Tfc" => (TfMap : TM → TN)
local notation "X" => TotalSpace VTf νTf
local notation "Rsum" => νTf ×ᵇ (Tfc *ᵖ Dg)
local notation "NB" => TotalSpace W Rsum
local notation "UC" => (E × E) × W
local notation "IR" => ModelWithCorners.prod 𝓘(ℝ, E × E) 𝓘(ℝ, W)
local notation "IN" => ModelWithCorners.prod 𝓘(ℝ, E × E) 𝓘(ℝ, VTgf)


private def HasContinuousTangentNestedTubeRescaling : Prop :=
    let := normalBundleFiberBundle g hg.isImmersion
    let := normalBundleVectorBundle g hg.isImmersion
    let := normalBundleContMDiffVectorBundle g hg.isImmersion
    let := normalBundleFiberBundle TfMap (isImmersion_smoothTangentMap f hf)
    let := normalBundleVectorBundle TfMap (isImmersion_smoothTangentMap f hf)
    let := normalBundleContMDiffVectorBundle TfMap (isImmersion_smoothTangentMap f hf)
    let := normalBundleFiberBundle TgMap (isImmersion_smoothTangentMap g hg)
    let := normalBundleVectorBundle TgMap (isImmersion_smoothTangentMap g hg)
    let := normalBundleContMDiffVectorBundle TgMap (isImmersion_smoothTangentMap g hg)
    let := normalBundleFiberBundle TgfMap (isImmersion_smoothTangentMap (g.comp f) hgf)
    let := normalBundleVectorBundle TgfMap (isImmersion_smoothTangentMap (g.comp f) hgf)
    let := normalBundleContMDiffVectorBundle TgfMap
      (isImmersion_smoothTangentMap (g.comp f) hgf)
    let a : C(X, TN) := ⟨fun z ↦ TfMap z.proj,
      (TfMap).contMDiff.continuous.comp (FiberBundle.continuous_proj VTf νTf)⟩
    let b := Tf.totalMap TfMap (isImmersion_smoothTangentMap f hf)
    ∀ (L : ∀ z : TM, Rsum z ≃L[ℝ] νTgf z)
      (Q : Diffeomorph IR IN NB (TotalSpace VTgf νTgf) ∞),
      (∀ z : NB, Q z = ⟨z.proj, L z.proj z.snd⟩) →
      (∀ z : TM,
        let ef := (trivializationAt VTf νTf z).continuousLinearEquivAt ℝ z
          (mem_baseSet_trivializationAt VTf νTf z)
        let er := (trivializationAt W Rsum z).continuousLinearEquivAt ℝ z
          (mem_baseSet_trivializationAt W Rsum z)
        let eg := trivializationAt Wg Dg (TfMap z)
        let φ : W → TP := fun p ↦
          Tg.totalMap TgMap (isImmersion_smoothTangentMap g hg)
            ⟨b ⟨z, ef.symm p.1⟩, (Sg.equiv (b ⟨z, ef.symm p.1⟩)).symm
              (eg.symm (b ⟨z, ef.symm p.1⟩) p.2)⟩
        ∀ w : W,
          (LinearMap.range (mfderiv 𝓘(ℝ, E × E) 𝓘(ℝ, G × G) TgfMap z).toLinearMap).mkQ
            (mfderiv 𝓘(ℝ, W) 𝓘(ℝ, G × G) φ 0
              ((NormedSpace.fromTangentSpace (0 : W)).symm w)) = L z (er.symm w)) →
      ∀ R : ∀ x : X, Dg (a x) ≃ₗ[ℝ] Dg (b x),
        Continuous (fun z : TotalSpace Wg ((a : X → TN) *ᵖ Dg) ↦
          (⟨z.proj, R z.proj z.snd⟩ : TotalSpace Wg ((b : X → TN) *ᵖ Dg))) →
        Continuous (fun z : TotalSpace Wg ((b : X → TN) *ᵖ Dg) ↦
          (⟨z.proj, (R z.proj).symm z.snd⟩ : TotalSpace Wg ((a : X → TN) *ᵖ Dg))) →
        (∀ (z : TM) (w : Dg (a ⟨z, 0⟩)), HEq (R ⟨z, 0⟩ w) w) →
        ∀ (NR : C(NB, TP)) (_hNR : IsOpenEmbedding NR),
          (∀ z : NB, NR z = Tg.totalMap TgMap (isImmersion_smoothTangentMap g hg)
            ⟨b ⟨z.proj, z.snd.1⟩, (Sg.equiv (b ⟨z.proj, z.snd.1⟩)).symm
              (R ⟨z.proj, z.snd.1⟩ z.snd.2)⟩) →
          (∀ z : TM, NR ⟨z, 0⟩ = TgMap (TfMap z)) →
          let τ := (Tgf.totalMap TgfMap (isImmersion_smoothTangentMap (g.comp f) hgf)).comp
            ⟨Q, Q.contMDiff.continuous⟩
          ∀ (e : OpenPartialHomeomorph NB NB) (_hτ : IsOpenEmbedding τ)
            (_hcomp : ∀ z : TM, TgMap (TfMap z) = TgfMap z)
            (_hτzero : ∀ z : TM, τ ⟨z, 0⟩ = TgfMap z)
            (_hezero : ∀ z : TM, (⟨z, 0⟩ : NB) ∈ e.source)
            (_hefix : ∀ z : TM, e ⟨z, 0⟩ = ⟨z, 0⟩)
            (_hemap : ∀ z : NB, z ∈ e.source → τ (e z) = NR z)
            (x : TM) (v : Rsum x),
            ContinuousAt (rescaleBundleMap e) (0, (⟨x, v⟩ : NB)) ∧
              ContinuousAt (rescaleBundleMap e.symm) (0, (⟨x, v⟩ : NB))

omit [T2Space M] [SecondCountableTopology M] in
private theorem tangentNestedTube_overlap_continuousAt_rescale :
    HasContinuousTangentNestedTubeRescaling f g hf hg hgf Tf Tg Tgf Sg := by
  classical
  unfold HasContinuousTangentNestedTubeRescaling
  intro _ _ _ _ _ _ _ _ _ _ _ _ a b L Q hQ hvertical R hR hRi hRzero NR _ hNRformula _
    τ e hτ hcomp hτzero hezero hefix hemap x v
  have hefixi (z : TM) : e.symm ⟨z, 0⟩ = ⟨z, 0⟩ := by
    simpa only [hefix z] using e.left_inv (hezero z)
  have hetarget (z : TM) : (⟨z, 0⟩ : NB) ∈ e.target := by
    simpa only [hefix z] using e.map_source (hezero z)
  let z₀ : NB := ⟨x, 0⟩
  let κ := chartAt (E × E) x
  let x₀ := κ x
  let tr := trivializationAt W Rsum x
  have hxtr : x ∈ tr.baseSet := mem_baseSet_trivializationAt W Rsum x
  let er := tr.continuousLinearEquivAt ℝ x hxtr
  let c := zeroSection_bundleChart (E := E × E) («W» := W) (V := Rsum) x
  obtain ⟨hc₀, hcvalue, hcs, hczero, hsrc, hscale⟩ :=
    zeroSection_bundleChart_properties (E := E × E) («W» := W) (V := Rsum) x
  obtain ⟨hcpoint, hcinv, hcbase⟩ := local_origin_chart_data c z₀ x₀ (er 0)
    hc₀ (hcvalue 0) (er.map_zero)
  let cf := extChartAt (𝓘(ℝ, E × E).prod 𝓘(ℝ, VTf)) (⟨x, 0⟩ : X)
  let eg := trivializationAt Wg Dg (TfMap x)
  let Ψ : UC → TP := fun p ↦
    Tg.totalMap TgMap (isImmersion_smoothTangentMap g hg)
      ⟨b (cf.symm (p.1, p.2.1)), (Sg.equiv (b (cf.symm (p.1, p.2.1)))).symm
        (eg.symm (b (cf.symm (p.1, p.2.1))) p.2.2)⟩
  obtain ⟨A, S, hS, hA, hAi, hxS, hAzero, hΨ, hΨzero, hslice, hfactor⟩ :=
    exists_tangentNestedTube_coordinateFactorization f g hf hg Tf Tg Sg x
      R hR hRi hRzero NR hNRformula
  let C := continuousCoefficientShear A S hS hA hAi
  let U₀ : Set UC := {p | (p.1, p.2.1) ∈ S}
  have hU₀ : IsOpen U₀ := hS.preimage (continuous_fst.prodMk continuous_snd.fst)
  have hxU₀ : (x₀, (0 : W)) ∈ U₀ := hxS
  have hκx : κ.symm x₀ = x := κ.left_inv (mem_chart_source (E × E) x)
  have hΨpoint := (hΨzero x₀ hxS).trans
    ((congrArg (fun y : TM ↦ TgMap (TfMap y)) hκx).trans (hcomp x))
  have hΨmem : Ψ (x₀, 0) ∈ Tgf.target :=
    (congrArg (fun z : TP ↦ z ∈ Tgf.target) (hΨpoint.trans (Tgf.map_zero x).symm)).mpr
      (Tgf.diffeomorph ⟨x, 0⟩).property
  -- Invert the actual reference tube only on its original open target.
  obtain ⟨q, hq, hqRight⟩ := exists_contMDiff_inverse_on_open_target Tgf.target Q Tgf.diffeomorph
  obtain ⟨Γ, hΓmap, hΓ⟩ :=
    exists_contMDiffOn_lift_of_open_preimage ⟨U₀, hU₀⟩ Tgf.target Ψ q z₀ hΨ hq τ hqRight
  have hΓzero : Γ (x₀, 0) = z₀ :=
    hτ.injective ((hΓmap (x₀, 0) hΨmem).trans (hΨpoint.trans (hτzero x).symm))
  let U₁ : Set UC := U₀ ∩ Ψ ⁻¹' Tgf.target
  have hU₁ : IsOpen U₁ := hΨ.continuousOn.isOpen_inter_preimage hU₀ Tgf.target.isOpen
  have hxU₁ : (x₀, (0 : W)) ∈ U₁ := ⟨hxU₀, hΨmem⟩
  let U : Set UC := (U₁ ∩ Γ ⁻¹' c.source) ∩ c.target
  have hU : IsOpen U :=
    (hΓ.continuousOn.isOpen_inter_preimage hU₁ c.open_source).inter c.open_target
  have hΓsource : Γ (x₀, (0 : W)) ∈ c.source := hΓzero.symm ▸ hc₀
  have hxU : (x₀, (0 : W)) ∈ U := ⟨⟨hxU₁, hΓsource⟩, hcbase⟩
  let γ : UC → UC := c ∘ Γ
  have hsub : U ⊆ U₁ := fun _ hp ↦ hp.1.1
  have hinto : MapsTo Γ U c.source := fun _ hp ↦ hp.1.2
  have hγ : ContDiffOn ℝ ∞ γ U := (hcs.comp (hΓ.mono hsub) hinto).contDiffOn
  have hγzero (y : E × E) (hy : (y, (0 : W)) ∈ U) :=
    liftChart_maps_zero c Γ τ Ψ hτ.injective (γ := γ) rfl (y, 0) hy.2
      (hΓmap (y, 0) hy.1.1.2)
      ((congrArg τ (hczero y hy.2)).trans
        ((hτzero (κ.symm y)).trans ((hΨzero y hy.1.1.1).trans (hcomp _)).symm))
  have hsliceEq := funext fun w : W ↦ hslice w.1 w.2
  let normal (s : W → TP) (w : W) :=
    (LinearMap.range (mfderiv 𝓘(ℝ, E × E) 𝓘(ℝ, G × G) TgfMap x).toLinearMap).mkQ
      (mfderiv 𝓘(ℝ, W) 𝓘(ℝ, G × G) s 0 ((NormedSpace.fromTangentSpace (0 : W)).symm w))
  have hΨnormal (w : W) :=
    (congrArg (fun s ↦ normal s w) hsliceEq).trans (hvertical x w)
  have hcomparison : (fun p ↦ τ (Γ p)) =ᶠ[𝓝 (x₀, 0)] Ψ :=
    Filter.Eventually.mono (hU₁.mem_nhds hxU₁) (fun p hp ↦ hΓmap p hp.2)
  have hnormal := fderiv_snd_eq_id_of_normalized_bundleReference TgfMap
    (isImmersion_smoothTangentMap (g.comp f) hgf) Tgf L Q hQ x Ψ Γ
    (hΨ.contMDiffAt (hU₀.mem_nhds hxU₀)) (hΓ.contMDiffAt (hU₁.mem_nhds hxU₁))
    hΓzero hcomparison hΨnormal
  -- Conjugate the actual overlap by this same chart; its local formula uses C.
  let ec := c.symm.trans (e.trans c)
  have hecsource : (x₀, (0 : W)) ∈ ec.source := by
    refine ⟨hcbase, ?_⟩
    change c.symm (x₀, 0) ∈ e.source ∧ e (c.symm (x₀, 0)) ∈ c.source
    rw [hcinv, hefix]
    exact ⟨hezero x, hc₀⟩
  have heczero : ec (x₀, 0) = (x₀, 0) := by
    change c (e (c.symm (x₀, 0))) = _
    rw [hcinv, hefix]
    exact hcpoint
  have hCsource : (x₀, (0 : W)) ∈ C.source := hxS
  have hCzero : C (x₀, 0) = (x₀, 0) := by
    change (x₀, (0 : VTf), A (x₀, 0) (0 : Wg)) = _
    rw [map_zero]
    rfl
  have hlocal : (ec : UC → UC) =ᶠ[𝓝 (x₀, (0 : W))] γ ∘ C := by
    have hnearE := (c.continuousAt_symm hcbase)
      (by
        rw [hcinv]
        exact e.open_source.mem_nhds (hezero x))
    have hnearΓ := (C.continuousAt hCsource)
      (hCzero.symm ▸ hU₁.mem_nhds hxU₁)
    have hforward := Filter.Eventually.mono (hU₀.mem_nhds hxU₀) (fun p hp ↦ hfactor p hp)
    have hbackward := @local_lift_eventually_eq NB UC TP _ C Γ Ψ τ U₀
      (Tgf.target : Set TP) (x₀, (0 : W)) hΓmap hnearΓ
    have comparison := @overlapChart_eventuallyEq NB UC TP _ _ c e C Γ Ψ τ NR
      hτ.injective (x₀, 0) hemap hnearE hforward hbackward
    exact comparison
  let w := er v
  have hcoordinate : ContinuousAt (rescaleAlongFibers ec) (0, x₀, w) ∧
      ContinuousAt (rescaleAlongFibers ec.symm) (0, x₀, w) :=
    continuousAt_rescaleOfLocalCoefficient A S hS hA hAi hAzero ec γ hγ hU hγzero
      x₀ w hxS hxU hecsource heczero hlocal hnormal
  -- Dilation commutes with this actual bundle chart, so both coordinate limits are native.
  constructor
  · apply continuousAt_rescaleBundleMap_of_chart e c hsrc hscale x v hc₀
      (e.continuousAt (hezero x)) (hefix x)
    rw [hcvalue v]
    exact hcoordinate.1
  · apply continuousAt_rescaleBundleMap_of_chart e.symm c hsrc hscale x v hc₀
      (e.continuousAt_symm (hetarget x)) (hefixi x)
    rw [hcvalue v]
    exact hcoordinate.2

/-- The normalized nested tangent-tube comparison admits an open isotopy. -/
def HasTangentNestedTubeOpenIsotopy : Prop :=
    let := normalBundleFiberBundle g hg.isImmersion
    let := normalBundleVectorBundle g hg.isImmersion
    let := normalBundleContMDiffVectorBundle g hg.isImmersion
    let := normalBundleFiberBundle TfMap (isImmersion_smoothTangentMap f hf)
    let := normalBundleVectorBundle TfMap (isImmersion_smoothTangentMap f hf)
    let := normalBundleContMDiffVectorBundle TfMap (isImmersion_smoothTangentMap f hf)
    let := normalBundleFiberBundle TgMap (isImmersion_smoothTangentMap g hg)
    let := normalBundleVectorBundle TgMap (isImmersion_smoothTangentMap g hg)
    let := normalBundleContMDiffVectorBundle TgMap (isImmersion_smoothTangentMap g hg)
    let := normalBundleFiberBundle TgfMap (isImmersion_smoothTangentMap (g.comp f) hgf)
    let := normalBundleVectorBundle TgfMap (isImmersion_smoothTangentMap (g.comp f) hgf)
    let := normalBundleContMDiffVectorBundle TgfMap
      (isImmersion_smoothTangentMap (g.comp f) hgf)
    let a : C(X, TN) := ⟨fun z ↦ TfMap z.proj,
      (TfMap).contMDiff.continuous.comp (FiberBundle.continuous_proj VTf νTf)⟩
    let b := Tf.totalMap TfMap (isImmersion_smoothTangentMap f hf)
    ∀ (L : ∀ z : TM, Rsum z ≃L[ℝ] νTgf z)
      (Q : Diffeomorph IR IN NB (TotalSpace VTgf νTgf) ∞),
      (∀ z : NB, Q z = ⟨z.proj, L z.proj z.snd⟩) →
      (∀ z : TM,
        let ef := (trivializationAt VTf νTf z).continuousLinearEquivAt ℝ z
          (mem_baseSet_trivializationAt VTf νTf z)
        let er := (trivializationAt W Rsum z).continuousLinearEquivAt ℝ z
          (mem_baseSet_trivializationAt W Rsum z)
        let eg := trivializationAt Wg Dg (TfMap z)
        let φ : W → TP := fun p ↦
          Tg.totalMap TgMap (isImmersion_smoothTangentMap g hg)
            ⟨b ⟨z, ef.symm p.1⟩, (Sg.equiv (b ⟨z, ef.symm p.1⟩)).symm
              (eg.symm (b ⟨z, ef.symm p.1⟩) p.2)⟩
        ∀ w : W,
          (LinearMap.range (mfderiv 𝓘(ℝ, E × E) 𝓘(ℝ, G × G) TgfMap z).toLinearMap).mkQ
            (mfderiv 𝓘(ℝ, W) 𝓘(ℝ, G × G) φ 0
              ((NormedSpace.fromTangentSpace (0 : W)).symm w)) = L z (er.symm w)) →
      ∀ R : ∀ x : X, Dg (a x) ≃ₗ[ℝ] Dg (b x),
        Continuous (fun z : TotalSpace Wg ((a : X → TN) *ᵖ Dg) ↦
          (⟨z.proj, R z.proj z.snd⟩ : TotalSpace Wg ((b : X → TN) *ᵖ Dg))) →
        Continuous (fun z : TotalSpace Wg ((b : X → TN) *ᵖ Dg) ↦
          (⟨z.proj, (R z.proj).symm z.snd⟩ : TotalSpace Wg ((a : X → TN) *ᵖ Dg))) →
        (∀ (z : TM) (w : Dg (a ⟨z, 0⟩)), HEq (R ⟨z, 0⟩ w) w) →
        ∀ (NR : C(NB, TP)) (_hNR : IsOpenEmbedding NR),
          (∀ z : NB, NR z = Tg.totalMap TgMap (isImmersion_smoothTangentMap g hg)
            ⟨b ⟨z.proj, z.snd.1⟩, (Sg.equiv (b ⟨z.proj, z.snd.1⟩)).symm
              (R ⟨z.proj, z.snd.1⟩ z.snd.2)⟩) →
          (∀ z : TM, NR ⟨z, 0⟩ = TgMap (TfMap z)) →
          let τ := (Tgf.totalMap TgfMap (isImmersion_smoothTangentMap (g.comp f) hgf)).comp
            ⟨Q, Q.contMDiff.continuous⟩
          ∃ H : ContinuousMap.Homotopy τ NR,
            IsOpenEmbedding (fun p : I × NB ↦ (p.1, H p)) ∧
              ∀ (t : I) (z : TM), H (t, ⟨z, 0⟩) = TgfMap z

private theorem tangentNestedTubeOpenIsotopy_of_continuousRescaling
    (rescaling : HasContinuousTangentNestedTubeRescaling f g hf hg hgf Tf Tg Tgf Sg) :
    HasTangentNestedTubeOpenIsotopy f g hf hg hgf Tf Tg Tgf Sg := by
  classical
  unfold HasTangentNestedTubeOpenIsotopy
  intro _ _ _ _ _ _ _ _ _ _ _ _ a b L Q hQ hvertical R hR hRi hRzero NR hNR hNRformula hNRzero τ
  have hτ : IsOpenEmbedding τ :=
    (Tgf.target.isOpen.isOpenEmbedding_subtypeVal.comp
      Tgf.diffeomorph.toHomeomorph.isOpenEmbedding).comp Q.toHomeomorph.isOpenEmbedding
  have hcomp (z : TM) : TgMap (TfMap z) = TgfMap z :=
    (tangentMap_comp_at z (g.contMDiff.mdifferentiable (by simp) (f z.proj))
      (f.contMDiff.mdifferentiable (by simp) z.proj)).symm
  have hQzero (z : TM) := (hQ ⟨z, 0⟩).trans
    (congrArg (fun w : νTgf z ↦ (⟨z, w⟩ : TotalSpace VTgf νTgf)) (L z).map_zero)
  let reference := Tgf.totalMap TgfMap (isImmersion_smoothTangentMap (g.comp f) hgf)
  have hτzero (z : TM) := (congrArg reference (hQzero z)).trans (Tgf.map_zero z)
  -- A positive varying disk in the same overlap supplies whole-total radial compression.
  let : T2Space TM := (tangentBundle_topology E M).1
  let : ParacompactSpace TM := (tangentBundle_topology E M).2.2
  -- Expose the existing quotient-fiber topology through both native pullbacks.
  let (x : TM) : IsTopologicalAddGroup (Rsum x) := by
    change IsTopologicalAddGroup
      (νTf x × (NormalBundle 𝓘(ℝ, F) 𝓘(ℝ, G) g (TfMap x).proj ×
        NormalBundle 𝓘(ℝ, F) 𝓘(ℝ, G) g (TfMap x).proj))
    infer_instance
  let (x : TM) : ContinuousConstSMul ℝ (Rsum x) := by
    change ContinuousConstSMul ℝ
      (νTf x × (NormalBundle 𝓘(ℝ, F) 𝓘(ℝ, G) g (TfMap x).proj ×
        NormalBundle 𝓘(ℝ, F) 𝓘(ℝ, G) g (TfMap x).proj))
    infer_instance
  refine exists_openIsotopy_of_matching_bundle_embeddings (EB := E × E)
    τ NR hτ hNR TgfMap hτzero (fun z ↦ (hNRzero z).trans (hcomp z)) ?_
  intro e hezero hefix hemap
  exact rescaling L Q hQ hvertical R hR hRi hRzero NR hNR hNRformula
    hNRzero e hτ hcomp hτzero hezero hefix hemap

/-- The specified normalized reference is openly isotopic to the actual nested tube. -/
theorem exists_tangentNestedTube_openIsotopy :
    HasTangentNestedTubeOpenIsotopy f g hf hg hgf Tf Tg Tgf Sg :=
  tangentNestedTubeOpenIsotopy_of_continuousRescaling f g hf hg hgf Tf Tg Tgf Sg
    (tangentNestedTube_overlap_continuousAt_rescale f g hf hg hgf Tf Tg Tgf Sg)

end AtiyahSinger
