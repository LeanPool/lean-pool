/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.NormalEmbeddingComposition
public import LeanPool.AtiyahSinger.Geometry.TangentNormalBundle
public import LeanPool.AtiyahSinger.Geometry.TubularNormalLift

import LeanPool.AtiyahSinger.Geometry.BundleTransportCoordinates

/-!
# The actual normal derivative of nested tangent tubes

Public module ID: M1486.

The two partial derivatives of the smooth nested geometric map are the first
normal lift followed by the derivative of the second embedding, and the actual
second normal lift. The original quotient therefore identifies their sum with
the inverse of the splitting constructed from that same second tube. This
compares the precise derivative needed by the local rescaling argument; no
smoothness of continuous bundle transport is asserted.

Source: the chain-rule argument in the SG III.12 tubular composition proof,
with the original normal representatives and the same supplied tube witnesses.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle Filter Manifold Set Topology
open scoped ContDiff

attribute [local instance] normalBundleTopology tangentBundleFullChartedSpace
  tangentBundle_full_isManifold

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {M N P : Type*}
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
  [TopologicalSpace P] [ChartedSpace G P] [IsManifold 𝓘(ℝ, G) ∞ P]
  (f : ContMDiffMap 𝓘(ℝ, E) 𝓘(ℝ, F) M N ∞)
  (g : ContMDiffMap 𝓘(ℝ, F) 𝓘(ℝ, G) N P ∞)
  (hf : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
  (hg : IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, G) ∞ g)
  (Tf : TubularNeighborhood (smoothTangentMap f) (isImmersion_smoothTangentMap f hf))
  (Tg : TubularNeighborhood (smoothTangentMap g) (isImmersion_smoothTangentMap g hg))
  (Sg : TangentNormalSplitting g hg)

local notation "TM" => TangentBundle 𝓘(ℝ, E) M
local notation "TN" => TangentBundle 𝓘(ℝ, F) N
local notation "TP" => TangentBundle 𝓘(ℝ, G) P
local notation "TfMap" => smoothTangentMap f
local notation "TgMap" => smoothTangentMap g
local notation "νTf" => NormalBundle 𝓘(ℝ, E × E) 𝓘(ℝ, F × F) TfMap
local notation "νTg" => NormalBundle 𝓘(ℝ, F × F) 𝓘(ℝ, G × G) TgMap
local notation "VTf" => NormalModel (E × E) (F × F)
local notation "VTg" => NormalModel (F × F) (G × G)
local notation "Vg" => NormalModel F G
local notation "Bg" => (smoothTangentBundleProjection F N : TN → N) *ᵖ
  (NormalBundle 𝓘(ℝ, F) 𝓘(ℝ, G) g)
local notation "Dg" => Bg ×ᵇ Bg
local notation "Wg" => Vg × Vg

private theorem trivialization_symm_zero {X A : Type*} [TopologicalSpace X]
    [TopologicalSpace A] [AddCommGroup A] [Module ℝ A]
    {D : X → Type*} [TopologicalSpace (TotalSpace A D)]
    [∀ x, AddCommGroup (D x)] [∀ x, Module ℝ (D x)]
    (e : Trivialization A (π A D)) [e.IsLinear ℝ] {x : X} (hx : x ∈ e.baseSet) :
    e.symm x 0 = 0 :=
  (e.toPretrivialization.symmₗ_apply ℝ hx (0 : A)).symm.trans
    ((e.toPretrivialization.symmₗ ℝ x).map_zero)

private theorem mfderiv_comp_linear_at_zero {U V W P : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace P] [ChartedSpace W P]
    {f : U → P} {g : V → P} (hg : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, W) g 0)
    (C : U →L[ℝ] V) (h : f = g ∘ C) (w : U) :
    (mfderiv 𝓘(ℝ, U) 𝓘(ℝ, W) f 0
      ((NormedSpace.fromTangentSpace (0 : U)).symm w) : W) =
    mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) g 0 ((NormedSpace.fromTangentSpace (0 : V)).symm (C w)) := by
  subst f
  have hg' : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, W) g (C 0) := by rwa [C.map_zero]
  have hc := mfderiv_comp 0 hg' ((C.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp))
  have hd : mfderiv 𝓘(ℝ, U) 𝓘(ℝ, V) C 0 =
      ((NormedSpace.fromTangentSpace (C 0)).symm.toContinuousLinearMap.comp C).comp
        (NormedSpace.fromTangentSpace (0 : U)).toContinuousLinearMap := by
    rw [mfderiv_eq_fderiv, C.fderiv]
    rfl
  rw [hd] at hc
  have hp := DFunLike.congr_fun hc ((NormedSpace.fromTangentSpace (0 : U)).symm w)
  change _ = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) g (C 0)
    ((NormedSpace.fromTangentSpace (C 0)).symm
      (C ((NormedSpace.fromTangentSpace (0 : U))
        ((NormedSpace.fromTangentSpace (0 : U)).symm w)))) at hp
  rw [ContinuousLinearEquiv.apply_symm_apply] at hp
  exact hp.trans (congrArg (fun x : V ↦
    (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) g x ((NormedSpace.fromTangentSpace x).symm (C w)) : W))
    C.map_zero)

private theorem mfderiv_model_of_eventuallyEq_comp
    {U V W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace U X]
    [TopologicalSpace Y] [ChartedSpace V Y] [TopologicalSpace Z] [ChartedSpace W Z]
    {f : X → Y} {g : Y → Z} {a : X → Z} {x : X} {y : Y}
    (hf : ContMDiff 𝓘(ℝ, U) 𝓘(ℝ, V) ∞ f)
    (hg : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, W) ∞ g) (hxy : f x = y)
    (ha : a =ᶠ[𝓝 x] g ∘ f) :
    mfderiv 𝓘(ℝ, U) 𝓘(ℝ, W) a x =
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) g y).comp (mfderiv 𝓘(ℝ, U) 𝓘(ℝ, V) f x) := by
  subst y
  exact (ha.mfderiv_eq (I := 𝓘(ℝ, U)) (I' := 𝓘(ℝ, W))).trans
    (mfderiv_comp x (hg.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp)))

private theorem contMDiff_fixedFiberEquiv
    {V F H X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    (I : ModelWithCorners ℝ V H)
    {E : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
    [FiberBundle F E] [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E I]
    (e : Trivialization F (π F E)) [MemTrivializationAtlas e]
    (x : X) (hx : x ∈ e.baseSet) :
    ContMDiff 𝓘(ℝ, F) (I.prod 𝓘(ℝ, F)) ∞
      (fun w : F ↦ (⟨x, (e.continuousLinearEquivAt ℝ x hx).symm w⟩ : TotalSpace F E)) := by
  intro w
  have hpair : ContMDiffAt 𝓘(ℝ, F) (I.prod 𝓘(ℝ, F)) ∞ (fun z : F ↦ (x, z)) w :=
    contMDiffAt_const.prodMk contMDiffAt_id
  have hsym := (e.contMDiffAt_symm (e.mem_target.mpr hx)).comp w hpair
  exact hsym.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦
    (e.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℝ) x hx z).symm)

-- The partial derivatives keep the same original quotient and iterated bundle frames.
/-- The actual nested derivative induces the splitting determined by the second tube. -/
theorem exists_tangentNestedTube_normalDerivative
    (hTC : IsImmersion 𝓘(ℝ, E × E) 𝓘(ℝ, G × G) ∞ ((TgMap).comp TfMap)) :
    letI := normalBundleFiberBundle g hg.isImmersion
    letI := normalBundleVectorBundle g hg.isImmersion
    letI := normalBundleContMDiffVectorBundle g hg.isImmersion
    letI := normalBundleFiberBundle TfMap (isImmersion_smoothTangentMap f hf)
    letI := normalBundleVectorBundle TfMap (isImmersion_smoothTangentMap f hf)
    letI := normalBundleContMDiffVectorBundle TfMap (isImmersion_smoothTangentMap f hf)
    letI := normalBundleFiberBundle TgMap (isImmersion_smoothTangentMap g hg)
    letI := normalBundleVectorBundle TgMap (isImmersion_smoothTangentMap g hg)
    letI := normalBundleContMDiffVectorBundle TgMap (isImmersion_smoothTangentMap g hg)
    ∃ ST : NormalEmbeddingCompositionSplitting TfMap TgMap
        (isImmersion_smoothTangentMap f hf) (isImmersion_smoothTangentMap g hg) hTC,
      ∀ z : TM,
        let ef := (trivializationAt VTf νTf z).continuousLinearEquivAt ℝ z
          (mem_baseSet_trivializationAt VTf νTf z)
        let eg := trivializationAt Wg Dg (TfMap z)
        let b : VTf → TN := fun v ↦
          Tf.totalMap TfMap (isImmersion_smoothTangentMap f hf) ⟨z, ef.symm v⟩
        let φ : VTf × Wg → TP := fun p ↦
          Tg.totalMap TgMap (isImmersion_smoothTangentMap g hg)
            ⟨b p.1, (Sg.equiv (b p.1)).symm (eg.symm (b p.1) p.2)⟩
        ∀ (v : VTf) (w : Wg),
          (LinearMap.range (mfderiv 𝓘(ℝ, E × E) 𝓘(ℝ, G × G)
            ((TgMap).comp TfMap) z).toLinearMap).mkQ
            (mfderiv 𝓘(ℝ, VTf × Wg) 𝓘(ℝ, G × G) φ 0
              ((NormedSpace.fromTangentSpace (0 : VTf × Wg)).symm (v, w))) =
            (ST.equiv z).symm
              (ef.symm v, (Sg.equiv (TfMap z)).symm (eg.symm (TfMap z) w)) := by
  classical
  let := normalBundleFiberBundle g hg.isImmersion
  let := normalBundleVectorBundle g hg.isImmersion
  let := normalBundleContMDiffVectorBundle g hg.isImmersion
  let := normalBundleFiberBundle TfMap (isImmersion_smoothTangentMap f hf)
  let := normalBundleVectorBundle TfMap (isImmersion_smoothTangentMap f hf)
  let := normalBundleContMDiffVectorBundle TfMap (isImmersion_smoothTangentMap f hf)
  let := normalBundleFiberBundle TgMap (isImmersion_smoothTangentMap g hg)
  let := normalBundleVectorBundle TgMap (isImmersion_smoothTangentMap g hg)
  let := normalBundleContMDiffVectorBundle TgMap (isImmersion_smoothTangentMap g hg)
  let tube (u : TotalSpace VTg νTg) : TP := Tg.diffeomorph u
  let (y : TN) : AddCommGroup (Bg y) := by
    change AddCommGroup (NormalBundle 𝓘(ℝ, F) 𝓘(ℝ, G) g y.proj)
    infer_instance
  let (y : TN) : Module ℝ (Bg y) := by
    change Module ℝ (NormalBundle 𝓘(ℝ, F) 𝓘(ℝ, G) g y.proj)
    infer_instance
  let (y : TN) : ContinuousSMul ℝ (Bg y) := by
    change ContinuousSMul ℝ (NormalBundle 𝓘(ℝ, F) 𝓘(ℝ, G) g y.proj)
    infer_instance
  let base := smoothTangentBundleProjection F N
  let vector : VectorBundle ℝ Vg Bg :=
    VectorBundle.pullback (𝕜 := ℝ) (F := Vg) base
  let := vector
  let smooth : ContMDiffVectorBundle ∞ Vg Bg 𝓘(ℝ, F × F) :=
    ContMDiffVectorBundle.pullback Vg (NormalBundle 𝓘(ℝ, F) 𝓘(ℝ, G) g) 𝓘(ℝ, F × F) base
  let := smooth
  let dAdd (y : TN) : AddCommGroup (Dg y) :=
    inferInstanceAs (AddCommGroup (Bg y × Bg y))
  let := dAdd
  let dModule (y : TN) : Module ℝ (Dg y) := Prod.instModule
  let := dModule
  let (y : TN) : ContinuousSMul ℝ (Dg y) := Prod.continuousSMul
  let productVectorBundle : VectorBundle ℝ Wg Dg :=
    VectorBundle.prod (𝕜 := ℝ) (F₁ := Vg) (E₁ := Bg) (F₂ := Vg) (E₂ := Bg)
  let := productVectorBundle
  let productSmoothBundle : ContMDiffVectorBundle ∞ Wg Dg 𝓘(ℝ, F × F) :=
    Bundle.Prod.contMDiffVectorBundle Vg Bg Vg Bg
  let := productSmoothBundle
  -- Select the right inverse by differentiating the actual second tube itself.
  let normalLift := Tg.exists_normalLift TgMap (isImmersion_smoothTangentMap g hg)
  let Jg := normalLift.choose
  have hJgq := normalLift.choose_spec.1
  have hJgs := normalLift.choose_spec.2.1
  have hJg := normalLift.choose_spec.2.2
  let splitting := exists_normalEmbeddingCompositionSplitting_of_rightInverse
    TfMap TgMap (isImmersion_smoothTangentMap f hf)
    (isImmersion_smoothTangentMap g hg) hTC Jg hJgs hJgq
  let ST := splitting.choose
  have hST := splitting.choose_spec
  refine ⟨ST, ?_⟩
  intro z ef eg b φ
  have hbzero : b 0 = TfMap z := by
    change Tf.totalMap TfMap (isImmersion_smoothTangentMap f hf) ⟨z, ef.symm 0⟩ = _
    rw [map_zero]
    exact Tf.map_zero z
  have hegz : TfMap z ∈ eg.baseSet := mem_baseSet_trivializationAt Wg Dg (TfMap z)
  let eAtlas : MemTrivializationAtlas eg := ⟨trivialization_mem_atlas Wg Dg (TfMap z)⟩
  let := eAtlas
  have heLinear : eg.IsLinear ℝ := trivialization_linear ℝ eg
  have hTg : ContMDiff (𝓘(ℝ, F × F).prod 𝓘(ℝ, VTg)) 𝓘(ℝ, G × G) ∞
      (Tg.totalMap TgMap (isImmersion_smoothTangentMap g hg)) :=
    contMDiff_subtype_val.comp Tg.diffeomorph.contMDiff
  have hb : ContMDiff 𝓘(ℝ, VTf) 𝓘(ℝ, F × F) ∞ b :=
    (contMDiff_subtype_val.comp Tf.diffeomorph.contMDiff).comp
      (contMDiff_fixedFiberEquiv 𝓘(ℝ, E × E) (trivializationAt VTf νTf z) z
        (mem_baseSet_trivializationAt VTf νTf z))
  -- The fixed second frame is used only on its open domain around the zero point.
  let O : Set (VTf × Wg) := (b ⁻¹' eg.baseSet) ×ˢ univ
  have hO : IsOpen O := (eg.open_baseSet.preimage hb.continuous).prod isOpen_univ
  have hzeroO : (0 : VTf × Wg) ∈ O := by
    refine ⟨?_, Set.mem_univ _⟩
    change b 0 ∈ eg.baseSet
    rw [hbzero]
    exact hegz
  have hcoordZero (y : TN) (hy : y ∈ eg.baseSet) : eg.symm y 0 = (0 : Dg y) :=
    @trivialization_symm_zero TN Wg _ _ _ _ Dg _ dAdd dModule eg heLinear y hy
  -- The first partial is the actual first tube followed by the second tangent map.
  let bundleInverse (u : TotalSpace Wg Dg) : TotalSpace VTg νTg :=
    ⟨u.proj, (Sg.equiv u.proj).symm u.snd⟩
  let q := tube ∘ bundleInverse
  have hqzero (y : TN) : q ⟨y, 0⟩ = TgMap y := by
    have heq : bundleInverse ⟨y, 0⟩ = (⟨y, 0⟩ : TotalSpace VTg νTg) :=
      congrArg (TotalSpace.mk y) (Sg.equiv y).symm.map_zero
    exact (congrArg tube heq).trans (Tg.map_zero y)
  have hfirst : (fun v : VTf ↦ φ (v, 0)) =ᶠ[𝓝 0] (TgMap ∘ b) :=
    eventuallyEq_frame_zeroSection eg b 0 hb.continuous.continuousAt hzeroO.1
      q TgMap hcoordZero hqzero
  have hfirstD : (mfderiv 𝓘(ℝ, VTf) 𝓘(ℝ, G × G) (fun v ↦ φ (v, 0)) 0 :
      VTf →L[ℝ] (G × G)) =
      (mfderiv 𝓘(ℝ, F × F) 𝓘(ℝ, G × G) TgMap (TfMap z)).comp
        (mfderiv 𝓘(ℝ, VTf) 𝓘(ℝ, F × F) b 0) := by
    exact mfderiv_model_of_eventuallyEq_comp hb (TgMap).contMDiff hbzero hfirst
  -- The second partial is the same second tube in a different fixed linear frame.
  let eg₀ := (trivializationAt VTg νTg (TfMap z)).continuousLinearEquivAt ℝ (TfMap z)
    (mem_baseSet_trivializationAt VTg νTg (TfMap z))
  let Q : Wg →L[ℝ] νTg (TfMap z) :=
    (Sg.equiv (TfMap z)).symm.toContinuousLinearMap.comp (eg.symmL ℝ (TfMap z))
  let C : Wg →L[ℝ] VTg := eg₀.toContinuousLinearMap.comp Q
  let bg : VTg → TP := fun w ↦
    Tg.totalMap TgMap (isImmersion_smoothTangentMap g hg) ⟨TfMap z, eg₀.symm w⟩
  have hbg : ContMDiff 𝓘(ℝ, VTg) 𝓘(ℝ, G × G) ∞ bg :=
    hTg.comp (contMDiff_fixedFiberEquiv 𝓘(ℝ, F × F) (trivializationAt VTg νTg (TfMap z))
      (TfMap z) (mem_baseSet_trivializationAt VTg νTg (TfMap z)))
  have hbgDifferentiable : MDifferentiableAt 𝓘(ℝ, VTg) 𝓘(ℝ, G × G) bg 0 :=
    hbg.mdifferentiableAt (by simp)
  let frame (y : TN) (w : Wg) : TP :=
    tube ⟨y, (Sg.equiv y).symm (eg.symm y w)⟩
  have hsecond : (fun w : Wg ↦ φ (0, w)) = bg ∘ C := by
    funext w
    let atFiber (u : νTg (TfMap z)) : TP := tube ⟨TfMap z, u⟩
    have hbase : frame (b 0) w = frame (TfMap z) w := congrArg (fun y ↦ frame y w) hbzero
    have hw : eg.symm (TfMap z) w = eg.symmL ℝ (TfMap z) w :=
      (eg.symmL_apply hegz w).symm
    have hcoordinate : frame (TfMap z) w = atFiber (Q w) :=
      congrArg (fun v ↦ atFiber ((Sg.equiv (TfMap z)).symm v)) hw
    have hreturn : (bg ∘ C) w = atFiber (Q w) :=
      congrArg atFiber (eg₀.symm_apply_apply (Q w))
    exact hbase.trans (hcoordinate.trans hreturn.symm)
  have hsecondD (w : Wg) :
      (mfderiv 𝓘(ℝ, Wg) 𝓘(ℝ, G × G) (fun w ↦ φ (0, w)) 0
        ((NormedSpace.fromTangentSpace (0 : Wg)).symm w) : G × G) = Jg (TfMap z) (Q w) := by
    have hj := hJg (TfMap z) (Q w)
    change Jg (TfMap z) (Q w) =
      mfderiv 𝓘(ℝ, VTg) 𝓘(ℝ, G × G) bg 0
        ((NormedSpace.fromTangentSpace (0 : VTg)).symm (C w)) at hj
    have hcomp := mfderiv_comp_linear_at_zero (U := Wg) (V := VTg) (W := G × G) (P := TP)
      (f := fun w ↦ φ (0, w)) (g := bg) hbgDifferentiable C hsecond w
    exact hcomp.trans hj.symm
  have hframe := @contMDiffOn_trivialization_symm_of_contMDiff
    VTf TN Wg VTf VTf (F × F) (F × F) _ _ _ _ _ _ _ _ _ _ _ _
    𝓘(ℝ, VTf) 𝓘(ℝ, F × F) Dg dAdd dModule _ _ _
    productVectorBundle productSmoothBundle b hb eg eAtlas
  have hφ : MDifferentiableAt (𝓘(ℝ, VTf).prod 𝓘(ℝ, Wg)) 𝓘(ℝ, G × G) φ 0 :=
    ((hTg.comp_contMDiffOn (Sg.contMDiff_invFun.comp_contMDiffOn hframe)).contMDiffAt
      (hO.mem_nhds hzeroO)).mdifferentiableAt (by simp)
  -- Add the partial derivatives in the original quotient, then use its actual inverse formula.
  intro v w
  have hsplit : (mfderiv 𝓘(ℝ, VTf × Wg) 𝓘(ℝ, G × G) φ 0
      ((NormedSpace.fromTangentSpace (0 : VTf × Wg)).symm (v, w)) : G × G) =
      mfderiv 𝓘(ℝ, VTf) 𝓘(ℝ, G × G) (fun v ↦ φ (v, 0)) 0
        ((NormedSpace.fromTangentSpace (0 : VTf)).symm v) +
      mfderiv 𝓘(ℝ, Wg) 𝓘(ℝ, G × G) (fun w ↦ φ (0, w)) 0
        ((NormedSpace.fromTangentSpace (0 : Wg)).symm w) := by
    rw [modelWithCornersSelf_prod (𝕜 := ℝ) (E := VTf) (F := Wg),
      ← chartedSpaceSelf_prod (H := VTf) (H' := Wg)]
    exact mfderiv_prod_eq_add_apply (p := (0, 0)) (v := (v, w)) hφ
  have hnormal := Tf.normal_deriv z v
  change (LinearMap.range
    (mfderiv 𝓘(ℝ, E × E) 𝓘(ℝ, F × F) TfMap z).toLinearMap).mkQ
      (mfderiv 𝓘(ℝ, VTf) 𝓘(ℝ, F × F) b 0
        ((NormedSpace.fromTangentSpace (0 : VTf)).symm v)) = ef.symm v at hnormal
  let q := (LinearMap.range (mfderiv 𝓘(ℝ, E × E) 𝓘(ℝ, G × G)
    ((TgMap).comp TfMap) z).toLinearMap).mkQ
  have hqFirst : q (mfderiv 𝓘(ℝ, VTf) 𝓘(ℝ, G × G) (fun v ↦ φ (v, 0)) 0
      ((NormedSpace.fromTangentSpace (0 : VTf)).symm v)) = ST.injection z (ef.symm v) :=
    (congrArg q (DFunLike.congr_fun hfirstD
      ((NormedSpace.fromTangentSpace (0 : VTf)).symm v))).trans
        ((ST.injection_apply z
          (mfderiv 𝓘(ℝ, VTf) 𝓘(ℝ, F × F) b 0
            ((NormedSpace.fromTangentSpace (0 : VTf)).symm v))).symm.trans
          (congrArg (ST.injection z) hnormal))
  have hqSecond : q (mfderiv 𝓘(ℝ, Wg) 𝓘(ℝ, G × G) (fun w ↦ φ (0, w)) 0
      ((NormedSpace.fromTangentSpace (0 : Wg)).symm w)) = q (Jg (TfMap z) (Q w)) :=
    congrArg q (hsecondD w)
  have hQ : Q w = (Sg.equiv (TfMap z)).symm (eg.symm (TfMap z) w) :=
    congrArg (Sg.equiv (TfMap z)).symm (eg.symmL_apply hegz w)
  exact ((congrArg q hsplit).trans (q.map_add _ _)).trans
    ((congrArg₂ (· + ·) hqFirst hqSecond).trans
      ((hST z (ef.symm v) (Q w)).symm.trans
        (congrArg (fun u ↦ (ST.equiv z).symm (ef.symm v, u)) hQ)))

end AtiyahSinger
