/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.ContinuousCoefficientRescaling
public import LeanPool.AtiyahSinger.Geometry.TangentNestedTubeFactorization

/-!
# The actual nested tube in the original product chart

Public module ID: M1485.

The native local factorization of the nested tube becomes a continuous
coefficient shear followed by smooth geometry in the selected original bundle
chart. The chart is the actual product of the first normal frame and the
pulled-back second doubled-normal frame. Both coefficient directions remain
continuous and the coefficients equal identity along the zero section.

The supplied nested map is identified by its actual vector formula. This
connects the supported nested construction to Euclidean rescaling without
assuming that the original transport is smooth.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle Manifold Set Topology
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
local notation "νTf" => NormalBundle 𝓘(ℝ, E × E) 𝓘(ℝ, F × F) (smoothTangentMap f)
local notation "VTf" => NormalModel (E × E) (F × F)
local notation "Vg" => NormalModel F G
local notation "Bg" => (smoothTangentBundleProjection F N : TN → N) *ᵖ
  (NormalBundle 𝓘(ℝ, F) 𝓘(ℝ, G) g)
local notation "Dg" => Bg ×ᵇ Bg
local notation "Wg" => Vg × Vg
local notation "Tfc" => (smoothTangentMap f : TM → TN)
local notation "X" => TotalSpace VTf νTf
local notation "Rsum" => νTf ×ᵇ (Tfc *ᵖ Dg)
local notation "UCoord" => (E × E) × (VTf × Wg)

private theorem fiberBundle_extChartAt_symm_apply {B U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace B] [ChartedSpace U B] {D : B → Type*} [∀ x, TopologicalSpace (D x)]
    [∀ x, Nonempty (D x)] [TopologicalSpace (TotalSpace V D)] [FiberBundle V D]
    (x : TotalSpace V D) (v : U × V)
    (hv : v ∈ (extChartAt (𝓘(ℝ, U).prod 𝓘(ℝ, V)) x).target) :
    let y := (chartAt U x.proj).symm v.1
    (extChartAt (𝓘(ℝ, U).prod 𝓘(ℝ, V)) x).symm v =
      (⟨y, (trivializationAt V D x.proj).symm y v.2⟩ : TotalSpace V D) := by
  have hy : (chartAt U x.proj).symm v.1 ∈ (trivializationAt V D x.proj).baseSet := by
    rw [FiberBundle.extChartAt_target] at hv
    exact hv.1.2
  rw [FiberBundle.extChartAt]
  exact ((trivializationAt V D x.proj).mk_symm hy v.2).symm

private theorem fiberBundle_extChartAt_symm_prod_pullback
    {B₀ B₁ U W₀ W₁ : Type*} [TopologicalSpace B₀] [TopologicalSpace B₁]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [ChartedSpace U B₀]
    [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [NormedAddCommGroup W₁] [NormedSpace ℝ W₁]
    {D₀ : B₀ → Type*} {D₁ : B₁ → Type*}
    [∀ x, TopologicalSpace (D₀ x)] [∀ x, TopologicalSpace (D₁ x)]
    [∀ x, Zero (D₀ x)] [∀ x, Zero (D₁ x)]
    [TopologicalSpace (TotalSpace W₀ D₀)] [TopologicalSpace (TotalSpace W₁ D₁)]
    [FiberBundle W₀ D₀] [FiberBundle W₁ D₁]
    (h : C(B₀, B₁)) (x : TotalSpace (W₀ × W₁) (D₀ ×ᵇ (h *ᵖ D₁))) (p : U × (W₀ × W₁)) :
    let pullbackBundle := FiberBundle.pullback (F := W₁) (E := D₁) h
    letI (y : B₀) : Zero (((h : B₀ → B₁) *ᵖ D₁) y) := inferInstanceAs (Zero (D₁ (h y)))
    letI (y : B₀) : TopologicalSpace (((h : B₀ → B₁) *ᵖ D₁) y) :=
      inferInstanceAs (TopologicalSpace (D₁ (h y)))
    letI : FiberBundle (W₀ × W₁) (D₀ ×ᵇ (h *ᵖ D₁)) :=
      @FiberBundle.prod B₀ _ W₀ _ D₀ _ W₁ _ ((h : B₀ → B₁) *ᵖ D₁) _
        _ _ _ _ inferInstance pullbackBundle
    let k := chartAt U x.proj
    let e₀ := trivializationAt W₀ D₀ x.proj
    let e₁ := trivializationAt W₁ D₁ (h x.proj)
    h (k.symm p.1) ∈ e₁.baseSet →
      (extChartAt (𝓘(ℝ, U).prod 𝓘(ℝ, W₀ × W₁)) x).symm p =
        (⟨k.symm p.1, e₀.symm (k.symm p.1) p.2.1, e₁.symm (h (k.symm p.1)) p.2.2⟩ :
          TotalSpace (W₀ × W₁) (D₀ ×ᵇ (h *ᵖ D₁))) := by
  intro pullbackBundle k e₀ e₁ hhk
  let (y : B₀) : Zero (((h : B₀ → B₁) *ᵖ D₁) y) := inferInstanceAs (Zero (D₁ (h y)))
  let (y : B₀) : TopologicalSpace (((h : B₀ → B₁) *ᵖ D₁) y) :=
    inferInstanceAs (TopologicalSpace (D₁ (h y)))
  let productBundle : FiberBundle (W₀ × W₁) (D₀ ×ᵇ (h *ᵖ D₁)) :=
    @FiberBundle.prod B₀ _ W₀ _ D₀ _ W₁ _ ((h : B₀ → B₁) *ᵖ D₁) _
      _ _ _ _ inferInstance pullbackBundle
  let y := k.symm p.1
  have hmk := (e₁.pullback h).mk_symm hhk p.2.2
  have hpull : (e₁.pullback h).symm y p.2.2 = e₁.symm (h y) p.2.2 :=
    eq_of_heq (congr_arg_heq (fun w : TotalSpace W₁ (h *ᵖ D₁) ↦ w.snd) hmk)
  have hchart := @FiberBundle.extChartAt ℝ B₀ (W₀ × W₁) (D₀ ×ᵇ (h *ᵖ D₁))
    _ _ _ _ (fun y ↦ inferInstanceAs (TopologicalSpace (D₀ y × D₁ (h y))))
    U _ _ U _ 𝓘(ℝ, U) _ _ productBundle x
  have hsymm := congrArg (fun chart : PartialEquiv
    (TotalSpace (W₀ × W₁) (D₀ ×ᵇ (h *ᵖ D₁))) (U × (W₀ × W₁)) ↦ chart.symm p) hchart
  exact hsymm.trans ((Trivialization.prod_symm_apply e₀ (e₁.pullback h) y p.2.1 p.2.2).trans
    (congrArg (TotalSpace.mk' (W₀ × W₁) y) (Prod.ext rfl hpull)))

private theorem vectorBundle_extChartAt_symm_zero {B U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace B] [ChartedSpace U B] {D : B → Type*} [∀ x, TopologicalSpace (D x)]
    [∀ x, AddCommGroup (D x)] [∀ x, Module ℝ (D x)]
    [TopologicalSpace (TotalSpace V D)] [FiberBundle V D] [VectorBundle ℝ V D]
    (x : TotalSpace V D) (v : U)
    (hv : (v, (0 : V)) ∈ (extChartAt (𝓘(ℝ, U).prod 𝓘(ℝ, V)) x).target) :
    (extChartAt (𝓘(ℝ, U).prod 𝓘(ℝ, V)) x).symm (v, 0) =
      (⟨(chartAt U x.proj).symm v, 0⟩ : TotalSpace V D) := by
  have h := fiberBundle_extChartAt_symm_apply x (v, 0) hv
  let y := (chartAt U x.proj).symm v
  let e := trivializationAt V D x.proj
  have hy : y ∈ e.baseSet := by
    rw [FiberBundle.extChartAt_target] at hv
    exact hv.1.2
  have hz : e.symm y (0 : V) = 0 := (e.symmL_apply (R := ℝ) hy 0).symm.trans
    (map_zero (e.symmL ℝ y))
  exact h.trans (congrArg (TotalSpace.mk' V y) hz)

private theorem vectorBundle_extChartAt_symm_over_center {B U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace B] [ChartedSpace U B] {D : B → Type*} [∀ x, TopologicalSpace (D x)]
    [∀ x, AddCommGroup (D x)] [∀ x, Module ℝ (D x)]
    [TopologicalSpace (TotalSpace V D)] [FiberBundle V D] [VectorBundle ℝ V D]
    (x : TotalSpace V D) (v : V) :
    let e := trivializationAt V D x.proj
    let hx := mem_baseSet_trivializationAt V D x.proj
    let κ := chartAt U x.proj
    (extChartAt (𝓘(ℝ, U).prod 𝓘(ℝ, V)) x).symm (κ x.proj, v) =
      (⟨x.proj, (e.continuousLinearEquivAt ℝ x.proj hx).symm v⟩ : TotalSpace V D) := by
  intro e hx κ
  have hκ : κ.symm (κ x.proj) = x.proj := κ.left_inv (mem_chart_source U x.proj)
  have htarget : (κ x.proj, v) ∈ (extChartAt (𝓘(ℝ, U).prod 𝓘(ℝ, V)) x).target := by
    rw [FiberBundle.extChartAt_target]
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩
    · exact mem_extChartAt_target (I := 𝓘(ℝ, U)) x.proj
    · change κ.symm (κ x.proj) ∈ e.baseSet
      exact hκ.symm ▸ hx
  refine (fiberBundle_extChartAt_symm_apply x (κ x.proj, v) htarget).trans ?_
  change (⟨κ.symm (κ x.proj), e.symm (κ.symm (κ x.proj)) v⟩ : TotalSpace V D) = _
  rw [hκ]
  exact (e.mk_symm hx v).trans (e.symm_apply_eq_mk_continuousLinearEquivAt_symm x.proj hx v)

private theorem vectorBundle_extChartAt_zero {B U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace B] [ChartedSpace U B] {D : B → Type*} [∀ x, TopologicalSpace (D x)]
    [∀ x, AddCommGroup (D x)] [∀ x, Module ℝ (D x)]
    [TopologicalSpace (TotalSpace V D)] [FiberBundle V D] [VectorBundle ℝ V D]
    (x : B) :
    (extChartAt (𝓘(ℝ, U).prod 𝓘(ℝ, V)) (⟨x, 0⟩ : TotalSpace V D)) ⟨x, 0⟩ =
      (chartAt U x x, 0) := by
  rw [FiberBundle.extChartAt]
  let e := trivializationAt V D x
  change (chartAt U x (e ⟨x, 0⟩).1, (e ⟨x, 0⟩).2) = _
  rw [e.apply_eq_prod_continuousLinearEquivAt ℝ x (mem_baseSet_trivializationAt V D x), map_zero]

private theorem tangentNestedTube_sumChart_symm_apply (z₀ : TM) (p : UCoord) :
    letI := normalBundleFiberBundle g hg.isImmersion
    letI := normalBundleFiberBundle (smoothTangentMap f) (isImmersion_smoothTangentMap f hf)
    let κ := chartAt (E × E) z₀
    let ef := trivializationAt VTf νTf z₀
    let eg := trivializationAt Wg Dg (smoothTangentMap f z₀)
    smoothTangentMap f (κ.symm p.1) ∈ eg.baseSet →
    ∀ y : X, y = ⟨κ.symm p.1, ef.symm (κ.symm p.1) p.2.1⟩ →
      (extChartAt (𝓘(ℝ, E × E).prod 𝓘(ℝ, VTf × Wg))
        (⟨z₀, 0⟩ : TotalSpace (VTf × Wg) Rsum)).symm p =
          (⟨y.proj, y.snd, eg.symm (smoothTangentMap f y.proj) p.2.2⟩ :
            TotalSpace (VTf × Wg) Rsum) := by
  let := normalBundleFiberBundle g hg.isImmersion
  let := normalBundleFiberBundle (smoothTangentMap f) (isImmersion_smoothTangentMap f hf)
  intro κ ef eg hgbase y hy
  subst y
  let tf : C(TM, TN) := ⟨smoothTangentMap f, (smoothTangentMap f).contMDiff.continuous⟩
  exact fiberBundle_extChartAt_symm_prod_pullback
    (U := E × E) (D₀ := νTf) (D₁ := Dg) tf (⟨z₀, 0⟩ : TotalSpace (VTf × Wg) Rsum) p hgbase

private theorem tangentNestedTube_targetFrame_zero (center y : TN) :
    letI := normalBundleFiberBundle g hg.isImmersion
    letI := normalBundleVectorBundle g hg.isImmersion
    letI := normalBundleFiberBundle (smoothTangentMap g) (isImmersion_smoothTangentMap g hg)
    let eg := trivializationAt Wg Dg center
    y ∈ eg.baseSet →
      Tg.totalMap (smoothTangentMap g) (isImmersion_smoothTangentMap g hg)
        ⟨y, (Sg.equiv y).symm (eg.symm y 0)⟩ = smoothTangentMap g y := by
  let := normalBundleFiberBundle g hg.isImmersion
  let := normalBundleVectorBundle g hg.isImmersion
  let := normalBundleFiberBundle (smoothTangentMap g) (isImmersion_smoothTangentMap g hg)
  intro eg hy
  have hz : eg.symm y (0 : Wg) = 0 :=
    (eg.symmL_apply (R := ℝ) hy 0).symm.trans ((eg.symmL ℝ y).map_zero)
  let output (v : NormalBundle 𝓘(ℝ, F × F) 𝓘(ℝ, G × G) (smoothTangentMap g) y) : TP :=
    Tg.totalMap (smoothTangentMap g) (isImmersion_smoothTangentMap g hg) ⟨y, v⟩
  have hstep := (congrArg (Sg.equiv y).symm hz).trans (Sg.equiv y).symm.map_zero
  exact (congrArg output hstep).trans (Tg.map_zero y)

-- The selected native sum chart is used on both sides of the exact factorization.
/-- The actual nested tube is smooth geometry after the same continuous coefficient shear. -/
theorem exists_tangentNestedTube_coordinateFactorization (z₀ : TM) :
    letI := normalBundleFiberBundle g hg.isImmersion
    letI := normalBundleVectorBundle g hg.isImmersion
    letI := normalBundleContMDiffVectorBundle g hg.isImmersion
    letI := normalBundleFiberBundle (smoothTangentMap f) (isImmersion_smoothTangentMap f hf)
    letI := normalBundleVectorBundle (smoothTangentMap f) (isImmersion_smoothTangentMap f hf)
    letI := normalBundleContMDiffVectorBundle
      (smoothTangentMap f) (isImmersion_smoothTangentMap f hf)
    letI := normalBundleFiberBundle (smoothTangentMap g) (isImmersion_smoothTangentMap g hg)
    letI := normalBundleVectorBundle (smoothTangentMap g) (isImmersion_smoothTangentMap g hg)
    letI := normalBundleContMDiffVectorBundle
      (smoothTangentMap g) (isImmersion_smoothTangentMap g hg)
    let a : C(X, TN) := ⟨fun z ↦ smoothTangentMap f z.proj,
      (smoothTangentMap f).contMDiff.continuous.comp (FiberBundle.continuous_proj VTf νTf)⟩
    let b := Tf.totalMap (smoothTangentMap f) (isImmersion_smoothTangentMap f hf)
    let c := extChartAt (𝓘(ℝ, E × E).prod 𝓘(ℝ, VTf × Wg))
      (⟨z₀, 0⟩ : TotalSpace (VTf × Wg) Rsum)
    let cf := extChartAt (𝓘(ℝ, E × E).prod 𝓘(ℝ, VTf)) (⟨z₀, 0⟩ : X)
    let eg := trivializationAt Wg Dg (smoothTangentMap f z₀)
    let Ψ : UCoord → TP := fun p ↦
      Tg.totalMap (smoothTangentMap g) (isImmersion_smoothTangentMap g hg)
        ⟨b (cf.symm (p.1, p.2.1)), (Sg.equiv (b (cf.symm (p.1, p.2.1)))).symm
          (eg.symm (b (cf.symm (p.1, p.2.1))) p.2.2)⟩
    ∀ R : ∀ x : X, Dg (a x) ≃ₗ[ℝ] Dg (b x),
      Continuous (fun z : TotalSpace Wg ((a : X → TN) *ᵖ Dg) ↦
        (⟨z.proj, R z.proj z.snd⟩ : TotalSpace Wg ((b : X → TN) *ᵖ Dg))) →
      Continuous (fun z : TotalSpace Wg ((b : X → TN) *ᵖ Dg) ↦
        (⟨z.proj, (R z.proj).symm z.snd⟩ : TotalSpace Wg ((a : X → TN) *ᵖ Dg))) →
      (∀ (z : TM) (w : Dg (a ⟨z, 0⟩)), HEq (R ⟨z, 0⟩ w) w) →
      ∀ N : TotalSpace (VTf × Wg) Rsum → TP,
        (∀ z, N z = Tg.totalMap (smoothTangentMap g) (isImmersion_smoothTangentMap g hg)
          ⟨b ⟨z.proj, z.snd.1⟩, (Sg.equiv (b ⟨z.proj, z.snd.1⟩)).symm
            (R ⟨z.proj, z.snd.1⟩ z.snd.2)⟩) →
        ∃ A : (E × E) × VTf → Wg ≃L[ℝ] Wg,
          ∃ S : Set ((E × E) × VTf), ∃ hS : IsOpen S,
            ∃ hA : ContinuousOn (fun p : ((E × E) × VTf) × Wg ↦ A p.1 p.2) (S ×ˢ univ),
              ∃ hAi : ContinuousOn (fun p : ((E × E) × VTf) × Wg ↦
                  (A p.1).symm p.2) (S ×ˢ univ),
                ((chartAt (E × E) z₀ z₀), 0) ∈ S ∧
                (∀ x : E × E, (x, (0 : VTf)) ∈ S →
                  A (x, 0) = ContinuousLinearEquiv.refl ℝ Wg) ∧
                ContMDiffOn 𝓘(ℝ, UCoord) 𝓘(ℝ, G × G) ∞ Ψ
                  {p | (p.1, p.2.1) ∈ S} ∧
                (∀ x : E × E, (x, (0 : VTf)) ∈ S →
                  Ψ (x, 0) = smoothTangentMap g
                    (smoothTangentMap f ((chartAt (E × E) z₀).symm x))) ∧
                (let ef := (trivializationAt VTf νTf z₀).continuousLinearEquivAt ℝ z₀
                   (mem_baseSet_trivializationAt VTf νTf z₀)
                 ∀ (v : VTf) (w : Wg), Ψ (chartAt (E × E) z₀ z₀, v, w) =
                   Tg.totalMap (smoothTangentMap g) (isImmersion_smoothTangentMap g hg)
                     ⟨b ⟨z₀, ef.symm v⟩, (Sg.equiv (b ⟨z₀, ef.symm v⟩)).symm
                       (eg.symm (b ⟨z₀, ef.symm v⟩) w)⟩) ∧
                (∀ p : UCoord, (p.1, p.2.1) ∈ S →
                  N (c.symm p) = Ψ (continuousCoefficientShear A S hS hA hAi p)) := by
  classical
  let := normalBundleFiberBundle g hg.isImmersion
  let := normalBundleVectorBundle g hg.isImmersion
  let := normalBundleContMDiffVectorBundle g hg.isImmersion
  let := normalBundleFiberBundle (smoothTangentMap f) (isImmersion_smoothTangentMap f hf)
  let := normalBundleVectorBundle (smoothTangentMap f) (isImmersion_smoothTangentMap f hf)
  let := normalBundleContMDiffVectorBundle
    (smoothTangentMap f) (isImmersion_smoothTangentMap f hf)
  let := normalBundleFiberBundle (smoothTangentMap g) (isImmersion_smoothTangentMap g hg)
  let := normalBundleVectorBundle (smoothTangentMap g) (isImmersion_smoothTangentMap g hg)
  let := normalBundleContMDiffVectorBundle
    (smoothTangentMap g) (isImmersion_smoothTangentMap g hg)
  intro a b c chart eg Ψ R hR hRi hRzero N hN
  let cf : OpenPartialHomeomorph X ((E × E) × VTf) :=
    { toPartialEquiv := chart
      open_source := isOpen_extChartAt_source _
      open_target := isOpen_extChartAt_target _
      continuousOn_toFun := continuousOn_extChartAt _
      continuousOn_invFun := continuousOn_extChartAt_symm _ }
  have hci : ContMDiffOn 𝓘(ℝ, (E × E) × VTf)
      (𝓘(ℝ, E × E).prod 𝓘(ℝ, VTf)) ∞ cf.symm cf.target :=
    contMDiffOn_extChartAt_symm (⟨z₀, 0⟩ : X)
  let Ψ₀ : X × Wg → TP := fun p ↦
    Tg.totalMap (smoothTangentMap g) (isImmersion_smoothTangentMap g hg)
      ⟨b p.1, (Sg.equiv (b p.1)).symm (eg.symm (b p.1) p.2)⟩
  have hfactor := exists_tangentNestedTube_factorization f g hf hg Tf Tg Sg
    (smoothTangentMap f z₀) R hR hRi hRzero
  let An := hfactor.choose
  have hAn := hfactor.choose_spec.1
  have hAni := hfactor.choose_spec.2.1
  have hΨ₀ := hfactor.choose_spec.2.2.1
  have hformula := hfactor.choose_spec.2.2.2.1
  have hzero := hfactor.choose_spec.2.2.2.2
  let O : Set X := a ⁻¹' eg.baseSet ∩ b ⁻¹' eg.baseSet
  have hO : IsOpen O :=
    (eg.open_baseSet.preimage a.continuous).inter (eg.open_baseSet.preimage b.continuous)
  let S : Set ((E × E) × VTf) := cf.target ∩ cf.symm ⁻¹' O
  have hS : IsOpen S := cf.symm.isOpen_inter_preimage hO
  let A : (E × E) × VTf → Wg ≃L[ℝ] Wg := fun p ↦ An (cf.symm p)
  let coordinates (p : ((E × E) × VTf) × Wg) := (cf.symm p.1, p.2)
  have hcoordinates : ContinuousOn coordinates (S ×ˢ (univ : Set Wg)) :=
    (cf.continuousOn_symm.mono (fun _ (hp : _ ∈ S) ↦ hp.1)).prodMap continuousOn_id
  have hmaps : MapsTo coordinates (S ×ˢ (univ : Set Wg)) (O ×ˢ univ) :=
    fun _ h ↦ ⟨h.1.2, h.2⟩
  have hA := hAn.comp hcoordinates hmaps
  have hAi := hAni.comp hcoordinates hmaps
  let κ := chartAt (E × E) z₀
  let ef := trivializationAt VTf νTf z₀
  have hcfpoint : cf ⟨z₀, 0⟩ = (κ z₀, 0) :=
    vectorBundle_extChartAt_zero (U := E × E) (V := VTf) (D := νTf) z₀
  have hcfzero : cf.symm (κ z₀, 0) = (⟨z₀, 0⟩ : X) := by
    rw [← hcfpoint]
    exact cf.left_inv (mem_extChartAt_source _)
  have hmem : (κ z₀, (0 : VTf)) ∈ S := by
    refine ⟨hcfpoint ▸ cf.map_source (mem_extChartAt_source _), ?_⟩
    change cf.symm (κ z₀, 0) ∈ O
    rw [hcfzero]
    refine ⟨mem_baseSet_trivializationAt Wg Dg (smoothTangentMap f z₀), ?_⟩
    change b ⟨z₀, 0⟩ ∈ eg.baseSet
    rw [show b ⟨z₀, 0⟩ = smoothTangentMap f z₀ from Tf.map_zero z₀]
    exact mem_baseSet_trivializationAt Wg Dg (smoothTangentMap f z₀)
  have hinverse (p : (E × E) × VTf) (hp : p ∈ cf.target) :
      cf.symm p = (⟨κ.symm p.1, ef.symm (κ.symm p.1) p.2⟩ : X) :=
    fiberBundle_extChartAt_symm_apply (⟨z₀, 0⟩ : X) p hp
  have hizero (x : E × E) (hx : (x, (0 : VTf)) ∈ cf.target) :
      cf.symm (x, 0) = (⟨κ.symm x, 0⟩ : X) :=
    vectorBundle_extChartAt_symm_zero (⟨z₀, 0⟩ : X) x hx
  have hAzero (x : E × E) (hx : (x, (0 : VTf)) ∈ S) :
      A (x, 0) = ContinuousLinearEquiv.refl ℝ Wg := by
    have hv := hizero x hx.1
    have hz : a (⟨κ.symm x, 0⟩ : X) ∈ eg.baseSet := by
      have hbase := congrArg (fun y : X ↦ a y ∈ eg.baseSet) hv
      exact hbase.mp hx.2.1
    exact (congrArg An hv).trans (hzero _ hz)
  have hΨ : ContMDiffOn 𝓘(ℝ, UCoord) 𝓘(ℝ, G × G) ∞ Ψ
      {p | (p.1, p.2.1) ∈ S} := by
    have hpair : ContMDiff 𝓘(ℝ, UCoord) 𝓘(ℝ, (E × E) × VTf) ∞
        (fun p : UCoord ↦ (p.1, p.2.1)) :=
      (contDiff_fst.prodMk contDiff_snd.fst).contMDiff
    have hthird : ContMDiff 𝓘(ℝ, UCoord) 𝓘(ℝ, Wg) ∞ (fun p : UCoord ↦ p.2.2) :=
      contDiff_snd.snd.contMDiff
    have hmaps : MapsTo (fun p : UCoord ↦ (p.1, p.2.1))
        {p | (p.1, p.2.1) ∈ S} cf.target := fun _ hp ↦ hp.1
    have hinput := (hci.comp hpair.contMDiffOn hmaps).prodMk hthird.contMDiffOn
    exact hΨ₀.comp hinput (fun p hp ↦ ⟨hp.2.2, mem_univ _⟩)
  have hΨzero (x : E × E) (hx : (x, (0 : VTf)) ∈ S) :
      Ψ (x, 0) = smoothTangentMap g (smoothTangentMap f (κ.symm x)) := by
    let y := b (cf.symm (x, 0))
    have htarget := tangentNestedTube_targetFrame_zero g hg Tg Sg (smoothTangentMap f z₀) y hx.2.2
    have hbase : y = smoothTangentMap f (κ.symm x) :=
      (congrArg b (hizero x hx.1)).trans (Tf.map_zero (κ.symm x))
    exact htarget.trans (congrArg (smoothTangentMap g) hbase)
  have hvertical (v : VTf) : cf.symm (κ z₀, v) =
      (⟨z₀, (ef.continuousLinearEquivAt ℝ z₀
        (mem_baseSet_trivializationAt VTf νTf z₀)).symm v⟩ : X) := by
    exact vectorBundle_extChartAt_symm_over_center (⟨z₀, 0⟩ : X) v
  refine ⟨A, S, hS, hA, hAi, hmem, hAzero, hΨ, hΨzero, ?_, ?_⟩
  · intro frame v w
    exact congrArg (fun y : X ↦ Ψ₀ (y, w)) (hvertical v)
  intro p hp
  have hin : c.symm p =
      (⟨(cf.symm (p.1, p.2.1)).proj,
        ((cf.symm (p.1, p.2.1)).snd,
          eg.symm (a (cf.symm (p.1, p.2.1))) p.2.2)⟩ :
        TotalSpace (VTf × Wg) Rsum) := by
    have hpcoord := hinverse (p.1, p.2.1) hp.1
    have hbase := congrArg a hpcoord
    have hgbase : smoothTangentMap f (κ.symm p.1) ∈ eg.baseSet := hbase ▸ hp.2.1
    exact tangentNestedTube_sumChart_symm_apply f g hf hg z₀ p hgbase _ hpcoord
  -- This is the exact supplied nested map, with no differentiability imposed on R.
  exact (congrArg N hin).trans ((hN _).trans
    (hformula (cf.symm (p.1, p.2.1)) hp.2.1 hp.2.2 p.2.2))

end AtiyahSinger
