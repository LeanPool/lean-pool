/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.CosphereContinuousTopology
public import LeanPool.AtiyahSinger.Analysis.CotangentBoundarySmoothness
public import LeanPool.AtiyahSinger.Analysis.EquivariantSymbolCovariance
public import LeanPool.AtiyahSinger.Analysis.OpenOperatorCoordinates
public import LeanPool.AtiyahSinger.Analysis.PuncturedSymbol
public import LeanPool.AtiyahSinger.Geometry.CotangentEuclideanModel
public import LeanPool.AtiyahSinger.Geometry.EquivariantBundleMapAverageFamily
import LeanPool.AtiyahSinger.Geometry.EquivariantCotangentActionContinuity
public import LeanPool.AtiyahSinger.Geometry.SmoothEquivariantPullback

/-!
# Equivariant projection in the original cosphere section topology

Public module ID: M0496.

An invariant smooth cotangent metric makes radial extension compatible with the
specified cotangent and bundle actions. The actual normalized Haar average on
those original punctured pullback bundles therefore induces a continuous map
on the original compact-open space of continuous cosphere symbols. Its image
is equivariant, it fixes equivariant symbols, and it preserves smooth symbols.

The construction retains arbitrary source and target fiber universes and ranks.
Only spatial variables are differentiated, so the group model need not be finite
dimensional. The smooth cosphere topology is not identified with the continuous
one. This is the averaging projection used with ordinary smooth density to control
elliptic relative paths, supplementing SG III.7.10--7.11 and III.9.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle IsManifold MeasureTheory Topology
open scoped Manifold ContDiff


variable {V HG : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace HG]
  (IG : ModelWithCorners ℝ V HG)
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [ChartedSpace HG G] [hG : IsManifold IG ∞ G]
  [hGC : CompactSpace G] [hGT : T2Space G]
  {n r q : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [hM : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [hT : T2Space M]
  [MulAction G M] [ContinuousSMul G M]
  [hAction : ContMDiffSMul IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G M]
  {E F : M → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin r)) E]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
  [∀ x, NormedAddCommGroup (F x)] [∀ x, NormedSpace ℂ (F x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin q)) F)]
  [FiberBundle (EuclideanSpace ℂ (Fin q)) F]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin q)) F]
  [hE : IsSmoothComplexBundle (n := n) (r := r) E]
  [hF : IsSmoothComplexBundle (n := n) (r := q) F]
  (σE : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
    EquivariantStructure G E)
  (σF : letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
    EquivariantStructure G F)
  (hσE : σE.IsSmooth (n := n) (r := r) IG)
  (hσF : σF.IsSmooth (n := n) (r := q) IG)

private theorem continuous_model_pullback_map
    {Y X B : Type*} [TopologicalSpace Y] [TopologicalSpace X] [TopologicalSpace B]
    {V : Type*} {D : B → Type*}
    [TopologicalSpace (TotalSpace V D)] (p : C(X, B))
    (f : Y → TotalSpace Unit ((p : X → B) *ᵖ D))
    (hbase : Continuous (fun y ↦ (f y).proj))
    (hvalue : @Continuous _ _ _ (modelTopology V D)
      (fun y ↦ (⟨p (f y).proj, (f y).snd⟩ : TotalSpace Unit D))) :
    @Continuous _ _ _ (modelTopology V ((p : X → B) *ᵖ D)) f := by
  let := modelTopology V D
  rw [modelTopology_pullback_eq D p]
  exact (inducing_pullbackTotalSpaceEmbedding Unit D p).continuous_iff.mpr
    (hbase.prodMk hvalue)

omit hT in
private theorem continuous_pulled_homFamily
    {C W : Type*} [TopologicalSpace C] [TopologicalSpace W]
    (p : C(W, M)) (b₀ : C → ∀ y : W, E (p y) →L[ℂ] F (p y)) :
    let E' := (p : W → M) *ᵖ E
    let F' := (p : W → M) *ᵖ F
    letI := modelTopology (EuclideanSpace ℂ (Fin r)) E'
    letI := modelTopology (EuclideanSpace ℂ (Fin q)) F'
    ∀ (B : C → Hom E' F'),
      (∀ a y v, b₀ a y v = (B a).linearMap y v) →
      Continuous (fun z : C × TotalSpace Unit E' ↦ (B z.1).totalMap z.2) →
      Continuous (fun y : C × W ↦
        (⟨p y.2, b₀ y.1 y.2⟩ : TotalSpace
          (EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin q))
          (fun x ↦ E x →L[ℂ] F x))) := by
  intro E' F' B hb₀ hB
  let := modelTopology (EuclideanSpace ℂ (Fin r)) E
  let := modelTopology (EuclideanSpace ℂ (Fin q)) F
  let := modelTopology (EuclideanSpace ℂ (Fin r)) E'
  let := modelTopology (EuclideanSpace ℂ (Fin q)) F'
  have hEtop := modelTopology_pullback_eq (H := EuclideanSpace ℂ (Fin r)) E p
  have hFtop := modelTopology_pullback_eq (H := EuclideanSpace ℂ (Fin q)) F p
  let Y := C × W
  have hf : Continuous (fun y : Y ↦ p y.2) := p.continuous.comp continuous_snd
  apply continuous_iff_continuousAt.mpr
  intro y₀
  apply (continuousAt_hom_bundle (RingHom.id ℂ) _).mpr
  refine ⟨hf.continuousAt, ?_⟩
  let e := trivializationAt (EuclideanSpace ℂ (Fin r)) E (p y₀.2)
  let f := trivializationAt (EuclideanSpace ℂ (Fin q)) F (p y₀.2)
  have he₀ : p y₀.2 ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hf₀ : p y₀.2 ∈ f.baseSet := mem_baseSet_trivializationAt _ _ _
  have hevent : ∀ᶠ y : Y in 𝓝 y₀, p y.2 ∈ e.baseSet :=
    hf.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds he₀)
  have hfevent : ∀ᶠ y : Y in 𝓝 y₀, p y.2 ∈ f.baseSet :=
    hf.continuousAt.preimage_mem_nhds (f.open_baseSet.mem_nhds hf₀)
  apply continuousAt_clm_apply.mpr
  intro v
  have hsection : ContinuousAt (fun y : Y ↦
      (⟨p y.2, e.symm (p y.2) v⟩ : TotalSpace (EuclideanSpace ℂ (Fin r)) E)) y₀ := by
    have hmaps : Set.MapsTo (fun y : Y ↦ (p y.2, v))
        {y | p y.2 ∈ e.baseSet} (e.baseSet ×ˢ Set.univ) :=
      fun _ hy ↦ ⟨hy, Set.mem_univ v⟩
    have hlocal := e.continuousOn_symm.comp
      (hf.prodMk (continuous_const (y := v))).continuousOn hmaps
    exact hlocal.continuousAt hevent
  have hpull : ContinuousAt (fun y : Y ↦
      (⟨y.2, e.symm (p y.2) v⟩ : TotalSpace Unit E')) y₀ := by
    change @ContinuousAt _ _ _ (modelTopology (EuclideanSpace ℂ (Fin r)) E') _ _
    rw [hEtop]
    let : TopologicalSpace (TotalSpace Unit E') :=
      @Pullback.TotalSpace.topologicalSpace M Unit E W (p : W → M) _
        (modelTopology (EuclideanSpace ℂ (Fin r)) E)
    rw [(inducing_pullbackTotalSpaceEmbedding Unit E p).continuousAt_iff]
    exact continuousAt_snd.prodMk
      ((continuous_unitTotalEquiv_symm (EuclideanSpace ℂ (Fin r)) E).continuousAt.comp
        hsection)
  have hout := hB.continuousAt.comp (continuousAt_fst.prodMk hpull)
  have hliftF : Continuous (fun z : TotalSpace Unit F' ↦
      (⟨p z.proj, z.snd⟩ : TotalSpace Unit F)) := by
    change @Continuous _ _ (modelTopology (EuclideanSpace ℂ (Fin q)) F') _ _
    rw [hFtop]
    exact Pullback.continuous_lift Unit F p
  let value (y : Y) : TotalSpace (EuclideanSpace ℂ (Fin q)) F :=
    ⟨p y.2, (B y.1).linearMap y.2 (e.symm (p y.2) v)⟩
  have hsource : value y₀ ∈ f.source := f.mem_source.mpr hf₀
  have hcoord := (f.continuousAt hsource).snd.comp
    ((continuous_unitTotalEquiv (EuclideanSpace ℂ (Fin q)) F).continuousAt.comp
      (hliftF.continuousAt.comp hout))
  apply hcoord.congr_of_eventuallyEq
  filter_upwards [hevent, hfevent] with y hey hfy
  change (f.continuousLinearMapAt ℂ (p y.2))
    (b₀ y.1 y.2 ((e.symmL ℂ (p y.2)) v)) =
      (f ⟨p y.2, (B y.1).linearMap y.2 (e.symm (p y.2) v)⟩).2
  have heq := e.symmL_apply (R := ℂ) hey v
  have hvalue := (congrArg (b₀ y.1 y.2) heq).trans
    (hb₀ y.1 y.2 (e.symm (p y.2) v))
  exact (congrArg (f.continuousLinearMapAt ℂ (p y.2)) hvalue).trans
    (f.continuousLinearMapAt_apply_of_mem ℂ hfy _)

omit hT in
private theorem cosphereExtension_zero_degree
    (h : SmoothCotangentMetric (n := n) (M := M))
    (a : CosphereSymbolFunction (n := n) (E := E) (F := F) h)
    (z : PuncturedCotangentBundle (n := n) (M := M)) (v : E z.val.proj) :
    cosphereExtension h 0 a z.val.proj z.val.snd v = a (h.radial z) v := by
  rw [cosphereExtension_of_ne_zero h 0 a z.val.proj z.val.snd z.property]
  simp only [Real.rpow_zero, Complex.ofReal_one, SmoothCotangentMetric.radial]
  exact congrArg (fun L : E z.val.proj →L[ℂ] F z.val.proj ↦ L v) (one_smul ℂ _)

omit hT [VectorBundle ℂ (EuclideanSpace ℂ (Fin q)) F] in
private theorem isSmoothBundleMap_iterated_pullback
    {X W : Type*} {m : ℕ} [TopologicalSpace X] [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) W] (p : C(X, M)) (i : C(W, X))
    (a : ∀ z : W, E (p (i z)) →ₗ[ℂ] F (p (i z)))
    (ha : IsSmoothBundleMap (n := m) (r := r) (q := q) (M := W)
      (E := (p.comp i : W → M) *ᵖ E) (F := (p.comp i : W → M) *ᵖ F) a) :
    IsSmoothBundleMap (n := m) (r := r) (q := q) (M := W)
      (E := (i : W → X) *ᵖ ((p : X → M) *ᵖ E))
      (F := (i : W → X) *ᵖ ((p : X → M) *ᵖ F)) a := by
  rintro _ ⟨_, ⟨e, he, rfl⟩, rfl⟩ _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩ k
  let := he
  let := hf
  let : MemTrivializationAtlas (e.pullback p) := ⟨⟨e, he, rfl⟩⟩
  let : MemTrivializationAtlas (f.pullback p) := ⟨⟨f, hf, rfl⟩⟩
  let e' := e.pullback (p.comp i)
  let f' := f.pullback (p.comp i)
  let : MemTrivializationAtlas e' := ⟨⟨e, he, rfl⟩⟩
  let : MemTrivializationAtlas f' := ⟨⟨f, hf, rfl⟩⟩
  apply (ha e' f' k).congr
  intro z hz
  let v := EuclideanSpace.single k (1 : ℂ)
  have h₁ : ((e.pullback p).pullback i).symmL ℂ z v = e.symm (p (i z)) v := by
    rw [((e.pullback p).pullback i).symmL_apply (R := ℂ) hz.1,
      ((e.pullback p).pullback i).symm_apply hz.1]
    change (e.pullback p).symm (i z) v = _
    rw [(e.pullback p).symm_apply hz.1]
    rfl
  have h₂ : e'.symmL ℂ z v = e.symm (p (i z)) v := by
    rw [e'.symmL_apply (R := ℂ) hz.1, (e.pullback (p.comp i)).symm_apply hz.1]
    rfl
  exact congrArg (fun w ↦ (f ⟨p (i z), a z w⟩).2) (h₁.trans h₂.symm)

private theorem contMDiffAt_covectorInChart_nonzero :
    let CT := CotangentTotalSpace (n := n) (M := M)
    letI := cotangentEuclideanChartedSpace (n := n) (M := M)
    let W : TopologicalSpace.Opens CT :=
      ⟨cotangentZeroSetᶜ, isClosed_cotangentZeroSet.isOpen_compl⟩
    let p : C(W, M) := (cotangentProjection (n := n) (M := M)).comp
      ⟨Subtype.val, continuous_subtype_val⟩
    ∀ z₀ : W, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + n)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (fun z : W ↦ covectorInChart (chartAt (EuclideanSpace ℝ (Fin n)) (p z₀))
        (p z) z.val.snd) z₀ := by
  let := cotangentEuclideanChartedSpace (n := n) (M := M)
  let := cotangentEuclidean_isManifold (n := n) (M := M)
  intro CT W p z₀
  let V₀ := EuclideanSpace ℝ (Fin n)
  let I₀ := 𝓘(ℝ, V₀).prod 𝓘(ℝ, CotangentModel n)
  have hreverse := (contMDiff_id_cotangentEuclidean (n := n) (M := M)).2
  have hπ := contMDiff_cotangentProjection_euclidean (n := n) (M := M)
  have hp : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + n))) 𝓘(ℝ, V₀) ∞ p :=
    hπ.comp contMDiff_subtype_val
  let I := 𝓘(ℝ, V₀)
  let IW := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + n)))
  let c := chartAt V₀ (p z₀)
  let t := trivializationAt V₀ (TangentSpace I) (p z₀)
  have hx₀ : p z₀ ∈ c.source := mem_chart_source _ _
  have hc : c ∈ atlas V₀ M := chart_mem_atlas _ _
  have hcm : c ∈ maximalAtlas I ∞ M := subset_maximalAtlas (I := I) hc
  have hnative : ContMDiff IW I₀ ∞ (fun z : W ↦ z.val) :=
    hreverse.comp contMDiff_subtype_val
  have hsource := (contMDiffAt_hom_bundle _).mp (hnative.contMDiffAt (x := z₀))
  have hbase := hp.contMDiffAt (x := z₀)
  have hchart : ContMDiffAt IW I ∞ (fun z : W ↦ c (p z)) z₀ :=
    (contMDiffAt_of_mem_maximalAtlas hcm hx₀).comp z₀ hbase
  have hξ : ContMDiffAt IW 𝓘(ℝ, V₀ →L[ℝ] ℝ) ∞
      (fun z : W ↦ z.val.snd.comp (t.symmL ℝ (p z))) z₀ := by
    have hh := hsource.2
    change ContMDiffAt IW 𝓘(ℝ, V₀ →L[ℝ] ℝ) ∞
      (fun z : W ↦ ((Bundle.Trivial.trivialization M ℝ).continuousLinearMapAt ℝ
        (p z)).comp (z.val.snd.comp (t.symmL ℝ (p z)))) z₀ at hh
    simpa only [Bundle.Trivial.continuousLinearMapAt_trivialization,
      ContinuousLinearMap.id_comp] using hh
  have hd₀ := (contMDiffAt_symm_of_mem_maximalAtlas hcm (c.map_source hx₀)).mfderiv_const
    (m := (∞ : WithTop ℕ∞)) (by simp)
  unfold inTangentCoordinates at hd₀
  simp only [c.left_inv hx₀] at hd₀
  have hd := hd₀.comp z₀ hchart
  have hdual (v : V₀) : ContMDiffAt IW 𝓘(ℝ, ℝ) ∞
      (fun z : W ↦ z.val.snd ((mfderiv I I c.symm (c (p z))) v)) z₀ := by
    apply (hξ.clm_apply (hd.clm_apply (contMDiffAt_const (c := v)))).congr_of_eventuallyEq
    filter_upwards [hbase.continuousAt.preimage_mem_nhds
      (c.open_source.mem_nhds hx₀)] with z hz
    dsimp only [Function.comp_apply, ContinuousLinearMap.inCoordinates, Function.id_def]
    simp only [TangentBundle.symmL_model_space]
    erw [c.left_inv hz]
    change z.val.snd ((mfderiv I I c.symm (c (p z))) v) =
      z.val.snd (t.symmL ℝ (p z) (t.continuousLinearMapAt ℝ (p z)
        ((mfderiv I I c.symm (c (p z))) v)))
    exact congrArg z.val.snd
      (t.symmL_continuousLinearMapAt (R := ℝ) hz
        ((mfderiv I I c.symm (c (p z))) v)).symm
  apply PiLp.contDiff_toLp.contMDiff.contMDiffAt.comp z₀
  apply contMDiffAt_pi_module_iff.mpr
  intro i
  exact hdual (EuclideanSpace.single i 1)


omit hE hF in
private theorem isSmoothBundleMap_radial_cosphere
    (h : SmoothCotangentMetric (n := n) (M := M))
    (a : CosphereSymbolFunction (n := n) (E := E) (F := F) h)
    (ha : IsSmoothCosphereSymbol (r := r) (q := q) h a) :
    let CT := CotangentTotalSpace (n := n) (M := M)
    letI := cotangentEuclideanChartedSpace (n := n) (M := M)
    let W : TopologicalSpace.Opens CT :=
      ⟨cotangentZeroSetᶜ, isClosed_cotangentZeroSet.isOpen_compl⟩
    let p : C(W, M) := (cotangentProjection (n := n) (M := M)).comp
      ⟨Subtype.val, continuous_subtype_val⟩
    let radial (z : W) : E (p z) →ₗ[ℂ] F (p z) :=
      (a (h.radial ⟨z.val, z.property⟩)).toLinearMap
    IsSmoothBundleMap (n := n + n) (r := r) (q := q) (M := W)
      (E := (p : W → M) *ᵖ E) (F := (p : W → M) *ᵖ F) radial := by
  let := cotangentEuclideanChartedSpace (n := n) (M := M)
  let := cotangentEuclidean_isManifold (n := n) (M := M)
  intro CT W p radial
  let V₀ := EuclideanSpace ℝ (Fin n)
  have hπ := contMDiff_cotangentProjection_euclidean (n := n) (M := M)
  have hp : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + n))) 𝓘(ℝ, V₀) ∞ p :=
    hπ.comp contMDiff_subtype_val
  rintro _ ⟨e₀, he, rfl⟩ _ ⟨f₀, hf, rfl⟩ j z₀ hz₀
  change p z₀ ∈ e₀.baseSet ∩ f₀.baseSet at hz₀
  let := he
  let := hf
  let I := 𝓘(ℝ, V₀)
  let IW := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + n)))
  let c := chartAt V₀ (p z₀)
  have hc : c ∈ atlas V₀ M := chart_mem_atlas _ _
  have hx₀ : p z₀ ∈ c.source := mem_chart_source _ _
  have hcm : c ∈ maximalAtlas I ∞ M := subset_maximalAtlas (I := I) hc
  have hbase := hp.contMDiffAt (x := z₀)
  have hchart : ContMDiffAt IW I ∞ (fun z : W ↦ c (p z)) z₀ :=
    (contMDiffAt_of_mem_maximalAtlas hcm hx₀).comp z₀ hbase
  have hcoord : ContMDiffAt IW I ∞
      (fun z : W ↦ covectorInChart c (p z) z.val.snd) z₀ :=
    contMDiffAt_covectorInChart_nonzero z₀
  have hnz : covectorInChart c (p z₀) z₀.val.snd ≠ 0 := by
    intro hzero
    have hi := covectorFromChart_covectorInChart c hc (p z₀) hx₀ z₀.val.snd
    rw [hzero] at hi
    have hz : covectorFromChart c (p z₀) 0 = 0 := by
      ext v
      exact congrFun (congrArg DFunLike.coe (map_zero (innerSL ℝ :
        V₀ →L[ℝ] V₀ →L[ℝ] ℝ))) ((mfderiv I I c (p z₀)) v)
    exact z₀.property (hi.symm.trans hz)
  have hdomain : (c (p z₀), covectorInChart c (p z₀) z₀.val.snd) ∈
      symbolChartDomain E F c e₀ f₀ ×ˢ {ξ | ξ ≠ 0} := by
    refine ⟨⟨⟨c.map_source hx₀, ?_⟩, ?_⟩, hnz⟩
    · simpa only [Set.mem_preimage, c.left_inv hx₀] using hz₀.1
    · simpa only [Set.mem_preimage, c.left_inv hx₀] using hz₀.2
  have hvalue := ((ha c hc e₀ f₀).contDiffAt
    (((isOpen_symbolChartDomain E F c e₀ f₀).prod isOpen_ne).mem_nhds hdomain)).contMDiffAt
      |>.comp z₀ (hchart.prodMk_space hcoord)
  have happly : ContDiff ℝ ∞ (fun z :
      (EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin q)) ×
        EuclideanSpace ℂ (Fin r) ↦ z.1 z.2) :=
    (isBoundedBilinearMap_apply (𝕜 := ℂ)).contDiff.restrict_scalars ℝ
  apply ((happly.comp_contMDiffAt (hvalue.prodMk_space
    (contMDiffAt_const (c := EuclideanSpace.single j (1 : ℂ))))).congr_of_eventuallyEq
      ?_).contMDiffWithinAt
  filter_upwards [hbase.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hx₀),
    hbase.continuousAt.preimage_mem_nhds
      ((e₀.open_baseSet.inter f₀.open_baseSet).mem_nhds hz₀)] with z hcz hframes
  change (f₀ ⟨p z, radial z
    ((e₀.pullback p).symmL ℂ z (EuclideanSpace.single j 1))⟩).2 =
      globalSymbolInChart E F (cosphereExtension h 0 a) c e₀ f₀ (c (p z))
        (covectorInChart c (p z) z.val.snd) (EuclideanSpace.single j 1)
  rw [globalSymbolInChart_covectorInChart E F _ c hc e₀ f₀ (p z) hcz]
  simp only [ContinuousLinearMap.comp_apply]
  let v := EuclideanSpace.single j (1 : ℂ)
  have hframe : (e₀.pullback p).symmL ℂ z v = e₀.symmL ℂ (p z) v := by
    let w : E (p z) := (e₀.pullback p).symmL ℂ z v
    have hw := (e₀.pullback p).continuousLinearMapAt_symmL (R := ℂ) hframes.1 v
    have hleft : e₀.continuousLinearMapAt ℂ (p z) w = v :=
      (e₀.continuousLinearMapAt_apply_of_mem ℂ hframes.1 w).trans
        (((e₀.pullback p).continuousLinearMapAt_apply_of_mem ℂ hframes.1 w).symm.trans hw)
    exact (e₀.symmL_continuousLinearMapAt (R := ℂ) hframes.1 w).symm.trans
      (congrArg (e₀.symmL ℂ (p z)) hleft)
  have hvalue' := cosphereExtension_zero_degree h a ⟨z.val, z.property⟩
    (e₀.symmL ℂ (p z) v)
  have hradial : radial z ((e₀.pullback p).symmL ℂ z v) =
      cosphereExtension h 0 a (p z) z.val.snd (e₀.symmL ℂ (p z) v) :=
    (congrArg (radial z) hframe).trans hvalue'.symm
  refine (congrArg (fun u : F (p z) ↦ (f₀ ⟨p z, u⟩).2) hradial).trans ?_
  exact (f₀.continuousLinearMapAt_apply_of_mem ℂ hframes.2 _).symm

include hG hGC hM hT hE hF hσE hσF

attribute [local instance] t2Space_cotangent

-- Native model transport, both Hom-frame bridges and the same average elaborate together.
omit hGT in
/-- Continuous Haar projection onto equivariant cosphere sections preserves smooth sections. -/
theorem exists_continuous_equivariant_cosphere_projection
    (h : SmoothCotangentMetric (n := n) (M := M))
    (hInv : ∀ (g : G) (x : M) (ξ : CotangentFiber (n := n) x),
      h.length (g • x)
          (cotangentDiffeomorphMap
            (Diffeomorph.smul (M := M) IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ g)
            ⟨x, ξ⟩).snd = h.length x ξ)
    : ∃ A : ContinuousCosphereSymbol (r := r) (q := q) (E := E) (F := F) h →
        ContinuousCosphereSymbol (r := r) (q := q) (E := E) (F := F) h,
      @Continuous _ _ (continuousCosphereSymbolTopology h) (continuousCosphereSymbolTopology h) A ∧
      (∀ a, ∀ (g : G) (x : M) (ξ : CotangentFiber (n := n) x), ξ ≠ 0 →
        equivariantGlobalSymbolLinearMap IG σE σF g
          (cosphereExtension h 0 (A a).val) x ξ = cosphereExtension h 0 (A a).val x ξ) ∧
      (∀ a, (∀ (g : G) (x : M) (ξ : CotangentFiber (n := n) x), ξ ≠ 0 →
        equivariantGlobalSymbolLinearMap IG σE σF g (cosphereExtension h 0 a.val) x ξ =
          cosphereExtension h 0 a.val x ξ) → A a = a) ∧
      (∀ a, IsSmoothCosphereSymbol (r := r) (q := q) h a.val →
        IsSmoothCosphereSymbol (r := r) (q := q) h (A a).val) := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin r)) E
  let := modelTopology (EuclideanSpace ℂ (Fin q)) F
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
  let := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
  let : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
    ContMDiffSMul.continuousSMul (I := IG)
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
  let CT := CotangentTotalSpace (n := n) (M := M)
  let := cotangentEuclideanChartedSpace (n := n) (M := M)
  let := cotangentEuclidean_isManifold (n := n) (M := M)
  have hπ := contMDiff_cotangentProjection_euclidean (n := n) (M := M)
  let := contMDiffSMul_cotangentEuclidean (n := n) (G := G) (M := M) IG
  let W : TopologicalSpace.Opens CT :=
    ⟨cotangentZeroSetᶜ, isClosed_cotangentZeroSet.isOpen_compl⟩
  have hne (g : G) (z : W) : (g • z.val).snd ≠ 0 := by
    intro hz
    have hn : 0 < h.length z.val.proj z.val.snd := h.length_pos _ _ z.property
    exact hn.ne' ((hInv g z.val.proj z.val.snd).symm.trans
      ((h.length_eq_zero_iff _ _).mpr hz))
  let : MulAction G W :=
    { smul g z := ⟨g • z.val, hne g z⟩
      one_smul z := Subtype.ext (one_smul G z.val)
      mul_smul g k z := Subtype.ext (mul_smul g k z.val) }
  let : ContinuousSMul G W :=
    ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  let : ContMDiffSMul IG 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + n))) ∞ G W :=
    ⟨(ContMDiff.subtypeVal_comp_iff W (fun p : G × W ↦ p.1 • p.2)).mp
      (contMDiff_fst.smul (contMDiff_subtype_val.comp contMDiff_snd))⟩
  let p : C(W, M) := (cotangentProjection (n := n) (M := M)).comp
    ⟨Subtype.val, continuous_subtype_val⟩
  have hp : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + n)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ p := hπ.comp contMDiff_subtype_val
  let E' := (p : W → M) *ᵖ E
  let F' := (p : W → M) *ᵖ F
  let : IsSmoothComplexBundle (n := n + n) (r := r) E' :=
    isSmoothComplexBundle_pullback E p hp
  let : IsSmoothComplexBundle (n := n + n) (r := q) F' :=
    isSmoothComplexBundle_pullback F p hp
  let tE' : TopologicalSpace (TotalSpace Unit E') :=
    @Pullback.TotalSpace.topologicalSpace M Unit E W (p : W → M) _
      (modelTopology (EuclideanSpace ℂ (Fin r)) E)
  have hEtop : modelTopology (EuclideanSpace ℂ (Fin r)) E' = tE' := by
    exact modelTopology_pullback_eq _ _
  let : TopologicalSpace (TotalSpace Unit E') := modelTopology (EuclideanSpace ℂ (Fin r)) E'
  let : TopologicalSpace (TotalSpace Unit F') := modelTopology (EuclideanSpace ℂ (Fin q)) F'
  let ρE := σE.modelPullback p (fun _ _ ↦ rfl)
  let ρF := σF.modelPullback p (fun _ _ ↦ rfl)
  have hρE := σE.modelPullback_isSmooth IG hσE p (fun _ _ ↦ rfl) hp
  have hρF := σF.modelPullback_isSmooth IG hσF p (fun _ _ ↦ rfl) hp
  let C := ContinuousCosphereSymbol (r := r) (q := q) (E := E) (F := F) h
  let : TopologicalSpace C := continuousCosphereSymbolTopology h
  have hradial : Continuous (fun z : W ↦ h.radial
      (⟨z.val, z.property⟩ : PuncturedCotangentBundle (n := n) (M := M))) :=
    h.continuous_radial
  have hprojE : Continuous (fun z : TotalSpace Unit E' ↦ z.proj) :=
    continuous_model_proj (EuclideanSpace ℂ (Fin r)) E'
  have hliftE : Continuous (fun z : TotalSpace Unit E' ↦
      (⟨p z.proj, z.snd⟩ : TotalSpace Unit E)) := by
    change @Continuous _ _ (modelTopology (EuclideanSpace ℂ (Fin r)) E') _ _
    rw [hEtop]
    exact Pullback.continuous_lift Unit E p
  have joint := (continuous_cosphere_iff h (id : C → C)).mp continuous_id
  have hInput : Continuous (fun z : C × TotalSpace Unit E' ↦
      (⟨p z.2.proj, z.1.val (h.radial ⟨z.2.proj.val, z.2.proj.property⟩) z.2.snd⟩ :
        TotalSpace Unit F)) := by
    apply (continuous_modelTotal_iff (EuclideanSpace ℂ (Fin q)) F _).mpr
    exact (Continuous.comp joint (continuous_fst.prodMk
      (hradial.comp (hprojE.comp continuous_snd)))).clm_bundle_apply
        ((continuous_unitTotalEquiv (EuclideanSpace ℂ (Fin r)) E).comp
          (hliftE.comp continuous_snd))
  have hL : Continuous (fun z : C × TotalSpace Unit E' ↦
      (⟨z.2.proj, z.1.val (h.radial ⟨z.2.proj.val, z.2.proj.property⟩) z.2.snd⟩ :
        TotalSpace Unit F')) :=
    continuous_model_pullback_map (V := EuclideanSpace ℂ (Fin q)) p _
      (hprojE.comp continuous_snd) hInput
  let L (a : C) : Hom E' F' :=
    { linearMap z := (a.val (h.radial ⟨z.val, z.property⟩)).toLinearMap
      continuous_total := hL.comp (continuous_const.prodMk continuous_id) }
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let B (a : C) : Hom E' F' := (L a).equivariantAverage ρE ρF
  have hB : Continuous (fun z : C × TotalSpace Unit E' ↦ (B z.1).totalMap z.2) :=
    Hom.continuous_equivariantAverage_family ρE ρF L hL
  let : ∀ x, FiniteDimensional ℂ (E x) := fun x ↦
    VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin r)) E x
  let : ∀ x, FiniteDimensional ℂ (F x) := fun x ↦
    VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin q)) F x
  let b₀ (a : C) : GlobalSymbolFunction (n := n) E F := fun x ξ ↦
    if hξ : ξ ≠ 0 then
      LinearMap.toContinuousLinearMap
        (show E x →ₗ[ℂ] F x from (B a).linearMap ⟨⟨x, ξ⟩, hξ⟩)
    else 0
  have hb₀ (a : C) (x : M) (ξ : CotangentFiber (n := n) x) (hξ : ξ ≠ 0)
      (v : E x) : b₀ a x ξ v = (B a).linearMap ⟨⟨x, ξ⟩, hξ⟩ v := by
    simp only [b₀, dite_eq_left hξ]
    rfl
  have hsymbol : IsContinuousOffZeroSymbolFamily (r := r) (q := q) b₀ :=
    continuous_pulled_homFamily p (fun a y ↦ b₀ a y.val.proj y.val.snd) B
      (fun a y v ↦ hb₀ a y.val.proj y.val.snd y.property v) hB
  let A (a : C) : C :=
    ⟨cosphereRestriction h (b₀ a), (hsymbol.slice a).cosphereRestriction h⟩
  have hA : Continuous A := (continuous_cosphere_iff h A).mpr
    (Continuous.comp hsymbol (continuous_fst.prodMk
      (h.continuous_cosphereInclusion.comp continuous_snd)))
  have heqv (a : C) : ∀ (g : G) (x : M) (ξ : CotangentFiber (n := n) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap IG σE σF g (b₀ a) x ξ = b₀ a x ξ := by
    apply (equivariantGlobalSymbolLinearMap_eq_iff IG σE σF (b₀ a)).mpr
    intro g x ξ hξ v
    let z : W := ⟨⟨x, ξ⟩, hξ⟩
    let gz : W := g • z
    have he := (L a).isEquivariant_equivariantAverage ρE ρF g z v
    have hleft := hb₀ a gz.val.proj gz.val.snd gz.property (σE.linearMap g x v)
    have hright := congrArg (σF.linearMap g x) (hb₀ a x ξ hξ v)
    exact hleft.trans (he.trans hright.symm)
  refine ⟨A, hA, ?_, ?_, ?_⟩
  · intro a
    exact equivariant_cosphereExtension_restriction IG σE σF h hInv 0 (b₀ a) (heqv a)
  · intro a ha
    have hc := (equivariantGlobalSymbolLinearMap_eq_iff IG σE σF
      (cosphereExtension h 0 a.val)).mp ha
    have hLa : (L a).IsEquivariant ρE ρF := by
      intro g z v
      change a.val (h.radial ⟨g • z.val, hne g z⟩) (σE.linearMap g (p z) v) =
        σF.linearMap g (p z) (a.val (h.radial ⟨z.val, z.property⟩) v)
      have hh := hc g z.val.proj z.val.snd z.property v
      have hleft := cosphereExtension_zero_degree h a.val ⟨g • z.val, hne g z⟩
        (σE.linearMap g (p z) v)
      have hright := congrArg (σF.linearMap g (p z))
        (cosphereExtension_zero_degree h a.val ⟨z.val, z.property⟩ v)
      exact hleft.symm.trans (hh.trans hright)
    have hBa : B a = L a :=
      (L a).equivariantAverage_eq_of_isEquivariant ρE ρF hLa
    apply Subtype.ext
    funext z
    apply ContinuousLinearMap.ext
    intro v
    change b₀ a z.val.proj z.val.snd v = a.val z v
    rw [hb₀ _ _ _ (h.cosphere_ne_zero z), hBa]
    change a.val (h.radial (h.cosphereInclusion z)) v = a.val z v
    have he := congrArg (cosphereSymbolTotal (r := r) (q := q) h a.val)
      (h.radial_cosphereInclusion z)
    exact DFunLike.congr_fun (TotalSpace.mk_injective z.val.proj he) v
  · intro a ha
    have hLsm : IsSmoothBundleMap (n := n + n) (r := r) (q := q) (L a).linearMap :=
      isSmoothBundleMap_radial_cosphere h a.val ha
    have hBsm : IsSmoothBundleMap (n := n + n) (r := r) (q := q) (B a).linearMap :=
      (L a).isSmoothBundleMap_equivariantAverage ρE ρF IG hρE hρF hLsm
    let projection : C(CT, M) := cotangentProjection (n := n) (M := M)
    let incl : C(W, CT) := ⟨Subtype.val, continuous_subtype_val⟩
    have hb₀smooth : IsSmoothOffZeroGlobalSymbol (n := n) (r := r) (q := q) E F (b₀ a) :=
      isSmoothOffZeroGlobalSymbol_of_boundary_values (b₀ a) (B a).linearMap
        (isSmoothBundleMap_iterated_pullback projection incl (B a).linearMap hBsm) (hb₀ a)
    exact isSmoothCosphereSymbol_restriction h (b₀ a) hb₀smooth

end AtiyahSinger
