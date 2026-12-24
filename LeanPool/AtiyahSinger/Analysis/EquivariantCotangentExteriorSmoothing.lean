/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.CosphereRegularity
public import LeanPool.AtiyahSinger.Analysis.EllipticSymbolTriple
public import LeanPool.AtiyahSinger.Analysis.OpenOperatorCoordinates
public import LeanPool.AtiyahSinger.Geometry.CotangentSupport
public import LeanPool.AtiyahSinger.Geometry.ManifoldModelChange
public import LeanPool.AtiyahSinger.Geometry.EquivariantBoundarySmoothing
public import LeanPool.AtiyahSinger.Geometry.SmoothEquivariantPullback
public import LeanPool.AtiyahSinger.Geometry.EquivariantCotangentAction
public import LeanPool.AtiyahSinger.Geometry.SmoothBundleMapPullback
public import LeanPool.AtiyahSinger.Topology.RealBundleSupport

/-!
# Smooth exterior zero-fiber data on the original cotangent bundles

Public module ID: M0497.

Smooth an equivariant boundary while keeping its original compact control.
Evaluation at exterior zero covectors then gives a smooth base isomorphism.
The same controlled cylinder retains the source support class when restricted
through a common open image. This module is the native-cotangent implementation
bridge from equivariant boundary smoothing to relative analytic excision.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.ComplexBundle

open Bundle IsManifold TopologicalSpace
open scoped Manifold ContDiff Topology


private theorem continuous_pullback_boundary_on_section
    {X Y Z U : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace U] {E F : X → Type*}
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    (p : C(Y, X)) (j : C(Z, Y)) (i : C(U, Z))
    (b : ∀ z, E (p (j z)) → F (p (j z)))
    (hb : Continuous (fun w : TotalSpace Unit ((j : Z → Y) *ᵖ ((p : Y → X) *ᵖ E)) ↦
      (⟨w.proj, b w.proj w.snd⟩ : TotalSpace Unit ((j : Z → Y) *ᵖ ((p : Y → X) *ᵖ F))))) :
    let q := p.comp (j.comp i)
    Continuous (fun w : TotalSpace Unit ((q : U → X) *ᵖ E) ↦
      (⟨w.proj, b (i w.proj) w.snd⟩ : TotalSpace Unit ((q : U → X) *ᵖ F))) := by
  let q := p.comp (j.comp i)
  let PE := (p : Y → X) *ᵖ E
  let PF := (p : Y → X) *ᵖ F
  have hin : Continuous (fun w : TotalSpace Unit ((q : U → X) *ᵖ E) ↦
      (⟨i w.proj, w.snd⟩ : TotalSpace Unit ((j : Z → Y) *ᵖ PE))) := by
    apply (inducing_pullbackTotalSpaceEmbedding Unit PE j).continuous_iff.mpr
    refine (i.continuous.comp (Pullback.continuous_proj Unit E q)).prodMk ?_
    apply (inducing_pullbackTotalSpaceEmbedding Unit E p).continuous_iff.mpr
    exact ((j.continuous.comp i.continuous).comp (Pullback.continuous_proj Unit E q)).prodMk
      (Pullback.continuous_lift Unit E q)
  apply (inducing_pullbackTotalSpaceEmbedding Unit F q).continuous_iff.mpr
  exact (Pullback.continuous_proj Unit E q).prodMk ((Pullback.continuous_lift Unit F p).comp
    ((Pullback.continuous_lift Unit PF j).comp (hb.comp hin)))


private theorem isSmoothBundleMap_pullback_of_composition {m k r q : ℕ}
    {X Y Z U : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace U]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) Z] [ChartedSpace (EuclideanSpace ℝ (Fin k)) U]
    {E F : X → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
    [∀ x, NormedAddCommGroup (F x)] [∀ x, NormedSpace ℂ (F x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
    [FiberBundle (EuclideanSpace ℂ (Fin r)) E] [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin q)) F)]
    [FiberBundle (EuclideanSpace ℂ (Fin q)) F]
    (p : C(Y, X)) (iC : C(Z, Y)) (zK : C(U, Z))
    (hzK : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ zK)
    (β : ∀ x, E (p (iC x)) →ₗ[ℂ] F (p (iC x)))
    (hβsmooth : IsSmoothBundleMap (n := m) (r := r) (q := q)
      (E := (iC : Z → Y) *ᵖ ((p : Y → X) *ᵖ E)) (F := (iC : Z → Y) *ᵖ ((p : Y → X) *ᵖ F)) β) :
    let iK := (p.comp iC).comp zK
    IsSmoothBundleMap (n := k) (r := r) (q := q) (E := (iK : U → X) *ᵖ E)
      (F := (iK : U → X) *ᵖ F) (fun x ↦ β (zK x)) := by
  let iK := (p.comp iC).comp zK
  change IsSmoothBundleMap (n := k) (r := r) (q := q) (E := (iK : U → X) *ᵖ E)
    (F := (iK : U → X) *ᵖ F) (fun x ↦ β (zK x))
  intro e he' f hf' j
  rcases he'.out with ⟨e₀, he, rfl⟩
  rcases hf'.out with ⟨f₀, hf, rfl⟩
  let := he
  let := hf
  let e' := (e₀.pullback p).pullback iC
  let f' := (f₀.pullback p).pullback iC
  let : MemTrivializationAtlas (e₀.pullback p) := ⟨e₀, inferInstance, rfl⟩
  let : MemTrivializationAtlas (f₀.pullback p) := ⟨f₀, inferInstance, rfl⟩
  let : MemTrivializationAtlas e' := ⟨e₀.pullback p, inferInstance, rfl⟩
  let : MemTrivializationAtlas f' := ⟨f₀.pullback p, inferInstance, rfl⟩
  apply ((hβsmooth e' f' j).comp hzK.contMDiffOn (fun x hx ↦ hx)).congr
  intro x hx
  have hxe : iK x ∈ e₀.baseSet := hx.1
  have he₀ : (e₀.pullback iK).symmL ℂ x (EuclideanSpace.single j 1) =
      e₀.symmL ℂ (iK x) (EuclideanSpace.single j 1) := by
    rw [(e₀.pullback iK).symmL_apply (R := ℂ) (b := x) hxe,
      e₀.symmL_apply (R := ℂ) (b := iK x) hxe,
      (e₀.pullback iK).symm_apply (b := x) hxe]
    rfl
  have he' : e'.symmL ℂ (zK x) (EuclideanSpace.single j 1) =
      e₀.symmL ℂ (iK x) (EuclideanSpace.single j 1) := by
    rw [e'.symmL_apply (R := ℂ) (b := zK x) hxe,
      e₀.symmL_apply (R := ℂ) (b := iK x) hxe,
      ((e₀.pullback p).pullback iC).symm_apply (b := zK x) hxe]
    change (e₀.pullback p).symm (iC (zK x)) (EuclideanSpace.single j 1) = _
    rw [(e₀.pullback p).symm_apply (b := iC (zK x)) hxe]
    rfl
  change (f₀ ⟨iK x, β (zK x)
    ((e₀.pullback iK).symmL ℂ x (EuclideanSpace.single j 1))⟩).2 =
      (f₀ ⟨iK x, β (zK x)
        (e'.symmL ℂ (zK x) (EuclideanSpace.single j 1))⟩).2
  rw [he₀, he']

variable {n r q : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [hM : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [hT : T2Space M] [hSC : SecondCountableTopology M]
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

attribute [local instance] t2Space_cotangent locallyCompactSpace_cotangent
  isFiniteRank_pullback

variable {V HG G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ V HG)
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace HG G]
  [hG : IsManifold IG ∞ G] [hGC : CompactSpace G] [hGT : T2Space G]
  [MulAction G M] [ContinuousSMul G M]
  [hAction : ContMDiffSMul IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G M]
  (σE : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
    EquivariantStructure G E)
  (σF : letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
    EquivariantStructure G F)
  (hσE : σE.IsSmooth (n := n) (r := r) IG)
  (hσF : σF.IsSmooth (n := n) (r := q) IG)

include hM hT hSC hE hF hG hGC hAction hσE hσF

omit hGT in
-- The same boundary and zero-fiber evaluation pass through three native pullback models.
/-- Smooth a cotangent boundary with its exact control and smooth exterior zero-fiber values. -/
theorem CompactSupportTriple.exists_equivariant_smooth_exterior_cotangent_boundary
    (K : Set M) (hK : IsCompact K)
    (a : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      CompactSupportTriple
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ E)
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ F))
    (hControl : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      a.control = cotangentZeroSection '' K)
    (ha : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      letI := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
      letI := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
      letI : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
        ContMDiffSMul.continuousSMul (I := IG)
          (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
      a.IsEquivariant (σE.pullback cotangentProjection (fun _ _ ↦ rfl))
        (σF.pullback cotangentProjection (fun _ _ ↦ rfl))) :
    letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
    letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
    letI := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
    letI := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
    letI : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
      ContMDiffSMul.continuousSMul (I := IG)
        (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
    Nonempty { witness : Σ b : CompactSupportTriple
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ E)
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ F),
      CompactSupportTriple.EquivariantHomotopy
        (σE.pullback cotangentProjection (fun _ _ ↦ rfl))
        (σF.pullback cotangentProjection (fun _ _ ↦ rfl)) a b × RelativeTriple E F Kᶜ //
      let b := witness.1
      let H := witness.2.1
      let τ := witness.2.2
      let W : Opens M := ⟨Kᶜ, hK.isClosed.isOpen_compl⟩
      b.control = a.control ∧ H.control = a.control ∧
      b.IsEquivariant (σE.pullback cotangentProjection (fun _ _ ↦ rfl))
        (σF.pullback cotangentProjection (fun _ _ ↦ rfl)) ∧
      IsSmoothBundleMap (n := n) (r := r) (q := q) (M := W)
        (E := ((ContinuousMap.subtypeVal (W : Set M) : W → M) *ᵖ E))
        (F := ((ContinuousMap.subtypeVal (W : Set M) : W → M) *ᵖ F))
        (fun x ↦ (τ.linearEquiv x).toLinearMap) ∧
      ∀ (x : W) (hz : cotangentZeroSection x.val ∈ b.controlᶜ),
        τ.linearEquiv x = b.boundary.linearEquiv ⟨cotangentZeroSection x.val, hz⟩ } := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin r)) E
  let := modelTopology (EuclideanSpace ℂ (Fin q)) F
  let : IsFiniteRank E := isFiniteRank_model (EuclideanSpace ℂ (Fin r)) E
  let : IsFiniteRank F := isFiniteRank_model (EuclideanSpace ℂ (Fin q)) F
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
  let := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
  let : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
    ContMDiffSMul.continuousSMul (I := IG)
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
  let CT := CotangentTotalSpace (n := n) (M := M)
  let V₀ := EuclideanSpace ℝ (Fin n)
  let W₀ := V₀ × CotangentModel n
  let I₀ := 𝓘(ℝ, V₀).prod 𝓘(ℝ, CotangentModel n)
  let : RealBundle.IsFiniteRank (CotangentModel n)
      (CotangentFiber (n := n) (M := M)) :=
    RealBundle.isFiniteRank_of_vectorBundle _ _
  let : SecondCountableTopology CT :=
    RealBundle.secondCountableTopology_totalSpace
      (CotangentModel n) (CotangentFiber (M := M))
  have hCT : IsManifold I₀ ∞ CT := inferInstance
  let : ChartedSpace W₀ CT := inferInstanceAs (ChartedSpace
    (ModelProd V₀ (CotangentModel n)) CT)
  let : IsManifold 𝓘(ℝ, W₀) ∞ CT := by
    rw [modelWithCornersSelf_prod]
    exact hCT
  let R : CotangentModel n ≃L[ℝ] V₀ :=
    (InnerProductSpace.toDual ℝ V₀).symm.toContinuousLinearEquiv
  let e : W₀ ≃L[ℝ] EuclideanSpace ℝ (Fin (n + n)) :=
    ((ContinuousLinearEquiv.refl ℝ V₀).prodCongr R).trans
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := n)).symm
  let := linearModelChartedSpace e CT
  let := isManifold_linearModelChartedSpace e CT
  let d := linearModelDiffeomorph e CT
  have hπ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + n)))
      𝓘(ℝ, V₀) ∞ (cotangentProjection (n := n) (M := M)) := by
    have hp : ContMDiff I₀ 𝓘(ℝ, V₀) ∞
        (cotangentProjection (n := n) (M := M)) :=
      contMDiff_proj (CotangentFiber (n := n) (M := M))
    have hi : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + n))) I₀ ∞
        (id : CT → CT) := by
      dsimp only [I₀]
      rw [← modelWithCornersSelf_prod]
      exact d.contMDiff_invFun
    exact hp.comp hi
  have hforward : ContMDiff I₀ 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + n))) ∞
      (id : CT → CT) := by
    dsimp only [I₀]
    rw [← modelWithCornersSelf_prod]
    exact d.contMDiff_toFun
  have hreverse : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + n))) I₀ ∞
      (id : CT → CT) := by
    dsimp only [I₀]
    rw [← modelWithCornersSelf_prod]
    exact d.contMDiff_invFun
  let : ContMDiffSMul IG 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + n))) ∞ G CT := by
    constructor
    have hact : ContMDiff (IG.prod I₀) I₀ ∞ (fun z : G × CT ↦ z.1 • z.2) :=
      contMDiff_smul
    exact hforward.comp (hact.comp
      (contMDiff_fst.prodMk (hreverse.comp contMDiff_snd)))
  -- Pull back the original frames and actions through the same smooth projection.
  -- The explicit topology equalities allow boundary smoothing on those exact bundles.
  let p : C(CT, M) := cotangentProjection (n := n) (M := M)
  let E' := (p : CT → M) *ᵖ E
  let F' := (p : CT → M) *ᵖ F
  let hE' : IsSmoothComplexBundle (n := n + n) (r := r) E' :=
    isSmoothComplexBundle_pullback E p hπ
  let hF' : IsSmoothComplexBundle (n := n + n) (r := q) F' :=
    isSmoothComplexBundle_pullback F p hπ
  let tE' : TopologicalSpace (TotalSpace Unit E') :=
    @Pullback.TotalSpace.topologicalSpace M Unit E CT (p : CT → M) _
      (modelTopology (EuclideanSpace ℂ (Fin r)) E)
  let tF' : TopologicalSpace (TotalSpace Unit F') :=
    @Pullback.TotalSpace.topologicalSpace M Unit F CT (p : CT → M) _
      (modelTopology (EuclideanSpace ℂ (Fin q)) F)
  have hEtop : modelTopology (EuclideanSpace ℂ (Fin r)) E' = tE' := by
    exact modelTopology_pullback_eq _ _
  have hFtop : modelTopology (EuclideanSpace ℂ (Fin q)) F' = tF' := by
    exact modelTopology_pullback_eq _ _
  let PE := IsSmoothActionLinearMap (G := G) (n := n + n) (r := r) (E := E') IG
  let PF := IsSmoothActionLinearMap (G := G) (n := n + n) (r := q) (E := F') IG
  let ρE := σE.pullback p (fun _ _ ↦ rfl)
  let ρF := σF.pullback p (fun _ _ ↦ rfl)
  have hρE : PE ρE.linearMap :=
    σE.modelPullback_isSmooth IG hσE p (fun _ _ ↦ rfl) hπ
  have hρF : PF ρF.linearMap :=
    σF.modelPullback_isSmooth IG hσF p (fun _ _ ↦ rfl) hπ
  have hSmoothing :=
    CompactSupportTriple.exists_equivariant_smooth_boundary_homotopy_of_topology_eq
      (n := n + n) (r := r) (q := q) (E := E') (F := F') (hE := hE') (hF := hF') IG
      tE' tF' hEtop hFtop ρE ρF hρE hρF a ha
  let β := hSmoothing.choose
  have hβsmooth := hSmoothing.choose_spec.1
  have hβeq := hSmoothing.choose_spec.2.1
  let Hβ := hSmoothing.choose_spec.2.2.choose
  have hHβ := hSmoothing.choose_spec.2.2.choose_spec
  let b : CompactSupportTriple E' F' := ⟨a.control, a.isCompact_control, β⟩
  let WK : Opens M := ⟨Kᶜ, hK.isClosed.isOpen_compl⟩
  let WC : Opens CT := ⟨a.controlᶜ, a.isCompact_control.isClosed.isOpen_compl⟩
  let iK : C(WK, M) := ContinuousMap.subtypeVal (WK : Set M)
  let iC : C(WC, CT) := ContinuousMap.subtypeVal (WC : Set CT)
  have hproj (z : CT) (hz : z ∈ a.control) : z.proj ∈ K := by
    rw [hControl] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact hx
  let zK : C(WK, WC) :=
    ⟨fun x ↦ ⟨cotangentZeroSection x.val, fun hz ↦ x.property (hproj _ hz)⟩,
      (continuous_cotangentZeroSection.comp continuous_subtype_val).subtype_mk _⟩
  let τ : RelativeTriple E F Kᶜ := {
    linearEquiv x := β.linearEquiv (zK x)
    continuous_total := continuous_pullback_boundary_on_section p iC zK
      (fun x ↦ β.linearEquiv x) β.continuous_total
    continuous_symm := continuous_pullback_boundary_on_section p iC zK
      (fun x ↦ (β.linearEquiv x).symm) β.continuous_symm }
  refine ⟨⟨⟨b, Hβ, τ⟩, rfl, hHβ, hβeq, ?_, fun _ _ ↦ rfl⟩⟩
  -- Pull the smooth boundary back through the actual exterior zero section.
  have hzK : ContMDiff 𝓘(ℝ, V₀) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + n))) ∞ zK := by
    apply (ContMDiff.subtypeVal_comp_iff WC zK).mp
    exact hforward.comp ((contMDiff_zeroSection ℝ
      (CotangentFiber (n := n) (M := M))).comp contMDiff_subtype_val)
  exact isSmoothBundleMap_pullback_of_composition p iC zK hzK
    (fun x ↦ (β.linearEquiv x).toLinearMap) hβsmooth

end AtiyahSinger.ComplexBundle
