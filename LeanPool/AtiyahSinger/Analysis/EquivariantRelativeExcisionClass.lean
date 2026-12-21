/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.EquivariantRelativeSymbolKClass
public import LeanPool.AtiyahSinger.Geometry.DiffeomorphBundlePullback
public import LeanPool.AtiyahSinger.Geometry.OpenCotangent
public import LeanPool.AtiyahSinger.Geometry.OpenEmbeddingBundleIso
public import LeanPool.AtiyahSinger.Geometry.SmoothEquivariantPullback
public import LeanPool.AtiyahSinger.Topology.EquivariantControlledOpenClass
public import LeanPool.AtiyahSinger.Topology.EquivariantPullbackTransport
public import LeanPool.AtiyahSinger.Geometry.EquivariantCotangentActionContinuity

/-!
# The original common-open class of transported relative symbols

Public module ID: M0562.

The actual smooth fiber comparisons are lifted through the two native cotangent
maps. Their moving-fiber squares retain the given actions, and the full boundary
square identifies the target class with extension of the same source restriction.
The specified zero-section controls are used, including exterior zero covectors.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle TopologicalSpace Topology
open scoped Manifold ContDiff


variable {VG G : Type*} [NormedAddCommGroup VG] [NormedSpace ℝ VG]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace VG G]
  [LieGroup 𝓘(ℝ, VG) ∞ G] [CompactSpace G] [T2Space G]
  {n : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ N]
  [T2Space M] [T2Space N]
  [MulAction G M] [ContinuousSMul G M]
  [ContMDiffSMul 𝓘(ℝ, VG) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G M]
  [MulAction G N] [ContinuousSMul G N]
  [ContMDiffSMul 𝓘(ℝ, VG) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G N]

attribute [local instance] isFiniteRank_pullback t2Space_cotangent
  locallyCompactSpace_cotangent

omit [T2Space M] [T2Space N] in
private theorem exists_cotangentOpen_liftIso
    (U : Opens M) (V : Opens N)
    (e : U ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)), 𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ V)
    (D : SmoothFiniteComplexBundle (n := n) M)
    (D' : SmoothFiniteComplexBundle (n := n) N)
    (δ : ∀ x : U, D.Fiber x.val ≃ₗ[ℂ] D'.Fiber (e x).val)
    (hδ : IsSmoothBundleMap (M := U) (n := n) (r := D.rank) (q := D'.rank)
      (E := ((ContinuousMap.subtypeVal (U : Set M) : U → M) *ᵖ D.Fiber))
      (F := ((⟨e, e.continuous⟩ : C(U, V)) : U → V) *ᵖ
        ((ContinuousMap.subtypeVal (V : Set N) : V → N) *ᵖ D'.Fiber))
      (fun x ↦ (δ x).toLinearMap)) :
    let X := CotangentTotalSpace (n := n) (M := U)
    let Y := CotangentTotalSpace (n := n) (M := M)
    let Z := CotangentTotalSpace (n := n) (M := N)
    let pM : C(Y, M) := cotangentProjection
    let pN : C(Z, N) := cotangentProjection
    let f : C(X, Y) :=
      ⟨cotangentOpenInclusion U, (isOpenEmbedding_cotangentOpenInclusion U).continuous⟩
    let g : C(X, Z) := ⟨fun z ↦ cotangentOpenInclusion V (cotangentDiffeomorph e z),
      (isOpenEmbedding_cotangentOpenInclusion V).continuous.comp
        (cotangentDiffeomorph e).continuous⟩
    let := modelTopology (EuclideanSpace ℂ (Fin D.rank)) D.Fiber
    let := modelTopology (EuclideanSpace ℂ (Fin D'.rank)) D'.Fiber
    ∃ A : Iso ((f : X → Y) *ᵖ ((pM : Y → M) *ᵖ D.Fiber))
        ((g : X → Z) *ᵖ ((pN : Z → N) *ᵖ D'.Fiber)),
      ∀ (z : X) (v : D.Fiber z.proj.val), A.linearEquiv z v = δ z.proj v := by
  intro X Y Z pM pN f g _ _
  let pU : C(X, U) := cotangentProjection
  let i : C(U, M) := ContinuousMap.subtypeVal (U : Set M)
  let j : C(U, N) := (ContinuousMap.subtypeVal (V : Set N)).comp ⟨e, e.continuous⟩
  let DU := D.pullback i contMDiff_subtype_val
  have h := IsSmoothBundleMap.exists_iso_openEmbedding DU D' V ⟨e, e.continuous⟩ δ hδ
  let tP : TopologicalSpace (TotalSpace Unit ((i : U → M) *ᵖ D.Fiber)) :=
    @Pullback.TotalSpace.topologicalSpace M Unit D.Fiber U i _
      (modelTopology (EuclideanSpace ℂ (Fin D.rank)) D.Fiber)
  have htop : modelTopology (EuclideanSpace ℂ (Fin D.rank)) ((i : U → M) *ᵖ D.Fiber) =
      tP := by
    exact modelTopology_pullback_eq _ _
  change letI := modelTopology (EuclideanSpace ℂ (Fin D.rank)) ((i : U → M) *ᵖ D.Fiber);
    ∃ B : Iso ((i : U → M) *ᵖ D.Fiber) ((j : U → N) *ᵖ D'.Fiber),
      ∀ x v, B.linearEquiv x v = δ x v at h
  rw [htop] at h
  obtain ⟨B, hB⟩ := h
  let R := (pullbackCompIso (E := D.Fiber) pM f).trans
    (pullbackCompIso (E := D.Fiber) i pU).symm
  let S := (pullbackCompIso (E := D'.Fiber) j pU).trans
    (pullbackCompIso (E := D'.Fiber) pN g).symm
  refine ⟨R.trans ((B.pullback pU).trans S), ?_⟩
  intro z v
  have hR : R.linearEquiv z v = v := by
    apply ((pullbackCompIso (E := D.Fiber) i pU).linearEquiv z).injective
    change (pullbackCompIso (E := D.Fiber) i pU).linearEquiv z
      (((pullbackCompIso (E := D.Fiber) i pU).linearEquiv z).symm
        ((pullbackCompIso (E := D.Fiber) pM f).linearEquiv z v)) = _
    exact (((pullbackCompIso (E := D.Fiber) i pU).linearEquiv z).apply_symm_apply _).trans
      ((pullbackCompIso_apply (E := D.Fiber) pM f z v).trans
        (pullbackCompIso_apply (E := D.Fiber) i pU z v).symm)
  have hS (w : D'.Fiber (e z.proj).val) : S.linearEquiv z w = w := by
    apply ((pullbackCompIso (E := D'.Fiber) pN g).linearEquiv z).injective
    change (pullbackCompIso (E := D'.Fiber) pN g).linearEquiv z
      (((pullbackCompIso (E := D'.Fiber) pN g).linearEquiv z).symm
        ((pullbackCompIso (E := D'.Fiber) j pU).linearEquiv z w)) = _
    exact (((pullbackCompIso (E := D'.Fiber) pN g).linearEquiv z).apply_symm_apply _).trans
      ((pullbackCompIso_apply (E := D'.Fiber) j pU z w).trans
        (pullbackCompIso_apply (E := D'.Fiber) pN g z w).symm)
  change S.linearEquiv z (B.linearEquiv z.proj (R.linearEquiv z v)) = _
  exact (congrArg (fun v ↦ S.linearEquiv z (B.linearEquiv z.proj v)) hR).trans
    ((hS (B.linearEquiv z.proj v)).trans (hB z.proj v))

omit [T2Space M] [T2Space N] [CompactSpace G] [T2Space G] in
private theorem cotangentOpen_liftIso_isEquivariant
    (U : Opens M) (V : Opens N)
    [MulAction G U] [ContinuousSMul G U]
    [ContMDiffSMul 𝓘(ℝ, VG) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G U]
    (hU : ∀ (g : G) (x : U), ((g • x : U) : M) = g • x.val)
    (e : U ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)), 𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ V)
    (D : SmoothFiniteComplexBundle (n := n) M)
    (D' : SmoothFiniteComplexBundle (n := n) N)
    (σ : letI := modelTopology (EuclideanSpace ℂ (Fin D.rank)) D.Fiber
      EquivariantStructure G D.Fiber)
    (τ : letI := modelTopology (EuclideanSpace ℂ (Fin D'.rank)) D'.Fiber
      EquivariantStructure G D'.Fiber)
    (δ : ∀ x : U, D.Fiber x.val ≃ₗ[ℂ] D'.Fiber (e x).val)
    (hδg : letI := modelTopology (EuclideanSpace ℂ (Fin D.rank)) D.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin D'.rank)) D'.Fiber
      ∀ (a : G) (x : U) (v : D.Fiber x.val),
        (⟨(e (a • x)).val, δ (a • x)
          (cast (congrArg D.Fiber (hU a x).symm) (σ.linearMap a x.val v))⟩ :
            TotalSpace Unit D'.Fiber) =
          ⟨a • (e x).val, τ.linearMap a (e x).val (δ x v)⟩) :
    let X := CotangentTotalSpace (n := n) (M := U)
    let Y := CotangentTotalSpace (n := n) (M := M)
    let Z := CotangentTotalSpace (n := n) (M := N)
    let := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    let := continuousSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    let := smoothCotangentMulAction (n := n) (G := G) (M := N) 𝓘(ℝ, VG)
    let := continuousSMul_smoothCotangent (n := n) (G := G) (M := N) 𝓘(ℝ, VG)
    let := smoothCotangentMulAction (n := n) (G := G) (M := U) 𝓘(ℝ, VG)
    let := continuousSMul_smoothCotangent (n := n) (G := G) (M := U) 𝓘(ℝ, VG)
    let pM : C(Y, M) := cotangentProjection
    let pN : C(Z, N) := cotangentProjection
    let f : C(X, Y) :=
      ⟨cotangentOpenInclusion U, (isOpenEmbedding_cotangentOpenInclusion U).continuous⟩
    let g : C(X, Z) := ⟨fun z ↦ cotangentOpenInclusion V (cotangentDiffeomorph e z),
      (isOpenEmbedding_cotangentOpenInclusion V).continuous.comp
        (cotangentDiffeomorph e).continuous⟩
    let := modelTopology (EuclideanSpace ℂ (Fin D.rank)) D.Fiber
    let := modelTopology (EuclideanSpace ℂ (Fin D'.rank)) D'.Fiber
    ∀ (hfg : ∀ (a : G) (z : X), f (a • z) = a • f z)
      (hgg : ∀ (a : G) (z : X), g (a • z) = a • g z)
      (C : Iso ((f : X → Y) *ᵖ ((pM : Y → M) *ᵖ D.Fiber))
        ((g : X → Z) *ᵖ ((pN : Z → N) *ᵖ D'.Fiber)))
      (_hC : ∀ (z : X) (v : D.Fiber z.proj.val), C.linearEquiv z v = δ z.proj v),
      C.IsEquivariant ((σ.pullback pM (fun _ _ ↦ rfl)).pullback f hfg)
        ((τ.pullback pN (fun _ _ ↦ rfl)).pullback g hgg) := by
  intro X Y Z _ _ _ _ _ _ pM pN f g _ _ hfg hgg C hC a z v
  let σC := (σ.pullback pM (fun _ _ ↦ rfl)).pullback f hfg
  let τC := (τ.pullback pN (fun _ _ ↦ rfl)).pullback g hgg
  have hv := (congrArg (Pullback.lift pM)
    (EquivariantStructure.pullback_lift_action (σ.pullback pM (fun _ _ ↦ rfl)) f hfg a z v)).trans
      (EquivariantStructure.pullback_lift_action σ pM (fun _ _ ↦ rfl) a (f z) v)
  have hcast : σC.linearMap a z v =
      cast (congrArg D.Fiber (hU a z.proj).symm) (σ.linearMap a z.proj.val v) := by
    have hh {y w : M} (hyw : y = w) (u : D.Fiber w) :
        (⟨y, cast (congrArg D.Fiber hyw.symm) u⟩ : TotalSpace Unit D.Fiber) =
          ⟨w, u⟩ := by
      subst w
      rfl
    exact TotalSpace.mk_injective ((a • z.proj : U).val)
      (hv.trans (hh (hU a z.proj) _).symm)
  have hw := (congrArg (Pullback.lift pN)
    (EquivariantStructure.pullback_lift_action
      (τ.pullback pN (fun _ _ ↦ rfl)) g hgg a z (δ z.proj v))).trans
      (EquivariantStructure.pullback_lift_action τ pN (fun _ _ ↦ rfl) a (g z) (δ z.proj v))
  change C.linearEquiv (a • z) (σC.linearMap a z v) =
    τC.linearMap a z (C.linearEquiv z v)
  have hδ := TotalSpace.mk_injective ((e (a • z.proj)).val)
    ((hδg a z.proj v).trans hw.symm)
  exact (hC (a • z) (σC.linearMap a z v)).trans
    ((congrArg (δ (a • z.proj)) hcast).trans
      (hδ.trans (congrArg (τC.linearMap a z) (hC z v).symm)))

private theorem cotangentZeroSection_image_subset_openTransport
    {k : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) X]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) Y]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ X]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ Y]
    (U : Opens X) (V : Opens Y)
    (e : U ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin k)), 𝓘(ℝ, EuclideanSpace ℝ (Fin k))⟯ V)
    (K : Set X) :
    cotangentZeroSection '' ((fun x : U ↦ (e x).val) '' ((Subtype.val : U → X) ⁻¹' K)) ⊆
      (fun z ↦ cotangentOpenInclusion V (cotangentDiffeomorph e z)) ''
        (cotangentOpenInclusion U ⁻¹' (cotangentZeroSection '' K)) := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  refine ⟨cotangentZeroSection x, ⟨x.val, hx, rfl⟩, ?_⟩
  exact congrArg (TotalSpace.mk (E := CotangentFiber (n := k) (M := Y)) (e x).val)
    (ContinuousLinearMap.zero_comp _)

private theorem equivariant_boundary_of_values {A B C D : Type*}
    (u : A → C) (v : B → D) (α : A → C) (β : B → D)
    (a : A → B) (b : C → D) (s : A → B) (t : C → D)
    (x : A) (hu : u x = α x) (hv : v (a x) = β (a x))
    (ha : a x = s x) (hb : b (α x) = t (α x))
    (h : t (α x) = β (s x)) :
    v (a x) = b (u x) :=
  (hv.trans (congrArg β ha)).trans (h.symm.trans ((congrArg b hu).trans hb).symm)

-- Both pullback reassociations preserve the original fiber vectors and their actions.
/-- The relative boundary square preserves the full class through the same common open set. -/
theorem CompactSupportTriple.kZeroClass_eq_openPushforward_restrict_of_transport
    (E F : SmoothFiniteComplexBundle (n := n) M)
    (E' F' : SmoothFiniteComplexBundle (n := n) N)
    (U : Opens M) (V : Opens N)
    [MulAction G U] [ContinuousSMul G U]
    [ContMDiffSMul 𝓘(ℝ, VG) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G U]
    (hU : ∀ (g : G) (x : U), ((g • x : U) : M) = g • x.val)
    (e : U ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ V)
    (α : ∀ x : U, E.Fiber x.val ≃ₗ[ℂ] E'.Fiber (e x).val)
    (β : ∀ x : U, F.Fiber x.val ≃ₗ[ℂ] F'.Fiber (e x).val)
    (hα : IsSmoothBundleMap (M := U) (n := n) (r := E.rank) (q := E'.rank)
      (E := ((ContinuousMap.subtypeVal (U : Set M) : U → M) *ᵖ E.Fiber))
      (F := ((⟨e, e.continuous⟩ : C(U, V)) : U → V) *ᵖ
        ((ContinuousMap.subtypeVal (V : Set N) : V → N) *ᵖ E'.Fiber))
      (fun x ↦ (α x).toLinearMap))
    (hβ : IsSmoothBundleMap (M := U) (n := n) (r := F.rank) (q := F'.rank)
      (E := ((ContinuousMap.subtypeVal (U : Set M) : U → M) *ᵖ F.Fiber))
      (F := ((⟨e, e.continuous⟩ : C(U, V)) : U → V) *ᵖ
        ((ContinuousMap.subtypeVal (V : Set N) : V → N) *ᵖ F'.Fiber))
      (fun x ↦ (β x).toLinearMap))
    (K : Set M) (hKU : K ⊆ U)
    (s : GlobalSymbolFunction (n := n) E.Fiber F.Fiber)
    (t : GlobalSymbolFunction (n := n) E'.Fiber F'.Fiber)
    (hst : ∀ (x : U) (ξ : CotangentFiber (n := n) x.val) (v : E.Fiber x.val),
      t (e x).val (cotangentDiffeomorphMap e ⟨x, ξ⟩).snd (α x v) = β x (s x.val ξ v)) :
    let := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    let := continuousSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    let := smoothCotangentMulAction (n := n) (G := G) (M := N) 𝓘(ℝ, VG)
    let := continuousSMul_smoothCotangent (n := n) (G := G) (M := N) 𝓘(ℝ, VG)
    let := smoothCotangentMulAction (n := n) (G := G) (M := U) 𝓘(ℝ, VG)
    let := continuousSMul_smoothCotangent (n := n) (G := G) (M := U) 𝓘(ℝ, VG)
    let := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
    let := isFiniteRank_model (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
    let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    let := modelTopology (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
    let := isFiniteRank_model (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
    let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    let pM := cotangentProjection (n := n) (M := M)
    let pN := cotangentProjection (n := n) (M := N)
    let f : C(CotangentTotalSpace (n := n) (M := U),
        CotangentTotalSpace (n := n) (M := M)) :=
      ⟨cotangentOpenInclusion U, (isOpenEmbedding_cotangentOpenInclusion U).continuous⟩
    let g : C(CotangentTotalSpace (n := n) (M := U),
        CotangentTotalSpace (n := n) (M := N)) :=
      ⟨fun z ↦ cotangentOpenInclusion V (cotangentDiffeomorph e z),
        (isOpenEmbedding_cotangentOpenInclusion V).continuous.comp
          (cotangentDiffeomorph e).continuous⟩
    ∀ (hfg : ∀ (a : G) (z : CotangentTotalSpace (n := n) (M := U)),
        f (a • z) = a • f z)
      (hgg : ∀ (a : G) (z : CotangentTotalSpace (n := n) (M := U)),
        g (a • z) = a • g z)
      (σE : EquivariantStructure G E.Fiber) (σF : EquivariantStructure G F.Fiber)
      (τE : EquivariantStructure G E'.Fiber) (τF : EquivariantStructure G F'.Fiber)
      (_hαg : ∀ (a : G) (x : U) (v : E.Fiber x.val),
        (⟨(e (a • x)).val, α (a • x)
          (cast (congrArg E.Fiber (hU a x).symm) (σE.linearMap a x.val v))⟩ :
            TotalSpace Unit E'.Fiber) =
          ⟨a • (e x).val, τE.linearMap a (e x).val (α x v)⟩)
      (_hβg : ∀ (a : G) (x : U) (v : F.Fiber x.val),
        (⟨(e (a • x)).val, β (a • x)
          (cast (congrArg F.Fiber (hU a x).symm) (σF.linearMap a x.val v))⟩ :
            TotalSpace Unit F'.Fiber) =
          ⟨a • (e x).val, τF.linearMap a (e x).val (β x v)⟩)
      (a : CompactSupportTriple ((pM : _ → M) *ᵖ E.Fiber) ((pM : _ → M) *ᵖ F.Fiber))
      (b : CompactSupportTriple ((pN : _ → N) *ᵖ E'.Fiber) ((pN : _ → N) *ᵖ F'.Fiber))
      (ha : a.IsEquivariant (σE.pullback pM (fun _ _ ↦ rfl))
        (σF.pullback pM (fun _ _ ↦ rfl)))
      (hb : b.IsEquivariant (τE.pullback pN (fun _ _ ↦ rfl))
        (τF.pullback pN (fun _ _ ↦ rfl)))
      (_hac : a.control = cotangentZeroSection '' K)
      (_hbc : b.control = cotangentZeroSection ''
        ((fun x : U ↦ (e x).val) '' ((Subtype.val : U → M) ⁻¹' K)))
      (_has : ∀ (z : (a.controlᶜ : Set (CotangentTotalSpace (n := n) (M := M))))
        (v : E.Fiber z.val.proj), a.boundary.linearEquiv z v = s z.val.proj z.val.snd v)
      (_hbt : ∀ (z : (b.controlᶜ : Set (CotangentTotalSpace (n := n) (M := N))))
        (v : E'.Fiber z.val.proj), b.boundary.linearEquiv z v = t z.val.proj z.val.snd v),
      ∃ hrange : a.control ⊆ Set.range f,
        (EquivariantSupportBundleTriple.ofBoundary
          ((FiniteBundle.ofFamily E'.Fiber).pullback pN)
          ((FiniteBundle.ofFamily F'.Fiber).pullback pN) b
          (τE.pullback pN (fun _ _ ↦ rfl)) (τF.pullback pN (fun _ _ ↦ rfl)) hb).kZeroClass =
        equivariantSupportTripleKZeroOpenPushforward g
          ((isOpenEmbedding_cotangentOpenInclusion V).comp
            (cotangentDiffeomorph e).isOpenEmbedding) hgg
          (((EquivariantSupportBundleTriple.ofBoundary
            ((FiniteBundle.ofFamily E.Fiber).pullback pM)
            ((FiniteBundle.ofFamily F.Fiber).pullback pM) a
            (σE.pullback pM (fun _ _ ↦ rfl)) (σF.pullback pM (fun _ _ ↦ rfl)) ha).openRestrict
            f (isOpenEmbedding_cotangentOpenInclusion U) hfg hrange).kZeroClass) := by
  classical
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _
    pM pN f g hfg hgg σE σF τE τF hαg hβg a b ha hb hac hbc has hbt
  let X := CotangentTotalSpace (n := n) (M := U)
  let Y := CotangentTotalSpace (n := n) (M := M)
  let Z := CotangentTotalSpace (n := n) (M := N)
  obtain ⟨A, hA⟩ := exists_cotangentOpen_liftIso U V e E E' α hα
  obtain ⟨B, hB⟩ := exists_cotangentOpen_liftIso U V e F F' β hβ
  have hAg := cotangentOpen_liftIso_isEquivariant U V hU e E E' σE τE α hαg hfg hgg A hA
  have hBg := cotangentOpen_liftIso_isEquivariant U V hU e F F' σF τF β hβg hfg hgg B hB
  have hrange : a.control ⊆ Set.range f := by
    rw [hac]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨cotangentZeroSection (⟨x, hKU hx⟩ : U), rfl⟩
  let aM := EquivariantSupportBundleTriple.ofBoundary
    ((FiniteBundle.ofFamily E.Fiber).pullback pM)
    ((FiniteBundle.ofFamily F.Fiber).pullback pM) a
    (σE.pullback pM (fun _ _ ↦ rfl)) (σF.pullback pM (fun _ _ ↦ rfl)) ha
  let aU := aM.openRestrict f (isOpenEmbedding_cotangentOpenInclusion U) hfg hrange
  let bN := EquivariantSupportBundleTriple.ofBoundary
    ((FiniteBundle.ofFamily E'.Fiber).pullback pN)
    ((FiniteBundle.ofFamily F'.Fiber).pullback pN) b
    (τE.pullback pN (fun _ _ ↦ rfl)) (τF.pullback pN (fun _ _ ↦ rfl)) hb
  have hcontrol : bN.1.datum.control ⊆ g '' aU.1.datum.control := by
    change b.control ⊆ g '' (f ⁻¹' a.control)
    have hsubset := cotangentZeroSection_image_subset_openTransport U V e K
    exact Eq.mpr (congrArg₂ (fun s t ↦ s ⊆ g '' (f ⁻¹' t)) hbc hac) hsubset
  have hboundary (z : X) (hz : f z ∈ a.controlᶜ) (hgz : g z ∈ b.controlᶜ)
      (v : E.Fiber z.proj.val) :
      B.linearEquiv z ((a.boundary.pullback f).linearEquiv ⟨z, hz⟩ v) =
        b.boundary.linearEquiv ⟨g z, hgz⟩ (A.linearEquiv z v) := by
    let source : E.Fiber z.proj.val ≃ₗ[ℂ] F.Fiber z.proj.val :=
      (a.boundary.pullback f).linearEquiv ⟨z, hz⟩
    let target : E'.Fiber (e z.proj).val ≃ₗ[ℂ] F'.Fiber (e z.proj).val :=
      b.boundary.linearEquiv ⟨g z, hgz⟩
    have hsource : source v = s z.proj.val z.snd v :=
      (RelativeTriple.pullback_apply a.boundary f ⟨z, hz⟩ v).trans (has ⟨f z, hz⟩ v)
    have htarget : target (α z.proj v) = t (e z.proj).val (g z).snd (α z.proj v) :=
      hbt ⟨g z, hgz⟩ (α z.proj v)
    exact equivariant_boundary_of_values (A.linearEquiv z) (B.linearEquiv z)
      (α z.proj) (β z.proj) source target (s z.proj.val z.snd) (t (e z.proj).val (g z).snd)
      v (hA z v) (hB z (source v)) hsource htarget (hst z.proj z.snd v)
  exact ⟨hrange, aU.kZeroClass_eq_openPushforward_of_boundary bN g
    ((isOpenEmbedding_cotangentOpenInclusion V).comp
      (cotangentDiffeomorph e).isOpenEmbedding) hgg hcontrol A B hAg hBg hboundary⟩

end AtiyahSinger
