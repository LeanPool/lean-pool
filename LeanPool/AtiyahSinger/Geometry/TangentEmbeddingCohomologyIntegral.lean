/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.TangentDoubleTubeDerivative
public import LeanPool.AtiyahSinger.Topology.CompactSupportOpenHomeomorph
public import LeanPool.AtiyahSinger.Topology.ComplexificationNativeOrientation
public import LeanPool.AtiyahSinger.Topology.HomologicalOrientationPath
public import LeanPool.AtiyahSinger.Topology.SupportedComplexCohomologyThom
public import LeanPool.AtiyahSinger.Topology.TangentEmbeddingPushforward
public import LeanPool.AtiyahSinger.Topology.ThomGysinComparison

/-!
# The original tangent tube preserves the normalized complex Thom integral

Public module ID: M1478.

The specified complexification, normalized tangent-normal splitting and whole
normal tube give the original open embedding into the target tangent space.
Its cohomological pushforward preserves integration with the canonical tangent
orientations and the supplied complex Thom orientation.

The proof uses interleaved native charts on the fixed complexification topology,
with the supplied Hermitian fiber norms. Their frames have positive complex
orientation. At fiber zero the derivative of the actual composite tube is
positive in the same coordinates; local-homology excision compares the exact
integral generators. Agreement extends along each original fiber. The existing
Thom-integral and open-extension identities then compare the actual maps.

The source and target dimensions are explicit. The dimension inequality also
covers empty manifolds, where immersion alone cannot establish it. Rank zero,
zero-dimensional bases, and noncompact tangent spaces are retained. No orientation
of either base, smoothness of the Hermitian metric, or substitute normal norm is
assumed. Changing native atlas data repackages the same fiber classes; the
original Thom inverse remains definitionally identical after this repackaging.

Source: the standard oriented tubular-neighborhood/Thom integration comparison,
with the interleaved tangent convention of Lawson--Michelsohn, Spin Geometry,
III.12--13 and Atiyah--Singer III. The actual chart and determinant comparisons
supply the project-specific translation to its original Thom maps.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle
open scoped TensorProduct

private theorem interleaved_native_charts {r : ℕ} {B B' X : Type}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup B'] [NormedSpace ℝ B'] (a : B ≃L[ℝ] B')
    [TopologicalSpace X] [ChartedSpace B X]
    (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin r)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin r)) E]
    [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E]
    (h : letI := ComplexBundle.complexificationTopology (EuclideanSpace ℝ (Fin r)) E
      ComplexBundle.ContinuousHermitianMetric (fun x ↦ ℂ ⊗[ℝ] E x))
    (hr : ∀ x : X, Module.finrank ℂ (ℂ ⊗[ℝ] E x) = r) :
    let V := EuclideanSpace ℝ (Fin r)
    let C := fun x ↦ ℂ ⊗[ℝ] E x
    letI := ComplexBundle.complexificationTopology V E
    letI := ComplexBundle.isFiniteRank_complexification V E
    letI : ∀ x, NormedAddCommGroup (C x) := h.fiberNormedAddCommGroup
    letI : ∀ x, InnerProductSpace ℂ (C x) := h.fiberInnerProductSpace
    letI : ∀ x, InnerProductSpace ℝ (C x) := h.realFiberInnerProductSpace
    let W := EuclideanSpace ℝ (Fin (2 * r))
    letI := ComplexBundle.nativeModelTopology C W
    let H := (ComplexBundle.nativeModelTotalHomeomorph C W).trans
      (ComplexBundle.complexificationDoubleTotalHomeomorph V E)
    let cD : TotalSpace (V × V) (E ×ᵇ E) →
        OpenPartialHomeomorph (TotalSpace (V × V) (E ×ᵇ E)) (ModelProd B (V × V)) :=
      chartAt (ModelProd B (V × V))
    letI := linearModelChartedSpace a X
    ∃ b : FiberBundle W C, ∃ v : (letI := b; VectorBundle ℝ W C),
      letI := b
      letI := v
      (∀ x, ((EuclideanSpace.basisFun (Fin (2 * r)) ℝ).toBasis.map
        (VectorBundle.continuousLinearEquivAt ℝ W C x).symm.toLinearEquiv).orientation =
          h.complexRealOrientation r hr x) ∧
      ∀ z : TotalSpace W C,
        (∀ w, chartAt (ModelProd B' W) z w =
          (a.prodCongr (tangentModelCoordinateEquiv r)) (cD (H z) (H w))) ∧
        ∀ p, H ((chartAt (ModelProd B' W) z).symm p) =
          (cD (H z)).symm ((a.prodCongr (tangentModelCoordinateEquiv r)).symm p) := by
  classical
  let V := EuclideanSpace ℝ (Fin r)
  let C := fun x ↦ ℂ ⊗[ℝ] E x
  let := ComplexBundle.complexificationTopology V E
  let := ComplexBundle.isFiniteRank_complexification V E
  let : ∀ x, NormedAddCommGroup (C x) := h.fiberNormedAddCommGroup
  let : ∀ x, InnerProductSpace ℂ (C x) := h.fiberInnerProductSpace
  let : ∀ x, InnerProductSpace ℝ (C x) := h.realFiberInnerProductSpace
  let W := EuclideanSpace ℝ (Fin (2 * r))
  let := ComplexBundle.nativeModelTopology C W
  let H := (ComplexBundle.nativeModelTotalHomeomorph C W).trans
    (ComplexBundle.complexificationDoubleTotalHomeomorph V E)
  let cB : X → OpenPartialHomeomorph X B := chartAt B
  let cD : TotalSpace (V × V) (E ×ᵇ E) →
      OpenPartialHomeomorph (TotalSpace (V × V) (E ×ᵇ E)) (ModelProd B (V × V)) :=
    chartAt (ModelProd B (V × V))
  obtain ⟨b, v, hb⟩ := exists_interleaved_complexificationNativeFiberBundle E h
  let := linearModelChartedSpace a X
  refine ⟨b, v, ?_⟩
  let := b
  let := v
  constructor
  · intro x
    let e := VectorBundle.continuousLinearEquivAt ℝ V E x
    let t := trivializationAt W C x
    let q := VectorBundle.continuousLinearEquivAt ℝ W C x
    let L := (complexificationReIm (E x)).trans
      ((e.toLinearEquiv.prodCongr e.toLinearEquiv).trans
        (tangentModelCoordinateEquiv r).toLinearEquiv)
    have hq : q.toLinearEquiv = L := by
      apply DFunLike.ext
      intro w
      change (t ⟨x, w⟩).2 = _
      have ht := hb x
      change t = _ at ht
      rw [ht]
      change tangentModelCoordinateEquiv r
        (((trivializationAt V E x).prod (trivializationAt V E x))
          ⟨x, complexificationReIm (E x) w⟩).2 = _
      rw [Trivialization.prod_apply' ℝ
        (mem_baseSet_trivializationAt V E x) (mem_baseSet_trivializationAt V E x)]
      rfl
    change ((EuclideanSpace.basisFun (Fin (2 * r)) ℝ).toBasis.map
      q.symm.toLinearEquiv).orientation = _
    have hqs : q.symm.toLinearEquiv = L.symm := congrArg LinearEquiv.symm hq
    rw [hqs, complexification_interleaved_basis e.toLinearEquiv]
    exact h.complexRealOrientation_basis r hr x
      (((EuclideanSpace.basisFun (Fin r) ℝ).toBasis.map e.symm.toLinearEquiv).baseChange ℂ)
  intro z
  let t := trivializationAt W C z.proj
  let e := trivializationAt V E z.proj
  have ht := hb z.proj
  change t = _ at ht
  have hcs : chartAt (ModelProd B' W) z =
      t.toOpenPartialHomeomorph.trans
        (((cB z.proj).trans a.toHomeomorph.toOpenPartialHomeomorph).prod
          (OpenPartialHomeomorph.refl W)) := by
    rw [FiberBundle.chartedSpace_chartAt]
    rfl
  have hcd : cD (H z) =
      (e.prod e).toOpenPartialHomeomorph.trans
        ((cB z.proj).prod (OpenPartialHomeomorph.refl (V × V))) := by
    rw [show cD (H z) = chartAt (ModelProd B (V × V)) (H z) from rfl,
      FiberBundle.chartedSpace_chartAt]
    rfl
  constructor
  · intro w
    change chartAt (ModelProd B' W) z w =
      (a.prodCongr (tangentModelCoordinateEquiv r)) (cD (H z) (H w))
    rw [hcs, hcd]
    change (a (cB z.proj (t w).1), (t w).2) =
      (a (cB z.proj ((e.prod e) (H w)).1),
        tangentModelCoordinateEquiv r ((e.prod e) (H w)).2)
    rw [ht]
    rfl
  · intro p
    change H ((chartAt (ModelProd B' W) z).symm p) =
      (cD (H z)).symm ((a.prodCongr (tangentModelCoordinateEquiv r)).symm p)
    rw [hcs, hcd]
    change H (t.toOpenPartialHomeomorph.symm ((cB z.proj).symm (a.symm p.1), p.2)) =
      (e.prod e).toOpenPartialHomeomorph.symm
        ((cB z.proj).symm (a.symm p.1), (tangentModelCoordinateEquiv r).symm p.2)
    rw [ht]
    exact H.apply_symm_apply _


open CategoryTheory Topology

private theorem chart_open_embedding_positive {n : ℕ} {X Y : Type} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y]
    (f : C(X, Y)) (hf : IsOpenEmbedding f)
    (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)))
    (d : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin n)))
    (x : X) (he : x ∈ e.source) (hd : f x ∈ d.source)
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hL : HasFDerivAt (fun v ↦ d (f (e.symm v))) L.toContinuousLinearMap (e x))
    (hpos : 0 < LinearMap.det L.toLinearMap) :
    localHomologyChartEquiv d (f x) hd n
      (localHomologyOpenEmbeddingEquiv f hf x n
        ((localHomologyChartEquiv e x he n).symm
          (euclideanLocalOrientationCycle n (e x)))) =
      euclideanLocalOrientationCycle n (d (f x)) := by
  let : Nonempty X := ⟨x⟩
  let F := hf.toOpenPartialHomeomorph f
  let c := F.trans d
  have hcx : x ∈ c.source := ⟨Set.mem_univ x, hd⟩
  let C := (localHomologyChartEquiv c x hcx n).toModuleIso
  let D := (localHomologyChartEquiv d (f x) hd n).toModuleIso
  let H := (localHomologyOpenEmbeddingEquiv f hf x n).toModuleIso
  -- Restrict to the actual target-chart preimage and compare the same pair maps.
  have hmaps : H.hom ≫ D.hom = C.hom := by
    let U := f ⁻¹' d.source
    have hU : IsOpen U := d.open_source.preimage f.continuous
    let a : U := ⟨x, hd⟩
    let i : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩
    have hi : Set.MapsTo i ({a}ᶜ : Set U) ({x}ᶜ : Set X) :=
      fun z hz heq ↦ hz (Subtype.ext heq)
    have hj : Set.MapsTo (f.comp i) ({a}ᶜ : Set U) ({f x}ᶜ : Set Y) :=
      fun z hz heq ↦ hz (Subtype.ext (hf.injective heq))
    let I := (localHomologyOpenInclusionEquiv U hU a n).toModuleIso
    have hcI := localHomologyChartEquiv_naturality c x hcx i
      (fun z ↦ ⟨Set.mem_univ z.val, z.property⟩) hi n
    have hdI := localHomologyChartEquiv_naturality d (f x) hd (f.comp i)
      (fun z ↦ z.property) hj n
    have hcomp : I.hom ≫ H.hom = relativeSingularHomologyMap ℤ (f.comp i) hj n := by
      change HomologicalComplex.homologyMap _ n ≫ HomologicalComplex.homologyMap _ n = _
      rw [← HomologicalComplex.homologyMap_comp]
      have hpair : Set.MapsTo f ({x}ᶜ : Set X) ({f x}ᶜ : Set Y) :=
        fun _ hz heq ↦ hz (hf.injective heq)
      exact congrArg (fun m ↦ HomologicalComplex.homologyMap m n)
        (relativeSingularChainsMap_comp ℤ i f hi hpair).symm
    apply (cancel_epi I.hom).mp
    rw [← Category.assoc, hcomp]
    exact hdI.trans hcI.symm
  -- The original chart-transition derivative compares this actual pulled-back chart with e.
  have hder : HasFDerivAt (fun v ↦ c (e.symm v)) L.toContinuousLinearMap (e x) := hL
  have ht := localHomologyChartEquiv_transition_derivative e c x he hcx L hder n
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [relativeSingularHomologyMap_eq_id_of_det_pos ℤ b L hpos n,
    Category.id_comp] at ht
  have hvalue := congrArg (fun Q ↦ Q (realOrientationCycle b b.orientation)) ht
  change C.hom ((localHomologyChartEquiv e x he n).symm
    (euclideanLocalOrientationCycle n (e x))) =
      euclideanLocalOrientationCycle n (c x) at hvalue
  have h := congrArg (fun Q ↦ Q ((localHomologyChartEquiv e x he n).symm
    (euclideanLocalOrientationCycle n (e x)))) hmaps
  exact h.trans hvalue


private theorem chart_transport_apply (i j : ℕ) (h : i = j) {X : Type} [TopologicalSpace X]
    (C : ChartedSpace (EuclideanSpace ℝ (Fin i)) X) (x y : X) :
    letI := C
    let c := chartAt (EuclideanSpace ℝ (Fin i)) x
    letI : ChartedSpace (EuclideanSpace ℝ (Fin j)) X := h ▸ C
    let d := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr h)).toContinuousLinearEquiv
    chartAt (EuclideanSpace ℝ (Fin j)) x y = d (c y) := by
  subst j
  rfl

private theorem chart_transport_symm (i j : ℕ) (h : i = j) {X : Type} [TopologicalSpace X]
    (C : ChartedSpace (EuclideanSpace ℝ (Fin i)) X) (x : X)
    (v : EuclideanSpace ℝ (Fin j)) :
    letI := C
    let c := chartAt (EuclideanSpace ℝ (Fin i)) x
    letI : ChartedSpace (EuclideanSpace ℝ (Fin j)) X := h ▸ C
    let d := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr h)).toContinuousLinearEquiv
    (chartAt (EuclideanSpace ℝ (Fin j)) x).symm v = c.symm (d.symm v) := by
  subst j
  rfl

open CategoryTheory Manifold Topology
open scoped ContDiff

attribute [local instance] normalBundleTopology complexifiedNormalPullbackTopology
  tangentBundleFullChartedSpace tangentBundle_full_isManifold

private def HasPositiveChartDerivative {n : ℕ} {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
    (G : C(X, Y)) (x : X) : Prop :=
  ∃ L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
    HasFDerivAt (fun p ↦ chartAt (EuclideanSpace ℝ (Fin n)) (G x)
      (G ((chartAt (EuclideanSpace ℝ (Fin n)) x).symm p))) L.toContinuousLinearMap
      (chartAt (EuclideanSpace ℝ (Fin n)) x x) ∧ 0 < LinearMap.det L.toLinearMap

private theorem exists_interleaved_tube_derivative {n m : ℕ} (hnm : n ≤ m)
    {M N X : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin (2 * m))) X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ N]
    (f : ContMDiffMap 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) M N ∞)
    (hf : IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ f)
    (S : TangentNormalSplitting f hf)
    (T : TubularNeighborhood (smoothTangentMap f) (isImmersion_smoothTangentMap f hf))
    (z : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M) (w₀ : X) :
    let E := EuclideanSpace ℝ (Fin n)
    let F := EuclideanSpace ℝ (Fin m)
    let r := Module.finrank ℝ F - Module.finrank ℝ E
    let TM := TangentBundle 𝓘(ℝ, E) M
    let TN := TangentBundle 𝓘(ℝ, F) N
    letI := tangentBundleEuclideanChartedSpace (n := m) (M := N)
    letI := normalBundleFiberBundle f hf.isImmersion
    letI := normalBundleVectorBundle f hf.isImmersion
    let ν := NormalBundle 𝓘(ℝ, E) 𝓘(ℝ, F) f
    let V := NormalModel E F
    let νP := ((smoothTangentBundleProjection E M : TM → M) *ᵖ ν)
    let D := TotalSpace (V × V) (νP ×ᵇ νP)
    letI : ChartedSpace ((E × E) × (V × V)) D :=
      inferInstanceAs (ChartedSpace (ModelProd (E × E) (V × V)) D)
    let wD : D := ⟨z, 0⟩
    let cD := chartAt ((E × E) × (V × V)) wD
    let W := EuclideanSpace ℝ (Fin (2 * m))
    let a := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 2 * n) (m := 2 * r)
    let d := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (finCongr (show 2 * n + 2 * r = 2 * m by
        have hr : r = m - n := by simp [r, E, F]
        omega))).toContinuousLinearEquiv
    let B := ((tangentModelCoordinateEquiv n).prodCongr
      (tangentModelCoordinateEquiv r)).trans (a.symm.trans d)
    let c := (chartAt W w₀).symm
    let p₀ := chartAt W w₀ w₀
    ∀ (H : X → D) (_hH0 : H w₀ = wD) (G : C(X, TN))
      (_hG : ∀ x, G x = T.totalMap (smoothTangentMap f) (isImmersion_smoothTangentMap f hf)
        ((S.totalHomeomorph f hf).symm (H x)))
      (_hp : p₀ = B (cD wD)) (_hc : ∀ p, H (c p) = cD.symm (B.symm p)),
      HasPositiveChartDerivative (n := 2 * m) G w₀ := by
  classical
  intro E F r TM TN ν V νP D wD cD W a d B c p₀ H hH0 G hG hp hc
  let := tangentBundleEuclideanChartedSpace (n := m) (M := N)
  let := normalBundleFiberBundle f hf.isImmersion
  let := normalBundleVectorBundle f hf.isImmersion
  let Tmap := T.totalMap (smoothTangentMap f) (isImmersion_smoothTangentMap f hf)
  let Smap := (S.totalHomeomorph f hf).symm
  have hG0 : G w₀ = smoothTangentMap f z := by
    have h₀ : Smap wD = ⟨z, 0⟩ := by
      let νT := NormalBundle 𝓘(ℝ, E × E) 𝓘(ℝ, F × F) (smoothTangentMap f)
      let VT := NormalModel (E × E) (F × F)
      change (⟨z, (S.equiv z).symm 0⟩ : TotalSpace VT νT) = _
      rw [map_zero]
    exact (hG w₀).trans ((congrArg (Tmap ∘ Smap) hH0).trans
      ((congrArg Tmap h₀).trans (T.map_zero z)))
  obtain ⟨e, A, hA, hdet⟩ := exists_tangentDoubleTube_normalized_derivative f hf S T z
  let L := (B.symm.trans A).trans (tangentModelCoordinateEquiv m)
  have hp' : B.symm p₀ = cD wD := (congrArg B.symm hp).trans (B.symm_apply_apply _)
  rw [← hp'] at hA
  have hpre := hA.comp p₀ B.symm.toContinuousLinearMap.hasFDerivAt
  have hpost := (tangentModelCoordinateEquiv m).toContinuousLinearMap.hasFDerivAt.comp p₀ hpre
  refine ⟨L, ?_, ?_⟩
  · rw [hG0]
    apply hpost.congr_of_eventuallyEq
    filter_upwards [] with p
    change tangentModelCoordinateEquiv m (chartAt (F × F) (smoothTangentMap f z) (G (c p))) = _
    rw [hG, hc]
    rfl
  · let q := VectorBundle.continuousLinearEquivAt ℝ V νP z
    let : FiniteDimensional ℝ (νP z) := FiniteDimensional.of_injective q.toLinearMap q.injective
    let R := (ContinuousLinearEquiv.refl ℝ (E × E)).prodCongr (q.prodCongr q)
    let Aq := R.trans A
    have hnr : n + r = m := by
      have hr : r = m - n := by simp [r, E, F]
      omega
    have hpos := det_pos_interleaved_of_normalized_double n r m hnr q e Aq hdet
    have heq :
        ((((ContinuousLinearEquiv.refl ℝ (E × E)).prodCongr (q.prodCongr q)).trans
          (((tangentModelCoordinateEquiv n).prodCongr (tangentModelCoordinateEquiv r)).trans
            (a.symm.trans d))).symm.trans Aq).trans (tangentModelCoordinateEquiv m) = L := by
      apply DFunLike.ext
      intro p
      change tangentModelCoordinateEquiv m (A (R (R.symm (B.symm p)))) = _
      rw [R.apply_symm_apply]
      rfl
    change 0 < LinearMap.det
      (((R.trans B).symm.trans Aq).trans (tangentModelCoordinateEquiv m)).toLinearMap at hpos
    exact heq ▸ hpos

private def ChartOrientationNormalized {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] (O : HomologicalOrientation n X) : Prop :=
  ∀ x, localHomologyChartEquiv (chartAt (EuclideanSpace ℝ (Fin n)) x) x
    (mem_chart_source _ x) n (O.localGenerator x 1) =
      euclideanLocalOrientationCycle n (chartAt (EuclideanSpace ℝ (Fin n)) x x)

private theorem ChartOrientationNormalized.transport
    {i j : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
    (h : i = j) (C : ChartedSpace (EuclideanSpace ℝ (Fin i)) X)
    (O : HomologicalOrientation i X) (hO :
      letI := C
      ChartOrientationNormalized O) :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin j)) X := h ▸ C
    ChartOrientationNormalized (n := j) (X := X) (h ▸ O) := by
  subst j
  exact hO

private theorem homologicalOrientation_eq_openPullback_of_derivative {n : ℕ} {X Y : Type}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y] [RegularSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
    (O : HomologicalOrientation n X) (P : HomologicalOrientation n Y)
    (G : C(X, Y)) (hG : IsOpenEmbedding G) (S : Set X)
    (hPath : ∀ x, ∃ y ∈ S, Joined y x)
    (hO : ChartOrientationNormalized O) (hP : ChartOrientationNormalized P)
    (hder : ∀ x ∈ S, HasPositiveChartDerivative (n := n) G x) :
    O = homologicalOrientationOpenPullback P G hG := by
  unfold ChartOrientationNormalized at hO hP
  unfold HasPositiveChartDerivative at hder
  let Q := homologicalOrientationOpenPullback P G hG
  have hS (x : X) (hx : x ∈ S) : O.localGenerator x 1 = Q.localGenerator x 1 := by
    let c := chartAt (EuclideanSpace ℝ (Fin n)) x
    let d := chartAt (EuclideanSpace ℝ (Fin n)) (G x)
    let e₀ := localHomologyChartEquiv c x (mem_chart_source _ x) n
    let e₁ := localHomologyChartEquiv d (G x) (mem_chart_source _ (G x)) n
    let eG := localHomologyOpenEmbeddingEquiv G hG x n
    obtain ⟨L, hL, hpos⟩ := hder x hx
    have hp := chart_open_embedding_positive G hG c d x
      (mem_chart_source _ x) (mem_chart_source _ (G x)) L hL hpos
    have hsrc : e₀.symm (euclideanLocalOrientationCycle n (c x)) = O.localGenerator x 1 := by
      apply e₀.injective
      rw [e₀.apply_symm_apply]
      exact (hO x).symm
    change e₁ (eG (e₀.symm (euclideanLocalOrientationCycle n (c x)))) = _ at hp
    rw [hsrc] at hp
    apply eG.injective
    change eG (O.localGenerator x 1) = eG (eG.symm (P.localGenerator (G x) 1))
    rw [eG.apply_symm_apply]
    exact e₁.injective (hp.trans (hP (G x)).symm)
  have hpoint (x : X) : O.localGenerator x 1 = Q.localGenerator x 1 := by
    obtain ⟨y, hy, h⟩ := hPath x
    exact O.localGenerator_eq_of_joined Q h (hS y hy)
  have hmaps : O.localGenerator = Q.localGenerator := by
    funext x
    apply LinearEquiv.toLinearMap_injective
    apply LinearMap.ext
    intro a
    have h₀ := (O.localGenerator x).map_smul a (1 : ℤ)
    have h₁ := (Q.localGenerator x).map_smul a (1 : ℤ)
    simp only [smul_eq_mul, mul_one, hpoint x] at h₀
    simp only [smul_eq_mul, mul_one] at h₁
    exact h₀.trans h₁.symm
  change O = Q
  rcases O with ⟨O', hO'⟩
  rcases Q with ⟨Q', hQ'⟩
  change O' = Q' at hmaps
  cases hmaps
  rfl

private theorem bundle_orientation_chart_of_unit_coordinates {n r : ℕ} {M : Type}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (C : M → Type) [∀ x, NormedAddCommGroup (C x)] [∀ x, NormedSpace ℝ (C x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin r)) C)]
    [FiberBundle (EuclideanSpace ℝ (Fin r)) C] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) C]
    (O : HomologicalOrientation n M) (o : CohomologyOrientation ℤ r C)
    (hbase : ∀ x, localHomologyChartEquiv (chartAt (EuclideanSpace ℝ (Fin n)) x) x
      (mem_chart_source _ x) n (O.localGenerator x 1) =
        euclideanLocalOrientationCycle n (chartAt (EuclideanSpace ℝ (Fin n)) x x))
    (hfiber : ∀ x,
      let q := VectorBundle.continuousLinearEquivAt ℝ (EuclideanSpace ℝ (Fin r)) C x
      let β := (EuclideanSpace.basisFun (Fin r) ℝ).toBasis.map q.symm.toLinearEquiv
      realOrientationEvaluation β β.orientation (o.fiberClass x) = 1) :
    letI := bundleTotalEuclideanChartedSpace (n := n) r C
    letI := t2Space_fiberBundleTotal (EuclideanSpace ℝ (Fin r)) C
    ∀ z : TotalSpace (EuclideanSpace ℝ (Fin r)) C,
      localHomologyChartEquiv (chartAt (EuclideanSpace ℝ (Fin (n + r))) z) z
        (mem_chart_source _ z) (n + r)
        ((bundleHomologicalOrientation r C O o).localGenerator z 1) =
          euclideanLocalOrientationCycle (n + r)
            (chartAt (EuclideanSpace ℝ (Fin (n + r))) z z) := by
  let := t2Space_fiberBundleTotal (EuclideanSpace ℝ (Fin r)) C
  intro z
  have hchart := bundleHomologicalOrientation_chart r C O o z
  have hsign : bundleTotalLocalOrientationCoefficient r C O o z = 1 := by
    let c := chartAt (EuclideanSpace ℝ (Fin n)) z.proj
    let e := localHomologyChartEquiv c z.proj (mem_chart_source _ z.proj) n
    have he : e.symm (euclideanLocalOrientationCycle n (c z.proj)) = O.localGenerator z.proj 1 :=
      (congrArg e.symm (hbase z.proj)).symm.trans (e.symm_apply_apply _)
    have h := (congrArg (O.localGenerator z.proj).symm he).trans
      ((O.localGenerator z.proj).symm_apply_apply 1)
    exact (congrArg₂ (· * ·) h (hfiber z.proj)).trans (by norm_num)
  rw [hsign, one_smul] at hchart
  exact hchart

private theorem openExtension_comp_homeomorphPullback {X Y Z : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Y] [T2Space Z]
    (J : X ≃ₜ Y) (τ : C(Y, Z)) (hτ : IsOpenEmbedding τ) (k : ℕ)
    (a : compactSupportCohomology ℚ Y k) :
    compactSupportCohomologyOpenExtension ℚ (τ.comp ⟨J, J.continuous⟩)
      (hτ.comp J.isOpenEmbedding) k (compactSupportCohomologyHomeomorphPullback ℚ J k a) =
        compactSupportCohomologyOpenExtension ℚ τ hτ k a := by
  let y := compactSupportCohomologyHomeomorphPullback ℚ J k a
  have hc := congrArg (fun Q ↦ Q y)
    (compactSupportCohomologyOpenExtension_comp ℚ ⟨J, J.continuous⟩ J.isOpenEmbedding τ hτ k)
  change _ = compactSupportCohomologyOpenExtension ℚ τ hτ k
    (compactSupportCohomologyOpenExtension ℚ ⟨J, J.continuous⟩ J.isOpenEmbedding k y) at hc
  rw [compactSupportCohomologyOpenExtension_homeomorph] at hc
  change _ = compactSupportCohomologyOpenExtension ℚ τ hτ k
    ((compactSupportCohomologyHomeomorphEquiv ℚ J k).symm
      ((compactSupportCohomologyHomeomorphEquiv ℚ J k) a)) at hc
  rw [LinearEquiv.symm_apply_apply] at hc
  exact hc

private theorem openExtension_transport_homeomorphPullback {X Y Z : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Y] [T2Space Z]
    (J : X ≃ₜ Y) (τ : C(Y, Z)) (hτ : IsOpenEmbedding τ)
    {i k : ℕ} (hik : i = k) (a : compactSupportCohomology ℚ Y i) :
    compactSupportCohomologyOpenExtension ℚ (τ.comp ⟨J, J.continuous⟩)
      (hτ.comp J.isOpenEmbedding) k
      ((eqToIso (congrArg (compactSupportCohomology ℚ X) hik)).hom
        (compactSupportCohomologyHomeomorphPullback ℚ J i a)) =
      compactSupportCohomologyOpenExtension ℚ τ hτ k
        ((eqToIso (congrArg (compactSupportCohomology ℚ Y) hik)).hom a) := by
  subst k
  exact openExtension_comp_homeomorphPullback J τ hτ i a

private theorem integral_transport_openExtension {i k : ℕ} {X Y : Type}
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [RegularSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) Y]
    (hik : i = k) (C : ChartedSpace (EuclideanSpace ℝ (Fin i)) X)
    (O : HomologicalOrientation i X) (P : HomologicalOrientation k Y)
    (G : C(X, Y)) (hG : IsOpenEmbedding G)
    (hO : (hik ▸ O : HomologicalOrientation k X) = homologicalOrientationOpenPullback P G hG)
    (a : compactSupportCohomology ℚ X i) :
    letI := C
    let integral := compactSupportCohomologyIntegral O a
    letI : ChartedSpace (EuclideanSpace ℝ (Fin k)) X := hik ▸ C
    integral = compactSupportCohomologyIntegral P
      (compactSupportCohomologyOpenExtension ℚ G hG k
        ((eqToIso (congrArg (compactSupportCohomology ℚ X) hik)).hom a)) := by
  subst k
  change O = _ at hO
  have h := (compactSupportCohomologyIntegral_openExtension P G hG a).symm
  exact (congrArg (fun o ↦ compactSupportCohomologyIntegral o a) hO).trans h

-- The exact pullback, complexification and transported total charts share nested bundle instances.
-- Human-verified.
-- - Cancellation of the normal-bundle Todd class and integration after the tangent pushforward. The
--   review covers the theorem statement and its documented mathematical correspondence.
/-- The original complex Thom inverse and the specified tangent tube have equal
integrals for the canonical source and target tangent orientations. -/
theorem compactSupportCohomologyIntegral_tangentEmbedding {n m : ℕ} (hnm : n ≤ m) {M N : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
    [T2Space M] [SecondCountableTopology M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ N]
    [T2Space N] [SecondCountableTopology N]
    (f : ContMDiffMap 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin m)) M N ∞)
    (hf : IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ f)
    (S : TangentNormalSplitting f hf)
    (T : TubularNeighborhood (smoothTangentMap f) (isImmersion_smoothTangentMap f hf))
    (h : ComplexBundle.ContinuousHermitianMetric (ComplexifiedNormalPullback f)) :
    let E := EuclideanSpace ℝ (Fin n)
    let F := EuclideanSpace ℝ (Fin m)
    let TM := TangentBundle 𝓘(ℝ, E) M
    let TN := TangentBundle 𝓘(ℝ, F) N
    let r := Module.finrank ℝ F - Module.finrank ℝ E
    letI : T2Space TM := (tangentBundle_topology E M).1
    letI : T2Space TN := (tangentBundle_topology F N).1
    letI : SecondCountableTopology TM := (tangentBundle_topology E M).2.1
    letI : SecondCountableTopology TN := (tangentBundle_topology F N).2.1
    letI := tangentBundleEuclideanChartedSpace (n := n) (M := M)
    letI := tangentBundleEuclideanChartedSpace (n := m) (M := N)
    letI := isFiniteRank_complexifiedNormalPullback f hf.isImmersion
    let hdim : 2 * n + 2 * r = 2 * m := by
      have hrank : r = m - n := by simp [r, E, F]
      omega
    ∀ (hr : ∀ z : TM, Module.finrank ℂ (ComplexifiedNormalPullback f z) = r)
      (a : compactSupportCohomology ℚ (TotalSpace Unit (ComplexifiedNormalPullback f))
        (2 * n + 2 * r)),
      compactSupportCohomologyIntegral (tangentHomologicalOrientation (n := n) (M := M))
        (h.supportedComplexCohomologyThomIntegral r hr (2 * n) a) =
      compactSupportCohomologyIntegral (tangentHomologicalOrientation (n := m) (M := N))
        (compactSupportCohomologyOpenExtension ℚ (tangentEmbeddingTubularMap f hf S T)
          (isOpenEmbedding_tangentEmbeddingTubularMap f hf S T) (2 * m)
          ((eqToIso (congrArg
            (compactSupportCohomology ℚ (TotalSpace Unit (ComplexifiedNormalPullback f)))
              hdim)).hom a)) := by
  classical
  -- Retain the actual normal model, original total topology and supplied Hermitian fiber norms.
  intro E F TM TN r hdim hr a₀
  let : T2Space TM := (tangentBundle_topology E M).1
  let : T2Space TN := (tangentBundle_topology F N).1
  let : SecondCountableTopology TM := (tangentBundle_topology E M).2.1
  let : SecondCountableTopology TN := (tangentBundle_topology F N).2.1
  let := normalBundleFiberBundle f hf.isImmersion
  let := normalBundleVectorBundle f hf.isImmersion
  let ν := NormalBundle 𝓘(ℝ, E) 𝓘(ℝ, F) f
  let V := EuclideanSpace ℝ (Fin r)
  let νP := ((smoothTangentBundleProjection E M : TM → M) *ᵖ ν)
  let p := smoothTangentBundleProjection E M
  let (z : TM) : AddCommGroup (νP z) := inferInstanceAs (AddCommGroup (ν z.proj))
  let (z : TM) : Module ℝ (νP z) := inferInstanceAs (Module ℝ (ν z.proj))
  let (z : TM) : ContinuousSMul ℝ (νP z) := inferInstanceAs (ContinuousSMul ℝ (ν z.proj))
  let pullbackFiber : FiberBundle (EuclideanSpace ℝ (Fin r)) νP :=
    FiberBundle.pullback (F := V) (E := ν) p
  let := pullbackFiber
  let pullbackVector : VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) νP :=
    VectorBundle.pullback (𝕜 := ℝ) (F := V) p
  let := pullbackVector
  let C := ComplexifiedNormalPullback f
  let := isFiniteRank_complexifiedNormalPullback f hf.isImmersion
  let : ∀ z, NormedAddCommGroup (C z) := h.fiberNormedAddCommGroup
  let : ∀ z, InnerProductSpace ℂ (C z) := h.fiberInnerProductSpace
  let : ∀ z, InnerProductSpace ℝ (C z) := h.realFiberInnerProductSpace
  let W := EuclideanSpace ℝ (Fin (2 * r))
  let := ComplexBundle.nativeModelTopology C W
  let H := (ComplexBundle.nativeModelTotalHomeomorph C W).trans
    (ComplexBundle.complexificationDoubleTotalHomeomorph V νP)
  let : ChartedSpace ((E × E) × (V × V)) (TotalSpace (V × V) (νP ×ᵇ νP)) :=
    inferInstanceAs (ChartedSpace (ModelProd (E × E) (V × V))
      (TotalSpace (V × V) (νP ×ᵇ νP)))
  let cD : TotalSpace (V × V) (νP ×ᵇ νP) →
      OpenPartialHomeomorph (TotalSpace (V × V) (νP ×ᵇ νP))
        ((E × E) × (V × V)) := chartAt ((E × E) × (V × V))
  let nativeFiber : FiberBundle (EuclideanSpace ℝ (Fin (2 * r))) C := h.realNativeFiberBundle r hr
  let := nativeFiber
  let nativeVector : VectorBundle ℝ (EuclideanSpace ℝ (Fin (2 * r))) C :=
    h.realNativeVectorBundle r hr
  let := nativeVector
  let o₀ : CohomologyOrientation ℤ (2 * r) C := h.complexCohomologyOrientation r hr
  let rational₀ := @CohomologyOrientation.rationalization (2 * r) TM _ C _ _ _
    nativeFiber nativeVector o₀
  let int₀ := @compactSupportCohomologyThomIntegral ℚ _ (2 * r) TM _ C _ _ _
    nativeFiber nativeVector rational₀ (inferInstance : T2Space TM) (2 * n)
  let fc := o₀.fiberClass
  have hgen := o₀.is_generator
  have hcompat := o₀.locally_compatible
  have hclass (z : TM) (β : Module.Basis (Fin (2 * r)) ℝ (C z)) :
      fc z = realOrientationClass β (h.complexRealOrientation r hr z) :=
    @geometricCohomologyOrientation_fiberClass (2 * r) TM _ C _ _ _
      (h.complexRealOrientation r hr) nativeFiber nativeVector
      (h.complexRealOrientation_locally_compatible r hr) z β
  -- The same doubled real frames provide both the complex orientation and exact chart maps.
  obtain ⟨b, v, hframe, hcharts⟩ :=
    @interleaved_native_charts r _ _ TM _ _ _ _ (tangentModelCoordinateEquiv n) _ _
      νP _ _ _ _ pullbackFiber pullbackVector h hr
  let := tangentBundleEuclideanChartedSpace (n := n) (M := M)
  let := tangentBundleEuclideanChartedSpace (n := m) (M := N)
  let : FiberBundle (EuclideanSpace ℝ (Fin (2 * r))) C := b
  let : VectorBundle ℝ (EuclideanSpace ℝ (Fin (2 * r))) C := v
  let : T2Space (TotalSpace W C) := t2Space_fiberBundleTotal W C
  let : SecondCountableTopology (TotalSpace W C) := secondCountable_fiberBundleTotal W C
  let o : CohomologyOrientation ℤ (2 * r) C := ⟨fc, hgen, hcompat⟩
  let rational := @CohomologyOrientation.rationalization (2 * r) TM _ C _ _ _ b v o
  have hint : @compactSupportCohomologyThomIntegral ℚ _ (2 * r) TM _ C _ _ _ b v
      rational (inferInstance : T2Space TM) (2 * n) = int₀ := by rfl
  let OB := tangentHomologicalOrientation (n := n) (M := M)
  let OT := @bundleHomologicalOrientation (2 * n) (2 * r) TM _ _ _ C _ _ _ b v OB o
  let CB := @bundleTotalEuclideanChartedSpace (2 * n) (2 * r) TM _ _ C _ _ b
  let : ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + 2 * r))) (TotalSpace W C) := CB
  have hNativeThomIntegral := @compactSupportCohomologyIntegral_thomIntegral
    (2 * n) (2 * r) TM _ _ _ _ C _ _ _ b v OB o
  -- The canonical tangent generator and the actual complex frame both have sign +1.
  have hfiber (x : TM) :
      let q := VectorBundle.continuousLinearEquivAt ℝ W C x
      let β := (EuclideanSpace.basisFun (Fin (2 * r)) ℝ).toBasis.map q.symm.toLinearEquiv
      realOrientationEvaluation β β.orientation (o.fiberClass x) = 1 := by
    intro q β
    have hβ : β.orientation = h.complexRealOrientation r hr x := hframe x
    rw [show o.fiberClass x = _ from hclass x β, ← hβ]
    exact realOrientationClass_evaluation β β.orientation
  have hchart := @bundle_orientation_chart_of_unit_coordinates (2 * n) (2 * r) TM _ _ _
    C _ _ _ b v OB o
    (fun x ↦ tangentHomologicalOrientation_chart x x (mem_chart_source _ x)) hfiber
  -- Transport only the dimension index of these exact charts and orientation.
  let : LocallyCompactSpace TN :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin (2 * m))) TN
  let : RegularSpace TN := inferInstance
  let ON := tangentHomologicalOrientation (n := m) (M := N)
  have htangent : ChartOrientationNormalized ON :=
    fun y ↦ tangentHomologicalOrientation_chart y y (mem_chart_source _ y)
  let : ChartedSpace (EuclideanSpace ℝ (Fin (2 * m))) (TotalSpace W C) := hdim ▸ CB
  let O : HomologicalOrientation (2 * m) (TotalSpace W C) := hdim ▸ OT
  let c : TotalSpace W C → OpenPartialHomeomorph (TotalSpace W C)
      (EuclideanSpace ℝ (Fin (2 * m))) := chartAt (EuclideanSpace ℝ (Fin (2 * m)))
  have hnorm₀ : @ChartOrientationNormalized (2 * n + 2 * r) (TotalSpace W C) _ _ CB OT :=
    hchart
  have hnorm : ChartOrientationNormalized O :=
    ChartOrientationNormalized.transport hdim CB OT hnorm₀
  let d : EuclideanSpace ℝ (Fin (2 * n + 2 * r)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (2 * m)) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hdim)).toContinuousLinearEquiv
  let a := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 2 * n) (m := 2 * r)
  let B : ((E × E) × (V × V)) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * m)) :=
    ((tangentModelCoordinateEquiv n).prodCongr
      (tangentModelCoordinateEquiv r)).trans (a.symm.trans d)
  have hcv (z w : TotalSpace W C) : c z w = B (cD (H z) (H w)) := by
    rw [show c z w = d (@chartAt (EuclideanSpace ℝ (Fin (2 * n + 2 * r))) _
      (TotalSpace W C) _ CB z w) from
        chart_transport_apply (2 * n + 2 * r) (2 * m) hdim CB z w]
    change d (a.symm (chartAt (ModelProd (EuclideanSpace ℝ (Fin (2 * n))) W) z w)) = _
    exact congrArg (fun p ↦ d (a.symm p)) ((hcharts z).1 w)
  have hci (z : TotalSpace W C) (p : EuclideanSpace ℝ (Fin (2 * m))) :
      H ((c z).symm p) = (cD (H z)).symm (B.symm p) := by
    rw [show (c z).symm p =
      (@chartAt (EuclideanSpace ℝ (Fin (2 * n + 2 * r))) _ (TotalSpace W C) _ CB z).symm
        (d.symm p) from
          chart_transport_symm (2 * n + 2 * r) (2 * m) hdim CB z p]
    change H ((chartAt (ModelProd (EuclideanSpace ℝ (Fin (2 * n))) W) z).symm
      (a (d.symm p))) = _
    exact (hcharts z).2 (a (d.symm p))
  let G : C(TotalSpace W C, TN) := (tangentEmbeddingTubularMap f hf S T).comp
    ⟨ComplexBundle.nativeModelTotalHomeomorph C W,
      (ComplexBundle.nativeModelTotalHomeomorph C W).continuous⟩
  have hG : IsOpenEmbedding G := (isOpenEmbedding_tangentEmbeddingTubularMap f hf S T).comp
    (ComplexBundle.nativeModelTotalHomeomorph C W).isOpenEmbedding
  have hmap (x : TotalSpace W C) : G x =
      T.totalMap (smoothTangentMap f) (isImmersion_smoothTangentMap f hf)
        ((S.totalHomeomorph f hf).symm (H x)) := rfl
  let zero (z : TM) : TotalSpace W C := ⟨z, 0⟩
  have hpath (z : TotalSpace W C) : ∃ y ∈ Set.range zero, Joined y z :=
    ⟨zero z.proj, ⟨z.proj, rfl⟩, (PathConnectedSpace.joined (0 : C z.proj) z.snd).map
      (FiberBundle.continuous_totalSpaceMk W C z.proj)⟩
  have hOrientation := homologicalOrientation_eq_openPullback_of_derivative O ON G hG
    (Set.range zero) hpath hnorm htangent
  -- In these charts, use the same normalized tube derivative and its determinant-square sign.
  have hder (z : TM) : HasPositiveChartDerivative (n := 2 * m) G (zero z) := by
    let w₀ : TotalSpace W C := ⟨z, 0⟩
    let wD : TotalSpace (V × V) (νP ×ᵇ νP) := ⟨z, 0⟩
    have hH0 : H w₀ = wD := by
      change (⟨z, complexificationReIm (ν z.proj) 0⟩ : TotalSpace (V × V) (νP ×ᵇ νP)) = _
      rw [map_zero]
      rfl
    have hp : c w₀ w₀ = B (cD wD wD) := by rw [hcv, hH0]
    have hc (p : EuclideanSpace ℝ (Fin (2 * m))) :
        H ((c w₀).symm p) = (cD wD).symm (B.symm p) := (hci w₀ p).trans (by rw [hH0])
    exact exists_interleaved_tube_derivative hnm
      (X := TotalSpace W C) f hf S T z w₀ H hH0 G hmap hp hc
  -- Orientation agrees at fiber zero and hence along every original fiber.
  have hOP : O = homologicalOrientationOpenPullback ON G hG :=
    hOrientation (fun x hx ↦ Exists.elim hx (fun z hz ↦ hz ▸ hder z))
  -- Apply the existing normalized Thom inverse and open-extension integration theorems.
  have hIntegral (a : compactSupportCohomology ℚ (TotalSpace W C) (2 * n + 2 * r)) :
      compactSupportCohomologyIntegral OB (int₀ a) =
        compactSupportCohomologyIntegral ON
          (compactSupportCohomologyOpenExtension ℚ G hG (2 * m)
            ((eqToIso (congrArg (compactSupportCohomology ℚ (TotalSpace W C)) hdim)).hom a)) := by
    exact (congrArg (fun m ↦ compactSupportCohomologyIntegral OB (m a)) hint.symm).trans
      ((hNativeThomIntegral a).trans (integral_transport_openExtension hdim CB OT ON G hG hOP a))
  -- Finally cancel the actual native-to-Unit homeomorphism in compact-support cohomology.
  let J := ComplexBundle.nativeModelTotalHomeomorph C W
  let τ := tangentEmbeddingTubularMap f hf S T
  let hτ := isOpenEmbedding_tangentEmbeddingTubularMap f hf S T
  let : T2Space (TotalSpace Unit C) := hτ.isEmbedding.t2Space
  have hUnitIntegral (a : compactSupportCohomology ℚ (TotalSpace Unit C) (2 * n + 2 * r)) :
      compactSupportCohomologyIntegral OB
        (h.supportedComplexCohomologyThomIntegral r hr (2 * n) a) =
      compactSupportCohomologyIntegral ON
        (compactSupportCohomologyOpenExtension ℚ τ hτ (2 * m)
          ((eqToIso (congrArg (compactSupportCohomology ℚ (TotalSpace Unit C)) hdim)).hom a)) := by
    let pull := compactSupportCohomologyHomeomorphPullback ℚ J (2 * n + 2 * r)
    have hc := openExtension_transport_homeomorphPullback J τ hτ hdim a
    change compactSupportCohomologyIntegral OB (int₀ (pull a)) = _
    exact (hIntegral (pull a)).trans (congrArg (compactSupportCohomologyIntegral ON) hc)
  exact hUnitIntegral a₀

end AtiyahSinger
