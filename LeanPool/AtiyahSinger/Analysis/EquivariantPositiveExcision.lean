/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.EquivariantAnalyticIndex
public import LeanPool.AtiyahSinger.Analysis.EquivariantOpenLocalizedRepresentative
public import LeanPool.AtiyahSinger.Analysis.EquivariantRelativeAnalyticComparison
public import LeanPool.AtiyahSinger.Analysis.EquivariantRelativeExcisionClass
public import LeanPool.AtiyahSinger.Geometry.EquivariantCotangentActionContinuity
public import LeanPool.AtiyahSinger.Geometry.EquivariantNativeRelativeExtension
public import LeanPool.AtiyahSinger.Geometry.DiffeomorphBundlePullback
public import LeanPool.AtiyahSinger.Geometry.OpenCotangent
public import LeanPool.AtiyahSinger.Geometry.OpenEmbeddingBundleIso
public import LeanPool.AtiyahSinger.Geometry.SmoothEquivariantPullback
public import LeanPool.AtiyahSinger.Topology.EquivariantControlledOpenClass
public import LeanPool.AtiyahSinger.Topology.EquivariantPullbackTransport

/-!
# Positive-dimensional equivariant analytic excision

Public module ID: M0553.

An arbitrary common-open class is localized in the original compact ambient manifold.
One finite quantization and one specified relative extension supply the same
kernel comparison and the same controlled K class on the second compact manifold.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle TopologicalSpace Topology MeasureTheory
open scoped Manifold ContDiff Pointwise


variable {VG G : Type*} [NormedAddCommGroup VG] [NormedSpace ℝ VG]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace VG G]
  [LieGroup 𝓘(ℝ, VG) ∞ G] [CompactSpace G] [T2Space G]
  [FiniteDimensional ℝ VG] [MeasurableSpace G] [BorelSpace G]
  {n : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ N]
  [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M]
  [T2Space N] [SecondCountableTopology N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N]
  [MulAction G M] [ContinuousSMul G M]
  [ContMDiffSMul 𝓘(ℝ, VG) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G M]
  [MulAction G N] [ContinuousSMul G N]
  [ContMDiffSMul 𝓘(ℝ, VG) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G N]

attribute [local instance] isFiniteRank_pullback t2Space_cotangent
  locallyCompactSpace_cotangent

omit [IsTopologicalGroup G] [LieGroup 𝓘(ℝ, VG) ∞ G] [CompactSpace G] [T2Space G]
  [FiniteDimensional ℝ VG] [MeasurableSpace G] [BorelSpace G] [T2Space M]
  [SecondCountableTopology M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [ContinuousSMul G M] in
private theorem cotangentZeroSection_smul (a : G) (x : M) :
    letI := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    a • cotangentZeroSection x =
      (cotangentZeroSection (a • x) : CotangentTotalSpace (n := n) (M := M)) := by
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
  apply TotalSpace.ext rfl
  exact heq_of_eq (ContinuousLinearMap.zero_comp _)

private def HasSaturatedRelativeQuantization (E F : SmoothFiniteComplexBundle (n := n) M)
    (s : homogeneousGlobalSymbolSpace (n := n) (r := E.rank) (q := F.rank) E.Fiber F.Fiber 0)
    (c : ∀ x, E.Fiber x →L[ℂ] F.Fiber x) (K : Set M) (U : Opens M)
    (g : SmoothCotangentMetric (n := n) (M := M)) : Prop :=
  ∃ L : Set M, IsCompact L ∧ K ⊆ L ∧ L ⊆ U ∧
    (∀ (a : G) (x : M), a • x ∈ L ↔ x ∈ L) ∧
    ∃ (count : ℕ) (P : Fin count → PseudodifferentialPiece
      (n := n) (r := E.rank) (q := F.rank) E.Fiber F.Fiber 0),
      (∀ j, (P j).chart.symm ''
        (tsupport (P j).input.cutoff ∪ tsupport (P j).output.cutoff) ⊆ L) ∧
      (∀ x ξ, 1 ≤ g.length x ξ → (∑ j, (P j).globalSymbol).val x ξ + c x = s.val x ξ) ∧
      HasSectionOperatorSupport L (∑ j, (P j).toLinearMap)

omit [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private theorem exists_saturatedRelativeQuantization (E F : SmoothFiniteComplexBundle (n := n) M)
    (s : homogeneousGlobalSymbolSpace (n := n) (r := E.rank) (q := F.rank) E.Fiber F.Fiber 0)
    (c : ∀ x, E.Fiber x →L[ℂ] F.Fiber x)
    (hc : IsSmoothBundleMap (n := n) (r := E.rank) (q := F.rank) (fun x ↦ (c x).toLinearMap))
    (K : Set M) (U : Opens M) (hK : IsCompact K) (hKU : K ⊆ U)
    (hUi : ∀ (a : G) (x : M), a • x ∈ U ↔ x ∈ U)
    (hsext : ∀ x ∉ K, ∀ ξ, s.val x ξ = c x)
    (g : SmoothCotangentMetric (n := n) (M := M)) :
    HasSaturatedRelativeQuantization (G := G) E F s c K U g := by
  obtain ⟨q, _, hqprincipal, count, P, hPq, L₀, hL₀, hKL₀, hL₀U,
    hPpieces, hPsupport, _⟩ := exists_relative_quantization_pieces E F s c hc
      K hK hsext U U.isOpen hKU g
  let L := (Set.univ : Set G) • L₀
  obtain ⟨hL, hL₀L, hLi⟩ := compact_saturation_properties (G := G) L₀ hL₀
  have hLU : L ⊆ U := by
    rintro _ ⟨a, _, x, hx, rfl⟩
    exact (hUi a x).mpr (hL₀U hx)
  refine ⟨L, hL, hKL₀.trans hL₀L, hLU, hLi, count, P, fun j ↦ (hPpieces j).trans hL₀L,
    ?_, ⟨fun u ↦ (hPsupport.1 u).trans hL₀L, fun u hu ↦ hPsupport.2 u (hu.mono_right hL₀L)⟩⟩
  intro x ξ hξ
  rw [hPq]
  exact hqprincipal x ξ hξ

private def HasEquivariantPositiveExcisionFromGeometry
    (U : Opens M) (V : Opens N)
    [MulAction G U] [ContinuousSMul G U]
    [ContMDiffSMul 𝓘(ℝ, VG) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G U]
    [MulAction G V]
    (hU : ∀ (g : G) (x : U), ((g • x : U) : M) = g • x.val)
    (hV : ∀ (g : G) (x : V), ((g • x : V) : N) = g • x.val)
    (_hUi : ∀ (g : G) (x : M), g • x ∈ U ↔ x ∈ U)
    (e : U ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ V)
    (he : ∀ (g : G) (x : U), (e (g • x)).val = g • (e x).val) : Prop :=
    letI := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    letI :=
      continuousSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    letI := smoothCotangentMulAction (n := n) (G := G) (M := N) 𝓘(ℝ, VG)
    letI :=
      continuousSMul_smoothCotangent (n := n) (G := G) (M := N) 𝓘(ℝ, VG)
    letI := smoothCotangentMulAction (n := n) (G := G) (M := U) 𝓘(ℝ, VG)
    letI :=
      continuousSMul_smoothCotangent (n := n) (G := G) (M := U) 𝓘(ℝ, VG)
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
      (a : EquivariantSupportTripleKZero G (CotangentTotalSpace (n := n) (M := U)))
      (A : EquivariantSupportBundleTriple G (CotangentTotalSpace (n := n) (M := M)))
      (hArange : A.1.datum.control ⊆ Set.range f)
      (_hAclass : (A.openRestrict f (isOpenEmbedding_cotangentOpenInclusion U)
        hfg hArange).kZeroClass = a)
      (K : Set M) (hK : IsCompact K) (_hKU : K ⊆ U)
      (hKi : ∀ (g : G) (x : M), g • x ∈ K ↔ x ∈ K)
      (ρ : FiniteContinuousRepresentation G)
      (hT : IsSmoothComplexBundle (n := n) (r := ρ.dimension)
        (Bundle.Trivial M (EuclideanSpace ℂ (Fin ρ.dimension)))),
      letI := hT
      let T := Bundle.Trivial M (EuclideanSpace ℂ (Fin ρ.dimension))
      letI := modelTopology (EuclideanSpace ℂ (Fin ρ.dimension)) T
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin ρ.dimension)) T
      ∀ (σE : EquivariantStructure G T)
        (_hσE : σE.IsSmooth (n := n) (r := ρ.dimension) 𝓘(ℝ, VG))
        (_hσEvalue : ∀ (g : G) (x : M) (v : T x), σE.linearMap g x v =
          (EuclideanSpace.equiv (Fin ρ.dimension) ℂ).symm
            (ρ.representation g ((EuclideanSpace.equiv (Fin ρ.dimension) ℂ) v)))
        (F : SmoothFiniteComplexBundle (n := n) M) (hF : F.rank = ρ.dimension),
        letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
        letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
        ∀ (σF : EquivariantStructure G F.Fiber)
          (_hσF : σF.IsSmooth (n := n) (r := F.rank) 𝓘(ℝ, VG))
          (c : Hom T F.Fiber)
          (_hc : IsSmoothBundleMap (n := n) (r := ρ.dimension) (q := F.rank) c.linearMap)
          (_hcg : c.IsEquivariant σE σF) (_hcext : ∀ x ∉ K, Function.Bijective (c.linearMap x))
          (s : homogeneousGlobalSymbolSpace (n := n) (r := ρ.dimension) (q := F.rank) T F.Fiber 0)
          (_hs : IsEllipticGlobalSymbol T F.Fiber s.val)
          (_hsg : ∀ (g : G) (x : M) (ξ : CotangentFiber (n := n) x), ξ ≠ 0 →
            equivariantGlobalSymbolLinearMap 𝓘(ℝ, VG) σE σF g s.val x ξ = s.val x ξ)
          (_hsext : ∀ x ∉ K, ∀ ξ v, s.val x ξ v = c.linearMap x v)
          (b : CompactSupportTriple
            ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ T)
            ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ F.Fiber))
          (_hbcontrol : b.control = cotangentZeroSection '' K)
          (_hbboundary : ∀ (z : (b.controlᶜ : Set (CotangentTotalSpace (n := n) (M := M))))
            (v : T z.val.proj), b.boundary.linearEquiv z v = s.val z.val.proj z.val.snd v)
          (hb : b.IsEquivariant (σE.pullback cotangentProjection (fun _ _ ↦ rfl))
            (σF.pullback cotangentProjection (fun _ _ ↦ rfl)))
          (hbrange : b.control ⊆ Set.range f)
          (_hbclass : ((EquivariantSupportBundleTriple.ofBoundary
            ((FiniteBundle.ofFamily T).pullback cotangentProjection)
            ((FiniteBundle.ofFamily F.Fiber).pullback cotangentProjection) b
            (σE.pullback cotangentProjection (fun _ _ ↦ rfl))
            (σF.pullback cotangentProjection (fun _ _ ↦ rfl)) hb).openRestrict
            f (isOpenEmbedding_cotangentOpenInclusion U) hfg hbrange).kZeroClass =
            (A.openRestrict f (isOpenEmbedding_cotangentOpenInclusion U) hfg hArange).kZeroClass),
      let E : SmoothFiniteComplexBundle (n := n) M := { rank := ρ.dimension, Fiber := T }
      let cL (x : M) : E.Fiber x →L[ℂ] F.Fiber x := (c.linearMap x).toContinuousLinearMap
      ∀ (g₀ : SmoothCotangentMetric (n := n) (M := M))
        (L : Set M) (hL : IsCompact L) (hKL : K ⊆ L) (hLU : L ⊆ U)
        (_hLi : ∀ (a : G) (x : M), a • x ∈ L ↔ x ∈ L)
        (k₀ : ℕ) (P : Fin k₀ → PseudodifferentialPiece
          (n := n) (r := E.rank) (q := F.rank) E.Fiber F.Fiber 0)
        (_hpieces : ∀ j, (P j).chart.symm ''
          (tsupport (P j).input.cutoff ∪ tsupport (P j).output.cutoff) ⊆ L)
        (_hprincipal : ∀ x ξ, 1 ≤ g₀.length x ξ →
          (∑ j, (P j).globalSymbol).val x ξ + cL x = s.val x ξ)
        (_hsupport : HasSectionOperatorSupport L (∑ j, (P j).toLinearMap))
        (μ : Measure M) (hμ : IsSmoothPositiveMeasure (n := n) μ)
        (_hμi : ∀ a : G, Measure.map (fun x : M ↦ a • x) μ = μ),
        letI := hμ
        ∀ (h : SmoothHermitianMetric (n := n) (r := ρ.dimension) T)
          (_hhi : ∀ (a : G) (x : M) (v w : T x),
            h.pairing (a • x) (σE.linearMap a x v) (σE.linearMap a x w) = h.pairing x v w)
          (k : SmoothHermitianMetric (n := n) (r := F.rank) F.Fiber)
          (_hki : ∀ (a : G) (x : M) (v w : F.Fiber x),
            k.pairing (a • x) (σF.linearMap a x v) (σF.linearMap a x w) = k.pairing x v w)
          (_targetData : HasEquivariantNativeRelativeExcisionData (VG := VG)
            ρ hT F hF U V hU hV e he
            K L hK hL hKL hLU hKi μ),
      equivariantAnalyticIndexMap (VG := VG) (G := G) (M := M)
          (equivariantSupportTripleKZeroOpenPushforward f
            (isOpenEmbedding_cotangentOpenInclusion U) hfg a) =
        equivariantAnalyticIndexMap (VG := VG) (G := G) (M := N)
          (equivariantSupportTripleKZeroOpenPushforward g
            ((isOpenEmbedding_cotangentOpenInclusion V).comp
              (cotangentDiffeomorph e).isOpenEmbedding) hgg a)

private theorem equivariantAnalyticIndexMap_open_excision_of_geometry
    (U : Opens M) (V : Opens N)
    [MulAction G U] [ContinuousSMul G U]
    [ContMDiffSMul 𝓘(ℝ, VG) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G U]
    [MulAction G V]
    (hU : ∀ (g : G) (x : U), ((g • x : U) : M) = g • x.val)
    (hV : ∀ (g : G) (x : V), ((g • x : V) : N) = g • x.val)
    (hUi : ∀ (g : G) (x : M), g • x ∈ U ↔ x ∈ U)
    (e : U ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ V)
    (he : ∀ (g : G) (x : U), (e (g • x)).val = g • (e x).val) :
    HasEquivariantPositiveExcisionFromGeometry (VG := VG) U V hU hV hUi e he := by
  delta HasEquivariantPositiveExcisionFromGeometry
  classical
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
  let :=
    continuousSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
  let := smoothCotangentMulAction (n := n) (G := G) (M := N) 𝓘(ℝ, VG)
  let :=
    continuousSMul_smoothCotangent (n := n) (G := G) (M := N) 𝓘(ℝ, VG)
  let := smoothCotangentMulAction (n := n) (G := G) (M := U) 𝓘(ℝ, VG)
  let :=
    continuousSMul_smoothCotangent (n := n) (G := G) (M := U) 𝓘(ℝ, VG)
  intro f g hfg hgg a A hArange hAclass K hK hKU hKi ρ hT T
  let := hT
  let := modelTopology (EuclideanSpace ℂ (Fin ρ.dimension)) T
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin ρ.dimension)) T
  intro σE hσE hσEvalue F hF
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  intro σF hσF c hc hcg hcext s hs hsg hsext b hbcontrol hbboundary hb hbrange hbclass
    E cL g₀ L hL hKL hLU hLi k₀ P hpieces hprincipal hsupport μ hμ hμi
  let := hμ
  intro h hhi k hki targetData
  let IG := 𝓘(ℝ, VG)
  let X := CotangentTotalSpace (n := n) (M := U)
  let Y := CotangentTotalSpace (n := n) (M := M)
  let Z := CotangentTotalSpace (n := n) (M := N)
  have hf : IsOpenEmbedding f := isOpenEmbedding_cotangentOpenInclusion U
  have hg : IsOpenEmbedding g := (isOpenEmbedding_cotangentOpenInclusion V).comp
    (cotangentDiffeomorph e).isOpenEmbedding
  obtain ⟨E', F', _hE', _hF', α, β, hα, hβ, d, hd, hcd, hdext,
      h', k', ν, hν, W, hLW, hWV, hαmetric, hβmetric, hmeasure,
      τE, τF, hτE, hτF, hαg, hβg, hdg⟩ :=
    targetData σE σF hσE hσF hσEvalue c hc hcg hcext h k
  let := hν
  let := modelTopology (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let j : C(U, N) := (ContinuousMap.subtypeVal (V : Set N)).comp ⟨e, e.continuous⟩
  let LU : Set U := (Subtype.val : U → M) ⁻¹' L
  let LN : Set N := j '' LU
  have hLUc : IsCompact LU := Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
    hL (fun x hx ↦ ⟨⟨x, hLU hx⟩, rfl⟩)
  have hLN : IsCompact LN := hLUc.image j.continuous
  have hLNV : LN ⊆ V := by
    rintro _ ⟨x, _, rfl⟩
    exact (e x).property
  have hpreimage : e ⁻¹' ((Subtype.val : V → N) ⁻¹' LN) = LU := by
    ext x
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact (e.injective (Subtype.ext hxy)) ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hμν : MeasureTheory.Measure.map e
      ((μ.comap (Subtype.val : U → M)).restrict LU) =
      (ν.comap (Subtype.val : V → N)).restrict ((Subtype.val : V → N) ⁻¹' LN) := by
    have hsub : ((Subtype.val : V → N) ⁻¹' LN) ⊆
        ((Subtype.val : V → N) ⁻¹' (W : Set N)) := fun _ hx ↦ hLW hx
    have hm := congrArg (fun m : MeasureTheory.Measure V ↦
      m.restrict ((Subtype.val : V → N) ⁻¹' LN)) hmeasure
    rw [MeasureTheory.Measure.restrict_restrict_of_subset hsub,
      MeasureTheory.Measure.restrict_restrict_of_subset hsub,
      MeasureTheory.Measure.restrict_map e.continuous.measurable
        (hLN.isClosed.measurableSet.preimage continuous_subtype_val.measurable), hpreimage] at hm
    exact hm.symm
  obtain ⟨t, ht, htg, hindex, hst, _htext, B, hBcontrol, hBboundary, hB⟩ :=
    exists_equivariant_relative_analytic_comparison E F E' F' U V e L LN hL hLN
      hLU hLNV hpreimage α hα β hβ ν μ cL hc d hd hcd IG σE σF τE τF
      hσE hσF hτE hτF hU he hgg hcg hdg hαg hβg s hs hsg
      (fun x hx ↦ hsext x (fun h ↦ hx (hKL h)))
      (fun x hx ↦ hcext x (fun h ↦ hx (hKL h)))
      (fun y hy ↦ hdext y (fun ⟨x, hx, hxy⟩ ↦ hy ⟨x, hKL hx, hxy⟩))
      g₀ k₀ P hpieces hprincipal hsupport h k h' k'
      (fun x hx ↦ hαmetric x (hLW ⟨x, hx, rfl⟩))
      (fun x hx ↦ hβmetric x (hLW ⟨x, hx, rfl⟩)) hhi hki hμi hLi hμν
  -- Enlarge only the raw source control to the same finite-piece support before comparing classes.
  let pM : C(Y, M) := cotangentProjection
  let pN : C(Z, N) := cotangentProjection
  let C : Set Y := cotangentZeroSection '' L
  have hC : IsCompact C := hL.image continuous_cotangentZeroSection
  have hbC : b.control ⊆ C := by rw [hbcontrol]; exact Set.image_mono hKL
  have hCi (a : G) (z : Y) : a • z ∈ C ↔ z ∈ C := by
    constructor
    · rintro ⟨x, hx, hxz⟩
      refine ⟨a⁻¹ • x, (hLi a⁻¹ x).mpr hx, ?_⟩
      rw [← cotangentZeroSection_smul (VG := VG), hxz, inv_smul_smul]
    · rintro ⟨x, hx, rfl⟩
      exact ⟨a • x, (hLi a x).mpr hx, (cotangentZeroSection_smul (VG := VG) a x).symm⟩
  let bL := b.enlarge C hC hbC
  have hbL := hb.enlarge C hC hbC hCi
  have hbLboundary (z : (bL.controlᶜ : Set Y)) (v : E.Fiber z.val.proj) :
      bL.boundary.linearEquiv z v = s.val z.val.proj z.val.snd v :=
    (b.enlarge_apply C hC hbC z v).trans (hbboundary _ v)
  let bM := EquivariantSupportBundleTriple.ofBoundary
    ((FiniteBundle.ofFamily E.Fiber).pullback pM)
    ((FiniteBundle.ofFamily F.Fiber).pullback pM) b
    (σE.pullback pM (fun _ _ ↦ rfl)) (σF.pullback pM (fun _ _ ↦ rfl)) hb
  let bLM := EquivariantSupportBundleTriple.ofBoundary
    ((FiniteBundle.ofFamily E.Fiber).pullback pM)
    ((FiniteBundle.ofFamily F.Fiber).pullback pM) bL
    (σE.pullback pM (fun _ _ ↦ rfl)) (σF.pullback pM (fun _ _ ↦ rfl)) hbL
  have hCrange : C ⊆ Set.range f := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨cotangentZeroSection (⟨x, hLU hx⟩ : U), rfl⟩
  have hLclass : (bLM.openRestrict f hf hfg hCrange).kZeroClass = a := by
    have hh := bLM.kZeroClass_openRestrict_eq_of_boundary bM f hf hfg C hC hCi
      (Set.Subset.refl _) hbC hCrange (Iso.refl _) (Iso.refl _)
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      (fun z hz v ↦ b.enlarge_apply C hC hbC ⟨z, hz⟩ v)
    exact hh.trans (hbclass.trans hAclass)
  obtain ⟨hr, hBclass⟩ :=
    CompactSupportTriple.kZeroClass_eq_openPushforward_restrict_of_transport
      E F E' F' U V hU e α β hα hβ L hLU s.val t.val hst
      hfg hgg σE σF τE τF hαg hβg bL B hbL hB rfl hBcontrol hbLboundary hBboundary
  let bN := EquivariantSupportBundleTriple.ofBoundary
    ((FiniteBundle.ofFamily E'.Fiber).pullback pN)
    ((FiniteBundle.ofFamily F'.Fiber).pullback pN) B
    (τE.pullback pN (fun _ _ ↦ rfl)) (τF.pullback pN (fun _ _ ↦ rfl)) hB
  have hBK : bN.kZeroClass = equivariantSupportTripleKZeroOpenPushforward g hg hgg a := by
    exact hBclass.trans (congrArg (equivariantSupportTripleKZeroOpenPushforward g hg hgg)
      hLclass)
  have hbMK : bM.kZeroClass = equivariantSupportTripleKZeroOpenPushforward f hf hfg a := by
    have hh := equivariantSupportTripleKZeroOpenPushforward_class f hf hfg bM hbrange
    exact hh.symm.trans (congrArg (equivariantSupportTripleKZeroOpenPushforward f hf hfg)
      (hbclass.trans hAclass))
  have hbSymbol := b.kZeroClass_eq_equivariantHomogeneousSymbolKClass IG E F σE σF
    0 s hs hsg hb (by rw [hbcontrol]; rintro _ ⟨x, _, rfl⟩; rfl) hbboundary
  have hBSymbol := B.kZeroClass_eq_equivariantHomogeneousSymbolKClass IG E' F' τE τF
    0 t ht htg hB (by rw [hBcontrol]; rintro _ ⟨x, _, rfl⟩; rfl) hBboundary
  -- Evaluate the two classes via their exact symbol equalities.
  have hM := equivariantAnalyticIndexMap_symbol σE σF hσE hσF s hs hsg
  have hN := equivariantAnalyticIndexMap_symbol τE τF hτE hτF t ht htg
  have hMClass := congrArg (equivariantAnalyticIndexMap (VG := VG) (G := G) (M := M))
    (hbMK.symm.trans hbSymbol)
  have hNClass := congrArg (equivariantAnalyticIndexMap (VG := VG) (G := G) (M := N))
    (hBK.symm.trans hBSymbol)
  exact hMClass.trans (hM.trans (hindex.trans (hNClass.trans hN).symm))



private theorem equivariantAnalyticIndexMap_open_excision_of_native_symbol
    (U : Opens M) (V : Opens N)
    [MulAction G U] [ContinuousSMul G U]
    [ContMDiffSMul 𝓘(ℝ, VG) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G U]
    [MulAction G V] [ContinuousSMul G V]
    [ContMDiffSMul 𝓘(ℝ, VG) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G V]
    (hU : ∀ (g : G) (x : U), ((g • x : U) : M) = g • x.val)
    (hV : ∀ (g : G) (x : V), ((g • x : V) : N) = g • x.val)
    (hUi : ∀ (g : G) (x : M), g • x ∈ U ↔ x ∈ U)
    (e : U ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ V)
    (he : ∀ (g : G) (x : U), (e (g • x)).val = g • (e x).val) :
    letI := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    letI :=
      continuousSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    letI := smoothCotangentMulAction (n := n) (G := G) (M := N) 𝓘(ℝ, VG)
    letI :=
      continuousSMul_smoothCotangent (n := n) (G := G) (M := N) 𝓘(ℝ, VG)
    letI := smoothCotangentMulAction (n := n) (G := G) (M := U) 𝓘(ℝ, VG)
    letI :=
      continuousSMul_smoothCotangent (n := n) (G := G) (M := U) 𝓘(ℝ, VG)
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
      (a : EquivariantSupportTripleKZero G (CotangentTotalSpace (n := n) (M := U)))
      (A : EquivariantSupportBundleTriple G (CotangentTotalSpace (n := n) (M := M)))
      (hArange : A.1.datum.control ⊆ Set.range f)
      (_hAclass : (A.openRestrict f (isOpenEmbedding_cotangentOpenInclusion U)
        hfg hArange).kZeroClass = a)
      (K : Set M) (_hK : IsCompact K) (_hKU : K ⊆ U)
      (_hKi : ∀ (g : G) (x : M), g • x ∈ K ↔ x ∈ K)
      (ρ : FiniteContinuousRepresentation G)
      (hT : IsSmoothComplexBundle (n := n) (r := ρ.dimension)
        (Bundle.Trivial M (EuclideanSpace ℂ (Fin ρ.dimension)))),
      letI := hT
      let T := Bundle.Trivial M (EuclideanSpace ℂ (Fin ρ.dimension))
      letI := modelTopology (EuclideanSpace ℂ (Fin ρ.dimension)) T
      letI := isFiniteRank_model (EuclideanSpace ℂ (Fin ρ.dimension)) T
      ∀ (σE : EquivariantStructure G T)
        (_hσE : σE.IsSmooth (n := n) (r := ρ.dimension) 𝓘(ℝ, VG))
        (_hσEvalue : ∀ (g : G) (x : M) (v : T x), σE.linearMap g x v =
          (EuclideanSpace.equiv (Fin ρ.dimension) ℂ).symm
            (ρ.representation g ((EuclideanSpace.equiv (Fin ρ.dimension) ℂ) v)))
        (F : SmoothFiniteComplexBundle (n := n) M) (_hF : F.rank = ρ.dimension),
        letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
        letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
        ∀ (σF : EquivariantStructure G F.Fiber)
          (_hσF : σF.IsSmooth (n := n) (r := F.rank) 𝓘(ℝ, VG))
          (c : Hom T F.Fiber)
          (_hc : IsSmoothBundleMap (n := n) (r := ρ.dimension) (q := F.rank) c.linearMap)
          (_hcg : c.IsEquivariant σE σF) (_hcext : ∀ x ∉ K, Function.Bijective (c.linearMap x))
          (s : homogeneousGlobalSymbolSpace (n := n) (r := ρ.dimension) (q := F.rank) T F.Fiber 0)
          (_hs : IsEllipticGlobalSymbol T F.Fiber s.val)
          (_hsg : ∀ (g : G) (x : M) (ξ : CotangentFiber (n := n) x), ξ ≠ 0 →
            equivariantGlobalSymbolLinearMap 𝓘(ℝ, VG) σE σF g s.val x ξ = s.val x ξ)
          (_hsext : ∀ x ∉ K, ∀ ξ v, s.val x ξ v = c.linearMap x v)
          (b : CompactSupportTriple
            ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ T)
            ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ F.Fiber))
          (_hbcontrol : b.control = cotangentZeroSection '' K)
          (_hbboundary : ∀ (z : (b.controlᶜ : Set (CotangentTotalSpace (n := n) (M := M))))
            (v : T z.val.proj), b.boundary.linearEquiv z v = s.val z.val.proj z.val.snd v)
          (hb : b.IsEquivariant (σE.pullback cotangentProjection (fun _ _ ↦ rfl))
            (σF.pullback cotangentProjection (fun _ _ ↦ rfl)))
          (hbrange : b.control ⊆ Set.range f)
          (_hbclass : ((EquivariantSupportBundleTriple.ofBoundary
            ((FiniteBundle.ofFamily T).pullback cotangentProjection)
            ((FiniteBundle.ofFamily F.Fiber).pullback cotangentProjection) b
            (σE.pullback cotangentProjection (fun _ _ ↦ rfl))
            (σF.pullback cotangentProjection (fun _ _ ↦ rfl)) hb).openRestrict
            f (isOpenEmbedding_cotangentOpenInclusion U) hfg hbrange).kZeroClass =
            (A.openRestrict f (isOpenEmbedding_cotangentOpenInclusion U) hfg hArange).kZeroClass),
      equivariantAnalyticIndexMap (VG := VG) (G := G) (M := M)
          (equivariantSupportTripleKZeroOpenPushforward f
            (isOpenEmbedding_cotangentOpenInclusion U) hfg a) =
        equivariantAnalyticIndexMap (VG := VG) (G := G) (M := N)
          (equivariantSupportTripleKZeroOpenPushforward g
            ((isOpenEmbedding_cotangentOpenInclusion V).comp
              (cotangentDiffeomorph e).isOpenEmbedding) hgg a) := by
  classical
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
  let :=
    continuousSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
  let := smoothCotangentMulAction (n := n) (G := G) (M := N) 𝓘(ℝ, VG)
  let :=
    continuousSMul_smoothCotangent (n := n) (G := G) (M := N) 𝓘(ℝ, VG)
  let := smoothCotangentMulAction (n := n) (G := G) (M := U) 𝓘(ℝ, VG)
  let :=
    continuousSMul_smoothCotangent (n := n) (G := G) (M := U) 𝓘(ℝ, VG)
  intro f g hfg hgg a A hArange hAclass K hK hKU hKi ρ hT T
  let := hT
  let := modelTopology (EuclideanSpace ℂ (Fin ρ.dimension)) T
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin ρ.dimension)) T
  intro σE hσE hσEvalue F hF
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  intro σF hσF c hc hcg hcext s hs hsg hsext b hbcontrol hbboundary hb hbrange hbclass
  let E : SmoothFiniteComplexBundle (n := n) M := { rank := ρ.dimension, Fiber := T }
  let IG := 𝓘(ℝ, VG)
  let cL (x : M) : E.Fiber x →L[ℂ] F.Fiber x := (c.linearMap x).toContinuousLinearMap
  obtain ⟨g₀, _hg₀⟩ :=
    exists_invariant_smoothCotangentMetric (G := G) (n := n) (M := M) IG
  obtain ⟨L, hL, hKL, hLU, hLi, k₀, P, hpieces, hprincipal, hsupport⟩ :=
    exists_saturatedRelativeQuantization (G := G) E F s cL hc K U hK hKU hUi
      (fun x hx ξ ↦ ContinuousLinearMap.ext (hsext x hx ξ)) g₀
  -- The same source pairings, density and finite representation determine the target geometry.
  obtain ⟨μ, hμ, hμi⟩ := exists_invariant_smoothPositiveMeasure G IG (n := n) (M := M)
  let := hμ
  obtain ⟨h, hhi⟩ := exists_invariant_smoothHermitianMetric IG σE hσE
  obtain ⟨k, hki⟩ := exists_invariant_smoothHermitianMetric IG σF hσF
  have targetData := exists_equivariant_native_relative_excision_data (VG := VG)
    ρ hT F hF U V hU hV e he
    K L hK hL hKL hLU hKi μ
  exact equivariantAnalyticIndexMap_open_excision_of_geometry U V hU hV hUi e he
    hfg hgg a A hArange hAclass K hK hKU hKi ρ hT σE hσE hσEvalue F hF σF hσF
    c hc hcg hcext s hs hsg hsext b hbcontrol hbboundary hb hbrange hbclass
    g₀ L hL hKL hLU hLi k₀ P hpieces hprincipal hsupport μ hμ hμi h hhi k hki targetData


private theorem equivariantAnalyticIndexMap_open_excision_of_localized
    (U : Opens M) (V : Opens N)
    [MulAction G U] [ContinuousSMul G U]
    [ContMDiffSMul 𝓘(ℝ, VG) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G U]
    [MulAction G V] [ContinuousSMul G V]
    [ContMDiffSMul 𝓘(ℝ, VG) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G V]
    (hU : ∀ (g : G) (x : U), ((g • x : U) : M) = g • x.val)
    (hV : ∀ (g : G) (x : V), ((g • x : V) : N) = g • x.val)
    (hUi : ∀ (g : G) (x : M), g • x ∈ U ↔ x ∈ U)
    (e : U ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ V)
    (he : ∀ (g : G) (x : U), (e (g • x)).val = g • (e x).val) :
    letI := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    letI :=
      continuousSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    letI := smoothCotangentMulAction (n := n) (G := G) (M := N) 𝓘(ℝ, VG)
    letI :=
      continuousSMul_smoothCotangent (n := n) (G := G) (M := N) 𝓘(ℝ, VG)
    letI := smoothCotangentMulAction (n := n) (G := G) (M := U) 𝓘(ℝ, VG)
    letI :=
      continuousSMul_smoothCotangent (n := n) (G := G) (M := U) 𝓘(ℝ, VG)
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
      (a : EquivariantSupportTripleKZero G (CotangentTotalSpace (n := n) (M := U)))
      (A : EquivariantSupportBundleTriple G (CotangentTotalSpace (n := n) (M := M)))
      (hArange : A.1.datum.control ⊆ Set.range f)
      (_hAclass : (A.openRestrict f (isOpenEmbedding_cotangentOpenInclusion U)
        hfg hArange).kZeroClass = a)
      (K : Set M) (_hK : IsCompact K) (_hKU : K ⊆ U)
      (_hKi : ∀ (g : G) (x : M), g • x ∈ K ↔ x ∈ K)
      (_localized : HasLocalizedRelativeSymbol (n := n) (VG := VG) (G := G)
        K A f (isOpenEmbedding_cotangentOpenInclusion U) hfg hArange),
      equivariantAnalyticIndexMap (VG := VG) (G := G) (M := M)
          (equivariantSupportTripleKZeroOpenPushforward f
            (isOpenEmbedding_cotangentOpenInclusion U) hfg a) =
        equivariantAnalyticIndexMap (VG := VG) (G := G) (M := N)
          (equivariantSupportTripleKZeroOpenPushforward g
            ((isOpenEmbedding_cotangentOpenInclusion V).comp
              (cotangentDiffeomorph e).isOpenEmbedding) hgg a) := by
  classical
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
  let :=
    continuousSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
  let := smoothCotangentMulAction (n := n) (G := G) (M := N) 𝓘(ℝ, VG)
  let :=
    continuousSMul_smoothCotangent (n := n) (G := G) (M := N) 𝓘(ℝ, VG)
  let := smoothCotangentMulAction (n := n) (G := G) (M := U) 𝓘(ℝ, VG)
  let :=
    continuousSMul_smoothCotangent (n := n) (G := G) (M := U) 𝓘(ℝ, VG)
  intro f g hfg hgg a A hArange hAclass K hK hKU hKi localized
  obtain ⟨ρ, hT, localizedTrivial⟩ := localized
  let := hT
  let T := Bundle.Trivial M (EuclideanSpace ℂ (Fin ρ.dimension))
  let := modelTopology (EuclideanSpace ℂ (Fin ρ.dimension)) T
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin ρ.dimension)) T
  obtain ⟨σE, hσE, hσEvalue, F, hF, localizedTarget⟩ := localizedTrivial
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  obtain ⟨σF, hσF, c, hc, hcg, hcext, localizedSymbol⟩ := localizedTarget
  obtain ⟨s, hs, hsg, hsext, localizedBoundary⟩ := localizedSymbol
  obtain ⟨b, hbcontrol, hbboundary, hb, hbrange, hbclass⟩ := localizedBoundary
  exact equivariantAnalyticIndexMap_open_excision_of_native_symbol U V hU hV hUi e he
    hfg hgg a A hArange hAclass K hK hKU hKi ρ hT σE hσE hσEvalue F hF σF hσF c hc hcg
    hcext s hs hsg hsext b hbcontrol hbboundary hb hbrange hbclass


-- Localize the arbitrary class, then retain one finite correction through all comparisons.
/-- Positive-dimensional common-open extension preserves the original full analytic index. -/
theorem equivariantAnalyticIndexMap_open_excision_of_pos
    (hn : 0 < n) (U : Opens M) (V : Opens N)
    [MulAction G U] [ContinuousSMul G U]
    [ContMDiffSMul 𝓘(ℝ, VG) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G U]
    [MulAction G V] [ContinuousSMul G V]
    [ContMDiffSMul 𝓘(ℝ, VG) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G V]
    (hU : ∀ (g : G) (x : U), ((g • x : U) : M) = g • x.val)
    (hV : ∀ (g : G) (x : V), ((g • x : V) : N) = g • x.val)
    (hUi : ∀ (g : G) (x : M), g • x ∈ U ↔ x ∈ U)
    (e : U ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ V)
    (he : ∀ (g : G) (x : U), (e (g • x)).val = g • (e x).val) :
    letI := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    letI :=
      continuousSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
    letI := smoothCotangentMulAction (n := n) (G := G) (M := N) 𝓘(ℝ, VG)
    letI :=
      continuousSMul_smoothCotangent (n := n) (G := G) (M := N) 𝓘(ℝ, VG)
    letI := smoothCotangentMulAction (n := n) (G := G) (M := U) 𝓘(ℝ, VG)
    letI :=
      continuousSMul_smoothCotangent (n := n) (G := G) (M := U) 𝓘(ℝ, VG)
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
      (a : EquivariantSupportTripleKZero G (CotangentTotalSpace (n := n) (M := U))),
      equivariantAnalyticIndexMap (VG := VG) (G := G) (M := M)
          (equivariantSupportTripleKZeroOpenPushforward f
            (isOpenEmbedding_cotangentOpenInclusion U) hfg a) =
        equivariantAnalyticIndexMap (VG := VG) (G := G) (M := N)
          (equivariantSupportTripleKZeroOpenPushforward g
            ((isOpenEmbedding_cotangentOpenInclusion V).comp
              (cotangentDiffeomorph e).isOpenEmbedding) hgg a) := by
  classical
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
  let :=
    continuousSMul_smoothCotangent (n := n) (G := G) (M := M) 𝓘(ℝ, VG)
  let := smoothCotangentMulAction (n := n) (G := G) (M := N) 𝓘(ℝ, VG)
  let :=
    continuousSMul_smoothCotangent (n := n) (G := G) (M := N) 𝓘(ℝ, VG)
  let := smoothCotangentMulAction (n := n) (G := G) (M := U) 𝓘(ℝ, VG)
  let :=
    continuousSMul_smoothCotangent (n := n) (G := G) (M := U) 𝓘(ℝ, VG)
  intro f g hfg hgg a
  let IG := 𝓘(ℝ, VG)
  let X := CotangentTotalSpace (n := n) (M := U)
  let Y := CotangentTotalSpace (n := n) (M := M)
  let Z := CotangentTotalSpace (n := n) (M := N)
  have hf : IsOpenEmbedding f := isOpenEmbedding_cotangentOpenInclusion U
  have hg : IsOpenEmbedding g := (isOpenEmbedding_cotangentOpenInclusion V).comp
    (cotangentDiffeomorph e).isOpenEmbedding
  have hfrange (z : Y) : z ∈ Set.range f ↔ z.proj ∈ U := by
    constructor
    · rintro ⟨w, rfl⟩
      exact w.proj.property
    · intro hz
      exact ⟨⟨⟨z.proj, hz⟩, z.snd⟩, rfl⟩
  -- The stable extension and controlled localization preserve the arbitrary original open class.
  obtain ⟨a₀, ha₀⟩ := equivariantSupportBundleTriple_kZeroClass_surjective (G := G) (X := X) a
  obtain ⟨A, hArange, hAa⟩ := a₀.exists_openExtension f hf hfg
  have hAclass : (A.openRestrict f hf hfg hArange).kZeroClass = a :=
    ((A.openRestrict f hf hfg hArange).kZeroClass_eq_of_isStablyIsomorphic a₀ hAa).trans ha₀
  obtain ⟨K, hK, hKU, hKi, localized⟩ := exists_equivariant_localized_relative_symbol_of_open
    hn U hUi A f hf hfg hArange hfrange
  exact equivariantAnalyticIndexMap_open_excision_of_localized U V hU hV hUi e he
    hfg hgg a A hArange hAclass K hK hKU hKi localized

end AtiyahSinger
