/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.EquivariantHomogeneousSymbol
import LeanPool.AtiyahSinger.Analysis.EquivariantSymbolCovariance
import LeanPool.AtiyahSinger.Analysis.CotangentBoundarySmoothness
public import LeanPool.AtiyahSinger.Analysis.EquivariantSymbolKClass
public import LeanPool.AtiyahSinger.Analysis.OpenOperatorCoordinates
public import LeanPool.AtiyahSinger.Analysis.OperatorSymbolKClass
public import LeanPool.AtiyahSinger.Geometry.EquivariantBoundarySmoothing
public import LeanPool.AtiyahSinger.Geometry.EquivariantCotangentAction
public import LeanPool.AtiyahSinger.Geometry.CotangentEuclideanModel
public import LeanPool.AtiyahSinger.Topology.EquivariantBundlePullback
public import LeanPool.AtiyahSinger.Topology.EquivariantSupportTripleKZero
import LeanPool.AtiyahSinger.Topology.RealBundleSupport

import LeanPool.AtiyahSinger.Geometry.SmoothEquivariantPullback
public import LeanPool.AtiyahSinger.Geometry.EquivariantCotangentActionContinuity

/-!
# Smooth equivariant homogeneous boundaries on original pullback bundles

Public module ID: M0523.

A continuous equivariant isomorphism off the zero section, on the pullbacks
of two specified smooth equivariant bundles over a compact manifold, has a
smooth degree-zero homogeneous representative. The same original bundles and
actions are retained. The output is exactly the existing ellipticSymbolTriple
of the selected homogeneous function, connected to the original triple by an
actual equivariant boundary homotopy with the zero section as its control.
Their equality is in the original equivariant support group, before forgetting.

The compact group has the given finite-dimensional smooth model; the base
is Hausdorff and second countable. The supplied smooth cotangent metric is
invariant for the original inverse
differential lift. Its unit sphere is compact, but the punctured cotangent
bundle is not assumed compact. No global bound for the original inverse on
that punctured bundle is required. Neither equal ranks nor positive dimension
is assumed, and the original boundary need not already be homogeneous.

SG III.13 Lemma 13.3 and the paragraph preceding (13.7), pp.245--246, give
the ordinary homogeneous representative route; SG Appendix A, Remark A.1,
supplies ordinary smooth bundle classification; SG III.9 supplies averaging.
The equivariant homogeneous smoothing statement, fine approximation and
boundary smoothing arguments are project supplements to these sources.
This is a fixed-bundle theorem, not realization of every equivariant K class
on one pair of globally fixed-rank smooth bundles. The proof smooths the original
boundary, extends its restriction to the invariant unit cosphere, and constructs
a positive radial cylinder on the same pullback fibers.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.ComplexBundle

open Bundle IsManifold
open scoped Manifold ContDiff


variable {V HG : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [hV : FiniteDimensional ℝ V] [TopologicalSpace HG]
  (IG : ModelWithCorners ℝ V HG)
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [ChartedSpace HG G] [hG : IsManifold IG ∞ G]
  [hGC : CompactSpace G] [hGT : T2Space G]
  {n r q : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [hM : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [hT : T2Space M] [hSC : SecondCountableTopology M] [hC : CompactSpace M]
  [MulAction G M] [ContinuousSMul G M]
  [hAction : ContMDiffSMul IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G M]
  {E F : M → Type}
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

attribute [local instance] isFiniteRank_pullback t2Space_cotangent
  locallyCompactSpace_cotangent

private theorem continuous_fiberScale {X B W : Type*} [TopologicalSpace X] [TopologicalSpace B]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {D : B → Type*}
    [∀ x, TopologicalSpace (D x)] [∀ x, AddCommGroup (D x)] [∀ x, Module ℝ (D x)]
    [TopologicalSpace (TotalSpace W D)] [FiberBundle W D] [VectorBundle ℝ W D]
    (z : X → TotalSpace W D) (c : X → ℝ) (hz : Continuous z) (hc : Continuous c) :
    Continuous (fun x ↦ (⟨(z x).proj, c x • (z x).snd⟩ : TotalSpace W D)) := by
  apply continuous_iff_continuousAt.mpr
  intro x₀
  let e := trivializationAt W D (z x₀).proj
  have h := (FiberBundle.continuousAt_totalSpace W z).mp (hz.continuousAt (x := x₀))
  apply (FiberBundle.continuousAt_totalSpace W _).mpr
  refine ⟨h.1, ?_⟩
  apply (hc.continuousAt.smul h.2).congr_of_eventuallyEq
  filter_upwards [h.1.preimage_mem_nhds
    (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt W D (z x₀).proj))] with x hx
  change (e ⟨(z x).proj, c x • (z x).snd⟩).2 = c x • (e (z x)).2
  simp only [← e.continuousLinearMapAt_apply_of_mem ℝ hx, map_smul]

private theorem continuous_positive_radialInterpolation {X : Type*} [TopologicalSpace X]
    (length : X → ℝ) (hcontinuous : Continuous length) (hpositive : ∀ x, 0 < length x) :
    let scale (z : unitInterval × X) := (1 - (z.1 : ℝ)) + (z.1 : ℝ) * (length z.2)⁻¹
    Continuous scale ∧ ∀ z, 0 < scale z := by
  intro scale
  refine ⟨(continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).add
    ((continuous_subtypeVal.comp continuous_fst).mul
      ((hcontinuous.comp continuous_snd).inv₀ (fun z ↦ (hpositive z.2).ne'))), ?_⟩
  intro z
  have hp := inv_pos.mpr (hpositive z.2)
  have ht₀ := z.1.property.1
  have ht₁ := z.1.property.2
  by_cases hz : (z.1 : ℝ) = 0
  · simp only [scale, hz, sub_zero, zero_mul, add_zero, zero_lt_one]
  · have ht : 0 < (z.1 : ℝ) := lt_of_le_of_ne ht₀ (Ne.symm hz)
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht₁) (mul_pos ht hp)

omit hSC hC in
private theorem exists_scaledCotangentCylinderIso
    (tE : TopologicalSpace (TotalSpace Unit E)) (tF : TopologicalSpace (TotalSpace Unit F))
    (finiteE : letI := tE; IsFiniteRank E) (finiteF : letI := tF; IsFiniteRank F) :
    letI := tE
    letI := tF
    letI := finiteE
    letI := finiteF
    let CT := CotangentTotalSpace (n := n) (M := M)
    let p : C(CT, M) := cotangentProjection (n := n) (M := M)
    let W : TopologicalSpace.Opens CT := ⟨cotangentZeroSetᶜ, isClosed_cotangentZeroSet.isOpen_compl⟩
    let incl : C(W, CT) := ContinuousMap.subtypeVal (W : Set CT)
    let RE := incl *ᵖ (p *ᵖ E)
    let RF := incl *ᵖ (p *ᵖ F)
    let πW : C(unitInterval × W, W) := ⟨Prod.snd, continuous_snd⟩
    let CE := πW *ᵖ RE
    let CF := πW *ᵖ RF
    ∀ scale : unitInterval × W → ℝ, Continuous scale →
    ∀ (hpos : ∀ z, 0 < scale z) (β : Iso RE RF),
    ∃ J : Iso CE CF, ∀ (z : unitInterval × W) (v : E z.2.val.proj),
      J.linearEquiv z v = β.linearEquiv
        ⟨⟨z.2.val.proj, scale z • z.2.val.snd⟩, smul_ne_zero (hpos z).ne' z.2.property⟩ v := by
  let := tE
  let := tF
  let := finiteE
  let := finiteF
  intro CT p W incl RE RF πW CE CF scale hscale hpos β
  let E' := p *ᵖ E
  let F' := p *ᵖ F
  let j : unitInterval × W → W := fun z ↦
    ⟨⟨z.2.val.proj, scale z • z.2.val.snd⟩, smul_ne_zero (hpos z).ne' z.2.property⟩
  have hj : Continuous j := by
    apply Continuous.subtype_mk
    exact continuous_fiberScale (fun z : unitInterval × W ↦ z.2.val) scale
      (continuous_subtypeVal.comp continuous_snd) hscale
  -- The three pullback topologies track the same original fiber throughout the cylinder.
  have hinput : Continuous (fun w : TotalSpace Unit CE ↦
      (⟨j w.proj, w.snd⟩ : TotalSpace Unit RE)) := by
    have hp := Pullback.continuous_proj Unit RE πW
    have he := (Pullback.continuous_lift Unit E p).comp
      ((Pullback.continuous_lift Unit E' incl).comp (Pullback.continuous_lift Unit RE πW))
    rw [(inducing_pullbackTotalSpaceEmbedding Unit E' incl).continuous_iff]
    refine (hj.comp hp).prodMk ?_
    rw [(inducing_pullbackTotalSpaceEmbedding Unit E p).continuous_iff]
    exact (continuous_subtypeVal.comp (hj.comp hp)).prodMk he
  have hout := β.continuous_total.comp hinput
  have hf := (Pullback.continuous_lift Unit F p).comp
    ((Pullback.continuous_lift Unit F' incl).comp hout)
  let f : Hom CE CF := {
    linearMap z := (β.linearEquiv (j z)).toLinearMap
    continuous_total := by
      have hp := Pullback.continuous_proj Unit RE πW
      rw [(inducing_pullbackTotalSpaceEmbedding Unit RF πW).continuous_iff]
      refine hp.prodMk ?_
      rw [(inducing_pullbackTotalSpaceEmbedding Unit F' incl).continuous_iff]
      refine (continuous_snd.comp hp).prodMk ?_
      rw [(inducing_pullbackTotalSpaceEmbedding Unit F p).continuous_iff]
      exact ((continuous_subtypeVal.comp continuous_snd).comp hp).prodMk hf }
  let J : Iso CE CF := f.toIso (fun z ↦ (β.linearEquiv (j z)).bijective)
  exact ⟨J, fun _ _ ↦ rfl⟩

include hG hGC hM hT hSC hC hAction hE hF hσE hσF

omit hV hGT hC in
private theorem exists_cotangentPullback_smooth_boundary
    (a : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      CompactSupportTriple
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ E)
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ F))
    (ha : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      letI := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
      letI := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
      letI := continuousSMul_smoothCotangent (n := n) (G := G) (M := M) IG
      a.IsEquivariant
        (σE.pullback (cotangentProjection (n := n) (M := M)) (fun _ _ ↦ rfl))
        (σF.pullback (cotangentProjection (n := n) (M := M)) (fun _ _ ↦ rfl))) :
    letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
    letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
    letI := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
    letI := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
    letI := continuousSMul_smoothCotangent (n := n) (G := G) (M := M) IG
    let CT := CotangentTotalSpace (n := n) (M := M)
    letI := cotangentEuclideanChartedSpace (n := n) (M := M)
    let p : C(CT, M) := cotangentProjection (n := n) (M := M)
    let E' := (p : CT → M) *ᵖ E
    let F' := (p : CT → M) *ᵖ F
    let ρE := σE.pullback p (fun _ _ ↦ rfl)
    let ρF := σF.pullback p (fun _ _ ↦ rfl)
    let W : TopologicalSpace.Opens CT := ⟨a.controlᶜ, a.isCompact_control.isClosed.isOpen_compl⟩
    ∃ β : RelativeTriple E' F' a.controlᶜ,
      IsSmoothBundleMap (n := n + n) (r := r) (q := q) (M := W)
        (E := ((ContinuousMap.subtypeVal (W : Set CT) : W → CT) *ᵖ E'))
        (F := ((ContinuousMap.subtypeVal (W : Set CT) : W → CT) *ᵖ F'))
        (fun z ↦ (β.linearEquiv z).toLinearMap) ∧
      let b : CompactSupportTriple E' F' := ⟨a.control, a.isCompact_control, β⟩
      b.IsEquivariant ρE ρF ∧
        ∃ H : CompactSupportTriple.EquivariantHomotopy ρE ρF a b, H.control = a.control := by
  let := modelTopology (EuclideanSpace ℂ (Fin r)) E
  let := modelTopology (EuclideanSpace ℂ (Fin q)) F
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
  let := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
  let := continuousSMul_smoothCotangent (n := n) (G := G) (M := M) IG
  let CT := CotangentTotalSpace (n := n) (M := M)
  -- The original total topology is second countable without a compact base.
  let : RealBundle.IsFiniteRank (CotangentModel n) (CotangentFiber (n := n) (M := M)) :=
    RealBundle.isFiniteRank_of_vectorBundle _ _
  let : SecondCountableTopology CT :=
    RealBundle.secondCountableTopology_totalSpace (CotangentModel n) (CotangentFiber (M := M))
  let := cotangentEuclideanChartedSpace (n := n) (M := M)
  let := cotangentEuclidean_isManifold (n := n) (M := M)
  have hπ := contMDiff_cotangentProjection_euclidean (n := n) (M := M)
  let := contMDiffSMul_cotangentEuclidean (n := n) (G := G) (M := M) IG
  -- Pull back the original frames and actions through the same smooth projection.
  -- The explicit topology equalities allow boundary smoothing on those exact bundles.
  let p : C(CT, M) := cotangentProjection (n := n) (M := M)
  let E' := (p : CT → M) *ᵖ E
  let F' := (p : CT → M) *ᵖ F
  let : IsSmoothComplexBundle (n := n + n) (r := r) E' :=
    isSmoothComplexBundle_pullback E p hπ
  let : IsSmoothComplexBundle (n := n + n) (r := q) F' :=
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
  let Φ (tE : TopologicalSpace (TotalSpace Unit E'))
      (tF : TopologicalSpace (TotalSpace Unit F')) : Prop :=
    letI := tE
    letI := tF
    ∀ (τE : EquivariantStructure G E') (τF : EquivariantStructure G F'),
      PE τE.linearMap → PF τF.linearMap →
      ∀ (c : CompactSupportTriple E' F'), c.IsEquivariant τE τF →
      let W : TopologicalSpace.Opens CT :=
        ⟨c.controlᶜ, c.isCompact_control.isClosed.isOpen_compl⟩
      ∃ β : RelativeTriple E' F' c.controlᶜ,
        IsSmoothBundleMap (n := n + n) (r := r) (q := q) (M := W)
          (E := ((ContinuousMap.subtypeVal (W : Set CT) : W → CT) *ᵖ E'))
          (F := ((ContinuousMap.subtypeVal (W : Set CT) : W → CT) *ᵖ F'))
          (fun z ↦ (β.linearEquiv z).toLinearMap) ∧
        let b : CompactSupportTriple E' F' :=
          { control := c.control
            isCompact_control := c.isCompact_control
            boundary := β }
        b.IsEquivariant τE τF ∧
          ∃ H : CompactSupportTriple.EquivariantHomotopy τE τF c b,
            H.control = c.control
  have hsmooth : Φ tE' tF' := by
    let hE' : IsSmoothComplexBundle (n := n + n) (r := r) E' := inferInstance
    let hF' : IsSmoothComplexBundle (n := n + n) (r := q) F' := inferInstance
    rw [← hEtop, ← hFtop]
    intro τE τF hτE hτF c hc
    let := hE'
    let := hF'
    exact c.exists_equivariant_smooth_boundary_homotopy (n := n + n) (r := r) (q := q)
      (E := E') (F := F') (hE := hE') (hF := hF') IG τE τF hτE hτF hc
  exact hsmooth ρE ρF hρE hρF a ha

omit hV hGT in
-- Original pullback topologies, model change and the two boundary cylinders remain explicit.
/-- Smooth homogeneous realization of the original equivariant boundary, with zero control. -/
theorem CompactSupportTriple.exists_equivariant_homogeneous_smooth_boundary
    (h : SmoothCotangentMetric (n := n) (M := M))
    (hInv : ∀ (g : G) (x : M) (ξ : CotangentFiber (n := n) x),
      h.length (g • x)
          (cotangentDiffeomorphMap
            (Diffeomorph.smul (M := M) IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ g)
            ⟨x, ξ⟩).snd = h.length x ξ)
    (a : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      CompactSupportTriple
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ E)
        ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ F))
    (hControl : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      a.control = cotangentZeroSet)
    (ha : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      letI := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
      letI := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
      letI := continuousSMul_smoothCotangent (n := n) (G := G) (M := M) IG
      a.IsEquivariant
        (σE.pullback (cotangentProjection (n := n) (M := M)) (fun _ _ ↦ rfl))
        (σF.pullback (cotangentProjection (n := n) (M := M)) (fun _ _ ↦ rfl))) :
    letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
    letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin r)) E
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin q)) F
    letI := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
    letI := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
    letI := continuousSMul_smoothCotangent (n := n) (G := G) (M := M) IG
    let ρE := σE.pullback (cotangentProjection (n := n) (M := M)) (fun _ _ ↦ rfl)
    let ρF := σF.pullback (cotangentProjection (n := n) (M := M)) (fun _ _ ↦ rfl)
    ∃ s : homogeneousGlobalSymbolSpace (n := n) (r := r) (q := q) E F 0,
      ∃ hi : IsEllipticGlobalSymbol E F s.val,
        (∀ (g : G) (x : M) (ξ : CotangentFiber (n := n) x), ξ ≠ 0 →
          equivariantGlobalSymbolLinearMap IG σE σF g s.val x ξ = s.val x ξ) ∧
        let b := ellipticSymbolTriple s.val s.property.1.continuous hi
        ∃ hb : b.IsEquivariant ρE ρF,
          (∃ H : CompactSupportTriple.EquivariantHomotopy ρE ρF a b,
            H.control = cotangentZeroSet) ∧
          (EquivariantSupportBundleTriple.ofBoundary
            (FiniteBundle.ofFamily
              ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ E))
            (FiniteBundle.ofFamily
              ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ F))
            a ρE ρF ha).kZeroClass =
          (EquivariantSupportBundleTriple.ofBoundary
            (FiniteBundle.ofFamily
              ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ E))
            (FiniteBundle.ofFamily
              ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ F))
            b ρE ρF hb).kZeroClass := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin r)) E
  let := modelTopology (EuclideanSpace ℂ (Fin q)) F
  let : IsFiniteRank E := isFiniteRank_model (EuclideanSpace ℂ (Fin r)) E
  let : IsFiniteRank F := isFiniteRank_model (EuclideanSpace ℂ (Fin q)) F
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
  let := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
  let := continuousSMul_smoothCotangent (n := n) (G := G) (M := M) IG
  rcases a with ⟨K, hK, α⟩
  dsimp only at hControl
  subst K
  let a : CompactSupportTriple
      ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ E)
      ((cotangentProjection (n := n) (M := M) : _ → M) *ᵖ F) :=
    ⟨cotangentZeroSet, hK, α⟩
  let CT := CotangentTotalSpace (n := n) (M := M)
  let := cotangentEuclideanChartedSpace (n := n) (M := M)
  let p : C(CT, M) := cotangentProjection (n := n) (M := M)
  let E' := (p : CT → M) *ᵖ E
  let F' := (p : CT → M) *ᵖ F
  let ρE := σE.pullback p (fun _ _ ↦ rfl)
  let ρF := σF.pullback p (fun _ _ ↦ rfl)
  obtain ⟨β, hβsmooth, hβeq, Hβ, hHβ⟩ :=
    exists_cotangentPullback_smooth_boundary IG σE σF hσE hσF a ha
  let (x : M) : FiniteDimensional ℂ (E x) :=
    VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin r)) E x
  let (x : M) : FiniteDimensional ℂ (F x) :=
    VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin q)) F x
  let W : TopologicalSpace.Opens CT :=
    ⟨cotangentZeroSetᶜ, isClosed_cotangentZeroSet.isOpen_compl⟩
  let incl : C(W, CT) := ⟨Subtype.val, continuous_subtypeVal⟩
  have hβcongr (x : M) (ξ η : CotangentFiber (n := n) x)
      (hξ : ξ ≠ 0) (hη : η ≠ 0) (heq : ξ = η) (v : E x) :
      β.linearEquiv ⟨⟨x, ξ⟩, hξ⟩ v = β.linearEquiv ⟨⟨x, η⟩, hη⟩ v := by
    subst η
    rfl
  let smoothSymbol := exists_elliptic_homogeneousSymbol_of_boundary
    (r := r) (q := q) h β.linearEquiv hβsmooth
  let s := smoothSymbol.choose
  have hi := smoothSymbol.choose_spec.1
  have hs := smoothSymbol.choose_spec.2
  have hnorm (g : G) (x : M) (ξ : CotangentFiber (n := n) x) :
      h.normalize (g • x) (g • (⟨x, ξ⟩ : CT)).snd =
        (g • (⟨x, h.normalize x ξ⟩ : CT)).snd := by
    have hlen : h.length (g • x) (g • (⟨x, ξ⟩ : CT)).snd = h.length x ξ := hInv g x ξ
    simp only [SmoothCotangentMetric.normalize, hlen]
    rfl
  have heq : ∀ (g : G) (x : M) (ξ : CotangentFiber (n := n) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap IG σE σF g s.val x ξ = s.val x ξ := by
    apply (equivariantGlobalSymbolLinearMap_eq_iff IG σE σF s.val).mpr
    intro g x ξ hξ v
    let η : CotangentFiber (n := n) (g • x) := (g • (⟨x, ξ⟩ : CT)).snd
    have hη : η ≠ 0 := fun hz ↦ hξ ((ha.invariant_control g ⟨x, ξ⟩).mp hz)
    have hnormalized : (g • (⟨x, h.normalize x ξ⟩ : CT)).snd ≠ 0 := fun hz ↦
      h.normalize_ne_zero x ξ hξ ((ha.invariant_control g ⟨x, h.normalize x ξ⟩).mp hz)
    exact (hs (g • x) η hη (σE.linearMap g x v)).trans
      ((hβcongr (g • x) _ _ (h.normalize_ne_zero (g • x) η hη) hnormalized
        (hnorm g x ξ) (σE.linearMap g x v)).trans
        ((hβeq.boundary_intertwines g ⟨⟨x, h.normalize x ξ⟩, h.normalize_ne_zero x ξ hξ⟩ v).trans
          (congrArg (σF.linearMap g x) (hs x ξ hξ v)).symm))
  let b := ellipticSymbolTriple s.val s.property.1.continuous hi
  have hb : b.IsEquivariant ρE ρF :=
    ellipticSymbolTriple_isEquivariant IG σE σF s.val s.property.1.continuous hi heq
  -- Positive radial rescaling is continuous at every nonzero covector and fixes its base.
  let scale (z : unitInterval × W) : ℝ :=
    (1 - (z.1 : ℝ)) + (z.1 : ℝ) * (h.length z.2.val.proj z.2.val.snd)⁻¹
  have hscaleBounds := continuous_positive_radialInterpolation
    (fun z : W ↦ h.length z.val.proj z.val.snd) (h.continuous_length.comp continuous_subtypeVal)
    (fun z ↦ h.length_pos _ _ z.property)
  have hscale : Continuous scale := hscaleBounds.1
  have hpos (z : unitInterval × W) : 0 < scale z := hscaleBounds.2 z
  let j : unitInterval × W → W := fun z ↦
    ⟨⟨z.2.val.proj, scale z • z.2.val.snd⟩, smul_ne_zero (hpos z).ne' z.2.property⟩
  let cylinder := exists_scaledCotangentCylinderIso (n := n) (M := M) (E := E) (F := F)
    (modelTopology (EuclideanSpace ℂ (Fin r)) E) (modelTopology (EuclideanSpace ℂ (Fin q)) F)
    (isFiniteRank_model (EuclideanSpace ℂ (Fin r)) E)
    (isFiniteRank_model (EuclideanSpace ℂ (Fin q)) F) scale hscale hpos β
  let J := cylinder.choose
  have hJ (z : unitInterval × W) (v : E z.2.val.proj) :
      J.linearEquiv z v = β.linearEquiv (j z) v := cylinder.choose_spec z v
  have hJzero (z : W) (v : E z.val.proj) : J.linearEquiv (0, z) v = β.linearEquiv z v := by
    have hscaleZero : scale (0, z) • z.val.snd = z.val.snd := by
      simp only [scale, Set.Icc.coe_zero, sub_zero, zero_mul, add_zero, one_smul]
    exact (hJ (0, z) v).trans
      (hβcongr z.val.proj _ _ (j (0, z)).property z.property hscaleZero v)
  have hJone (z : W) (v : E z.val.proj) :
      J.linearEquiv (1, z) v = b.boundary.linearEquiv z v := by
    have hscaleOne : scale (1, z) • z.val.snd = h.normalize z.val.proj z.val.snd := by
      simp only [scale, Set.Icc.coe_one, sub_self, one_mul, zero_add,
        SmoothCotangentMetric.normalize]
    have hvalue := hβcongr z.val.proj _ _ (j (1, z)).property
      (h.normalize_ne_zero _ _ z.property) hscaleOne v
    exact (hJ (1, z) v).trans (hvalue.trans ((hs _ _ z.property v).symm.trans
      (ellipticSymbolTriple_boundary_apply s.val s.property.1.continuous hi z v).symm))
  have hJinter (t : unitInterval) (g : G) (z : W) (v : E' z.val) :
      J.linearEquiv (t, ⟨g • z.val, fun hz ↦ z.property ((ha.invariant_control g z.val).mp hz)⟩)
        (ρE.linearMap g z.val v) = ρF.linearMap g z.val (J.linearEquiv (t, z) v) := by
    let gz : W := ⟨g • z.val, fun hz ↦ z.property ((ha.invariant_control g z.val).mp hz)⟩
    have hlen : h.length (g • z.val).proj (g • z.val).snd =
        h.length z.val.proj z.val.snd := hInv g z.val.proj z.val.snd
    have hsc : scale (t, gz) = scale (t, z) := by
      dsimp only [scale, gz]
      rw [hlen]
    have hcovector : scale (t, gz) • (g • z.val).snd =
        (g • (⟨z.val.proj, scale (t, z) • z.val.snd⟩ : CT)).snd := by
      rw [hsc]
      rfl
    have hgne : (g • (⟨z.val.proj, scale (t, z) • z.val.snd⟩ : CT)).snd ≠ 0 :=
      fun hz ↦ (j (t, z)).property ((ha.invariant_control g (j (t, z)).val).mp hz)
    have hmove := (hβcongr (g • z.val.proj) _ _ (j (t, gz)).property hgne hcovector
      (σE.linearMap g z.val.proj v)).trans (hβeq.boundary_intertwines g (j (t, z)) v)
    exact (hJ (t, gz) (ρE.linearMap g z.val v)).trans
      (hmove.trans (congrArg (ρF.linearMap g z.val) (hJ (t, z) v)).symm)
  -- The radial homotopy keeps the original zero-section control.
  let middle : CompactSupportTriple E' F' := ⟨cotangentZeroSet, hK, β⟩
  have hradial : ∃ J' : CompactSupportTriple.EquivariantHomotopy ρE ρF middle b,
      J'.control = cotangentZeroSet := by
    refine ⟨{ control := cotangentZeroSet
              isCompact_control := hK
              invariant_control := ha.invariant_control
              left_control := Set.Subset.refl _
              right_control := Set.Subset.refl _
              homotopy := { iso := J, map_zero := ?_, map_one := ?_ }
              intertwines := hJinter }, rfl⟩
    · intro z v
      exact (hJzero z v).trans
        (middle.enlarge_apply cotangentZeroSet hK (Set.Subset.refl _) z v).symm
    · intro z v
      exact (hJone z v).trans
        (b.enlarge_apply cotangentZeroSet hK (Set.Subset.refl _) z v).symm
  have hH := CompactSupportTriple.EquivariantHomotopy.comp_on_control hβeq cotangentZeroSet
    Hβ hradial.choose hHβ hradial.choose_spec
  refine ⟨s, hi, heq, hb, hH, ?_⟩
  exact equivariantSupportBundleTriple_kZeroClass_eq_of_homotopic
    (FiniteBundle.ofFamily E') (FiniteBundle.ofFamily F') ρE ρF a b ha hb ⟨hH.choose⟩

end AtiyahSinger.ComplexBundle
