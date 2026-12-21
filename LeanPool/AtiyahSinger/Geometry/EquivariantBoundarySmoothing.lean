/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.EquivariantFineApproximation
public import LeanPool.AtiyahSinger.Geometry.SmoothBundlePullback
public import LeanPool.AtiyahSinger.Topology.EquivariantSupportTriple

import LeanPool.AtiyahSinger.Geometry.RelativeBundleSmoothing

/-!
# Smooth equivariant boundary maps with the original compact control

Public module ID: M1173.

On two already smooth equivariant bundles, an original continuous exterior
isomorphism is equivariantly homotopic to a smooth exterior isomorphism.
The original bundles, their actions and their one specified compact control
remain fixed. The result supplies the actual new boundary and a continuous
equivariant isomorphism homotopy whose control is exactly the original set.
It neither enlarges that control nor discards the boundary data at infinity.

The exterior of a compact set need not be compact, even when the base is
compact. Fine approximation with a positive continuous pointwise tolerance
replaces a uniform invertibility margin. Smoothness refers to the native
pullback atlases on this exact open exterior. The original base need not be
compact, and both fixed model ranks may be zero.

SG I.9.23--9.26 and ASI I Section 2 give the underlying equivariant support
framework. SG Appendix A, Remark A.1, states ordinary smooth classification;
SG III.9 supplies compact-group averaging. The same-control smooth boundary
homotopy is a project supplement to those source statements.
The proof retains the original exterior and control throughout the actual affine
homotopy.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.ComplexBundle

open Bundle TopologicalSpace Topology
open scoped Manifold ContDiff unitInterval

variable {n r q : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E F : M → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin r)) E]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
  [∀ x, NormedAddCommGroup (F x)] [∀ x, NormedSpace ℂ (F x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin q)) F)]
  [FiberBundle (EuclideanSpace ℂ (Fin q)) F]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin q)) F]
  [hM : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [hT : T2Space M] [hSC : SecondCountableTopology M]
  [hE : IsSmoothComplexBundle (n := n) (r := r) E]
  [hF : IsSmoothComplexBundle (n := n) (r := q) F]
  {V HG G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ V HG)
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace HG G]
  [hG : IsManifold IG ∞ G] [hGC : CompactSpace G] [hGT : T2Space G]
  [MulAction G M] [ContinuousSMul G M]
  [hAction : ContMDiffSMul IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G M]

variable
  (σE : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
    EquivariantStructure G E)
  (σF : letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
    EquivariantStructure G F)
  (hσE : σE.IsSmooth (n := n) (r := r) IG)
  (hσF : σF.IsSmooth (n := n) (r := q) IG)

include hM hT hSC hE hF hG hGC hGT hAction hσE hσF

omit hGT in
omit hM hT hSC hE hF hG hGC hGT hAction hσE hσF in
private abbrev invariantOpenAction (W : Opens M) (hW : ∀ (g : G) (x : M), g • x ∈ W ↔ x ∈ W) :
    MulAction G W where
  smul g x := ⟨g • x.val, (hW g x.val).mpr x.property⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)

omit hM hT hSC hE hF hG hGC hGT hAction hσE hσF in
private abbrev invariantOpenContinuousSMul (W : Opens M)
    (hW : ∀ (g : G) (x : M), g • x ∈ W ↔ x ∈ W) :
    letI := invariantOpenAction W hW
    ContinuousSMul G W :=
  letI := invariantOpenAction W hW
  ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

omit hM hT hSC hE hF hG hGC hGT hAction hσE hσF in
private def restrictModeledAction (W : Opens M)
    (hW : ∀ (g : G) (x : M), g • x ∈ W ↔ x ∈ W)
    (σE : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      EquivariantStructure G E) :
    letI := invariantOpenAction W hW
    letI := invariantOpenContinuousSMul W hW
    let i : C(W, M) := ContinuousMap.subtypeVal (W : Set M)
    letI := modelTopology (EuclideanSpace ℂ (Fin r)) ((i : W → M) *ᵖ E)
    EquivariantStructure G ((i : W → M) *ᵖ E) := by
  let := invariantOpenAction W hW
  let := invariantOpenContinuousSMul W hW
  let := modelTopology (EuclideanSpace ℂ (Fin r)) E
  let i : C(W, M) := ContinuousMap.subtypeVal (W : Set M)
  let E' := (i : W → M) *ᵖ E
  let tE' : TopologicalSpace (TotalSpace Unit E') :=
    @Pullback.TotalSpace.topologicalSpace M Unit E W (i : W → M) _
      (modelTopology (EuclideanSpace ℂ (Fin r)) E)
  have hEtop : modelTopology (EuclideanSpace ℂ (Fin r)) E' = tE' :=
    modelTopology_pullback_eq E i
  let : TopologicalSpace (TotalSpace Unit E') := modelTopology (EuclideanSpace ℂ (Fin r)) E'
  have hElift : Function.Injective (fun z : TotalSpace Unit E' ↦
      (⟨z.proj.val, z.snd⟩ : TotalSpace Unit E)) := by
    rintro ⟨x, u⟩ ⟨y, v⟩ huv
    have hxy : x = y := Subtype.ext (congrArg TotalSpace.proj huv)
    subst y
    exact congrArg (fun w : E x.val ↦ (⟨x, w⟩ : TotalSpace Unit E'))
      (TotalSpace.mk_injective x.val huv)
  -- The restricted action on E retains each original moving-fiber linear map.
  exact
    { linearMap g x := σE.linearMap g x.val
      one_map x v := hElift (σE.one_map x.val v)
      mul_map g h x v := hElift (σE.mul_map g h x.val v)
      continuous_action := by
        change @Continuous _ _
          (@instTopologicalSpaceProd G (TotalSpace Unit E') _
            (modelTopology (EuclideanSpace ℂ (Fin r)) E'))
          (modelTopology (EuclideanSpace ℂ (Fin r)) E') _
        rw [hEtop]
        let : TopologicalSpace (TotalSpace Unit E') := tE'
        rw [(inducing_pullbackTotalSpaceEmbedding Unit E i).continuous_iff]
        have hb : Continuous (fun p : G × TotalSpace Unit E' ↦ p.1 • p.2.proj) :=
          continuous_fst.smul ((Pullback.continuous_proj Unit E i).comp continuous_snd)
        have hv := σE.continuous_action.comp (continuous_fst.prodMk
          ((Pullback.continuous_lift Unit E i).comp continuous_snd))
        exact hb.prodMk hv }

omit hM hT hSC hE hF hG hGC hGT hAction hσE hσF in
private theorem isSmooth_restrictModeledAction (W : Opens M)
    (hW : ∀ (g : G) (x : M), g • x ∈ W ↔ x ∈ W)
    (σE : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      EquivariantStructure G E)
    (hsigma : σE.IsSmooth (n := n) (r := r) IG) :
    letI := invariantOpenAction W hW
    letI := invariantOpenContinuousSMul W hW
    let i : C(W, M) := ContinuousMap.subtypeVal (W : Set M)
    letI := modelTopology (EuclideanSpace ℂ (Fin r)) ((i : W → M) *ᵖ E)
    letI : FiberBundle (EuclideanSpace ℂ (Fin r)) ((i : W → M) *ᵖ E) :=
      FiberBundle.pullback (F := EuclideanSpace ℂ (Fin r)) (E := E) i
    (restrictModeledAction W hW σE).IsSmooth (n := n) (r := r) IG := by
  let := invariantOpenAction W hW
  let := modelTopology (EuclideanSpace ℂ (Fin r)) E
  let i : C(W, M) := ContinuousMap.subtypeVal (W : Set M)
  let : ContinuousSMul G W := invariantOpenContinuousSMul W hW
  unfold EquivariantStructure.IsSmooth
  dsimp only
  intro e f he hf j
  rcases he with ⟨e₀, he₀, rfl⟩
  rcases hf with ⟨f₀, hf₀, rfl⟩
  let := he₀
  let := hf₀
  have hi : ContMDiff (IG.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      (IG.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
      (fun p : G × W ↦ (p.1, (p.2 : M))) :=
    contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)
  apply ((hsigma e₀ f₀ j).comp hi.contMDiffOn (fun p hp ↦ hp)).congr
  intro p hp
  have heq : (e₀.pullback i).symmL ℂ p.2 (EuclideanSpace.single j 1) =
      e₀.symmL ℂ p.2.val (EuclideanSpace.single j 1) := by
    rw [(e₀.pullback i).symmL_apply (R := ℂ) hp.1, e₀.symmL_apply (R := ℂ) hp.1,
      (e₀.pullback i).symm_apply hp.1]
    rfl
  change (f₀ ⟨p.1 • p.2.val, σE.linearMap p.1 p.2.val
    ((e₀.pullback i).symmL ℂ p.2 (EuclideanSpace.single j 1))⟩).2 =
      (f₀ ⟨p.1 • p.2.val, σE.linearMap p.1 p.2.val
        (e₀.symmL ℂ p.2.val (EuclideanSpace.single j 1))⟩).2
  rw [heq]

omit hGT in
/-- Smooth the original equivariant exterior isomorphism with exactly the same compact control. -/
theorem CompactSupportTriple.exists_equivariant_smooth_boundary_homotopy
    (a : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      CompactSupportTriple E F)
    (ha : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
      a.IsEquivariant σE σF) :
    letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
    letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
    let W : Opens M := ⟨a.controlᶜ, a.isCompact_control.isClosed.isOpen_compl⟩
    ∃ β : RelativeTriple E F a.controlᶜ,
      IsSmoothBundleMap (n := n) (r := r) (q := q) (M := W)
        (E := ((ContinuousMap.subtypeVal (W : Set M) : W → M) *ᵖ E))
        (F := ((ContinuousMap.subtypeVal (W : Set M) : W → M) *ᵖ F))
        (fun x ↦ (β.linearEquiv x).toLinearMap) ∧
      let b : CompactSupportTriple E F :=
        { control := a.control
          isCompact_control := a.isCompact_control
          boundary := β }
      b.IsEquivariant σE σF ∧
        ∃ H : CompactSupportTriple.EquivariantHomotopy σE σF a b,
          H.control = a.control := by
  /- Stage 1: retain W as the complement of the original compact control K.
  Hausdorffness makes W open. Pull back the original smooth bundle atlases
  along its inclusion and compare the native modeled pullback topology with
  the original Unit-tagged restriction topology, preserving all vectors.
  Invariance restricts the original base and bundle actions to this same W;
  their joint smoothness restricts to its native open-submanifold atlas.
  Stage 2: choose smooth Hermitian metrics on these restricted bundles.
  In a local frame, the compact model unit sphere gives a positive lower
  bound for the original boundary map on a neighborhood of each point.
  The argument also covers empty spheres at rank zero. Combine these
  local bounds by a locally finite smooth partition of unity to obtain
  a positive continuous margin d(x). No global positive lower bound on
  the noncompact exterior, or invariance of the metrics, is required.
  Stage 3: apply equivariant fine approximation with tolerance d(x)/2.
  Its metric error estimate and the original map's lower bound show
  that every affine map for t in I is injective. Compose with the
  original inverse and use finite-dimensional injectivity/surjectivity
  to obtain bijectivity without comparing global ranks on empty W.
  Stage 4: prove continuity of this same affine cylinder in the original
  frames. Hom.toIso supplies its continuous inverse from fiberwise
  bijectivity; the endpoint at t=1 gives the new smooth boundary map.
  Both endpoints intertwine the same restricted actions, so each affine
  slice does too. The initial map is continuous; no smooth cylinder is
  asserted. Restore the original restriction topology for these same maps.
  Stage 5: form b and its EquivariantHomotopy with the original K, its
  compactness and invariance certificates, and reflexive control inclusions.
  Same-set restriction identities give the exact cylinder endpoints.
  Consequently H.control=K, also when W is empty. -/
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin r)) E
  let := modelTopology (EuclideanSpace ℂ (Fin q)) F
  let W : Opens M := ⟨a.controlᶜ, a.isCompact_control.isClosed.isOpen_compl⟩
  let i : C(W, M) := ContinuousMap.subtypeVal (W : Set M)
  let E' := (i : W → M) *ᵖ E
  let F' := (i : W → M) *ᵖ F
  -- The native modeled pullback and the old Unit restriction preserve the same total topology.
  let tE' : TopologicalSpace (TotalSpace Unit E') :=
    @Pullback.TotalSpace.topologicalSpace M Unit E W (i : W → M) _
      (modelTopology (EuclideanSpace ℂ (Fin r)) E)
  let tF' : TopologicalSpace (TotalSpace Unit F') :=
    @Pullback.TotalSpace.topologicalSpace M Unit F W (i : W → M) _
      (modelTopology (EuclideanSpace ℂ (Fin q)) F)
  have hEtop : modelTopology (EuclideanSpace ℂ (Fin r)) E' = tE' :=
    modelTopology_pullback_eq E i
  have hFtop : modelTopology (EuclideanSpace ℂ (Fin q)) F' = tF' :=
    modelTopology_pullback_eq F i
  let : TopologicalSpace (TotalSpace Unit E') := modelTopology (EuclideanSpace ℂ (Fin r)) E'
  let : TopologicalSpace (TotalSpace Unit F') := modelTopology (EuclideanSpace ℂ (Fin q)) F'
  let hEsmooth : IsSmoothComplexBundle (n := n) (r := r) E' :=
    isSmoothComplexBundle_pullback E i contMDiff_subtype_val
  let hFsmooth : IsSmoothComplexBundle (n := n) (r := q) F' :=
    isSmoothComplexBundle_pullback F i contMDiff_subtype_val
  let hW (g : G) (x : M) : g • x ∈ W ↔ x ∈ W :=
    not_congr (ha.invariant_control g x)
  let : MulAction G W := invariantOpenAction W hW
  let : ContinuousSMul G W := invariantOpenContinuousSMul W hW
  let : ContMDiffSMul IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G W :=
    ⟨(ContMDiff.subtypeVal_comp_iff W (fun p : G × W ↦ p.1 • p.2)).mp
      (contMDiff_fst.smul (contMDiff_subtype_val.comp contMDiff_snd))⟩
  let ρE : EquivariantStructure G E' := restrictModeledAction W hW σE
  let ρF : EquivariantStructure G F' := restrictModeledAction W hW σF
  have hρE : ρE.IsSmooth (n := n) (r := r) IG :=
    isSmooth_restrictModeledAction IG W hW σE hσE
  have hρF : ρF.IsSmooth (n := n) (r := q) IG :=
    isSmooth_restrictModeledAction IG W hW σF hσF
  let α : Iso E' F' :=
    { linearEquiv x := a.boundary.linearEquiv x
      continuous_total := by
        change @Continuous _ _ (modelTopology (EuclideanSpace ℂ (Fin r)) E')
          (modelTopology (EuclideanSpace ℂ (Fin q)) F') _
        rw [hEtop, hFtop]
        exact a.boundary.continuous_total
      continuous_symm := by
        change @Continuous _ _ (modelTopology (EuclideanSpace ℂ (Fin q)) F')
          (modelTopology (EuclideanSpace ℂ (Fin r)) E') _
        rw [hEtop, hFtop]
        exact a.boundary.continuous_symm }
  have hα : α.IsEquivariant ρE ρF := fun g x v ↦ ha.boundary_intertwines g x v
  let : ∀ x, FiniteDimensional ℂ (E' x) := fun x ↦
    VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin r)) E' x
  let : ∀ x, FiniteDimensional ℂ (F' x) := fun x ↦
    VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin q)) F' x
  let : IsFiniteRank E' := isFiniteRank_model (EuclideanSpace ℂ (Fin r)) E'
  let : IsFiniteRank F' := isFiniteRank_model (EuclideanSpace ℂ (Fin q)) F'
  obtain ⟨h⟩ := nonempty_smoothHermitianMetric (n := n) (r := r) (hE := hEsmooth) E'
  obtain ⟨k⟩ := nonempty_smoothHermitianMetric (n := n) (r := q) (hE := hFsmooth) F'
  have hHquad := continuous_pairing_self_real h
  have hKquad := continuous_pairing_self_real k
  let H (x : W) : Seminorm ℂ (E' x) := by
    let : InnerProductSpace.Core ℂ (E' x) := h.toCore x
    exact @normSeminorm ℂ (E' x) _
      InnerProductSpace.Core.toNormedAddCommGroup.toSeminormedAddCommGroup
      InnerProductSpace.Core.toNormedSpace
  let K (x : W) : Seminorm ℂ (F' x) := by
    let : InnerProductSpace.Core ℂ (F' x) := k.toCore x
    exact @normSeminorm ℂ (F' x) _
      InnerProductSpace.Core.toNormedAddCommGroup.toSeminormedAddCommGroup
      InnerProductSpace.Core.toNormedSpace
  have hH (x : W) (v : E' x) : H x v = Real.sqrt (h.pairing x v v).re := rfl
  have hK (x : W) (v : F' x) : K x v = Real.sqrt (k.pairing x v v).re := rfl
  have hHc : Continuous (fun z : TotalSpace Unit E' ↦ H z.proj z.snd) :=
    hHquad.sqrt
  have hKc : Continuous (fun z : TotalSpace Unit F' ↦ K z.proj z.snd) :=
    hKquad.sqrt
  obtain ⟨d, hd, hdc, hmargin⟩ := exists_continuous_isomorphism_margin (n := n) α H K hHc hKc
    (fun x v hv ↦ by rw [hH, Real.sqrt_pos]; exact h.pairing_self_pos x v hv)
    (fun x v hv ↦ by rw [hK, Real.sqrt_pos]; exact k.pairing_self_pos x v hv)
  -- Approximate the same original exterior map within half this actual local margin.
  let ε : C(W, ℝ) := ⟨fun x ↦ d x / 2, hdc.div_const 2⟩
  obtain ⟨b, hbsmooth, hbequiv, hbclose⟩ :=
    α.toHom.exists_equivariant_smooth_fine_approximation (hE := hEsmooth) (hF := hFsmooth)
      IG ρE ρF hρE hρF hα h k ε
      (fun x ↦ half_pos (hd x))
  have herror (x : W) (v : E' x) :
      K x (b.linearMap x v - α.linearEquiv x v) ≤ d x / 2 * H x v := by
    apply (sq_le_sq₀ (apply_nonneg (K x) _) (mul_nonneg (half_pos (hd x)).le
      (apply_nonneg (H x) v))).mp
    have hkpos : 0 ≤ (k.pairing x (b.linearMap x v - α.linearEquiv x v)
        (b.linearMap x v - α.linearEquiv x v)).re := (k.toCore x).re_inner_nonneg _
    have hhpos : 0 ≤ (h.pairing x v v).re := (h.toCore x).re_inner_nonneg _
    rw [hK, hH, mul_pow, Real.sq_sqrt hkpos, Real.sq_sqrt hhpos]
    exact hbclose x v
  let L (t : I) (x : W) : E' x →ₗ[ℂ] F' x :=
    α.toHom.linearMap x + (((t : ℝ) : ℂ) • (b.linearMap x - α.toHom.linearMap x))
  have hLzero (x : W) (v : E' x) : L 0 x v = α.linearEquiv x v := by
    simp [L, Iso.toHom]
  have hLone (x : W) (v : E' x) : L 1 x v = b.linearMap x v := by
    simp [L]
  have hLbij (t : I) (x : W) : Function.Bijective (L t x) :=
    affine_isomorphism_bijective (α.linearEquiv x) (b.linearMap x) (H x) (K x)
      (fun v hv ↦ by rw [hH, Real.sqrt_pos]; exact h.pairing_self_pos x v hv)
      (hd x) (hmargin x) (herror x) t
  -- Keep the actual affine cylinder, and test its joint continuity in original frames.
  let p : I × W → W := Prod.snd
  let : IsFiniteRank (p *ᵖ E') := isFiniteRank_pullback (E := E') ⟨p, continuous_snd⟩
  let : IsFiniteRank (p *ᵖ F') := isFiniteRank_pullback (E := F') ⟨p, continuous_snd⟩
  have hLcontinuous := continuous_affine_total α.toHom b
  let c : Hom (p *ᵖ E') (p *ᵖ F') :=
    { linearMap y := L y.1 y.2
      continuous_total := by
        rw [(inducing_pullbackTotalSpaceEmbedding Unit F' p).continuous_iff]
        exact (Pullback.continuous_proj Unit E' p).prodMk hLcontinuous }
  let B : Iso E' F' := b.toIso (fun x ↦ by
    have heq : L 1 x = b.linearMap x := LinearMap.ext (hLone x)
    have hi := hLbij 1 x
    rwa [heq] at hi)
  let Hpath : IsoHomotopy α B :=
    { iso := c.toIso (fun y ↦ hLbij y.1 y.2)
      map_zero := hLzero
      map_one := hLone }
  -- Restore the original Unit restriction topology while retaining the very same maps.
  let β : RelativeTriple E F a.controlᶜ :=
    { linearEquiv x := B.linearEquiv x
      continuous_total := by
        have hc := B.continuous_total
        change @Continuous _ _ (modelTopology (EuclideanSpace ℂ (Fin r)) E')
          (modelTopology (EuclideanSpace ℂ (Fin q)) F') _ at hc
        rw [hEtop, hFtop] at hc
        exact hc
      continuous_symm := by
        have hc := B.continuous_symm
        change @Continuous _ _ (modelTopology (EuclideanSpace ℂ (Fin q)) F')
          (modelTopology (EuclideanSpace ℂ (Fin r)) E') _ at hc
        rw [hEtop, hFtop] at hc
        exact hc }
  refine ⟨β, hbsmooth, ?_, ?_⟩
  · exact ⟨ha.invariant_control, fun g x v ↦ hbequiv g x v⟩
  · let T : CompactSupportTriple E F :=
      { control := a.control
        isCompact_control := a.isCompact_control
        boundary := β }
    let Horiginal : IsoHomotopy
        (a.enlarge a.control a.isCompact_control (Set.Subset.refl _)).boundary
        (T.enlarge a.control a.isCompact_control (Set.Subset.refl _)).boundary :=
      { iso :=
          { linearEquiv y := Hpath.iso.linearEquiv y
            continuous_total := by
              have hc := Hpath.iso.continuous_total
              change @Continuous _ _
                (@Pullback.TotalSpace.topologicalSpace W Unit E' (I × W) p _
                  (modelTopology (EuclideanSpace ℂ (Fin r)) E'))
                (@Pullback.TotalSpace.topologicalSpace W Unit F' (I × W) p _
                  (modelTopology (EuclideanSpace ℂ (Fin q)) F')) _ at hc
              rw [hEtop, hFtop] at hc
              exact hc
            continuous_symm := by
              have hc := Hpath.iso.continuous_symm
              change @Continuous _ _
                (@Pullback.TotalSpace.topologicalSpace W Unit F' (I × W) p _
                  (modelTopology (EuclideanSpace ℂ (Fin q)) F'))
                (@Pullback.TotalSpace.topologicalSpace W Unit E' (I × W) p _
                  (modelTopology (EuclideanSpace ℂ (Fin r)) E')) _ at hc
              rw [hEtop, hFtop] at hc
              exact hc }
        map_zero := by
          intro x v
          exact (Hpath.map_zero x v).trans
            (a.enlarge_apply a.control a.isCompact_control (Set.Subset.refl _) x v).symm
        map_one := by
          intro x v
          exact (Hpath.map_one x v).trans
            (T.enlarge_apply a.control a.isCompact_control (Set.Subset.refl _) x v).symm }
    -- Copy the exact original compact control and verify every time slice's same-action square.
    refine ⟨{ control := a.control
              isCompact_control := a.isCompact_control
              invariant_control := ha.invariant_control
              left_control := Set.Subset.refl _
              right_control := Set.Subset.refl _
              homotopy := Horiginal
              intertwines := ?_ }, rfl⟩
    intro t g x v
    change L t (g • x) (ρE.linearMap g x v) = ρF.linearMap g x (L t x v)
    change α.toHom.linearMap (g • x) (ρE.linearMap g x v) + ((t : ℝ) : ℂ) •
        (b.linearMap (g • x) (ρE.linearMap g x v) -
          α.toHom.linearMap (g • x) (ρE.linearMap g x v)) =
      ρF.linearMap g x (α.toHom.linearMap x v + ((t : ℝ) : ℂ) •
        (b.linearMap x v - α.toHom.linearMap x v))
    rw [hα g x v, hbequiv g x v, map_add, map_smul, map_sub]

omit hGT hσE hσF in
/-- Smooth the same equivariant boundary when the total topologies are given by equal models. -/
theorem CompactSupportTriple.exists_equivariant_smooth_boundary_homotopy_of_topology_eq
    (tE : TopologicalSpace (TotalSpace Unit E)) (tF : TopologicalSpace (TotalSpace Unit F))
    (hEt : modelTopology (EuclideanSpace ℂ (Fin r)) E = tE)
    (hFt : modelTopology (EuclideanSpace ℂ (Fin q)) F = tF) :
    letI := tE
    letI := tF
    ∀ (τE : EquivariantStructure G E) (τF : EquivariantStructure G F),
      IsSmoothActionLinearMap (n := n) (r := r) IG τE.linearMap →
      IsSmoothActionLinearMap (n := n) (r := q) IG τF.linearMap →
      ∀ (a : CompactSupportTriple E F), a.IsEquivariant τE τF →
        let W : Opens M := ⟨a.controlᶜ, a.isCompact_control.isClosed.isOpen_compl⟩
        ∃ β : RelativeTriple E F a.controlᶜ,
          IsSmoothBundleMap (n := n) (r := r) (q := q) (M := W)
            (E := ((ContinuousMap.subtypeVal (W : Set M) : W → M) *ᵖ E))
            (F := ((ContinuousMap.subtypeVal (W : Set M) : W → M) *ᵖ F))
            (fun x ↦ (β.linearEquiv x).toLinearMap) ∧
          let b : CompactSupportTriple E F := ⟨a.control, a.isCompact_control, β⟩
          b.IsEquivariant τE τF ∧
            ∃ H : CompactSupportTriple.EquivariantHomotopy τE τF a b,
              H.control = a.control := by
  subst tE tF
  intro τE τF hτE hτF a ha
  exact a.exists_equivariant_smooth_boundary_homotopy IG τE τF hτE hτF ha

end AtiyahSinger.ComplexBundle
