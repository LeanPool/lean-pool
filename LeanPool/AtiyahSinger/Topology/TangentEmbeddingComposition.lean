/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.CompactEuclideanEmbedding
public import LeanPool.AtiyahSinger.Geometry.TangentNestedTubeDerivative
public import LeanPool.AtiyahSinger.Geometry.TangentNestedTubeReference
public import LeanPool.AtiyahSinger.Geometry.TangentNestedTubeReferenceDerivative
public import LeanPool.AtiyahSinger.Geometry.TangentNormalCompositionHomotopy
public import LeanPool.AtiyahSinger.Topology.ComplexifiedNormalComposition
public import LeanPool.AtiyahSinger.Topology.OpenEmbeddingHomotopyOperations
public import LeanPool.AtiyahSinger.Topology.TangentEmbeddingPushforward
public import LeanPool.AtiyahSinger.Topology.TangentNestedTube
public import LeanPool.AtiyahSinger.Topology.TangentNestedTubeIsotopy
public import LeanPool.AtiyahSinger.Topology.TangentTubularRealTransport
public import LeanPool.AtiyahSinger.Topology.ThomDirectSum
public import LeanPool.AtiyahSinger.Topology.ThomNaturality
public import LeanPool.AtiyahSinger.Topology.ThomOpenExtension

/-!
# Composition and identity for the actual tangent embedding pushforward

Public module ID: M2230.

The proper smooth embedding pushforward is the already defined supported Thom
operator followed by its actual tubular open extension. Its composite agrees
with the pushforward for the original smooth composite, and its identity case
is the identity on the original compact-support group.

The normal comparison needed in the proof is constructed from the original
short exact sequence of normal bundles. Its smooth real splitting is first
complexified; an arbitrary real isomorphism of doubled normals is not accepted
as a complex Thom identification. The ordered factors are the normal of f,
then the pullback of the normal of g. Throughout, the quotient/vertical
complex structure is the SG convention (u,v) ↦ (-v,u).

Sources: SG III.12, printed p.241, for the tangent embedding construction;
KA IV.5.19 and IV.5.21--5.22(a) for Thom transitivity, tubular construction and
the composition law. KA uses a
conjugate convention for its normal complex structure; its structural argument
is expanded here for the project's fixed SG convention. The supported Thom
direct-sum, naturality and open-extension results are used for actual maps on
noncompact total spaces. The composite normal comparison is joined to the actual
nested tubular map through a normalized reference and a whole-cylinder open
isotopy. The identity law uses the positive zero-rank Thom normalization.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle Manifold Topology
open scoped ContDiff TensorProduct

attribute [local instance] tangentBundleFullChartedSpace tangentBundle_full_isManifold
attribute [local instance] normalBundleTopology complexifiedNormalPullbackTopology

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {M N P : Type*}
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
  [TopologicalSpace P] [ChartedSpace G P] [IsManifold 𝓘(ℝ, G) ∞ P]


omit [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, F) ∞ N] in
/-- Successive finite-dimensional smooth embeddings give the actual smooth composite embedding. -/
theorem isSmoothEmbedding_comp
    (f : ContMDiffMap 𝓘(ℝ, E) 𝓘(ℝ, F) M N ∞)
    (g : ContMDiffMap 𝓘(ℝ, F) 𝓘(ℝ, G) N P ∞)
    (hf : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (hg : IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, G) ∞ g) :
    IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, G) ∞ (g.comp f) := by
  /- Stage 1: the existing embedding certificates make both original
  differentials injective. The chain rule identifies the differential of
  the actual g.comp f with their composite, hence it is injective as well.
  Stage 2: the finite-dimensional smooth immersion normal-form theorem
  supplies local inclusion charts for this composite. This establishes the
  local-normal-form IsImmersion predicate; smooth injectivity alone is not
  substituted for it. No properness or global separation is needed here.
  Stage 3: compose the given topological embeddings. This gives the induced
  topology on the composite image and completes IsSmoothEmbedding. -/
  have hderiv (x : M) :
      Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, G) (g.comp f) x) := by
    change Function.Injective
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, G) ((g : N → P) ∘ (f : M → N)) x)
    rw [mfderiv_comp x (g.contMDiff.mdifferentiable (by simp) (f x))
      (f.contMDiff.mdifferentiable (by simp) x)]
    exact (hg.isImmersion.mfderiv_injective (by simp) (f x)).comp
      (hf.isImmersion.mfderiv_injective (by simp) x)
  -- Use the full-real finite-dimensional normal form, then the actual induced topologies.
  exact ⟨isImmersion_of_injective_mfderiv (g.comp f) hderiv,
    hg.isEmbedding.comp hf.isEmbedding⟩

variable [T2Space M] [T2Space N] [T2Space P]
  [SecondCountableTopology M] [SecondCountableTopology N] [SecondCountableTopology P]

section Composition

open ComplexBundle
open scoped unitInterval

attribute [local instance] sumTopology isFiniteRank_sum isFiniteRank_pullback
  t2Space_totalSpace locallyCompactSpace_totalSpace

private theorem complexificationReIm_of_split
    {W U V : Type*} [AddCommGroup W] [Module ℝ W]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    (e : (ℂ ⊗[ℝ] W) →ₗ[ℂ] (ℂ ⊗[ℝ] U) × (ℂ ⊗[ℝ] V))
    (s : W ≃ₗ[ℝ] U × V)
    (he : ∀ (a : ℂ) (v : W), e (a ⊗ₜ[ℝ] v) =
      (a ⊗ₜ[ℝ] (s v).1, a ⊗ₜ[ℝ] (s v).2)) (w : ℂ ⊗[ℝ] W) :
    (complexificationReIm U (e w).1, complexificationReIm V (e w).2) =
      (((s (complexificationReIm W w).1).1, (s (complexificationReIm W w).2).1),
        ((s (complexificationReIm W w).1).2, (s (complexificationReIm W w).2).2)) := by
  induction w using TensorProduct.inductionOn with
  | tmul a v =>
    rw [he]
    simp only [(complexificationReIm_properties _).1, map_smul, Prod.smul_fst, Prod.smul_snd]
  | add u v hu hv =>
    simp only [map_add, Prod.fst_add, Prod.snd_add]
    exact congrArg₂ (· + ·) hu hv

private def timePreservingHomeomorphAtZero {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (H : ℝ × X ≃ₜ ℝ × Y) (htime : ∀ p, (H p).1 = p.1) : X ≃ₜ Y := by
  have hItime (p : ℝ × Y) : (H.symm p).1 = p.1 :=
    (htime (H.symm p)).symm.trans (congrArg Prod.fst (H.apply_symm_apply p))
  exact
    { toFun z := (H (0, z)).2
      invFun z := (H.symm (0, z)).2
      left_inv z := by
        have hp : (0, (H (0, z)).2) = H (0, z) := Prod.ext (htime (0, z)).symm rfl
        change (H.symm (0, (H (0, z)).2)).2 = z
        rw [hp]
        exact congrArg Prod.snd (H.symm_apply_apply (0, z))
      right_inv z := by
        have hp : (0, (H.symm (0, z)).2) = H.symm (0, z) :=
          Prod.ext (hItime (0, z)).symm rfl
        change (H (0, (H.symm (0, z)).2)).2 = z
        rw [hp]
        exact congrArg Prod.snd (H.apply_symm_apply (0, z))
      continuous_toFun := H.continuous.snd.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := H.symm.continuous.snd.comp (continuous_const.prodMk continuous_id) }

private theorem openPushforward_eq_of_timePreservingHomeomorph
    {X X₀ X₁ Y : Type*} [TopologicalSpace X] [TopologicalSpace X₀]
    [TopologicalSpace X₁] [TopologicalSpace Y]
    [T2Space Y] [LocallyCompactSpace Y]
    (H : ℝ × X₀ ≃ₜ ℝ × X₁) (htime : ∀ p, (H p).1 = p.1)
    (C : X ≃ₜ X₀) (B : X₀ ≃ₜ X₁) (τ : C(X₀, Y)) (hτ : IsOpenEmbedding τ)
    (G₀ G₁ : C(X, Y)) (hG₀ : IsOpenEmbedding G₀) (hG₁ : IsOpenEmbedding G₁)
    (h₀ : ∀ w, τ (B.symm (H (0, C w)).2) = G₀ w)
    (h₁ : ∀ w, τ (B.symm (H (1, C w)).2) = G₁ w) :
    compactSupportKZeroOpenPushforward G₀ hG₀ = compactSupportKZeroOpenPushforward G₁ hG₁ := by
  let Φ : ℝ × X → ℝ × Y := fun p ↦ (p.1, τ (B.symm (H (p.1, C p.2)).2))
  have hΦ : IsOpenEmbedding Φ := by
    have h := (IsOpenEmbedding.id.prodMap hτ).comp
      (((Homeomorph.refl ℝ).prodCongr B.symm).isOpenEmbedding.comp
        (H.isOpenEmbedding.comp ((Homeomorph.refl ℝ).prodCongr C).isOpenEmbedding))
    convert h using 1
    funext p
    apply Prod.ext
    · exact (htime (p.1, C p.2)).symm
    · rfl
  let K : ContinuousMap.Homotopy G₀ G₁ :=
    { toFun p := (Φ ((p.1 : ℝ), p.2)).2
      continuous_toFun := hΦ.continuous.snd.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := h₀
      map_one_left := h₁ }
  have hK : IsOpenEmbedding (fun p : I × X ↦ (p.1, K p)) :=
    isOpenEmbedding_parameter_comp_of_isOpenEmbedding (fun p ↦ (Φ p).2) hΦ
      (fun t : I ↦ (t : ℝ)) continuous_subtype_val
  exact compactSupportKZeroOpenPushforward_eq_of_isotopy hG₀ hG₁ K hK

private theorem supportedThomHom_nested_isotopy
    {X X₀ X₁ Z Y : Type*} [TopologicalSpace X] [TopologicalSpace X₀] [TopologicalSpace X₁]
    [TopologicalSpace Z] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [LocallyCompactSpace X] [LocallyCompactSpace Y]
    {E F : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    [IsFiniteRank E] [IsFiniteRank F]
    (hE : ContinuousHermitianMetric E) (hF : ContinuousHermitianMetric F) (ec : Iso E F)
    (Hsum : TotalSpace Unit F ≃ₜ Z) (C : TotalSpace Unit E ≃ₜ X₀)
    (H : ℝ × X₀ ≃ₜ ℝ × X₁) (htime : ∀ p, (H p).1 = p.1)
    (τ : C(X₀, Y)) (hτ : IsOpenEmbedding τ) (Q : Z ≃ₜ X₀)
    (NN : C(Z, Y)) (hNN : IsOpenEmbedding NN)
    (K : ContinuousMap.Homotopy (τ.comp ⟨Q, Q.continuous⟩) NN)
    (hK : IsOpenEmbedding (fun p : I × Z ↦ (p.1, K p)))
    (hEnd : ∀ w, (H (1, C w)).2 =
      (H (0, Q (Hsum (ec.totalHomeomorph w)))).2) :
    (compactSupportKZeroOpenPushforward (τ.comp ⟨C, C.continuous⟩)
      (hτ.comp C.isOpenEmbedding)).comp hE.supportedThomHom =
      (compactSupportKZeroOpenPushforward (NN.comp ⟨Hsum, Hsum.continuous⟩)
        (hNN.comp Hsum.isOpenEmbedding)).comp hF.supportedThomHom := by
  let B := timePreservingHomeomorphAtZero H htime
  let D : C(TotalSpace Unit E, Z) := ⟨Hsum ∘ ec.totalHomeomorph,
    Hsum.continuous.comp ec.totalHomeomorph.continuous⟩
  have hD : IsOpenEmbedding D := Hsum.isOpenEmbedding.comp ec.totalHomeomorph.isOpenEmbedding
  let G₀ : C(TotalSpace Unit E, Y) := τ.comp ⟨C, C.continuous⟩
  let G₁ : C(TotalSpace Unit E, Y) := (τ.comp ⟨Q, Q.continuous⟩).comp D
  let G₂ : C(TotalSpace Unit E, Y) := NN.comp D
  have hG₀ : IsOpenEmbedding G₀ := hτ.comp C.isOpenEmbedding
  have hG₁ : IsOpenEmbedding G₁ := (hτ.comp Q.isOpenEmbedding).comp hD
  have hG₂ : IsOpenEmbedding G₂ := hNN.comp hD
  have h₀ (w : TotalSpace Unit E) : τ (B.symm (H (0, C w)).2) = G₀ w :=
    congrArg τ (B.symm_apply_apply (C w))
  have h₁ (w : TotalSpace Unit E) : τ (B.symm (H (1, C w)).2) = G₁ w :=
    congrArg τ ((congrArg B.symm (hEnd w)).trans (B.symm_apply_apply _))
  have hpush₀ := openPushforward_eq_of_timePreservingHomeomorph H htime C B τ hτ
    G₀ G₁ hG₀ hG₁ h₀ h₁
  let K' : ContinuousMap.Homotopy G₁ G₂ := K.compContinuousMap D
  have hK' : IsOpenEmbedding (fun p : I × TotalSpace Unit E ↦ (p.1, K' p)) :=
    hK.comp (IsOpenEmbedding.id.prodMap hD)
  have hpush₁ := compactSupportKZeroOpenPushforward_eq_of_isotopy hG₁ hG₂ K' hK'
  let J : C(TotalSpace Unit F, Y) := NN.comp ⟨Hsum, Hsum.continuous⟩
  have hJ : IsOpenEmbedding J := hNN.comp Hsum.isOpenEmbedding
  have hcomp : compactSupportKZeroOpenPushforward G₂ hG₂ =
      (compactSupportKZeroOpenPushforward J hJ).comp
        (compactSupportKZeroHomeomorph ec.totalHomeomorph) := by
    have h := compactSupportKZeroOpenPushforward_comp ec.totalHomeomorph
      ec.totalHomeomorph.isOpenEmbedding J hJ
    rw [compactSupportKZeroOpenPushforward_homeomorph] at h
    exact h
  change (compactSupportKZeroOpenPushforward G₀ hG₀).comp hE.supportedThomHom = _
  rw [hpush₀, hpush₁, hcomp, AddMonoidHom.comp_assoc, hE.supportedThomHom_iso hF ec]

section NormalComparison

variable
  (f : ContMDiffMap 𝓘(ℝ, E) 𝓘(ℝ, F) M N ∞)
  (g : ContMDiffMap 𝓘(ℝ, F) 𝓘(ℝ, G) N P ∞)
  (hf : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
  (hg : IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, G) ∞ g)
  (hgf : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, G) ∞ (g.comp f))

local notation "TM" => TangentBundle 𝓘(ℝ, E) M
local notation "TN" => TangentBundle 𝓘(ℝ, F) N
local notation "Tf" => smoothTangentMap f
local notation "Tg" => smoothTangentMap g
local notation "Tgf" => smoothTangentMap (g.comp f)
local notation "νTf" => NormalBundle 𝓘(ℝ, E × E) 𝓘(ℝ, F × F) Tf
local notation "νTg" => NormalBundle 𝓘(ℝ, F × F) 𝓘(ℝ, G × G) Tg
local notation "νTgf" => NormalBundle 𝓘(ℝ, E × E) 𝓘(ℝ, G × G) Tgf
local notation "νTC" => NormalBundle 𝓘(ℝ, E × E) 𝓘(ℝ, G × G)
  (ContMDiffMap.comp (smoothTangentMap g) (smoothTangentMap f))
local notation "VTf" => NormalModel (E × E) (F × F)
local notation "VTg" => NormalModel (F × F) (G × G)
local notation "VTgf" => NormalModel (E × E) (G × G)
local notation "N₀" => TotalSpace VTgf νTgf
local notation "N₁" => TotalSpace (VTf × VTg) (νTf ×ᵇ ((Tf : TM → TN) *ᵖ νTg))

omit [T2Space M] [T2Space N] [T2Space P]
  [SecondCountableTopology M] [SecondCountableTopology N] [SecondCountableTopology P] in
private theorem exists_smooth_tangentNormalComposition_homotopy
    (hTC : IsImmersion 𝓘(ℝ, E × E) 𝓘(ℝ, G × G) ∞ ((Tg).comp Tf))
    (S : NormalEmbeddingCompositionSplitting f g hf.isImmersion hg.isImmersion hgf.isImmersion)
    (ST : NormalEmbeddingCompositionSplitting Tf Tg
      (isImmersion_smoothTangentMap f hf) (isImmersion_smoothTangentMap g hg) hTC)
    (Sf : TangentNormalSplitting f hf) (Sg : TangentNormalSplitting g hg)
    (Sgf : TangentNormalSplitting (g.comp f) hgf) :
    letI := normalBundleFiberBundle ((Tg).comp Tf) hTC
    letI := normalBundleFiberBundle Tgf (isImmersion_smoothTangentMap (g.comp f) hgf)
    ∃ (c : ∀ z : TM, νTC z ≃L[ℝ] νTgf z)
      (A : ℝ → ∀ z : TM, νTgf z ≃L[ℝ] (νTf z × νTg (Tf z)))
      (H : (ℝ × N₀) ≃ₜ (ℝ × N₁)),
      (∀ (z : TM) (v : G × G),
        c z ((LinearMap.range
          (mfderiv 𝓘(ℝ, E × E) 𝓘(ℝ, G × G) ((Tg).comp Tf) z).toLinearMap).mkQ v) =
        (LinearMap.range (mfderiv 𝓘(ℝ, E × E) 𝓘(ℝ, G × G) Tgf z).toLinearMap).mkQ v) ∧
      (∀ (t : ℝ) (z : N₀), H (t, z) = (t, (⟨z.proj, A t z.proj z.snd⟩ : N₁))) ∧
      (∀ (z : TM) (v : νTgf z), A 0 z v = ST.equiv z ((c z).symm v)) ∧
      (∀ (z : TM) (v : νTgf z), A 1 z v =
        ((Sf.equiv z).symm
          ((S.equiv z.proj (Sgf.equiv z v).1).1,
            (S.equiv z.proj (Sgf.equiv z v).2).1),
          (Sg.equiv (Tf z)).symm
            ((S.equiv z.proj (Sgf.equiv z v).1).2,
              (S.equiv z.proj (Sgf.equiv z v).2).2))) ∧
      ContMDiff (𝓘(ℝ, E × E).prod 𝓘(ℝ, VTgf))
        (𝓘(ℝ, E × E).prod 𝓘(ℝ, VTgf)) ∞
        (fun z : TotalSpace VTgf νTC ↦ (⟨z.proj, c z.proj z.snd⟩ : TotalSpace VTgf νTgf)) := by
  let := normalBundleFiberBundle ((Tg).comp Tf) hTC
  let := normalBundleFiberBundle Tgf (isImmersion_smoothTangentMap (g.comp f) hgf)
  have normal := exists_tangentNormalComposition_homotopy f g hf hg hgf hTC S ST Sf Sg Sgf
  let c := normal.choose
  let A := normal.choose_spec.choose
  let H := normal.choose_spec.choose_spec.choose
  have specification := normal.choose_spec.choose_spec.choose_spec
  have hc := specification.1
  have hH := specification.2.1
  have hA₀ := specification.2.2.1
  have hA₁ := specification.2.2.2
  have comparison := exists_tangentNormalComposition_comparison f g hf hg hgf hTC S ST
  let c' := comparison.choose
  have hc' := comparison.choose_spec.1
  have hcs' := comparison.choose_spec.2.1
  have hcc : c = c' := by
    funext z
    apply ContinuousLinearEquiv.ext
    funext v
    obtain ⟨w, rfl⟩ := (LinearMap.range
      (mfderiv 𝓘(ℝ, E × E) 𝓘(ℝ, G × G) ((Tg).comp Tf) z).toLinearMap).mkQ_surjective v
    exact (hc z w).trans (hc' z w).symm
  refine ⟨c, A, H, hc, hH, hA₀, hA₁, ?_⟩
  rw [hcc]
  exact hcs'.1

end NormalComparison

private theorem tangentEmbeddingPushforwardWith_comp
    (f : ContMDiffMap 𝓘(ℝ, E) 𝓘(ℝ, F) M N ∞)
    (g : ContMDiffMap 𝓘(ℝ, F) 𝓘(ℝ, G) N P ∞)
    (hf : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (hg : IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, G) ∞ g)
    (hgf : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, G) ∞ (g.comp f))
    (Sf : TangentNormalSplitting f hf) (Sg : TangentNormalSplitting g hg)
    (Sgf : TangentNormalSplitting (g.comp f) hgf)
    (Tf : TubularNeighborhood (smoothTangentMap f) (isImmersion_smoothTangentMap f hf))
    (Tg : TubularNeighborhood (smoothTangentMap g) (isImmersion_smoothTangentMap g hg))
    (Tgf : TubularNeighborhood (smoothTangentMap (g.comp f))
      (isImmersion_smoothTangentMap (g.comp f) hgf))
    (hCf : ContinuousHermitianMetric (ComplexifiedNormalPullback f))
    (hCg : ContinuousHermitianMetric (ComplexifiedNormalPullback g))
    (hCgf : ContinuousHermitianMetric (ComplexifiedNormalPullback (g.comp f))) :
    tangentEmbeddingPushforwardWith (g.comp f) hgf Sgf Tgf hCgf =
      (tangentEmbeddingPushforwardWith g hg Sg Tg hCg).comp
        (tangentEmbeddingPushforwardWith f hf Sf Tf hCf) := by
  /- Complexify the original real normal splitting with its positive factor order.
  The three-shear path compares the resulting real tubular map to the reference
  normalized by the actual nested derivative. The same transported nested tube
  is openly isotopic to this reference. Only the genuine complex isomorphism
  transports the Thom operator; the real homotopies act on open extensions.
  Finally use the nested operator identity. -/
  classical
  let TM := TangentBundle 𝓘(ℝ, E) M
  let TN := TangentBundle 𝓘(ℝ, F) N
  let TP := TangentBundle 𝓘(ℝ, G) P
  let TfMap := smoothTangentMap f
  let TgMap := smoothTangentMap g
  let TgfMap := smoothTangentMap (g.comp f)
  let νf := NormalBundle 𝓘(ℝ, E) 𝓘(ℝ, F) f
  let νg := NormalBundle 𝓘(ℝ, F) 𝓘(ℝ, G) g
  let νgf := NormalBundle 𝓘(ℝ, E) 𝓘(ℝ, G) (g.comp f)
  let νTf := NormalBundle 𝓘(ℝ, E × E) 𝓘(ℝ, F × F) TfMap
  let νTg := NormalBundle 𝓘(ℝ, F × F) 𝓘(ℝ, G × G) TgMap
  let νTgf := NormalBundle 𝓘(ℝ, E × E) 𝓘(ℝ, G × G) TgfMap
  let VTf := NormalModel (E × E) (F × F)
  let VTg := NormalModel (F × F) (G × G)
  let VTgf := NormalModel (E × E) (G × G)
  let Vg := NormalModel F G
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  let : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace F N
  let : T2Space TM := (tangentBundle_topology E M).1
  let : T2Space TN := (tangentBundle_topology F N).1
  let : T2Space TP := (tangentBundle_topology G P).1
  let : LocallyCompactSpace TM := ChartedSpace.locallyCompactSpace (E × E) TM
  let : LocallyCompactSpace TN := ChartedSpace.locallyCompactSpace (F × F) TN
  let : LocallyCompactSpace TP := ChartedSpace.locallyCompactSpace (G × G) TP
  let : SecondCountableTopology TM := (tangentBundle_topology E M).2.1
  let : SecondCountableTopology TN := (tangentBundle_topology F N).2.1
  let : SecondCountableTopology TP := (tangentBundle_topology G P).2.1
  let : ParacompactSpace TM := (tangentBundle_topology E M).2.2
  let : ParacompactSpace TN := (tangentBundle_topology F N).2.2
  let := normalBundleFiberBundle f hf.isImmersion
  let := normalBundleVectorBundle f hf.isImmersion
  let := normalBundleContMDiffVectorBundle f hf.isImmersion
  let := normalBundleFiberBundle g hg.isImmersion
  let := normalBundleVectorBundle g hg.isImmersion
  let := normalBundleContMDiffVectorBundle g hg.isImmersion
  let := normalBundleFiberBundle (g.comp f) hgf.isImmersion
  let := normalBundleVectorBundle (g.comp f) hgf.isImmersion
  let := normalBundleContMDiffVectorBundle (g.comp f) hgf.isImmersion
  let := normalBundleFiberBundle TfMap (isImmersion_smoothTangentMap f hf)
  let := normalBundleVectorBundle TfMap (isImmersion_smoothTangentMap f hf)
  let := normalBundleContMDiffVectorBundle TfMap (isImmersion_smoothTangentMap f hf)
  let := normalBundleFiberBundle TgMap (isImmersion_smoothTangentMap g hg)
  let := normalBundleVectorBundle TgMap (isImmersion_smoothTangentMap g hg)
  let := normalBundleContMDiffVectorBundle TgMap (isImmersion_smoothTangentMap g hg)
  let := normalBundleFiberBundle TgfMap (isImmersion_smoothTangentMap (g.comp f) hgf)
  let := normalBundleVectorBundle TgfMap (isImmersion_smoothTangentMap (g.comp f) hgf)
  let := normalBundleContMDiffVectorBundle TgfMap (isImmersion_smoothTangentMap (g.comp f) hgf)
  let S := (nonempty_normalEmbeddingCompositionSplitting f g hf.isImmersion
    hg.isImmersion hgf.isImmersion).some
  have hTcomp : TgMap.comp TfMap = TgfMap := by
    apply DFunLike.ext
    intro z
    change (⟨g (f z.proj), mfderiv 𝓘(ℝ, F) 𝓘(ℝ, G) g (f z.proj)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f z.proj z.snd)⟩ : TP) =
      ⟨g (f z.proj), mfderiv 𝓘(ℝ, E) 𝓘(ℝ, G) (g.comp f) z.proj z.snd⟩
    have hd := mfderiv_comp z.proj (g.contMDiff.mdifferentiable (by simp) _)
      (f.contMDiff.mdifferentiable (by simp) _)
    rw [show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, G) (g.comp f) z.proj =
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, G) g (f z.proj)).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f z.proj) from hd]
    rfl
  have hTC : IsImmersion 𝓘(ℝ, E × E) 𝓘(ℝ, G × G) ∞ (TgMap.comp TfMap) := by
    rw [hTcomp]
    exact isImmersion_smoothTangentMap (g.comp f) hgf
  let νTC := NormalBundle 𝓘(ℝ, E × E) 𝓘(ℝ, G × G) (TgMap.comp TfMap)
  let := normalBundleFiberBundle (TgMap.comp TfMap) hTC
  let := normalBundleVectorBundle (TgMap.comp TfMap) hTC
  let := normalBundleContMDiffVectorBundle (TgMap.comp TfMap) hTC
  have derivative := exists_tangentNestedTube_normalDerivative f g hf hg Tf Tg Sg hTC
  let ST := derivative.choose
  have hST := derivative.choose_spec
  have normal := exists_smooth_tangentNormalComposition_homotopy f g hf hg hgf hTC S ST Sf Sg Sgf
  let c := normal.choose
  let H := normal.choose_spec.choose_spec.choose
  have specification := normal.choose_spec.choose_spec.choose_spec
  have hc := specification.1
  have hH := specification.2.1
  have hA₀ := specification.2.2.1
  have hA₁ := specification.2.2.2.1
  have hcs := specification.2.2.2.2
  let Bf := ComplexifiedNormalPullback f
  let BgC := ComplexifiedNormalPullback g
  let Bgf := ComplexifiedNormalPullback (g.comp f)
  let j : C(TM, TN) := ⟨TfMap, TfMap.contMDiff.continuous⟩
  let Bsum := Bf ×ᵇ ((j : TM → TN) *ᵖ BgC)
  let := isFiniteRank_complexifiedNormalPullback f hf.isImmersion
  let := isFiniteRank_complexifiedNormalPullback g hg.isImmersion
  let := isFiniteRank_complexifiedNormalPullback (g.comp f) hgf.isImmersion
  let := isFiniteRank_pullback (E := BgC) j
  let Bg := (π F (TangentSpace 𝓘(ℝ, F)) : TN → N) *ᵖ νg
  let Dg := Bg ×ᵇ Bg
  let Wg := Vg × Vg
  let Rsum := νTf ×ᵇ ((j : TM → TN) *ᵖ Dg)
  let Xsum := TotalSpace (VTf × Wg) Rsum
  let := complexificationTopology Vg Bg
  have transport := exists_tangentTubular_real_transport f hf Tf Vg Bg Sf
    (isFiniteRank_complexifiedNormalPullback g hg.isImmersion)
  let e := transport.choose
  let R := transport.choose_spec.choose
  have transportData := transport.choose_spec.choose_spec
  have hR := transportData.1
  have hRc := transportData.2.1
  have hRic := transportData.2.2.1
  have hRzero := transportData.2.2.2.2
  have nested := exists_tangentNestedTube f g hf hg Tf Tg Sf Sg hCf hCg e R hR
  let NN := nested.choose
  let hNN := nested.choose_spec.choose
  have nestedData := nested.choose_spec.choose_spec
  have hNNformula := nestedData.1
  have hNNzero := nestedData.2.1
  have hNNpush := nestedData.2.2
  have complexIso := exists_complexifiedNormalPullback_composition_iso
    f g hf.isImmersion hg.isImmersion hgf.isImmersion S
  let ec := complexIso.choose
  have hec := complexIso.choose_spec
  let Xcf := TotalSpace Unit Bgf
  let Xcs := TotalSpace Unit Bsum
  let N₀ := TotalSpace VTgf νTgf
  let N₁ := TotalSpace (VTf × VTg) (νTf ×ᵇ ((j : TM → TN) *ᵖ νTg))
  let Cgf := complexifiedNormalTotalHomeomorph (g.comp f) hgf Sgf
  let Hsum := tangentNormalSumHomeomorph f g hf Sf
  -- Scalar extension has the original positive real/imaginary ordering on every tensor.
  have hecReIm (z : TM) (w : Bgf z) :=
    complexificationReIm_of_split (ec.linearEquiv z).toLinearMap
      (S.equiv z.proj).toLinearEquiv (hec z) w
  let J : Xsum → N₁ := fun z ↦
    ⟨z.proj, (z.snd.1, (Sg.equiv (TfMap z.proj)).symm z.snd.2)⟩
  have hAendpoint (w : Xcf) : (H (1, Cgf w)).2 = J (Hsum (ec.totalHomeomorph w)) := by
    let z := w.proj
    let v := (Sgf.equiv z).symm (complexificationReIm (νgf z.proj) w.snd)
    let L₁ (p : (νf z.proj × νf z.proj) × (νg (f z.proj) × νg (f z.proj))) :=
      ((Sf.equiv z).symm p.1, (Sg.equiv (TfMap z)).symm p.2)
    have hv : Sgf.equiv z v = complexificationReIm (νgf z.proj) w.snd :=
      (Sgf.equiv z).apply_symm_apply _
    let changeCoordinates (p : νgf z.proj × νgf z.proj) :=
      L₁ (((S.equiv z.proj p.1).1, (S.equiv z.proj p.2).1),
        ((S.equiv z.proj p.1).2, (S.equiv z.proj p.2).2))
    have hvalue := (hA₁ z v).trans (congrArg changeCoordinates hv)
    have hend := hvalue.trans (congrArg L₁ (hecReIm z w.snd).symm)
    exact (congrArg Prod.snd (hH 1 (Cgf w))).trans (TotalSpace.ext rfl (heq_of_eq hend))
  -- Restrict the given normal cylinder at zero without choosing a different comparison.
  have hHtime (p : ℝ × N₀) : (H p).1 = p.1 := congrArg Prod.fst (hH p.1 p.2)
  let H₀ := timePreservingHomeomorphAtZero H hHtime
  have hH₀ (z : N₀) : H₀ z = ⟨z.proj, ST.equiv z.proj ((c z.proj).symm z.snd)⟩ := by
    exact (congrArg Prod.snd (hH 0 z)).trans
      (TotalSpace.ext rfl (heq_of_eq (hA₀ z.proj z.snd)))
  -- This reference uses the same actual nested derivative, splitting and canonical c.
  let L (z : TM) : Rsum z ≃L[ℝ] νTgf z :=
    (((ContinuousLinearEquiv.refl ℝ (νTf z)).prodCongr
      (Sg.equiv (TfMap z)).symm).trans (ST.equiv z).symm).trans (c z)
  have reference := exists_tangentNestedTube_referenceDiffeomorph f g hf hg hgf hTC ST Sg c hcs
  let Q := reference.choose
  have hQ := reference.choose_spec
  have hQL (z : Xsum) : Q z = ⟨z.proj, L z.proj z.snd⟩ := hQ z
  have hvertical := fun z : TM ↦ @tangentNestedTube_reference_normalDerivative E F G
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance M N P
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance f g hf hg Tf Tg Sg hTC ST c
    z (hST z) (hc z) (L z) (fun _ ↦ rfl)
  have hH₀Q (z : Xsum) : H₀ (Q z) = J z := by
    let w := (z.snd.1, (Sg.equiv (TfMap z.proj)).symm z.snd.2)
    have hw : ST.equiv z.proj ((c z.proj).symm (L z.proj z.snd)) = w := by
      change ST.equiv z.proj ((c z.proj).symm (c z.proj ((ST.equiv z.proj).symm w))) = w
      exact (congrArg (ST.equiv z.proj) ((c z.proj).symm_apply_apply _)).trans
        ((ST.equiv z.proj).apply_symm_apply w)
    exact (congrArg H₀ (hQL z)).trans ((hH₀ ⟨z.proj, L z.proj z.snd⟩).trans
      (TotalSpace.ext rfl (heq_of_eq hw)))
  let τN : C(N₀, TP) := Tgf.totalMap TgfMap (isImmersion_smoothTangentMap (g.comp f) hgf)
  have hτN : IsOpenEmbedding τN :=
    Tgf.target.isOpen.isOpenEmbedding_subtypeVal.comp
      Tgf.diffeomorph.toHomeomorph.isOpenEmbedding
  have hEnd (w : Xcf) : (H (1, Cgf w)).2 =
      (H (0, Q (Hsum (ec.totalHomeomorph w)))).2 :=
    (hAendpoint w).trans (hH₀Q (Hsum (ec.totalHomeomorph w))).symm
  -- The same normalized reference is joined to the actual transported nested tube.
  have isotopyRule := exists_tangentNestedTube_openIsotopy f g hf hg hgf Tf Tg Tgf Sg
  unfold HasTangentNestedTubeOpenIsotopy at isotopyRule
  let τref : C(Xsum, TP) := τN.comp ⟨Q, Q.contMDiff.continuous⟩
  have isotopy : ∃ K : ContinuousMap.Homotopy τref NN,
      IsOpenEmbedding (fun p : I × Xsum ↦ (p.1, K p)) ∧
        ∀ (t : I) (z : TM), K (t, ⟨z, 0⟩) = TgfMap z := by
    refine isotopyRule L Q ?_ ?_ R ?_ ?_ ?_ NN hNN ?_ ?_
    · exact hQL
    · exact hvertical
    · exact hRc
    · exact hRic
    · exact hRzero
    · exact hNNformula
    · exact hNNzero
  have hpush := supportedThomHom_nested_isotopy hCgf (hCf.sum (hCg.pullback j)) ec Hsum Cgf
    H hHtime τN hτN Q.toHomeomorph NN hNN isotopy.choose isotopy.choose_spec.1 hEnd
  exact hpush.trans hNNpush

-- Normalize the original complexified normal splitting and nested pushforward maps.
-- Human-verified.
-- - Functoriality of pushforwards and the projection formula. The review covers the theorem
--   statement and its documented mathematical correspondence.
/-- The actual tangent embedding pushforward preserves proper smooth composition. -/
theorem tangentEmbeddingPushforward_comp
    (f : ContMDiffMap 𝓘(ℝ, E) 𝓘(ℝ, F) M N ∞)
    (g : ContMDiffMap 𝓘(ℝ, F) 𝓘(ℝ, G) N P ∞)
    (hf : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (hg : IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, G) ∞ g)
    (hpf : IsProperMap f) (hpg : IsProperMap g) :
    tangentEmbeddingPushforward (g.comp f) (isSmoothEmbedding_comp f g hf hg)
        (hpg.comp hpf) =
      (tangentEmbeddingPushforward g hg hpg).comp
        (tangentEmbeddingPushforward f hf hpf) := by
  unfold tangentEmbeddingPushforward
  apply tangentEmbeddingPushforwardWith_comp

end Composition

-- Human-verified.
-- - Functoriality of pushforwards and the projection formula. The review covers the theorem
--   statement and its documented mathematical correspondence.
/-- The identity embedding has the positively normalized identity compact-support pushforward. -/
theorem tangentEmbeddingPushforward_id :
    letI : T2Space (TangentBundle 𝓘(ℝ, E) M) := (tangentBundle_topology E M).1
    letI : LocallyCompactSpace (TangentBundle 𝓘(ℝ, E) M) :=
      ChartedSpace.locallyCompactSpace (E × E) (TangentBundle 𝓘(ℝ, E) M)
    tangentEmbeddingPushforward (ContMDiffMap.id (I := 𝓘(ℝ, E)) (M := M) (n := ∞))
        IsSmoothEmbedding.id isProperMap_id =
      AddMonoidHom.id (CompactSupportKZero (TangentBundle 𝓘(ℝ, E) M)) := by
  /- The differential of the original identity has full range, so its normal
  quotient and its actual complexification are zero fibers. For any selected
  splitting and tube, the tubular map is therefore the inverse of the actual
  zero-section homeomorphism: its zero-section formula determines every point.
  The zero-rank Thom formula and inverse homeomorphism transport cancel on the
  original compact-support group. This applies directly to the choices in the
  existing definition; no change of those choices is needed. -/
  classical
  let I := 𝓘(ℝ, E)
  let TM := TangentBundle I M
  let f₀ := ContMDiffMap.id (I := I) (M := M) (n := ∞)
  let : T2Space TM := (tangentBundle_topology E M).1
  let : LocallyCompactSpace TM := ChartedSpace.locallyCompactSpace (E × E) TM
  -- Full differential range makes each original real normal quotient the zero space.
  have hnormal (x : M) : Subsingleton (NormalBundle I I f₀ x) := by
    change Subsingleton (TangentSpace I x ⧸
      LinearMap.range (mfderiv I I (id : M → M) x).toLinearMap)
    rw [mfderiv_id]
    change Subsingleton (TangentSpace I x ⧸ LinearMap.range (LinearMap.id))
    rw [LinearMap.range_id]
    infer_instance
  let (x : M) : Subsingleton (NormalBundle I I f₀ x) := hnormal x
  let : ∀ z : TM, Subsingleton (ComplexifiedNormalPullback f₀ z) := fun z ↦ by
    let := hnormal z.proj
    change Subsingleton (ℂ ⊗[ℝ] NormalBundle I I f₀ z.proj)
    infer_instance
  let : ComplexBundle.IsFiniteRank (ComplexifiedNormalPullback f₀) :=
    isFiniteRank_complexifiedNormalPullback f₀ IsSmoothEmbedding.id.isImmersion
  have htangent (z : TM) : smoothTangentMap f₀ z = z := by
    change (⟨z.proj, mfderiv I I (id : M → M) z.proj z.snd⟩ : TM) = z
    rw [mfderiv_id]
    rfl
  -- Every actual tube on these zero fibers is the same inverse zero-section map.
  have hWith (S : TangentNormalSplitting f₀ IsSmoothEmbedding.id)
      (T : TubularNeighborhood (smoothTangentMap f₀)
        (isImmersion_smoothTangentMap f₀ IsSmoothEmbedding.id))
      (h : ComplexBundle.ContinuousHermitianMetric (ComplexifiedNormalPullback f₀)) :
      tangentEmbeddingPushforwardWith f₀ IsSmoothEmbedding.id S T h =
        AddMonoidHom.id (CompactSupportKZero TM) := by
    let X := TotalSpace Unit (ComplexifiedNormalPullback f₀)
    let νT := NormalBundle 𝓘(ℝ, E × E) 𝓘(ℝ, E × E) (smoothTangentMap f₀)
    let VT := NormalModel (E × E) (E × E)
    let (z : TM) : Subsingleton (νT z) :=
      ⟨fun v w ↦ (S.equiv z).injective (Subsingleton.elim _ _)⟩
    let τ := tangentEmbeddingTubularMap f₀ IsSmoothEmbedding.id S T
    let he := isOpenEmbedding_tangentEmbeddingTubularMap f₀ IsSmoothEmbedding.id S T
    let : T2Space X := he.isEmbedding.t2Space
    let : LocallyCompactSpace X := he.locallyCompactSpace
    let e := ComplexBundle.zeroSectionHomeomorph (E := ComplexifiedNormalPullback f₀)
    have hzero (z : TM) : τ ⟨z, 0⟩ = z := by
      have hC : complexifiedNormalTotalHomeomorph f₀ IsSmoothEmbedding.id S ⟨z, 0⟩ =
          (⟨z, 0⟩ : TotalSpace VT νT) := by
        apply TotalSpace.ext
        · rfl
        · exact heq_of_eq (Subsingleton.elim _ _)
      change T.totalMap (smoothTangentMap f₀)
        (isImmersion_smoothTangentMap f₀ IsSmoothEmbedding.id)
        (complexifiedNormalTotalHomeomorph f₀ IsSmoothEmbedding.id S ⟨z, 0⟩) = z
      rw [hC]
      exact (T.map_zero z).trans (htangent z)
    have hτ : (τ : X → TM) = e.symm := by
      funext z
      have hz : z = (⟨z.proj, 0⟩ : X) :=
        TotalSpace.ext rfl (heq_of_eq (Subsingleton.elim _ _))
      exact (congrArg τ hz).trans (hzero z.proj)
    -- The positive zero-rank Thom unit is transport by e, so the same inverse transport cancels.
    change (compactSupportKZeroOpenPushforward τ he).comp h.supportedThomHom = _
    have hpush : compactSupportKZeroOpenPushforward τ he =
        compactSupportKZeroHomeomorph e.symm := by
      simpa only [hτ] using compactSupportKZeroOpenPushforward_homeomorph e.symm
    rw [ComplexBundle.ContinuousHermitianMetric.supportedThomHom_zeroRank, hpush]
    exact compactSupportKZeroHomeomorph_symm e
  unfold tangentEmbeddingPushforward
  exact hWith _ _ _

end AtiyahSinger
