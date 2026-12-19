/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.AssociatedSphereCotangentSplitting
public import LeanPool.AtiyahSinger.Geometry.AssociatedSphereDiscreteProduct
public import LeanPool.AtiyahSinger.Geometry.CotangentProduct

/-!
# The actual cotangent product over a zero-dimensional base

Public module ID: M1074.

The original sphere gauge and its cotangent action determine the same
inverse-differential transport on the original total cotangent bundle.
Every tangent vector is vertical because the base tangent space is zero.
The fiber-inclusion derivative therefore determines the entire comparison,
including the inverse sphere differential in the native cotangent action.
The supplied horizontal lift and both quotient maps are retained throughout.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle
open scoped Manifold ContDiff

attribute [local instance] continuousSMul_orthogonalSphere
  continuousSMul_orthogonalSphereCotangent verticalTangentTopology

variable {r : ℕ} {P B : Type*} [TopologicalSpace P] [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin 0)) B] [IsManifold (𝓡 0) ∞ B]
  [MulAction (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  {projection : P → B} (S : SmoothOrthogonalPrincipalAtlas r (𝓡 0) projection)

local notation "G" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "E" => EuclideanSpace ℝ (Fin 0)
local notation "V" => EuclideanSpace ℝ (Fin r)
local notation "Iprod" => 𝓘(ℝ, E × V)
local notation "Z" => AssociatedBundle G P (OrthogonalSphere r)
local notation "X" => CotangentTotalSpace (n := 0) (M := B)
local notation "Y" => CotangentTotalSpace (n := r) (M := OrthogonalSphere r)
local notation "Q" => PrincipalBundlePullback (cotangentProjection (n := 0) (M := B)) projection

private theorem zeroDimensionalCovector_eq_zero (f : E →L[ℝ] ℝ) : f = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  exact (congrArg f (Subsingleton.elim v 0)).trans f.map_zero

private theorem comp_eq_coprod_of_vertical {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (d : E × W →L[ℝ] E × W) (l : E × W →L[ℝ] ℝ)
    (f : E →L[ℝ] ℝ) (g : W →L[ℝ] ℝ) (h : ∀ v, l (d v) = g v.2) :
    l.comp d = f.coprod g := by
  apply ContinuousLinearMap.ext
  intro v
  change l (d v) = f v.1 + g v.2
  rw [h, zeroDimensionalCovector_eq_zero f, zero_apply, zero_add]

private theorem totalSpace_eq_of_pair_eq {M W : Type*}
    (a b : M × W) (h : a = b) :
    (⟨a.1, a.2⟩ : TotalSpace W (fun _ : M ↦ W)) = ⟨b.1, b.2⟩ :=
  congrArg (fun t : M × W ↦ (⟨t.1, t.2⟩ : TotalSpace W (fun _ : M ↦ W))) h

-- The actual vertical kernel and its dependent covector evaluation are kept in one comparison.
private theorem inverse_prodMap_of_vertical_image {Horizontal Vertical : Type*}
    [NormedAddCommGroup Horizontal] [NormedSpace ℝ Horizontal] [Subsingleton Horizontal]
    [NormedAddCommGroup Vertical] [NormedSpace ℝ Vertical]
    (d : (Horizontal × Vertical) ≃L[ℝ] (Horizontal × Vertical))
    (g : Vertical ≃L[ℝ] Vertical) (i : Vertical →L[ℝ] (Horizontal × Vertical))
    (h : ∀ v, d (i v) = (0, g v)) (v : Horizontal × Vertical) :
    d.symm v = i (g.symm v.2) := by
  apply d.injective
  exact (d.apply_symm_apply v).trans
    ((Prod.ext (Subsingleton.elim _ _) (g.apply_symm_apply v.2).symm).trans
      (h (g.symm v.2)).symm)

omit [IsManifold (𝓡 0) ∞ B] in
private theorem mfderiv_comp_of_const_fst
    {W A C D : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace A] [ChartedSpace W A]
    [TopologicalSpace C] [ChartedSpace (E × W) C]
    [TopologicalSpace D] [ChartedSpace W D]
    (i : A → C) (d : C → B × D) (g : A → D) (b : B) (x : A) :
    letI : ChartedSpace (E × W) (B × D) := prodChartedSpace E B W D
    MDifferentiableAt 𝓘(ℝ, W) 𝓘(ℝ, E × W) i x →
    MDifferentiableAt 𝓘(ℝ, E × W) 𝓘(ℝ, E × W) d (i x) →
    MDifferentiableAt 𝓘(ℝ, W) 𝓘(ℝ, W) g x →
    (d ∘ i = fun y ↦ (b, g y)) → ∀ v : W,
      mfderiv 𝓘(ℝ, E × W) 𝓘(ℝ, E × W) d (i x)
        (mfderiv 𝓘(ℝ, W) 𝓘(ℝ, E × W) i x v) = (0, mfderiv 𝓘(ℝ, W) 𝓘(ℝ, W) g x v) := by
  let : ChartedSpace (E × W) (B × D) := prodChartedSpace E B W D
  intro hi hd hg h v
  have hc := mfderiv_comp x hd hi
  rw [h] at hc
  have hp : mfderiv 𝓘(ℝ, W) 𝓘(ℝ, E × W) (fun y ↦ (b, g y)) x =
      (0 : W →L[ℝ] E).prod (mfderiv 𝓘(ℝ, W) 𝓘(ℝ, W) g x) := by
    rw [modelWithCornersSelf_prod, mfderiv_prodMk mdifferentiableAt_const hg, mfderiv_const]
    rfl
  exact DFunLike.congr_fun (hc.symm.trans hp) v

/-- Over a zero-dimensional base the original gauge product is the inverse differential lift. -/
theorem associatedSphereCotangentProduct_inverseDifferential_of_base_dim_zero :
    letI := S.toIsPrincipalBundle
    letI := associatedSphereChartedSpace S
    letI := associatedSphereIsManifold S
    letI : ChartedSpace (E × V) (B × OrthogonalSphere r) :=
      prodChartedSpace E B V (OrthogonalSphere r)
    letI : IsManifold Iprod ∞ (B × OrthogonalSphere r) := by
      rw [modelWithCornersSelf_prod]
      exact IsManifold.prod (I := 𝓡 0) (I' := 𝓡 r) B (OrthogonalSphere r)
    ∀ (H : SmoothHorizontalLift (smoothAssociatedSphereProjection S)) (θ : C(P, G))
      (d : Z ≃ₘ⟮Iprod, Iprod⟯ (B × OrthogonalSphere r))
      (_hd : ∀ (p : P) (y : OrthogonalSphere r),
        d (associatedBundleMk G P (OrthogonalSphere r) p y) = (projection p, θ p • y))
      (e : AssociatedBundle G Q Y ≃ₜ X × Y)
      (_he : ∀ (p : Q) (y : Y),
        e (associatedBundleMk G Q Y p y) = (p.val.1, θ p.val.2 • y)),
      let c := ((associatedSphereCotangentHomeomorph S H).symm.trans e).trans
        (cotangentProductModelHomeomorph (n := 0) (m := r) B (OrthogonalSphere r)).symm
      ∀ z, c z = ⟨d z.proj, z.snd.comp (mfderiv Iprod Iprod d.symm (d z.proj))⟩ := by
  let := S.toIsPrincipalBundle
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let : ChartedSpace (E × V) (B × OrthogonalSphere r) :=
    prodChartedSpace E B V (OrthogonalSphere r)
  let : IsManifold Iprod ∞ (B × OrthogonalSphere r) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I := 𝓡 0) (I' := 𝓡 r) B (OrthogonalSphere r)
  intro H θ d hd e he
  dsimp only
  let D := smoothAssociatedSphereProjection S
  let hD := associatedSphereProjection_isSubmersion S
  let := verticalTangentFiberBundle D hD
  let := verticalTangentVectorBundle D hD
  let := verticalTangentContMDiffVectorBundle D hD
  let split := H.cotangentSplitHomeomorph D hD
  let a := associatedSphereCotangentHomeomorph S H
  let prod := cotangentProductModelHomeomorph (n := 0) (m := r) B (OrthogonalSphere r)
  -- Zero base tangent makes every original tangent vector a member of the actual vertical kernel.
  let vertical (x : Z) (v : E × V) : VerticalTangentFiber Iprod (𝓡 0) (D : Z → B) x :=
    ⟨v, by
      change (mfderiv Iprod (𝓡 0) D x v : E) = 0
      exact @Subsingleton.elim E inferInstance _ _⟩
  intro z
  obtain ⟨w, rfl⟩ := a.surjective z
  induction w using Quotient.inductionOn with
  | h w =>
    let p := w.1
    let η := w.2
    let representative := associatedBundleMk G Q Y p η
    let z := a representative
    let covector : (E × V) →L[ℝ] ℝ := z.snd
    let horizontal : E →L[ℝ] ℝ := p.val.1.snd
    let verticalCovector : V →L[ℝ] ℝ := (θ p.val.2 • η).snd
    have hrestore : a.symm z = representative := a.symm_apply_apply representative
    have hrepresentative := (congrArg e hrestore).trans (he p η)
    let Output := TotalSpace ((E × V) →L[ℝ] ℝ)
      (fun _ : B × OrthogonalSphere r ↦ (E × V) →L[ℝ] ℝ)
    let derivative : (E × V) →L[ℝ] (E × V) := mfderiv Iprod Iprod d.symm (d z.proj)
    change (prod.symm (e (a.symm z)) : Output) =
      ⟨d z.proj, covector.comp derivative⟩
    have hvalue : (prod.symm (e (a.symm z)) : Output) =
        ⟨(p.val.1.proj, (θ p.val.2 • η).proj), p.val.1.snd.coprod (θ p.val.2 • η).snd⟩ :=
      congrArg (fun t : X × Y ↦ (prod.symm t : Output)) hrepresentative
    let z₀ := associatedBundleMk G P (OrthogonalSphere r) p.val.2 η.proj
    let i := associatedBundleMk G P (OrthogonalSphere r) p.val.2
    let g := orthogonalSphereDiffeomorph r (θ p.val.2)
    let di := mfderiv (𝓡 r) Iprod i η.proj
    let dg := (g.toOpenPartialHomeomorph_mdifferentiable (by simp)).mfderiv
      (show η.proj ∈ g.toHomeomorph.toOpenPartialHomeomorph.source from Set.mem_univ _)
    let dd := (d.toOpenPartialHomeomorph_mdifferentiable (by simp)).mfderiv
      (show z₀ ∈ d.toHomeomorph.toOpenPartialHomeomorph.source from Set.mem_univ _)
    let fi := associatedSphereFiberTangentEquiv S p.val.2 η.proj
    have hfi (v : V) : (fi v).val = di v :=
      (exists_associatedSphereFiberTangentEquiv S p.val.2 η.proj).choose_spec v
    have hsplit : H.cotangentSplitMap D z =
        ⟨z₀, p.val.1.snd, (associatedSphereCotangentRepresentative S p.val.2 η).snd⟩ := by
      have ha := (exists_associatedSphereCotangentHomeomorph S H).choose_spec p η
      exact ((SmoothHorizontalLift.exists_cotangentSplitHomeomorph D hD H).choose_spec.1 z).symm
        |>.trans ((congrArg split ha).trans (split.apply_symm_apply _))
    have hz : z.proj = z₀ := congrArg TotalSpace.proj hsplit
    -- The splitting records the original covector on every actual fiber-inclusion derivative.
    have hcov (v : V) : covector (di v) = η.snd v := by
      have h := congrArg (fun t ↦ t.snd.2 (vertical t.proj (di v))) hsplit
      change z.snd (di v) = η.snd (fi.symm (vertical z₀ (di v))) at h
      have hv : vertical z₀ (di v) = fi v := by
        apply Subtype.ext
        exact (hfi v).symm
      exact h.trans ((congrArg (fun w ↦ η.snd (fi.symm w)) hv).trans
        (congrArg η.snd (fi.symm_apply_apply v)))
    -- Differentiate the same representative formula; its first component is constant.
    have hcoord (v : V) : dd (di v) = (0, dg v) :=
      mfderiv_comp_of_const_fst i d g (projection p.val.2) η.proj
        ((smoothAssociatedSphereFiberInclusion S p.val.2).contMDiff.mdifferentiable
          (by simp) η.proj) (d.mdifferentiable (by simp) (i η.proj))
        (g.mdifferentiable (by simp) η.proj) (funext (hd p.val.2)) v
    have hinverse (v : E × V) : derivative v = di (dg.symm v.2) := by
      dsimp only [derivative]
      rw [hz]
      exact inverse_prodMap_of_vertical_image dd dg di hcoord v
    have hpoint : d z.proj = (p.val.1.proj, (θ p.val.2 • η).proj) :=
      (congrArg d hz).trans ((hd p.val.2 η.proj).trans (Prod.ext p.property.symm rfl))
    have hvertical (v : E × V) : covector (derivative v) = verticalCovector v.2 :=
      (congrArg covector (hinverse v)).trans (hcov (dg.symm v.2))
    have hmap : covector.comp derivative = horizontal.coprod verticalCovector :=
      comp_eq_coprod_of_vertical (W := V) derivative covector horizontal verticalCovector hvertical
    have hpair :
        ((p.val.1.proj, (θ p.val.2 • η).proj), horizontal.coprod verticalCovector) =
          (d z.proj, covector.comp derivative) :=
      Prod.ext hpoint.symm hmap.symm
    have hpacked : (⟨(p.val.1.proj, (θ p.val.2 • η).proj), horizontal.coprod verticalCovector⟩ :
        Output) = ⟨d z.proj, covector.comp derivative⟩ :=
      totalSpace_eq_of_pair_eq (M := B × OrthogonalSphere r) (W := (E × V) →L[ℝ] ℝ) _ _ hpair
    exact hvalue.trans hpacked

end AtiyahSinger
