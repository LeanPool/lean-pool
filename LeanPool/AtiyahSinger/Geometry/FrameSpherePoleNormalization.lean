/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.FrameSphereStereographic
public import LeanPool.AtiyahSinger.Geometry.SphereTangentCoordinates

/-!
# The two original frame-sphere stereographic normalizations

Public module ID: M1247.

The original whole-vector-bundle stereographic coordinate is twice the
normalized pole coordinate used by the Bott class. The equality below keeps
the actual frame, original sphere quotient and native bundle point. It is
valid in every rank and does not identify tangent and cotangent rescalings.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle TopologicalSpace
open scoped Manifold ContDiff

/-- The affine fiber curve starts at the original vector. -/
theorem totalSpace_affine_zero {B R : Type*} {V : B → Type*}
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    (z : TotalSpace R V) (v : V z.proj) :
    (⟨z.proj, z.snd + (0 : ℝ) • v⟩ : TotalSpace R V) = z := by
  rw [zero_smul, add_zero]

/-- Changing the index of a submodule equivalence preserves its ambient value. -/
theorem cast_submoduleContinuousLinearEquiv_apply_val {X E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : X → Submodule ℝ E} {x y : X} (h : x = y) (e : V ≃L[ℝ] S x) (v : V) :
    ((show V ≃L[ℝ] S y from h ▸ e) v).val = (e v).val := by
  subst y
  rfl

/-- The derivative along a real curve through two smooth maps. -/
theorem mfderiv_comp_comp_apply {E F H K X Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace K]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace Y] [ChartedSpace K Y]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (curve : ℝ → V) (f : V → X) (g : X → Y) {x : V} {D : ℝ →L[ℝ] V}
    (hcurve : HasFDerivAt curve D 0) (hx : curve 0 = x)
    (hf : MDifferentiableAt 𝓘(ℝ, V) I f x)
    (hg : MDifferentiableAt I J g (f x)) (v : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) J (g ∘ f ∘ curve) 0 v =
      mfderiv I J g (f x) (mfderiv 𝓘(ℝ, V) I f x (D v)) := by
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, V)) (I'' := J) 0
    (hx.symm ▸ hg.comp x hf) hcurve.hasMFDerivAt.mdifferentiableAt
  rw [hx, hcurve.hasMFDerivAt.mfderiv, mfderiv_comp x hg hf] at hcomp
  exact DFunLike.congr_fun hcomp v

/-- Differentiating a smooth family of real curves at zero gives a smooth tangent vector. -/
theorem contMDiff_tangent_of_curve_family {E F H K X Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace K]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace Y] [ChartedSpace K Y]
    [IsManifold I ∞ X] [IsManifold J ∞ Y] (curve : X → ℝ → Y)
    (smooth : ContMDiff (I.prod 𝓘(ℝ, ℝ)) J ∞ (Function.uncurry curve)) :
    ContMDiff I (J.prod 𝓘(ℝ, F)) ∞ (fun x ↦
      (⟨curve x 0, mfderiv 𝓘(ℝ, ℝ) J (curve x) 0
        ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1)⟩ : TangentBundle J Y)) := by
  have base : ContMDiff I J ∞ (fun x ↦ curve x 0) :=
    smooth.comp (contMDiff_id.prodMk contMDiff_const)
  intro x
  apply Bundle.contMDiffAt_totalSpace_iff.mpr
  refine ⟨base x, ?_⟩
  have derivative := ContMDiffAt.mfderiv_apply curve (fun _ : X ↦ (0 : ℝ)) id
    (fun _ : X ↦ (1 : ℝ)) (smooth (x, 0)) contMDiffAt_const contMDiffAt_id
    contMDiffAt_const (show (∞ : WithTop ℕ∞) + 1 ≤ ∞ by simp)
  apply derivative.congr_of_eventuallyEq
  let t := trivializationAt F (TangentSpace J) (curve x 0)
  filter_upwards [(base x).continuousAt (t.open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt F (TangentSpace J) (curve x 0)))] with y hy
  dsimp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates, id_eq,
    ContinuousLinearMap.comp_apply]
  rw [TangentBundle.symmL_model_space]
  exact (t.continuousLinearMapAt_apply_of_mem ℝ hy _).symm

variable (r : ℕ) {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [FiniteDimensional ℝ EB]
  {B : Type*} [TopologicalSpace B] [ChartedSpace EB B]
  [IsManifold 𝓘(ℝ, EB) ∞ B]
  (V : B → Type*) [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin r)) V)]
  [FiberBundle (EuclideanSpace ℝ (Fin r)) V]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) V]
  [ContMDiffVectorBundle ∞ (EuclideanSpace ℝ (Fin r)) V 𝓘(ℝ, EB)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, EB) ∞ (EuclideanSpace ℝ (Fin r)) V]

attribute [local instance] orthogonalFrameTopology continuousSMul_orthogonalSphere

local notation "R" => EuclideanSpace ℝ (Fin r)
local notation "G" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "P" => OrthogonalFrameBundle r V
local notation "Z" => AssociatedBundle G P (OrthogonalSphere r)


-- Compare the two supplied formulas in the same original sphere compactification.
/-- The original frame-sphere inverse at twice a frame vector is the normalized pole inverse. -/
theorem frameSphereStereographic_symm_two_smul (p : P) (u : R) :
    letI := continuousSMul_orthogonalFrame r V 𝓘(ℝ, EB)
    let S := smoothOrthogonalFrameAtlas r V 𝓘(ℝ, EB)
    letI := associatedSphereChartedSpace S
    (frameSphereStereographic (EB := EB) r V).symm ⟨p.1, (2 : ℝ) • p.2 u⟩ =
      associatedBundleMk G P (OrthogonalSphere r) p
        ((orthogonalSphereNormalizedChart r false).symm u) := by
  let := continuousSMul_orthogonalFrame r V 𝓘(ℝ, EB)
  let S := smoothOrthogonalFrameAtlas r V 𝓘(ℝ, EB)
  let := associatedSphereChartedSpace S
  let c := frameSphereHomeomorph (EB := EB) r V
  have ha := frameSphereStereographic_spec (EB := EB) r V
  have hc := (frameSphereHomeomorph_spec (EB := EB) r V).1
  -- The same frame is an isometry, so only the explicitly retained scalar two changes the norm.
  have hnorm : ‖(2 : ℝ) • p.2 u‖ ^ 2 = 4 * ‖u‖ ^ 2 := by
    rw [norm_smul, p.2.norm_map]
    norm_num [mul_pow]
  apply c.injective
  apply Subtype.ext
  rw [ha.2.2.2.1, hc]
  have hcoords := orthogonalSphereNormalizedChart_inverse_formula r false u
  change ((⟨p.1, (4 / (‖(2 : ℝ) • p.2 u‖ ^ 2 + 4)) • ((2 : ℝ) • p.2 u)⟩ :
      TotalSpace R V), (‖(2 : ℝ) • p.2 u‖ ^ 2 - 4) /
        (‖(2 : ℝ) • p.2 u‖ ^ 2 + 4)) = _
  rw [hnorm]
  change _ = ((⟨p.1, p.2
    (((orthogonalSphereNormalizedChart r false).symm u).val.fst)⟩ : TotalSpace R V),
      ((orthogonalSphereNormalizedChart r false).symm u).val.snd)
  rw [hcoords]
  change _ = ((⟨p.1, p.2 ((2 / (1 + ‖u‖ ^ 2)) • u)⟩ : TotalSpace R V),
    (‖u‖ ^ 2 - 1) / (1 + ‖u‖ ^ 2))
  -- Both rational coefficients agree before quotient descent; no coordinate choice is discarded.
  rw [map_smul, smul_smul]
  have hfirst : (4 / (4 * ‖u‖ ^ 2 + 4)) * 2 = 2 / (1 + ‖u‖ ^ 2) := by
    field_simp
    ring
  have hlast : (4 * ‖u‖ ^ 2 - 4) / (4 * ‖u‖ ^ 2 + 4) =
      (‖u‖ ^ 2 - 1) / (1 + ‖u‖ ^ 2) := by
    field_simp
    ring
  rw [hfirst, hlast]

end AtiyahSinger
