/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.AssociatedSphereVerticalCotangent
public import LeanPool.AtiyahSinger.Geometry.FrameSpherePoleNormalization
public import LeanPool.AtiyahSinger.Geometry.SmoothBundleQuotientDescent
public import LeanPool.AtiyahSinger.Geometry.SmoothBundleSubbundle

/-!
# The vertical derivative on the whole original sphere chart

Public module ID: M1255.

The original whole-bundle stereographic inverse identifies each original
vector fiber with the actual vertical derivative kernel at every point of its
open image. The formula is the derivative of the same affine fiber curve.
The normalized pole chart and frame verify invertibility pointwise; the
factor one half is retained. Smoothness uses the global affine family,
then the native smooth subbundle criterion for both the map and its inverse.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle Function Manifold Topology
open scoped ContDiff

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
  verticalTangentTopology

local notation "R" => EuclideanSpace ℝ (Fin r)
local notation "G" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "P" => OrthogonalFrameBundle r V
local notation "Z" => AssociatedBundle G P (OrthogonalSphere r)

omit [FiniteDimensional ℝ EB] [IsManifold 𝓘(ℝ, EB) ∞ B]
  [ContMDiffVectorBundle ∞ R V 𝓘(ℝ, EB)] [IsContMDiffRiemannianBundle 𝓘(ℝ, EB) ∞ R V] in
private theorem contMDiff_pullbackFiberAffine :
    let I := 𝓘(ℝ, EB)
    let A := I.prod 𝓘(ℝ, R)
    let pr : ContMDiffMap A I (TotalSpace R V) B ∞ :=
      ⟨Bundle.TotalSpace.proj, Bundle.contMDiff_proj V⟩
    let W := (pr : TotalSpace R V → B) *ᵖ V
    ContMDiff ((A.prod 𝓘(ℝ, R)).prod 𝓘(ℝ, ℝ)) A ∞
      (fun z : TotalSpace R W × ℝ ↦
        (⟨z.1.proj.proj, z.1.proj.snd + z.2 • (show V z.1.proj.proj from z.1.snd)⟩ :
          TotalSpace R V)) := by
  intro I A pr W z
  apply Bundle.contMDiffAt_totalSpace_iff.mpr
  have hsource : ContMDiffAt ((A.prod 𝓘(ℝ, R)).prod 𝓘(ℝ, ℝ)) A ∞
      (fun w : TotalSpace R W × ℝ ↦ w.1.proj) z :=
    (Bundle.contMDiffAt_proj W).comp z contMDiffAt_fst
  have hbase : ContMDiffAt ((A.prod 𝓘(ℝ, R)).prod 𝓘(ℝ, ℝ)) I ∞
      (fun w : TotalSpace R W × ℝ ↦ w.1.proj.proj) z :=
    (Bundle.contMDiffAt_proj V).comp z hsource
  refine ⟨hbase, ?_⟩
  let t := trivializationAt R V z.1.proj.proj
  have hv := (Bundle.contMDiffAt_totalSpace_iff.mp hsource).2
  have hw := (Bundle.contMDiffAt_totalSpace_iff.mp
    (contMDiffAt_fst : ContMDiffAt ((A.prod 𝓘(ℝ, R)).prod 𝓘(ℝ, ℝ))
      (A.prod 𝓘(ℝ, R)) ∞ (fun w : TotalSpace R W × ℝ ↦ w.1) z)).2
  apply (hv.add (contMDiffAt_snd.smul hw)).congr_of_eventuallyEq
  filter_upwards [hbase.continuousAt (t.open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt R V z.1.proj.proj))] with w hw
  let x := w.1.proj.proj
  let v : V x := w.1.proj.snd
  let u : V x := w.1.snd
  change (t ⟨x, v + w.2 • u⟩).2 = (t ⟨x, v⟩).2 + w.2 • (t ⟨x, u⟩).2
  rw [← t.continuousLinearMapAt_apply_of_mem ℝ hw (v + w.2 • u),
    ← t.continuousLinearMapAt_apply_of_mem ℝ hw v,
    ← t.continuousLinearMapAt_apply_of_mem ℝ hw u, map_add, map_smul]

private theorem two_smul_frame_affine {X W : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : X ≃ₗᵢ[ℝ] W) (v u : W) (t : ℝ) :
    (2 : ℝ) • e ((1 / 2 : ℝ) • e.symm v + t • ((1 / 2 : ℝ) • e.symm u)) =
      v + t • u := by
  rw [map_add, map_smul, map_smul, map_smul, e.apply_symm_apply, e.apply_symm_apply,
    smul_add, smul_smul, smul_smul, smul_smul]
  norm_num
  congr 1
  ring

-- Pulled tangent, vertical kernel and original frame atlases share the affine radial family.
/-- The actual affine fiber derivative is a smooth vertical equivalence throughout the chart. -/
theorem exists_frameSphere_verticalDerivativeEquiv :
    letI := continuousSMul_orthogonalFrame r V 𝓘(ℝ, EB)
    let S := smoothOrthogonalFrameAtlas r V 𝓘(ℝ, EB)
    letI := associatedSphereChartedSpace S
    letI := associatedSphereIsManifold S
    let a := frameSphereStereographic (EB := EB) r V
    let q := smoothAssociatedSphereProjection S
    let hq := associatedSphereProjection_isSubmersion S
    letI := verticalTangentFiberBundle q hq
    letI := verticalTangentVectorBundle q hq
    letI := verticalTangentContMDiffVectorBundle q hq
    let K := VerticalTangentFiber 𝓘(ℝ, EB × R) 𝓘(ℝ, EB) q
    let pr : ContMDiffMap (𝓘(ℝ, EB).prod 𝓘(ℝ, R)) 𝓘(ℝ, EB)
        (TotalSpace R V) B ∞ := ⟨Bundle.TotalSpace.proj, Bundle.contMDiff_proj V⟩
    let aInv : ContMDiffMap (𝓘(ℝ, EB).prod 𝓘(ℝ, R)) 𝓘(ℝ, EB × R)
        (TotalSpace R V) Z ∞ := ⟨a.symm, (frameSphereStereographic_spec r V).2.2.2.2.2⟩
    let W := (pr : TotalSpace R V → B) *ᵖ V
    let Y := (aInv : TotalSpace R V → Z) *ᵖ K
    ∃ e : ∀ z : TotalSpace R V, V z.proj ≃L[ℝ] K (a.symm z),
      (∀ (z : TotalSpace R V) (v : V z.proj), (e z v).val =
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EB × R)
          (fun t : ℝ ↦ a.symm ⟨z.proj, z.snd + t • v⟩) 0
          ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1)) ∧
      ContMDiff ((𝓘(ℝ, EB).prod 𝓘(ℝ, R)).prod 𝓘(ℝ, R))
        ((𝓘(ℝ, EB).prod 𝓘(ℝ, R)).prod 𝓘(ℝ, VerticalTangentModel (EB × R) EB)) ∞
        (fun z : TotalSpace R W ↦
          (⟨z.proj, e z.proj z.snd⟩ : TotalSpace (VerticalTangentModel (EB × R) EB) Y)) ∧
      ContMDiff
        ((𝓘(ℝ, EB).prod 𝓘(ℝ, R)).prod 𝓘(ℝ, VerticalTangentModel (EB × R) EB))
        ((𝓘(ℝ, EB).prod 𝓘(ℝ, R)).prod 𝓘(ℝ, R)) ∞
        (fun z : TotalSpace (VerticalTangentModel (EB × R) EB) Y ↦
          (⟨z.proj, (e z.proj).symm z.snd⟩ : TotalSpace R W)) := by
  classical
  let := continuousSMul_orthogonalFrame r V 𝓘(ℝ, EB)
  let S := smoothOrthogonalFrameAtlas r V 𝓘(ℝ, EB)
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let I := 𝓘(ℝ, EB)
  let J := 𝓘(ℝ, EB × R)
  let A := I.prod 𝓘(ℝ, R)
  let a := frameSphereStereographic (EB := EB) r V
  have ha := frameSphereStereographic_spec (EB := EB) r V
  let q := smoothAssociatedSphereProjection S
  let hq := associatedSphereProjection_isSubmersion S
  let := verticalTangentFiberBundle q hq
  let := verticalTangentVectorBundle q hq
  let := verticalTangentContMDiffVectorBundle q hq
  let K := VerticalTangentFiber J I q
  let pr : ContMDiffMap A I (TotalSpace R V) B ∞ :=
    ⟨Bundle.TotalSpace.proj, Bundle.contMDiff_proj V⟩
  let aInv : ContMDiffMap A J (TotalSpace R V) Z ∞ := ⟨a.symm, ha.2.2.2.2.2⟩
  let W := (pr : TotalSpace R V → B) *ᵖ V
  let Y := (aInv : TotalSpace R V → Z) *ᵖ K
  let T := (aInv : TotalSpace R V → Z) *ᵖ (TangentSpace J)
  let D := VerticalTangentModel (EB × R) EB
  let : ∀ z, AddCommGroup (W z) := fun z ↦ inferInstanceAs (AddCommGroup (V z.proj))
  let : ∀ z, Module ℝ (W z) := fun z ↦ inferInstanceAs (Module ℝ (V z.proj))
  let : ∀ z, IsTopologicalAddGroup (W z) :=
    fun z ↦ inferInstanceAs (IsTopologicalAddGroup (V z.proj))
  let : ∀ z, ContinuousSMul ℝ (W z) :=
    fun z ↦ inferInstanceAs (ContinuousSMul ℝ (V z.proj))
  let : ∀ z, AddCommGroup (Y z) := fun z ↦ inferInstanceAs (AddCommGroup (K (a.symm z)))
  let : ∀ z, Module ℝ (Y z) := fun z ↦ inferInstanceAs (Module ℝ (K (a.symm z)))
  let : ∀ z, IsTopologicalAddGroup (Y z) :=
    fun z ↦ inferInstanceAs (IsTopologicalAddGroup (K (a.symm z)))
  let : ∀ z, ContinuousSMul ℝ (Y z) :=
    fun z ↦ inferInstanceAs (ContinuousSMul ℝ (K (a.symm z)))
  let : ∀ z, AddCommGroup (T z) :=
    fun z ↦ inferInstanceAs (AddCommGroup (TangentSpace J (a.symm z)))
  let : ∀ z, Module ℝ (T z) :=
    fun z ↦ inferInstanceAs (Module ℝ (TangentSpace J (a.symm z)))
  let : ∀ z, IsTopologicalAddGroup (T z) :=
    fun z ↦ inferInstanceAs (IsTopologicalAddGroup (TangentSpace J (a.symm z)))
  let : ∀ z, ContinuousSMul ℝ (T z) :=
    fun z ↦ inferInstanceAs (ContinuousSMul ℝ (TangentSpace J (a.symm z)))
  -- Frames verify fiberwise bijectivity without asserting a smooth global frame.
  let frame (x : B) : R ≃ₗᵢ[ℝ] V x := by
    apply Classical.choice
    obtain ⟨⟨y, p⟩, hp⟩ := S.toIsPrincipalBundle.projection_properties.2.2 x
    change y = x at hp
    subst y
    exact ⟨p⟩
  let p (x : B) : P := ⟨x, frame x⟩
  let b := orthogonalSphereNormalizedChart r false
  have hb := orthogonalSphereNormalizedChart_smooth r false
  have hbd : b.MDifferentiable (𝓡 r) (𝓡 r) :=
    ⟨hb.1.mdifferentiableOn (by simp), (hb.2.mdifferentiable (by simp)).mdifferentiableOn⟩
  let half : R ≃L[ℝ] R :=
    (LinearEquiv.smulOfNeZero ℝ R (1 / 2 : ℝ) (by norm_num)).toContinuousLinearEquiv
  let u₀ (z : TotalSpace R V) : R := half ((frame z.proj).symm z.snd)
  have hbt (z : TotalSpace R V) : u₀ z ∈ b.target := by
    rw [(orthogonalSphereNormalizedChart_properties r false).2.1]
    trivial
  let db (z : TotalSpace R V) : R ≃L[ℝ] TangentSpace (𝓡 r) (b.symm (u₀ z)) :=
    hbd.symm.mfderiv (hbt z)
  have hpoint (z : TotalSpace R V) :
      associatedBundleMk G P (OrthogonalSphere r) (p z.proj) (b.symm (u₀ z)) = a.symm z := by
    have h := frameSphereStereographic_symm_two_smul (EB := EB) r V (p z.proj) (u₀ z)
    have hvec : (2 : ℝ) • (frame z.proj) (u₀ z) = z.snd := by
      change (2 : ℝ) • (frame z.proj) ((1 / 2 : ℝ) • (frame z.proj).symm z.snd) = _
      rw [map_smul, (frame z.proj).apply_symm_apply, smul_smul]
      norm_num
    rw [hvec] at h
    exact h.symm
  let L₀ (z : TotalSpace R V) : V z.proj ≃L[ℝ]
      K (associatedBundleMk G P (OrthogonalSphere r) (p z.proj) (b.symm (u₀ z))) :=
    ((frame z.proj).symm.toContinuousLinearEquiv.trans half).trans
      ((db z).trans (associatedSphereFiberTangentEquiv S (p z.proj) (b.symm (u₀ z))))
  let L (z : TotalSpace R V) : V z.proj ≃L[ℝ] K (a.symm z) := (hpoint z) ▸ L₀ z
  have hLval (z : TotalSpace R V) (v : V z.proj) : (L z v).val = (L₀ z v).val :=
    cast_submoduleContinuousLinearEquiv_apply_val
      (S := fun y : Z ↦ LinearMap.ker (mfderiv J I q y).toLinearMap) (hpoint z) (L₀ z) v
  let ρ (z : TotalSpace R W) (t : ℝ) : Z :=
    a.symm ⟨z.proj.proj, z.proj.snd + t • (show V z.proj.proj from z.snd)⟩
  have hρ0 (z : TotalSpace R W) : ρ z 0 = a.symm z.proj :=
    congrArg a.symm (totalSpace_affine_zero z.proj (show V z.proj.proj from z.snd))
  have hρ : ContMDiff ((A.prod 𝓘(ℝ, R)).prod 𝓘(ℝ, ℝ)) J ∞
      (Function.uncurry ρ) := ha.2.2.2.2.2.comp (contMDiff_pullbackFiberAffine (EB := EB) r V)
  have hradial (z : TotalSpace R W) :
      (mfderiv 𝓘(ℝ, ℝ) J (ρ z) 0
        ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1) : EB × R) =
          (L z.proj z.snd).val := by
    let i : OrthogonalSphere r → Z :=
      associatedBundleMk G P (OrthogonalSphere r) (p z.proj.proj)
    let u := half ((frame z.proj.proj).symm z.snd)
    let l (t : ℝ) : R := u₀ z.proj + t • u
    let dl : ℝ →L[ℝ] R := (ContinuousLinearMap.id ℝ ℝ).smulRight u
    have hl₀ : l 0 = u₀ z.proj := by simp [l]
    have hl : HasFDerivAt l dl 0 := dl.hasFDerivAt.const_add (u₀ z.proj)
    have hfun : ρ z = i ∘ b.symm ∘ l := by
      funext t
      have hc := frameSphereStereographic_symm_two_smul (EB := EB) r V
        (p z.proj.proj) (l t)
      have hvec : (2 : ℝ) • (frame z.proj.proj) (l t) =
          z.proj.snd + t • (show V z.proj.proj from z.snd) :=
        two_smul_frame_affine (frame z.proj.proj) z.proj.snd z.snd t
      rw [hvec] at hc
      exact hc
    have hi := (smoothAssociatedSphereFiberInclusion S (p z.proj.proj)).contMDiff
    have hd := mfderiv_comp_comp_apply l b.symm i hl hl₀
      (hb.2.mdifferentiable (by simp) _) (hi.mdifferentiable (by simp) _)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1)
    have hfder := congrArg (fun k : ℝ → Z ↦
      (mfderiv 𝓘(ℝ, ℝ) J k 0 ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1) : EB × R))
        hfun
    have hunit : dl ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1) = u := by
      change (1 : ℝ) • u = u
      exact one_smul ℝ u
    have he := (exists_associatedSphereFiberTangentEquiv S (p z.proj.proj)
      (b.symm (u₀ z.proj))).choose_spec (db z.proj u)
    let derivative : R →L[ℝ] EB × R := mfderiv (𝓡 r) J i (b.symm (u₀ z.proj))
    have hstep := congrArg (fun v : R ↦ derivative (db z.proj v)) hunit
    exact hfder.trans (hd.trans (hstep.trans (he.symm.trans (hLval z.proj z.snd).symm)))
  -- Differentiating the global affine family supplies ambient smoothness.
  have hLift : ContMDiff (A.prod 𝓘(ℝ, R)) (J.prod 𝓘(ℝ, EB × R)) ∞
      (fun z : TotalSpace R W ↦
        (⟨a.symm z.proj, (L z.proj z.snd).val⟩ : TangentBundle J Z)) := by
    apply (contMDiff_tangent_of_curve_family ρ hρ).congr
    intro z
    exact TotalSpace.ext (hρ0 z).symm (heq_of_eq (hradial z).symm)
  have hLambient : ContMDiff (A.prod 𝓘(ℝ, R)) (A.prod 𝓘(ℝ, EB × R)) ∞
      (fun z : TotalSpace R W ↦ (⟨z.proj, (L z.proj z.snd).val⟩ :
        TotalSpace (EB × R) T)) := by
    intro z
    apply Bundle.contMDiffAt_totalSpace_iff.mpr
    refine ⟨Bundle.contMDiffAt_proj W, ?_⟩
    exact (Bundle.contMDiffAt_totalSpace_iff.mp (hLift z)).2
  have hinc : ContMDiff (A.prod 𝓘(ℝ, D)) (A.prod 𝓘(ℝ, EB × R)) ∞
      (fun z : TotalSpace D Y ↦ (⟨z.proj, z.snd.val⟩ : TotalSpace (EB × R) T)) := by
    have hlift : ContMDiff (A.prod 𝓘(ℝ, D)) (J.prod 𝓘(ℝ, D)) ∞
        (fun z : TotalSpace D Y ↦ (⟨a.symm z.proj, z.snd⟩ : TotalSpace D K)) := by
      intro z
      apply Bundle.contMDiffAt_totalSpace_iff.mpr
      refine ⟨ha.2.2.2.2.2.contMDiffAt.comp z (Bundle.contMDiffAt_proj Y), ?_⟩
      exact (Bundle.contMDiffAt_totalSpace_iff.mp
        (show ContMDiffAt (A.prod 𝓘(ℝ, D)) (A.prod 𝓘(ℝ, D)) ∞ id z
          from contMDiffAt_id)).2
    have h := (smoothVerticalTangentInclusion q hq).contMDiff.comp hlift
    intro z
    apply Bundle.contMDiffAt_totalSpace_iff.mpr
    exact ⟨Bundle.contMDiffAt_proj Y, (Bundle.contMDiffAt_totalSpace_iff.mp (h z)).2⟩
  -- Keep the original product model when detecting smoothness in the native subbundle.
  have hL : ContMDiff (A.prod 𝓘(ℝ, R)) (A.prod 𝓘(ℝ, D)) ∞
      (fun z : TotalSpace R W ↦ (⟨z.proj, L z.proj z.snd⟩ : TotalSpace D Y)) := by
    apply contMDiff_bundleMap_of_comp_injective (I := A)
      (W := Y) (V₀ := T) («Z» := W) (F := D) («G» := EB × R) (H := R)
      (fun z ↦ (LinearMap.ker (mfderiv J I q (a.symm z)).toLinearMap).subtypeL)
      (fun z ↦ (L z).toContinuousLinearMap) hinc (fun _ ↦ Subtype.val_injective)
    exact hLambient
  refine ⟨L, fun z v ↦ (hradial ⟨z, v⟩).symm, hL, ?_⟩
  -- The inverse is detected by the same injection: its forward composite is the identity.
  apply contMDiff_bundleMap_of_comp_injective (I := A)
    (W := W) (V₀ := Y) («Z» := Y) (F := R) («G» := D) (H := D)
    (fun z ↦ (L z).toContinuousLinearMap) (fun z ↦ (L z).symm.toContinuousLinearMap)
    hL (fun z ↦ (L z).injective)
  apply contMDiff_id.congr
  intro z
  change (⟨z.proj, L z.proj ((L z.proj).symm z.snd)⟩ : TotalSpace D Y) = z
  exact congrArg (fun v : Y z.proj ↦ (⟨z.proj, v⟩ : TotalSpace D Y))
    ((L z.proj).apply_symm_apply z.snd)

/-- The selected vertical derivative evaluates on the original affine fiber curve. -/
theorem frameSphere_verticalDerivativeEquiv_apply :
    let := continuousSMul_orthogonalFrame r V 𝓘(ℝ, EB)
    let S := smoothOrthogonalFrameAtlas r V 𝓘(ℝ, EB)
    let := associatedSphereChartedSpace S
    let := associatedSphereIsManifold S
    let a := frameSphereStereographic (EB := EB) r V
    let L := (exists_frameSphere_verticalDerivativeEquiv (EB := EB) r V).choose
    ∀ (z : TotalSpace R V) (v : V z.proj),
      ((L z v).val : EB × R) = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EB × R)
        (fun t : ℝ ↦ a.symm ⟨z.proj, z.snd + t • v⟩) 0
        ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1) := by
  intro _ _ _ _ _ _ z v
  exact (exists_frameSphere_verticalDerivativeEquiv (EB := EB) r V).choose_spec.1 z v

end AtiyahSinger
