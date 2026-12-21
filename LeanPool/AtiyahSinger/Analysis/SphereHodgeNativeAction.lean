/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.EquivariantSectionSupport
import LeanPool.AtiyahSinger.Analysis.IndexIntertwining
public import LeanPool.AtiyahSinger.Analysis.SmoothEquivariantIndex
public import LeanPool.AtiyahSinger.Analysis.SphereHodgeIndex
public import LeanPool.AtiyahSinger.Geometry.FiniteSphereFormAction
public import LeanPool.AtiyahSinger.Geometry.OrthogonalSmoothAction
public import LeanPool.AtiyahSinger.Geometry.SmoothBundleIsoFromSections
public import LeanPool.AtiyahSinger.Geometry.SmoothEquivariantBundleIso
public import LeanPool.AtiyahSinger.Topology.EquivariantBundleTransport

/-!
# The original sphere Hodge action in native section coordinates

Public module ID: M1009.

Specified native section equivalences retain the original inverse pullback on
even and odd smooth forms. The same operator square identifies the actual
smooth kernels and quotients by the actual smooth ranges. Their finite
continuous representations therefore compute the original sphere Hodge index.

Source: SG III.9, the analytic index of the de Rham operator. The explicit
section-coordinate comparison supplements the original bundle realization.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator

attribute [local instance] continuousSMul_orthogonalSphere lieGroup_orthogonalGroup
  SmoothTangentMetric.isSmoothPositiveMeasure_riemannianVolume
  orthogonalSphereEvenFormsAddCommGroup orthogonalSphereOddFormsAddCommGroup


-- The two indices retain the same nested smooth kernel and quotient carriers.
/-- Native coordinates of the same equivariant Hodge operator preserve its full smooth index. -/
theorem PseudodifferentialOperator.smoothEquivariantAnalyticIndex_eq_orthogonalSphereDeRhamIndex
    (r : ℕ) (E F : SmoothFiniteComplexBundle (n := r) (OrthogonalSphere r))
    (σE : letI := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
      EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) E.Fiber)
    (σF : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) F.Fiber)
    (hσE : σE.IsSmooth (n := r) (r := E.rank) 𝓘(ℝ, OrthogonalGroupModel r))
    (hσF : σF.IsSmooth (n := r) (r := F.rank) 𝓘(ℝ, OrthogonalGroupModel r))
    (Φ : evenSmoothDifferentialForms (n := r) (M := OrthogonalSphere r) ≃ₗ[ℂ]
      smoothSections (n := r) (r := E.rank) E.Fiber)
    (Ψ : oddSmoothDifferentialForms (n := r) (M := OrthogonalSphere r) ≃ₗ[ℂ]
      smoothSections (n := r) (r := F.rank) F.Fiber)
    (hΦ : ∀ A u, Φ (orthogonalSphereEvenFormRepresentation r A u) =
      σE.smoothSectionRepresentation 𝓘(ℝ, OrthogonalGroupModel r) hσE A (Φ u))
    (hΨ : ∀ A u, Ψ (orthogonalSphereOddFormRepresentation r A u) =
      σF.smoothSectionRepresentation 𝓘(ℝ, OrthogonalGroupModel r) hσF A (Ψ u))
    (P : PseudodifferentialOperator (n := r) (r := E.rank) (q := F.rank)
      E.Fiber F.Fiber (orthogonalSphereRoundMetric r).riemannianVolume 1)
    (hPg : P.IsEquivariant 𝓘(ℝ, OrthogonalGroupModel r) σE σF hσE hσF)
    (hP : P.IsElliptic)
    (hinter : ∀ u, P.toLinearMap (Φ u) = Ψ (positiveHodgeDirac
      (orthogonalSphereRoundMetric r) u)) :
    P.smoothEquivariantAnalyticIndex 𝓘(ℝ, OrthogonalGroupModel r)
      σE σF hσE hσF hPg hP = orthogonalSphereDeRhamIndex r := by
  classical
  let D := positiveHodgeDirac (orthogonalSphereRoundMetric r)
  obtain ⟨K, C, hK, hC⟩ :=
    exists_kernel_cokernel_equivs_of_commuting D P.toLinearMap Φ Ψ hinter
  obtain ⟨ρ, τ, a, b, ha, hb⟩ := exists_orthogonalSphereHodgeRepresentations r
  have hkernel (A : Matrix.orthogonalGroup (Fin r) ℝ) (v : Fin ρ.dimension → ℂ) :
      ((a.trans K) (ρ.representation A v)).val =
        σE.smoothSectionRepresentation 𝓘(ℝ, OrthogonalGroupModel r) hσE A
          ((a.trans K) v).val := by
    let act := σE.smoothSectionRepresentation 𝓘(ℝ, OrthogonalGroupModel r) hσE A
    exact (hK (a (ρ.representation A v))).trans
      ((congrArg Φ (ha A v)).trans ((hΦ A (a v).val).trans (congrArg act (hK (a v))).symm))
  have hcoker (A : Matrix.orthogonalGroup (Fin r) ℝ)
      (v : smoothSections (n := r) (r := F.rank) F.Fiber) :
      (b.trans C) (τ.representation A ((b.trans C).symm (P.toLinearMap.range.mkQ v))) =
        P.toLinearMap.range.mkQ
          (σF.smoothSectionRepresentation 𝓘(ℝ, OrthogonalGroupModel r) hσF A v) := by
    let q := P.toLinearMap.range.mkQ
    let action := σF.smoothSectionRepresentation 𝓘(ℝ, OrthogonalGroupModel r) hσF A
    let v₀ := Ψ.symm v
    have hv := Ψ.apply_symm_apply v
    have hpre : C (D.range.mkQ v₀) = q v := (hC v₀).trans (congrArg q hv)
    have hrepr : C.symm (q v) = D.range.mkQ v₀ :=
      (congrArg C.symm hpre).symm.trans (C.symm_apply_apply _)
    have haction := (hΨ A v₀).trans (congrArg action hv)
    change C (b (τ.representation A (b.symm (C.symm (q v))))) = _
    exact (congrArg (C ∘ b ∘ τ.representation A ∘ b.symm) hrepr).trans
      ((congrArg C (hb A v₀)).trans ((hC _).trans (congrArg q haction)))
  -- Both definitions now use the same full continuous representations, including their actions.
  rw [P.smoothEquivariantAnalyticIndex_eq 𝓘(ℝ, OrthogonalGroupModel r)
    σE σF hσE hσF hPg hP ρ τ (a.trans K) (b.trans C) hkernel hcoker]
  exact (orthogonalSphereDeRhamIndex_eq r ρ τ a b ha hb).symm


section TransportAction

variable {VG HG G : Type*} [NormedAddCommGroup VG] [NormedSpace ℝ VG]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ VG HG)
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace HG G]
  {n r q : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M] [T2Space M]
  [MulAction G M] [ContinuousSMul G M]
  [ContMDiffSMul IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G M]
  {E F : M → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin r)) E] [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
  [∀ x, NormedAddCommGroup (F x)] [∀ x, NormedSpace ℂ (F x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin q)) F)]
  [FiberBundle (EuclideanSpace ℂ (Fin q)) F] [VectorBundle ℂ (EuclideanSpace ℂ (Fin q)) F]
  [IsSmoothComplexBundle (n := n) (r := r) E]

private theorem exists_nativeAction_of_sectionEquiv
    (σ : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      EquivariantStructure G E)
    (hσ : σ.IsSmooth (n := n) (r := r) IG)
    (b : ∀ x, E x ≃ₗ[ℂ] F x)
    (Γ : smoothSections (n := n) (r := r) E ≃ₗ[ℂ] smoothSections (n := n) (r := q) F)
    (hΓ : ∀ u x, (Γ u).val x = b x (u.val x)) :
    letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
    letI := modelTopology (EuclideanSpace ℂ (Fin q)) F
    ∃ τ : EquivariantStructure G F, τ.IsSmooth (n := n) (r := q) IG ∧
      ∀ g x v, b (g • x) (σ.linearMap g x v) = τ.linearMap g x (b x v) := by
  let := modelTopology (EuclideanSpace ℂ (Fin r)) E
  let := modelTopology (EuclideanSpace ℂ (Fin q)) F
  obtain ⟨hb, b₀, hb₀⟩ := exists_smoothBundleIso_of_sectionEquiv b Γ hΓ
  obtain ⟨τ, hτ⟩ := σ.exists_conjugate b₀
  have heq g x v : b (g • x) (σ.linearMap g x v) = τ.linearMap g x (b x v) :=
    ((hb₀ (g • x) _).symm.trans (hτ g x v)).trans (congrArg (τ.linearMap g x) (hb₀ x v))
  exact ⟨τ, EquivariantStructure.IsSmooth.of_iso IG σ τ hσ b hb heq, heq⟩

end TransportAction

private theorem conjugate_apply_of_coordinates {X Y Z W : Type*}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]
    (c : X ≃ₗ[ℂ] Y) (a : X ≃ₗ[ℂ] Z) (b : X ≃ₗ[ℂ] W)
    (f : Y → Y) (g : Z → W) (v w : X)
    (h : b (c.symm (f (c v))) = g (a (c.symm (c v))))
    (hf : f (c v) = c w) : g (a v) = b w := by
  rw [hf, c.symm_apply_apply, c.symm_apply_apply] at h
  exact h.symm

private theorem sphereFormFamily_sections_equivariant
    (r : ℕ) {ι : Type} (degree : ι → ℕ)
    (A : SmoothFiniteComplexBundle (n := r) (OrthogonalSphere r))
    (a : ∀ x, ((i : ι) → DifferentialFormFiber (n := r) (degree i) x) ≃ₗ[ℂ] A.Fiber x)
    (ΦA : ((i : ι) → SmoothDifferentialForm (n := r) (OrthogonalSphere r) (degree i)) ≃ₗ[ℂ]
      smoothSections (n := r) (r := A.rank) A.Fiber)
    (hΦA : ∀ u x, (ΦA u).val x = a x (fun i ↦ (u i).val x))
    (σ : letI := modelTopology (EuclideanSpace ℂ (Fin A.rank)) A.Fiber
      EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) A.Fiber)
    (hσ : σ.IsSmooth (n := r) (r := A.rank) 𝓘(ℝ, OrthogonalGroupModel r))
    (hformula : letI := modelTopology (EuclideanSpace ℂ (Fin A.rank)) A.Fiber
      ∀ γ x v, σ.linearMap γ x (a x v) = a (γ • x)
        (fun i ↦ (v i).compContinuousLinearMap
          (mfderiv (𝓡 r) (𝓡 r) (fun z : OrthogonalSphere r ↦ γ⁻¹ • z) (γ • x))))
    (γ : Matrix.orthogonalGroup (Fin r) ℝ)
    (u : (i : ι) → SmoothDifferentialForm (n := r) (OrthogonalSphere r) (degree i)) :
    ΦA (fun i ↦ smoothFormPullback (fun z : OrthogonalSphere r ↦ γ⁻¹ • z)
      (contMDiff_orthogonalSphere_smul r γ⁻¹) (degree i) (u i)) =
        σ.smoothSectionRepresentation 𝓘(ℝ, OrthogonalGroupModel r) hσ γ (ΦA u) := by
  let S := OrthogonalSphere r
  let := modelTopology (EuclideanSpace ℂ (Fin A.rank)) A.Fiber
  apply Subtype.ext
  funext y
  obtain ⟨x, rfl⟩ := (MulAction.surjective γ) y
  let pulled (i : ι) := smoothFormPullback (fun z : S ↦ γ⁻¹ • z)
    (contMDiff_orthogonalSphere_smul r γ⁻¹) (degree i) (u i)
  let v := fun i ↦ (u i).val x
  let moved (i : ι) := (v i).compContinuousLinearMap
    (mfderiv (𝓡 r) (𝓡 r) (fun z : S ↦ γ⁻¹ • z) (γ • x))
  change (ΦA (fun i ↦ smoothFormPullback _ _ (degree i) (u i))).val (γ • x) =
    σ.sectionLinearMap γ (ΦA u).val (γ • x)
  have hvalues : (fun i ↦ (pulled i).val (γ • x)) = moved := by
    funext i
    dsimp only [pulled, moved, v]
    rw [smoothFormPullback_apply]
    erw [inv_smul_smul]
  have hleft : (ΦA pulled).val (γ • x) = a (γ • x) moved :=
    (hΦA pulled (γ • x)).trans (congrArg (a (γ • x)) hvalues)
  have hright : σ.sectionLinearMap γ (ΦA u).val (γ • x) = a (γ • x) moved :=
    (σ.sectionLinearMap_smul γ (ΦA u).val x).trans
      ((congrArg (σ.linearMap γ x) (hΦA u x)).trans (hformula γ x v))
  exact hleft.trans hright.symm

private theorem exists_sphereFormFamilyNativeAction_of_bundleModel
    (r : ℕ) {ι : Type} [Finite ι] (degree : ι → ℕ)
    (A : SmoothFiniteComplexBundle (n := r) (OrthogonalSphere r))
    (a : ∀ x, ((i : ι) → DifferentialFormFiber (n := r) (degree i) x) ≃ₗ[ℂ] A.Fiber x)
    (ΦA : ((i : ι) → SmoothDifferentialForm (n := r) (OrthogonalSphere r) (degree i)) ≃ₗ[ℂ]
      smoothSections (n := r) (r := A.rank) A.Fiber)
    (hΦA : ∀ u x, (ΦA u).val x = a x (fun i ↦ (u i).val x))
    (R : ℕ) (Z : VectorBundleCore ℂ (OrthogonalSphere r) (EuclideanSpace ℂ (Fin R))
      (atlas (EuclideanSpace ℝ (Fin r)) (OrthogonalSphere r)))
    (c : ((j : ι) → EuclideanSpace ℝ (Fin r) [⋀^Fin (degree j)]→L[ℝ] ℂ) ≃L[ℂ]
      EuclideanSpace ℂ (Fin R)) :
    let (x : OrthogonalSphere r) : NormedAddCommGroup (Z.Fiber x) :=
      inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℂ (Fin R)))
    let (x : OrthogonalSphere r) : NormedSpace ℂ (Z.Fiber x) :=
      inferInstanceAs (NormedSpace ℂ (EuclideanSpace ℂ (Fin R)))
    ∀ (_hSmooth : IsSmoothComplexBundle (n := r) (r := R) Z.Fiber)
      (_hbase : ∀ i, Z.baseSet i = i.val.source)
      (_hchart : ∀ (d : OpenPartialHomeomorph (OrthogonalSphere r) (EuclideanSpace ℝ (Fin r)))
        (hd : d ∈ atlas (EuclideanSpace ℝ (Fin r)) (OrthogonalSphere r))
        (x : OrthogonalSphere r) (_ : x ∈ d.source)
        (a : (j : ι) → DifferentialFormFiber (n := r) (degree j) x),
        (Z.localTriv ⟨d, hd⟩ ⟨x, c a⟩).2 = c (fun j ↦ (a j).compContinuousLinearMap
          (mfderiv (𝓡 r) (𝓡 r) d.symm (d x))))
      (Φ₀ : ((j : ι) → SmoothDifferentialForm (n := r) (OrthogonalSphere r) (degree j)) ≃ₗ[ℂ]
        smoothSections (n := r) (r := R) Z.Fiber)
      (_hΦ₀ : ∀ u x, (Φ₀ u).val x = c (fun j ↦ (u j).val x)),
      let := modelTopology (EuclideanSpace ℂ (Fin A.rank)) A.Fiber
      ∃ σ : EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) A.Fiber,
      ∃ hσ : σ.IsSmooth (n := r) (r := A.rank) 𝓘(ℝ, OrthogonalGroupModel r),
        (∀ γ x v, σ.linearMap γ x (a x v) = a (γ • x)
          (fun i ↦ (v i).compContinuousLinearMap
            (mfderiv (𝓡 r) (𝓡 r) (fun z : OrthogonalSphere r ↦ γ⁻¹ • z) (γ • x)))) ∧
        ∀ γ u, ΦA (fun i ↦ smoothFormPullback (fun z : OrthogonalSphere r ↦ γ⁻¹ • z)
          (contMDiff_orthogonalSphere_smul r γ⁻¹) (degree i) (u i)) =
            σ.smoothSectionRepresentation 𝓘(ℝ, OrthogonalGroupModel r) hσ γ (ΦA u) := by
  classical
  intro _ _ hSmooth hbase hchart Φ₀ hΦ₀ _
  let := Fintype.ofFinite ι
  let S := OrthogonalSphere r
  let IG := 𝓘(ℝ, OrthogonalGroupModel r)
  let : IsSmoothComplexBundle (n := r) (r := R) Z.Fiber := hSmooth
  let := modelTopology (EuclideanSpace ℂ (Fin R)) Z.Fiber
  obtain ⟨σ₀, hσ₀, hσ₀formula⟩ :=
    exists_finiteSphereFormEquivariantStructure r R degree Z c hbase hchart
  let b (x : S) : Z.Fiber x ≃ₗ[ℂ] A.Fiber x := c.symm.toLinearEquiv.trans (a x)
  let Γ := Φ₀.symm.trans ΦA
  have hΓ (u : smoothSections (n := r) (r := R) Z.Fiber) (x : S) :
      (Γ u).val x = b x (u.val x) :=
    sectionCoordinateChange_apply Φ₀ ΦA c.toLinearEquiv (a x)
      (fun u i ↦ (u i).val x) (fun u ↦ u.val x) (fun u ↦ u.val x)
      (fun u ↦ hΦ₀ u x) (fun u ↦ hΦA u x) u
  obtain ⟨σ, hσ, hbaction⟩ := exists_nativeAction_of_sectionEquiv
    (n := r) (r := R) (q := A.rank) IG σ₀ hσ₀ b Γ hΓ
  have hformula : ∀ γ x v, σ.linearMap γ x (a x v) = a (γ • x)
      (fun i ↦ (v i).compContinuousLinearMap
        (mfderiv (𝓡 r) (𝓡 r) (fun z : S ↦ γ⁻¹ • z) (γ • x))) := by
    intro γ x v
    exact conjugate_apply_of_coordinates c.toLinearEquiv (a x) (a (γ • x))
      (σ₀.linearMap γ x) (σ.linearMap γ x) v _
      (hbaction γ x (c v)) (hσ₀formula γ x v)
  refine ⟨σ, hσ, hformula, ?_⟩
  exact sphereFormFamily_sections_equivariant r degree A a ΦA hΦA σ hσ hformula

private theorem intertwines_of_sectionCoordinates {X Y Z : Type*}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
    (e : X ≃ₗ[ℂ] Y) (Φ : X ≃ₗ[ℂ] Z) (f : Y → Y) (g : Z → Z)
    (u v : X) (h₁ : e u = f (e v))
    (h₂ : Φ (e.symm (f (e v))) = g (Φ (e.symm (e v)))) : Φ u = g (Φ v) :=
  ((congrArg Φ (e.symm_apply_apply u)).symm.trans
    ((congrArg (fun w ↦ Φ (e.symm w)) h₁).trans h₂)).trans
      (congrArg (fun w ↦ g (Φ w)) (e.symm_apply_apply v))

private theorem exists_sphereFormFamilyNativeAction (r : ℕ) {ι : Type} [Finite ι] (degree : ι → ℕ)
    (A : SmoothFiniteComplexBundle (n := r) (OrthogonalSphere r))
    (a : ∀ x, ((i : ι) → DifferentialFormFiber (n := r) (degree i) x) ≃ₗ[ℂ] A.Fiber x)
    (ΦA : ((i : ι) → SmoothDifferentialForm (n := r) (OrthogonalSphere r) (degree i)) ≃ₗ[ℂ]
      smoothSections (n := r) (r := A.rank) A.Fiber)
    (hΦA : ∀ u x, (ΦA u).val x = a x (fun i ↦ (u i).val x)) :
    let := modelTopology (EuclideanSpace ℂ (Fin A.rank)) A.Fiber
    ∃ σ : EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) A.Fiber,
    ∃ hσ : σ.IsSmooth (n := r) (r := A.rank) 𝓘(ℝ, OrthogonalGroupModel r),
      (∀ γ x v, σ.linearMap γ x (a x v) = a (γ • x)
        (fun i ↦ (v i).compContinuousLinearMap
          (mfderiv (𝓡 r) (𝓡 r) (fun z : OrthogonalSphere r ↦ γ⁻¹ • z) (γ • x)))) ∧
      ∀ γ u, ΦA (fun i ↦ smoothFormPullback (fun z : OrthogonalSphere r ↦ γ⁻¹ • z)
        (contMDiff_orthogonalSphere_smul r γ⁻¹) (degree i) (u i)) =
          σ.smoothSectionRepresentation 𝓘(ℝ, OrthogonalGroupModel r) hσ γ (ΦA u) := by
  classical
  intro _
  let := Fintype.ofFinite ι
  obtain ⟨R, Z, c, hSmooth, hbase, hchart, Φ₀, hΦ₀, _⟩ :=
    exists_finiteDifferentialForm_bundleModel (orthogonalSphereRoundMetric r) degree
  exact exists_sphereFormFamilyNativeAction_of_bundleModel
    r degree A a ΦA hΦA R Z c hSmooth hbase hchart Φ₀ hΦ₀

private def SphereFormActionCoordinates (r : ℕ)
    {ι U : Type} [AddCommGroup U] [Module ℂ U] (degree : ι → ℕ)
    (A : SmoothFiniteComplexBundle (n := r) (OrthogonalSphere r))
    (a : ∀ x, ((i : ι) → DifferentialFormFiber (n := r) (degree i) x) ≃ₗ[ℂ] A.Fiber x)
    (Φ : U ≃ₗ[ℂ] smoothSections (n := r) (r := A.rank) A.Fiber)
    (f : Matrix.orthogonalGroup (Fin r) ℝ → U → U) : Prop :=
    let := modelTopology (EuclideanSpace ℂ (Fin A.rank)) A.Fiber
    ∃ σ : EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) A.Fiber,
    ∃ hσ : σ.IsSmooth (n := r) (r := A.rank) 𝓘(ℝ, OrthogonalGroupModel r),
      (∀ γ x v, σ.linearMap γ x (a x v) = a (γ • x)
        (fun i ↦ (v i).compContinuousLinearMap
          (mfderiv (𝓡 r) (𝓡 r) (fun z : OrthogonalSphere r ↦ γ⁻¹ • z) (γ • x)))) ∧
      ∀ γ u, Φ (f γ u) =
        σ.smoothSectionRepresentation 𝓘(ℝ, OrthogonalGroupModel r) hσ γ (Φ u)

private theorem exists_sphereFormFamilyNativeAction_of_reindex (r : ℕ)
    {ι U : Type} [Finite ι] [AddCommGroup U] [Module ℂ U] (degree : ι → ℕ)
    (A : SmoothFiniteComplexBundle (n := r) (OrthogonalSphere r))
    (a : ∀ x, ((i : ι) → DifferentialFormFiber (n := r) (degree i) x) ≃ₗ[ℂ] A.Fiber x)
    (e : U ≃ₗ[ℂ] ((i : ι) → SmoothDifferentialForm (n := r) (OrthogonalSphere r) (degree i)))
    (Φ : U ≃ₗ[ℂ] smoothSections (n := r) (r := A.rank) A.Fiber)
    (eval : ∀ x, U → (i : ι) → DifferentialFormFiber (n := r) (degree i) x)
    (he : ∀ u i x, (e u i).val x = eval x u i)
    (hΦ : ∀ u x, (Φ u).val x = a x (eval x u))
    (f : Matrix.orthogonalGroup (Fin r) ℝ → U → U)
    (hf : ∀ γ u i, e (f γ u) i = smoothFormPullback
      (fun z : OrthogonalSphere r ↦ γ⁻¹ • z) (contMDiff_orthogonalSphere_smul r γ⁻¹) (degree i)
      (e u i)) :
    SphereFormActionCoordinates r degree A a Φ f := by
  unfold SphereFormActionCoordinates
  classical
  intro _
  let Φfin := e.symm.trans Φ
  have hΦfin u x : (Φfin u).val x = a x (fun p ↦ (u p).val x) :=
    sectionReindexCoordinates_apply e Φ (a x) (fun _ v ↦ v.val x)
      (eval x) (fun v ↦ v.val x) (fun v p ↦ he v p x) (fun v ↦ hΦ v x) u
  obtain ⟨σ, hσ, hformula, hsections⟩ := exists_sphereFormFamilyNativeAction r degree A a Φfin hΦfin
  refine ⟨σ, hσ, hformula, fun γ u ↦ ?_⟩
  let pull (v : (i : ι) → SmoothDifferentialForm (n := r) (OrthogonalSphere r) (degree i)) i :=
    smoothFormPullback (fun z : OrthogonalSphere r ↦ γ⁻¹ • z)
      (contMDiff_orthogonalSphere_smul r γ⁻¹) (degree i) (v i)
  have hdegrees : e (f γ u) = pull (e u) := funext (hf γ u)
  exact intertwines_of_sectionCoordinates e Φ pull
    (σ.smoothSectionRepresentation 𝓘(ℝ, OrthogonalGroupModel r) hσ γ)
    (f γ u) u hdegrees (hsections γ (e u))

private theorem exists_evenSphereFormNativeAction (r : ℕ)
    (A : SmoothFiniteComplexBundle (n := r) (OrthogonalSphere r))
    (a : ∀ x, ((p : {p : Fin (r + 1) // Even p.val}) →
      DifferentialFormFiber (n := r) p.val.val x) ≃ₗ[ℂ] A.Fiber x)
    (Φ : evenSmoothDifferentialForms (n := r) (M := OrthogonalSphere r) ≃ₗ[ℂ]
      smoothSections (n := r) (r := A.rank) A.Fiber)
    (hΦ : ∀ u x, (Φ u).val x = a x (fun p ↦ (u.val p.val.val).val x)) :
    SphereFormActionCoordinates r (fun p : {p : Fin (r + 1) // Even p.val} ↦ p.val.val) A a Φ
      (fun γ u ↦ orthogonalSphereEvenFormRepresentation r γ u) := by
  classical
  let S := OrthogonalSphere r
  let U := evenSmoothDifferentialForms (n := r) (M := S)
  let : AddCommGroup U := inferInstance
  let : Module ℂ U := inferInstance
  let Degrees := {p : Fin (r + 1) // Even p.val}
  let Forms := (p : Degrees) → SmoothDifferentialForm (n := r) S p.val.val
  have hparity := (exists_finiteParityDifferentialForm_equiv (n := r) (M := S)).1
  let e : U ≃ₗ[ℂ] Forms := hparity.choose
  have he := hparity.choose_spec
  have hEval u p x : (e u p).val x = (u.val p.val.val).val x :=
    congrFun (congrArg Subtype.val (he u p)) x
  exact exists_sphereFormFamilyNativeAction_of_reindex (U := U) r
    (fun p : Degrees ↦ p.val.val) A a e Φ
    (fun x u p ↦ (u.val p.val.val).val x) hEval hΦ
    (fun γ u ↦ orthogonalSphereEvenFormRepresentation r γ u)
    (fun γ u p ↦ (he (orthogonalSphereEvenFormRepresentation r γ u) p).trans
      (congrArg (smoothFormPullback (fun z : S ↦ γ⁻¹ • z)
        (contMDiff_orthogonalSphere_smul r γ⁻¹) p.val.val) (he u p).symm))

private theorem exists_oddSphereFormNativeAction (r : ℕ)
    (A : SmoothFiniteComplexBundle (n := r) (OrthogonalSphere r))
    (a : ∀ x, ((p : {p : Fin (r + 1) // Odd p.val}) →
      DifferentialFormFiber (n := r) p.val.val x) ≃ₗ[ℂ] A.Fiber x)
    (Φ : oddSmoothDifferentialForms (n := r) (M := OrthogonalSphere r) ≃ₗ[ℂ]
      smoothSections (n := r) (r := A.rank) A.Fiber)
    (hΦ : ∀ u x, (Φ u).val x = a x (fun p ↦ (u.val p.val.val).val x)) :
    SphereFormActionCoordinates r (fun p : {p : Fin (r + 1) // Odd p.val} ↦ p.val.val) A a Φ
      (fun γ u ↦ orthogonalSphereOddFormRepresentation r γ u) := by
  classical
  let S := OrthogonalSphere r
  let U := oddSmoothDifferentialForms (n := r) (M := S)
  let : AddCommGroup U := inferInstance
  let : Module ℂ U := inferInstance
  let Degrees := {p : Fin (r + 1) // Odd p.val}
  let Forms := (p : Degrees) → SmoothDifferentialForm (n := r) S p.val.val
  have hparity := (exists_finiteParityDifferentialForm_equiv (n := r) (M := S)).2
  let e : U ≃ₗ[ℂ] Forms := hparity.choose
  have he := hparity.choose_spec
  have hEval u p x : (e u p).val x = (u.val p.val.val).val x :=
    congrFun (congrArg Subtype.val (he u p)) x
  exact exists_sphereFormFamilyNativeAction_of_reindex (U := U) r
    (fun p : Degrees ↦ p.val.val) A a e Φ
    (fun x u p ↦ (u.val p.val.val).val x) hEval hΦ
    (fun γ u ↦ orthogonalSphereOddFormRepresentation r γ u)
    (fun γ u p ↦ (he (orthogonalSphereOddFormRepresentation r γ u) p).trans
      (congrArg (smoothFormPullback (fun z : S ↦ γ⁻¹ • z)
        (contMDiff_orthogonalSphere_smul r γ⁻¹) p.val.val) (he u p).symm))

-- Keep the two original native fiber and section coordinates through the same actions.
/-- The same native even and odd form coordinates carry the original smooth sphere Hodge action. -/
theorem exists_sphereHodgeNativeAction (r : ℕ)
    (E F : SmoothFiniteComplexBundle (n := r) (OrthogonalSphere r))
    (e : ∀ x, ((p : {p : Fin (r + 1) // Even p.val}) →
      DifferentialFormFiber (n := r) p.val.val x) ≃ₗ[ℂ] E.Fiber x)
    (f : ∀ x, ((p : {p : Fin (r + 1) // Odd p.val}) →
      DifferentialFormFiber (n := r) p.val.val x) ≃ₗ[ℂ] F.Fiber x)
    (Φ : evenSmoothDifferentialForms (n := r) (M := OrthogonalSphere r) ≃ₗ[ℂ]
      smoothSections (n := r) (r := E.rank) E.Fiber)
    (hΦ : ∀ u x, (Φ u).val x = e x (fun p ↦ (u.val p.val.val).val x))
    (Ψ : oddSmoothDifferentialForms (n := r) (M := OrthogonalSphere r) ≃ₗ[ℂ]
      smoothSections (n := r) (r := F.rank) F.Fiber)
    (hΨ : ∀ u x, (Ψ u).val x = f x (fun p ↦ (u.val p.val.val).val x)) :
    let := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
    let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    ∃ σE : EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) E.Fiber,
    ∃ hσE : σE.IsSmooth (n := r) (r := E.rank) 𝓘(ℝ, OrthogonalGroupModel r),
    ∃ σF : EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) F.Fiber,
    ∃ hσF : σF.IsSmooth (n := r) (r := F.rank) 𝓘(ℝ, OrthogonalGroupModel r),
      (∀ A x a, σE.linearMap A x (e x a) = e (A • x)
        (fun p ↦ (a p).compContinuousLinearMap
          (mfderiv (𝓡 r) (𝓡 r) (fun z : OrthogonalSphere r ↦ A⁻¹ • z) (A • x)))) ∧
      (∀ A x a, σF.linearMap A x (f x a) = f (A • x)
        (fun p ↦ (a p).compContinuousLinearMap
          (mfderiv (𝓡 r) (𝓡 r) (fun z : OrthogonalSphere r ↦ A⁻¹ • z) (A • x)))) ∧
      (∀ A u, Φ (orthogonalSphereEvenFormRepresentation r A u) =
        σE.smoothSectionRepresentation 𝓘(ℝ, OrthogonalGroupModel r) hσE A (Φ u)) ∧
      (∀ A u, Ψ (orthogonalSphereOddFormRepresentation r A u) =
        σF.smoothSectionRepresentation 𝓘(ℝ, OrthogonalGroupModel r) hσF A (Ψ u)) ∧
      ∀ P : PseudodifferentialOperator (n := r) (r := E.rank) (q := F.rank)
          E.Fiber F.Fiber (orthogonalSphereRoundMetric r).riemannianVolume 1,
        (∀ u, P.toLinearMap (Φ u) = Ψ (positiveHodgeDirac (orthogonalSphereRoundMetric r) u)) →
          P.IsEquivariant 𝓘(ℝ, OrthogonalGroupModel r) σE σF hσE hσF := by
  classical
  intro _ _
  let S := OrthogonalSphere r
  let IG := 𝓘(ℝ, OrthogonalGroupModel r)
  -- The original total parity spaces use exactly the same finite homogeneous components.
  let EvenSpace := evenSmoothDifferentialForms (n := r) (M := S)
  let OddSpace := oddSmoothDifferentialForms (n := r) (M := S)
  let : AddCommGroup EvenSpace := inferInstance
  let : Module ℂ EvenSpace := inferInstance
  let : AddCommGroup OddSpace := inferInstance
  let : Module ℂ OddSpace := inferInstance
  have evenData := exists_evenSphereFormNativeAction r E e Φ hΦ
  have oddData := exists_oddSphereFormNativeAction r F f Ψ hΨ
  unfold SphereFormActionCoordinates at evenData oddData
  obtain ⟨σE, hσE, hEformula, hEven⟩ := evenData
  obtain ⟨σF, hσF, hFformula, hOdd⟩ := oddData
  refine ⟨σE, hσE, σF, hσF, hEformula, hFformula, hEven, hOdd, ?_⟩
  -- Transport equivariance of the original round positive Hodge operator through these same maps.
  intro P hinter A
  apply LinearMap.ext
  intro u
  obtain ⟨v, rfl⟩ := Φ.surjective u
  change P.toLinearMap (σE.smoothSectionRepresentation IG hσE A (Φ v)) =
    σF.smoothSectionRepresentation IG hσF A (P.toLinearMap (Φ v))
  have hleft := (congrArg P.toLinearMap (hEven A v).symm).trans
    (hinter (orthogonalSphereEvenFormRepresentation r A v))
  have hright := (congrArg (σF.smoothSectionRepresentation IG hσF A) (hinter v)).trans
    (hOdd A (positiveHodgeDirac (orthogonalSphereRoundMetric r) v)).symm
  have hcommute := LinearMap.congr_fun (positiveHodgeDirac_orthogonalSphere_equivariant r A) v
  exact hleft.trans ((congrArg Ψ hcommute).trans hright.symm)

end AtiyahSinger
