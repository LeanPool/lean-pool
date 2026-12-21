/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.ComplexifiedTangentParityForms
public import LeanPool.AtiyahSinger.Geometry.SphereComplexifiedTangent
public import LeanPool.AtiyahSinger.Topology.ExteriorHodgePhaseBundle

/-!
# Orthogonal naturality of the original sphere exterior form coordinates

Public module ID: M1431.

The round metric musical map intertwines the actual complexified derivative
with inverse derivative pullback on differential forms. Its determinant exterior
extension preserves this identity in every degree. Finite parity coordinates and
the original degree phase therefore retain the same orthogonal action.

Source: SG II.5 and III.9, naturality of the metric exterior description of forms.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle
open scoped BigOperators DirectSum Manifold ContDiff TensorProduct

attribute [local instance] continuousSMul_orthogonalSphere sphereComplexifiedTangentTopology
  isFiniteRank_sphereComplexifiedTangent
  exteriorTopology exteriorParityTopology isFiniteRank_exteriorParity

-- Compare the specified musical covectors, then extend their determinant identity.
/-- The same metric exterior map intertwines the original sphere derivative with form pullback. -/
theorem complexifiedTangentExteriorEquiv_sphere_naturality (r p : ℕ)
    (A : Matrix.orthogonalGroup (Fin r) ℝ) (x : OrthogonalSphere r)
    (a : ⋀[ℂ]^p (SphereComplexifiedTangent r x)) :
    complexifiedTangentExteriorEquiv (orthogonalSphereRoundMetric r) p (A • x)
        (exteriorPower.map p (sphereComplexifiedTangentAction r A x) a) =
      (complexifiedTangentExteriorEquiv
        (orthogonalSphereRoundMetric r) p x a).compContinuousLinearMap
          (mfderiv (𝓡 r) (𝓡 r) (fun y : OrthogonalSphere r ↦ A⁻¹ • y) (A • x)) := by
  let V := EuclideanSpace ℝ (Fin r)
  let C := ℂ ⊗[ℝ] V
  let g := orthogonalSphereRoundMetric r
  let D := orthogonalSphereDiffeomorph r A
  let B := orthogonalSphereDiffeomorph r A⁻¹
  let L : V →L[ℝ] V := mfderiv (𝓡 r) (𝓡 r) D x
  let K : V →L[ℝ] V := mfderiv (𝓡 r) (𝓡 r) B (A • x)
  let F : C →ₗ[ℂ] C := sphereComplexifiedTangentAction r A x
  have hpoint : B (A • x) = x := inv_smul_smul A x
  have hcomp : D ∘ B = id := funext (fun y ↦ smul_inv_smul A y)
  have hLK (w : V) : L (K w) = w := by
    have h := mfderiv_comp_apply (I := 𝓡 r) (I' := 𝓡 r) (I'' := 𝓡 r) (A • x)
      (D.mdifferentiable (by simp) (B (A • x))) (B.mdifferentiable (by simp) (A • x)) w
    rw [hcomp, mfderiv_id] at h
    let derivative : OrthogonalSphere r → (V →L[ℝ] V) :=
      fun y ↦ mfderiv (𝓡 r) (𝓡 r) D y
    have hD := congrArg derivative hpoint
    have h' : derivative (B (A • x)) (K w) = w := h.symm
    rw [hD] at h'
    exact h'
  have hmetric (v w : V) : g.inner (A • x) (L v) w = g.inner x v (K w) := by
    have h := orthogonalSphereRoundMetric_invariant r A x v (K w)
    change g.inner (A • x) (L v) (L (K w)) = g.inner x v (K w) at h
    rw [hLK] at h
    exact h
  let musical (y : OrthogonalSphere r) : C →ₗ[ℂ] (V →ₗ[ℝ] ℂ) :=
    complexifiedTangentCovectorMap g y
  have hmusical (y : OrthogonalSphere r) (c : ℂ) (v w : V) :
      musical y (c ⊗ₜ[ℝ] v) w = c * (g.inner y v w : ℂ) :=
    complexifiedTangentCovectorMap_tmul g y c v w
  have hF (c : ℂ) (v : V) : F (c ⊗ₜ[ℝ] v) = c ⊗ₜ[ℝ] L v := rfl
  -- Complex linearity extends the actual real metric invariance to every tensor vector.
  have hcov (z : C) (w : V) : musical (A • x) (F z) w = musical x z (K w) := by
    induction z using TensorProduct.inductionOn with
    | tmul c v => rw [hF, hmusical, hmusical, hmetric]
    | add z t hz ht =>
        simp only [map_add, LinearMap.add_apply, hz, ht]
  let T (y : OrthogonalSphere r) : (⋀[ℂ]^p C) ≃ₗ[ℂ] (V [⋀^Fin p]→L[ℝ] ℂ) :=
    complexifiedTangentExteriorEquiv g p y
  have hT (y : OrthogonalSphere r) (z : Fin p → C) (w : Fin p → V) :
      T y (exteriorPower.ιMulti ℂ p z) w =
        Matrix.det (Matrix.of (fun i j ↦ musical y (z i) (w j))) :=
    complexifiedTangentExteriorEquiv_ιMulti g p y z w
  let R : (V [⋀^Fin p]→L[ℝ] ℂ) →ₗ[ℂ] (V [⋀^Fin p]→L[ℝ] ℂ) :=
    { toFun α := α.compContinuousLinearMap K
      map_add' α β := by ext w; rfl
      map_smul' c α := by ext w; rfl }
  have hmaps : (T (A • x)).toLinearMap.comp (exteriorPower.map p F) =
      R.comp (T x).toLinearMap := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro z
    change T (A • x) (exteriorPower.map p F (exteriorPower.ιMulti ℂ p z)) =
      R (T x (exteriorPower.ιMulti ℂ p z))
    rw [exteriorPower.map_apply_ιMulti]
    apply ContinuousAlternatingMap.ext
    intro w
    change T (A • x) (exteriorPower.ιMulti ℂ p (F ∘ z)) w =
      T x (exteriorPower.ιMulti ℂ p z) (K ∘ w)
    rw [hT, hT]
    congr 1
    ext i j
    exact hcov (z i) (w j)
  exact LinearMap.congr_fun hmaps a

private theorem sphereFormEquiv_naturality_of_parity_sum
    (r : ℕ) {ι : Type*} [Fintype ι] (degree : ι → ℕ) (i : ZMod 2)
    (A : Matrix.orthogonalGroup (Fin r) ℝ) (x : OrthogonalSphere r)
    (e : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (SphereComplexifiedTangent r x)) i ≃ₗ[ℂ]
      (∀ p : ι, DifferentialFormFiber (n := r) (degree p) x))
    (f : CliffordAlgebra.evenOdd
      (0 : QuadraticForm ℂ (SphereComplexifiedTangent r (A • x))) i ≃ₗ[ℂ]
        (∀ p : ι, DifferentialFormFiber (n := r) (degree p) (A • x)))
    (he : ∀ u, (e.symm u).val = ∑ p, ((complexifiedTangentExteriorEquiv
        (orthogonalSphereRoundMetric r) (degree p) x).symm (u p) :
          ExteriorAlgebra ℂ (SphereComplexifiedTangent r x)))
    (hf : ∀ u, (f.symm u).val = ∑ p, ((complexifiedTangentExteriorEquiv
        (orthogonalSphereRoundMetric r) (degree p) (A • x)).symm (u p) :
          ExteriorAlgebra ℂ (SphereComplexifiedTangent r (A • x))))
    (a : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (SphereComplexifiedTangent r x)) i) :
    f ((sphereExteriorParityEquivariantStructure r i).linearMap A x a) =
      fun p ↦ (e a p).compContinuousLinearMap
        (mfderiv (𝓡 r) (𝓡 r) (fun y : OrthogonalSphere r ↦ A⁻¹ • y) (A • x)) := by
  classical
  let g := orthogonalSphereRoundMetric r
  let D := sphereComplexifiedTangentAction r A x
  let L := ExteriorAlgebra.map D
  let derivative := mfderiv (𝓡 r) (𝓡 r) (fun y : OrthogonalSphere r ↦ A⁻¹ • y) (A • x)
  let u := e a
  let v (p : ι) := (u p).compContinuousLinearMap derivative
  let source (p : ι) := ((complexifiedTangentExteriorEquiv g (degree p) x).symm (u p) :
    ExteriorAlgebra ℂ (SphereComplexifiedTangent r x))
  let target (p : ι) := ((complexifiedTangentExteriorEquiv g (degree p) (A • x)).symm (v p) :
    ExteriorAlgebra ℂ (SphereComplexifiedTangent r (A • x)))
  have hs : a.val = ∑ p, source p :=
    (congrArg Subtype.val (e.symm_apply_apply a)).symm.trans (he u)
  have hc (p : ι) : L (source p) = target p := by
    let m := complexifiedTangentExteriorEquiv g (degree p) x
    let m' := complexifiedTangentExteriorEquiv g (degree p) (A • x)
    have h := complexifiedTangentExteriorEquiv_sphere_naturality r (degree p) A x (m.symm (u p))
    have h' : m' (exteriorPower.map (degree p) D (m.symm (u p))) = v p :=
      h.trans (congrArg (fun w ↦ w.compContinuousLinearMap derivative)
        (m.apply_symm_apply (u p)))
    have hvalue := m'.injective (h'.trans (m'.apply_symm_apply (v p)).symm)
    exact (exteriorPower.coe_map D (m.symm (u p))).symm.trans (congrArg Subtype.val hvalue)
  apply f.symm.injective
  apply Subtype.ext
  exact (congrArg Subtype.val (f.symm_apply_apply _)).trans
    ((sphereExteriorParityEquivariantStructure_apply r i A x a).trans
      ((congrArg L hs).trans ((map_sum L source Finset.univ).trans
        ((Finset.sum_congr rfl (fun p _ ↦ hc p)).trans (hf v).symm))))

-- Sum the same degreewise exterior maps through the original finite parity coordinates.
/-- The original even exterior action is inverse derivative pullback on every form degree. -/
theorem complexifiedTangentEvenFormEquiv_sphere_naturality (r : ℕ)
    (A : Matrix.orthogonalGroup (Fin r) ℝ) (x : OrthogonalSphere r)
    (a : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (SphereComplexifiedTangent r x)) 0) :
    complexifiedTangentEvenFormEquiv (orthogonalSphereRoundMetric r) (A • x)
        ((sphereExteriorParityEquivariantStructure r 0).linearMap A x a) =
      fun p ↦
        (complexifiedTangentEvenFormEquiv
          (orthogonalSphereRoundMetric r) x a p).compContinuousLinearMap
          (mfderiv (𝓡 r) (𝓡 r) (fun y : OrthogonalSphere r ↦ A⁻¹ • y) (A • x)) :=
  sphereFormEquiv_naturality_of_parity_sum r
    (fun p : {p : Fin (r + 1) // Even p.val} ↦ p.val.val) 0 A x
    (complexifiedTangentEvenFormEquiv (orthogonalSphereRoundMetric r) x)
    (complexifiedTangentEvenFormEquiv (orthogonalSphereRoundMetric r) (A • x))
    (complexifiedTangentEvenFormEquiv_symm_coe (orthogonalSphereRoundMetric r) x)
    (complexifiedTangentEvenFormEquiv_symm_coe (orthogonalSphereRoundMetric r) (A • x)) a

-- Sum the same degreewise exterior maps through the original finite parity coordinates.
/-- The original odd exterior action is inverse derivative pullback on every form degree. -/
theorem complexifiedTangentOddFormEquiv_sphere_naturality (r : ℕ)
    (A : Matrix.orthogonalGroup (Fin r) ℝ) (x : OrthogonalSphere r)
    (a : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (SphereComplexifiedTangent r x)) 1) :
    complexifiedTangentOddFormEquiv (orthogonalSphereRoundMetric r) (A • x)
        ((sphereExteriorParityEquivariantStructure r 1).linearMap A x a) =
      fun p ↦
        (complexifiedTangentOddFormEquiv
          (orthogonalSphereRoundMetric r) x a p).compContinuousLinearMap
          (mfderiv (𝓡 r) (𝓡 r) (fun y : OrthogonalSphere r ↦ A⁻¹ • y) (A • x)) :=
  sphereFormEquiv_naturality_of_parity_sum r
    (fun p : {p : Fin (r + 1) // Odd p.val} ↦ p.val.val) 1 A x
    (complexifiedTangentOddFormEquiv (orthogonalSphereRoundMetric r) x)
    (complexifiedTangentOddFormEquiv (orthogonalSphereRoundMetric r) (A • x))
    (complexifiedTangentOddFormEquiv_symm_coe (orthogonalSphereRoundMetric r) x)
    (complexifiedTangentOddFormEquiv_symm_coe (orthogonalSphereRoundMetric r) (A • x)) a

private theorem exteriorAlgebraMap_comp_scalarMap
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] W) (c : ℂ) (a : ExteriorAlgebra ℂ V) :
    ExteriorAlgebra.map (c • (LinearMap.id : W →ₗ[ℂ] W)) (ExteriorAlgebra.map f a) =
      ExteriorAlgebra.map f (ExteriorAlgebra.map (c • (LinearMap.id : V →ₗ[ℂ] V)) a) := by
  have h : (ExteriorAlgebra.map f).comp
      (ExteriorAlgebra.map (c • (LinearMap.id : V →ₗ[ℂ] V))) =
      (ExteriorAlgebra.map (c • (LinearMap.id : W →ₗ[ℂ] W))).comp (ExteriorAlgebra.map f) := by
    rw [ExteriorAlgebra.map_comp_map, ExteriorAlgebra.map_comp_map]
    congr 1
    apply LinearMap.ext
    intro v
    exact f.map_smul c v
  exact (AlgHom.congr_fun h a).symm

-- Work directly with the original exterior maps on the two specified sphere fibers.
/-- The original degree phase commutes with the exterior maps of the sphere-action derivative. -/
theorem exteriorHodgePhaseBundleIso_sphere_isEquivariant (r : ℕ) (i : ZMod 2) :
    (exteriorHodgePhaseBundleIso (SphereComplexifiedTangent r)
      (sphereComplexifiedRoundMetric r) i).IsEquivariant
        (sphereExteriorParityEquivariantStructure r i)
        (sphereExteriorParityEquivariantStructure r i) := by
  intro A x a
  apply Subtype.ext
  let E := SphereComplexifiedTangent r
  let g := sphereComplexifiedRoundMetric r
  let σ := sphereExteriorParityEquivariantStructure r i
  let Φ := exteriorHodgePhaseBundleIso E g i
  let D := sphereComplexifiedTangentAction r A x
  let L := ExteriorAlgebra.map D
  let source := ExteriorAlgebra.map (Complex.I • (LinearMap.id : E x →ₗ[ℂ] E x))
  let target := ExteriorAlgebra.map (Complex.I • (LinearMap.id : E (A • x) →ₗ[ℂ] E (A • x)))
  have left : (Φ.linearEquiv (A • x) (σ.linearMap A x a)).val = target (L a.val) :=
    (exteriorHodgePhaseBundleIso_apply E g i (A • x) (σ.linearMap A x a)).trans
      (congrArg target (sphereExteriorParityEquivariantStructure_apply r i A x a))
  have right : (σ.linearMap A x (Φ.linearEquiv x a)).val = L (source a.val) :=
    (sphereExteriorParityEquivariantStructure_apply r i A x (Φ.linearEquiv x a)).trans
      (congrArg L (exteriorHodgePhaseBundleIso_apply E g i x a))
  exact left.trans ((exteriorAlgebraMap_comp_scalarMap D Complex.I a.val).trans right.symm)

end AtiyahSinger
