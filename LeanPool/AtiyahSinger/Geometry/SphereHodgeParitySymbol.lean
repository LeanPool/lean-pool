/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.PositiveHodgeNativeRealization
public import LeanPool.AtiyahSinger.Geometry.ComplexifiedTangentExteriorOperators
public import LeanPool.AtiyahSinger.Geometry.ComplexifiedTangentParityForms
public import LeanPool.AtiyahSinger.Geometry.SphereExteriorFormMetric
public import LeanPool.AtiyahSinger.Topology.SphereDeRhamClass
public import LeanPool.AtiyahSinger.Topology.SphereHodgeSymbolComparison

/-!
# The original sphere symbol in finite Hodge form coordinates

Public module ID: M1434.

The metric exterior identification sends the homogeneous components of wedge
minus contraction to the actual adjacent-degree Hodge symbol components. The
original exterior phase then gives the precise square for the sphere de Rham
symbol, using its original round Hermitian metric and the finite form grading.

Source: Lawson--Michelsohn, Spin Geometry, II.5 and III.13; the exact finite
coordinate square is the implementation of the standard exterior comparison.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open scoped BigOperators DirectSum Manifold ContDiff TensorProduct

attribute [local instance] sphereComplexifiedTangentTopology

private theorem map_exteriorSymbol_sum {C D ι : Type*} [AddCommGroup C] [Module ℂ C]
    [AddCommGroup D] [Module ℂ D] [Fintype ι]
    (H : ExteriorAlgebra ℂ C →ₗ[ℂ] D) (v : C) (d : Module.Dual ℂ C)
    (w : ι → ExteriorAlgebra ℂ C) {b odd : ExteriorAlgebra ℂ C}
    (hb : b = ∑ i, w i)
    (hodd : odd = Complex.I • (ExteriorAlgebra.ι ℂ v * b - CliffordAlgebra.contractLeft d b))
    (result : ι → D)
    (hresult : ∀ i, H (Complex.I • (ExteriorAlgebra.ι ℂ v * w i -
      CliffordAlgebra.contractLeft d (w i))) = result i) :
    H odd = ∑ i, result i := by
  rw [hodd, hb, Finset.mul_sum, map_sum, ← Finset.sum_sub_distrib, Finset.smul_sum, map_sum]
  exact Finset.sum_congr rfl (fun i _ ↦ hresult i)

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]

private theorem map_sub_of_eq_zero {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module ℂ X] [Module ℂ Y] (f : X →ₗ[ℂ] Y) (s : ℂ) {u v a : X}
    (hu : u = a) (hv : v = 0) : s • f (u - v) = s • f a := by
  rw [hu, hv, sub_zero]

private theorem map_sub_of_zero_eq {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module ℂ X] [Module ℂ Y] (f : X →ₗ[ℂ] Y) (s : ℂ) {u v b : X}
    (hu : u = 0) (hv : v = b) : s • f (u - v) = (-s) • f b := by
  rw [hu, hv, zero_sub, map_neg, smul_neg, neg_smul]

private theorem map_sub_of_both_eq_zero {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module ℂ X] [Module ℂ Y] (f : X →ₗ[ℂ] Y) (s : ℂ) {u v : X}
    (hu : u = 0) (hv : v = 0) : s • f (u - v) = 0 := by
  rw [hu, hv, sub_self, map_zero, smul_zero]

-- Homogeneous projection retains exactly the two adjacent degrees of the same symbol.
/-- The homogeneous exterior symbol becomes the original Hodge principal component. -/
theorem complexifiedTangentExteriorEquiv_hodgeSymbolComponent
    (g : SmoothTangentMetric (n := n) (M := M)) (p q : ℕ) (x : M)
    (v : EuclideanSpace ℝ (Fin n))
    (d : Module.Dual ℂ (ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x))
    (hd : ∀ z, d z = complexifiedTangentCovectorMap g x z v)
    (a : ⋀[ℂ]^p (ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)) :
    complexifiedTangentExteriorEquiv g q x
        (DirectSum.decompose (fun k : ℕ ↦
          ⋀[ℂ]^k (ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x))
            (Complex.I • (ExteriorAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ]
              (show TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x from v)) * a.val -
              CliffordAlgebra.contractLeft d a.val)) q) =
      differentialFormHodgeSymbolComponent g p q x v
        (complexifiedTangentExteriorEquiv g p x a) := by
  classical
  let V := EuclideanSpace ℝ (Fin n)
  let C := ℂ ⊗[ℝ] V
  let dC : Module.Dual ℂ C := d
  let grade (k : ℕ) : Submodule ℂ (ExteriorAlgebra ℂ C) := ⋀[ℂ]^k C
  let T (k : ℕ) : grade k ≃ₗ[ℂ] (V [⋀^Fin k]→L[ℝ] ℂ) :=
    complexifiedTangentExteriorEquiv g k x
  let P (k : ℕ) : ExteriorAlgebra ℂ C →ₗ[ℂ] grade k :=
    (DirectSum.component ℂ ℕ (fun k ↦ grade k) k).comp
      (DirectSum.decomposeLinearEquiv grade).toLinearMap
  have hsame (k : ℕ) (b : grade k) : P k b.val = b := by
    change DirectSum.decompose grade b.val k = b
    rw [DirectSum.decompose_coe, DirectSum.of_eq_same]
  have hzero (k j : ℕ) (b : grade k) (hjk : j ≠ k) : P j b.val = 0 := by
    change DirectSum.decompose grade b.val j = 0
    rw [DirectSum.decompose_coe, DirectSum.of_eq_of_ne _ _ _ hjk]
  let w : grade (p + 1) :=
    ⟨ExteriorAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] (show TangentSpace (𝓡 n) x from v)) * a.val, by
      change _ ∈ (LinearMap.range (ExteriorAlgebra.ι ℂ)) ^ (p + 1)
      rw [pow_succ']
      exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) a.property⟩
  have hw : T (p + 1) w = ContinuousAlternatingMap.alternatizeUncurryFin
      ((g.inner x v).smulRight (T p a)) :=
    complexifiedTangentExteriorEquiv_wedge g p x v a w rfl
  -- In degree zero the contraction vanishes on the original scalar submodule.
  cases p with
  | zero =>
      have hc : CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ C)) dC a.val = 0 := by
        have ha := a.property
        change a.val ∈ (LinearMap.range (ExteriorAlgebra.ι ℂ)) ^ 0 at ha
        rw [pow_zero] at ha
        obtain ⟨c, hc⟩ := Submodule.mem_one.mp ha
        let contract := CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ C)) dC
        exact (congrArg contract hc.symm).trans
          (CliffordAlgebra.contractLeft_algebraMap (Q := (0 : QuadraticForm ℂ C)) dC c)
      change T q (P q (Complex.I •
        (w.val - CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ C)) dC a.val))) = _
      rw [hc, sub_zero, map_smul, map_smul]
      by_cases hq : q = 1
      · subst q
        exact (congrArg (fun b : grade 1 ↦ Complex.I • T 1 b) (hsame 1 w)).trans
          ((congrArg (Complex.I • ·) hw).trans
            (differentialFormHodgeSymbolComponent_raise g 0 x v (T 0 a)).symm)
      · rw [hzero 1 q w hq, map_zero, smul_zero]
        exact (differentialFormHodgeSymbolComponent_of_ne g 0 q x v (T 0 a) hq
          (by omega)).symm
  | succ p =>
      -- For positive degree, the actual contraction is homogeneous one degree lower.
      let c : grade p := ⟨CliffordAlgebra.contractLeft dC a.val,
        exteriorContractLeft_mem_exteriorPower dC p a.val a.property⟩
      have hc : T p c = (T (p + 1) a).curryLeft v :=
        complexifiedTangentExteriorEquiv_contractLeft g p x v d hd a c rfl
      change T q (P q (Complex.I • (w.val - c.val))) = _
      simp only [map_smul, map_sub (P q)]
      by_cases hraise : q = p + 1 + 1
      · subst q
        have h := map_sub_of_eq_zero (T (p + 1 + 1)).toLinearMap Complex.I
          (hsame (p + 1 + 1) w) (hzero p (p + 1 + 1) c (by omega))
        exact h.trans ((congrArg (Complex.I • ·) hw).trans
          (differentialFormHodgeSymbolComponent_raise g (p + 1) x v (T (p + 1) a)).symm)
      · by_cases hlower : q = p
        · subst q
          have h := map_sub_of_zero_eq (T p).toLinearMap Complex.I
            (hzero (p + 1 + 1) p w hraise) (hsame p c)
          exact h.trans ((congrArg ((-Complex.I) • ·) hc).trans
            (differentialFormHodgeSymbolComponent_lower g p x v (T (p + 1) a)).symm)
        · have h := map_sub_of_both_eq_zero (T q).toLinearMap Complex.I
            (hzero (p + 1 + 1) q w hraise) (hzero p q c hlower)
          exact h.trans (differentialFormHodgeSymbolComponent_of_ne g (p + 1) q x v
            (T (p + 1) a) hraise (by omega)).symm

private theorem complexifiedTangentOddFormEquiv_symbol_sum
    (g : SmoothTangentMetric (n := n) (M := M)) (x : M)
    (v : EuclideanSpace ℝ (Fin n))
    (d : Module.Dual ℂ (ℂ ⊗[ℝ] TangentSpace (𝓡 n) x))
    (hd : ∀ w, d w = complexifiedTangentCovectorMap g x w v) :
    let C := ℂ ⊗[ℝ] TangentSpace (𝓡 n) x
    ∀ (b : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ C) 0)
      (odd : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ C) 1),
      (show ExteriorAlgebra ℂ C from odd.val) =
        Complex.I • (ExteriorAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] (show TangentSpace (𝓡 n) x from v)) *
          (show ExteriorAlgebra ℂ C from b.val) - CliffordAlgebra.contractLeft d b.val) →
      complexifiedTangentOddFormEquiv g x odd =
        fun q ↦ ∑ p, differentialFormHodgeSymbolComponent g p.val.val q.val.val x v
          (complexifiedTangentEvenFormEquiv g x b p) := by
  classical
  intro C b odd hodd
  let u := complexifiedTangentEvenFormEquiv g x b
  let T (k : ℕ) : (⋀[ℂ]^k C) ≃ₗ[ℂ] DifferentialFormFiber (n := n) k x :=
    complexifiedTangentExteriorEquiv g k x
  have hb : b.val = ∑ p : {p : Fin (n + 1) // Even p.val}, ((T p.val.val).symm (u p)).val := by
    calc
      b.val = ((complexifiedTangentEvenFormEquiv g x).symm u).val :=
        congrArg Subtype.val ((complexifiedTangentEvenFormEquiv g x).symm_apply_apply b).symm
      _ = _ := complexifiedTangentEvenFormEquiv_symm_coe g x u
  funext q
  let grade (k : ℕ) : Submodule ℂ (ExteriorAlgebra ℂ C) := ⋀[ℂ]^k C
  let H : ExteriorAlgebra ℂ C →ₗ[ℂ] DifferentialFormFiber (n := n) q.val.val x :=
    (T q.val.val).toLinearMap.comp
      ((DirectSum.component ℂ ℕ (fun k ↦ grade k) q.val.val).comp
        (DirectSum.decomposeLinearEquiv grade).toLinearMap)
  apply (complexifiedTangentOddFormEquiv_apply g x odd q).trans
  change H odd.val = _
  let Index := {p : Fin (n + 1) // Even p.val}
  let part (p : Index) : ExteriorAlgebra ℂ C := ((T p.val.val).symm (u p)).val
  let component (p : Index) : DifferentialFormFiber (n := n) q.val.val x :=
    differentialFormHodgeSymbolComponent g p.val.val q.val.val x v (u p)
  let vector : C := (1 : ℂ) ⊗ₜ[ℝ] (show TangentSpace (𝓡 n) x from v)
  refine @map_exteriorSymbol_sum C (DifferentialFormFiber (n := n) q.val.val x) Index
    _ _ _ _ _ H vector d part b.val odd.val hb hodd component ?_
  intro p
  have h := complexifiedTangentExteriorEquiv_hodgeSymbolComponent g p.val.val q.val.val
    x v d hd ((T p.val.val).symm (u p))
  exact h.trans (congrArg (differentialFormHodgeSymbolComponent g p.val.val q.val.val x v)
    ((T p.val.val).apply_symm_apply (u p)))

-- Keep the phase, the finite form coordinates and the original round contraction together.
/-- The original sphere de Rham symbol is the finite Hodge symbol in the phased form coordinates. -/
theorem sphereDeRhamSymbol_hodge_components (r : ℕ)
    (z : TangentBundle (𝓡 r) (OrthogonalSphere r))
    (a : (sphereDeRhamParityBundle r 0).Fiber z) :
    let core := (sphereComplexifiedRoundMetric r).toCore z.proj
    let : NormedAddCommGroup (SphereComplexifiedTangent r z.proj) :=
      core.toNormedAddCommGroup
    let : InnerProductSpace ℂ (SphereComplexifiedTangent r z.proj) :=
      InnerProductSpace.ofCore core.toCore
    complexifiedTangentOddFormEquiv (orthogonalSphereRoundMetric r) z.proj
        (exteriorHodgePhaseEquiv (SphereComplexifiedTangent r z.proj) 1
          (sphereDeRhamSymbol r 0 z a)) =
      fun q ↦ ∑ p, differentialFormHodgeSymbolComponent (orthogonalSphereRoundMetric r)
        p.val.val q.val.val z.proj z.snd
        (complexifiedTangentEvenFormEquiv (orthogonalSphereRoundMetric r) z.proj
          (exteriorHodgePhaseEquiv (SphereComplexifiedTangent r z.proj) 0 a) p) := by
  classical
  intro _ _ _
  let C := SphereComplexifiedTangent r z.proj
  let g := orthogonalSphereRoundMetric r
  let v : C := (1 : ℂ) ⊗ₜ[ℝ] z.snd
  let d : Module.Dual ℂ C := innerₛₗ ℂ v
  have hd (w : C) : d w = complexifiedTangentCovectorMap g z.proj w z.snd :=
    sphereComplexifiedRoundMetric_inner_one_tmul r z.proj z.snd w
  let b := exteriorHodgePhaseEquiv C 0 a
  -- The original zero-parameter vector and the phase lemma fix both adjacent signs.
  have hvector : sphereDeRhamVector r 0 z = v := by
    simp only [sphereDeRhamVector, Complex.ofReal_zero, zero_mul,
      TensorProduct.zero_tmul, sub_zero, v]
  have hphase : exteriorHodgePhaseEquiv C 1 (sphereDeRhamSymbol r 0 z a) =
      Complex.I • cliffordSymbolParity v 0 b := by
    change exteriorHodgePhaseEquiv C (0 + 1)
      (koszulSymbolParity (sphereDeRhamVector r 0 z) 0 a) = _
    exact (exteriorHodgePhaseEquiv_koszulSymbolParity (sphereDeRhamVector r 0 z) 0 a).trans
      (congrArg (fun w : C ↦ Complex.I • cliffordSymbolParity w 0 b) hvector)
  exact (congrArg (complexifiedTangentOddFormEquiv g z.proj) hphase).trans
    (complexifiedTangentOddFormEquiv_symbol_sum g z.proj z.snd d hd b
      (Complex.I • cliffordSymbolParity v 0 b) rfl)

end AtiyahSinger
