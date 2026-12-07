/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Winding.AcquiredIndependence
public import LeanPool.C179Clock.C179Winding.ScalarTaylorGerm

/-! # Acquired Formal Host

Support for the physical clock synchronization theorem. -/

public section
namespace C179Winding.AcquiredFormalHost
open C179Winding.ScalarTaylorGerm C179Winding.AcquiredIndependence
open A62U5.Deck Matrix Set Filter MeasureTheory Polynomial C179Analytic.FiveTermClock
  C179Winding.NativeWindow
open scoped UpperHalfPlane MatrixGroups ENNReal Topology
attribute [local instance] C179Analytic.QuotientPortPairDescent.surfaceBorel
/-- The 13 logarithms are not placeholder variables. The same genuinely acquired
window labels are used for the uncentered Taylor series over the complex numbers. -/
theorem complete_window_to_algebraically_independent_formal_host (Γ : Subgroup PGL(2, ℝ))
    [ProperlyDiscontinuousSMul Γ ℍ] (s : Set Chart) :
    ∀ᵐ z ∂(((chartLeb.restrict s).withDensity (fun x => ENNReal.ofReal (((x.val 1*x.val
      3)^2)⁻¹))).map
      (quotientPorts Γ)), ∀ (u v : ℍ), Quotient.mk _ u=z.1 → Quotient.mk _ v=z.2 →
      ∀ (Δ : Subgroup PGL(2,ℝ)) [IsMulTorsionFree Δ] [ProperlyDiscontinuousSMul Δ ℍ]
        [CompactSpace (HostSurface Δ)] (D t : ℝ), DiamLe Δ D → 0≤D → 0≤t →
      ∀ (o : Bool), (o=true → PositiveHost Δ) → ∀ (a b : ℍ) (P Q : ℝ[X]),
        P.natDegree≤2 → Q.natDegree≤2 → (∀ r, 0≤r → 0<P.derivative.eval r) →
        (∀ r, 0≤r → 0<Q.derivative.eval r) →
        let width := if o then 26*D else 50*D
        (∀ h : Δ, dist a (h • b) ∈ Icc t (t+width) →
          ∃ k : Γ, P.eval (dist u (k • v))=Q.eval (dist a (h • b))) →
        ∃ (g w : Δ) (k : Fin 13 → Γ) (τ : ℝ),
          let y := fun n : ℕ => dist a (g^n • (w • b))
          let x := fun i : Fin 13 => dist u (k i • v)
          let p := fun i => (k i)⁻¹ • u
          StrictMono y ∧ StrictMono x ∧ (∀ i : Fin 13, y i.val ∈ Icc t (t+width) ∧
            P.eval (x i)=Q.eval (y i.val)) ∧
          (∀ n, Real.cosh (y (n+3))-Real.cosh (y n)=τ*(Real.cosh (y (n+2))-Real.cosh (y (n+1)))) ∧
          (∀ i, v.re≠(p i).re) ∧ (∀ i j, v.re≠((p i).re+(p j).re)/2) ∧ Function.Injective p ∧
          OriginalGerms (fun i => (k i).val) u v (fun i => y i.val) P Q ∧
          AlgebraicIndependent ℂ (fun i : Option (Fin 13) => jet (v.im : ℂ)
            (fun z => i.elim z (fun j => C179Analytic.PrincipalComplexHost.b1NativeHeightLog v.re
              (p j) z))) := by
  filter_upwards [complete_window_same_marks_with_host_independence Γ s] with z hz
  intro u v hu hv Δ _ _ _ D t hD h0 ht o ho a b P Q hP hQ dP dQ
  dsimp only
  intro gate
  obtain ⟨g,w,k,τ,hym,hxm,hit,rec,ha,hm,hp,original,ind⟩ :=
    hz u v hu hv Δ D t hD h0 ht o ho a b P Q hP hQ dP dQ gate
  refine ⟨g,w,k,τ,hym,hxm,hit,rec,ha,hm,hp,original,?_⟩
  apply independent_series_of_no_germ_relation _ _ ind
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hprincipal,_⟩ := original
  intro i
  cases i with
  | none => exact analyticAt_id
  | some j => exact (hprincipal j).1

end C179Winding.AcquiredFormalHost
