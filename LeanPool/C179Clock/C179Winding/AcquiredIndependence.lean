/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Winding.NativeWindow
public import LeanPool.C179Clock.C179Analytic.NativeFin13PrincipalPolynomialIndependence

/-! # Acquired Independence

Support for the physical clock synchronization theorem. -/

public section
namespace C179Winding.AcquiredIndependence
open A62U5.Deck Matrix Set Filter MeasureTheory Polynomial C179Analytic.FiveTermClock
  C179Winding.NativeWindow
open scoped UpperHalfPlane MatrixGroups ENNReal Topology
attribute [local instance] C179Analytic.QuotientPortPairDescent.surfaceBorel
/-- Literal definitional binding between the independently recovered historical
monodromy owner and the very functions occurring in the original measured
germ package, not a fresh choice of branches or unverified comparison. -/
theorem historical_log_is_exact (x : ℝ) (u : ℍ) :
    C179Analytic.b1NativeHeightLog x u = C179Analytic.PrincipalComplexHost.b1NativeHeightLog x u :=
      rfl

/-- The actual acquired host logarithms and height are polynomially independent;
the same acquired marks and real-germ/guest data are simultaneously returned. -/
theorem complete_window_same_marks_with_host_independence (Γ : Subgroup PGL(2, ℝ))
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
          ∀ f : MvPolynomial (Option (Fin 13)) ℂ,
            ((fun z => MvPolynomial.eval (fun a => a.elim z
              (fun j => C179Analytic.PrincipalComplexHost.b1NativeHeightLog v.re (p j) z)) f)
                =ᶠ[𝓝 (v.im : ℂ)] 0) → f=0 := by
  filter_upwards [printed_unlabelled_window_to_original_germs Γ s] with z hz
  intro u v hu hv Δ _ _ _ D t hD h0 ht o ho a b P Q hP hQ dP dQ
  dsimp only
  intro gate
  obtain ⟨g,w,k,τ,hym,hxm,hit,rec,ha,hm,hp,original⟩ :=
    hz u v hu hv Δ D t hD h0 ht o ho a b P Q hP hQ dP dQ gate
  refine ⟨g,w,k,τ,hym,hxm,hit,rec,ha,hm,hp,original,?_⟩
  exact C179Analytic.native_B1_fin13_named_logs_no_polynomial_relation Γ u v k ha hm hp

end C179Winding.AcquiredIndependence
