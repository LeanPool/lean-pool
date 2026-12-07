/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Analytic.PrincipalComplexHost
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Degree.Support

/-! # Five Term Clock

Support for the physical clock synchronization theorem. -/

public section
noncomputable section
namespace C179Analytic.FiveTermClock
open Set Filter Topology Matrix Polynomial MeasureTheory MeasureTheory.Measure
  FourGeneratorRecurrence RecurrenceCountableAtlas NativeUpperHalfClock MeasuredLiftHyperbolicArea
  QuadraticClockSameMeasurement FourHostOriginalFitSections QuotientPortPairDescent
    PrincipalComplexHost
open scoped UpperHalfPlane MatrixGroups
attribute [local instance] upperBorel surfaceBorel

private theorem quad_form (P : ℝ[X]) (hP : P.natDegree ≤ 2) :
    P = C (P.coeff 0)+C (P.coeff 1)*X+C (P.coeff 2)*X^2 :=
  (P.as_sum_range_C_mul_X_pow' (n := 3) (by omega)).trans (by simp [Finset.sum_range_succ])

private theorem quad_eval (P : ℝ[X]) (hP : P.natDegree ≤ 2) (x : ℝ) :
    P.eval x = P.coeff 0+P.coeff 1*x+P.coeff 2*x^2 := by
  calc P.eval x = (C (P.coeff 0)+C (P.coeff 1)*X+C (P.coeff 2)*X^2).eval x :=
          congrArg (fun Q : ℝ[X] => Q.eval x) (quad_form P hP)
       _ = _ := by simp

private theorem quad_deriv (P : ℝ[X]) (hP : P.natDegree ≤ 2) (x : ℝ) :
    P.derivative.eval x = P.coeff 1+2*P.coeff 2*x := by
  calc P.derivative.eval x = (C (P.coeff 0)+C (P.coeff 1)*X+C (P.coeff 2)*X^2).derivative.eval x :=
          congrArg (fun Q : ℝ[X] => Q.derivative.eval x) (quad_form P hP)
       _ = _ := by simp; ring

theorem monotone_clock_coefficients (P : ℝ[X]) (hP : P.natDegree ≤ 2)
    (hd : ∀ x, 0 ≤ x → 0 < P.derivative.eval x) : 0 < P.coeff 1 ∧ 0 ≤ P.coeff 2 := by
  have h0 := hd 0 le_rfl
  rw [quad_deriv P hP] at h0
  have h1 : 0 < P.coeff 1 := by simpa using h0
  refine ⟨h1,?_⟩
  by_contra! hn
  let t := -(P.coeff 1)/(2*P.coeff 2)
  have ht : 0 ≤ t := (div_pos_of_neg_of_neg (neg_neg_of_pos h1) (mul_neg_of_pos_of_neg two_pos
    hn)).le
  have hpos := hd t ht
  rw [quad_deriv P hP] at hpos
  have he : P.coeff 1+2*P.coeff 2*t = 0 := by dsimp [t]; field_simp [hn.ne]; ring
  linarith

/-- The four port coordinates and four clock coefficients normalized by the guest linear term. -/
@[expose] def pack (z : Coord 4) (P Q : ℝ[X]) : Coord 8 :=
  ![z 0,z 1,z 2,z 3,(P.coeff 0-Q.coeff 0)/Q.coeff 1,P.coeff 1/Q.coeff 1,
    P.coeff 2/Q.coeff 1,Q.coeff 2/Q.coeff 1]

theorem host_pack (z : Coord 4) (P Q : ℝ[X]) : host (pack z P Q) = z := by
  ext i; fin_cases i <;> rfl

/-- The exponent pairs of the five monomials in the normalized clock equation. -/
@[expose] def support : Fin 5 → ℕ × ℕ := ![(0,0),(1,0),(2,0),(0,1),(0,2)]
/-- The signed coefficients of the five monomials in the normalized clock equation. -/
@[expose] def weights (c : Coord 8) : Fin 5 → ℝ := ![-c 4,-c 5,-c 6,1,c 7]
/-- Assemble the bivariate clock polynomial from coefficients on the five-term support. -/
@[expose] def supportBipoly (C₀ : Fin 5 → ℝ) : (ℝ[X])[X] :=
  ∑ j, C (C (C₀ j)*X^(support j).1)*X^(support j).2

theorem five_support_injective : Function.Injective support := by decide
theorem five_support_axis (j) : (support j).1=0 ∨ (support j).2=0 := by fin_cases j <;> decide

theorem normalized_equation (c : Coord 8) (x y : ℝ)
    (h : y + c 7 * y ^ 2 = c 4 + c 5 * x + c 6 * x ^ 2) :
    ∑ j, weights c j*x^(support j).1*y^(support j).2=0 := by
  simp [Fin.sum_univ_succ,weights,support]
  linarith

theorem denormalized_bipoly (P Q : ℝ[X]) (hP : P.natDegree ≤ 2) (hQ : Q.natDegree ≤ 2)
    (hq : Q.coeff 1 ≠ 0) (z : Coord 4) :
    supportBipoly (weights (pack z P Q)) =
      C (C (-(Q.coeff 1))⁻¹) * (C P-Q.map (C : ℝ →+* ℝ[X])) := by
  calc supportBipoly (weights (pack z P Q)) =
      C (C (-(Q.coeff 1))⁻¹) * (C (C (P.coeff 0)+C (P.coeff 1)*X+C (P.coeff 2)*X^2)-
        (C (Q.coeff 0)+C (Q.coeff 1)*X+C (Q.coeff 2)*X^2).map (C : ℝ →+* ℝ[X])) := by
          have hcancel : (C (C (Q.coeff 1)⁻¹) : (ℝ[X])[X])*C (C (Q.coeff 1)) = 1 := by
            rw [← map_mul,← map_mul,inv_mul_cancel₀ hq,map_one,map_one]
          simp [supportBipoly,weights,pack,support,Fin.sum_univ_succ,div_eq_mul_inv,
            map_add,map_mul,map_sub,map_pow]
          linear_combination -(X : (ℝ[X])[X])*hcancel
       _ = _ := by rw [← quad_form P hP,← quad_form Q hQ]

/-- Physical input at the original point: no normalized coefficients or
quadratic degree/sign assumptions beyond the two printed degree bounds
and positive derivatives over the nonnegative ray. -/
theorem physical_init {g : Fin 13 → PGL(2, ℝ)} (u w : ℍ) (y : Fin 13 → ℝ)
    (P Q : ℝ[X]) (hP : P.natDegree ≤ 2) (hQ : Q.natDegree ≤ 2)
    (dQ : ∀ x, 0 ≤ x → 0 < Q.derivative.eval x)
    (hmatch : ∀ j, P.eval (nativeDist (g j) (liftCoord (u, w))) = Q.eval (y j)) :
    let v := pack (liftCoord (u,w)) P Q
    0≤v 7 ∧ ∀ j, rhs (fun i => nativeDist (g i)) j v = y j+v 7*(y j)^2 := by
  obtain ⟨hq1,hq2⟩ := monotone_clock_coefficients Q hQ dQ
  refine ⟨div_nonneg hq2 hq1.le,?_⟩
  intro j
  have h := hmatch j
  rw [quad_eval P hP,quad_eval Q hQ] at h
  simp only [rhs,host_pack]
  change (P.coeff 0-Q.coeff 0)/Q.coeff 1+
    (P.coeff 1/Q.coeff 1)*nativeDist (g j) (liftCoord (u,w))+
    (P.coeff 2/Q.coeff 1)*(nativeDist (g j) (liftCoord (u,w)))^2 =
    y j+(Q.coeff 2/Q.coeff 1)*(y j)^2
  field_simp [hq1.ne']
  linarith only [h]

/-- Exact pre-Ax numeric/analytic data for original physical polynomial
matches. No normalized coefficients, algebraic supports, generators or
growth hypotheses on neighboring points are supplied. -/
@[expose] def OriginalGerms (g : Fin 13 → PGL(2, ℝ)) (u w : ℍ) (y : Fin 13 → ℝ)
    (P Q : ℝ[X]) : Prop :=
  let h (i : Fin 13) := fun t => nativeDist (g i) (height u w t)
  ∃ (a : Fin 5 → ℝ → ℝ) (b : Fin 13 → ℝ → ℝ) (G : Fin 4 → ℝ → ℝ),
    (∀ j, AnalyticAt ℝ (a j) w.im) ∧ (∀ i, AnalyticAt ℝ (h i) w.im) ∧
    (∀ i, AnalyticAt ℝ (b i) w.im) ∧ (∀ j, AnalyticAt ℝ (G j) w.im) ∧
    (∀ t, a 3 t=1) ∧ (∀ i, b i w.im=y i) ∧
    supportBipoly (fun i => a i w.im) = C (C (-(Q.coeff 1))⁻¹)*(C P-Q.map (C : ℝ →+* ℝ[X])) ∧
    (∀ i, AnalyticAt ℂ (b1NativeHeightLog w.re ((g i)⁻¹ • u)) (w.im:ℂ) ∧
      (fun t : ℝ => b1NativeHeightLog w.re ((g i)⁻¹ • u) (t:ℂ)) =ᶠ[𝓝 w.im] (fun t => (h i t:ℂ))) ∧
    ∀ᶠ t in 𝓝 w.im, ∀ i, (∑ j, a j t*(h i t)^(support j).1*(b i t)^(support j).2)=0 ∧
      (relation i).eval₂ (MvPolynomial.eval₂Hom (Rat.castHom ℝ) (fun j => G j t)) (Real.cosh (b i
        t))=0 ∧
      ((relation i).coeff 1).eval₂ (Rat.castHom ℝ) (fun j => G j t)=1

theorem quotient_original_quadratic_clock_germs (Γ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul
  Γ ℍ]
    (D₁ D₂ : Set ℍ) :
    ∀ᵐ z ∂((restrictedPortArea Γ D₁).prod (restrictedPortArea Γ D₂)), ∀ (u w : ℍ),
      project Γ u=z.1 → project Γ w=z.2 → ∀ (k : Fin 13 → Γ) (y : Fin 13 → ℝ) (τ : ℝ) (P Q : ℝ[X]),
        let g := fun j => (k j).val
        (∀ i, 0<nativeDist (g i) (liftCoord (u,w))) →
        P.natDegree≤2 → Q.natDegree≤2 → (∀ x, 0≤x → 0<Q.derivative.eval x) →
        (∀ i, 0≤y i) → StrictMono y →
        (∀ i, P.eval (nativeDist (g i) (liftCoord (u,w)))=Q.eval (y i)) →
        (∀ n, outer (Real.cosh ∘ y) n=τ*middle (Real.cosh ∘ y) n) → OriginalGerms g u w y P Q := by
  filter_upwards [quotient_product_all_representatives Γ D₁ D₂] with z hz
  intro u w hu hw k y τ P Q
  dsimp only
  intro hdist hP hQ dQ hy hstrict hm hr
  let g := fun j => (k j).val
  let v := pack (liftCoord (u,w)) P Q
  have hv : host v=liftCoord (u,w) := host_pack _ _ _
  have hD : host v ∈ nativeDomain g := by rw [hv]; exact ⟨⟨u.im_pos,w.im_pos⟩,hdist⟩
  obtain ⟨hn,he⟩ := physical_init (g := g) u w y P Q hP hQ dQ hm
  have hpos : 0<Real.cosh (y 2)-Real.cosh (y 1) := by
    apply sub_pos.mpr
    apply Real.cosh_lt_cosh.mpr
    rw [abs_of_nonneg (hy 1),abs_of_nonneg (hy 2)]
    exact hstrict (by decide : (1:Fin 13)<2)
  have fit := hz u w hu hw k v y τ hv hD hn hy he hpos hr
  obtain ⟨c,b,G,ca,cc,bc,ba,ga,xa,ev⟩ := same_measured_fit_height_four_germs g u w v y hv hD fit
  let a := fun j t => weights (c t) j
  have pa (j : Fin 8) : AnalyticAt ℝ (fun t => c t j) w.im :=
    ((ContinuousLinearMap.proj (R := ℝ) j : Coord 8 →L[ℝ] ℝ).analyticAt _).comp ca
  have aa (j : Fin 5) : AnalyticAt ℝ (a j) w.im := by
    fin_cases j
    · exact (pa 4).neg
    · exact (pa 5).neg
    · exact (pa 6).neg
    · exact analyticAt_const
    · exact pa 7
  refine ⟨a,b,G,aa,xa,ba,ga,fun _ => rfl,bc,?_,fun i => physical_inverse_site_principal (g i) u w
    (hdist i),?_⟩
  · change supportBipoly (weights (c w.im)) = _
    rw [cc]
    exact denormalized_bipoly P Q hP hQ (monotone_clock_coefficients Q hQ dQ).1.ne' _
  · filter_upwards [ev] with t ht
    intro i
    exact ⟨normalized_equation _ _ _ (ht.2.1 i),ht.2.2 i⟩

end C179Analytic.FiveTermClock
