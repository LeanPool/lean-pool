/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Winding.ClockField

/-! # Clock Specialization

Support for the physical clock synchronization theorem. -/

public section
noncomputable section
namespace C179Winding.ClockSpecialization
open Polynomial C179Winding.ClockField C179Winding.FiveTermFormalFit C179Winding.RealMeasuredTaylor
open C179Analytic.FiveTermClock Matrix Set
local notation "S" => PowerSeries ℂ
local notation "F" => FractionRing S
local notation "incl" => algebraMap S F

/-- Specialize only after descent to the domain of regular coefficients. There is
no purported evaluation homomorphism on the full fraction field at the center. -/
theorem regular_line {R K k : Type*} [CommRing R] [CommRing K] [CommRing k]
    (j : R →+* K) (mono : Function.Injective j) (e : R →+* k)
    (p q : R[X]) (r h : R)
    (line : p.map j = (q.map j).comp (C (j r) * X + C (j h))) :
    p.map e=(q.map e).comp (C (e r)*X+C (e h)) := by
  have base : p=q.comp (C r*X+C h) := by
    apply Polynomial.map_injective j mono
    simpa [Polynomial.map_comp] using line
  rw [base,Polynomial.map_comp]
  simp

/-- The negative host quadratic after sending the analytic coefficients to power series. -/
@[expose] def hp {c : ℝ} (a : Fin 5 → analyticFuncs c) : S[X] :=
  -(C (realComplexMap c (a 0))+C (realComplexMap c (a 1))*X+
    C (realComplexMap c (a 2))*X^2)
/-- The normalized guest quadratic after sending its analytic coefficient to a power series. -/
@[expose] def gp {c : ℝ} (a : Fin 5 → analyticFuncs c) : S[X] :=
  X+C (realComplexMap c (a 4))*X^2

theorem recorder_maps {c : ℝ} (a : Fin 5 → analyticFuncs c) :
    (hp a).map incl=(hostPoly a).map (algebraMap (coeffField a) F) ∧
    (gp a).map incl=(guestPoly a).map (algebraMap (coeffField a) F) := by
  have hv (n : Fin 4) : algebraMap (coeffField a) F (w a n)=vCoef a n := rfl
  constructor <;> simp [hp,gp,hostPoly,guestPoly,hv,vCoef]

/-- Extract the affine identity between the original center recorder polynomials
in C[X]; the intercept is the measured regular-series difference, not a freely
chosen constant recovered from a denominator. -/
theorem normalized_line_at_center {c : ℝ} (a : Fin 5 → analyticFuncs c) (x y : S) (r : ℚ)
    (line : (hostPoly a).map (algebraMap (coeffField a) F) =
      ((guestPoly a).map (algebraMap (coeffField a) F)).comp (C (r : F) * X +
        C (incl y - (r : F) * incl x))) :
    let e := (PowerSeries.constantCoeff : S→+*ℂ)
    (hp a).map e=((gp a).map e).comp (C (r:ℂ)*X+C (e y-(r:ℂ)*e x)) := by
  let t : S := PowerSeries.C (r:ℂ)
  have ht : incl t=(r:F) := by
    change algebraMap S F (algebraMap ℂ S (r:ℂ))=(r:F)
    rw [←IsScalarTower.algebraMap_apply ℂ S F,map_ratCast]
  obtain ⟨h1,h2⟩ := recorder_maps a
  have lift : (hp a).map incl=((gp a).map incl).comp
      (C (incl t)*X+C (incl (y-t*x))) := by simpa [h1,h2,ht] using line
  have eq := regular_line incl (IsFractionRing.injective S F) PowerSeries.constantCoeff (hp a) (gp
    a) t (y-t*x) lift
  simpa [t] using eq

/-- Undo the normalization on the physical fiber.  Evaluating the original
five-term bivariate clock in Y at the recovered real affine polynomial is
legitimate even at a degenerate quadratic coefficient. -/
theorem original_recorders (a : Fin 5 → ℝ) (P Q : ℝ[X]) (r h : ℝ)
    (h3 : a 3 = 1) (hq : Q.coeff 1 ≠ 0)
    (hB : supportBipoly a = C (C (-(Q.coeff 1))⁻¹) * (C P - Q.map Polynomial.C))
    (hline : -(C (a 0) + C (a 1) * X + C (a 2) * X ^ 2) =
      (X + C (a 4) * X ^ 2).comp (C r * X + C h)) :
    P=Q.comp (C r*X+C h) := by
  let f := C r*X+C h
  have exps : C179Analytic.FiveTermClock.support =
      ![(0,0),(1,0),(2,0),(0,1),(0,2)] := rfl
  have zero : (supportBipoly a).eval f=0 := by
    simp [supportBipoly,exps,Fin.sum_univ_succ,h3,f]
    simp [Polynomial.add_comp,Polynomial.mul_comp,Polynomial.pow_comp] at hline
    linear_combination -hline
  rw [hB,eval_mul,eval_C,eval_sub,eval_C,eval_map] at zero
  have nz : (C (-(Q.coeff 1))⁻¹ : ℝ[X])≠0 := C_ne_zero.mpr (inv_ne_zero (neg_ne_zero.mpr hq))
  exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left nz)

/-- The original real P,Q, not just the synthesized formal recorder, obey the
line identity. The intercept is literally the selected physical y-rx. -/
theorem specialize_original_real_clock {c : ℝ} (a : Fin 5 → analyticFuncs c)
    (x y : S) (x₀ y₀ : ℝ) (r : ℚ) (P Q : ℝ[X])
    (hB : supportBipoly (fun i => (a i).val c) =
      C (C (-(Q.coeff 1))⁻¹) * (C P - Q.map Polynomial.C))
    (h3 : (a 3).val c = 1) (hq : Q.coeff 1 ≠ 0)
    (hx : x.constantCoeff = (x₀ : ℂ)) (hy : y.constantCoeff = (y₀ : ℂ))
    (line : (hostPoly a).map (algebraMap (coeffField a) F) =
      ((guestPoly a).map (algebraMap (coeffField a) F)).comp
        (C (r : F) * X + C (incl y - (r : F) * incl x))) :
    P=Q.comp (C (r:ℝ)*X+C (y₀-(r:ℝ)*x₀)) := by
  have reg := normalized_line_at_center a x y r line
  apply original_recorders _ _ _ _ _ h3 hq hB
  apply Polynomial.map_injective Complex.ofRealHom Complex.ofRealHom.injective
  simpa [hp,gp,real_value,hx,hy,Polynomial.map_comp] using reg

end C179Winding.ClockSpecialization
