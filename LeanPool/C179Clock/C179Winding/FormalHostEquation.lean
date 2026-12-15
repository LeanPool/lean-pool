/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Winding.ScalarTaylorGerm
public import LeanPool.C179Clock.C179Analytic.PrincipalComplexHost
import Mathlib.Tactic.LinearCombination

/-! # Formal Host Equation

Support for the physical clock synchronization theorem. -/

public section
noncomputable section
namespace C179Winding.FormalHostEquation
open C179Winding.ScalarTaylorGerm C179Analytic.PrincipalComplexHost
open MvPolynomial Set Filter
open scoped UpperHalfPlane Topology

/-- Denominator-cleared physical quadratic, with coordinates 0 = genuine
height, 1 = actual uncentered exponential value. -/
@[expose] def optical (x : ℝ) (p : ℍ) : MvPolynomial (Fin 2) ℂ :=
  C (p.im : ℂ) * X 0 * X 1 ^ 2 -
    (C (((x-p.re : ℝ) : ℂ)^2 + (p.im : ℂ)^2) + X 0 ^ 2) * X 1 + C (p.im : ℂ) * X 0

/-- The principal radical is nonvanishing even away from the germ's center. -/
private theorem actual_exp_quadratic (x : ℝ) (p : ℍ) (z : ℂ) :
    let H := b1NativeHeightCosh x p z
    let E := Complex.exp (b1NativeHeightLog x p z)
    E^2 - 2*H*E + 1 = 0 := by
  intro H E
  let r := (H^2-1)^(1/2 : ℂ)
  have hr : r ^ 2 = H^2-1 := by
    change ((H^2-1)^(1/2 : ℂ))^(2 : ℕ) = _
    rw [← Complex.cpow_mul_nat]
    have he : (1/2 : ℂ)*(2 : ℕ)=1 := by norm_num
    rw [he,Complex.cpow_one]
  have hne : H+r≠0 := by
    intro h
    have hn : r = -H := eq_neg_of_add_eq_zero_right h
    rw [hn,neg_sq] at hr
    exact one_ne_zero (by linear_combination hr)
  have hv : E=H+r := Complex.exp_log hne
  rw [hv]; linear_combination hr

/-- Identity on each true host exponential, in the formal Taylor ring, not an
assumed algebraic scalar or a power series centered by subtracting its value. -/
theorem actual_host_exp_formal (x : ℝ) (p : ℍ) {c : ℂ} (hc : c ≠ 0)
    (ha : AnalyticAt ℂ (b1NativeHeightLog x p) c) :
    let Z := jet c id
    let W := jet c (fun z => Complex.exp (b1NativeHeightLog x p z))
    W≠0 ∧ PowerSeries.C (p.im : ℂ)*Z*W^2 -
      (PowerSeries.C (((x-p.re : ℝ) : ℂ)^2+(p.im : ℂ)^2) + Z^2)*W +
        PowerSeries.C (p.im : ℂ)*Z = 0 := by
  let f : Fin 2 → ℂ → ℂ := ![id, fun z : ℂ => Complex.exp (b1NativeHeightLog x p z)]
  have hf : ∀ i, AnalyticAt ℂ (f i) c := by
    intro i; fin_cases i
    · exact analyticAt_id
    · exact ha.cexp'
  have hzero : (fun z => eval (fun i => f i z) (optical x p)) =ᶠ[𝓝 c] 0 := by
    filter_upwards [eventually_ne_nhds hc] with z hz
    have hp : (p.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.im_ne_zero
    let W := Complex.exp (b1NativeHeightLog x p z)
    have he : W^2 - 2*((((x-p.re : ℝ) : ℂ)^2+z^2+(p.im : ℂ)^2)/(2*z*(p.im : ℂ)))*W+1=0 :=
      actual_exp_quadratic x p z
    change eval (fun i => f i z) (optical x p) = 0
    simp only [optical,map_add,map_sub,map_mul,map_pow,eval_C,eval_X]
    change (p.im:ℂ)*z*W^2-((((x-p.re : ℝ):ℂ)^2+(p.im:ℂ)^2)+z^2)*W+(p.im:ℂ)*z=0
    linear_combination (norm := (field_simp [hz,hp]; ring)) (z*(p.im : ℂ))*he
  have hz : jet c (fun z => eval (fun i => f i z) (optical x p))=0 := by
    calc
      _ = jet c (fun _ => 0) := by
        ext n
        rw [coeff_jet,coeff_jet]
        exact congrArg ((n.factorial : ℂ)⁻¹ * ·) (hzero.iteratedDeriv_eq n)
      _ = 0 := by rw [jet_const,map_zero]
  have ht := (poly_jet (optical x p) hf).2.trans hz
  dsimp only
  constructor
  · intro hh
    have h0:=congrArg PowerSeries.constantCoeff hh
    rw [jet_zero_value,PowerSeries.constantCoeff_zero] at h0
    exact Complex.exp_ne_zero _ h0
  · have h₀ : f 0 = id := rfl
    have h₁ : f 1 = (fun z => Complex.exp (b1NativeHeightLog x p z)) := rfl
    simpa only
      [optical,map_add,map_sub,map_mul,map_pow,aeval_C,aeval_X,PowerSeries.algebraMap_eq,h₀,h₁]
      using ht

end C179Winding.FormalHostEquation
