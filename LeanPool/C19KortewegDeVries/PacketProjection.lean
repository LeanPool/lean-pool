/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19KortewegDeVries.PacketCurrents
public import LeanPool.C19KortewegDeVries.PacketSteepening
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # The nonlinear coefficient of the exact native traveling-profile residual -/

@[expose] public section

namespace C19KdV.Packet

open C19KdV.ActionJet C19Jeans C19Bogoliubov C19Core.CoarseGraining LeanDirac Complex Filter
open scoped Topology
noncomputable section

theorem projected_gradient_via_ray {a b : ℝ → ℝ} {l : ℝ}
    (ha : DifferentiableAt ℝ a l) (hb : DifferentiableAt ℝ b l) (s : ℝ) :
    HasDerivAt (projectedImbalance a b s l)
      (deriv (rayCurrent (fun z => (a z)^2) (fun z => (b z)^2) s) l) 0 := by
  let y := direction s
  let c := velocity s
  let h := timeStep
  let q := Complex.arg (carrier seed)
  let Tp := planeCurrent a q (-c*h)
  let Tc := planeCurrent b 0 (y*(-c*h))
  let Xc := planeCurrent b 0 y
  let Xa := planeCurrent (a*b) 0 (1+y)
  have hp : DifferentiableAt ℝ Tp l := by
    unfold Tp planeCurrent
    fun_prop
  have hc : DifferentiableAt ℝ Tc l := by
    unfold Tc planeCurrent
    fun_prop
  have hx : DifferentiableAt ℝ Xc l := by
    unfold Xc planeCurrent
    fun_prop
  have hA : DifferentiableAt ℝ Xa l := by
    unfold Xa planeCurrent
    fun_prop
  have ht₁ := time_imbalance_gradient ha time_pos.ne' c q 1
  have ht₂ := time_imbalance_gradient hb time_pos.ne' c 0 y
  have hs := axis_imbalance_gradient hb y
  have hsA := (axis_imbalance_gradient (ha.mul hb) (1+y)).div_const 361
  have H := (ht₁.sub hsA).add (((ht₂.sub hs).sub hsA).const_mul y)
  have hlaw : rayCurrent (fun z => (a z)^2) (fun z => (b z)^2) s =
      fun z => ((-(c/h))*Tp z - 12*Xa z/361) +
        y*((-(c/h))*Tc z - 12*Xc z - 12*Xa z/361) := by
    funext z
    have he : (-c*h*y) = y*(-c*h) := by ring
    simp only [rayCurrent]
    change -(c/h)*((a z)^2*Real.sin (q+(-c*h)*z)+
      y*(b z)^2*Real.sin ((-c*h*y)*z)) -
      12*(y*(b z)^2*Real.sin (y*z)+(1+y)*((a z)^2*(b z)^2)*
        Real.sin ((1+y)*z)/361) = _
    rw [he]
    simp only [Tp, Tc, Xc, Xa, planeCurrent, Pi.mul_apply, zero_add, mul_pow]
    ring
  have Hlaw := ((hp.hasDerivAt.const_mul (-(c/h))).sub
    ((hA.hasDerivAt.const_mul 12).div_const 361)).add
      ((((hc.hasDerivAt.const_mul (-(c/h))).sub (hx.hasDerivAt.const_mul 12)).sub
        ((hA.hasDerivAt.const_mul 12).div_const 361)).const_mul y)
  have hd : deriv (rayCurrent (fun z => (a z)^2) (fun z => (b z)^2) s) l =
      (-(c/h))*deriv Tp l - 12*deriv Xa l/361 +
        y*((-(c/h))*deriv Tc l - 12*deriv Xc l - 12*deriv Xa l/361) := by
    rw [hlaw]
    exact Hlaw.deriv
  rw [hd]
  convert H using 1
  · rfl
  · simp only [Tp, Tc, Xc, Xa, one_mul]
    ring

theorem sample_product (a b : ℝ → ℝ) (l e d f x : ℝ) :
    sample a 0 d l e x * sample b 0 f l e x = sample (a*b) 0 (d+f) l e x := by
  unfold sample phase
  simp only [zero_add, Pi.mul_apply]
  rw [show (d+f)*(l*x+e*x^2/2) = d*(l*x+e*x^2/2)+f*(l*x+e*x^2/2) by ring]
  push_cast
  rw [add_mul, Complex.exp_add]
  ring

/-- Agreement between the moving-profile residual and the phase defect
of the actual centered advance at the observed site. -/
theorem projected_advance_defect {Site : Type} (g : C19Lattice Site) (i : Site)
    (a b : ℝ → ℝ) (s l e : ℝ) (u v : Site → ℂ)
    (hu : u i = sample a 0 1 l e 0)
    (hv : v i = sample b 0 (direction s) l e 0)
    (hun : ∀ n, u (g.neighbor i n) = sample a 0 1 l e (c19Coord 0 n : ℝ))
    (hvn : ∀ n, v (g.neighbor i n) = sample b 0 (direction s) l e (c19Coord 0 n : ℝ)) :
    let h := timeStep
    let c := velocity s
    let y := direction s
    let q := Complex.arg (carrier seed)
    let u₀ := sample a (-q) 1 l e (c*h)
    let v₀ := sample b 0 y l e (c*h)
    let u₂ := sample a q 1 l e (-c*h)
    let v₂ := sample b 0 y l e (-c*h)
    let uNext := scalarCenteredStep h u₀ (u i) (polarizedPsiForce g u v (fun _ => 0) i)
    let vNext := scalarCenteredStep h v₀ (v i) (polarizedChiForce g u v (fun _ => 0) i)
    projectedImbalance a b s l e =
      (timeLink h (u i) u₂-timeLink h (u i) uNext)/h +
        y*((timeLink h (v i) v₂-timeLink h (v i) vNext)/h) := by
  dsimp only
  let h := timeStep
  let c := velocity s
  let y := direction s
  let q := Complex.arg (carrier seed)
  have hs := axis_bond_sum g v i b y l e hv hvn
  have hA := axis_bond_sum g (v*u) i (a*b) (1+y) l e (by
    change v i*u i = _
    rw [mul_comm, hu, hv, sample_product]) (fun n => by
    change v (g.neighbor i n)*u (g.neighbor i n) = _
    rw [mul_comm, hun, hvn, sample_product])
  have hψ := phase_step_balance time_pos.ne' (sample a (-q) 1 l e (c*h)) (u i)
    (polarizedPsiForce g u v (fun _ => 0) i)
  have hχ := phase_step_balance time_pos.ne' (sample b 0 y l e (c*h)) (v i)
    (polarizedChiForce g u v (fun _ => 0) i)
  rw [psi_phase_source, hA] at hψ
  rw [chi_phase_source, hs, hA] at hχ
  unfold projectedImbalance timeImbalance axisImbalance
  dsimp only
  simp only [neg_mul, neg_neg, neg_zero] at hψ hχ ⊢
  rw [hu] at hψ ⊢
  rw [hv] at hχ ⊢
  simp only [c, h, q, y] at hψ hχ ⊢
  field_simp [time_pos.ne'] at hψ hχ ⊢
  linear_combination hψ + direction s * hχ
/-- Genuine positive amplitudes near the occupied orbit. -/
def matterProfile (s l : ℝ) : ℝ := Real.sqrt (matterRay s l)

/-- Regulator amplitude on the same moving profile. -/
def regulatorProfile (s l : ℝ) : ℝ := Real.sqrt (regulatorRay s l)

private theorem ray_positive (s : ℝ) :
    ∀ᶠ l : ℝ in 𝓝 0, 0 < matterRay s l ∧ 0 < regulatorRay s l := by
  have ha : Continuous (matterRay s) := by unfold matterRay densityRay; fun_prop
  have hb : Continuous (regulatorRay s) := by unfold regulatorRay densityRay; fun_prop
  have hap : 0 < matterRay s 0 := by
    simp [matterRay,densityRay,population,occupation_pos seed_background.belowVacuum]
  have hbp : 0 < regulatorRay s 0 := by
    simp [regulatorRay,densityRay,ActionJet.density,seed_background.positive]
  exact (ha.continuousAt.tendsto.eventually (lt_mem_nhds hap)).and
    (hb.continuousAt.tendsto.eventually (lt_mem_nhds hbp))

/-- On nearby positive densities the projected exact lattice residual
has the same gradient derivative as the stationary plane current. -/
theorem nearby_projected_gradient (s : ℝ) :
    ∀ᶠ l : ℝ in 𝓝 0, deriv (projectedImbalance (matterProfile s) (regulatorProfile s) s l) 0 =
      deriv (rayCurrent (matterRay s) (regulatorRay s) s) l := by
  have hpos := ray_positive s
  have he : (fun l => rayCurrent (fun z => (matterProfile s z)^2)
      (fun z => (regulatorProfile s z)^2) s l) =ᶠ[𝓝 0]
      rayCurrent (matterRay s) (regulatorRay s) s := by
    filter_upwards [hpos] with l hl
    dsimp only [rayCurrent, matterProfile, regulatorProfile]
    rw [Real.sq_sqrt hl.1.le, Real.sq_sqrt hl.2.le]
  filter_upwards [hpos, he.deriv] with l hl hh
  have ha₀ : DifferentiableAt ℝ (matterRay s) l := by unfold matterRay densityRay; fun_prop
  have hb₀ : DifferentiableAt ℝ (regulatorRay s) l := by unfold regulatorRay densityRay; fun_prop
  have ha := (Real.hasDerivAt_sqrt hl.1.ne').differentiableAt.comp l ha₀
  have hb := (Real.hasDerivAt_sqrt hl.2.ne').differentiableAt.comp l hb₀
  exact (projected_gradient_via_ray ha hb s).deriv.trans hh

/-- Mixed amplitude and comoving-gradient derivative of the exact native
phase residual at the occupied orbit. -/
theorem native_projected_steepening (s : ℝ) :
    HasDerivAt (fun l =>
      deriv (projectedImbalance (matterProfile s) (regulatorProfile s) s l) 0)
      (currentCurvature s) 0 :=
  (ray_current_second s).congr_of_eventuallyEq (nearby_projected_gradient s)

theorem native_slow_steepening_nonzero {s : ℝ} (hs : s ∈ slowBand) :
    0 < deriv (fun l =>
      deriv (projectedImbalance (matterProfile s) (regulatorProfile s) s l) 0) 0 := by
  rw [(native_projected_steepening s).deriv]
  exact current_curvature_pos hs

/-- The slow direction contracted against the temporal phase Hessian. -/
def slowInertia (s : ℝ) : ℝ := matterMass+regulatorMass*(direction s)^2

/-- The steepening coefficient in the right-moving spatial phase-gradient convention. -/
def steepeningCoefficient (s : ℝ) : ℝ := -currentCurvature s/(velocity s*slowInertia s)

theorem slow_inertia_pos (s : ℝ) : 0 < slowInertia s := by
  have hp := occupation_pos seed_background.belowVacuum
  unfold slowInertia matterMass regulatorMass population ActionJet.density
  positivity [effective_inertia_positive, seed_background.positive]

/-- The certified signed coefficient and the exact native mixed phase derivative. -/
theorem slow_steepening_coefficient {s : ℝ} (hs : s ∈ slowBand) :
    steepeningCoefficient s < 0 ∧
      deriv (fun l =>
        deriv (projectedImbalance (matterProfile s) (regulatorProfile s) s l) 0) 0 =
        -(velocity s*slowInertia s)*steepeningCoefficient s := by
  have hpos : 0 < s := lt_trans (by norm_num : (0:ℝ) < 64/1000) hs.1
  have hv : 0 < velocity s := Real.sqrt_pos.mpr (by positivity)
  have hn := mul_pos hv (slow_inertia_pos s)
  constructor
  · exact div_neg_of_neg_of_pos (neg_neg_of_pos (current_curvature_pos hs)) hn
  · rw [(native_projected_steepening s).deriv]
    unfold steepeningCoefficient
    field_simp [hv.ne', (slow_inertia_pos s).ne']
end

end C19KdV.Packet
