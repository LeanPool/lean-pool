/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19KortewegDeVries.NativeQuadraticStep
public import LeanPool.C19KortewegDeVries.SlowTimePhase

/-! # Separate matter and regulator phase balances for the live update -/

@[expose] public section

namespace C19KdV

open Complex LeanDirac C19Core.CoarseGraining

noncomputable section

variable {Site : Type}

/-- The temporal phase current on a pair of consecutive field layers. -/
def timeLink (h : ℝ) (earlier later : ℂ) : ℝ :=
  (star earlier * later).im / h

/-- Signed sum of incident phase currents for one native stencil field. -/
def stencilPhaseFlux (g : C19Lattice Site) (u : Site → ℂ) (i : Site) : ℝ :=
  (star (u i) * spectralRulerForce g u i).im

private theorem conjugate_product_im (v : ℂ) : (star v * v).im = 0 := by
  rw [mul_comm]
  exact congrArg Complex.im (Complex.mul_conj v)

theorem phase_step_balance {h : ℝ} (hh : h ≠ 0) (earlier now F : ℂ) :
    timeLink h now (scalarCenteredStep h earlier now F) - timeLink h earlier now =
      h*(star now*F).im := by
  unfold timeLink scalarCenteredStep
  simp [Complex.mul_im, Complex.mul_re, ← ofReal_pow]
  field_simp [hh]
  ring

/-- The on-site amplitude force is invisible to the phase current. -/
theorem psi_phase_source (g : C19Lattice Site) (u v : Site → ℂ) (i : Site) :
    (star (u i)*polarizedPsiForce g u v (fun _ => 0) i).im =
      stencilPhaseFlux g (v*u) i / 361 := by
  unfold polarizedPsiForce stencilPhaseFlux
  simp only [map_zero, add_zero, star_zero, zero_mul, mul_add, add_im, ← mul_div_assoc,
    ← mul_assoc, ← star_mul, Pi.mul_apply]
  have hz (T : ℝ) : ((star (u i) * -(T : ℂ)) * u i).im = 0 := by
    rw [mul_right_comm, Complex.mul_im, conjugate_product_im]
    simp
  rw [hz, zero_add, div_eq_mul_inv, Complex.mul_im]
  norm_num
  ring

/-- The regulator receives the same area phase current and its own spring current. -/
theorem chi_phase_source (g : C19Lattice Site) (u v : Site → ℂ) (i : Site) :
    (star (v i)*polarizedChiForce g u v (fun _ => 0) i).im =
      stencilPhaseFlux g v i + stencilPhaseFlux g (v*u) i / 361 := by
  unfold polarizedChiForce stencilPhaseFlux
  simp only [map_zero, add_zero, mul_add, add_im, ← mul_div_assoc,
    ← mul_assoc, ← star_mul, Pi.mul_apply]
  have hz (T : ℝ) : ((star (v i) * -(T : ℂ)) * v i).im = 0 := by
    rw [mul_right_comm, Complex.mul_im, conjugate_product_im]
    simp
  rw [hz, zero_add, div_eq_mul_inv, Complex.mul_im]
  norm_num
  ring

/-- Both on-site phase currents of the actual two-field centered step. -/
theorem native_two_phase_balance [Fintype Site] (g : C19Lattice Site)
    {h : ℝ} (hh : h ≠ 0) (u₀ v₀ u v : Site → ℂ) (i : Site) :
    let next := vectorLayer (LeanGauge.advance h (c19Bond g)
      (stateOfLayer (polarizedLayer u₀ v₀ (fun _ => 0)))
      (stateOfLayer (polarizedLayer u v (fun _ => 0)))) i
    timeLink h (u i) (next.1 0) - timeLink h (u₀ i) (u i) =
        h * (stencilPhaseFlux g (v*u) i / 361) ∧
      timeLink h (v i) (next.2 1) - timeLink h (v₀ i) (v i) =
        h * (stencilPhaseFlux g v i + stencilPhaseFlux g (v*u) i / 361) := by
  dsimp only
  rw [polarized_centered_step]
  change (timeLink h (u i)
    (scalarCenteredStep h (u₀ i) (u i) (polarizedPsiForce g u v (fun _ => 0) i)) -
      timeLink h (u₀ i) (u i) = _) ∧
    (timeLink h (v i)
      (scalarCenteredStep h (v₀ i) (v i) (polarizedChiForce g u v (fun _ => 0) i)) -
      timeLink h (v₀ i) (v i) = _)
  simp only [phase_step_balance hh, psi_phase_source, chi_phase_source, and_self]

/-- The phase current of a directed bond before the cubical weight. -/
def bondPhase (a b : ℂ) : ℝ := (star a * b).im

theorem bond_phase_reverse (a b : ℂ) : bondPhase a b = -bondPhase b a := by
  simp [bondPhase, Complex.mul_im]
  ring

/-- The phase flux is exactly a weighted sum of antisymmetric bonds. -/
theorem stencil_phase_bonds (g : C19Lattice Site) (u : Site → ℂ) (i : Site) :
    stencilPhaseFlux g u i =
      ∑ n, (2*c19Weight n) * bondPhase (u i) (u (g.neighbor i n)) := by
  unfold stencilPhaseFlux spectralRulerForce
  simp only [Complex.real_smul, Finset.mul_sum]
  have him {v : C19Neighbor → ℂ} :
      (∑ n, v n).im = ∑ n, (v n).im := map_sum Complex.imCLM v Finset.univ
  rw [him]
  apply Finset.sum_congr rfl
  intro n _
  change (star (u i) * ((↑(2*c19Weight n) : ℂ) * (u (g.neighbor i n) - u i))).im = _
  have he : (star (u i) * (u (g.neighbor i n) - u i)).im =
      bondPhase (u i) (u (g.neighbor i n)) := by
    rw [mul_sub, Complex.sub_im, conjugate_product_im, sub_zero]
    rfl
  rw [mul_left_comm, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, he]

theorem plane_bond_phase (z : ℂ) (θ : ℝ) :
    bondPhase z (z * phase θ) = normSq z * Real.sin θ := by
  unfold bondPhase
  have hz : z * star z = (normSq z : ℂ) := Complex.mul_conj z
  rw [← mul_assoc, mul_comm (star z) z, hz, Complex.mul_im]
  simp [phase, Complex.exp_ofReal_mul_I_im]

/-- The positive time-link current of a plane phase equals the phase
derivative of one half the exact centered kinetic symbol. -/
theorem plane_time_link_is_action_current (h ω : ℝ) (hh : h ≠ 0) (z : ℂ) :
    timeLink h z (z * phase (h*ω)) = normSq z * deriv (centeredSymbol h) ω / 2 := by
  have ht := ((hasDerivAt_id ω).const_mul h)
  have hc := ((Real.hasDerivAt_cos (h * ω)).comp ω (by simpa using ht)).const_sub 1
  have H := (hc.const_mul 2).div_const (h^2)
  have hD : HasDerivAt (centeredSymbol h) (2 * Real.sin (h*ω) / h) ω := by
    convert H using 1
    · rfl
    · field_simp [hh]
  change bondPhase z (z * phase (h*ω)) / h = _
  rw [plane_bond_phase, hD.deriv]
  ring

/-- For the axis symbol the summed forward-face-and-edge weight is twelve.
The plane bond current at this weight equals the derivative of the
half-symbol used by the native phase action. -/
theorem plane_axis_bond_is_action_current (k : ℝ) (z : ℂ) :
    12 * bondPhase z (z * phase k) = normSq z * deriv axisStencilRate k / 2 := by
  have hD : HasDerivAt axisStencilRate (24 * Real.sin k) k := by
    unfold axisStencilRate
    simpa using ((Real.hasDerivAt_cos k).const_sub 1).const_mul 24
  rw [plane_bond_phase, hD.deriv]
  ring
/-- On a finite lattice the phase currents cancel edge by edge. -/
theorem summed_phase_flux_zero [Fintype Site] (g : C19Lattice Site) (u : Site → ℂ) :
    ∑ i, stencilPhaseFlux g u i = 0 := by
  let current (e : C19Edge Site) := (2*c19Weight e.2) *
    bondPhase (u e.1) (u (g.neighbor e.1 e.2))
  have hr (e : C19Edge Site) : current (c19EdgeReverseEquiv g e) = -current e := by
    change (2*c19Weight (c19Reverse e.2)) *
      bondPhase (u (g.neighbor e.1 e.2)) (u (g.neighbor (g.neighbor e.1 e.2) (c19Reverse e.2))) =
        -current e
    rw [g.neighbor_reverse, c19_reverse_weight, bond_phase_reverse (u (g.neighbor e.1 e.2))]
    ring
  have hs := Equiv.sum_comp (c19EdgeReverseEquiv g) current
  simp only [hr, Finset.sum_neg_distrib] at hs
  have hz : ∑ e, current e = 0 := by linarith
  rw [Fintype.sum_prod_type] at hz
  simpa only [stencil_phase_bonds] using hz

/-- Finite-grid conservation applies independently to the two live
time-link currents under a full centered step. -/
theorem native_two_phase_conservation [Fintype Site] (g : C19Lattice Site) {h : ℝ} (hh : h ≠ 0)
    (u₀ v₀ u v : Site → ℂ) :
    let next := vectorLayer (LeanGauge.advance h (c19Bond g)
      (stateOfLayer (polarizedLayer u₀ v₀ (fun _ => 0)))
      (stateOfLayer (polarizedLayer u v (fun _ => 0))))
    (∑ i, timeLink h (u i) ((next i).1 0)) = (∑ i, timeLink h (u₀ i) (u i)) ∧
    (∑ i, timeLink h (v i) ((next i).2 1)) = (∑ i, timeLink h (v₀ i) (v i)) := by
  dsimp only
  constructor
  · have he (i : Site) := (native_two_phase_balance g hh u₀ v₀ u v i).1
    apply sub_eq_zero.mp
    rw [← Finset.sum_sub_distrib]
    simp_rw [he, ← mul_div_assoc]
    rw [← Finset.sum_div, ← Finset.mul_sum, summed_phase_flux_zero]
    simp
  · have he (i : Site) := (native_two_phase_balance g hh u₀ v₀ u v i).2
    apply sub_eq_zero.mp
    rw [← Finset.sum_sub_distrib]
    simp_rw [he]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div,
      summed_phase_flux_zero, summed_phase_flux_zero]
    simp

end

end C19KdV
