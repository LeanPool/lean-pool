/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMadelungDerivation. -/
module
public import LeanPool.MadelungChoquardConvergence.BoostedPhase

/-! # The boosted Laplacian from the actual C19 sampled rays -/

@[expose] public section

namespace C19Madelung

open Complex LeanDirac C19SchrodingerPoisson C19Core.CoarseGraining
noncomputable section

/-- Restriction of a complex profile to a directed C19 ray. -/
def macroRay (f : MacroPoint → ℂ) (x : MacroPoint) (d : C19Neighbor) (s : ℝ) : ℂ :=
  f (x + s • offsetVector d)

theorem boostedRay_eq (A : MacroPoint → ℝ) (freq k τ : ℝ) (x : MacroPoint)
    (d : C19Neighbor) (s : ℝ) :
    macroRay (boostedMatter A freq k τ) x d s =
      unitPhase (boostAngle freq k τ x + (k * (c19Coord 0 d : ℝ)) * s) *
        (spatialLine A (x - τ • boostVelocity k) d s : ℂ) := by
  have hθ : boostAngle freq k τ (x + s • offsetVector d) =
      boostAngle freq k τ x + (k * (c19Coord 0 d : ℝ)) * s := by
    simp only [boostAngle, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    unfold offsetVector
    ring
  have hpos : (x + s • offsetVector d) - τ • boostVelocity k =
      (x - τ • boostVelocity k) + s • offsetVector d := by abel
  unfold macroRay boostedMatter spatialLine
  rw [hθ, hpos]

private theorem spatialLine_first (A : MacroPoint → ℝ) (hA : Differentiable ℝ A)
    (y : MacroPoint) (d : C19Neighbor) :
    deriv (spatialLine A y d) 0 = fderiv ℝ A y (offsetVector d) := by
  have hline : HasDerivAt (fun s : ℝ => y + s • offsetVector d) (offsetVector d) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const (offsetVector d)).const_add y
    simpa only [id_eq, one_smul] using h
  have h := (hA (y + (0 : ℝ) • offsetVector d)).hasFDerivAt.comp_hasDerivAt 0 hline
  change HasDerivAt (spatialLine A y d) _ 0 at h
  simpa only [zero_smul, add_zero] using h.deriv

theorem boostedRay_second (A : MacroPoint → ℝ) (hA : ContDiff ℝ 4 A) (freq k τ : ℝ)
    (x : MacroPoint) (d : C19Neighbor) :
    let y := x - τ • boostVelocity k
    let q := k * (c19Coord 0 d : ℝ)
    iteratedDeriv 2 (macroRay (boostedMatter A freq k τ) x d) 0 =
      unitPhase (boostAngle freq k τ x) *
        ((directionalCurvature (macroHessian A y) d : ℝ) +
          2 * I * (q : ℝ) * fderiv ℝ A y (offsetVector d) - (q ^ 2 : ℝ) * A y) := by
  intro y q
  let f := spatialLine A y d
  let g := fun s => unitPhase (boostAngle freq k τ x + q * s)
  have hf : ContDiff ℝ 4 f := by unfold f spatialLine; exact hA.comp (by fun_prop)
  have hc : ContDiff ℝ 4 (fun s => (f s : ℂ)) := ofRealCLM.contDiff.comp hf
  have hg : ContDiff ℝ 4 g := by
    have hh : ContDiff ℝ 4 (fun s : ℝ => boostAngle freq k τ x + q * s) := by fun_prop
    exact (ofRealCLM.contDiff.comp hh).mul contDiff_const |>.cexp
  have hcast (m : ℕ) (hm : m ≤ 4) :
      iteratedDeriv m (fun s => (f s : ℂ)) 0 = ((iteratedDeriv m f 0 : ℝ) : ℂ) :=
    iteratedDeriv_linear ofRealCLM f m (hf.of_le (by exact_mod_cast hm)) 0
  have hzero : f 0 = A y := by simp [f, spatialLine]
  have hfirst : iteratedDeriv 1 f 0 = fderiv ℝ A y (offsetVector d) := by
    rw [iteratedDeriv_one]
    exact spatialLine_first A (hA.differentiable (by norm_num)) y d
  have hsecond : iteratedDeriv 2 f 0 = directionalCurvature (macroHessian A y) d :=
    spatialLine_curvature A y d (hA.of_le (by norm_num))
  rw [funext (boostedRay_eq A freq k τ x d)]
  rw [iteratedDeriv_fun_mul (hg.contDiffAt.of_le (by norm_num)) (hc.contDiffAt.of_le (by norm_num))]
  norm_num [Finset.sum_range_succ, g, phase_line_iteratedDeriv, hcast 0 (by decide),
    hcast 1 (by decide), hcast 2 (by decide), iteratedDeriv_zero, hzero, hfirst, hsecond]
  ring_nf
  rw [I_sq]
  ring

private theorem fderiv_offset_sum (A : MacroPoint → ℝ) (y : MacroPoint)
    (d : C19Neighbor) :
    fderiv ℝ A y (offsetVector d) =
      ∑ b : Fin 3, (c19Coord b d : ℝ) * fderiv ℝ A y (Pi.single b 1) := by
  have hv : offsetVector d = ∑ b : Fin 3, (c19Coord b d : ℝ) • (Pi.single b 1 : MacroPoint) := by
    funext j
    simp [offsetVector, Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  rw [hv, map_sum]
  simp only [map_smul, smul_eq_mul]

/-- The wave-vector terms in the moving Laplacian have exactly the same
C19 second moment as the unmodulated Hessian. -/
theorem boostedLap_eq_c19_trace (A : MacroPoint → ℝ) (hA : ContDiff ℝ 4 A)
    (freq k τ : ℝ) (x : MacroPoint) :
    12 * boostedLap A freq k τ x =
      ∑ d : C19Neighbor, (c19Weight d : ℂ) *
        iteratedDeriv 2 (macroRay (boostedMatter A freq k τ) x d) 0 := by
  let y := x - τ • boostVelocity k
  have hdiff :
      ∑ d : C19Neighbor, c19Weight d * (c19Coord 0 d : ℝ) * fderiv ℝ A y (offsetVector d) =
        12 * boostGradient A y := by
    simp_rw [fderiv_offset_sum]
    have h := c19_directional_average 0 (fun b => fderiv ℝ A y (Pi.single b 1))
    unfold boostGradient
    exact (div_eq_iff (by norm_num : (12 : ℝ) ≠ 0)).mp h |>.trans (by unfold boostAxis; ring)
  have hsq :
      ∑ d : C19Neighbor, c19Weight d * (c19Coord 0 d : ℝ) ^ 2 = 12 := by
    have h := c19_directional_average 0 (fun b => if b = 0 then (1 : ℝ) else 0)
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    have hd := (div_eq_iff (by norm_num : (12 : ℝ) ≠ 0)).mp h
    simpa only [sq, mul_assoc, one_mul] using hd
  have hc := curvature_sum (macroHessian A y)
  have hC' : (∑ d : C19Neighbor, (c19Weight d : ℂ) *
        (directionalCurvature (macroHessian A y) d : ℝ)) = (12 : ℂ) * continuumLap A y := by
    exact_mod_cast hc
  have hD' : (∑ d : C19Neighbor, (c19Weight d : ℂ) * (c19Coord 0 d : ℂ)*
      (fderiv ℝ A y (offsetVector d) : ℂ)) = (12 : ℂ) * boostGradient A y := by
    exact_mod_cast hdiff
  have hS' : (∑ d : C19Neighbor, (c19Weight d : ℂ) * (c19Coord 0 d : ℂ) ^ 2) = 12 := by
    exact_mod_cast hsq
  simp_rw [boostedRay_second A hA]
  change 12 * boostedLap A freq k τ x = _
  conv_rhs =>
    enter [2, d]
    rw [show (c19Weight d : ℂ) * _ =
      unitPhase (boostAngle freq k τ x) *
        ((c19Weight d : ℂ) * (directionalCurvature (macroHessian A y) d : ℝ) +
          (2 * I * (k : ℝ)) * ((c19Weight d : ℂ) * (c19Coord 0 d : ℂ)*
            (fderiv ℝ A y (offsetVector d) : ℂ)) -
          ((k ^ 2 : ℝ) * A y) * ((c19Weight d : ℂ) * (c19Coord 0 d : ℂ) ^ 2)) by
        dsimp only [y]; push_cast; ring]
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hC', hD', hS']
  unfold boostedLap
  dsimp only [y]
  ring

end
end C19Madelung
