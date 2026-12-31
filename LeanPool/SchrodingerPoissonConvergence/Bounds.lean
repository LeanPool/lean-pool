/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.Centered
public import LeanPool.SchrodingerPoissonConvergence.Spatial

/-! # Quantitative residual bounds for the coupled limit -/

@[expose] public section

namespace C19SchrodingerPoisson

open LeanDirac C19Core.CoarseGraining Complex
noncomputable section

variable {Site : Type}

/-- The continuum matter equation in action units after multiplication by
the temporal carrier coefficient. -/
def matterEquation (A B lap : ℂ) (V : ℝ) : Prop :=
  -38 * I * B - 12 * lap + 38 * V * A = 0

/-- This source is the very same matter amplitude that the other row evolves. -/
def regulatorEquation (A lap : ℂ) : Prop :=
  19 * (normSq A : ℂ) - 12 * lap = 0

theorem matter_equation_iff (A B lap : ℂ) (V : ℝ) :
    matterEquation A B lap V ↔
      I * B = -(6 / 19 : ℂ) * lap + (V : ℂ) * A := by
  unfold matterEquation
  constructor
  · intro h
    linear_combination -(1 / 38 : ℂ) * h
  · intro h
    linear_combination (-38 : ℂ) * h

theorem regulator_equation_iff (A lap : ℂ) :
    regulatorEquation A lap ↔ lap = (19 / 12 : ℂ) * normSq A := by
  unfold regulatorEquation
  constructor
  · intro h
    linear_combination -(1 / 12 : ℂ) * h
  · intro h
    linear_combination (-12 : ℂ) * h

theorem norm_psi_defect (g : C19Lattice Site) {h e mu : ℝ} {z : ℂ}
    (he : 0 ≤ e) (phase : Carrier h z mu)
    (prev A next : Profile Site) (V : Site → ℝ) (i : Site)
    (B Em Ep K P lap : ℂ)
    (hprev : prev i = A i - (h : ℂ) * e * B + ((h : ℂ) * e) ^ 2 * Em)
    (hnext : next i = A i + (h : ℂ) * e * B + ((h : ℂ) * e) ^ 2 * Ep)
    (hK : stencil g A i = (e : ℂ) * K)
    (hP : stencil g (fun j => V j * A j) i = (e : ℂ) * P)
    (target : matterEquation (A i) B lap (V i)) :
    ‖psiDefect g h e z prev A next V i‖ ≤ h ^ 2 * e ^ 2 *
      (2 * |mu - 19| * ‖B‖ + ‖K - 12 * lap‖ +
        e * (‖Ep‖ + ‖Em‖ + ‖psiTail e (V i) (A i) K P‖)) := by
  have leading : -2 * I * (mu : ℂ) * B - K + 38 * V i * A i =
      2 * I * (19 - (mu : ℂ)) * B - (K - 12 * lap) := by
    unfold matterEquation at target
    linear_combination target
  have hphase : ‖2 * I * (19 - (mu : ℂ)) * B‖ = 2 * |mu - 19| * ‖B‖ := by
    have hc : (19 - (mu : ℂ)) = ((19 - mu : ℝ) : ℂ) := by push_cast; ring
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, hc,
      Complex.norm_real, Real.norm_eq_abs, abs_sub_comm (19 : ℝ) mu]
    norm_num
  have h1 := norm_sub_le (2 * I * (19 - (mu : ℂ)) * B) (K - 12 * lap)
  rw [hphase] at h1
  have h2 : ‖z * Ep + star z * Em - psiTail e (V i) (A i) K P‖ ≤
      ‖Ep‖ + ‖Em‖ + ‖psiTail e (V i) (A i) K P‖ := by
    calc
      _ ≤ ‖z * Ep + star z * Em‖ + ‖psiTail e (V i) (A i) K P‖ := norm_sub_le _ _
      _ ≤ _ := by
        have hx := norm_add_le (z * Ep) (star z * Em)
        simpa [norm_mul, norm_star, phase.unit] using
          add_le_add_right hx ‖psiTail e (V i) (A i) K P‖
  rw [psi_defect_eq g h e mu z phase prev A next V i B Em Ep K P hprev hnext hK hP,
    leading, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg he]
  exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 he)

theorem norm_chi_defect (g : C19Lattice Site) {h e : ℝ} (he : 0 ≤ e)
    (A : Profile Site) (oldV V newV : Site → ℝ) (i : Site) (C K P U lap : ℂ)
    (ht : (newV i : ℂ) - 2 * V i + oldV i = ((h : ℂ) * e) ^ 2 * C)
    (hK : stencil g A i = (e : ℂ) * K)
    (hP : stencil g (fun j => V j * A j) i = (e : ℂ) * P)
    (hU : stencil g (fun j => (V j : ℂ)) i = (e : ℂ) * U)
    (target : regulatorEquation (A i) lap) :
    ‖chiDefect g h e A oldV V newV i‖ ≤ h ^ 2 * e ^ 2 *
      (‖U - 12 * lap‖ + e * (‖C‖ + ‖chiTail e (V i) (A i) K P‖)) := by
  have leading : 19 * (normSq (A i) : ℂ) - U = -(U - 12 * lap) := by
    unfold regulatorEquation at target
    linear_combination target
  rw [chi_defect_eq g h e A oldV V newV i C K P U ht hK hP hU, leading,
    norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ‖ - (U - 12 * lap)‖ + ‖(e : ℂ) * (C - chiTail e (V i) (A i) K P)‖ :=
      norm_add_le _ _
    _ ≤ _ := by
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg he]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (norm_sub_le C (chiTail e (V i) (A i) K P)) he)

end
end C19SchrodingerPoisson
