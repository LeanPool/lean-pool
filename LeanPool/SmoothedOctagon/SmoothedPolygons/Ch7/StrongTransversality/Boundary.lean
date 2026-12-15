/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

-- Modified by Lean Pool contributors for the Lean and Mathlib port.

module

public import LeanPool.SmoothedOctagon.SmoothedPolygons.Ch7.StrongTransversality.Costate

/-!
# Boundary conditions of the strong costate lift

The switching functions and Hamiltonian satisfy the initial and terminal
conditions of Theorem 7.5.1 for the explicit costate solution.
-/

@[expose] public section

namespace SmoothedPolygons

open Matrix

/-! ### Switching functions and the Hamiltonian in coordinates -/

lemma str_traceForm_controlP (Λ X : Mat2) (u : Fin 3 → ℝ) :
    traceForm Λ (controlP u X) =
      traceForm Λ (controlMatrix u) / traceForm (controlMatrix u) X := by
  simp only [controlP, traceForm, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

lemma str_switchingFn_eq (i j : Fin 3) (Λ X : Mat2) :
    switchingFn i j Λ X =
      traceForm Λ (controlMatrix (vertex j)) / traceForm (controlMatrix (vertex j)) X -
        traceForm Λ (controlMatrix (vertex i)) / traceForm (controlMatrix (vertex i)) X := by
  rw [switchingFn, ← str_traceForm_controlP, ← str_traceForm_controlP, traceForm, traceForm,
    traceForm, Matrix.mul_sub, Matrix.trace_sub]

lemma str_traceForm_Z_fin_two (a b c : ℝ) :
    traceForm !![a, b; c, -a] (controlMatrix (vertex 0)) = b + c / 3 ∧
      traceForm !![a, b; c, -a] (controlMatrix (vertex 1)) = 2 * a / √3 - 2 * c / 3 ∧
      traceForm !![a, b; c, -a] (controlMatrix (vertex 2)) = -(2 * a / √3) - 2 * c / 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [traceForm, controlMatrix, vertex, Matrix.trace_fin_two] <;> ring

lemma str_traceForm_Z0_fin_two (a b c : ℝ) :
    traceForm !![a, b; c, -a] (controlMatrix (vertex 0)) = b + c / 3 :=
  (str_traceForm_Z_fin_two a b c).1

lemma str_traceForm_Z1_fin_two (a b c : ℝ) :
    traceForm !![a, b; c, -a] (controlMatrix (vertex 1)) = 2 * a / √3 - 2 * c / 3 :=
  (str_traceForm_Z_fin_two a b c).2.1

lemma str_traceForm_Z2_fin_two (a b c : ℝ) :
    traceForm !![a, b; c, -a] (controlMatrix (vertex 2)) = -(2 * a / √3) - 2 * c / 3 :=
  (str_traceForm_Z_fin_two a b c).2.2

/-- `⟨Z_{eᵢ}, X(t)⟩` along the `e₃`-trajectory, `W = exp(√3 y₀ t)`. -/
lemma str_traceForm_segX (y0 t : ℝ) (hy0 : 0 < y0) :
    traceForm (controlMatrix (vertex 0)) (segX y0 t) =
        (1 - (Real.exp (√3 * y0 * t) - 1) ^ 2 - 3 * y0 ^ 2 * Real.exp (√3 * y0 * t) ^ 2) /
          (3 * y0 * Real.exp (√3 * y0 * t)) ∧
      traceForm (controlMatrix (vertex 1)) (segX y0 t) =
        2 * (Real.exp (√3 * y0 * t) - 2) / (3 * y0 * Real.exp (√3 * y0 * t)) ∧
      traceForm (controlMatrix (vertex 2)) (segX y0 t) = -2 / (3 * y0) := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have hW := Real.exp_pos (√3 * y0 * t)
  rw [segX_eq y0 t hy0, str_traceForm_Z1_Φ, str_traceForm_Z2_Φ, str_traceForm_Z3_Φ]
  generalize Real.exp (√3 * y0 * t) = W at hW ⊢
  refine ⟨?_, ?_, ?_⟩ <;> field_simp
  · ring_nf
    simp only [str_sqrt3_sq]
    ring
  · ring
  · ring

/-- `⟨X, Z_{e₃}⟩ ≠ 0` along the trajectory. -/
lemma str_traceForm_segX_Z3 (y0 t : ℝ) (hy0 : 0 < y0) :
    traceForm (segX y0 t) (controlMatrix (vertex 2)) = -2 / (3 * y0) := by
  rw [traceForm, Matrix.trace_mul_comm, ← traceForm, (str_traceForm_segX y0 t hy0).2.2]

/-! ### The conditions of Theorem 7.5.1 at `t = 0` and `t = t_sw` -/

lemma str_segX_zero (y0 : ℝ) (hy0 : 0 < y0) : segX y0 0 = Φ 0 y0 :=
  (seg_solution y0 0 hy0).2.2.2.1

lemma str_segG_zero (y0 : ℝ) (hy0 : 0 < y0) : segG y0 0 = 1 :=
  (seg_solution y0 0 hy0).2.2.1

/-- `Λ_R(0) ⊥ X(0)` for `Λ_R(0) = l_R [[0, y₀²], [1, 0]]`. -/
lemma str_perp_zero (y0 lR : ℝ) :
    traceForm (lR • !![0, y0 ^ 2; 1, 0]) (Φ 0 y0) = 0 := by
  simp [traceForm, Φ, Matrix.trace_fin_two]
  field_simp
  ring

/-- `χ₂₃(0) = 0` for `Λ_R(0) = l_R [[0, y₀²], [1, 0]]`. -/
lemma str_chi23_zero (y0 lR : ℝ) :
    switchingFn 1 2 (lR • !![0, y0 ^ 2; 1, 0]) (Φ 0 y0) = 0 := by
  rw [str_switchingFn_eq, str_traceForm_Z3_Φ, str_traceForm_Z2_Φ]
  simp [traceForm, controlMatrix, vertex, Matrix.trace_fin_two]

/-- `H(0)` for `Λ₁(0) = l₁Λ₁₀`, `Λ_R(0) = l_R [[0, y₀²], [1, 0]]` (proof of Theorem 7.5.1): a linear
form in `(λ₁, λ_R, λ_cost)`. -/
lemma str_hamiltonian_zero (y0 l1 lR lam : ℝ) (hy0 : 0 < y0) :
    hamiltonian lam (l1 • Λ₁₀ y0) (lR • !![0, y0 ^ 2; 1, 0]) (Φ 0 y0) (vertex 2) =
      ((3 * y0 ^ 4 + 6 * y0 ^ 2 - 1) * (√3 * l1) - (6 * y0 ^ 4 + 2 * y0 ^ 2) * lR +
        (9 * y0 ^ 4 + 12 * y0 ^ 2 + 3) * lam) / (2 * y0 * (3 * y0 ^ 2 + 1)) := by
  have h3 : (0 : ℝ) < √3 := by positivity
  simp [hamiltonian, traceForm, Λ₁₀, J, Φ, controlMatrix, vertex, Matrix.trace_fin_two]
  field_simp
  ring

/-- `⟨Z_{e₁}, X(t_sw)⟩ = -2/(3y₀)`. -/
lemma str_traceForm_Z1_switchTime (y0 : ℝ) (hy0 : 0 < y0) :
    traceForm (controlMatrix (vertex 0)) (segX y0 (switchTime y0)) = -2 / (3 * y0) := by
  rw [(str_traceForm_segX y0 _ hy0).1, str_exp_switchTime hy0]
  field_simp
  ring

/-- `χ₃₁(t_sw)` along `costateΛR` (proof of Theorem 7.5.1): a linear form in
`(λ₁, λ_R, λ_cost)`, `ℓ = ln(4/(3y₀² + 1))`. -/
lemma str_chi31_switchTime (y0 l1 lR lam : ℝ) (hy0 : 0 < y0) :
    switchingFn 2 0 (costateΛR y0 l1 lR lam (switchTime y0)) (segX y0 (switchTime y0)) =
      ((3 * ellSw y0 * y0 ^ 4 + 6 * ellSw y0 * y0 ^ 2 - ellSw y0 + 6 * y0 ^ 4 - 6 * y0 ^ 2) *
          (√3 * l1) - (6 * ellSw y0 * y0 ^ 4 + 2 * ellSw y0 * y0 ^ 2 + 12 * y0 ^ 4) * lR +
        (9 * ellSw y0 * y0 ^ 4 + 24 * ellSw y0 * y0 ^ 2 + 7 * ellSw y0 + 18 * y0 ^ 4 -
          6 * y0 ^ 2 - 12) * lam) / (y0 * (3 * y0 ^ 2 + 1)) := by
  have h3 : (0 : ℝ) < √3 := by positivity
  rw [str_switchingFn_eq, str_traceForm_Z1_switchTime y0 hy0, (str_traceForm_segX y0 _ hy0).2.2,
    costateΛR, (str_traceForm_Z_fin_two _ _ _).1, (str_traceForm_Z_fin_two _ _ _).2.2]
  simp only [costateΛR₀₀, costateΛR₀₁, costateΛR₁₀, str_exp_switchTime hy0]
  rw [show switchTime y0 = ellSw y0 / (√3 * y0) from rfl]
  generalize ellSw y0 = ℓ
  field_simp
  ring_nf
  simp only [str_sqrt3_sq, str_sqrt3_pow3]
  ring_nf

/-- The strong transversality condition for `Λ_R` holds for the values `λ₁`, `λ_R` (the
"remarkable" calculation of the proof of Theorem 7.5.1). -/
lemma str_costateΛR_switchTime (y0 : ℝ) (hy0 : 0 < y0) :
    costateΛR y0 (strongL₁ y0) (strongLR y0) (-1) (switchTime y0) =
      R⁻¹ * costateΛR y0 (strongL₁ y0) (strongLR y0) (-1) 0 * R := by
  have h3 : (0 : ℝ) < √3 := by positivity
  rw [(costateΛR_solution y0 _ _ _ hy0 0).2, str_R_inv]
  simp only [costateΛR, costateΛR₀₀, costateΛR₀₁, costateΛR₁₀, str_exp_switchTime hy0]
  rw [show switchTime y0 = ellSw y0 / (√3 * y0) from rfl]
  simp only [strongL₁, strongLR]
  generalize ellSw y0 = ℓ
  ext i j
  fin_cases i <;> fin_cases j <;> simp [R] <;> field_simp <;> ring_nf <;>
    simp only [str_sqrt3_sq, str_sqrt3_pow4] <;> ring_nf

/-- `Λ₁₀ = h - (tr h/2) I₂` with `h = g(t_sw)R⁻¹` (proof of Theorem 7.5.1). -/
lemma str_Λ₁₀_eq (y0 : ℝ) (hy0 : 1 / √3 < y0) :
    Λ₁₀ y0 = segG y0 (switchTime y0) * R⁻¹ -
      ((segG y0 (switchTime y0) * R⁻¹).trace / 2) • (1 : Mat2) := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have hy0' : 0 < y0 := lt_trans (by positivity) hy0
  rw [trace_segG_switchTime y0 hy0, segG_eq _ _ hy0', str_exp_switchTime hy0', str_R_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Λ₁₀] <;> field_simp <;> ring_nf <;>
    simp only [str_sqrt3_sq] <;> ring_nf

lemma str_R_inv_mul_R : R⁻¹ * R = 1 :=
  Matrix.nonsing_inv_mul R (by rw [str_det_R]; exact isUnit_one)

/-- If `C` commutes with `h = gR⁻¹`, then `g⁻¹Cg = R⁻¹CR` (proof of Theorem 7.5.1). -/
lemma str_conj_eq_of_commute (g C : Mat2) (hg : IsUnit g.det) (hC : C * (g * R⁻¹) = g * R⁻¹ * C) :
    g⁻¹ * C * g = R⁻¹ * C * R := by
  calc g⁻¹ * C * g = g⁻¹ * C * (g * (R⁻¹ * R)) := by rw [str_R_inv_mul_R, mul_one]
    _ = g⁻¹ * (C * (g * R⁻¹)) * R := by simp only [mul_assoc]
    _ = g⁻¹ * (g * R⁻¹ * C) * R := by rw [hC]
    _ = (g⁻¹ * g) * R⁻¹ * C * R := by simp only [mul_assoc]
    _ = R⁻¹ * C * R := by rw [Matrix.nonsing_inv_mul g hg, one_mul]

/-- Conversely, `g⁻¹Ag = R⁻¹AR` means that `A` centralizes `h = gR⁻¹` (proof of Theorem 7.5.1). -/
lemma str_commute_of_conj_eq (g A : Mat2) (hg : IsUnit g.det) (h : g⁻¹ * A * g = R⁻¹ * A * R) :
    A * (g * R⁻¹) = g * R⁻¹ * A := by
  have hR : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R (by rw [str_det_R]; exact isUnit_one)
  calc A * (g * R⁻¹) = g * (g⁻¹ * A * g) * R⁻¹ := by
        simp only [← mul_assoc, Matrix.mul_nonsing_inv g hg, one_mul]
    _ = g * (R⁻¹ * A * R) * R⁻¹ := by rw [h]
    _ = g * R⁻¹ * A * (R * R⁻¹) := by simp only [mul_assoc]
    _ = g * R⁻¹ * A := by rw [hR, mul_one]

/-- `Λ₁(t) = g(t)⁻¹ C g(t)` solves the Lax equation `Λ₁' = [Λ₁, X]` (Corollary 6.5.3). -/
lemma str_conj_hasDerivAt (y0 : ℝ) (hy0 : 0 < y0) (C : Mat2) (t : ℝ) :
    HasDerivAtEntrywise (fun s ↦ (segG y0 s)⁻¹ * C * segG y0 s)
      ((segG y0 t)⁻¹ * C * segG y0 t * segX y0 t - segX y0 t * ((segG y0 t)⁻¹ * C * segG y0 t))
      t := by
  have hg := (seg_solution y0 t hy0).1
  have hdet : IsUnit (segG y0 t).det := by
    rw [(seg_solution y0 t hy0).2.2.2.2 t]; exact isUnit_one
  refine ((hg.inv hdet).mul_const C |>.mul hg).congr_deriv ?_
  have h1 : (segG y0 t)⁻¹ * (segG y0 t * segX y0 t) = segX y0 t := by
    rw [← mul_assoc, Matrix.nonsing_inv_mul _ hdet, one_mul]
  rw [h1]
  simp only [neg_mul, mul_assoc]
  abel

/-- `t_sw > 0`. -/
lemma str_switchTime_pos (y0 : ℝ) (hy0 : 1 / √3 < y0) (hy1 : y0 < 1) : 0 < switchTime y0 := by
  have hy0' : 0 < y0 := lt_trans (by positivity) hy0
  rw [switchTime]
  refine div_pos (Real.log_pos ?_) (by positivity)
  rw [one_lt_div (by positivity)]
  nlinarith

/-- `Λ_R ⊥ X` along `costateΛR` (for all parameters). -/
lemma str_perp_costateΛR (y0 l1 lR lam t : ℝ) (hy0 : 0 < y0) :
    traceForm (costateΛR y0 l1 lR lam t) (segX y0 t) = 0 := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have hW := Real.exp_pos (√3 * y0 * t)
  rw [segX_eq y0 t hy0, costateΛR]
  simp only [traceForm, Φ, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, costateΛR₀₀, costateΛR₀₁, costateΛR₁₀]
  generalize Real.exp (√3 * y0 * t) = W at hW ⊢
  field_simp
  ring_nf
  simp only [str_sqrt3_sq, str_sqrt3_pow3]
  ring_nf

/-- The Hamiltonian along `costateΛR` is constant, equal to its value `H(0)` at `t = 0`. -/
lemma str_hamiltonian_costateΛR (y0 l1 lR lam t : ℝ) (hy0 : 0 < y0) :
    hamiltonian lam ((segG y0 t)⁻¹ * (l1 • Λ₁₀ y0) * segG y0 t) (costateΛR y0 l1 lR lam t)
        (segX y0 t) (vertex 2) =
      ((3 * y0 ^ 4 + 6 * y0 ^ 2 - 1) * (√3 * l1) - (6 * y0 ^ 4 + 2 * y0 ^ 2) * lR +
        (9 * y0 ^ 4 + 12 * y0 ^ 2 + 3) * lam) / (2 * y0 * (3 * y0 ^ 2 + 1)) := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have hW := Real.exp_pos (√3 * y0 * t)
  rw [str_Λ₁_eq y0 l1 t hy0, hamiltonian, str_traceForm_segX_Z3 y0 t hy0, costateΛR,
    str_traceForm_Z2_fin_two, segX_eq y0 t hy0]
  simp only [strΛ₁W, traceForm, Φ, J, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    costateΛR₀₀, costateΛR₁₀]
  generalize Real.exp (√3 * y0 * t) = W at hW ⊢
  field_simp
  ring_nf
  simp only [str_sqrt3_sq, str_sqrt3_pow3]
  ring_nf

/-- The explicit lift satisfies the conditions of Theorem 7.5.1 with `λ_cost = -1`. -/
theorem strongLift_isStrongLift (y0 : ℝ) (hy0 : 1 / √3 < y0) :
    IsStrongLift y0 (strongΛ₁ y0) (strongΛR y0) (-1) := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have hy0' : 0 < y0 := lt_trans (by positivity) hy0
  have hΛR0 : strongΛR y0 0 = strongLR y0 • !![0, y0 ^ 2; 1, 0] :=
    (costateΛR_solution y0 _ _ _ hy0' 0).2
  have hΛ10 : strongΛ₁ y0 0 = strongL₁ y0 • Λ₁₀ y0 := by
    rw [strongΛ₁, str_segG_zero y0 hy0', inv_one, one_mul, mul_one]
  refine ⟨fun t _ ↦ ⟨?_, ?_⟩, fun t _ ↦ ?_, fun t _ ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [strongΛ₁, str_Λ₁_eq y0 _ t hy0']
    simp [strΛ₁W, Matrix.trace_fin_two]
  · simp [strongΛR, costateΛR, Matrix.trace_fin_two]
  · exact (str_conj_hasDerivAt y0 hy0' _ t).hasDerivWithinAtEntrywise
  · exact (costateΛR_solution y0 _ _ _ hy0' t).1.hasDerivWithinAtEntrywise
  · rw [hΛR0, str_segX_zero y0 hy0']
    exact str_perp_zero y0 _
  · rw [hΛR0, str_segX_zero y0 hy0']
    exact str_chi23_zero y0 _
  · rw [hΛR0, hΛ10, str_segX_zero y0 hy0', str_hamiltonian_zero y0 _ _ _ hy0', div_eq_zero_iff]
    left
    simp only [strongL₁, strongLR]
    field_simp
    ring_nf
  · rw [strongΛR, str_chi31_switchTime y0 _ _ _ hy0', div_eq_zero_iff]
    left
    simp only [strongL₁, strongLR]
    generalize ellSw y0 = ℓ
    field_simp
    ring_nf
  · exact str_costateΛR_switchTime y0 hy0'
  · rw [hΛ10, strongΛ₁]
    refine str_conj_eq_of_commute _ _ ?_ ?_
    · rw [(seg_solution y0 0 hy0').2.2.2.2 (switchTime y0)]; exact isUnit_one
    · rw [str_Λ₁₀_eq y0 hy0]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, one_mul,
        mul_one]

end SmoothedPolygons
