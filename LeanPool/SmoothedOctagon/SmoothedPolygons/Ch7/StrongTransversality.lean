/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

-- Modified by Lean Pool contributors for the Lean and Mathlib port.

module

public import LeanPool.SmoothedOctagon.SmoothedPolygons.Ch7.StrongTransversality.Boundary

/-!
# Uniqueness of the strong lift

Every strong lift on the first switching interval is a scalar multiple of
the explicit lift. The remaining identities give the switching functions
and initial costate conditions of Theorem 7.5.1.
-/

@[expose] public section

namespace SmoothedPolygons

open Matrix

/-! ### Uniqueness of the strong lift -/

/-- `costateΛR` is linear in `(λ₁, λ_R, λ_cost)`. -/
lemma str_costateΛR_smul (c y0 l1 lR lam t : ℝ) :
    costateΛR y0 (c * l1) (c * lR) (c * lam) t = c • costateΛR y0 l1 lR lam t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [costateΛR, costateΛR₀₀, costateΛR₀₁, costateΛR₁₀] <;> ring

/-- The centralizer in `𝔰𝔩₂(ℝ)` of `B = [[0, β], [γ, 0]]` with `β ≠ 0` is `ℝB`.

The proof of Theorem 7.5.1: `h = g(t_sw)R⁻¹` is regular (`tr h ∈ (1, 2)`), and its centralizer in
`𝔰𝔩₂(ℝ)` is `ℝΛ₁₀` with `Λ₁₀ = h - (tr h/2) I₂` (`str_Λ₁₀_eq`), since a matrix commutes with `h`
iff it commutes with `Λ₁₀ ≠ 0`, whose centralizer is `ℝΛ₁₀` (`orb_centralizer`). -/
lemma str_centralizer (A B : Mat2) (hA : A.trace = 0) (hB0 : B 0 0 = 0) (hB1 : B 1 1 = 0)
    (hB : B 0 1 ≠ 0) (hc : A * B = B * A) : A = (A 0 1 / B 0 1) • B := by
  have hBtr : B.trace = 0 := by rw [Matrix.trace_fin_two, hB0, hB1, add_zero]
  have hBne : B ≠ 0 := fun h ↦ hB (by rw [h]; rfl)
  obtain ⟨k, hk⟩ := orb_centralizer B A hBtr hBne hA (sub_eq_zero.2 hc)
  have hk' : k = A 0 1 / B 0 1 := by
    rw [hk, Matrix.smul_apply, smul_eq_mul, mul_div_assoc, div_self hB, mul_one]
  rw [← hk']
  exact hk

/-- The two initial conditions `Λ_R(0) ⊥ X(0)` and `χ₂₃(0) = 0` force
`Λ_R(0) = λ_R [[0, y₀²], [1, 0]]` (proof of Theorem 7.5.1). -/
lemma str_ΛR0_eq (y0 : ℝ) (hy0 : 0 < y0) (Λ : Mat2) (htr : Λ.trace = 0)
    (hperp : traceForm Λ (Φ 0 y0) = 0) (hchi : switchingFn 1 2 Λ (Φ 0 y0) = 0) :
    Λ = Λ 1 0 • !![0, y0 ^ 2; 1, 0] := by
  have h3 : (0 : ℝ) < √3 := by positivity
  rw [str_switchingFn_eq, str_traceForm_Z3_Φ, str_traceForm_Z2_Φ] at hchi
  simp [traceForm, controlMatrix, vertex, Φ, Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two] at hperp hchi
  rw [Matrix.trace_fin_two] at htr
  field_simp at hperp hchi
  have h11 : Λ 1 1 = -Λ 0 0 := by linarith
  rw [h11] at hchi
  have ha : Λ 0 0 = 0 := by nlinarith
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ha, h11]
  nlinarith

/-- `|D k l| ≤ ∑ |D i j|`. -/
private lemma str_abs_le_sum (D : Mat2) (k l : Fin 2) : |D k l| ≤ ∑ i, ∑ j, |D i j| := by
  have h1 : |D k l| ≤ ∑ j, |D k j| :=
    Finset.single_le_sum (f := fun j ↦ |D k j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ l)
  have h2 : ∑ j, |D k j| ≤ ∑ i, ∑ j, |D i j| :=
    Finset.single_le_sum (f := fun i ↦ ∑ j, |D i j|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
  linarith

/-- Entrywise bound for the linear part `D ↦ [M, D] - ⟨D, M⟩B` of the costate equation. -/
lemma str_lin_bound (M B D : Mat2) {m C : ℝ} (hm : ∀ k l, |M k l| ≤ m)
    (hC : ∀ k l, |B k l| ≤ C) (i j : Fin 2) :
    |((M * D - D * M) - traceForm D M • B) i j| ≤
      (4 * m + 4 * m * C) * ∑ k, ∑ l, |D k l| := by
  set S := ∑ k, ∑ l, |D k l|
  have hD := str_abs_le_sum D
  have hm0 : 0 ≤ m := le_trans (abs_nonneg _) (hm 0 0)
  have hS0 : 0 ≤ S := le_trans (abs_nonneg _) (hD 0 0)
  have hp : ∀ a b c d : Fin 2, |M a b * D c d| ≤ m * S := fun a b c d ↦ by
    rw [abs_mul]; exact mul_le_mul (hm _ _) (hD _ _) (abs_nonneg _) hm0
  have hq : ∀ a b c d : Fin 2, |D a b * M c d| ≤ m * S := fun a b c d ↦ by
    rw [abs_mul, mul_comm]; exact mul_le_mul (hm _ _) (hD _ _) (abs_nonneg _) hm0
  have htr : |traceForm D M| ≤ 4 * (m * S) := by
    simp only [traceForm, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    have := hq 0 0 0 0; have := hq 0 1 1 0; have := hq 1 0 0 1; have := hq 1 1 1 1
    rw [abs_le] at *
    constructor <;> linarith
  have hB : |traceForm D M * B i j| ≤ 4 * (m * S) * C := by
    rw [abs_mul]; exact mul_le_mul htr (hC i j) (abs_nonneg _) (by positivity)
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have := hp i 0 0 j; have := hp i 1 1 j; have := hq i 0 0 j; have := hq i 1 1 j
  rw [abs_le] at *
  constructor <;> nlinarith

/-- The difference of two values of the right-hand side of `eqn:lamR` is linear in `Λ_R`. -/
lemma str_costateRHS_sub (lam : ℝ) (Λ₁ P Q X : Mat2) (u : Fin 3 → ℝ) :
    costateRHS lam Λ₁ P X u - costateRHS lam Λ₁ Q X u =
      (controlP u X * (P - Q) - (P - Q) * controlP u X) -
        traceForm (P - Q) (controlP u X) • (controlP u X * X - X * controlP u X) := by
  simp only [costateRHS, traceForm, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, sub_smul]
  abel

/-- Uniqueness for the costate equation of `Λ_R` along the `e₃`-trajectory, with
`Λ₁(t) = g(t)⁻¹ (l₁Λ₁₀) g(t)` and `Λ_R(0) = l_R [[0, y₀²], [1, 0]]` (Gronwall). -/
lemma str_costateΛR_unique (y0 l1 lR lam : ℝ) (hy0 : 0 < y0) (T : ℝ) (ΛR : ℝ → Mat2)
    (hΛ : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAtEntrywise ΛR
      (costateRHS lam ((segG y0 t)⁻¹ * (l1 • Λ₁₀ y0) * segG y0 t) (ΛR t) (segX y0 t) (vertex 2))
      (Set.Icc 0 T) t)
    (h0 : ΛR 0 = lR • !![0, y0 ^ 2; 1, 0]) :
    ∀ t ∈ Set.Icc 0 T, ΛR t = costateΛR y0 l1 lR lam t := by
  set M : Mat2 := !![√3 * y0 / 2, y0; 0, -(√3 * y0 / 2)]
  have hM : ∀ t, controlP (vertex 2) (segX y0 t) = M := fun t ↦ str_controlP_segX y0 t hy0
  have hm : ∀ k l, |M k l| ≤ √3 * y0 + y0 := by
    have h3 : (0 : ℝ) < √3 := by positivity
    intro k l
    fin_cases k <;> fin_cases l <;>
      simp [M, abs_of_pos hy0, abs_of_pos (show (0 : ℝ) < √3 * y0 / 2 by positivity)] <;>
      nlinarith [mul_pos h3 hy0]
  have hXc : Continuous (segX y0) :=
    continuous_iff_continuousAt.2 fun t ↦ (seg_solution y0 t hy0).2.1.continuousAt
  have hBc : Continuous fun t ↦ M * segX y0 t - segX y0 t * M :=
    (continuous_const.matrix_mul hXc).sub (hXc.matrix_mul continuous_const)
  have hgc : Continuous fun t ↦ ∑ k, ∑ l, |(M * segX y0 t - segX y0 t * M) k l| :=
    continuous_finsetSum _ fun k _ ↦ continuous_finsetSum _ fun l _ ↦
      (hBc.matrix_elem k l).abs
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hgc.continuousOn
  have hC' : ∀ t ∈ Set.Icc 0 T, ∀ k l, |(M * segX y0 t - segX y0 t * M) k l| ≤ max C 0 :=
    fun t ht k l ↦ (str_abs_le_sum _ k l).trans <| (le_abs_self _).trans <|
      (Real.norm_eq_abs _ ▸ hC t ht).trans (le_max_left _ _)
  intro t ht
  refine Matrix.ODE_solution_unique_of_bound_Icc
    (G := fun s P ↦ costateRHS lam ((segG y0 s)⁻¹ * (l1 • Λ₁₀ y0) * segG y0 s) P (segX y0 s)
      (vertex 2))
    (K := 4 * (√3 * y0 + y0) + 4 * (√3 * y0 + y0) * max C 0) ?_
    (fun s hs ↦ (hΛ s hs).continuousWithinAt) (fun s hs ↦ hΛ s (Set.Ico_subset_Icc_self hs))
    (fun s _ ↦ (costateΛR_solution y0 l1 lR lam hy0 s).1.continuousAt.continuousWithinAt)
    (fun s _ ↦ (costateΛR_solution y0 l1 lR lam hy0 s).1.hasDerivWithinAtEntrywise)
    (h0.trans (costateΛR_solution y0 l1 lR lam hy0 0).2.symm) ht
  intro s hs P Q i j
  rw [← Matrix.sub_apply, str_costateRHS_sub, hM]
  simpa only [Matrix.sub_apply] using
    str_lin_bound M _ (P - Q) hm (hC' s (Set.Ico_subset_Icc_self hs)) i j

/-- Every lift satisfying the conditions of Theorem 7.5.1 is `-λ_cost` times the explicit one. -/
theorem strongLift_unique (y0 : ℝ) (hy0 : 1 / √3 < y0) (hy1 : y0 < 1) (Λ₁ ΛR : ℝ → Mat2)
    (lam : ℝ) (h : IsStrongLift y0 Λ₁ ΛR lam) :
    ∀ t ∈ Set.Icc 0 (switchTime y0),
      Λ₁ t = (-lam) • strongΛ₁ y0 t ∧ ΛR t = (-lam) • strongΛR y0 t := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have hy0' : 0 < y0 := lt_trans (by positivity) hy0
  obtain ⟨htr, hΛ₁', hΛR', hperp, hchi23, hH, hchi31, -, htrans1⟩ := h
  have hT := str_switchTime_pos y0 hy0 hy1
  have h0 : (0 : ℝ) ∈ Set.Icc 0 (switchTime y0) := ⟨le_rfl, hT.le⟩
  have hTm : switchTime y0 ∈ Set.Icc 0 (switchTime y0) := ⟨hT.le, le_rfl⟩
  have hdet : ∀ s, IsUnit (segG y0 s).det := fun s ↦ by
    rw [(seg_solution y0 0 hy0').2.2.2.2 s]; exact isUnit_one
  -- `Λ₁(t) = g(t)⁻¹ Λ₁(0) g(t)` (Corollary 6.5.3)
  have hconj := corollary6_5_3 (switchTime y0) (segG y0) (segX y0) Λ₁
    (fun t _ ↦ (seg_solution y0 t hy0').1.hasDerivWithinAtEntrywise) (str_segG_zero y0 hy0')
    (fun t _ ↦ (seg_solution y0 0 hy0').2.2.2.2 t) hΛ₁'
  -- `Λ₁(0)` centralizes `h = g(t_sw)R⁻¹`, hence `Λ₁₀ = h - (tr h/2) I₂`
  have hcomm := str_commute_of_conj_eq (segG y0 (switchTime y0)) (Λ₁ 0) (hdet _)
    ((hconj _ hTm).1.symm.trans htrans1)
  have hcomm' : Λ₁ 0 * Λ₁₀ y0 = Λ₁₀ y0 * Λ₁ 0 := by
    rw [str_Λ₁₀_eq y0 hy0]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul,
      hcomm]
  -- the centralizer of `h` in `𝔰𝔩₂(ℝ)` is `ℝΛ₁₀`
  obtain ⟨l1, hΛ10⟩ : ∃ l1, Λ₁ 0 = l1 • Λ₁₀ y0 :=
    ⟨_, str_centralizer (Λ₁ 0) (Λ₁₀ y0) (htr 0 h0).1 (by simp [Λ₁₀]) (by simp [Λ₁₀])
      (by
        rw [show Λ₁₀ y0 0 1 = (2 * y0 ^ 2 * (1 + 3 * y0 ^ 2))⁻¹ * (4 * √3 * y0 ^ 4) by
          simp [Λ₁₀]]
        positivity) hcomm'⟩
  -- `Λ_R(0) = λ_R [[0, y₀²], [1, 0]]`
  rw [str_segX_zero y0 hy0'] at hperp hchi23 hH
  obtain ⟨lR, hΛR0⟩ : ∃ lR, ΛR 0 = lR • !![0, y0 ^ 2; 1, 0] :=
    ⟨_, str_ΛR0_eq y0 hy0' (ΛR 0) (htr 0 h0).2 hperp hchi23⟩
  -- `Λ₁ = g⁻¹ (λ₁Λ₁₀) g` and `Λ_R = costateΛR y0 λ₁ λ_R λ_cost` on `[0, t_sw]`
  have hΛ₁t : ∀ t ∈ Set.Icc 0 (switchTime y0),
      Λ₁ t = (segG y0 t)⁻¹ * (l1 • Λ₁₀ y0) * segG y0 t := fun t ht ↦ by
    rw [(hconj t ht).1, hΛ10]
  have hΛRt := str_costateΛR_unique y0 l1 lR lam hy0' (switchTime y0) ΛR
    (fun t ht ↦ by rw [← hΛ₁t t ht]; exact hΛR' t ht) hΛR0
  -- the two homogeneous linear relations `H = 0`, `χ₃₁(t_sw) = 0`
  rw [hΛ10, hΛR0, str_hamiltonian_zero y0 _ _ _ hy0', div_eq_zero_iff] at hH
  rw [hΛRt _ hTm, str_chi31_switchTime y0 _ _ _ hy0', div_eq_zero_iff] at hchi31
  have eH := hH.resolve_right (by positivity)
  have eC := hchi31.resolve_right (by positivity)
  have e1 : 12 * y0 ^ 4 * (√3 * l1) =
      (3 * y0 ^ 2 + 1) * ((3 * y0 ^ 2 + 1) * ellSw y0 - 6 * y0 ^ 2 - 3) * lam := by
    have : -8 * y0 ^ 2 * (12 * y0 ^ 4 * (√3 * l1)) = -8 * y0 ^ 2 *
        ((3 * y0 ^ 2 + 1) * ((3 * y0 ^ 2 + 1) * ellSw y0 - 6 * y0 ^ 2 - 3) * lam) := by
      linear_combination (-(6 * ellSw y0 * y0 ^ 4 + 2 * ellSw y0 * y0 ^ 2 + 12 * y0 ^ 4)) * eH -
        (-(6 * y0 ^ 4 + 2 * y0 ^ 2)) * eC
    exact mul_left_cancel₀ (by positivity) this
  have e2 : 24 * y0 ^ 6 * lR = (9 * ellSw y0 * y0 ^ 6 + 21 * ellSw y0 * y0 ^ 4 +
      3 * ellSw y0 * y0 ^ 2 - ellSw y0 + 18 * y0 ^ 6 - 9 * y0 ^ 4 - 12 * y0 ^ 2 + 3) * lam := by
    have : -4 * (24 * y0 ^ 6 * lR) = -4 * ((9 * ellSw y0 * y0 ^ 6 + 21 * ellSw y0 * y0 ^ 4 +
        3 * ellSw y0 * y0 ^ 2 - ellSw y0 + 18 * y0 ^ 6 - 9 * y0 ^ 4 - 12 * y0 ^ 2 + 3) * lam) := by
      linear_combination (3 * y0 ^ 4 + 6 * y0 ^ 2 - 1) * eC -
        (3 * ellSw y0 * y0 ^ 4 + 6 * ellSw y0 * y0 ^ 2 - ellSw y0 + 6 * y0 ^ 4 - 6 * y0 ^ 2) * eH
    exact mul_left_cancel₀ (by norm_num) this
  -- hence `λ₁ = -λ_cost λ₁*`, `λ_R = -λ_cost λ_R*`
  have hl1 : l1 = -lam * strongL₁ y0 := by
    rw [strongL₁]
    field_simp
    linear_combination e1
  have hlR : lR = -lam * strongLR y0 := by
    rw [strongLR]
    field_simp
    linear_combination e2
  intro t ht
  constructor
  · rw [hΛ₁t t ht, hl1, strongΛ₁, mul_smul, Matrix.mul_smul, Matrix.smul_mul]
  · have := str_costateΛR_smul (-lam) y0 (strongL₁ y0) (strongLR y0) (-1) t
    rw [neg_mul_neg, mul_one] at this
    rw [hΛRt t ht, hl1, hlR, strongΛR, this]

/-- Along the explicit lift, `Λ_R ⊥ X` and the Hamiltonian with control `e₃` vanishes. -/
theorem strongLift_perp_hamiltonian (y0 : ℝ) (hy0 : 1 / √3 < y0) :
    ∀ t ∈ Set.Icc 0 (switchTime y0), traceForm (strongΛR y0 t) (segX y0 t) = 0 ∧
      hamiltonian (-1) (strongΛ₁ y0 t) (strongΛR y0 t) (segX y0 t) (vertex 2) = 0 := by
  intro t _
  have h3 : (0 : ℝ) < √3 := by positivity
  have hy0' : 0 < y0 := lt_trans (by positivity) hy0
  refine ⟨str_perp_costateΛR y0 _ _ _ t hy0', ?_⟩
  rw [strongΛ₁, strongΛR, str_hamiltonian_costateΛR y0 _ _ _ t hy0', div_eq_zero_iff]
  left
  simp only [strongL₁, strongLR]
  field_simp
  ring_nf

/-- `χ₃₂` along the explicit lift in closed form, `W = exp(√3 y₀ t)`. -/
lemma str_chi32_closed (y0 : ℝ) (hy0 : 0 < y0) (t : ℝ) (hW : Real.exp (√3 * y0 * t) ≠ 2) :
    switchingFn 2 1 (strongΛR y0 t) (segX y0 t) =
      -2 * (-3 * Real.exp (√3 * y0 * t) ^ 2 * y0 ^ 2 -
          3 * Real.exp (√3 * y0 * t) * ellSw y0 * y0 ^ 2 - Real.exp (√3 * y0 * t) * ellSw y0 +
          6 * √3 * Real.exp (√3 * y0 * t) * t * y0 ^ 3 - 3 * Real.exp (√3 * y0 * t) * y0 ^ 2 +
          3 * Real.exp (√3 * y0 * t) + 3 * ellSw y0 * y0 ^ 2 + ellSw y0 + 6 * y0 ^ 2 - 3) /
        (3 * Real.exp (√3 * y0 * t) * y0 ^ 3 * (Real.exp (√3 * y0 * t) - 2)) := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have hW0 := Real.exp_pos (√3 * y0 * t)
  rw [strongΛR, str_switchingFn_eq, (str_traceForm_segX y0 t hy0).2.1,
    (str_traceForm_segX y0 t hy0).2.2, costateΛR, str_traceForm_Z1_fin_two,
    str_traceForm_Z2_fin_two]
  simp only [costateΛR₀₀, costateΛR₁₀, strongL₁, strongLR]
  generalize ellSw y0 = ℓ
  generalize Real.exp (√3 * y0 * t) = W at hW hW0 ⊢
  have hW2 : W - 2 ≠ 0 := sub_ne_zero.2 hW
  field_simp
  ring_nf
  simp only [str_sqrt3_sq, str_sqrt3_pow3]
  ring_nf

/-- `χ₃₁` along `costateΛR`: a linear form in `(λ₁, λ_R, λ_cost)`, `W = exp(√3 y₀ t)`. -/
lemma str_chi31_general (y0 l1 lR lam : ℝ) (hy0 : 0 < y0) (t : ℝ)
    (hW : (3 * y0 ^ 2 + 1) * Real.exp (√3 * y0 * t) - 2 ≠ 0) :
    switchingFn 2 0 (costateΛR y0 l1 lR lam t) (segX y0 t) =
      (Real.exp (√3 * y0 * t) * y0 * (-6 * Real.exp (√3 * y0 * t) * y0 ^ 3 -
          2 * Real.exp (√3 * y0 * t) * y0 + 3 * √3 * t * y0 ^ 4 + 6 * √3 * t * y0 ^ 2 - √3 * t +
          6 * y0 ^ 3 + 2 * y0) * (√3 * l1) -
        2 * Real.exp (√3 * y0 * t) * y0 ^ 3 * (3 * √3 * t * y0 ^ 2 + √3 * t + 6 * y0) * lR +
        (-18 * Real.exp (√3 * y0 * t) ^ 2 * y0 ^ 4 - 12 * Real.exp (√3 * y0 * t) ^ 2 * y0 ^ 2 -
          2 * Real.exp (√3 * y0 * t) ^ 2 + 9 * √3 * Real.exp (√3 * y0 * t) * t * y0 ^ 5 +
          24 * √3 * Real.exp (√3 * y0 * t) * t * y0 ^ 3 +
          7 * √3 * Real.exp (√3 * y0 * t) * t * y0 + 18 * Real.exp (√3 * y0 * t) * y0 ^ 4 +
          12 * Real.exp (√3 * y0 * t) * y0 ^ 2 - 6 * Real.exp (√3 * y0 * t) + 8) * lam) /
        (2 * y0 * ((3 * y0 ^ 2 + 1) * Real.exp (√3 * y0 * t) - 2)) := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have hW0 := Real.exp_pos (√3 * y0 * t)
  have hZ1 : traceForm (controlMatrix (vertex 0)) (segX y0 t) =
      -((3 * y0 ^ 2 + 1) * Real.exp (√3 * y0 * t) - 2) / (3 * y0) := by
    rw [(str_traceForm_segX y0 t hy0).1]
    field_simp
    ring
  rw [str_switchingFn_eq, hZ1, (str_traceForm_segX y0 t hy0).2.2, costateΛR,
    str_traceForm_Z0_fin_two, str_traceForm_Z2_fin_two]
  generalize hQ : (3 * y0 ^ 2 + 1) * Real.exp (√3 * y0 * t) - 2 = Q at hW ⊢
  have hQ' : Real.exp (√3 * y0 * t) = (Q + 2) / (3 * y0 ^ 2 + 1) := by
    rw [← hQ]; field_simp; ring
  have key : ∀ x : ℝ, x / (-Q / (3 * y0)) = -(3 * y0 * x) / Q := fun x ↦ by
    field_simp
  rw [key, eq_div_iff (by positivity), sub_mul, div_mul_eq_mul_div, mul_div_assoc,
    show (2 * y0 * Q) / Q = 2 * y0 by field_simp]
  simp only [costateΛR₀₀, costateΛR₀₁, costateΛR₁₀]
  generalize Real.exp (√3 * y0 * t) = W at hQ hQ' hW0 ⊢
  subst hQ
  field_simp
  ring_nf
  simp only [str_sqrt3_sq, str_sqrt3_pow3]
  ring_nf

/-- `χ₃₁` along the explicit lift in closed form, `W = exp(√3 y₀ t)`. -/
lemma str_chi31_closed (y0 : ℝ) (hy0 : 0 < y0) (t : ℝ)
    (hW : (3 * y0 ^ 2 + 1) * Real.exp (√3 * y0 * t) - 2 ≠ 0) :
    switchingFn 2 0 (strongΛR y0 t) (segX y0 t) =
      (27 * Real.exp (√3 * y0 * t) ^ 2 * ellSw y0 * y0 ^ 6 +
          27 * Real.exp (√3 * y0 * t) ^ 2 * ellSw y0 * y0 ^ 4 +
          9 * Real.exp (√3 * y0 * t) ^ 2 * ellSw y0 * y0 ^ 2 +
          Real.exp (√3 * y0 * t) ^ 2 * ellSw y0 + 54 * Real.exp (√3 * y0 * t) ^ 2 * y0 ^ 6 +
          9 * Real.exp (√3 * y0 * t) ^ 2 * y0 ^ 4 - 12 * Real.exp (√3 * y0 * t) ^ 2 * y0 ^ 2 -
          3 * Real.exp (√3 * y0 * t) ^ 2 + 36 * Real.exp (√3 * y0 * t) * ellSw y0 * y0 ^ 4 -
          4 * Real.exp (√3 * y0 * t) * ellSw y0 - 72 * √3 * Real.exp (√3 * y0 * t) * t * y0 ^ 5 -
          24 * √3 * Real.exp (√3 * y0 * t) * t * y0 ^ 3 - 36 * Real.exp (√3 * y0 * t) * y0 ^ 4 +
          24 * Real.exp (√3 * y0 * t) * y0 ^ 2 + 12 * Real.exp (√3 * y0 * t) - 48 * y0 ^ 2) /
        (12 * y0 ^ 3 * ((3 * y0 ^ 2 + 1) * Real.exp (√3 * y0 * t) - 2)) := by
  have h3 : (0 : ℝ) < √3 := by positivity
  rw [strongΛR, str_chi31_general y0 _ _ _ hy0 t hW]
  simp only [strongL₁, strongLR]
  generalize ellSw y0 = ℓ
  generalize Real.exp (√3 * y0 * t) = W at hW ⊢
  field_simp
  ring_nf

/-! ### Scalar multiples of a strong lift -/

private lemma str_costateRHS_smul (c lam : ℝ) (Λ₁ ΛR X : Mat2) (u : Fin 3 → ℝ) :
    costateRHS (c * lam) (c • Λ₁) (c • ΛR) X u = c • costateRHS lam Λ₁ ΛR X u := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [costateRHS, traceForm, J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two] <;>
    ring

private lemma str_traceForm_smul (c : ℝ) (A X : Mat2) :
    traceForm (c • A) X = c * traceForm A X := by
  simp [traceForm, Matrix.trace_smul]

private lemma str_switchingFn_smul (c : ℝ) (i j : Fin 3) (Λ X : Mat2) :
    switchingFn i j (c • Λ) X = c * switchingFn i j Λ X := by
  simp only [switchingFn, str_traceForm_smul]

private lemma str_hamiltonian_smul (c lam : ℝ) (Λ₁ ΛR X : Mat2) (u : Fin 3 → ℝ) :
    hamiltonian (c * lam) (c • Λ₁) (c • ΛR) X u = c * hamiltonian lam Λ₁ ΛR X u := by
  have h : c • Λ₁ - (3 / 2 * (c * lam)) • J = c • (Λ₁ - (3 / 2 * lam) • J) := by
    rw [smul_sub, smul_smul]; ring_nf
  simp only [hamiltonian, h, str_traceForm_smul]
  ring

/-- A scalar multiple `c • (Λ₁, Λ_R, -1)` of a strong lift is a strong lift (with
`λ_cost = -c`); the lift only matters on `[0, t_sw]`. -/
lemma str_isStrongLift_smul (y0 : ℝ) (hy0 : 1 / √3 < y0) (hy1 : y0 < 1) (c : ℝ)
    (Λ₁ ΛR Λ₁' ΛR' : ℝ → Mat2) (h : IsStrongLift y0 Λ₁ ΛR (-1))
    (hc : ∀ t ∈ Set.Icc 0 (switchTime y0), Λ₁' t = c • Λ₁ t ∧ ΛR' t = c • ΛR t) :
    IsStrongLift y0 Λ₁' ΛR' (-c) := by
  obtain ⟨htr, hΛ₁, hΛR, hperp, hchi23, hH, hchi31, htransR, htrans1⟩ := h
  have hT := str_switchTime_pos y0 hy0 hy1
  have h0 : (0 : ℝ) ∈ Set.Icc 0 (switchTime y0) := ⟨le_rfl, hT.le⟩
  have hTm : switchTime y0 ∈ Set.Icc 0 (switchTime y0) := ⟨hT.le, le_rfl⟩
  have hlam : -c = c * -1 := by ring
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(hc t ht).1, (hc t ht).2, Matrix.trace_smul, Matrix.trace_smul, (htr t ht).1,
      (htr t ht).2, smul_zero]
    exact ⟨rfl, rfl⟩
  · refine (((hΛ₁ t ht).const_smul c).congr_of_mem (fun x hx ↦ (hc x hx).1) ht).congr_deriv ?_
    rw [(hc t ht).1, smul_sub, Matrix.smul_mul, Matrix.mul_smul]
  · refine (((hΛR t ht).const_smul c).congr_of_mem (fun x hx ↦ (hc x hx).2) ht).congr_deriv ?_
    rw [(hc t ht).1, (hc t ht).2, hlam, str_costateRHS_smul]
  · rw [(hc 0 h0).2, str_traceForm_smul, hperp, mul_zero]
  · rw [(hc 0 h0).2, str_switchingFn_smul, hchi23, mul_zero]
  · rw [(hc 0 h0).1, (hc 0 h0).2, hlam, str_hamiltonian_smul, hH, mul_zero]
  · rw [(hc _ hTm).2, str_switchingFn_smul, hchi31, mul_zero]
  · rw [(hc _ hTm).2, (hc 0 h0).2, htransR, Matrix.mul_smul, Matrix.smul_mul]
  · rw [(hc _ hTm).1, (hc 0 h0).1, htrans1, Matrix.mul_smul, Matrix.smul_mul]

/-- The function `f(y, r)` of the proof of Lemma 7.5.3. -/
noncomputable def hmaxF (y r : ℝ) : ℝ :=
  2 * r * (y - 1) * y * Real.log r -
      (r - y) * (r * (y - 1) + y * (-5 + 2 * y) + y ^ 2 * Real.log (4 / y)) -
    2 * r * (y - 1) * y * Real.log y

/-- The switching function `χ₃₂` of the explicit lift in terms of `f`: with `y = 1 + 3y₀²` and
`W = exp(√3 y₀ t)`, `χ₃₂(t) = 2 f(y, yW) / (3 y² W y₀³ (2 - W))` (proof of Lemma 7.5.3). -/
theorem chi32_eq (y0 : ℝ) (hy0 : 1 / √3 < y0) (hy1 : y0 < 1) (t : ℝ)
    (ht : t ∈ Set.Icc 0 (switchTime y0)) :
    switchingFn 2 1 (strongΛR y0 t) (segX y0 t) =
      2 * hmaxF (1 + 3 * y0 ^ 2) ((1 + 3 * y0 ^ 2) * Real.exp (√3 * y0 * t)) /
        (3 * (1 + 3 * y0 ^ 2) ^ 2 * Real.exp (√3 * y0 * t) * y0 ^ 3 *
          (2 - Real.exp (√3 * y0 * t))) := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have hy0' : 0 < y0 := lt_trans (by positivity) hy0
  obtain ⟨hW1, hW2⟩ := str_W_mem hy0' ht
  have hWlt : Real.exp (√3 * y0 * t) < 2 := lt_of_le_of_lt hW2 (by
    rw [div_lt_iff₀ (by positivity)]; nlinarith [str_one_third_lt_sq hy0])
  rw [strongΛR, str_switchingFn_eq, (str_traceForm_segX y0 t hy0').2.1,
    (str_traceForm_segX y0 t hy0').2.2, costateΛR, str_traceForm_Z1_fin_two,
    str_traceForm_Z2_fin_two]
  have hlog : Real.log ((1 + 3 * y0 ^ 2) * Real.exp (√3 * y0 * t)) =
      Real.log (1 + 3 * y0 ^ 2) + √3 * y0 * t := by
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  have hell : Real.log (4 / (1 + 3 * y0 ^ 2)) = ellSw y0 := by rw [ellSw, add_comm]
  simp only [hmaxF, hlog, hell, costateΛR₀₀, costateΛR₁₀, strongL₁, strongLR]
  generalize ellSw y0 = ℓ
  generalize Real.log (1 + 3 * y0 ^ 2) = Ly
  generalize Real.exp (√3 * y0 * t) = W at hW1 hWlt ⊢
  have hW2' : W - 2 ≠ 0 := by linarith
  have hW2'' : 2 - W ≠ 0 := by linarith
  have hW0 : W ≠ 0 := by linarith
  field_simp
  ring_nf
  simp only [str_sqrt3_sq, str_sqrt3_pow3]
  ring_nf

/-- The symmetry `χ₃₁(t_sw - t) = χ₃₂(t)` of the proof of Lemma 7.5.3. -/
theorem chi31_eq_chi32 (y0 : ℝ) (hy0 : 1 / √3 < y0) (hy1 : y0 < 1) (t : ℝ)
    (ht : t ∈ Set.Icc 0 (switchTime y0)) :
    switchingFn 2 0 (strongΛR y0 (switchTime y0 - t)) (segX y0 (switchTime y0 - t)) =
      switchingFn 2 1 (strongΛR y0 t) (segX y0 t) := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have hy0' : 0 < y0 := lt_trans (by positivity) hy0
  have hsq := str_one_third_lt_sq hy0
  obtain ⟨hW1, hW2⟩ := str_W_mem hy0' ht
  have hWlt : Real.exp (√3 * y0 * t) < 2 := lt_of_le_of_lt hW2 (by
    rw [div_lt_iff₀ (by positivity)]; nlinarith)
  have ht' : switchTime y0 - t ∈ Set.Icc 0 (switchTime y0) := ⟨by linarith [ht.2], by
    linarith [ht.1]⟩
  have hexp : Real.exp (√3 * y0 * (switchTime y0 - t)) =
      4 / (3 * y0 ^ 2 + 1) / Real.exp (√3 * y0 * t) := by
    rw [mul_sub, Real.exp_sub, str_exp_switchTime hy0']
  obtain ⟨hV1, -⟩ := str_W_mem hy0' ht'
  rw [str_chi31_closed y0 hy0' _ (by nlinarith), str_chi32_closed y0 hy0' _ hWlt.ne, hexp]
  rw [show switchTime y0 = ellSw y0 / (√3 * y0) from rfl]
  generalize ellSw y0 = ℓ
  generalize Real.exp (√3 * y0 * t) = W at hW1 hWlt ⊢
  have hW2' : W - 2 ≠ 0 := by linarith
  have hW2'' : 4 - W * 2 ≠ 0 := by linarith
  have hW0 : W ≠ 0 := by linarith
  field_simp
  ring_nf

/-- **Theorem 7.5.1** (`thm:strong-transversality`). Let `y₀ ∈ (1/√3, 1)`, `z₀ = i y₀`, `t_sw`
given by `eqn:t1`, and let `z(z₀, t)`, `g(t) = g₀(z₀, t)` be the solutions of the state equations
with constant control `e₃` on `[0, t_sw]`. These solutions lift uniquely, up to a scalar factor, to
a costate trajectory `(Λ₁, Λ_R, λ_cost)` with `Λ_R(0) ∈ X(0)^⊥`, `χ₂₃(0) = 0`, `H_{u=e₃} = 0`,
`χ₃₁(t_sw) = 0` and the strong transversality conditions; the trajectory is normal,
`λ_cost ≠ 0`. Here: there is such a lift with `λ_cost = -1`, and the lifts are exactly its scalar
multiples `c • (Λ₁, Λ_R, -1)`, so a nonzero lift has `λ_cost = -c ≠ 0`.

The proof follows the book's (`strongLift_isStrongLift`, `strongLift_unique`); the centralizer of
`h = g(t_sw)R⁻¹` in `𝔰𝔩₂` is `ℝΛ₁₀` (`str_centralizer`). -/
theorem theorem7_5_1 (y0 : ℝ) (hy0 : 1 / √3 < y0) (hy1 : y0 < 1) :
    ∃ Λ₁ ΛR : ℝ → Mat2, IsStrongLift y0 Λ₁ ΛR (-1) ∧
      ∀ (Λ₁' ΛR' : ℝ → Mat2) (lam : ℝ), IsStrongLift y0 Λ₁' ΛR' lam ↔
        ∃ c : ℝ, lam = -c ∧
          ∀ t ∈ Set.Icc 0 (switchTime y0), Λ₁' t = c • Λ₁ t ∧ ΛR' t = c • ΛR t := by
  refine ⟨strongΛ₁ y0, strongΛR y0, strongLift_isStrongLift y0 hy0,
    fun Λ₁' ΛR' lam ↦ ⟨fun h ↦ ⟨-lam, by ring, strongLift_unique y0 hy0 hy1 Λ₁' ΛR' lam h⟩, ?_⟩⟩
  rintro ⟨c, rfl, hc⟩
  exact str_isStrongLift_smul y0 hy0 hy1 c _ _ _ _ (strongLift_isStrongLift y0 hy0) hc

/-- The values found in the proof of Theorem 7.5.1: a strong lift with `λ_cost = -1` has
`Λ₁(0) = λ₁ Λ₁₀` and `Λ_R(0) = λ_R [[0, y₀²], [1, 0]]`, where `ℓ = ln(4/(3y₀² + 1))`,
`Λ₁₀ = [[0, 4√3 y₀⁴], [-√3(1 + y₀²)(3y₀² - 1), 0]]/(2y₀²(1 + 3y₀²))`,
`λ₁ = -(1 + 3y₀²)(-3 - 6y₀² + (1 + 3y₀²)ℓ)/(12√3 y₀⁴)` and
`λ_R = -(3 - 12y₀² - 9y₀⁴ + 18y₀⁶ + (-1 + 3y₀² + 21y₀⁴ + 9y₀⁶)ℓ)/(24y₀⁶)`. -/
theorem strongLift_initial (y0 : ℝ) (hy0 : 1 / √3 < y0) (hy1 : y0 < 1) (Λ₁ ΛR : ℝ → Mat2)
    (h : IsStrongLift y0 Λ₁ ΛR (-1)) :
    Λ₁ 0 = (-(1 + 3 * y0 ^ 2) * (-3 - 6 * y0 ^ 2 + (1 + 3 * y0 ^ 2) *
        Real.log (4 / (3 * y0 ^ 2 + 1))) / (12 * √3 * y0 ^ 4)) •
        ((2 * y0 ^ 2 * (1 + 3 * y0 ^ 2))⁻¹ •
          !![0, 4 * √3 * y0 ^ 4; -(√3 * (1 + y0 ^ 2) * (3 * y0 ^ 2 - 1)), 0]) ∧
      ΛR 0 = (-(3 - 12 * y0 ^ 2 - 9 * y0 ^ 4 + 18 * y0 ^ 6 +
        (-1 + 3 * y0 ^ 2 + 21 * y0 ^ 4 + 9 * y0 ^ 6) * Real.log (4 / (3 * y0 ^ 2 + 1))) /
          (24 * y0 ^ 6)) • !![0, y0 ^ 2; 1, 0] := by
  have hy0' : 0 < y0 := lt_trans (by positivity) hy0
  have hT := str_switchTime_pos y0 hy0 hy1
  obtain ⟨h1, h2⟩ := strongLift_unique y0 hy0 hy1 Λ₁ ΛR (-1) h 0 ⟨le_rfl, hT.le⟩
  rw [neg_neg, one_smul] at h1 h2
  constructor
  · rw [h1, strongΛ₁, str_segG_zero y0 hy0', inv_one, one_mul, mul_one, Λ₁₀]
    congr 1
    rw [strongL₁, ellSw]
    ring
  · rw [h2, strongΛR, (costateΛR_solution y0 _ _ _ hy0' 0).2, strongLR, ellSw]

end SmoothedPolygons
