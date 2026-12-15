/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

-- Modified by Lean Pool contributors for the Lean and Mathlib port.

module

public import LeanPool.SmoothedOctagon.SmoothedPolygons.Ch7.Polygon

/-!
# One edge of the triangle: the strong transversality conditions (Theorem 7.5.1)

On the first switching interval `[0, t_sw]`, with constant control `e₃` from `z₀ = i y₀`, the state
trajectory lifts, uniquely up to a scalar, to a costate trajectory `(Λ₁, Λ_R, λ_cost)` with
`Λ_R(0) ⊥ X(0)`, `χ₂₃(0) = 0`, `H = 0`, `χ₃₁(t_sw) = 0` and the strong transversality conditions
`Λ_R(t_sw) = R⁻¹Λ_R(0)R`, `Λ₁(t_sw) = R⁻¹Λ₁(0)R`; the lift is normal.

The switching functions `χ_ij` of the book (`eqn:switch`) are indexed by the vertices `e₁, e₂, e₃`
of `U_T`; here they are indexed by `Fin 3`, with `e₁, e₂, e₃` as `0, 1, 2`.
-/

@[expose] public section

namespace SmoothedPolygons

open Matrix

/-- The switching function `χ_ij = ⟨Λ_R, P_j - P_i⟩` (`eqn:switch`), with
`P_k = Z_{e_k}/⟨Z_{e_k}, X⟩`; `χ_ij = H(e_i) - H(e_j)`. Indices: `0, 1, 2` stand for the book's
`1, 2, 3`. The book evaluates `P_{i,i}` at the initial `X₀`; along the constant control `e_i` it
is constant (Lemma 7.1.1), so both forms agree. -/
noncomputable def switchingFn (i j : Fin 3) (ΛR X : Mat2) : ℝ :=
  traceForm ΛR (controlP (vertex j) X - controlP (vertex i) X)

/-- The conditions of Theorem 7.5.1 on a costate lift `(Λ₁, Λ_R, λ_cost)` of the `e₃`-trajectory
`X(t) = X(z₀, t)` on `[0, t_sw]`, `z₀ = i y₀`: traceless costates solving the costate equations
with control `e₃`; `Λ_R(0) ∈ X(0)^⊥` and `χ₂₃(0) = 0` (`eqn:init-lambdaR`); `H_{u=e₃} = 0` and
`χ₃₁(t_sw) = 0` (`eqn:init-H-chi`); and the strong transversality conditions
`Λ_R(t_sw) = R⁻¹Λ_R(0)R`, `Λ₁(t_sw) = R⁻¹Λ₁(0)R`. -/
def IsStrongLift (y0 : ℝ) (Λ₁ ΛR : ℝ → Mat2) (lam : ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 (switchTime y0), (Λ₁ t).trace = 0 ∧ (ΛR t).trace = 0) ∧
    (∀ t ∈ Set.Icc 0 (switchTime y0), HasDerivWithinAtEntrywise Λ₁
      (Λ₁ t * segX y0 t - segX y0 t * Λ₁ t) (Set.Icc 0 (switchTime y0)) t) ∧
    (∀ t ∈ Set.Icc 0 (switchTime y0), HasDerivWithinAtEntrywise ΛR
      (costateRHS lam (Λ₁ t) (ΛR t) (segX y0 t) (vertex 2)) (Set.Icc 0 (switchTime y0)) t) ∧
    traceForm (ΛR 0) (segX y0 0) = 0 ∧ switchingFn 1 2 (ΛR 0) (segX y0 0) = 0 ∧
    hamiltonian lam (Λ₁ 0) (ΛR 0) (segX y0 0) (vertex 2) = 0 ∧
    switchingFn 2 0 (ΛR (switchTime y0)) (segX y0 (switchTime y0)) = 0 ∧
    ΛR (switchTime y0) = R⁻¹ * ΛR 0 * R ∧ Λ₁ (switchTime y0) = R⁻¹ * Λ₁ 0 * R

/-! ### The explicit costate lift

Closed forms of the costate trajectories with constant control `e₃` from `z₀ = i y₀`, computed
from the general solution of §7.1 (`Λ₁(t) = g(t)⁻¹Λ₁(0)g(t)` and the quadrature formula for `Λ_R`).
With `W = exp(√3 y₀ t)`, the solution of the costate equation for `Λ_R` with
`Λ₁(0) = l₁ Λ₁₀`, `Λ_R(0) = l_R [[0, y₀²], [1, 0]]` and multiplier `λ_cost = lam` is `costateΛR`.
-/

/-- `ℓ(y₀) = ln(4/(3y₀² + 1)) = √3 y₀ t_sw`. -/
noncomputable def ellSw (y0 : ℝ) : ℝ := Real.log (4 / (3 * y0 ^ 2 + 1))

/-- The generator `Λ₁₀ = h - (tr h/2) I₂` of the centralizer of `h = g(t_sw)R⁻¹` in `𝔰𝔩₂(ℝ)`
(proof of Theorem 7.5.1). -/
noncomputable def Λ₁₀ (y0 : ℝ) : Mat2 :=
  (2 * y0 ^ 2 * (1 + 3 * y0 ^ 2))⁻¹ •
    !![0, 4 * √3 * y0 ^ 4; -(√3 * (1 + y0 ^ 2) * (3 * y0 ^ 2 - 1)), 0]

/-- The value `λ₁` of the proof of Theorem 7.5.1 (for `λ_cost = -1`). -/
noncomputable def strongL₁ (y0 : ℝ) : ℝ :=
  -((1 + 3 * y0 ^ 2) * (-3 - 6 * y0 ^ 2 + (1 + 3 * y0 ^ 2) * ellSw y0)) / (12 * √3 * y0 ^ 4)

/-- The value `λ_R` of the proof of Theorem 7.5.1 (for `λ_cost = -1`). -/
noncomputable def strongLR (y0 : ℝ) : ℝ :=
  -(3 - 12 * y0 ^ 2 - 9 * y0 ^ 4 + 18 * y0 ^ 6 +
    (-1 + 3 * y0 ^ 2 + 21 * y0 ^ 4 + 9 * y0 ^ 6) * ellSw y0) / (24 * y0 ^ 6)

/-- The `(0, 0)` entry of `costateΛR`. -/
noncomputable def costateΛR₀₀ (y0 l1 lR lam t : ℝ) : ℝ :=
  let W : ℝ := Real.exp (√3 * y0 * t)
  (9*√3 * t * W * l1 * y0 ^ 5 + 18*√3 * t * W * l1 * y0 ^ 3 - 3*√3 * t * W * l1 * y0 - 18 * t
    * W * lR * y0 ^ 5 - 6 * t * W * lR * y0 ^ 3 +
    27 * t * W * lam * y0 ^ 5 + 72 * t * W * lam * y0 ^ 3 + 21 * t * W * lam * y0 + 9 * W ^ 3
      * l1 * y0 ^ 4 + 6 * W ^ 3 * l1 * y0 ^ 2 + W ^ 3 * l1 +
    9*√3 * W ^ 3 * lam * y0 ^ 4 + 6*√3 * W ^ 3 * lam * y0 ^ 2 + √3 * W ^ 3 * lam - 18 * W ^ 2
      * l1 * y0 ^ 4 - 24 * W ^ 2 * l1 * y0 ^ 2 -
    6 * W ^ 2 * l1 + 6*√3 * W ^ 2 * lR * y0 ^ 4 + 2*√3 * W ^ 2 * lR * y0 ^ 2 - 18*√3 * W ^ 2
      * lam * y0 ^ 4 - 30*√3 * W ^ 2 * lam * y0 ^ 2 -
    8*√3 * W ^ 2 * lam + 9 * W * l1 * y0 ^ 4 + 6 * W * l1 * y0 ^ 2 + 9 * W * l1 - 6*√3 * W
      * lR * y0 ^ 4 - 2*√3 * W * lR * y0 ^ 2 +
    9*√3 * W * lam * y0 ^ 4 + 12*√3 * W * lam * y0 ^ 2 + 3*√3 * W * lam + 12 * l1 * y0 ^ 2
      - 4 * l1 + 12*√3 * lam * y0 ^ 2 +
    4*√3 * lam) / (18 * W ^ 2 * y0 ^ 4 + 6 * W ^ 2 * y0 ^ 2)

/-- The `(0, 1)` entry of `costateΛR`. -/
noncomputable def costateΛR₀₁ (y0 l1 lR lam t : ℝ) : ℝ :=
  let W : ℝ := Real.exp (√3 * y0 * t)
  (-81 * t * W ^ 3 * l1 * y0 ^ 7 - 189 * t * W ^ 3 * l1 * y0 ^ 5 - 27 * t * W ^ 3 * l1
    * y0 ^ 3 + 9 * t * W ^ 3 * l1 * y0 + 54*√3 * t * W ^ 3 * lR * y0 ^ 7
    + 36*√3 * t * W ^ 3 * lR * y0 ^ 5 + 6*√3 * t * W ^ 3 * lR * y0 ^ 3 - 81*√3 * t * W ^ 3
      * lam * y0 ^ 7 - 243*√3 * t * W ^ 3 * lam * y0 ^ 5 -
    135*√3 * t * W ^ 3 * lam * y0 ^ 3 - 21*√3 * t * W ^ 3 * lam * y0 + 27 * t * W * l1
      * y0 ^ 5 + 54 * t * W * l1 * y0 ^ 3 - 9 * t * W * l1 * y0 -
    18*√3 * t * W * lR * y0 ^ 5 - 6*√3 * t * W * lR * y0 ^ 3 + 27*√3 * t * W * lam * y0 ^ 5
      + 72*√3 * t * W * lam * y0 ^ 3 +
    21*√3 * t * W * lam * y0 + 27*√3 * W ^ 4 * l1 * y0 ^ 6 + 9*√3 * W ^ 4 * l1 * y0 ^ 4
      - 3*√3 * W ^ 4 * l1 * y0 ^ 2 - √3 * W ^ 4 * l1 +
    81 * W ^ 4 * lam * y0 ^ 6 + 81 * W ^ 4 * lam * y0 ^ 4 + 27 * W ^ 4 * lam * y0 ^ 2 + 3
      * W ^ 4 * lam - 27*√3 * W ^ 3 * l1 * y0 ^ 6 +
    45*√3 * W ^ 3 * l1 * y0 ^ 4 + 39*√3 * W ^ 3 * l1 * y0 ^ 2 + 7*√3 * W ^ 3 * l1 + 54
      * W ^ 3 * lR * y0 ^ 6 - 6 * W ^ 3 * lR * y0 ^ 2 -
    81 * W ^ 3 * lam * y0 ^ 6 + 81 * W ^ 3 * lam * y0 ^ 4 + 153 * W ^ 3 * lam * y0 ^ 2 + 39
      * W ^ 3 * lam - 63*√3 * W ^ 2 * l1 * y0 ^ 4 -
    66*√3 * W ^ 2 * l1 * y0 ^ 2 - 15*√3 * W ^ 2 * l1 + 36 * W ^ 2 * lR * y0 ^ 4 + 12 * W ^ 2
      * lR * y0 ^ 2 - 189 * W ^ 2 * lam * y0 ^ 4 -
    288 * W ^ 2 * lam * y0 ^ 2 - 75 * W ^ 2 * lam + 9*√3 * W * l1 * y0 ^ 4 + 18*√3 * W * l1
      * y0 ^ 2 + 13*√3 * W * l1 - 18 * W * lR * y0 ^ 4
    - 6 * W * lR * y0 ^ 2 + 27 * W * lam * y0 ^ 4 + 72 * W * lam * y0 ^ 2 + 21 * W * lam
      + 12*√3 * l1 * y0 ^ 2 - 4*√3 * l1 +
    36 * lam * y0 ^ 2 + 12 * lam) / (54 * W ^ 2 * y0 ^ 4 + 18 * W ^ 2 * y0 ^ 2)

/-- The `(1, 0)` entry of `costateΛR`. -/
noncomputable def costateΛR₁₀ (y0 l1 lR lam t : ℝ) : ℝ :=
  let W : ℝ := Real.exp (√3 * y0 * t)
  (-27 * t * W * l1 * y0 ^ 5 - 54 * t * W * l1 * y0 ^ 3 + 9 * t * W * l1 * y0 + 18*√3 * t * W
    * lR * y0 ^ 5 + 6*√3 * t * W * lR * y0 ^ 3 -
    27*√3 * t * W * lam * y0 ^ 5 - 72*√3 * t * W * lam * y0 ^ 3 - 21*√3 * t * W * lam * y0
      + 9*√3 * W ^ 2 * l1 * y0 ^ 4 +
    6*√3 * W ^ 2 * l1 * y0 ^ 2 + √3 * W ^ 2 * l1 + 27 * W ^ 2 * lam * y0 ^ 4 + 36 * W ^ 2
      * lam * y0 ^ 2 + 9 * W ^ 2 * lam - 9*√3 * W * l1 * y0 ^ 4
    + 6*√3 * W * l1 * y0 ^ 2 - 5*√3 * W * l1 + 18 * W * lR * y0 ^ 4 + 6 * W * lR * y0 ^ 2
      - 27 * W * lam * y0 ^ 4 + 3 * W * lam -
    12*√3 * l1 * y0 ^ 2 + 4*√3 * l1 - 36 * lam * y0 ^ 2 - 12 * lam) / (18 * W ^ 2 * y0 ^ 4
      + 6 * W ^ 2 * y0 ^ 2)

/-- The solution `Λ_R(t)` of the costate equation with control `e₃` along the `e₃`-trajectory from
`z₀ = i y₀`, with `Λ₁(0) = l1 Λ₁₀`, `Λ_R(0) = lR [[0, y₀²], [1, 0]]` and `λ_cost = lam`
(closed form, `W = exp(√3 y₀ t)`). -/
noncomputable def costateΛR (y0 l1 lR lam t : ℝ) : Mat2 :=
  !![costateΛR₀₀ y0 l1 lR lam t, costateΛR₀₁ y0 l1 lR lam t;
    costateΛR₁₀ y0 l1 lR lam t, -costateΛR₀₀ y0 l1 lR lam t]

/-- The costate `Λ₁(t) = g(t)⁻¹ (λ₁ Λ₁₀) g(t)` of the strong lift. -/
noncomputable def strongΛ₁ (y0 t : ℝ) : Mat2 :=
  (segG y0 t)⁻¹ * (strongL₁ y0 • Λ₁₀ y0) * segG y0 t

/-- The costate `Λ_R(t)` of the strong lift (`λ_cost = -1`). -/
noncomputable def strongΛR (y0 t : ℝ) : Mat2 := costateΛR y0 (strongL₁ y0) (strongLR y0) (-1) t

/-! ### Computations along the `e₃`-trajectory -/

/-- `⟨Z_{e₁}, Φ(x + iy)⟩ = (1 - 3(x² + y²))/(3y)`. -/
lemma str_traceForm_Z1_Φ (x y : ℝ) :
    traceForm (controlMatrix (vertex 0)) (Φ x y) = (1 - 3 * (x ^ 2 + y ^ 2)) / (3 * y) := by
  simp [traceForm, controlMatrix, vertex, Φ, Matrix.trace_fin_two]
  field_simp
  ring

/-- `⟨Z_{e₂}, Φ(x + iy)⟩ = 2(√3 x - 1)/(3y)`. -/
lemma str_traceForm_Z2_Φ (x y : ℝ) :
    traceForm (controlMatrix (vertex 1)) (Φ x y) = 2 * (√3 * x - 1) / (3 * y) := by
  have h3 : (0 : ℝ) < √3 := by positivity
  simp [traceForm, controlMatrix, vertex, Φ, Matrix.trace_fin_two]
  field_simp
  linear_combination (-(2 * x * y⁻¹)) * str_sqrt3_sq

/-- Along the `e₃`-trajectory `P = Z_{e₃}/⟨Z_{e₃}, X⟩` is the constant `P₀` (Lemma 7.1.1, here by
the closed form): `⟨Z_{e₃}, X(t)⟩ = -2/(3y₀)`. -/
lemma str_controlP_segX (y0 t : ℝ) (hy0 : 0 < y0) :
    controlP (vertex 2) (segX y0 t) = !![√3 * y0 / 2, y0; 0, -(√3 * y0 / 2)] := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have hW := Real.exp_pos (√3 * y0 * t)
  have h : traceForm (controlMatrix (vertex 2)) (segX y0 t) =
      traceForm (controlMatrix (vertex 2)) (Φ 0 y0) := by
    rw [segX_eq y0 t hy0, str_traceForm_Z3_Φ, str_traceForm_Z3_Φ]
    field_simp
    ring
  rw [← str_segP_eq y0 hy0.ne', segP, controlP, controlP, h]

/-- The inverse of a `2 × 2` matrix of determinant one. -/
lemma str_inv_of_det_eq_one (M : Mat2) (h : M.det = 1) :
    M⁻¹ = !![M 1 1, -M 0 1; -M 1 0, M 0 0] := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.det_fin_two] at h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

/-- The closed form of `g(t)⁻¹ Λ₁₀ g(t)` in terms of `W = exp(√3 y₀ t)`. -/
noncomputable def strΛ₁W (y0 l1 W : ℝ) : Mat2 :=
  !![l1 * (W - 1) * (-3 * W ^ 2 * (y0 ^ 2 + 1) * (3 * y0 ^ 2 - 1) + 12 * W * y0 ^ 2 -
        4 * W * (W - 2) - 4) / (6 * W ^ 2 * y0 ^ 2 * (3 * y0 ^ 2 + 1)),
    √3 * l1 * (3 * W ^ 2 * (W - 1) ^ 2 * (y0 ^ 2 + 1) * (3 * y0 ^ 2 - 1) +
        4 * (3 * W * y0 ^ 2 - W * (W - 2) - 1) ^ 2) / (18 * W ^ 2 * y0 ^ 2 * (3 * y0 ^ 2 + 1));
    √3 * l1 * (-3 * W ^ 2 * (y0 ^ 2 + 1) * (3 * y0 ^ 2 - 1) - 4 * (W - 1) ^ 2) /
      (6 * W ^ 2 * y0 ^ 2 * (3 * y0 ^ 2 + 1)),
    -(l1 * (W - 1) * (-3 * W ^ 2 * (y0 ^ 2 + 1) * (3 * y0 ^ 2 - 1) + 12 * W * y0 ^ 2 -
        4 * W * (W - 2) - 4) / (6 * W ^ 2 * y0 ^ 2 * (3 * y0 ^ 2 + 1)))]

/-- `Λ₁(t) = g(t)⁻¹ (l₁Λ₁₀) g(t)` in closed form. -/
lemma str_Λ₁_eq (y0 l1 t : ℝ) (hy0 : 0 < y0) :
    (segG y0 t)⁻¹ * (l1 • Λ₁₀ y0) * segG y0 t = strΛ₁W y0 l1 (Real.exp (√3 * y0 * t)) := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have hW := Real.exp_pos (√3 * y0 * t)
  rw [str_inv_of_det_eq_one _ ((seg_solution y0 t hy0).2.2.2.2 t), segG_eq y0 t hy0]
  simp only [Λ₁₀, strΛ₁W]
  generalize Real.exp (√3 * y0 * t) = W at hW ⊢
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;>
    grobner (abstractProof := false) [str_sqrt3_sq]

/-- A function `(A(W) + s B(W))/(D W²)` with `W = exp(κ s)`, `A` a polynomial of degree `4` and
`B = B₁W + B₃W³`: the shape of the entries of `costateΛR`. -/
noncomputable def strGen (κ D A0 A1 A2 A3 A4 B1 B3 s : ℝ) : ℝ :=
  (A0 + A1 * Real.exp (κ * s) + A2 * Real.exp (κ * s) ^ 2 + A3 * Real.exp (κ * s) ^ 3 +
      A4 * Real.exp (κ * s) ^ 4 + s * (B1 * Real.exp (κ * s) + B3 * Real.exp (κ * s) ^ 3)) /
    (D * Real.exp (κ * s) ^ 2)

/-- The derivative of `strGen`. -/
noncomputable def strGenDeriv (κ D A0 A1 _A2 A3 A4 B1 B3 t : ℝ) : ℝ :=
  (-2 * κ * A0 + (B1 - κ * (A1 + t * B1)) * Real.exp (κ * t) +
      (B3 + κ * (A3 + t * B3)) * Real.exp (κ * t) ^ 3 + 2 * κ * A4 * Real.exp (κ * t) ^ 4) /
    (D * Real.exp (κ * t) ^ 2)

private lemma str_hasDerivAt_gen (κ D A0 A1 A2 A3 A4 B1 B3 t : ℝ) (hD : D ≠ 0) :
    HasDerivAt (strGen κ D A0 A1 A2 A3 A4 B1 B3) (strGenDeriv κ D A0 A1 A2 A3 A4 B1 B3 t) t := by
  have hW : HasDerivAt (fun s ↦ Real.exp (κ * s)) (Real.exp (κ * t) * κ) t := by
    simpa using ((hasDerivAt_id t).const_mul κ).exp
  have hs : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
  have hN := (((((hasDerivAt_const t A0).fun_add (hW.const_mul A1)).fun_add
    ((hW.fun_pow 2).const_mul A2)).fun_add ((hW.fun_pow 3).const_mul A3)).fun_add
    ((hW.fun_pow 4).const_mul A4)).fun_add
    (hs.fun_mul ((hW.const_mul B1).fun_add ((hW.fun_pow 3).const_mul B3)))
  have hDn := (hW.fun_pow 2).const_mul D
  have hE := Real.exp_pos (κ * t)
  have h := hN.fun_div hDn (by positivity)
  unfold strGen strGenDeriv
  convert h using 1
  field_simp
  ring

/-- The entry `00` of `costateΛR` as a Laurent polynomial in `W`, affine in `t`. -/
private lemma str_00_hasDerivAt (y0 l1 lR lam t : ℝ) (hy0 : 0 < y0) :
    HasDerivAt (fun s ↦ costateΛR₀₀ y0 l1 lR lam s)
      (strGenDeriv (√3 * y0) (18 * y0 ^ 4 + 6 * y0 ^ 2)
        (12 * l1 * y0 ^ 2 - 4 * l1 + 12*√3 * lam * y0 ^ 2 + 4*√3 * lam)
        (9 * l1 * y0 ^ 4 + 6 * l1 * y0 ^ 2 + 9 * l1 - 6*√3 * lR * y0 ^ 4 - 2*√3 * lR * y0 ^ 2
          + 9*√3 * lam * y0 ^ 4 +
        12*√3 * lam * y0 ^ 2 + 3*√3 * lam)
        (-18 * l1 * y0 ^ 4 - 24 * l1 * y0 ^ 2 - 6 * l1 + 6*√3 * lR * y0 ^ 4 + 2*√3 * lR
          * y0 ^ 2 - 18*√3 * lam * y0 ^ 4 -
        30*√3 * lam * y0 ^ 2 - 8*√3 * lam)
        (9 * l1 * y0 ^ 4 + 6 * l1 * y0 ^ 2 + l1 + 9*√3 * lam * y0 ^ 4 + 6*√3 * lam * y0 ^ 2
          + √3 * lam)
        (0)
        (9*√3 * l1 * y0 ^ 5 + 18*√3 * l1 * y0 ^ 3 - 3*√3 * l1 * y0 - 18 * lR * y0 ^ 5 - 6
          * lR * y0 ^ 3 + 27 * lam * y0 ^ 5 +
        72 * lam * y0 ^ 3 + 21 * lam * y0)
        (0)
        t) t := by
  have hfun : (fun s ↦ costateΛR₀₀ y0 l1 lR lam s) =
      strGen (√3 * y0) (18 * y0 ^ 4 + 6 * y0 ^ 2)
      (12 * l1 * y0 ^ 2 - 4 * l1 + 12*√3 * lam * y0 ^ 2 + 4*√3 * lam)
      (9 * l1 * y0 ^ 4 + 6 * l1 * y0 ^ 2 + 9 * l1 - 6*√3 * lR * y0 ^ 4 - 2*√3 * lR * y0 ^ 2
        + 9*√3 * lam * y0 ^ 4 + 12*√3 * lam * y0 ^ 2
      + 3*√3 * lam)
      (-18 * l1 * y0 ^ 4 - 24 * l1 * y0 ^ 2 - 6 * l1 + 6*√3 * lR * y0 ^ 4 + 2*√3 * lR
        * y0 ^ 2 - 18*√3 * lam * y0 ^ 4 -
      30*√3 * lam * y0 ^ 2 - 8*√3 * lam)
      (9 * l1 * y0 ^ 4 + 6 * l1 * y0 ^ 2 + l1 + 9*√3 * lam * y0 ^ 4 + 6*√3 * lam * y0 ^ 2
        + √3 * lam)
      (0)
      (9*√3 * l1 * y0 ^ 5 + 18*√3 * l1 * y0 ^ 3 - 3*√3 * l1 * y0 - 18 * lR * y0 ^ 5 - 6 * lR
        * y0 ^ 3 + 27 * lam * y0 ^ 5 +
      72 * lam * y0 ^ 3 + 21 * lam * y0)
      (0)
      := by
    funext s
    simp only [costateΛR₀₀, strGen]
    ring
  rw [hfun]
  exact str_hasDerivAt_gen _ _ _ _ _ _ _ _ _ t (by positivity)

/-- The entry `01` of `costateΛR` as a Laurent polynomial in `W`, affine in `t`. -/
private lemma str_01_hasDerivAt (y0 l1 lR lam t : ℝ) (hy0 : 0 < y0) :
    HasDerivAt (fun s ↦ costateΛR₀₁ y0 l1 lR lam s)
      (strGenDeriv (√3 * y0) (54 * y0 ^ 4 + 18 * y0 ^ 2)
        (12*√3 * l1 * y0 ^ 2 - 4*√3 * l1 + 36 * lam * y0 ^ 2 + 12 * lam)
        (9*√3 * l1 * y0 ^ 4 + 18*√3 * l1 * y0 ^ 2 + 13*√3 * l1 - 18 * lR * y0 ^ 4 - 6 * lR
          * y0 ^ 2 + 27 * lam * y0 ^ 4 +
        72 * lam * y0 ^ 2 + 21 * lam)
        (-63*√3 * l1 * y0 ^ 4 - 66*√3 * l1 * y0 ^ 2 - 15*√3 * l1 + 36 * lR * y0 ^ 4 + 12 * lR
          * y0 ^ 2 - 189 * lam * y0 ^ 4 -
        288 * lam * y0 ^ 2 - 75 * lam)
        (-27*√3 * l1 * y0 ^ 6 + 45*√3 * l1 * y0 ^ 4 + 39*√3 * l1 * y0 ^ 2 + 7*√3 * l1 + 54
          * lR * y0 ^ 6 - 6 * lR * y0 ^ 2 -
        81 * lam * y0 ^ 6 + 81 * lam * y0 ^ 4 + 153 * lam * y0 ^ 2 + 39 * lam)
        (27*√3 * l1 * y0 ^ 6 + 9*√3 * l1 * y0 ^ 4 - 3*√3 * l1 * y0 ^ 2 - √3 * l1 + 81 * lam
          * y0 ^ 6 + 81 * lam * y0 ^ 4 +
        27 * lam * y0 ^ 2 + 3 * lam)
        (27 * l1 * y0 ^ 5 + 54 * l1 * y0 ^ 3 - 9 * l1 * y0 - 18*√3 * lR * y0 ^ 5 - 6*√3 * lR
          * y0 ^ 3 + 27*√3 * lam * y0 ^ 5 +
        72*√3 * lam * y0 ^ 3 + 21*√3 * lam * y0)
        (-81 * l1 * y0 ^ 7 - 189 * l1 * y0 ^ 5 - 27 * l1 * y0 ^ 3 + 9 * l1 * y0 + 54*√3 * lR
          * y0 ^ 7 + 36*√3 * lR * y0 ^ 5 +
        6*√3 * lR * y0 ^ 3 - 81*√3 * lam * y0 ^ 7 - 243*√3 * lam * y0 ^ 5 - 135*√3 * lam
          * y0 ^ 3 - 21*√3 * lam * y0)
        t) t := by
  have hfun : (fun s ↦ costateΛR₀₁ y0 l1 lR lam s) =
      strGen (√3 * y0) (54 * y0 ^ 4 + 18 * y0 ^ 2)
      (12*√3 * l1 * y0 ^ 2 - 4*√3 * l1 + 36 * lam * y0 ^ 2 + 12 * lam)
      (9*√3 * l1 * y0 ^ 4 + 18*√3 * l1 * y0 ^ 2 + 13*√3 * l1 - 18 * lR * y0 ^ 4 - 6 * lR
        * y0 ^ 2 + 27 * lam * y0 ^ 4 +
      72 * lam * y0 ^ 2 + 21 * lam)
      (-63*√3 * l1 * y0 ^ 4 - 66*√3 * l1 * y0 ^ 2 - 15*√3 * l1 + 36 * lR * y0 ^ 4 + 12 * lR
        * y0 ^ 2 - 189 * lam * y0 ^ 4 -
      288 * lam * y0 ^ 2 - 75 * lam)
      (-27*√3 * l1 * y0 ^ 6 + 45*√3 * l1 * y0 ^ 4 + 39*√3 * l1 * y0 ^ 2 + 7*√3 * l1 + 54 * lR
        * y0 ^ 6 - 6 * lR * y0 ^ 2 -
      81 * lam * y0 ^ 6 + 81 * lam * y0 ^ 4 + 153 * lam * y0 ^ 2 + 39 * lam)
      (27*√3 * l1 * y0 ^ 6 + 9*√3 * l1 * y0 ^ 4 - 3*√3 * l1 * y0 ^ 2 - √3 * l1 + 81 * lam
        * y0 ^ 6 + 81 * lam * y0 ^ 4 +
      27 * lam * y0 ^ 2 + 3 * lam)
      (27 * l1 * y0 ^ 5 + 54 * l1 * y0 ^ 3 - 9 * l1 * y0 - 18*√3 * lR * y0 ^ 5 - 6*√3 * lR
        * y0 ^ 3 + 27*√3 * lam * y0 ^ 5 +
      72*√3 * lam * y0 ^ 3 + 21*√3 * lam * y0)
      (-81 * l1 * y0 ^ 7 - 189 * l1 * y0 ^ 5 - 27 * l1 * y0 ^ 3 + 9 * l1 * y0 + 54*√3 * lR
        * y0 ^ 7 + 36*√3 * lR * y0 ^ 5 +
      6*√3 * lR * y0 ^ 3 - 81*√3 * lam * y0 ^ 7 - 243*√3 * lam * y0 ^ 5 - 135*√3 * lam
        * y0 ^ 3 - 21*√3 * lam * y0)
      := by
    funext s
    simp only [costateΛR₀₁, strGen]
    ring
  rw [hfun]
  exact str_hasDerivAt_gen _ _ _ _ _ _ _ _ _ t (by positivity)

/-- The entry `10` of `costateΛR` as a Laurent polynomial in `W`, affine in `t`. -/
private lemma str_10_hasDerivAt (y0 l1 lR lam t : ℝ) (hy0 : 0 < y0) :
    HasDerivAt (fun s ↦ costateΛR₁₀ y0 l1 lR lam s)
      (strGenDeriv (√3 * y0) (18 * y0 ^ 4 + 6 * y0 ^ 2)
        (-12*√3 * l1 * y0 ^ 2 + 4*√3 * l1 - 36 * lam * y0 ^ 2 - 12 * lam)
        (-9*√3 * l1 * y0 ^ 4 + 6*√3 * l1 * y0 ^ 2 - 5*√3 * l1 + 18 * lR * y0 ^ 4 + 6 * lR
          * y0 ^ 2 - 27 * lam * y0 ^ 4 + 3 * lam)
        (9*√3 * l1 * y0 ^ 4 + 6*√3 * l1 * y0 ^ 2 + √3 * l1 + 27 * lam * y0 ^ 4 + 36 * lam
          * y0 ^ 2 + 9 * lam)
        (0)
        (0)
        (-27 * l1 * y0 ^ 5 - 54 * l1 * y0 ^ 3 + 9 * l1 * y0 + 18*√3 * lR * y0 ^ 5 + 6*√3 * lR
          * y0 ^ 3 - 27*√3 * lam * y0 ^ 5 -
        72*√3 * lam * y0 ^ 3 - 21*√3 * lam * y0)
        (0)
        t) t := by
  have hfun : (fun s ↦ costateΛR₁₀ y0 l1 lR lam s) =
      strGen (√3 * y0) (18 * y0 ^ 4 + 6 * y0 ^ 2)
      (-12*√3 * l1 * y0 ^ 2 + 4*√3 * l1 - 36 * lam * y0 ^ 2 - 12 * lam)
      (-9*√3 * l1 * y0 ^ 4 + 6*√3 * l1 * y0 ^ 2 - 5*√3 * l1 + 18 * lR * y0 ^ 4 + 6 * lR
        * y0 ^ 2 - 27 * lam * y0 ^ 4 + 3 * lam)
      (9*√3 * l1 * y0 ^ 4 + 6*√3 * l1 * y0 ^ 2 + √3 * l1 + 27 * lam * y0 ^ 4 + 36 * lam
        * y0 ^ 2 + 9 * lam)
      (0)
      (0)
      (-27 * l1 * y0 ^ 5 - 54 * l1 * y0 ^ 3 + 9 * l1 * y0 + 18*√3 * lR * y0 ^ 5 + 6*√3 * lR
        * y0 ^ 3 - 27*√3 * lam * y0 ^ 5 -
      72*√3 * lam * y0 ^ 3 - 21*√3 * lam * y0)
      (0)
      := by
    funext s
    simp only [costateΛR₁₀, strGen]
    ring
  rw [hfun]
  exact str_hasDerivAt_gen _ _ _ _ _ _ _ _ _ t (by positivity)

/-- The right-hand side of the costate equation for `Λ_R` (`eqn:lamR`) with `P = [[p, q], [0, -p]]`,
`Λ₁ = [[m₀, m₁], [m₂, -m₀]]`, `Λ_R = [[a, b], [c, -a]]` and `X = Φ(x + iy)`. -/
private lemma str_costateRHS_eq (lam m0 m1 m2 a b c x y p q : ℝ)
    (hP : controlP (vertex 2) (Φ x y) = !![p, q; 0, -p]) :
    costateRHS lam !![m0, m1; m2, -m0] !![a, b; c, -a] (Φ x y) (vertex 2) =
      !![q * c - (2 * a * p + c * q) * (q / y) +
          ((-m1 - 3 / 2 * lam) / y + (x ^ 2 + y ^ 2) / y * (-m2 + 3 / 2 * lam)),
        2 * p * b - 2 * q * a -
          (2 * a * p + c * q) * (-2 * p * (x ^ 2 + y ^ 2) / y - 2 * q * x / y) +
          2 * (m0 * (x ^ 2 + y ^ 2) / y - (-m1 - 3 / 2 * lam) * x / y);
        -2 * p * c + (2 * a * p + c * q) * (2 * p / y) + 2 * ((-m2 + 3 / 2 * lam) * x / y + m0 / y),
        -(q * c - (2 * a * p + c * q) * (q / y) +
          ((-m1 - 3 / 2 * lam) / y + (x ^ 2 + y ^ 2) / y * (-m2 + 3 / 2 * lam)))] := by
  rw [costateRHS, hP]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [traceForm, J, Φ, Matrix.trace_fin_two] <;> ring

/-- Assemble a matrix derivative from its three independent entries. -/
private lemma str_hasDerivAtEntrywise_neg_diagonal {f g h : ℝ → ℝ} {a b c t : ℝ}
    (first : HasDerivAt f a t) (upper : HasDerivAt g b t) (lower : HasDerivAt h c t) :
    HasDerivAtEntrywise (fun s ↦ !![f s, g s; h s, -f s]) !![a, b; c, -a] t :=
  Matrix.hasDerivAtEntrywise_fin_two_iff.2 ⟨first, upper, lower, first.neg⟩

-- Match the factored denominator of the conjugated initial matrix before clearing fractions.
private lemma str_costate_common_denominators (y w : ℝ) :
    (18 * w ^ 2 * y ^ 4 + 6 * w ^ 2 * y ^ 2 = 6 * w ^ 2 * y ^ 2 * (3 * y ^ 2 + 1)) ∧
    ((18 * y ^ 4 + 6 * y ^ 2) * w ^ 2 = 6 * w ^ 2 * y ^ 2 * (3 * y ^ 2 + 1)) := by
  exact ⟨by ring, by ring⟩

/-- `costateΛR` solves the costate equation for `Λ_R` with control `e₃` along the `e₃`-trajectory,
with `Λ₁(t) = g(t)⁻¹ (l1 Λ₁₀) g(t)`, and has the initial value `lR [[0, y₀²], [1, 0]]`. -/
theorem costateΛR_solution (y0 l1 lR lam : ℝ) (hy0 : 0 < y0) (t : ℝ) :
    HasDerivAtEntrywise (costateΛR y0 l1 lR lam)
        (costateRHS lam ((segG y0 t)⁻¹ * (l1 • Λ₁₀ y0) * segG y0 t) (costateΛR y0 l1 lR lam t)
          (segX y0 t) (vertex 2)) t ∧
      costateΛR y0 l1 lR lam 0 = lR • !![0, y0 ^ 2; 1, 0] := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have hP := str_controlP_segX y0 t hy0
  rw [segX_eq y0 t hy0] at hP
  refine ⟨?_, ?_⟩
  · rw [str_Λ₁_eq y0 l1 t hy0, segX_eq y0 t hy0, costateΛR, strΛ₁W,
      str_costateRHS_eq _ _ _ _ _ _ _ _ _ _ _ hP]
    have hW := Real.exp_pos (√3 * y0 * t)
    apply str_hasDerivAtEntrywise_neg_diagonal
    · refine (str_00_hasDerivAt y0 l1 lR lam t hy0).congr_deriv ?_
      simp only [strGenDeriv, costateΛR₀₀, costateΛR₁₀]
      generalize Real.exp (√3 * y0 * t) = W at hW ⊢
      obtain ⟨diagonal, diagonalDerivative⟩ := str_costate_common_denominators y0 W
      simp only [diagonal, diagonalDerivative]
      field_simp
      grobner (abstractProof := false) [str_sqrt3_sq]
    · refine (str_01_hasDerivAt y0 l1 lR lam t hy0).congr_deriv ?_
      simp only [strGenDeriv, costateΛR₀₀, costateΛR₀₁, costateΛR₁₀]
      generalize Real.exp (√3 * y0 * t) = W at hW ⊢
      field_simp
      grind only =>
        tactic =>
          rename_i unequal
          apply unequal
          -- The difference of the cleared numerators is a multiple of √3 ^ 2 - 3.
          linear_combination -648 * (3 * y0 ^ 2 + 1) ^ 2 * (
            W ^ 5 * (3 * y0 ^ 2 + 1) ^ 2 *
              (l1 * ((√3) ^ 2 * y0 ^ 2 + 2) + lam * 3 * (√3) ^ 3 * y0 ^ 4) +
            W ^ 4 * (l1 * (-(27 * (√3) ^ 2 * y0 ^ 8) - 54 * (√3) ^ 2 * y0 ^ 6 -
                15 * (√3) ^ 2 * y0 ^ 4 - 54 * y0 ^ 4 - 60 * y0 ^ 2 - 22) +
              lR * 6 * (√3) ^ 3 * y0 ^ 6 * (3 * y0 ^ 2 + 1) -
              lam * 3 * √3 * y0 ^ 2 * (3 * y0 ^ 2 + 1) *
                (6 * (√3) ^ 2 * y0 ^ 4 + 8 * (√3) ^ 2 * y0 ^ 2 + 3 * y0 ^ 2 + 3)) +
            W ^ 3 * (l1 * (9 * √3 * t * y0 ^ 3 * ((√3) ^ 2 * y0 ^ 2 + 1) *
                (3 * y0 ^ 4 + 6 * y0 ^ 2 - 1) - 27 * (√3) ^ 2 * y0 ^ 6 -
                54 * (√3) ^ 2 * y0 ^ 4 - 15 * (√3) ^ 2 * y0 ^ 2 +
                54 * y0 ^ 4 + 108 * y0 ^ 2 + 62) -
              lR * 6 * √3 * y0 ^ 4 * (3 * y0 ^ 2 + 1) * ((√3) ^ 2 * y0 ^ 2 + 1) +
              lam * 3 * √3 * y0 ^ 2 * (3 * y0 ^ 2 + 1) *
                (3 * (√3) ^ 2 * y0 ^ 4 + 3 * (√3) ^ 2 * y0 ^ 2 + 3 * y0 ^ 2 - 7)) +
            W ^ 2 * (l1 * 2 * (9 * (√3) ^ 2 * y0 ^ 6 + 18 * (√3) ^ 2 * y0 ^ 4 +
                13 * (√3) ^ 2 * y0 ^ 2 - 9 * y0 ^ 4 - 42 * y0 ^ 2 - 37) -
              lR * 12 * (√3) ^ 2 * t * y0 ^ 5 * (3 * y0 ^ 2 + 1) +
              lam * 3 * √3 * y0 ^ 2 * (3 * y0 ^ 2 + 1) *
                (4 * (√3) ^ 2 * y0 ^ 2 + 6 * √3 * t * y0 ^ 3 + 14 * √3 * t * y0 +
                  3 * y0 ^ 2 + 13)) +
            W * (l1 * (36 * (√3) ^ 2 * y0 ^ 4 - 12 * (√3) ^ 2 * y0 ^ 2 -
                9 * √3 * t * y0 ^ 3 * (3 * y0 ^ 4 + 6 * y0 ^ 2 - 1) + 24 * y0 ^ 2 + 40) +
              lR * 6 * √3 * y0 ^ 4 * (3 * y0 ^ 2 + 1) -
              lam * 3 * √3 * y0 ^ 2 * (3 * y0 ^ 2 - 1) * (3 * y0 ^ 2 + 1)) -
            8 * l1 - lam * 12 * √3 * y0 ^ 2 * (3 * y0 ^ 2 + 1)) * str_sqrt3_sq
    · refine (str_10_hasDerivAt y0 l1 lR lam t hy0).congr_deriv ?_
      simp only [strGenDeriv, costateΛR₀₀, costateΛR₁₀]
      generalize Real.exp (√3 * y0 * t) = W at hW ⊢
      obtain ⟨diagonal, diagonalDerivative⟩ := str_costate_common_denominators y0 W
      simp only [diagonal, diagonalDerivative]
      field_simp
      grobner [str_sqrt3_sq]
  · have h0 : Real.exp (√3 * y0 * 0) = 1 := by simp
    simp only [costateΛR, costateΛR₀₀, costateΛR₀₁, costateΛR₁₀, h0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      Matrix.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
      field_simp <;> ring

end SmoothedPolygons
