/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.Interpolation.Expectation

/-!
# The symbolic interpolation path

* **Derivative along a linear path** (`SoS.AntiConcentration.Interp.hasDerivAt_apply_mul_aeval`):
  in an `ℝ`-algebra `A`, for `W(t) = ∑ᵢ αᵢ(t) eᵢ`, a linear `Λ : A → ℝ`, and a polynomial `p` in
  one variable, `(Λ (M p(W(t))))' = Λ (M p'(W) W')`; it is continuous when the `αᵢ` are
  (`SoS.AntiConcentration.Interp.continuous_apply_mul_aeval`), and an additive map with the
  Leibniz rule, zero on constants, has `d(p(W)) = p'(W) dW`
  (`SoS.AntiConcentration.Interp.map_aeval_of_leibniz`).
* **The path** (`SoS.AntiConcentration.Interp.path`):
  `W_ρ = ρ ⟨x, v⟩ + (1 - ρ) ⟨μ, x⟩ + √(1 - ρ²) √(1 - ‖μ‖²) g`, of degree one in `x`, evaluating
  to the interpolation `W_{ρ,μ}(v)` at `x` and `g` (`SoS.AntiConcentration.Interp.ev_path`).
  Its derivatives are `∂_{x_b} W = ρ v_b + (1 - ρ) μ_b`, coefficientwise
  (`SoS.AntiConcentration.Interp.coeffMap_xDeriv_path`), and
  `∂_g W = √(1 - ρ²) √(1 - ‖μ‖²)` (`SoS.AntiConcentration.Interp.pderiv_path`).
* **Gaussian averages** (`SoS.AntiConcentration.Interp.gAvg`): `x ↦ E_g L [P · G(x, g)]`, a
  real polynomial in `x`, equal to `∫ L (P G(x, g)) dN(0, 1)`
  (`SoS.AntiConcentration.Interp.eval_gAvg`), linear in `P`, of degree at most `d` when `G` has
  degree at most `d` in `x`, with `∂_{x_b} (gAvg L P G) = gAvg L P (∂_{x_b} G)`
  (`SoS.AntiConcentration.Interp.pderiv_gAvg`).

**Proof sketch.** The chain rules are by induction on `p` (constants, sums, `p · X`). The
coefficientwise `∂_{x_b}` satisfies the Leibniz rule, so the chain rule applies to it; it
commutes with `E_g` and with `coeffMap L`, which gives the derivative of Gaussian averages.
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset Matrix MeasureTheory ProbabilityTheory

namespace AntiConcentration.Interp

open Conditioning

section Path

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- **Derivative along a linear path**: for `W(t) = ∑ᵢ αᵢ(t) eᵢ` with `αᵢ'(t) = α'ᵢ`,
`(Λ (M p(W)))' = Λ (M p'(W) W')`. -/
theorem hasDerivAt_apply_mul_aeval (Λ : A →ₗ[ℝ] ℝ) {n : ℕ} (e : Fin n → A)
    (α : Fin n → ℝ → ℝ) (α' : Fin n → ℝ) {t : ℝ} (hα : ∀ i, HasDerivAt (α i) (α' i) t)
    (p : MvPolynomial (Fin 1) ℝ) (M : A) :
    HasDerivAt (fun s ↦ Λ (M * aeval (fun _ ↦ ∑ i, α i s • e i) p))
      (Λ (M * aeval (fun _ ↦ ∑ i, α i t • e i) (pderiv 0 p) * ∑ i, α' i • e i)) t := by
  induction p using MvPolynomial.induction_on generalizing M with
  | C a => simpa using hasDerivAt_const t (Λ (M * algebraMap ℝ A a))
  | add p q hp hq =>
    have e1 : (fun s ↦ Λ (M * aeval (fun _ ↦ ∑ i, α i s • e i) (p + q))) = fun s ↦
        Λ (M * aeval (fun _ ↦ ∑ i, α i s • e i) p) +
          Λ (M * aeval (fun _ ↦ ∑ i, α i s • e i) q) := by
      funext s; simp [mul_add]
    rw [e1]
    convert (hp M).add (hq M) using 1
    simp [mul_add, add_mul]
  | mul_X p j hp =>
    obtain rfl : j = 0 := Subsingleton.elim _ _
    have hsm : ∀ (c : Fin n → ℝ) (N : A), Λ (N * ∑ i, c i • e i) = ∑ i, c i * Λ (N * e i) := by
      intro c N
      simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul]
    have key : ∀ s, Λ (M * aeval (fun _ ↦ ∑ i, α i s • e i) (p * X 0)) =
        ∑ i, α i s * Λ (M * e i * aeval (fun _ ↦ ∑ i, α i s • e i) p) := by
      intro s
      rw [map_mul (aeval _) p (X 0), aeval_X, ← mul_assoc, hsm]
      exact Finset.sum_congr rfl fun i _ ↦ by ring_nf
    simp_rw [key]
    convert HasDerivAt.fun_sum fun i _ ↦ (hα i).fun_mul (hp (M * e i)) using 1
    set P := aeval (fun _ ↦ ∑ i, α i t • e i) p
    set P' := aeval (fun _ ↦ ∑ i, α i t • e i) (pderiv 0 p)
    set W' := ∑ i, α' i • e i
    have h1 : M * aeval (fun _ ↦ ∑ i, α i t • e i) (pderiv 0 (p * X 0)) * W' =
        M * P' * W' * ∑ i, α i t • e i + M * P * W' := by
      simp only [pderiv_mul, pderiv_X_self, mul_one, map_add, map_mul, aeval_X, P, P']
      ring
    rw [h1, map_add, hsm, Finset.sum_add_distrib, add_comm]
    congr 1
    · rw [hsm]
      exact Finset.sum_congr rfl fun i _ ↦ by ring_nf
    · exact Finset.sum_congr rfl fun i _ ↦ by ring_nf

/-- A linear functional of `M p(W(t))` is continuous along a continuous linear path
`W(t) = ∑ᵢ αᵢ(t) eᵢ`. -/
theorem continuous_apply_mul_aeval (Λ : A →ₗ[ℝ] ℝ) {n : ℕ} (e : Fin n → A)
    (α : Fin n → ℝ → ℝ) (hα : ∀ i, Continuous (α i)) (p : MvPolynomial (Fin 1) ℝ) (M : A) :
    Continuous fun s ↦ Λ (M * aeval (fun _ ↦ ∑ i, α i s • e i) p) := by
  induction p using MvPolynomial.induction_on generalizing M with
  | C a => simpa using continuous_const
  | add p q hp hq =>
    simp only [map_add, mul_add]
    exact (hp M).add (hq M)
  | mul_X p j hp =>
    obtain rfl : j = 0 := Subsingleton.elim _ _
    have key : ∀ s, Λ (M * aeval (fun _ ↦ ∑ i, α i s • e i) (p * X 0)) =
        ∑ i, α i s * Λ (M * e i * aeval (fun _ ↦ ∑ i, α i s • e i) p) := by
      intro s
      simp only [map_mul (aeval _) p (X 0), aeval_X, Finset.mul_sum, mul_smul_comm, map_sum,
        map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring_nf
    simp_rw [key]
    exact continuous_finsetSum _ fun i _ ↦ (hα i).mul (hp (M * e i))

/-- A derivation-like map satisfies the chain rule on `p(W)`. -/
theorem map_aeval_of_leibniz (d : A → A) (hadd : ∀ a b, d (a + b) = d a + d b)
    (hmul : ∀ a b, d (a * b) = d a * b + a * d b) (halg : ∀ r : ℝ, d (algebraMap ℝ A r) = 0)
    (W : A) (p : MvPolynomial (Fin 1) ℝ) :
    d (aeval (fun _ ↦ W) p) = aeval (fun _ ↦ W) (pderiv 0 p) * d W := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [halg]
  | add p q hp hq => rw [map_add, hadd, hp, hq, map_add, map_add, add_mul]
  | mul_X p j hp =>
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [map_mul, aeval_X, hmul, hp, pderiv_mul, pderiv_X_self, map_add, map_mul, aeval_X, mul_one]
    ring

end Path

section Path

variable {ι : Type*} [Fintype ι]

/-- The linear form `⟨μ, x⟩` in the variables `x`. -/
noncomputable def xLin (μ : ι → ℝ) : MvPolynomial ι (MvPolynomial ι ℝ) := ∑ i, C (C (μ i)) * X i

/-- The three directions of the symbolic interpolation: `⟨x, v⟩`, `⟨μ, x⟩`, and `g`. -/
noncomputable def pathVec (μ : ι → ℝ) :
    Fin 3 → MvPolynomial (Fin 1) (MvPolynomial ι (MvPolynomial ι ℝ)) :=
  ![C pairing, C (xLin μ), X 0]

/-- The coefficients `ρ`, `1 - ρ`, and `√(1 - ρ²) √(1 - ‖μ‖²)` of the interpolation. -/
noncomputable def pathCoef (μ : ι → ℝ) : Fin 3 → ℝ → ℝ :=
  ![fun ρ ↦ ρ, fun ρ ↦ 1 - ρ, fun ρ ↦ √(1 - ρ ^ 2) * √(1 - ∑ i, μ i ^ 2)]

/-- The symbolic interpolation `ρ ⟨x, v⟩ + (1 - ρ) ⟨μ, x⟩ + √(1 - ρ²) √(1 - ‖μ‖²) g`. -/
noncomputable def path (μ : ι → ℝ) (ρ : ℝ) :
    MvPolynomial (Fin 1) (MvPolynomial ι (MvPolynomial ι ℝ)) :=
  ∑ i, pathCoef μ i ρ • pathVec μ i

theorem ev_path (μ x : ι → ℝ) (g ρ : ℝ) : ev x g (path μ ρ) = interpPoly ρ μ x g := by
  have h1 : evX x pairing = ∑ i, C (x i) * X i :=
    (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, evX_C, evX_X, mul_comm])
  have h2 : evX x (xLin μ) = ∑ i, C (x i) * C (μ i) :=
    (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, evX_C, evX_X, mul_comm])
  rw [path, map_sum, Fin.sum_univ_three]
  simp only [map_smul, pathCoef, pathVec, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ev_C, ev_X, h1, h2, interpPoly]
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib, smul_eq_C_mul (C g), ← C_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [smul_eq_C_mul, map_mul, map_sub, map_one]
  ring

theorem xDegLE_path (μ : ι → ℝ) (ρ : ℝ) : XDegLE 1 (path μ ρ) := by
  refine XDegLE.sum _ fun i _ ↦ XDegLE.smul ?_ _
  fin_cases i
  · exact xDegLE_C totalDegree_pairing_le
  · exact xDegLE_C (totalDegree_finsetSum_le fun i _ ↦ (totalDegree_C_mul_le _ _).trans
      (totalDegree_X _).le)
  · exact xDegLE_X.mono zero_le_one

end Path

theorem smul_eq_C_C_C_mul {ι : Type*} (c : ℝ)
    (F : MvPolynomial (Fin 1) (MvPolynomial ι (MvPolynomial ι ℝ))) : c • F = C (C (C c)) * F := by
  rw [Algebra.smul_def, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_apply,
    MvPolynomial.algebraMap_eq]

section XDeriv

variable {ι : Type*}

/-- The partial derivative in `x_b`, as an `ℝ`-linear map. -/
noncomputable def xDeriv (b : ι) :
    MvPolynomial ι (MvPolynomial ι ℝ) →ₗ[ℝ] MvPolynomial ι (MvPolynomial ι ℝ) :=
  ((pderiv b).toLinearMap).restrictScalars ℝ

@[simp] theorem xDeriv_apply (b : ι) (K : MvPolynomial ι (MvPolynomial ι ℝ)) :
    xDeriv b K = pderiv b K := rfl

/-- The Leibniz rule for the coefficientwise derivative in `x_b`. -/
theorem coeffMap_xDeriv_mul (b : ι)
    (F F' : MvPolynomial (Fin 1) (MvPolynomial ι (MvPolynomial ι ℝ))) :
    coeffMap (xDeriv b) (F * F') = coeffMap (xDeriv b) F * F' + F * coeffMap (xDeriv b) F' := by
  refine MvPolynomial.ext _ _ fun s ↦ ?_
  have h : ∀ G G' : MvPolynomial (Fin 1) (MvPolynomial ι (MvPolynomial ι ℝ)),
      (G + G').coeff s = G.coeff s + G'.coeff s := fun _ _ ↦ by simp
  rw [h, coeff_coeffMap, coeff_mul, coeff_mul, coeff_mul, xDeriv_apply, map_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [pderiv_mul, coeff_coeffMap, coeff_coeffMap]
  rfl

theorem coeffMap_xDeriv_C (b : ι) (K : MvPolynomial ι (MvPolynomial ι ℝ)) :
    coeffMap (xDeriv b) (C K : MvPolynomial (Fin 1) _) = C (pderiv b K) := by
  ext s
  rw [coeff_coeffMap, coeff_C, coeff_C]
  split_ifs <;> simp

theorem coeffMap_xDeriv_X (b : ι) :
    coeffMap (xDeriv b) (X 0 : MvPolynomial (Fin 1) (MvPolynomial ι (MvPolynomial ι ℝ))) = 0 := by
  ext s
  rw [coeff_coeffMap, coeff_X]
  split_ifs <;> simp

/-- The chain rule for the coefficientwise derivative in `x_b`. -/
theorem coeffMap_xDeriv_aeval (b : ι) (W : MvPolynomial (Fin 1) (MvPolynomial ι (MvPolynomial ι ℝ)))
    (p : MvPolynomial (Fin 1) ℝ) :
    coeffMap (xDeriv b) (aeval (fun _ ↦ W) p) =
      aeval (fun _ ↦ W) (pderiv 0 p) * coeffMap (xDeriv b) W :=
  map_aeval_of_leibniz _ (coeffMap_add _) (coeffMap_xDeriv_mul b)
    (fun r ↦ by rw [MvPolynomial.algebraMap_apply, coeffMap_xDeriv_C, MvPolynomial.algebraMap_apply,
      pderiv_C, map_zero]) W p

theorem pderiv_xLin [Fintype ι] (μ : ι → ℝ) (b : ι) : pderiv b (xLin μ) = C (C (μ b)) := by
  classical
  simp [xLin, pderiv_X, Pi.single_apply]

/-- `∂_{x_b} W = ρ v_b + (1 - ρ) μ_b`. -/
theorem coeffMap_xDeriv_path [Fintype ι] (μ : ι → ℝ) (ρ : ℝ) (b : ι) :
    coeffMap (xDeriv b) (path μ ρ) = C (C (C ρ * X b + C ((1 - ρ) * μ b))) := by
  simp only [path, coeffMap_smul, coeffMap_add, Fin.sum_univ_three, pathVec, pathCoef,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, coeffMap_xDeriv_C, coeffMap_xDeriv_X, pderiv_pairing, pderiv_xLin,
    smul_zero, add_zero]
  rw [smul_eq_C_C_C_mul, smul_eq_C_C_C_mul]
  simp [C_mul]

/-- `∂_g W = √(1 - ρ²) √(1 - ‖μ‖²)`. -/
theorem pderiv_path [Fintype ι] (μ : ι → ℝ) (ρ : ℝ) :
    pderiv 0 (path μ ρ) = C (C (C (√(1 - ρ ^ 2) * √(1 - ∑ i, μ i ^ 2)))) := by
  simp only [path, Fin.sum_univ_three, pathVec, pathCoef, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    smul_eq_C_C_C_mul, map_add, pderiv_C_mul, pderiv_C, pderiv_X_self, mul_zero, zero_add,
    mul_one]

end XDeriv

section GAvg

variable {ι : Type*} {ℓ : ℕ}

/-- The Gaussian average `x ↦ E_g L [P · G(x, g)]`, a real polynomial in `x`. -/
noncomputable def gAvg (L : PseudoExpectation ι ℓ) (P : MvPolynomial ι ℝ)
    (G : MvPolynomial (Fin 1) (MvPolynomial ι (MvPolynomial ι ℝ))) : MvPolynomial ι ℝ :=
  coeffMap L.toLinearMap (Gaussian.expect (C (C P) * G))

variable (L : PseudoExpectation ι ℓ)

theorem eval_gAvg (P : MvPolynomial ι ℝ)
    (G : MvPolynomial (Fin 1) (MvPolynomial ι (MvPolynomial ι ℝ))) (x : ι → ℝ) :
    eval x (gAvg L P G) = ∫ g, L (P * ev x g G) ∂gaussianReal 0 1 := by
  rw [gAvg, eval_coeffMap_expect]
  simp

theorem integrable_gAvg (P : MvPolynomial ι ℝ)
    (G : MvPolynomial (Fin 1) (MvPolynomial ι (MvPolynomial ι ℝ))) (x : ι → ℝ) :
    Integrable (fun g ↦ L (P * ev x g G)) (gaussianReal 0 1) := by
  have h : ∀ g, L (P * ev x g G) = L.toLinearMap (ev x g (C (C P) * G)) := fun g ↦ by
    rw [map_mul (ev x g), ev_C, evX_C]
    rfl
  simp_rw [h]
  exact integrable_ev L.toLinearMap x (C (C P) * G)

theorem gAvg_add (P P' : MvPolynomial ι ℝ)
    (G : MvPolynomial (Fin 1) (MvPolynomial ι (MvPolynomial ι ℝ))) :
    gAvg L (P + P') G = gAvg L P G + gAvg L P' G := by
  simp [gAvg, add_mul, Gaussian.expect_add, coeffMap_add]

theorem gAvg_C_mul (c : ℝ) (P : MvPolynomial ι ℝ)
    (G : MvPolynomial (Fin 1) (MvPolynomial ι (MvPolynomial ι ℝ))) :
    gAvg L (C c * P) G = c • gAvg L P G := by
  rw [gAvg, gAvg, ← coeffMap_smul, ← Gaussian.expect_smul]
  congr 2
  rw [smul_eq_C_C_C_mul]
  simp [mul_assoc]

theorem gAvg_sum {κ : Type*} (t : Finset κ) (P : κ → MvPolynomial ι ℝ)
    (G : MvPolynomial (Fin 1) (MvPolynomial ι (MvPolynomial ι ℝ))) :
    gAvg L (∑ k ∈ t, P k) G = ∑ k ∈ t, gAvg L (P k) G := by
  simp [gAvg, Finset.sum_mul, Gaussian.expect_sum, coeffMap_sum]

theorem gAvg_mul_C_C (P w : MvPolynomial ι ℝ)
    (G : MvPolynomial (Fin 1) (MvPolynomial ι (MvPolynomial ι ℝ))) :
    gAvg L P (G * C (C w)) = gAvg L (P * w) G := by
  simp only [gAvg, map_mul]
  ring_nf

theorem totalDegree_gAvg_le {d : ℕ} (P : MvPolynomial ι ℝ)
    {G : MvPolynomial (Fin 1) (MvPolynomial ι (MvPolynomial ι ℝ))} (hG : XDegLE d G) :
    (gAvg L P G).totalDegree ≤ d :=
  (totalDegree_coeffMap_le _ _).trans (totalDegree_expect_le
    (by simpa using (xDegLE_C (S := MvPolynomial ι ℝ) (b := C P) (d := 0) (by simp)).mul hG))

theorem pderiv_gAvg (b : ι) (P : MvPolynomial ι ℝ)
    (G : MvPolynomial (Fin 1) (MvPolynomial ι (MvPolynomial ι ℝ))) :
    pderiv b (gAvg L P G) = gAvg L P (coeffMap (xDeriv b) G) := by
  rw [gAvg, gAvg, pderiv_coeffMap, ← xDeriv_apply, ← expect_coeffMap, coeffMap_xDeriv_mul,
    coeffMap_xDeriv_C, pderiv_C, map_zero, zero_mul, zero_add]

end GAvg

end AntiConcentration.Interp

end SoS
