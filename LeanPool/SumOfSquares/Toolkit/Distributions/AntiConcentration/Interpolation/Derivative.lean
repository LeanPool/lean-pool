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

public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.Interpolation.Path
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The derivative of the Stein interpolation

Let `(H, r)` be a Stein pair of order `m` for `Y`, `q` a polynomial in one variable of degree at
most `m`, `L` a pseudo-expectation, and `F(ρ) = E L q(W_{ρ,μ}(v))`
(`SoS.AntiConcentration.interpValue`).

* `F(ρ) = Λ (q(W_ρ))` for the symbolic path `W_ρ` and the linear functional
  `Λ = L ∘ E_x ∘ E_g` of the moments of `Y` and the Gaussian moments
  (`SoS.AntiConcentration.Interp.expectFun`, `SoS.AntiConcentration.Interp.interpValue_eq`).
* `F(0) = E q(Z_μ)` for `Z_μ = ⟨μ, Y⟩ + √(1 - ‖μ‖²) G` (`SoS.AntiConcentration.interpValue_zero`),
  `F(1) = L E q(⟨Y, v⟩)` (`SoS.AntiConcentration.interpValue_one`), and `F` is continuous on
  `[0, 1]` (`SoS.AntiConcentration.continuousOn_interpValue`).
* **The derivative** (`SoS.AntiConcentration.hasDerivAt_interpValue`): for `‖μ‖ ≤ 1` and
  `0 < ρ < 1`,
  `F'(ρ) = E L [{ρ (v_barᵀ H v_bar - (1 - ‖μ‖²)) + v_barᵀ H μ} q''(W)] + E L [⟨r, v_bar⟩ q'(W)]`,
  `v_bar = v - μ`.

**Proof sketch.** By the chain rule along the path,
`F'(ρ) = Λ (q'(W_ρ) ∂_ρ W_ρ)` with `∂_ρ W_ρ = ⟨x, v⟩ - ⟨μ, x⟩ + c'(ρ) g`, `c(ρ)` the coefficient
of `g` (`SoS.AntiConcentration.Interp.hasDerivAt_interpValue_expectFun`), with no
differentiation under the integral. Gaussian integration by parts `E_g [g f] = E_g [∂_g f]`
(`SoS.AntiConcentration.Interp.expectFun_X_mul`) turns the `g`-part into
`c'(ρ) c(ρ) Λ (q''(W)) = -ρ (1 - ‖μ‖²) Λ (q''(W))`. The Stein identity for the test polynomials
`x ↦ E_g L [(vₐ - μₐ) q'(W)]`, of degree at most `m - 1`
(`SoS.AntiConcentration.Interp.integral_mul_eval_gAvg`), turns `Λ (⟨x, v - μ⟩ q'(W))` into
`E L [∑_{ab} H_{ab} (vₐ - μₐ)(ρ v_b + (1 - ρ) μ_b) q''(W)] + E L [⟨r, v_bar⟩ q'(W)]`, and
`∑_{ab} B_{ab} (vₐ - μₐ)(ρ v_b + (1 - ρ) μ_b) = ρ v_barᵀ B v_bar + v_barᵀ B μ`
(`SoS.AntiConcentration.Interp.weight_eq`).
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset Matrix MeasureTheory ProbabilityTheory

namespace AntiConcentration.Interp

open Conditioning

section Poly

variable {ι : Type*} [Fintype ι]

theorem centerSubst_linForm (μ c : ι → ℝ) :
    centerSubst μ (linForm c) = ∑ a, C (c a) * (X a - C (μ a)) := by
  simp [centerSubst, linForm, MvPolynomial.algebraMap_eq]

theorem centerSubst_quadForm (μ : ι → ℝ) (B : Matrix ι ι ℝ) :
    centerSubst μ (quadForm B) = ∑ a, ∑ b, C (B a b) * (X a - C (μ a)) * (X b - C (μ b)) := by
  simp [centerSubst, quadForm, MvPolynomial.algebraMap_eq]

/-- The weight of `q''(W)` in the derivative, as a combination of the entries of `B`. -/
theorem weight_eq (μ : ι → ℝ) (ρ : ℝ) (B : Matrix ι ι ℝ) :
    C ρ * (centerSubst μ (quadForm B) - C (1 - ∑ i, μ i ^ 2)) + centerSubst μ (linForm (B *ᵥ μ)) =
      ∑ a, ∑ b, C (B a b) * ((X a - C (μ a)) * (C ρ * X b + C ((1 - ρ) * μ b))) +
        C (-(ρ * (1 - ∑ i, μ i ^ 2))) * 1 := by
  rw [centerSubst_quadForm, centerSubst_linForm, mul_sub, sub_eq_add_neg, add_right_comm]
  congr 1
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, mulVec, dotProduct, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [map_sub, map_mul, map_one]
    ring
  · rw [mul_one, map_neg, map_mul]

end Poly

/-- Linearity of the integral for the assembly of the derivative. -/
theorem integral_assembly {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    {f : ι → ι → Ω → ℝ} {g : ι → Ω → ℝ} {h : Ω → ℝ} (hf : ∀ a b, Integrable (f a b) P)
    (hg : ∀ a, Integrable (g a) P) (hh : Integrable h P) (κ : ℝ) :
    ∫ ω, (∑ a, ∑ b, f a b ω + κ * h ω + ∑ a, g a ω) ∂P =
      ∑ a, (∫ ω, ∑ b, f a b ω ∂P + ∫ ω, g a ω ∂P) + κ * ∫ ω, h ω ∂P := by
  have h1 : Integrable (fun ω ↦ ∑ a, ∑ b, f a b ω) P :=
    integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hf a b
  have h2 : Integrable (fun ω ↦ κ * h ω) P := hh.const_mul κ
  have h3 : Integrable (fun ω ↦ ∑ a, ∑ b, f a b ω + κ * h ω) P := h1.add h2
  have h4 : Integrable (fun ω ↦ ∑ a, g a ω) P := integrable_finsetSum _ fun a _ ↦ hg a
  rw [integral_add h3 h4, integral_add h1 h2, integral_finsetSum _ fun a _ ↦
      integrable_finsetSum _ fun b _ ↦ hf a b, integral_finsetSum _ fun a _ ↦ hg a,
    integral_const_mul, Finset.sum_add_distrib]
  ring

section Main

/-- `p(C b) = C (p(b))` for a real polynomial `p` in one variable. -/
theorem aeval_C_const {σ R : Type*} [CommRing R] [Algebra ℝ R] (b : R)
    (p : MvPolynomial (Fin 1) ℝ) :
    aeval (fun _ ↦ (C b : MvPolynomial σ R)) p = C (aeval (fun _ ↦ b) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp]

variable {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]

/-- The functional `F ↦ L(E_x E_g F)`. -/
noncomputable def expectFun {ℓ : ℕ} (P : Measure Ω) (Y : Ω → ι → ℝ)
    (L : PseudoExpectation ι ℓ) :
    MvPolynomial (Fin 1) (MvPolynomial ι (MvPolynomial ι ℝ)) →ₗ[ℝ] ℝ where
  toFun F := L (momentExpect (measureMoment (P.map Y)) (Gaussian.expect F))
  map_add' F G := by rw [Gaussian.expect_add, momentExpect_add, map_add]
  map_smul' c F := by rw [Gaussian.expect_smul, momentExpect_smul, map_smul]; rfl

theorem expectFun_apply {ℓ : ℕ} (P : Measure Ω) (Y : Ω → ι → ℝ) (L : PseudoExpectation ι ℓ)
    (F : MvPolynomial (Fin 1) (MvPolynomial ι (MvPolynomial ι ℝ))) :
    expectFun P Y L F = L (momentExpect (measureMoment (P.map Y)) (Gaussian.expect F)) := rfl

theorem xDegLE_aeval_path (μ : ι → ℝ) (ρ : ℝ) (p : MvPolynomial (Fin 1) ℝ) :
    XDegLE p.totalDegree (aeval (fun _ ↦ path μ ρ) p) := by
  simpa using (xDegLE_path μ ρ).aeval p

theorem ev_aeval_path (μ x : ι → ℝ) (g ρ : ℝ) (p : MvPolynomial (Fin 1) ℝ) :
    ev x g (aeval (fun _ ↦ path μ ρ) p) = aeval (fun _ ↦ interpPoly ρ μ x g) p := by
  rw [comp_aeval_apply, ev_path]

variable [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ι → ℝ}
  {H : Ω → Matrix ι ι ℝ} {r : Ω → ι → ℝ} {m ℓ : ℕ} {q : MvPolynomial (Fin 1) ℝ}

theorem interpValue_eq (hY : SteinPair P Y H r m) (hq : q.totalDegree ≤ m)
    (L : PseudoExpectation ι ℓ) (μ : ι → ℝ) (ρ : ℝ) :
    interpValue P Y q L μ ρ = expectFun P Y L (1 * aeval (fun _ ↦ path μ ρ) q) := by
  have h := apply_momentExpect_expect hY L.toLinearMap ((xDegLE_aeval_path μ ρ q).mono (by omega))
  simp only [PseudoExpectation.coe_toLinearMap, ev_aeval_path] at h
  rw [one_mul, expectFun_apply, h, interpValue]

omit [DecidableEq ι] [IsProbabilityMeasure P] in
/-- Gaussian integration by parts for `F ↦ L(E_x E_g F)`. -/
theorem expectFun_X_mul (L : PseudoExpectation ι ℓ)
    (G : MvPolynomial (Fin 1) (MvPolynomial ι (MvPolynomial ι ℝ))) :
    expectFun P Y L (X 0 * G) = expectFun P Y L (pderiv 0 G) := by
  rw [expectFun_apply, expectFun_apply, Gaussian.expect_X_mul]

omit [Fintype ι] [DecidableEq ι] in
/-- The chain rule for `∂_g`. -/
theorem pderiv_aeval_const (W : MvPolynomial (Fin 1) (MvPolynomial ι (MvPolynomial ι ℝ)))
    (p : MvPolynomial (Fin 1) ℝ) :
    pderiv 0 (aeval (fun _ ↦ W) p) = aeval (fun _ ↦ W) (pderiv 0 p) * pderiv 0 W :=
  map_aeval_of_leibniz _ (fun a b ↦ map_add _ a b) (fun a b ↦ pderiv_mul)
    (fun r ↦ by rw [MvPolynomial.algebraMap_apply]; exact pderiv_C) W p

/-- The derivatives of the coefficients of the interpolation. -/
noncomputable def pathCoefDeriv (μ : ι → ℝ) (ρ : ℝ) : Fin 3 → ℝ :=
  ![1, -1, -(2 * ρ) / (2 * √(1 - ρ ^ 2)) * √(1 - ∑ i, μ i ^ 2)]

omit [DecidableEq ι] in
theorem hasDerivAt_pathCoef (μ : ι → ℝ) {ρ : ℝ} (hρ : ρ ^ 2 < 1) (i : Fin 3) :
    HasDerivAt (pathCoef μ i) (pathCoefDeriv μ ρ i) ρ := by
  fin_cases i
  · simpa [pathCoef, pathCoefDeriv] using hasDerivAt_id' ρ
  · simpa [pathCoef, pathCoefDeriv] using (hasDerivAt_id' ρ).const_sub 1
  · have h1 : HasDerivAt (fun x ↦ 1 - x ^ 2) (-(2 * ρ)) ρ := by
      simpa using (hasDerivAt_pow 2 ρ).const_sub 1
    simpa [pathCoef, pathCoefDeriv] using
      (HasDerivAt.sqrt h1 (by linarith)).mul_const (√(1 - ∑ i, μ i ^ 2))

/-- The derivative of `F`, before integration by parts. -/
theorem hasDerivAt_interpValue_expectFun (hY : SteinPair P Y H r m) (hq : q.totalDegree ≤ m)
    (L : PseudoExpectation ι ℓ) (μ : ι → ℝ) {ρ : ℝ} (hρ : ρ ^ 2 < 1) :
    HasDerivAt (interpValue P Y q L μ)
      (expectFun P Y L (aeval (fun _ ↦ path μ ρ) (pderiv 0 q) * (C pairing - C (xLin μ))) +
        pathCoefDeriv μ ρ 2 * pathCoef μ 2 ρ *
          expectFun P Y L (aeval (fun _ ↦ path μ ρ) (pderiv 0 (pderiv 0 q)))) ρ := by
  have hF : interpValue P Y q L μ = fun s ↦
      expectFun P Y L (1 * aeval (fun _ ↦ ∑ i, pathCoef μ i s • pathVec μ i) q) :=
    funext fun s ↦ interpValue_eq hY hq L μ s
  rw [hF]
  convert hasDerivAt_apply_mul_aeval (expectFun P Y L) (pathVec μ) (pathCoef μ)
    (pathCoefDeriv μ ρ) (hasDerivAt_pathCoef μ hρ) q 1 using 1
  have hsum : ∑ i, pathCoefDeriv μ ρ i • pathVec μ i =
      (C pairing - C (xLin μ)) + pathCoefDeriv μ ρ 2 • X 0 := by
    rw [Fin.sum_univ_three]
    simp only [pathCoefDeriv, pathVec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_smul, neg_one_smul,
      sub_eq_add_neg]
  rw [show (∑ i, pathCoef μ i ρ • pathVec μ i) = path μ ρ from rfl, one_mul, hsum, mul_add,
    map_add, mul_smul_comm, map_smul, smul_eq_mul, mul_comm _ (X 0), expectFun_X_mul,
    pderiv_aeval_const, pderiv_path,
    mul_comm (aeval (fun _ ↦ path μ ρ) (pderiv 0 (pderiv 0 q))), ← smul_eq_C_C_C_mul,
    map_smul, smul_eq_mul, ← mul_assoc]
  rfl

/-- The `x`-part of the derivative, as expectations against `Y`. -/
theorem expectFun_mul_pairing_sub (hY : SteinPair P Y H r m) (L : PseudoExpectation ι ℓ)
    (μ : ι → ℝ) {G : MvPolynomial (Fin 1) (MvPolynomial ι (MvPolynomial ι ℝ))} {d : ℕ}
    (hG : XDegLE d G) (hd : d + 1 ≤ 2 * m) :
    expectFun P Y L (G * (C pairing - C (xLin μ))) =
      ∑ a, ∫ ω, Y ω a * eval (Y ω) (gAvg L (X a - C (μ a)) G) ∂P := by
  have h1 : (C pairing - C (xLin μ) : MvPolynomial (Fin 1) (MvPolynomial ι (MvPolynomial ι ℝ))) =
      ∑ a, C (X a) * C (C (X a - C (μ a))) := by
    rw [pairing, xLin, ← C_sub, ← Finset.sum_sub_distrib, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← sub_mul, ← C_sub, map_mul, mul_comm]
  rw [h1, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hdeg : (X a * gAvg L (X a - C (μ a)) G).totalDegree ≤ 2 * m :=
    (totalDegree_mul _ _).trans (by
      rw [totalDegree_X]
      have := totalDegree_gAvg_le L (X a - C (μ a)) hG
      omega)
  rw [show G * (C (X a) * C (C (X a - C (μ a)))) = C (X a) * (C (C (X a - C (μ a))) * G) by ring,
    expectFun_apply, Gaussian.expect_C_mul, ← PseudoExpectation.coe_toLinearMap,
    ← momentExpect_coeffMap, coeffMap_X_mul]
  change momentExpect _ (X a * gAvg L (X a - C (μ a)) G) = _
  rw [← integral_eval_of_le hY hdeg]
  simp

omit [IsProbabilityMeasure P] in
/-- The Stein identity for the test polynomial `x ↦ E_g L [(vₐ - μₐ) q'(W)]`. -/
theorem integral_mul_eval_gAvg (hY : SteinPair P Y H r m) (L : PseudoExpectation ι ℓ)
    (μ : ι → ℝ) (ρ : ℝ) {p : MvPolynomial (Fin 1) ℝ} (hp : p.totalDegree + 1 ≤ m) (a : ι) :
    ∫ ω, Y ω a * eval (Y ω) (gAvg L (X a - C (μ a)) (aeval (fun _ ↦ path μ ρ) p)) ∂P =
      ∫ ω, ∑ b, H ω a b * eval (Y ω) (gAvg L ((X a - C (μ a)) * (C ρ * X b + C ((1 - ρ) * μ b)))
        (aeval (fun _ ↦ path μ ρ) (pderiv 0 p))) ∂P +
      ∫ ω, r ω a * eval (Y ω) (gAvg L (X a - C (μ a)) (aeval (fun _ ↦ path μ ρ) p)) ∂P := by
  rw [hY.stein _ ((Nat.add_le_add_right (totalDegree_gAvg_le L _ (xDegLE_aeval_path μ ρ p))
    1).trans hp) a]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ω ↦ Finset.sum_congr rfl fun b _ ↦ ?_)
  rw [pderiv_gAvg, coeffMap_xDeriv_aeval, coeffMap_xDeriv_path, gAvg_mul_C_C]

omit [DecidableEq ι] in
/-- The Gaussian average of the target integrand. -/
theorem integral_target (L : PseudoExpectation ι ℓ) (μ x : ι → ℝ) (ρ : ℝ) (B : Matrix ι ι ℝ)
    (c : ι → ℝ) (p : MvPolynomial (Fin 1) ℝ) :
    ∫ g, L ((C ρ * (centerSubst μ (quadForm B) - C (1 - ∑ i, μ i ^ 2)) +
        centerSubst μ (linForm (B *ᵥ μ))) *
          aeval (fun _ ↦ interpPoly ρ μ x g) (pderiv 0 (pderiv 0 p)) +
        centerSubst μ (linForm c) * aeval (fun _ ↦ interpPoly ρ μ x g) (pderiv 0 p))
        ∂gaussianReal 0 1 =
      ∑ a, ∑ b, B a b * eval x (gAvg L ((X a - C (μ a)) * (C ρ * X b + C ((1 - ρ) * μ b)))
        (aeval (fun _ ↦ path μ ρ) (pderiv 0 (pderiv 0 p)))) +
      -(ρ * (1 - ∑ i, μ i ^ 2)) *
        eval x (gAvg L 1 (aeval (fun _ ↦ path μ ρ) (pderiv 0 (pderiv 0 p)))) +
      ∑ a, c a * eval x (gAvg L (X a - C (μ a)) (aeval (fun _ ↦ path μ ρ) (pderiv 0 p))) := by
  set G₂ := aeval (fun _ ↦ path μ ρ) (pderiv 0 (pderiv 0 p))
  set G₁ := aeval (fun _ ↦ path μ ρ) (pderiv 0 p)
  have h : ∀ g, L ((C ρ * (centerSubst μ (quadForm B) - C (1 - ∑ i, μ i ^ 2)) +
        centerSubst μ (linForm (B *ᵥ μ))) *
          aeval (fun _ ↦ interpPoly ρ μ x g) (pderiv 0 (pderiv 0 p)) +
        centerSubst μ (linForm c) * aeval (fun _ ↦ interpPoly ρ μ x g) (pderiv 0 p)) =
      L ((∑ a, ∑ b, C (B a b) * ((X a - C (μ a)) * (C ρ * X b + C ((1 - ρ) * μ b))) +
        C (-(ρ * (1 - ∑ i, μ i ^ 2))) * 1) * ev x g G₂) +
      L ((∑ a, C (c a) * (X a - C (μ a))) * ev x g G₁) := by
    intro g
    rw [weight_eq, centerSubst_linForm, ev_aeval_path, ev_aeval_path, map_add]
  simp_rw [h]
  rw [integral_add (integrable_gAvg L _ G₂ x) (integrable_gAvg L _ G₁ x), ← eval_gAvg,
    ← eval_gAvg, gAvg_add, gAvg_sum, gAvg_C_mul, gAvg_sum]
  simp only [gAvg_sum, gAvg_C_mul, map_add, map_sum, smul_eval]

theorem expectFun_eq_integral (hY : SteinPair P Y H r m) (L : PseudoExpectation ι ℓ)
    {G : MvPolynomial (Fin 1) (MvPolynomial ι (MvPolynomial ι ℝ))} (hG : XDegLE (2 * m) G) :
    expectFun P Y L G = ∫ ω, eval (Y ω) (gAvg L 1 G) ∂P := by
  rw [integral_eval_of_le hY (totalDegree_gAvg_le L 1 hG), expectFun_apply,
    ← PseudoExpectation.coe_toLinearMap, ← momentExpect_coeffMap]
  simp [gAvg]

omit [DecidableEq ι] in
theorem pathCoefDeriv_mul_pathCoef (μ : ι → ℝ) {ρ : ℝ} (hρ : ρ ^ 2 < 1)
    (hμ : ∑ i, μ i ^ 2 ≤ 1) :
    pathCoefDeriv μ ρ 2 * pathCoef μ 2 ρ = -(ρ * (1 - ∑ i, μ i ^ 2)) := by
  have h1 : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 (by linarith)
  have h2 : √(1 - ∑ i, μ i ^ 2) ^ 2 = 1 - ∑ i, μ i ^ 2 := Real.sq_sqrt (by linarith)
  simp only [pathCoefDeriv, pathCoef, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  field_simp
  rw [h2]

theorem integrable_mul_eval_of_memLp (hY : SteinPair P Y H r m) {h : Ω → ℝ} (hh : MemLp h 2 P)
    {f : MvPolynomial ι ℝ} (hf : f.totalDegree ≤ m) :
    Integrable (fun ω ↦ h ω * eval (Y ω) f) P :=
  hh.integrable_mul (memLp_eval_of_le hY hf)

end Main

end AntiConcentration.Interp

namespace AntiConcentration

open Conditioning Interp

variable {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]

variable {P : Measure Ω} {Y : Ω → ι → ℝ} {H : Ω → Matrix ι ι ℝ} {r : Ω → ι → ℝ} {m ℓ : ℕ}
  {q : MvPolynomial (Fin 1) ℝ}

/-- `F(0) = E q(Z_μ)`. -/
theorem interpValue_zero (L : PseudoExpectation ι ℓ) (μ : ι → ℝ) :
    interpValue P Y q L μ 0 =
      ∫ ω, ∫ g, eval (fun _ ↦ ∑ i, μ i * Y ω i + √(1 - ∑ i, μ i ^ 2) * g) q
        ∂gaussianReal 0 1 ∂P := by
  have h : ∀ x g, interpPoly 0 μ x g = C (∑ i, μ i * x i + √(1 - ∑ i, μ i ^ 2) * g) := by
    intro x g
    simp [interpPoly, mul_comm]
  simp only [interpValue, h, aeval_C_const, PseudoExpectation.map_C]
  rfl

variable [DecidableEq ι]

/-- `F(1) = L E q(⟨Y, v⟩)`. -/
theorem interpValue_one [IsProbabilityMeasure P] (hY : SteinPair P Y H r m)
    (hq : q.totalDegree ≤ m) (L : PseudoExpectation ι ℓ) (μ : ι → ℝ) :
    interpValue P Y q L μ 1 = L (momentExpect (measureMoment (P.map Y))
      (aeval (fun _ : Fin 1 ↦ (pairing : MvPolynomial ι (MvPolynomial ι ℝ))) q)) := by
  have h : path μ 1 = C pairing := by
    simp [path, pathCoef, pathVec, Fin.sum_univ_three]
  rw [interpValue_eq hY hq L μ 1, one_mul, h, aeval_C_const, expectFun_apply, Gaussian.expect_C]

/-- `F` is continuous on `[0, 1]`. -/
theorem continuousOn_interpValue [IsProbabilityMeasure P] (hY : SteinPair P Y H r m)
    (hq : q.totalDegree ≤ m) (L : PseudoExpectation ι ℓ) (μ : ι → ℝ) :
    ContinuousOn (interpValue P Y q L μ) (Set.Icc 0 1) := by
  have hF : interpValue P Y q L μ = fun s ↦
      expectFun P Y L (1 * aeval (fun _ ↦ ∑ i, pathCoef μ i s • pathVec μ i) q) :=
    funext fun s ↦ interpValue_eq hY hq L μ s
  rw [hF]
  refine (continuous_apply_mul_aeval (expectFun P Y L) (pathVec μ) (pathCoef μ) (fun i ↦ ?_) q
    1).continuousOn
  fin_cases i
  · exact continuous_id'
  · exact continuous_const.sub continuous_id'
  · exact (continuous_const.sub (continuous_pow 2)).sqrt.mul continuous_const

/-- **The interpolation derivative**: for `0 < ρ < 1`,
`F'(ρ) = E L [{ρ (v_barᵀ H v_bar - (1 - ‖μ‖²)) + v_barᵀ H μ} q''(W)] + E L [⟨r, v_bar⟩ q'(W)]`,
`v_bar = v - μ`. -/
theorem hasDerivAt_interpValue [IsProbabilityMeasure P] (hY : SteinPair P Y H r m)
    (hq : q.totalDegree ≤ m) (L : PseudoExpectation ι ℓ) {μ : ι → ℝ}
    (hμ : ∑ i, μ i ^ 2 ≤ 1) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    HasDerivAt (interpValue P Y q L μ)
      (∫ ω, ∫ g, L ((C ρ * (centerSubst μ (quadForm (H ω)) - C (1 - ∑ i, μ i ^ 2)) +
            centerSubst μ (linForm (H ω *ᵥ μ))) *
              aeval (fun _ ↦ interpPoly ρ μ (Y ω) g) (pderiv 0 (pderiv 0 q)) +
          centerSubst μ (linForm (r ω)) * aeval (fun _ ↦ interpPoly ρ μ (Y ω) g) (pderiv 0 q))
        ∂gaussianReal 0 1 ∂P) ρ := by
  have hρ : ρ ^ 2 < 1 := by nlinarith
  have hD := hasDerivAt_interpValue_expectFun hY hq L μ hρ
  by_cases hq0 : pderiv 0 q = 0
  · convert hD using 1
    simp [hq0]
  have hd : (pderiv 0 q).totalDegree + 1 ≤ m := (totalDegree_pderiv_add_one_le hq0).trans hq
  have hd2 : (pderiv 0 (pderiv 0 q)).totalDegree ≤ m :=
    (totalDegree_pderiv_le 0 _).trans (by omega)
  convert hD using 1
  rw [expectFun_mul_pairing_sub hY L μ (xDegLE_aeval_path μ ρ _) (by omega),
    pathCoefDeriv_mul_pathCoef μ hρ hμ,
    expectFun_eq_integral hY L ((xDegLE_aeval_path μ ρ _).mono (by omega))]
  simp_rw [integral_mul_eval_gAvg hY L μ ρ hd]
  rw [integral_congr_ae (ae_of_all _ fun ω ↦ integral_target L μ (Y ω) ρ (H ω) (r ω) q)]
  exact integral_assembly (fun a b ↦ integrable_mul_eval_of_memLp hY (hY.memLp_H a b)
      ((totalDegree_gAvg_le L _ (xDegLE_aeval_path μ ρ _)).trans hd2))
    (fun a ↦ integrable_mul_eval_of_memLp hY (hY.memLp_r a)
      ((totalDegree_gAvg_le L _ (xDegLE_aeval_path μ ρ _)).trans (by omega)))
    (integrable_eval_of_le hY ((totalDegree_gAvg_le L _ (xDegLE_aeval_path μ ρ _)).trans
      (by omega))) _

end AntiConcentration

end SoS
