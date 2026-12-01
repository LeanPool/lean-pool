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

public import LeanPool.SumOfSquares.Soundness
public import LeanPool.SumOfSquares.Toolkit.Distributions.Integral

/-!
# Soundness of anti-concentration certificates

An anti-concentration certificate for a measure `μ` on `ℝ^ι` at scale `δ` is a sum of squares `q`
in one variable with `{δ² - t² ≥ 0} ⊢ q(t) ≥ 1`, and a proof `{‖v‖² = 1} ⊢ E q(⟨X, v⟩) ≤ c` for
`X ∼ μ`, the form of the anti-concentration facts of this folder. It certifies
`μ {x | |⟨v, x⟩| ≤ δ} ≤ c` for every unit vector `v`, when `μ` is a finite measure on `ℝ^ι` with
`∫ ‖x‖^{2m} dμ < ∞` and `deg q ≤ 2m` (`SoS.AntiConcentration.measure_abs_sum_mul_le_le`).

For the Gaussian, `SoS.Gaussian.momentExpect_measureMoment_pi_gaussianReal` identifies the
Gaussian expectation with the moments of `N(0, 1)^ι`, and
`SoS.Gaussian.integrable_sum_sq_pow_pi_gaussianReal` gives the integrability; for a law `μ` on
`EuclideanSpace ℝ ι`, the facts use the moments of `μ.map WithLp.ofLp`.

**Proof sketch.** A proof is sound at every real point where its constraints hold
(`SoS.Derives.eval_nonneg`). At a unit vector `v`, the value of `E q(⟨X, v⟩)` is
`∫ q(⟨v, x⟩) dμ`, so `∫ q(⟨v, x⟩) dμ ≤ c`; as `q ≥ 0`, and `q(t) ≥ 1` for `|t| ≤ δ`, Markov's
inequality concludes.
-/

@[expose] public section

namespace SoS

open MvPolynomial MeasureTheory Finset

namespace AntiConcentration

variable {ι : Type*} [Fintype ι]

/-- Evaluating the coefficients of `q(⟨a, x⟩)` at a real point `a = v` gives `q(⟨v, x⟩)`. -/
private theorem eval_map_eval_aeval_pairing (v x : ι → ℝ) (q : MvPolynomial (Fin 1) ℝ) :
    eval x ((aeval (fun _ : Fin 1 ↦ (pairing : MvPolynomial ι (MvPolynomial ι ℝ))) q).map
      (eval v)) = eval (fun _ ↦ ∑ i, v i * x i) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp_all
  | mul_X p n hp => simp_all [pairing]

/-- A sum of squares `q` with `{δ² - t² ≥ 0} ⊢ q(t) ≥ 1` has `q(t) ≥ 1` for `|t| ≤ δ`. -/
private theorem one_le_eval_of_abs_le {δ Z : ℝ} {d k : ℕ} {q : MvPolynomial (Fin 1) ℝ}
    (h : Derives (System.ineqs {C (δ ^ 2) - X 0 ^ 2} : System (Fin 1)) d k Z (q - 1)) {t : ℝ}
    (ht : |t| ≤ δ) : 1 ≤ eval (fun _ ↦ t) q := by
  have := h.eval_nonneg (y := fun _ ↦ t) (fun p hp ↦ ?_) (by simp)
  · simpa using this
  · rw [System.ineq_ineqs, Set.mem_singleton_iff] at hp
    obtain ⟨h₁, h₂⟩ := abs_le.1 ht
    simp only [hp, map_sub, eval_C, map_pow, eval_X]
    nlinarith

/-- **Soundness of anti-concentration certificates**: let `μ` be a finite measure on `ℝ^ι` with
`∫ ‖x‖^{2m} dμ < ∞`, and `q` a sum of squares of degree at most `2m` with
`{δ² - t² ≥ 0} ⊢ q(t) ≥ 1` and `{‖v‖² = 1} ⊢ E q(⟨X, v⟩) ≤ c` for `X ∼ μ`. Then
`μ {x | |⟨v, x⟩| ≤ δ} ≤ c` for every `v` with `‖v‖² = 1`. -/
theorem measure_abs_sum_mul_le_le {μ : Measure (ι → ℝ)} [IsFiniteMeasure μ] {m : ℕ}
    (hint : Integrable (fun x ↦ (∑ i, x i ^ 2) ^ m) μ) {q : MvPolynomial (Fin 1) ℝ}
    (hqm : q.totalDegree ≤ 2 * m) (hq : IsSumSq q) {δ c Z₁ Z₂ : ℝ} {d D k₁ k₂ : ℕ}
    (h₁ : Derives (System.ineqs {C (δ ^ 2) - X 0 ^ 2} : System (Fin 1)) d k₁ Z₁ (q - 1))
    (h₂ : Derives (System.eqs {∑ i, X i ^ 2 - 1} : System ι) D k₂ Z₂
      (C c - momentExpect (measureMoment μ)
        (aeval (fun _ : Fin 1 ↦ (pairing : MvPolynomial ι (MvPolynomial ι ℝ))) q)))
    {v : ι → ℝ} (hv : ∑ i, v i ^ 2 = 1) :
    μ {x | |∑ i, v i * x i| ≤ δ} ≤ ENNReal.ofReal c := by
  set F := aeval (fun _ : Fin 1 ↦ (pairing : MvPolynomial ι (MvPolynomial ι ℝ))) q with hF
  set f : (ι → ℝ) → ℝ := fun x ↦ eval (fun _ ↦ ∑ i, v i * x i) q with hf
  have hmon : ∀ β ∈ F.support, Integrable (fun x ↦ ∏ i, x i ^ β i) μ := fun β hβ ↦
    integrable_monomial_of_integrable hint
      ((le_totalDegree hβ).trans ((totalDegree_aeval_pairing_le q).trans hqm))
  -- `E q(⟨X, v⟩) = ∫ q(⟨v, x⟩) dμ ≤ c`
  have hE : eval v (momentExpect (measureMoment μ) F) = ∫ x, f x ∂μ := by
    rw [eval_momentExpect_measureMoment v F hmon]
    exact integral_congr_ae (ae_of_all _ fun x ↦ eval_map_eval_aeval_pairing v x q)
  have hc : ∫ x, f x ∂μ ≤ c := by
    have := h₂.eval_nonneg (y := v) (by simp) (by simp [hv])
    rw [map_sub, eval_C, hE] at this
    linarith
  have hfint : Integrable f μ := by
    have hfG : f = fun x ↦ eval x (F.map (eval v)) :=
      funext fun x ↦ (eval_map_eval_aeval_pairing v x q).symm
    simp_rw [hfG, eval_eq']
    exact integrable_finsetSum _ fun β hβ ↦ (hmon β (support_map_subset _ _ hβ)).const_mul _
  have hf0 : 0 ≤ᵐ[μ] f := ae_of_all _ fun x ↦ (hq.map (eval _)).nonneg
  -- Markov's inequality
  have hsub : {x | |∑ i, v i * x i| ≤ δ} ⊆ {x | 1 ≤ f x} := fun x hx ↦
    one_le_eval_of_abs_le h₁ hx
  have hM := mul_meas_ge_le_integral_of_nonneg hf0 hfint 1
  rw [one_mul] at hM
  calc μ {x | |∑ i, v i * x i| ≤ δ} ≤ μ {x | 1 ≤ f x} := measure_mono hsub
    _ = ENNReal.ofReal (μ.real {x | 1 ≤ f x}) := (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal c := ENNReal.ofReal_le_ofReal (hM.trans hc)

end AntiConcentration

end SoS
