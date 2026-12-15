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

public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.SubgaussianStein
public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.Laplace
public import LeanPool.SumOfSquares.HyperbolicSecant

/-!
# Laplace majorant bounds from certified Poincaré moments

Let `Y` be a random vector in `ℝ^ι` on a probability space `(Ω, P)`, `G` a standard Gaussian
independent of `Y`, and `q` the Laplace box majorant (`SoS.AntiConcentration.laplaceMajorant`)
with scale `a > 0` and `0 < δ ≤ 1`; it is even
(`SoS.AntiConcentration.coeff_laplaceMajorant_of_odd`).
These are the derivative and endpoint bounds for `q` that `SoS.Derives.anti_concentration_of_stein`
needs.

* **Derivative bounds** (`SoS.AntiConcentration.derivBound_laplaceMajorant_of_sq_mul_le`): if the
  law of `(Y, G)` (`SoS.AntiConcentration.jointLaw`) has the certified moments of a Poincaré
  inequality with constant `c ≥ 1`, that is, `∏_{s=1}^j (1 + s²) c^j ‖a‖^{2j} - E ⟨a, (Y, G)⟩^{2j}`
  is a sum of squares in `a` (the form of `SoS.Derives.moment_le_of_poincare`) for `j ≤ m - r`,
  and `E ‖Y‖^{2m} < ∞`, `deg q ≤ m`, and `a² c ≤ 2^{-8}`, such as `a = 1/(16 √c)`, then the
  derivatives `q^{(r)}`, `r ≤ 2`, have the derivative bound `2^{14-3r} δ^{-r}`: `B₁ = 2^11/δ`,
  `B₂ = 2^8/δ²`.
* **The Laplace endpoint from the exponential envelope**
  (`SoS.AntiConcentration.endpointBound_laplaceMajorant_of_le_three_smul`): if every
  `Z_θ = ⟨θ, Y⟩ + √(1 - ‖θ‖²) G`, `‖θ‖ ≤ 1`, has law at most `3 e^{-|t|/32} dt`, then
  `E q(Z_θ) ≤ 3456 δ` for `0 < a ≤ 1/32` and `δ > 0`.

**Proof sketch.** *Derivatives*: by the envelope `|q^{(r)}(t)| ≤ 2^{12-3r} δ^{-r} e^{a|t|}`, the
scalar envelope (`Polynomial.sq_eval_le_of_abs_eval_le_exp_abs`) at the degree `m - r` of
`q^{(r)}`, `SoS.AntiConcentration.derivBound_of_envelope`, and
`SoS.AntiConcentration.integral_apply_interpPoly_pow_le`, it suffices that
`2 (2^{12-3r} δ^{-r})² ∑_{j ≤ m-r} (12a)^{2j} ∏_{s=1}^j (1 + s²) c^j 2^j/(2j)!` is at most
`(2^{14-3r} δ^{-r})²`. As `1 + s² ≤ s (2s - 1)` for `s ≥ 2`, `∏_{s=1}^j (1 + s²) ≤ 2 (2j)!/2^j`,
so with `w = 288 a² c ≤ 9/8` the sum is at most `4/(2 - w) ≤ 32/7 ≤ 8`. *Exponential envelope*:
`e^{-|t|/32} ≤ e^{-a|t|}` for `a ≤ 1/32`, so `E q(Z_θ) ≤ 3 ∫ q(t) e^{-a|t|} dt ≤ 3 · 1152 δ`.
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset MeasureTheory ProbabilityTheory
open scoped Nat

namespace AntiConcentration

namespace PoincareStein

/-! ### Constants -/

/-- `2^j ∏_{s=1}^j (1 + s²) ≤ 2 (2j)!`. -/
theorem two_pow_mul_prod_one_add_sq_le (j : ℕ) :
    2 ^ j * ∏ s ∈ Icc 1 j, (1 + (s : ℝ) ^ 2) ≤ 2 * ((2 * j)! : ℝ) := by
  rcases j with _ | j
  · norm_num
  induction j with
  | zero => norm_num [Nat.factorial]
  | succ j ih =>
    rw [prod_Icc_succ_top (by omega), show 2 * (j + 1 + 1) = 2 * (j + 1) + 1 + 1 by ring,
      Nat.factorial_succ, Nat.factorial_succ]
    push_cast at ih ⊢
    have h1 : 2 * (1 + ((j : ℝ) + 1 + 1) ^ 2) ≤
        (2 * ((j : ℝ) + 1) + 1 + 1) * (2 * ((j : ℝ) + 1) + 1) := by
      nlinarith
    rw [pow_succ]
    calc _ = 2 ^ (j + 1) * (∏ s ∈ Icc 1 (j + 1), (1 + (s : ℝ) ^ 2)) *
            (2 * (1 + ((j : ℝ) + 1 + 1) ^ 2)) := by ring
      _ ≤ 2 * ((2 * (j + 1))! : ℝ) * ((2 * ((j : ℝ) + 1) + 1 + 1) * (2 * ((j : ℝ) + 1) + 1)) :=
          mul_le_mul ih h1 (by positivity) (by positivity)
      _ = _ := by ring

/-- `∑_{j ≤ N} w^j ∏_{s=1}^j (1 + s²)/(2j)! ≤ 4/(2 - w)` for `0 ≤ w < 2`. -/
theorem sum_pow_mul_prod_div_le_of_lt_two {w : ℝ} (hw : 0 ≤ w) (hw2 : w < 2) (N : ℕ) :
    ∑ j ∈ range (N + 1), w ^ j * (∏ s ∈ Icc 1 j, (1 + (s : ℝ) ^ 2)) / (2 * j)! ≤
      4 / (2 - w) := by
  have hg := geom_sum_Ico_le_of_lt_one (x := w / 2) (by positivity) (by linarith)
    (m := 0) (n := N + 1)
  rw [← range_eq_Ico, pow_zero] at hg
  have e : 4 / (2 - w) = 2 * (1 / (1 - w / 2)) := by
    have : (2 : ℝ) - w ≠ 0 := by linarith
    field_simp
    ring
  rw [e]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg zero_le_two)
  rw [mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  rw [div_le_iff₀ (by positivity)]
  calc w ^ j * ∏ s ∈ Icc 1 j, (1 + (s : ℝ) ^ 2) =
        (w / 2) ^ j * (2 ^ j * ∏ s ∈ Icc 1 j, (1 + (s : ℝ) ^ 2)) := by
        rw [div_pow, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
    _ ≤ (w / 2) ^ j * (2 * (2 * j)!) :=
        mul_le_mul_of_nonneg_left (two_pow_mul_prod_one_add_sq_le j) (by positivity)
    _ = 2 * (w / 2) ^ j * (2 * j)! := by ring

private theorem mul_pow_div_mul_eq (K x c F Q : ℝ) (j : ℕ) :
    K * x ^ (2 * j) / F * (Q * c ^ j * 2 ^ j) = K * ((x ^ 2 * c * 2) ^ j * Q / F) := by
  rw [mul_pow, mul_pow, pow_mul]
  ring

/-- `p(t) e^{-a|t|}` is integrable on `ℝ` for `a > 0`. -/
theorem integrable_eval_mul_exp {a : ℝ} (ha : 0 < a) (p : MvPolynomial (Fin 1) ℝ) :
    Integrable fun t : ℝ ↦ eval (fun _ ↦ t) p * Real.exp (-(a * |t|)) := by
  simpa only [eval_const_uniqueAlgEquiv] using
    Real.integrable_eval_mul_exp_neg_mul_abs (uniqueAlgEquiv ℝ (Fin 1) p) ha

end PoincareStein

open PoincareStein

/-! ### The Laplace box majorant -/

/-- The Laplace box majorant is even: its odd coefficients vanish. -/
theorem coeff_laplaceMajorant_of_odd (a δ : ℝ) :
    ∀ n, Odd n → (laplaceMajorant a δ).coeff (Finsupp.single 0 n) = 0 := fun n hn ↦ by
  set f := uniqueAlgEquiv ℝ (Fin 1) (laplaceMajorant a δ)
  have hf : f.comp (Polynomial.C (-1) * Polynomial.X) = f := by
    refine Polynomial.funext fun t ↦ ?_
    rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      neg_one_mul, eval_const_uniqueAlgEquiv, eval_const_uniqueAlgEquiv]
    exact eval_neg_laplaceMajorant a δ fun _ ↦ t
  have h := congrArg (·.coeff n) hf
  simp only [Polynomial.comp_C_mul_X_coeff, hn.neg_one_pow, mul_neg, mul_one] at h
  have h0 : f.coeff n = 0 := by linarith
  rwa [coeff_uniqueAlgEquiv, Fin.default_eq_zero] at h0

/-! ### Derivative and endpoint bounds -/

section Bounds

variable {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Y : Ω → ι → ℝ} {c : ℝ}

/-- The derivative bound `B` for `q^{(r)}`, `r ≤ 2`, from `2 (2^{12-3r} δ^{-r})² S ≤ B²` for a
bound `S` on `∑_{j ≤ m-r} w^j ∏_{s=1}^j (1 + s²)/(2j)!`, `w = (12a)² c · 2`: the scalar envelope
against the certified moments. -/
private theorem derivBound_laplaceMajorant_of_weight [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hc : 0 ≤ c) {m : ℕ}
    (hYm : Integrable (fun ω ↦ (∑ i, Y ω i ^ 2) ^ m) P) {a δ B : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (haδ : a * δ ≤ 1) (hq : (laplaceMajorant a δ).totalDegree ≤ m) {r : ℕ} (hr : r ≤ 2)
    (hD : ∀ j ≤ m - r, IsSumSq (C ((∏ s ∈ Icc 1 j, (1 + (s : ℝ) ^ 2)) * c ^ j) *
      (∑ o, X o ^ 2) ^ j - momentExpect (measureMoment (jointLaw P Y)) (pairing ^ (2 * j))))
    {S : ℝ} (hS : ∑ j ∈ range (m - r + 1),
      ((12 * a) ^ 2 * c * 2) ^ j * (∏ s ∈ Icc 1 j, (1 + (s : ℝ) ^ 2)) / (2 * j)! ≤ S)
    (hB : 2 * (2 ^ (12 - 3 * r) / δ ^ r) ^ 2 * S ≤ B ^ 2) :
    DerivBound P Y ((pderiv 0)^[r] (laplaceMajorant a δ)) m B := by
  have hint := integrable_sum_sq_pow_of_le hY hYm (Nat.sub_le m r)
  have hdeg := (totalDegree_iterate_pderiv_le 0 r (laplaceMajorant a δ)).trans
    (Nat.sub_le_sub_right hq r)
  refine derivBound_of_envelope hY hint
    (c := fun j ↦ 2 * (2 ^ (12 - 3 * r) / δ ^ r) ^ 2 * (12 * a) ^ (2 * j) / (2 * j)!)
    (fun j _ ↦ by positivity) (Nat.sub_le m r) (fun t ↦ ?_)
    (integral_apply_interpPoly_pow_le hY hint (Nat.sub_le m r)
      (D := fun j ↦ (∏ s ∈ Icc 1 j, (1 + (s : ℝ) ^ 2)) * c ^ j)
      (fun j _ ↦ mul_nonneg (prod_nonneg fun _ _ ↦ by positivity) (by positivity)) hD) ?_
  · have h := Polynomial.sq_eval_le_of_abs_eval_le_exp_abs
      ((natDegree_uniqueAlgEquiv_le _).trans hdeg) ha.le
      (fun t ↦ (eval_const_uniqueAlgEquiv (σ := Fin 1) _ t).symm ▸
        abs_eval_iterate_pderiv_laplaceMajorant_le ha hδ haδ hr t) t
    rw [eval_const_uniqueAlgEquiv, mul_sum] at h
    exact h.trans_eq (sum_congr rfl fun j _ ↦ by ring)
  · have e : ∀ j, 2 * (2 ^ (12 - 3 * r) / δ ^ r) ^ 2 * (12 * a) ^ (2 * j) /
        (2 * j)! * ((∏ s ∈ Icc 1 j, (1 + (s : ℝ) ^ 2)) * c ^ j * 2 ^ j) =
        2 * (2 ^ (12 - 3 * r) / δ ^ r) ^ 2 *
          (((12 * a) ^ 2 * c * 2) ^ j * (∏ s ∈ Icc 1 j, (1 + (s : ℝ) ^ 2)) / (2 * j)!) :=
      fun j ↦ mul_pow_div_mul_eq _ _ _ _ _ j
    rw [sum_congr rfl fun j _ ↦ e j, ← mul_sum]
    have h3 : 0 ≤ 2 * (2 ^ (12 - 3 * r) / δ ^ r) ^ 2 := by positivity
    exact (mul_le_mul_of_nonneg_left hS h3).trans hB

/-- **Derivative bounds from certified Poincaré moments**: if the joint law of `(Y, G)` has
certified moments `∏_{s=1}^j (1 + s²) c^j ‖a‖^{2j} - E ⟨a, (Y, G)⟩^{2j}` (sums of squares in `a`)
for `j ≤ m - r`, with `c ≥ 1`, and `E ‖Y‖^{2m} < ∞`, then the derivatives `q^{(r)}`, `r ≤ 2`, of
the Laplace box majorant `q` with any scale `a > 0` with `a² c ≤ 2^{-8}` (such as
`a = 1/(16 √c)`) have the derivative bound `2^{14-3r} δ^{-r}`, for `0 < δ ≤ 1` and
`deg q ≤ m`. -/
theorem derivBound_laplaceMajorant_of_sq_mul_le [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hc : 1 ≤ c) {a : ℝ} (ha : 0 < a) (hac : a ^ 2 * c ≤ 1 / 256)
    {m : ℕ} (hYm : Integrable (fun ω ↦ (∑ i, Y ω i ^ 2) ^ m) P) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hq : (laplaceMajorant a δ).totalDegree ≤ m) {r : ℕ} (hr : r ≤ 2)
    (hD : ∀ j ≤ m - r, IsSumSq (C ((∏ s ∈ Icc 1 j, (1 + (s : ℝ) ^ 2)) * c ^ j) *
      (∑ o, X o ^ 2) ^ j - momentExpect (measureMoment (jointLaw P Y)) (pairing ^ (2 * j)))) :
    DerivBound P Y ((pderiv 0)^[r] (laplaceMajorant a δ)) m (2 ^ (14 - 3 * r) / δ ^ r) := by
  have hc0 : 0 ≤ c := by linarith
  have ha2 : a ^ 2 ≤ 1 / 256 := by nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.2 hc)]
  have ha1 : a ≤ 1 := by nlinarith
  have haδ : a * δ ≤ 1 := by nlinarith
  have hw : (12 * a) ^ 2 * c * 2 ≤ 9 / 8 := by nlinarith
  refine derivBound_laplaceMajorant_of_weight hY hc0 hYm ha hδ haδ hq hr hD
    (sum_pow_mul_prod_div_le_of_lt_two (by positivity) (by linarith) (m - r)) ?_
  have h2 : (2 : ℝ) ^ (14 - 3 * r) / δ ^ r = 4 * (2 ^ (12 - 3 * r) / δ ^ r) := by
    rw [show 14 - 3 * r = 12 - 3 * r + 2 by omega, pow_add]
    ring
  rw [h2]
  have h1 : 4 / (2 - (12 * a) ^ 2 * c * 2) ≤ 8 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (2 ^ (12 - 3 * r) / δ ^ r))]

/-- **The Laplace endpoint from the exponential envelope**: if every
`Z_θ = ⟨θ, Y⟩ + √(1 - ‖θ‖²) G`, `‖θ‖ ≤ 1`, has law at most `3 e^{-|t|/32} dt`, then
`E q(Z_θ) ≤ 3456 δ` for the Laplace box majorant `q` with `0 < a ≤ 1/32` and `δ > 0`. -/
theorem endpointBound_laplaceMajorant_of_le_three_smul [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P)
    (hν : ∀ θ : ι → ℝ, ∑ i, θ i ^ 2 ≤ 1 → endpointLaw P Y θ ≤
      ENNReal.ofReal 3 • volume.withDensity fun t ↦ ENNReal.ofReal (Real.exp (-|t| / 32)))
    {a δ : ℝ} (ha : 0 < a) (ha32 : a ≤ 1 / 32) (hδ : 0 < δ) :
    EndpointBound P Y (laplaceMajorant a δ) (3456 * δ) := fun θ hθ ↦ by
  have hq0 : ∀ t : ℝ, 0 ≤ eval (fun _ ↦ t) (laplaceMajorant a δ) := fun t ↦
    ((isSumSq_laplaceMajorant a δ).map (eval fun _ ↦ t)).nonneg
  have hcont : Continuous fun t : ℝ ↦ eval (fun _ ↦ t) (laplaceMajorant a δ) :=
    (continuous_eval _).comp (continuous_pi fun _ ↦ continuous_id)
  have hmeas : Measurable fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-|t| / 32)) := by fun_prop
  have hfin : ∀ᵐ t : ℝ, ENNReal.ofReal (Real.exp (-|t| / 32)) < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hexp : ∀ t : ℝ, (ENNReal.ofReal (Real.exp (-|t| / 32))).toReal =
      Real.exp (-(1 / 32 * |t|)) := fun t ↦ by
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
    congr 1
    ring
  have h32 := integrable_eval_mul_exp (a := 1 / 32) (by norm_num)
    (laplaceMajorant a δ)
  have hiρ : Integrable (fun t ↦ eval (fun _ ↦ t) (laplaceMajorant a δ))
      (volume.withDensity fun t ↦ ENNReal.ofReal (Real.exp (-|t| / 32))) := by
    rw [integrable_withDensity_iff_integrable_smul' hmeas hfin]
    simp_rw [hexp, smul_eq_mul]
    exact h32.congr (ae_of_all _ fun t ↦ mul_comm _ _)
  have hle := hν θ hθ
  rw [integral_integral_eq_integral_endpointLaw hY θ hcont
    ((hiρ.smul_measure ENNReal.ofReal_ne_top).mono_measure hle)]
  refine (integral_le_mul_integral_of_le_smul (by norm_num) hle hq0 hiρ).trans ?_
  rw [integral_withDensity_eq_integral_toReal_smul hmeas hfin]
  simp_rw [hexp, smul_eq_mul]
  have hmono : ∫ t, Real.exp (-(1 / 32 * |t|)) * eval (fun _ ↦ t) (laplaceMajorant a δ) ≤
      ∫ t, eval (fun _ ↦ t) (laplaceMajorant a δ) * Real.exp (-(a * |t|)) :=
    integral_mono (h32.congr (ae_of_all _ fun t ↦ mul_comm _ _))
      (integrable_eval_mul_exp ha _) fun t ↦ by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
          (by nlinarith [abs_nonneg t])) (hq0 t)
  have h := integral_laplaceMajorant_mul_exp_le ha hδ
  linarith

end Bounds

end AntiConcentration

end SoS
