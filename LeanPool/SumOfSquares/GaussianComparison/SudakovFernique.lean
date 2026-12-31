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

public import LeanPool.SumOfSquares.GaussianComparison.Basic
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic

/-!
# The Sudakov–Fernique inequality

For centered Gaussian vectors `U = (⟨φ i, g⟩)_{i ∈ I}` and `V = (⟨ψ i, g'⟩)_{i ∈ I}` whose
increments satisfy `E (Vᵢ - Vⱼ)² ≤ E (Uᵢ - Uⱼ)²`, `E maxᵢ Vᵢ ≤ E maxᵢ Uᵢ`
(`ProbabilityTheory.integral_sup'_le_of_gaussDistSq_le`).

**Proof.** Take `U` and `V` independent, `Z_θ = cos θ U + sin θ V`, and the smooth maximum
`f_β(x) = β⁻¹ log ∑ᵢ e^{β xᵢ}`, with `∇² f_β = β (diag q - q qᵀ)` for the softmax weights `q`.
Gaussian integration by parts in each coordinate of `g` and `g'` gives
`d/dθ E f_β(Z_θ) = (β/2) sin θ cos θ ∑ᵢⱼ E[qᵢ qⱼ](E (Vᵢ - Vⱼ)² - E (Uᵢ - Uⱼ)²) ≤ 0` on
`[0, π/2]`, so `E f_β(V) ≤ E f_β(U)`; and `max ≤ f_β ≤ max + log |I| / β` for every `β > 0`.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Finset Matrix Real

/-! ### The smooth maximum -/

section SmoothMax

variable {I : Type*} [Fintype I]

/-- The smooth maximum `β⁻¹ log ∑ᵢ e^{β zᵢ}`. -/
private noncomputable def smax (β : ℝ) (z : I → ℝ) : ℝ := β⁻¹ * Real.log (∑ i, exp (β * z i))

/-- The softmax weights `e^{β zᵢ} / ∑ₖ e^{β zₖ}`, the gradient of `smax β`. -/
private noncomputable def soft (β : ℝ) (z : I → ℝ) (i : I) : ℝ :=
  exp (β * z i) / ∑ k, exp (β * z k)

private theorem hasDerivAt_sum_exp (β : ℝ) {z : ℝ → I → ℝ} {z' : I → ℝ} {t : ℝ}
    (hz : ∀ k, HasDerivAt (fun s ↦ z s k) (z' k) t) :
    HasDerivAt (fun s ↦ ∑ k, exp (β * z s k)) (β * ∑ k, exp (β * z t k) * z' k) t := by
  rw [mul_sum]
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  convert ((hz k).const_mul β).exp using 1
  ring

private theorem sum_soft_mul (β : ℝ) (z w : I → ℝ) :
    ∑ k, soft β z k * w k = (∑ k, exp (β * z k) * w k) / ∑ k, exp (β * z k) := by
  simp only [soft, div_mul_eq_mul_div, sum_div]

variable [Nonempty I]

private theorem sum_exp_pos (β : ℝ) (z : I → ℝ) : 0 < ∑ k, exp (β * z k) :=
  sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty

private theorem soft_nonneg (β : ℝ) (z : I → ℝ) (i : I) : 0 ≤ soft β z i :=
  div_nonneg (exp_pos _).le (sum_exp_pos β z).le

private theorem soft_le_one (β : ℝ) (z : I → ℝ) (i : I) : soft β z i ≤ 1 :=
  div_le_one_of_le₀ (single_le_sum (f := fun k ↦ exp (β * z k)) (fun _ _ ↦ (exp_pos _).le)
    (mem_univ i)) (sum_exp_pos β z).le

private theorem sum_soft (β : ℝ) (z : I → ℝ) : ∑ i, soft β z i = 1 := by
  simp_rw [soft, ← sum_div]
  exact div_self (sum_exp_pos β z).ne'

private theorem sup'_le_smax {β : ℝ} (hβ : 0 < β) (z : I → ℝ) :
    univ.sup' univ_nonempty z ≤ smax β z := by
  obtain ⟨i, -, hi⟩ := exists_max_image univ z univ_nonempty
  have hmax : univ.sup' univ_nonempty z = z i :=
    le_antisymm (sup'_le _ _ fun j _ ↦ hi j (mem_univ j)) (le_sup' z (mem_univ i))
  rw [hmax, smax, le_inv_mul_iff₀ hβ, ← Real.log_exp (β * z i)]
  exact Real.log_le_log (exp_pos _)
    (single_le_sum (f := fun k ↦ exp (β * z k)) (fun _ _ ↦ (exp_pos _).le) (mem_univ i))

private theorem smax_le {β : ℝ} (hβ : 0 < β) (z : I → ℝ) :
    smax β z ≤ univ.sup' univ_nonempty z + Real.log (Fintype.card I) / β := by
  set M := univ.sup' univ_nonempty z
  have h : ∑ k, exp (β * z k) ≤ Fintype.card I * exp (β * M) := by
    calc ∑ k, exp (β * z k) ≤ ∑ _k : I, exp (β * M) :=
          sum_le_sum fun k _ ↦ exp_le_exp.2
            (mul_le_mul_of_nonneg_left (le_sup' z (mem_univ k)) hβ.le)
      _ = _ := by simp [sum_const, card_univ, nsmul_eq_mul]
  have hlog := Real.log_le_log (sum_exp_pos β z) h
  rw [Real.log_mul (by simp) (exp_pos _).ne', Real.log_exp] at hlog
  calc smax β z ≤ β⁻¹ * (Real.log (Fintype.card I) + β * M) :=
        mul_le_mul_of_nonneg_left hlog (inv_nonneg.2 hβ.le)
    _ = M + Real.log (Fintype.card I) / β := by
        field_simp
        ring


/-- The derivative of the smooth maximum along a curve: `(smax β ∘ z)' = ∑ₖ softₖ zₖ'`. -/
private theorem hasDerivAt_smax {β : ℝ} (hβ : β ≠ 0) {z : ℝ → I → ℝ} {z' : I → ℝ} {t : ℝ}
    (hz : ∀ k, HasDerivAt (fun s ↦ z s k) (z' k) t) :
    HasDerivAt (fun s ↦ smax β (z s)) (∑ k, soft β (z t) k * z' k) t := by
  have hfun : (fun s ↦ smax β (z s)) = fun s ↦ β⁻¹ * Real.log (∑ k, exp (β * z s k)) := rfl
  rw [hfun]
  convert ((hasDerivAt_sum_exp β hz).log (sum_exp_pos β (z t)).ne').const_mul β⁻¹ using 1
  rw [sum_soft_mul]
  field_simp

/-- The derivative of a softmax weight along a curve:
`(softᵢ ∘ z)' = β softᵢ (zᵢ' - ∑ₖ softₖ zₖ')`. -/
private theorem hasDerivAt_soft (β : ℝ) {z : ℝ → I → ℝ} {z' : I → ℝ} {t : ℝ}
    (hz : ∀ k, HasDerivAt (fun s ↦ z s k) (z' k) t) (i : I) :
    HasDerivAt (fun s ↦ soft β (z s) i)
      (β * soft β (z t) i * (z' i - ∑ k, soft β (z t) k * z' k)) t := by
  have hN : HasDerivAt (fun s ↦ exp (β * z s i)) (exp (β * z t i) * (β * z' i)) t :=
    ((hz i).const_mul β).exp
  have hfun : (fun s ↦ soft β (z s) i) =
      (fun s ↦ exp (β * z s i)) / fun s ↦ ∑ k, exp (β * z s k) := rfl
  rw [hfun]
  convert hN.div (hasDerivAt_sum_exp β hz) (sum_exp_pos β (z t)).ne' using 1
  rw [sum_soft_mul, soft]
  have := (sum_exp_pos β (z t)).ne'
  field_simp

private theorem continuous_smax (β : ℝ) : Continuous (smax (I := I) β) :=
  continuous_const.mul (Continuous.log (continuous_finsetSum _ fun k _ ↦
    (continuous_const.mul (continuous_apply k)).rexp) fun z ↦ (sum_exp_pos β z).ne')

private theorem continuous_soft (β : ℝ) (i : I) : Continuous fun z : I → ℝ ↦ soft β z i :=
  ((continuous_const.mul (continuous_apply i)).rexp).div (continuous_finsetSum _ fun k _ ↦
    (continuous_const.mul (continuous_apply k)).rexp) fun z ↦ (sum_exp_pos β z).ne'

end SmoothMax

/-! ### Gaussian integration by parts in one coordinate -/

section Stein

variable {R : Type*} [Fintype R]

variable [DecidableEq R]

omit [Fintype R] in
private theorem measurable_update_prod (r : R) :
    Measurable fun p : ℝ × (R → ℝ) ↦ Function.update p.2 r p.1 :=
  measurable_update'.comp measurable_swap

/-- `N(0, 1)^R` is the law of `update y r t` for independent `t ~ N(0, 1)` and `y ~ N(0, 1)^R`. -/
private theorem map_update_prod (r : R) :
    ((gaussianReal 0 1).prod (gaussianPi R)).map (fun p ↦ Function.update p.2 r p.1) =
      gaussianPi R := by
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_update_prod r) (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : ℝ × (R → ℝ) ↦ Function.update p.2 r p.1) ⁻¹' Set.univ.pi s =
      s r ×ˢ Set.univ.pi (Function.update s r Set.univ) := by
    ext ⟨t, y⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h r, fun i ↦ ?_⟩
      by_cases hi : i = r
      · subst hi
        simp
      · simpa [Function.update_of_ne hi] using h i
    · rintro ⟨ht, hy⟩ i
      by_cases hi : i = r
      · subst hi
        simpa using ht
      · simpa [Function.update_of_ne hi] using hy i
  rw [hpre, Measure.prod_prod, gaussianPi, Measure.pi_pi,
    ← mul_prod_erase univ (fun i ↦ gaussianReal 0 1 (Function.update s r Set.univ i))
      (mem_univ r), ← mul_prod_erase univ (fun i ↦ gaussianReal 0 1 (s i)) (mem_univ r),
    Function.update_self, measure_univ, one_mul]
  congr 1
  exact prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (ne_of_mem_erase hi)]

/-- Integrals against `N(0, 1)^R` can be computed by first integrating out coordinate `r`. -/
private theorem integral_eq_integral_update (r : R) {G : (R → ℝ) → ℝ}
    (hG : Integrable G (gaussianPi R)) :
    ∫ x, G x ∂gaussianPi R =
      ∫ y, ∫ t, G (Function.update y r t) ∂gaussianReal 0 1 ∂gaussianPi R := by
  have hm := measurable_update_prod (R := R) r
  have hGm : AEStronglyMeasurable G (((gaussianReal 0 1).prod (gaussianPi R)).map
      fun p ↦ Function.update p.2 r p.1) := by
    rw [map_update_prod]
    exact hG.1
  conv_lhs => rw [← map_update_prod r]
  rw [integral_map hm.aemeasurable hGm]
  refine integral_prod_symm (fun p : ℝ × (R → ℝ) ↦ G (Function.update p.2 r p.1)) ?_
  exact (integrable_map_measure hGm hm.aemeasurable).1 (by rwa [map_update_prod])

omit [DecidableEq R] in
private theorem integrable_mul_eval (r : R) {G : (R → ℝ) → ℝ} {C : ℝ} (hG : Continuous G)
    (hGb : ∀ x, |G x| ≤ C) : Integrable (fun x : R → ℝ ↦ x r * G x) (gaussianPi R) :=
  ((integrable_eval_gaussianPi r).abs.mul_const C).mono'
    ((continuous_apply r).mul hG).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hGb x) (abs_nonneg _))

/-- **Gaussian integration by parts in coordinate `r`**: `E[x_r G(x)] = E[∂_r G(x)]` for a
bounded continuous `G` whose partial derivative `G'` in `x_r` is bounded and continuous. -/
private theorem integral_mul_eval_eq (r : R) {G G' : (R → ℝ) → ℝ} {C C' : ℝ}
    (hG : Continuous G) (hG' : Continuous G') (hGb : ∀ x, |G x| ≤ C) (hG'b : ∀ x, |G' x| ≤ C')
    (hd : ∀ y t, HasDerivAt (fun t ↦ G (Function.update y r t)) (G' (Function.update y r t)) t) :
    ∫ x, x r * G x ∂gaussianPi R = ∫ x, G' x ∂gaussianPi R := by
  have hi1 := integrable_mul_eval r hG hGb
  have hi2 : Integrable G' (gaussianPi R) :=
    Integrable.of_bound hG'.aestronglyMeasurable C' (ae_of_all _ fun x ↦ hG'b x)
  rw [integral_eq_integral_update r hi1, integral_eq_integral_update r hi2]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [Function.update_self]
  have hu : Continuous fun t : ℝ ↦ Function.update y r t := continuous_const.update r continuous_id
  have hderiv : deriv (fun t ↦ G (Function.update y r t)) = fun t ↦ G' (Function.update y r t) :=
    funext fun t ↦ (hd y t).deriv
  have h := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal
    (fun t ↦ G (Function.update y r t)) (fun t ↦ (hd y t).differentiableAt) ?_ ?_
  · rwa [hderiv] at h
  · have hid : Integrable (fun t : ℝ ↦ t) (gaussianReal 0 1) :=
      memLp_one_iff_integrable.1 (memLp_id_gaussianReal (μ := 0) (v := 1) 1)
    refine (hid.abs.mul_const C).mono' (continuous_id.mul (hG.comp hu)).aestronglyMeasurable
      (ae_of_all _ fun t ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hGb _) (abs_nonneg _)
  · rw [hderiv]
    exact Integrable.of_bound (hG'.comp hu).aestronglyMeasurable C' (ae_of_all _ fun t ↦ hG'b _)

end Stein

/-! ### Gaussian interpolation -/

section Interpolation

variable {I R : Type*} (a b : I → R → ℝ)

/-- The interpolating vectors `cos θ aᵢ + sin θ bᵢ`. -/
private noncomputable def cv (θ : ℝ) (i : I) (r : R) : ℝ := cos θ * a i r + sin θ * b i r

/-- The derivatives `-sin θ aᵢ + cos θ bᵢ` of the interpolating vectors. -/
private noncomputable def dcv (θ : ℝ) (i : I) (r : R) : ℝ := -sin θ * a i r + cos θ * b i r

private theorem abs_cv_le (θ : ℝ) (i : I) (r : R) : |cv a b θ i r| ≤ |a i r| + |b i r| := by
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;>
    exact mul_le_of_le_one_left (abs_nonneg _) (by simp [abs_cos_le_one, abs_sin_le_one])

private theorem abs_dcv_le (θ : ℝ) (i : I) (r : R) : |dcv a b θ i r| ≤ |a i r| + |b i r| := by
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;>
    exact mul_le_of_le_one_left (abs_nonneg _) (by simp [abs_cos_le_one, abs_sin_le_one])

variable [Fintype R]

/-- The interpolated process `Z_θ = (⟨cos θ aᵢ + sin θ bᵢ, x⟩)ᵢ`. -/
private noncomputable def zt (θ : ℝ) (x : R → ℝ) (i : I) : ℝ := cv a b θ i ⬝ᵥ x

private theorem hasDerivAt_zt (x : R → ℝ) (θ : ℝ) (i : I) :
    HasDerivAt (fun θ ↦ zt a b θ x i) (dcv a b θ i ⬝ᵥ x) θ := by
  simp only [zt, cv, dcv, dotProduct]
  exact HasDerivAt.fun_sum fun r _ ↦ (((hasDerivAt_cos θ).mul_const (a i r)).add
    ((hasDerivAt_sin θ).mul_const (b i r))).mul_const (x r)

private theorem continuous_dotProduct (v : R → ℝ) : Continuous fun x : R → ℝ ↦ v ⬝ᵥ x :=
  continuous_finsetSum _ fun r _ ↦ continuous_const.mul (continuous_apply r)

private theorem continuous_zt (θ : ℝ) : Continuous (zt a b θ) :=
  continuous_pi fun _ ↦ continuous_dotProduct _

omit [Fintype R] in
/-- `t ↦ ⟨v, update y r t⟩` has derivative `v r`. -/
private theorem hasDerivAt_dotProduct_update [Fintype R] [DecidableEq R] (v y : R → ℝ) (r : R)
    (t : ℝ) : HasDerivAt (fun t ↦ v ⬝ᵥ Function.update y r t) (v r) t := by
  have h := hasDerivAt_pi.1 (hasDerivAt_update y r t)
  convert HasDerivAt.fun_sum (u := univ) fun s _ ↦ (h s).const_mul (v s) using 1
  · rfl
  · simp [Pi.single_apply]

variable [Fintype I]

/-- The algebra behind Sudakov–Fernique: for weights `q`,
`∑ᵣ ∑ₖ qₖ (wₖᵣ - ∑ₗ qₗ wₗᵣ) uₖᵣ = ½ ∑ₖ ∑ₗ qₖ qₗ ⟨uₖ - uₗ, wₖ - wₗ⟩`, which is `≤ 0` when every
`⟨uₖ - uₗ, wₖ - wₗ⟩ ≤ 0`. -/
private theorem sum_sum_mul_sub_nonpos {q : I → ℝ} (hq0 : ∀ k, 0 ≤ q k) (hq1 : ∑ k, q k = 1)
    {u w : I → R → ℝ} (h : ∀ k l, ∑ r, (u k r - u l r) * (w k r - w l r) ≤ 0) :
    ∑ r, ∑ k, q k * (w k r - ∑ l, q l * w l r) * u k r ≤ 0 := by
  have hA : ∀ k r, w k r - ∑ l, q l * w l r = ∑ l, q l * (w k r - w l r) := fun k r ↦ by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hq1, one_mul]
  have hB : ∑ r, ∑ k, q k * (w k r - ∑ l, q l * w l r) * u k r =
      ∑ k, ∑ l, q k * q l * ∑ r, u k r * (w k r - w l r) := by
    rw [sum_comm]
    refine sum_congr rfl fun k _ ↦ ?_
    simp_rw [hA, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun l _ ↦ sum_congr rfl fun r _ ↦ by ring
  have hC : ∑ k, ∑ l, q k * q l * ∑ r, u l r * (w l r - w k r) =
      ∑ k, ∑ l, q k * q l * ∑ r, u k r * (w k r - w l r) := by
    rw [sum_comm]
    exact sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ by ring
  have hD : ∑ k, ∑ l, q k * q l * ∑ r, (u k r - u l r) * (w k r - w l r) =
      ∑ k, ∑ l, q k * q l * ∑ r, u k r * (w k r - w l r) +
        ∑ k, ∑ l, q k * q l * ∑ r, u l r * (w l r - w k r) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [← mul_add, ← sum_add_distrib]
    exact congrArg _ (sum_congr rfl fun r _ ↦ by ring)
  have hnp : ∑ k, ∑ l, q k * q l * ∑ r, (u k r - u l r) * (w k r - w l r) ≤ 0 :=
    sum_nonpos fun k _ ↦ sum_nonpos fun l _ ↦
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hq0 k) (hq0 l)) (h k l)
  linarith

/-- `|∑ᵢ softᵢ ⟨vᵢ, x⟩| ≤ ∑ᵢ ∑ᵣ Bᵢᵣ |xᵣ|` when `|vᵢᵣ| ≤ Bᵢᵣ`. -/
private theorem abs_sum_soft_mul_le [Nonempty I] (β : ℝ) (z : I → ℝ) {v B : I → R → ℝ}
    (hv : ∀ i r, |v i r| ≤ B i r) (x : R → ℝ) :
    |∑ i, soft β z i * (v i ⬝ᵥ x)| ≤ ∑ i, ∑ r, B i r * |x r| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (soft_nonneg β z i)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (soft_le_one β z i)).trans ?_
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hv i r) (abs_nonneg _)

variable [Nonempty I] {β : ℝ}

private theorem integrable_smax (hβ : 0 < β) (θ : ℝ) :
    Integrable (fun x ↦ smax β (zt a b θ x)) (gaussianPi R) := by
  have hS : Integrable (fun x ↦ univ.sup' univ_nonempty (zt a b θ x)) (gaussianPi R) := by
    have h := integrable_sup' univ univ_nonempty 0 (cv a b θ)
    simp only [Pi.zero_apply, zero_add] at h
    exact h
  have hL : 0 ≤ Real.log (Fintype.card I) / β :=
    div_nonneg (Real.log_nonneg (Nat.one_le_cast.2 Fintype.card_pos)) hβ.le
  have hB : Integrable (fun x ↦ |univ.sup' univ_nonempty (zt a b θ x)| +
      Real.log (Fintype.card I) / β) (gaussianPi R) :=
    hS.abs.add (integrable_const _)
  refine hB.mono' ((continuous_smax β).comp (continuous_zt a b θ)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  have h1 := sup'_le_smax hβ (zt a b θ x)
  have h2 := smax_le hβ (zt a b θ x)
  have h3 := le_abs_self (univ.sup' univ_nonempty (zt a b θ x))
  have h4 := neg_abs_le (univ.sup' univ_nonempty (zt a b θ x))
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- **Differentiation under the integral**:
`d/dθ E smax β (Z_θ) = E ∑ₖ softₖ(Z_θ) ⟨-sin θ aₖ + cos θ bₖ, x⟩`. -/
private theorem hasDerivAt_integral_smax (hβ : 0 < β) (θ₀ : ℝ) :
    HasDerivAt (fun θ ↦ ∫ x, smax β (zt a b θ x) ∂gaussianPi R)
      (∫ x, ∑ k, soft β (zt a b θ₀ x) k * (dcv a b θ₀ k ⬝ᵥ x) ∂gaussianPi R) θ₀ := by
  have hcont : ∀ θ, Continuous fun x ↦ ∑ k, soft β (zt a b θ x) k * (dcv a b θ k ⬝ᵥ x) :=
    fun θ ↦ continuous_finsetSum _ fun k _ ↦
      ((continuous_soft β k).comp (continuous_zt a b θ)).mul (continuous_dotProduct _)
  have hbound : Integrable (fun x : R → ℝ ↦ ∑ k, ∑ r, (|a k r| + |b k r|) * |x r|)
      (gaussianPi R) :=
    integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun r _ ↦
      (integrable_eval_gaussianPi r).abs.const_mul _
  have hmeas : ∀ᶠ θ in nhds θ₀,
      AEStronglyMeasurable (fun x ↦ smax β (zt a b θ x)) (gaussianPi R) :=
    Filter.Eventually.of_forall fun θ ↦
      ((continuous_smax β).comp (continuous_zt a b θ)).aestronglyMeasurable
  have hle : ∀ᵐ x ∂gaussianPi R, ∀ θ ∈ (Set.univ : Set ℝ),
      ‖∑ k, soft β (zt a b θ x) k * (dcv a b θ k ⬝ᵥ x)‖ ≤
        ∑ k, ∑ r, (|a k r| + |b k r|) * |x r| :=
    ae_of_all _ fun x θ _ ↦ (Real.norm_eq_abs _).trans_le
      (abs_sum_soft_mul_le β _ (abs_dcv_le a b θ) x)
  have hder : ∀ᵐ x ∂gaussianPi R, ∀ θ ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun θ ↦ smax β (zt a b θ x))
        (∑ k, soft β (zt a b θ x) k * (dcv a b θ k ⬝ᵥ x)) θ :=
    ae_of_all _ fun x θ _ ↦ hasDerivAt_smax hβ.ne' (hasDerivAt_zt a b x θ)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) Filter.univ_mem hmeas
    (integrable_smax a b hβ θ₀) (hcont θ₀).aestronglyMeasurable hle hbound hder).2

/-- The coefficient `∑ₖ softₖ(Z_θ) (-sin θ aₖᵣ + cos θ bₖᵣ)` of `xᵣ` in the derivative. -/
private noncomputable def gr (β θ : ℝ) (r : R) (x : R → ℝ) : ℝ :=
  ∑ k, soft β (zt a b θ x) k * dcv a b θ k r

/-- The partial derivative of `gr` in `xᵣ`. -/
private noncomputable def dgr (β θ : ℝ) (r : R) (x : R → ℝ) : ℝ :=
  ∑ k, β * soft β (zt a b θ x) k *
    (cv a b θ k r - ∑ l, soft β (zt a b θ x) l * cv a b θ l r) * dcv a b θ k r

private theorem continuous_soft_zt (β θ : ℝ) (k : I) :
    Continuous fun x ↦ soft β (zt a b θ x) k :=
  (continuous_soft β k).comp (continuous_zt a b θ)

private theorem continuous_gr (β θ : ℝ) (r : R) : Continuous (gr a b β θ r) :=
  continuous_finsetSum _ fun k _ ↦ (continuous_soft_zt a b β θ k).mul continuous_const

private theorem continuous_dgr (β θ : ℝ) (r : R) : Continuous (dgr a b β θ r) :=
  continuous_finsetSum _ fun k _ ↦ ((continuous_const.mul (continuous_soft_zt a b β θ k)).mul
    (continuous_const.sub (continuous_finsetSum _ fun l _ ↦
      (continuous_soft_zt a b β θ l).mul continuous_const))).mul continuous_const

private theorem abs_gr_le (β θ : ℝ) (r : R) (x : R → ℝ) :
    |gr a b β θ r x| ≤ ∑ k, (|a k r| + |b k r|) := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (soft_nonneg _ _ _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (soft_le_one _ _ _)).trans (abs_dcv_le a b θ k r)

private theorem abs_dgr_le (β θ : ℝ) (r : R) (x : R → ℝ) :
    |dgr a b β θ r x| ≤
      ∑ k, |β| * ((|a k r| + |b k r|) + ∑ l, (|a l r| + |b l r|)) * (|a k r| + |b k r|) := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ ↦ ?_)
  have hs : |∑ l, soft β (zt a b θ x) l * cv a b θ l r| ≤ ∑ l, (|a l r| + |b l r|) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (soft_nonneg _ _ _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (soft_le_one _ _ _)).trans
      (abs_cv_le a b θ l r)
  have hd : |cv a b θ k r - ∑ l, soft β (zt a b θ x) l * cv a b θ l r| ≤
      (|a k r| + |b k r|) + ∑ l, (|a l r| + |b l r|) :=
    (abs_sub _ _).trans (add_le_add (abs_cv_le a b θ k r) hs)
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (soft_nonneg _ _ _)]
  have h1 := soft_le_one β (zt a b θ x) k
  have h0 := soft_nonneg β (zt a b θ x) k
  gcongr
  · exact mul_le_of_le_one_right (abs_nonneg _) h1
  · exact abs_dcv_le a b θ k r

private theorem hasDerivAt_gr [DecidableEq R] (β θ : ℝ) (r : R) (y : R → ℝ) (t : ℝ) :
    HasDerivAt (fun t ↦ gr a b β θ r (Function.update y r t))
      (dgr a b β θ r (Function.update y r t)) t :=
  HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_soft β (z := fun t ↦ zt a b θ (Function.update y r t))
    (fun l ↦ hasDerivAt_dotProduct_update (cv a b θ l) y r t) k).mul_const _

omit [Nonempty I] in
/-- `∑ₖ softₖ ⟨dcvₖ, x⟩ = ∑ᵣ xᵣ grᵣ(x)`. -/
private theorem sum_soft_mul_dotProduct (β θ : ℝ) (x : R → ℝ) :
    ∑ k, soft β (zt a b θ x) k * (dcv a b θ k ⬝ᵥ x) = ∑ r, x r * gr a b β θ r x := by
  simp only [gr, dotProduct, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun r _ ↦ sum_congr rfl fun k _ ↦ by ring

omit [Fintype I] [Nonempty I] in
/-- On `[0, π/2]`, `⟨dcvₖ - dcvₗ, cvₖ - cvₗ⟩ = sin θ cos θ (‖bₖ - bₗ‖² - ‖aₖ - aₗ‖²) ≤ 0`. -/
private theorem sum_dcv_cv_nonpos
    (horth : ∀ k l, ∑ r, (a k r - a l r) * (b k r - b l r) = 0)
    (hdist : ∀ k l, ∑ r, (b k r - b l r) ^ 2 ≤ ∑ r, (a k r - a l r) ^ 2) {θ : ℝ}
    (hθ : 0 ≤ sin θ * cos θ) (k l : I) :
    ∑ r, (dcv a b θ k r - dcv a b θ l r) * (cv a b θ k r - cv a b θ l r) ≤ 0 := by
  have h : ∀ r, (dcv a b θ k r - dcv a b θ l r) * (cv a b θ k r - cv a b θ l r) =
      sin θ * cos θ * ((b k r - b l r) ^ 2 - (a k r - a l r) ^ 2) +
        (cos θ ^ 2 - sin θ ^ 2) * ((a k r - a l r) * (b k r - b l r)) := fun r ↦ by
    simp only [dcv, cv]
    ring
  rw [sum_congr rfl fun r _ ↦ h r, sum_add_distrib, ← mul_sum, ← mul_sum, horth k l, mul_zero,
    add_zero, sum_sub_distrib]
  exact mul_nonpos_of_nonneg_of_nonpos hθ (by linarith [hdist k l])

/-- **The derivative is nonpositive**: by Gaussian integration by parts in each coordinate,
`E ∑ₖ softₖ ⟨dcvₖ, x⟩ = E ∑ᵣ ∂ᵣ grᵣ = β E ∑ᵣ ∑ₖ softₖ (cvₖᵣ - ∑ₗ softₗ cvₗᵣ) dcvₖᵣ ≤ 0`. -/
private theorem integral_deriv_nonpos (hβ : 0 < β)
    (horth : ∀ k l, ∑ r, (a k r - a l r) * (b k r - b l r) = 0)
    (hdist : ∀ k l, ∑ r, (b k r - b l r) ^ 2 ≤ ∑ r, (a k r - a l r) ^ 2) {θ : ℝ}
    (hθ : 0 ≤ sin θ * cos θ) :
    ∫ x, ∑ k, soft β (zt a b θ x) k * (dcv a b θ k ⬝ᵥ x) ∂gaussianPi R ≤ 0 := by
  classical
  have hdi : ∀ r, Integrable (dgr a b β θ r) (gaussianPi R) := fun r ↦
    Integrable.of_bound (continuous_dgr a b β θ r).aestronglyMeasurable _
      (ae_of_all _ fun x ↦ abs_dgr_le a b β θ r x)
  calc _ = ∑ r, ∫ x, x r * gr a b β θ r x ∂gaussianPi R := by
        simp_rw [sum_soft_mul_dotProduct]
        exact integral_finsetSum _ fun r _ ↦
          integrable_mul_eval r (continuous_gr a b β θ r) (abs_gr_le a b β θ r)
    _ = ∑ r, ∫ x, dgr a b β θ r x ∂gaussianPi R := sum_congr rfl fun r _ ↦
        integral_mul_eval_eq r (continuous_gr a b β θ r) (continuous_dgr a b β θ r)
          (abs_gr_le a b β θ r) (abs_dgr_le a b β θ r) (hasDerivAt_gr a b β θ r)
    _ = ∫ x, ∑ r, dgr a b β θ r x ∂gaussianPi R := (integral_finsetSum _ fun r _ ↦ hdi r).symm
    _ ≤ 0 := integral_nonpos fun x ↦ ?_
  have h : ∑ r, dgr a b β θ r x = β * ∑ r, ∑ k, soft β (zt a b θ x) k *
      (cv a b θ k r - ∑ l, soft β (zt a b θ x) l * cv a b θ l r) * dcv a b θ k r := by
    simp only [dgr, mul_sum]
    exact sum_congr rfl fun r _ ↦ sum_congr rfl fun k _ ↦ by ring
  rw [Pi.zero_apply, h]
  exact mul_nonpos_of_nonneg_of_nonpos hβ.le (sum_sum_mul_sub_nonpos (soft_nonneg _ _)
    (sum_soft _ _) (sum_dcv_cv_nonpos a b horth hdist hθ))

omit [Fintype I] [Nonempty I] in
private theorem zt_zero : zt a b 0 = fun x i ↦ a i ⬝ᵥ x := by
  ext x i
  simp [zt, cv, dotProduct]

omit [Fintype I] [Nonempty I] in
private theorem zt_pi_div_two : zt a b (π / 2) = fun x i ↦ b i ⬝ᵥ x := by
  ext x i
  simp [zt, cv, dotProduct]

/-- **Interpolation**: `θ ↦ E smax β (Z_θ)` is antitone on `[0, π/2]`, so
`E smax β (⟨bᵢ, x⟩)ᵢ ≤ E smax β (⟨aᵢ, x⟩)ᵢ`. -/
private theorem integral_smax_le (hβ : 0 < β)
    (horth : ∀ k l, ∑ r, (a k r - a l r) * (b k r - b l r) = 0)
    (hdist : ∀ k l, ∑ r, (b k r - b l r) ^ 2 ≤ ∑ r, (a k r - a l r) ^ 2) :
    ∫ x, smax β (fun i ↦ b i ⬝ᵥ x) ∂gaussianPi R ≤
      ∫ x, smax β (fun i ↦ a i ⬝ᵥ x) ∂gaussianPi R := by
  have hF := hasDerivAt_integral_smax (R := R) a b hβ
  have hanti : AntitoneOn (fun θ ↦ ∫ x, smax β (zt a b θ x) ∂gaussianPi R)
      (Set.Icc 0 (π / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun θ _ ↦ (hF θ).continuousAt.continuousWithinAt)
      (fun θ _ ↦ (hF θ).differentiableAt.differentiableWithinAt) fun θ hθ ↦ ?_
    rw [interior_Icc] at hθ
    rw [(hF θ).deriv]
    refine integral_deriv_nonpos a b hβ horth hdist (mul_nonneg ?_ ?_)
    · exact sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2, pi_pos])
    · exact cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2.le⟩
  have h := hanti ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity)
  simp only [zt_zero, zt_pi_div_two] at h
  exact h

/-- **Sudakov–Fernique for one Gaussian vector**: if `⟨aₖ - aₗ, bₖ - bₗ⟩ = 0` and
`‖bₖ - bₗ‖ ≤ ‖aₖ - aₗ‖`, then `E maxᵢ ⟨bᵢ, x⟩ ≤ E maxᵢ ⟨aᵢ, x⟩`, by comparing the smooth maxima
and letting `β → ∞`. -/
private theorem integral_sup'_le_of_orthogonal
    (horth : ∀ k l, ∑ r, (a k r - a l r) * (b k r - b l r) = 0)
    (hdist : ∀ k l, ∑ r, (b k r - b l r) ^ 2 ≤ ∑ r, (a k r - a l r) ^ 2) :
    ∫ x, univ.sup' univ_nonempty (fun i ↦ b i ⬝ᵥ x) ∂gaussianPi R ≤
      ∫ x, univ.sup' univ_nonempty (fun i ↦ a i ⬝ᵥ x) ∂gaussianPi R := by
  have hSa : Integrable (fun x ↦ univ.sup' univ_nonempty (fun i ↦ a i ⬝ᵥ x)) (gaussianPi R) := by
    simpa using integrable_sup' univ univ_nonempty 0 a
  have hSb : Integrable (fun x ↦ univ.sup' univ_nonempty (fun i ↦ b i ⬝ᵥ x)) (gaussianPi R) := by
    simpa using integrable_sup' univ univ_nonempty 0 b
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hL : 0 ≤ Real.log (Fintype.card I) := Real.log_nonneg (Nat.one_le_cast.2 Fintype.card_pos)
  set c := (Real.log (Fintype.card I) + 1) / ε with hc
  have hc0 : 0 < c := by positivity
  have hsa := integrable_smax (R := R) a b hc0 0
  have hsb := integrable_smax (R := R) a b hc0 (π / 2)
  simp only [zt_zero, zt_pi_div_two] at hsa hsb
  have hLc : Real.log (Fintype.card I) / c ≤ ε := by
    rw [div_le_iff₀ hc0, hc, mul_div_cancel₀ _ hε.ne']
    linarith
  calc _ ≤ ∫ x, smax c (fun i ↦ b i ⬝ᵥ x) ∂gaussianPi R :=
        integral_mono hSb hsb fun x ↦ sup'_le_smax hc0 _
    _ ≤ ∫ x, smax c (fun i ↦ a i ⬝ᵥ x) ∂gaussianPi R := integral_smax_le a b hc0 horth hdist
    _ ≤ ∫ x, (univ.sup' univ_nonempty (fun i ↦ a i ⬝ᵥ x) + Real.log (Fintype.card I) / c)
          ∂gaussianPi R :=
        integral_mono hsa (hSa.add (integrable_const _)) fun x ↦ smax_le hc0 _
    _ ≤ _ := by
        rw [integral_add hSa (integrable_const _), integral_const, probReal_univ, one_smul]
        linarith

end Interpolation

/-! ### The two Gaussian vectors as blocks of one -/

/-- `∫ g ∘ f dμ = ∫ g dν` for a measure-preserving `f` and an a.e. strongly measurable `g`. -/
theorem _root_.MeasureTheory.integral_comp_of_measurePreserving {α γ : Type*}
    [MeasurableSpace α] [MeasurableSpace γ] {μ : Measure α} {ν : Measure γ} {f : α → γ}
    (hf : MeasurePreserving f μ ν) {g : γ → ℝ} (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hf.map_eq] at hg ⊢
  exact (integral_map hf.measurable.aemeasurable hg).symm

variable {P Q : Type*} [Fintype P] [Fintype Q]

private theorem measurePreserving_inl :
    MeasurePreserving (fun x : P ⊕ Q → ℝ ↦ fun p ↦ x (Sum.inl p)) (gaussianPi (P ⊕ Q))
      (gaussianPi P) :=
  measurePreserving_fst.comp (measurePreserving_sumPiEquivProdPi fun _ ↦ gaussianReal 0 1)

private theorem measurePreserving_inr :
    MeasurePreserving (fun x : P ⊕ Q → ℝ ↦ fun q ↦ x (Sum.inr q)) (gaussianPi (P ⊕ Q))
      (gaussianPi Q) :=
  measurePreserving_snd.comp (measurePreserving_sumPiEquivProdPi fun _ ↦ gaussianReal 0 1)

/-- **The Sudakov–Fernique inequality**: if the Gaussian process `⟨ψ i, g'⟩` has smaller
increments than `⟨φ i, g⟩`, then it has a smaller expected maximum. -/
theorem integral_sup'_le_of_gaussDistSq_le {I P Q : Type*} [Fintype I] [Nonempty I] [Fintype P]
    [Fintype Q] (φ : I → P → ℝ) (ψ : I → Q → ℝ)
    (h : ∀ i j, gaussDistSq ψ i j ≤ gaussDistSq φ i j) :
    ∫ g, univ.sup' univ_nonempty (fun i ↦ ψ i ⬝ᵥ g) ∂gaussianPi Q ≤
      ∫ g, univ.sup' univ_nonempty (fun i ↦ φ i ⬝ᵥ g) ∂gaussianPi P := by
  -- `U` and `V` as functions of one standard Gaussian vector on `P ⊕ Q`.
  let a : I → P ⊕ Q → ℝ := fun i ↦ Sum.elim (φ i) 0
  let b : I → P ⊕ Q → ℝ := fun i ↦ Sum.elim 0 (ψ i)
  have horth : ∀ k l, ∑ r, (a k r - a l r) * (b k r - b l r) = 0 := fun k l ↦ by
    simp [a, b, Fintype.sum_sum_type]
  have hdist : ∀ k l, ∑ r, (b k r - b l r) ^ 2 ≤ ∑ r, (a k r - a l r) ^ 2 := fun k l ↦ by
    have hkl : ∑ q, (ψ k q - ψ l q) ^ 2 ≤ ∑ p, (φ k p - φ l p) ^ 2 := NNReal.coe_le_coe.2 (h k l)
    simpa [a, b, Fintype.sum_sum_type] using hkl
  have ha : ∀ x : P ⊕ Q → ℝ, (fun i ↦ a i ⬝ᵥ x) = fun i ↦ φ i ⬝ᵥ fun p ↦ x (Sum.inl p) :=
    fun x ↦ by simp [a, dotProduct, Fintype.sum_sum_type]
  have hb : ∀ x : P ⊕ Q → ℝ, (fun i ↦ b i ⬝ᵥ x) = fun i ↦ ψ i ⬝ᵥ fun q ↦ x (Sum.inr q) :=
    fun x ↦ by simp [b, dotProduct, Fintype.sum_sum_type]
  have hmain := integral_sup'_le_of_orthogonal a b horth hdist
  simp only [ha, hb] at hmain
  have e1 : ∫ x, univ.sup' univ_nonempty (fun i ↦ φ i ⬝ᵥ fun p ↦ x (Sum.inl p))
      ∂gaussianPi (P ⊕ Q) = ∫ g, univ.sup' univ_nonempty (fun i ↦ φ i ⬝ᵥ g) ∂gaussianPi P :=
    integral_comp_of_measurePreserving measurePreserving_inl
      (g := fun g ↦ univ.sup' univ_nonempty fun i ↦ φ i ⬝ᵥ g)
      (by simpa using (integrable_sup' univ univ_nonempty 0 φ).aestronglyMeasurable)
  have e2 : ∫ x, univ.sup' univ_nonempty (fun i ↦ ψ i ⬝ᵥ fun q ↦ x (Sum.inr q))
      ∂gaussianPi (P ⊕ Q) = ∫ g, univ.sup' univ_nonempty (fun i ↦ ψ i ⬝ᵥ g) ∂gaussianPi Q :=
    integral_comp_of_measurePreserving measurePreserving_inr
      (g := fun g ↦ univ.sup' univ_nonempty fun i ↦ ψ i ⬝ᵥ g)
      (by simpa using (integrable_sup' univ univ_nonempty 0 ψ).aestronglyMeasurable)
  rwa [e1, e2] at hmain

end ProbabilityTheory
