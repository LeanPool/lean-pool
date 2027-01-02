/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import LeanPool.GirsanovNovikov.Bounded
public import TauCeti.MeasureTheory.Function.UniformIntegrable
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Girsanov's theorem under Novikov's condition

`Bounded` proves Girsanov's theorem for a bounded drift; this file replaces the bound by Novikov's
condition `E exp(½ ∫_0^T u²) < ∞`.

## Setting and conventions

* As in `Bounded`: `W` is a pre-Brownian motion relative to a raw filtration `ℱ`
  (`IsFilteredPreBrownianReal`), time is `ℝ≥0`, the horizon `T` is finite, the dimension is one
  (dimension `d` is `Vector`). The drift `u` is strongly predictable.
* **Novikov's condition** on `[0, T]` is two hypotheses: the paths are square integrable on
  `(0, T]` almost surely (`hsq`), and `exp (½ ∫_0^T u²)` is integrable (`hnov`). The first makes
  the pathwise energy `wienerDriftEnergy T u` the true `∫_0^T u²` almost surely; together they give
  `E ∫_0^T u² < ∞` (`memLp_uncurry_of_novikov`), so that Tau Ceti's predictable `L²` integral
  `∫_0^T u dW` is defined. No bound on `u` is assumed.
* "Brownian on `[0, T]` under `Q`" has the meaning of `Bounded`: Gaussian increments
  independent of the past, for `s ≤ t ≤ T`.

## Main results

* `lintegral_ofReal_exp_sub_half_eq_one`, `tendsto_lintegral_enorm_exp_sub_half`: **Novikov's
  condition for limits of exponential martingales**, stated for real random variables: if
  `M n → m`, `V n → v` in probability, `V n ≤ v`, `E exp (v / 2) < ∞` and every
  `exp (a M n - a² V n / 2)`, `0 < a ≤ 1`, has expectation one, then `E exp (m - v / 2) = 1` and
  the densities converge in `L¹`.
* `withDensity_inter_preimage_of_tendsto`: factorizations `Q (A ∩ Y⁻¹ B) = Q A γ B` pass to `L¹`
  limits of densities along convergence in probability of `Y`.
* `integral_wienerDriftDensity_of_novikov`,
  `isProbabilityMeasure_withDensity_wienerDriftDensity_of_novikov`:
  `E exp(∫_0^T u dW - ½ ∫_0^T u²) = 1` under Novikov's condition.
* `setIntegral_wienerDriftDensity_eq_of_novikov`: the density is a martingale on `[0, T]`.
* `withDensity_wienerDriftDensity_inter_preimage_of_novikov`,
  `hasLaw_sub_withDensity_wienerDriftDensity_of_novikov`,
  `indep_sub_withDensity_wienerDriftDensity_of_novikov`: **Girsanov's theorem under Novikov's
  condition**: `W - ∫_0^· u` is Brownian on `[0, T]` under `Q`.

## Proof

The route is the truncation `u_n = max (-n) (min u n)`, at the fixed horizon, with no stopping
time and no Kazamaki criterion.

1. *Bounded case.* `a u_n` is bounded, so `E exp (a I_n - a² E_n / 2) = 1` for every `a`
   (`Bounded`), where `I_n = ∫ u_n dW` and `E_n = ∫ u_n² ≤ E = ∫ u²`.
2. *Cauchy–Schwarz.* `exp (I_n / 2) = exp (I_n - E_n / 2)^½ exp (E_n / 2)^½` gives
   `E exp (I_n / 2) ≤ C^½`, `C = E exp (E / 2)`.
3. *Uniform integrability for `a < 1`.* With `r = 1 / (a (2 - a)) > 1`, Hölder's inequality with
   weights `a / (2 - a)` and `(2 - 2a) / (2 - a)` gives the exact identity
   `exp (a I_n - a² E_n / 2)^r = exp (I_n - E_n / 2)^(a/(2-a)) exp (I_n / 2)^((2-2a)/(2-a))`, hence
   `E exp (a I_n - a² E_n / 2)^r ≤ C^((1-a)/(2-a))`. The family is bounded in `L^r`, hence
   uniformly integrable (`unifIntegrable_of_eLpNorm_le`); as `I_n → I` in `L²` and
   `E_n → E` almost surely, Vitali's theorem gives `E exp (a I - a² E / 2) = 1`.
4. *`a → 1`.* Fatou gives `x = E exp (I - E / 2) ≤ 1`; Hölder with weights `2a - 1`, `2 - 2a`
   and `E ≥ 0` give `1 ≤ x^(2a-1) C^(1-a)` for `½ < a < 1`; letting `a → 1` gives `x ≥ 1`.
5. *`L¹` convergence.* Scheffé's lemma (`tendsto_lintegral_enorm_sub_of_tendstoInMeasure`).
6. *Girsanov.* Under `Z_T(u_n) · P` the increments of `W - ∫ u_n` factor with `N(0, t - s)`
   (`Bounded`); the factorization passes to the limit by testing against bounded
   continuous functions (`ext_of_forall_integral_eq_of_IsFiniteMeasure`).

## References

* A. A. Novikov, *On an identity for stochastic integrals*, Theory Probab. Appl. **17** (1973),
  717–720, doi:10.1137/1117088.
* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, doi:10.1007/978-1-4612-0949-2, §3.5.D (Proposition 3.5.12 and Corollary
  3.5.13): the Hölder argument for `a < 1` and the passage `a → 1`, done here at a fixed horizon
  with truncated drifts in place of stopping times.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Real TauCeti.Probability
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-! ### Convergence in measure -/

section Measure

/-- **Fatou's lemma in measure.** A limit in measure of nonnegative functions with lower
integrals at most `M` has lower integral at most `M`. -/
theorem lintegral_ofReal_le_of_tendstoInMeasure {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) P) (hfg : TendstoInMeasure P f atTop g) {M : ℝ≥0∞}
    (hM : ∀ n, ∫⁻ ω, ENNReal.ofReal (f n ω) ∂P ≤ M) :
    ∫⁻ ω, ENNReal.ofReal (g ω) ∂P ≤ M := by
  obtain ⟨ns, hns, hae⟩ := hfg.exists_seq_tendsto_ae
  calc ∫⁻ ω, ENNReal.ofReal (g ω) ∂P
      = ∫⁻ ω, liminf (fun k ↦ ENNReal.ofReal (f (ns k) ω)) atTop ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with ω hω
        exact ((ENNReal.continuous_ofReal.tendsto _).comp hω).liminf_eq.symm
    _ ≤ liminf (fun k ↦ ∫⁻ ω, ENNReal.ofReal (f (ns k) ω) ∂P) atTop :=
        lintegral_liminf_le' fun k ↦ (hf (ns k)).aemeasurable.ennreal_ofReal
    _ ≤ M := liminf_le_of_frequently_le' (Frequently.of_forall fun k ↦ hM (ns k))

/-- **Scheffé's lemma in measure.** Nonnegative integrable functions converging in measure to an
integrable function with the same integrals converge in `L¹`. -/
theorem tendsto_lintegral_enorm_sub_of_tendstoInMeasure [IsFiniteMeasure P] {f : ℕ → Ω → ℝ}
    {g : Ω → ℝ} (hf0 : ∀ n, 0 ≤ᵐ[P] f n) (hfi : ∀ n, Integrable (f n) P) (hgi : Integrable g P)
    (hfg : TendstoInMeasure P f atTop g) (hint : ∀ n, ∫ ω, f n ω ∂P = ∫ ω, g ω ∂P) :
    Tendsto (fun n ↦ ∫⁻ ω, ‖f n ω - g ω‖ₑ ∂P) atTop (𝓝 0) := by
  set h : ℕ → Ω → ℝ := fun n ω ↦ max (g ω - f n ω) 0
  have hhm : ∀ n, AEStronglyMeasurable (h n) P := fun n ↦
    (hgi.aestronglyMeasurable.sub (hfi n).aestronglyMeasurable).sup aestronglyMeasurable_const
  have hhi : ∀ n, Integrable (h n) P := fun n ↦ (hgi.sub (hfi n)).sup (integrable_zero _ _ _)
  have hdom : ∀ n, ∀ᵐ ω ∂P, ‖h n ω‖ₑ ≤ ‖g ω‖ₑ := fun n ↦ by
    filter_upwards [hf0 n] with ω hω
    have hω : 0 ≤ f n ω := hω
    simp only [h, Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [le_abs_self (g ω), hω]) (abs_nonneg _)
  have hui : UnifIntegrable h 1 P :=
    (unifIntegrable_const le_rfl ENNReal.one_ne_top (memLp_one_iff_integrable.2 hgi)).ae_mono
      hhm hdom
  have h0 : TendstoInMeasure P h atTop 0 := by
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hfg ε hε)
      (fun _ ↦ bot_le) fun n ↦ measure_mono fun ω hω ↦ ?_
    change ε ≤ edist (h n ω) 0 at hω
    change ε ≤ edist (f n ω) (g ω)
    rw [edist_zero_right] at hω
    refine hω.trans ?_
    rw [edist_comm, edist_dist, Real.eNorm_eq_ofReal_abs, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (by rw [abs_sub_comm])) (abs_nonneg _)
  have hL := tendsto_Lp_finite_of_tendstoInMeasure le_rfl ENNReal.one_ne_top hhm
    (MemLp.zero : MemLp (0 : Ω → ℝ) 1 P) hui h0
  simp only [sub_zero] at hL
  have heq : ∀ n, ∫⁻ ω, ‖f n ω - g ω‖ₑ ∂P = 2 * eLpNorm (h n) 1 P := fun n ↦ by
    rw [eLpNorm_one_eq_lintegral_eNorm (hhm n),
      show (fun ω ↦ ‖f n ω - g ω‖ₑ) = fun ω ↦ ‖(f n - g) ω‖ₑ from rfl,
      ← ofReal_integral_norm_eq_lintegral_eNorm ((hfi n).sub hgi),
      ← ofReal_integral_norm_eq_lintegral_eNorm (hhi n)]
    simp only [Pi.sub_apply]
    have hpt : ∀ ω, ‖f n ω - g ω‖ = 2 * ‖h n ω‖ + (f n ω - g ω) := fun ω ↦ by
      simp only [h, Real.norm_eq_abs]
      rcases le_total (g ω) (f n ω) with hle | hle
      · rw [max_eq_right (by linarith), abs_of_nonneg (by linarith : 0 ≤ f n ω - g ω)]
        simp
      · rw [max_eq_left (by linarith), abs_of_nonpos (by linarith : f n ω - g ω ≤ 0),
          abs_of_nonneg (by linarith : 0 ≤ g ω - f n ω)]
        ring
    simp_rw [hpt]
    rw [integral_add (f := fun ω ↦ 2 * ‖h n ω‖) (g := fun ω ↦ f n ω - g ω)
      ((hhi n).norm.const_mul 2) ((hfi n).sub hgi), integral_sub (hfi n) hgi,
      hint n, sub_self, add_zero, integral_const_mul, ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_ofNat]
  simp_rw [heq]
  simpa using ENNReal.Tendsto.const_mul hL (Or.inr ENNReal.ofNat_ne_top)

end Measure

/-! ### Novikov's condition for limits of exponential martingales -/

section Abstract

private theorem ofReal_exp_rpow (x : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ENNReal.ofReal (exp x) ^ r = ENNReal.ofReal (exp (r * x)) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (exp_pos x).le hr, ← Real.exp_mul, mul_comm]

/-- Hölder's inequality for two exponentials with weights `α + β = 1`. -/
private theorem lintegral_ofReal_exp_add_le {f g : Ω → ℝ} (hf : AEMeasurable f P)
    (hg : AEMeasurable g P) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) :
    ∫⁻ ω, ENNReal.ofReal (exp (α * f ω + β * g ω)) ∂P ≤
      (∫⁻ ω, ENNReal.ofReal (exp (f ω)) ∂P) ^ α *
        (∫⁻ ω, ENNReal.ofReal (exp (g ω)) ∂P) ^ β := by
  refine le_trans (le_of_eq (lintegral_congr fun ω ↦ ?_)) (ENNReal.lintegral_mul_norm_pow_le
    (Real.measurable_exp.comp_aemeasurable hf).ennreal_ofReal
    (Real.measurable_exp.comp_aemeasurable hg).ennreal_ofReal hα hβ hαβ)
  rw [Function.comp_apply, Function.comp_apply, ofReal_exp_rpow _ hα, ofReal_exp_rpow _ hβ,
    ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]

private theorem integrable_exp_of_lintegral_ne_top {f : Ω → ℝ} (hf : AEStronglyMeasurable f P)
    (h : ∫⁻ ω, ENNReal.ofReal (exp (f ω)) ∂P ≠ ∞) : Integrable (fun ω ↦ exp (f ω)) P := by
  refine ⟨(Real.continuous_exp.comp_aestronglyMeasurable hf), ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  simp_rw [Real.eNorm_eq_ofReal (exp_pos _).le]
  exact h.lt_top

/-- **Cauchy–Schwarz for the exponential of half the integral.** If `exp (f - g / 2)` has
integral at most `1` and `g ≤ v`, then `E exp (f / 2) ≤ (E exp (v / 2)) ^ (1 / 2)`. -/
private theorem lintegral_ofReal_exp_half_le {f g v : Ω → ℝ} (hf : AEMeasurable f P)
    (hg : AEMeasurable g P) (hgv : g ≤ᵐ[P] v)
    (h1 : ∫⁻ ω, ENNReal.ofReal (exp (f ω - g ω / 2)) ∂P ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal (exp (f ω / 2)) ∂P ≤
      (∫⁻ ω, ENNReal.ofReal (exp (v ω / 2)) ∂P) ^ (1 / 2 : ℝ) := by
  have h := lintegral_ofReal_exp_add_le (P := P) (f := fun ω ↦ f ω - g ω / 2)
    (g := fun ω ↦ g ω / 2) (hf.sub (hg.div_const 2)) (hg.div_const 2)
    (α := 1 / 2) (β := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  calc ∫⁻ ω, ENNReal.ofReal (exp (f ω / 2)) ∂P
      = ∫⁻ ω, ENNReal.ofReal (exp (1 / 2 * (f ω - g ω / 2) + 1 / 2 * (g ω / 2))) ∂P := by
        congr 1
        funext ω
        congr 2
        ring
    _ ≤ _ := h
    _ ≤ 1 ^ (1 / 2 : ℝ) * (∫⁻ ω, ENNReal.ofReal (exp (v ω / 2)) ∂P) ^ (1 / 2 : ℝ) := by
        refine mul_le_mul' (ENNReal.rpow_le_rpow h1 (by norm_num))
          (ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by norm_num))
        filter_upwards [hgv] with ω hω
        gcongr
    _ = _ := by rw [ENNReal.one_rpow, one_mul]

/-- **Novikov's condition for a limit of exponential martingales.** Let `M n → m` and
`V n → v` in measure, with `V n ≤ v`, `0 ≤ v` and `E exp (v / 2) < ∞`. If every
`exp (a M n - a² V n / 2)`, `0 < a ≤ 1`, has expectation `1`, then so does `exp (m - v / 2)`.

The proof is Novikov's, at a fixed horizon: for `a < 1` the family `exp (a M n - a² V n / 2)` is
bounded in `L^r`, `r = 1 / (a (2 - a)) > 1`, by Hölder's inequality and Cauchy–Schwarz, hence
uniformly integrable, so `E exp (a m - a² v / 2) = 1`; Hölder's inequality again gives
`1 ≤ (E exp (m - v / 2)) ^ (2 a - 1) (E exp (v / 2)) ^ (1 - a)`, and `a → 1`. -/
theorem lintegral_ofReal_exp_sub_half_eq_one [IsProbabilityMeasure P] {M V : ℕ → Ω → ℝ}
    {m v : Ω → ℝ} (hM : ∀ n, AEStronglyMeasurable (M n) P)
    (hV : ∀ n, AEStronglyMeasurable (V n) P) (hMm : TendstoInMeasure P M atTop m)
    (hVv : TendstoInMeasure P V atTop v) (hVle : ∀ n, V n ≤ᵐ[P] v) (hv0 : 0 ≤ᵐ[P] v)
    (hnov : ∫⁻ ω, ENNReal.ofReal (exp (v ω / 2)) ∂P ≠ ∞)
    (hone : ∀ n, ∀ a : ℝ, 0 < a → a ≤ 1 →
      ∫⁻ ω, ENNReal.ofReal (exp (a * M n ω - a ^ 2 * V n ω / 2)) ∂P = 1) :
    ∫⁻ ω, ENNReal.ofReal (exp (m ω - v ω / 2)) ∂P = 1 := by
  have hm : AEStronglyMeasurable m P := hMm.aestronglyMeasurable hM
  have hv : AEStronglyMeasurable v P := hVv.aestronglyMeasurable hV
  set C := ∫⁻ ω, ENNReal.ofReal (exp (v ω / 2)) ∂P with hC
  have hone₁ : ∀ n, ∫⁻ ω, ENNReal.ofReal (exp (M n ω - V n ω / 2)) ∂P = 1 := fun n ↦ by
    simpa using hone n 1 one_pos le_rfl
  have hZm : ∀ a : ℝ, ∀ n, AEStronglyMeasurable (fun ω ↦ exp (a * M n ω - a ^ 2 * V n ω / 2)) P :=
    fun a n ↦ (Real.measurable_exp.comp_aemeasurable
      ((((hM n).aemeasurable.const_mul a).sub
        (((hV n).aemeasurable.const_mul (a ^ 2)).div_const 2)))).aestronglyMeasurable
  have hZlim : ∀ a : ℝ, TendstoInMeasure P (fun n ω ↦ exp (a * M n ω - a ^ 2 * V n ω / 2)) atTop
      fun ω ↦ exp (a * m ω - a ^ 2 * v ω / 2) := fun a ↦
    TendstoInMeasure.continuous_comp₂ hMm hVv (φ := fun x y ↦ exp (a * x - a ^ 2 * y / 2))
      (by fun_prop) (Eventually.of_forall (hZm a))
  -- Fatou: the limits have expectation at most one.
  have hfatou : ∀ a : ℝ, 0 < a → a ≤ 1 →
      ∫⁻ ω, ENNReal.ofReal (exp (a * m ω - a ^ 2 * v ω / 2)) ∂P ≤ 1 := fun a ha ha1 ↦
    lintegral_ofReal_le_of_tendstoInMeasure (hZm a) (hZlim a) fun n ↦ (hone n a ha ha1).le
  -- The uniform `L^r` bound for `a < 1`.
  have hbound : ∀ a : ℝ, 0 < a → a < 1 → ∀ n,
      ∫⁻ ω, ENNReal.ofReal (exp (a * M n ω - a ^ 2 * V n ω / 2)) ^ (a * (2 - a))⁻¹ ∂P ≤
        C ^ ((1 - a) / (2 - a)) := by
    intro a ha ha1 n
    have h2a : 0 < 2 - a := by linarith
    have hr : 0 ≤ (a * (2 - a))⁻¹ := (inv_pos.2 (mul_pos ha h2a)).le
    have hα : 0 ≤ a / (2 - a) := (div_pos ha h2a).le
    have hβ : 0 ≤ (2 - 2 * a) / (2 - a) := div_nonneg (by linarith) h2a.le
    have hαβ : a / (2 - a) + (2 - 2 * a) / (2 - a) = 1 := by
      field_simp
      ring
    have hpt : ∀ ω, ENNReal.ofReal (exp (a * M n ω - a ^ 2 * V n ω / 2)) ^ (a * (2 - a))⁻¹ =
        ENNReal.ofReal (exp (a / (2 - a) * (M n ω - V n ω / 2) +
          (2 - 2 * a) / (2 - a) * (M n ω / 2))) := fun ω ↦ by
      rw [ofReal_exp_rpow _ hr]
      congr 2
      field_simp
      ring
    simp_rw [hpt]
    have hMa := (hM n).aemeasurable
    have hVa := (hV n).aemeasurable
    refine (lintegral_ofReal_exp_add_le (f := fun ω ↦ M n ω - V n ω / 2)
      (g := fun ω ↦ M n ω / 2) (hMa.sub (hVa.div_const 2)) (hMa.div_const 2) hα hβ
      hαβ).trans ?_
    rw [hone₁ n, ENNReal.one_rpow, one_mul]
    calc (∫⁻ ω, ENNReal.ofReal (exp (M n ω / 2)) ∂P) ^ ((2 - 2 * a) / (2 - a))
        ≤ (C ^ (1 / 2 : ℝ)) ^ ((2 - 2 * a) / (2 - a)) := by
          gcongr
          exact lintegral_ofReal_exp_half_le hMa hVa (hVle n) (hone₁ n).le
      _ = C ^ ((1 - a) / (2 - a)) := by
          rw [← ENNReal.rpow_mul]
          congr 1
          field_simp
  -- Vitali: for `a < 1` the expectation one passes to the limit.
  have hlim_one : ∀ a : ℝ, 0 < a → a < 1 →
      ∫⁻ ω, ENNReal.ofReal (exp (a * m ω - a ^ 2 * v ω / 2)) ∂P = 1 := by
    intro a ha ha1
    have h2a : 0 < 2 - a := by linarith
    set r : ℝ≥0 := ⟨(a * (2 - a))⁻¹, (inv_pos.2 (mul_pos ha h2a)).le⟩
    have hr1 : (1 : ℝ≥0) < r := by
      rw [← NNReal.coe_lt_coe]
      change (1 : ℝ) < (a * (2 - a))⁻¹
      rw [lt_inv_comm₀ one_pos (mul_pos ha h2a), inv_one]
      nlinarith
    have hr0 : (r : ℝ≥0∞) ≠ 0 := by
      have : (0 : ℝ≥0) < r := zero_lt_one.trans hr1
      exact_mod_cast this.ne'
    set D : ℝ≥0∞ := (C ^ ((1 - a) / (2 - a))) ^ (1 / (r : ℝ))
    have hD : D ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.rpow_ne_top_of_nonneg (div_nonneg (by linarith) h2a.le) hnov)
    have hnorm : ∀ n, eLpNorm (fun ω ↦ exp (a * M n ω - a ^ 2 * V n ω / 2)) (r : ℝ≥0∞) P ≤
        (D.toNNReal : ℝ≥0∞) := fun n ↦ by
      rw [ENNReal.coe_toNNReal hD, eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 ENNReal.coe_ne_top
        (hZm a n), ENNReal.coe_toReal]
      simp_rw [Real.eNorm_eq_ofReal (exp_pos _).le]
      exact ENNReal.rpow_le_rpow (hbound a ha ha1 n) (by positivity)
    have hui := unifIntegrable_of_eLpNorm_le (p := 1)
      (by exact_mod_cast hr1) ENNReal.coe_ne_top hnorm
    have hgi : Integrable (fun ω ↦ exp (a * m ω - a ^ 2 * v ω / 2)) P :=
      integrable_exp_of_lintegral_ne_top (f := fun ω ↦ a * m ω - a ^ 2 * v ω / 2)
        ((hm.aemeasurable.const_mul a).sub
          ((hv.aemeasurable.const_mul (a ^ 2)).div_const 2)).aestronglyMeasurable
        (ne_top_of_le_ne_top ENNReal.one_ne_top (hfatou a ha ha1.le))
    have hL1 := tendsto_Lp_finite_of_tendstoInMeasure le_rfl ENNReal.one_ne_top (hZm a)
      (memLp_one_iff_integrable.2 hgi) (by simpa using hui) (hZlim a)
    have hint := tendsto_integral_of_L1' _ (Eventually.of_forall fun n ↦
      integrable_exp_of_lintegral_ne_top (f := fun ω ↦ a * M n ω - a ^ 2 * V n ω / 2)
        (((hM n).aemeasurable.const_mul a).sub
          (((hV n).aemeasurable.const_mul (a ^ 2)).div_const 2)).aestronglyMeasurable
        (by rw [hone n a ha ha1.le]; exact ENNReal.one_ne_top)) hL1
    have hint1 : ∀ n, ∫ ω, exp (a * M n ω - a ^ 2 * V n ω / 2) ∂P = 1 := fun n ↦ by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ (exp_pos _).le) (hZm a n),
        hone n a ha ha1.le, ENNReal.toReal_one]
    simp_rw [hint1] at hint
    rw [← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ fun ω ↦ (exp_pos _).le),
      ← tendsto_nhds_unique tendsto_const_nhds hint, ENNReal.ofReal_one]
  -- The expectations of `exp (m - v / 2)` and of `exp (m / 2)`.
  set x := ∫⁻ ω, ENNReal.ofReal (exp (m ω - v ω / 2)) ∂P with hx
  have hx1 : x ≤ 1 := by simpa using hfatou 1 one_pos le_rfl
  have hhalf : ∫⁻ ω, ENNReal.ofReal (exp (m ω / 2)) ∂P ≤ C ^ (1 / 2 : ℝ) :=
    lintegral_ofReal_exp_half_le hm.aemeasurable hv.aemeasurable (ae_of_all _ fun _ ↦ le_rfl)
      hx1
  -- Hölder's inequality with weights `2 a - 1` and `2 - 2 a`.
  have hkey : ∀ a : ℝ, 1 / 2 < a → a < 1 → 1 ≤ x ^ (2 * a - 1) * C ^ (1 - a) := by
    intro a ha ha1
    have hα : 0 ≤ 2 * a - 1 := by linarith
    have hβ : 0 ≤ 2 - 2 * a := by linarith
    calc (1 : ℝ≥0∞) = ∫⁻ ω, ENNReal.ofReal (exp (a * m ω - a ^ 2 * v ω / 2)) ∂P :=
          (hlim_one a (by linarith) ha1).symm
      _ ≤ ∫⁻ ω, ENNReal.ofReal (exp ((2 * a - 1) * (m ω - v ω / 2) + (2 - 2 * a) * (m ω / 2)))
            ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hv0] with ω hω
          have hω : 0 ≤ v ω := hω
          gcongr
          nlinarith [mul_nonneg (sq_nonneg (a - 1)) hω]
      _ ≤ x ^ (2 * a - 1) * (∫⁻ ω, ENNReal.ofReal (exp (m ω / 2)) ∂P) ^ (2 - 2 * a) :=
          lintegral_ofReal_exp_add_le (f := fun ω ↦ m ω - v ω / 2) (g := fun ω ↦ m ω / 2)
            (hm.aemeasurable.sub (hv.aemeasurable.div_const 2))
            (hm.aemeasurable.div_const 2) hα hβ (by ring)
      _ ≤ x ^ (2 * a - 1) * (C ^ (1 / 2 : ℝ)) ^ (2 - 2 * a) := by gcongr
      _ = x ^ (2 * a - 1) * C ^ (1 - a) := by
          rw [← ENNReal.rpow_mul]
          congr 2
          ring
  -- Letting `a → 1`.
  have hxt : x ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hx1
  have hkey' : ∀ a : ℝ, 1 / 2 < a → a < 1 → 1 ≤ x.toReal ^ (2 * a - 1) * C.toReal ^ (1 - a) := by
    intro a ha ha1
    have h := hkey a ha ha1
    rw [ENNReal.toReal_rpow, ENNReal.toReal_rpow, ← ENNReal.toReal_mul]
    exact (ENNReal.toReal_le_toReal ENNReal.one_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) hxt)
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) hnov))).2 h |>.trans_eq' ENNReal.toReal_one.symm
  have hx0 : x.toReal ≠ 0 := by
    intro h0
    have h := hkey' (3 / 4) (by norm_num) (by norm_num)
    rw [h0, Real.zero_rpow (by norm_num), zero_mul] at h
    exact absurd h (by norm_num)
  have hC0 : C.toReal ≠ 0 := by
    intro h0
    have h := hkey' (3 / 4) (by norm_num) (by norm_num)
    rw [h0, Real.zero_rpow (by norm_num), mul_zero] at h
    exact absurd h (by norm_num)
  have htend : Tendsto (fun a : ℝ ↦ x.toReal ^ (2 * a - 1) * C.toReal ^ (1 - a)) (𝓝[<] 1)
      (𝓝 (x.toReal ^ (2 * 1 - 1 : ℝ) * C.toReal ^ (1 - 1 : ℝ))) := by
    refine ((Real.continuousAt_const_rpow hx0).tendsto.comp ?_).mul
      ((Real.continuousAt_const_rpow hC0).tendsto.comp ?_)
    · exact ((continuous_const.mul continuous_id).sub
        continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · exact (continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ a in 𝓝[<] (1 : ℝ), 1 ≤ x.toReal ^ (2 * a - 1) * C.toReal ^ (1 - a) := by
    filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with a ha
    exact hkey' a ha.1 ha.2
  have hge := ge_of_tendsto htend hev
  norm_num at hge
  refine le_antisymm hx1 ?_
  rw [← ENNReal.ofReal_toReal hxt]
  exact ENNReal.one_le_ofReal.2 hge

/-- **Novikov's condition: `L¹` convergence of the densities.** Under the hypotheses of
`lintegral_ofReal_exp_sub_half_eq_one`, the densities `exp (M n - V n / 2)` converge to
`exp (m - v / 2)` in `L¹`. -/
theorem tendsto_lintegral_enorm_exp_sub_half [IsProbabilityMeasure P] {M V : ℕ → Ω → ℝ}
    {m v : Ω → ℝ} (hM : ∀ n, AEStronglyMeasurable (M n) P)
    (hV : ∀ n, AEStronglyMeasurable (V n) P) (hMm : TendstoInMeasure P M atTop m)
    (hVv : TendstoInMeasure P V atTop v) (hVle : ∀ n, V n ≤ᵐ[P] v) (hv0 : 0 ≤ᵐ[P] v)
    (hnov : ∫⁻ ω, ENNReal.ofReal (exp (v ω / 2)) ∂P ≠ ∞)
    (hone : ∀ n, ∀ a : ℝ, 0 < a → a ≤ 1 →
      ∫⁻ ω, ENNReal.ofReal (exp (a * M n ω - a ^ 2 * V n ω / 2)) ∂P = 1) :
    Tendsto (fun n ↦ ∫⁻ ω, ‖exp (M n ω - V n ω / 2) - exp (m ω - v ω / 2)‖ₑ ∂P) atTop (𝓝 0) := by
  have hm : AEStronglyMeasurable m P := hMm.aestronglyMeasurable hM
  have hv : AEStronglyMeasurable v P := hVv.aestronglyMeasurable hV
  have h1 := lintegral_ofReal_exp_sub_half_eq_one hM hV hMm hVv hVle hv0 hnov hone
  have hone₁ : ∀ n, ∫⁻ ω, ENNReal.ofReal (exp (M n ω - V n ω / 2)) ∂P = 1 := fun n ↦ by
    simpa using hone n 1 one_pos le_rfl
  have hMV : ∀ n, AEStronglyMeasurable (fun ω ↦ M n ω - V n ω / 2) P := fun n ↦
    ((hM n).aemeasurable.sub ((hV n).aemeasurable.div_const 2)).aestronglyMeasurable
  have hmv : AEStronglyMeasurable (fun ω ↦ m ω - v ω / 2) P :=
    (hm.aemeasurable.sub (hv.aemeasurable.div_const 2)).aestronglyMeasurable
  have hZm : ∀ n, AEStronglyMeasurable (fun ω ↦ exp (M n ω - V n ω / 2)) P := fun n ↦
    Real.continuous_exp.comp_aestronglyMeasurable (hMV n)
  have hZi : ∀ n, Integrable (fun ω ↦ exp (M n ω - V n ω / 2)) P := fun n ↦
    integrable_exp_of_lintegral_ne_top (hMV n) (by rw [hone₁ n]; exact ENNReal.one_ne_top)
  have hzi : Integrable (fun ω ↦ exp (m ω - v ω / 2)) P :=
    integrable_exp_of_lintegral_ne_top hmv (by rw [h1]; exact ENNReal.one_ne_top)
  refine tendsto_lintegral_enorm_sub_of_tendstoInMeasure
    (fun n ↦ ae_of_all _ fun ω ↦ (exp_pos _).le) hZi hzi
    (TendstoInMeasure.continuous_comp₂ hMm hVv (φ := fun x y ↦ exp (x - y / 2)) (by fun_prop)
      (Eventually.of_forall hZm)) fun n ↦ ?_
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ (exp_pos _).le) (hZm n),
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ (exp_pos _).le)
      (Real.continuous_exp.comp_aestronglyMeasurable hmv), hone₁ n, h1]

end Abstract

/-! ### Factorizations under `L¹` limits of densities -/

section Transfer

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]

private theorem integral_map_restrict_withDensity {Z : Ω → ℝ} (hZ : Measurable Z)
    (hZ0 : ∀ ω, 0 ≤ Z ω) {Y : Ω → E} (hY : Measurable Y) {A : Set Ω} (hA : MeasurableSet A)
    (f : E →ᵇ ℝ) :
    ∫ x, f x ∂((P.withDensity fun ω ↦ ENNReal.ofReal (Z ω)).restrict A).map Y =
      ∫ ω in A, Z ω * f (Y ω) ∂P := by
  rw [integral_map hY.aemeasurable f.continuous.aestronglyMeasurable, restrict_withDensity hA,
    integral_withDensity_eq_integral_toReal_smul hZ.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hZ0 _), smul_eq_mul]

private theorem toReal_withDensity_apply {Z : Ω → ℝ} (hZ0 : ∀ ω, 0 ≤ Z ω) (hZi : Integrable Z P)
    {A : Set Ω} (hA : MeasurableSet A) :
    ((P.withDensity fun ω ↦ ENNReal.ofReal (Z ω)) A).toReal = ∫ ω in A, Z ω ∂P := by
  rw [withDensity_apply _ hA, ← ofReal_integral_eq_lintegral_ofReal hZi.integrableOn
    (ae_of_all _ fun ω ↦ hZ0 ω), ENNReal.toReal_ofReal (setIntegral_nonneg hA fun ω _ ↦ hZ0 ω)]

/-- A factorization `Q (A ∩ Y⁻¹ B) = Q A γ B` in integral form. -/
private theorem setIntegral_mul_comp_eq {γ : Measure E}
    {Z : Ω → ℝ} (hZ : Measurable Z) (hZ0 : ∀ ω, 0 ≤ Z ω) (hZi : Integrable Z P) {Y : Ω → E}
    (hY : Measurable Y) {A : Set Ω} (hA : MeasurableSet A)
    (hfac : ∀ B, MeasurableSet B →
      P.withDensity (fun ω ↦ ENNReal.ofReal (Z ω)) (A ∩ Y ⁻¹' B) =
        P.withDensity (fun ω ↦ ENNReal.ofReal (Z ω)) A * γ B) (f : E →ᵇ ℝ) :
    ∫ ω in A, Z ω * f (Y ω) ∂P = (∫ ω in A, Z ω ∂P) * ∫ x, f x ∂γ := by
  set Q := P.withDensity fun ω ↦ ENNReal.ofReal (Z ω)
  have hμ : (Q.restrict A).map Y = Q A • γ := by
    refine Measure.ext fun B hB ↦ ?_
    rw [Measure.map_apply hY hB, Measure.restrict_apply (hY hB), inter_comm, hfac B hB,
      smul_apply, smul_eq_mul]
  rw [← integral_map_restrict_withDensity hZ hZ0 hY hA f, hμ, integral_smul_measure,
    toReal_withDensity_apply hZ0 hZi hA, smul_eq_mul]

/-- **Factorizations pass to `L¹` limits of densities.** Let `Z n → z` in `L¹(P)` be nonnegative
densities and `Y n → y` in measure. If, under each `Z n · P`, the event `A` and `Y n` factor
with the law `γ` for `Y n`, then under `z · P` the event `A` and `y` factor with the law `γ`. -/
theorem withDensity_inter_preimage_of_tendsto {γ : Measure E}
    [IsFiniteMeasure γ] {Z : ℕ → Ω → ℝ} {z : Ω → ℝ} (hZ : ∀ n, Measurable (Z n))
    (hz : Measurable z) (hZ0 : ∀ n ω, 0 ≤ Z n ω) (hz0 : ∀ ω, 0 ≤ z ω)
    (hZi : ∀ n, Integrable (Z n) P) (hzi : Integrable z P)
    (hZz : Tendsto (fun n ↦ ∫⁻ ω, ‖Z n ω - z ω‖ₑ ∂P) atTop (𝓝 0)) {Y : ℕ → Ω → E} {y : Ω → E}
    (hY : ∀ n, Measurable (Y n)) (hy : Measurable y) (hYy : TendstoInMeasure P Y atTop y)
    {A : Set Ω} (hA : MeasurableSet A)
    (hfac : ∀ n, ∀ B, MeasurableSet B →
      P.withDensity (fun ω ↦ ENNReal.ofReal (Z n ω)) (A ∩ Y n ⁻¹' B) =
        P.withDensity (fun ω ↦ ENNReal.ofReal (Z n ω)) A * γ B)
    {B : Set E} (hB : MeasurableSet B) :
    P.withDensity (fun ω ↦ ENNReal.ofReal (z ω)) (A ∩ y ⁻¹' B) =
      P.withDensity (fun ω ↦ ENNReal.ofReal (z ω)) A * γ B := by
  set Q := P.withDensity fun ω ↦ ENNReal.ofReal (z ω)
  have hQ : IsFiniteMeasure Q := isFiniteMeasure_withDensity_ofReal hzi.2
  have hle : ∀ n, ∫⁻ ω in A, ‖Z n ω - z ω‖ₑ ∂P ≤ ∫⁻ ω, ‖Z n ω - z ω‖ₑ ∂P := fun n ↦
    setLIntegral_le_lintegral _ _
  -- The masses of `A`.
  have hmass : Tendsto (fun n ↦ ∫ ω in A, Z n ω ∂P) atTop (𝓝 (∫ ω in A, z ω ∂P)) :=
    tendsto_integral_of_L1 z hzi.aestronglyMeasurable.restrict
      (Eventually.of_forall fun n ↦ (hZi n).restrict)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hZz (fun _ ↦ bot_le) hle)
  -- The integrals of a bounded continuous function.
  have hfun : ∀ f : E →ᵇ ℝ, Tendsto (fun n ↦ ∫ ω in A, Z n ω * f (Y n ω) ∂P) atTop
      (𝓝 (∫ ω in A, z ω * f (y ω) ∂P)) := by
    intro f
    -- The fluctuation of `f` along the convergence in measure.
    have hosc : Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal (z ω) * ‖f (Y n ω) - f (y ω)‖ₑ ∂P) atTop
        (𝓝 0) := by
      refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
      obtain ⟨ms, hms, hae⟩ := (hYy.comp hns).exists_seq_tendsto_ae
      refine ⟨ms, ?_⟩
      have hbound : ∫⁻ ω, ENNReal.ofReal (z ω) * (2 * ‖f‖ₑ) ∂P ≠ ∞ := by
        rw [lintegral_mul_const _ hz.ennreal_ofReal]
        refine ENNReal.mul_ne_top ?_ (ENNReal.mul_ne_top ENNReal.ofNat_ne_top eNorm_ne_top)
        rw [← ofReal_integral_eq_lintegral_ofReal hzi (ae_of_all _ hz0)]
        exact ENNReal.ofReal_ne_top
      have h := tendsto_lintegral_of_dominated_convergence (μ := P)
        (F := fun k ω ↦ ENNReal.ofReal (z ω) * ‖f (Y (ns (ms k)) ω) - f (y ω)‖ₑ)
        (f := fun _ ↦ 0) (fun ω ↦ ENNReal.ofReal (z ω) * (2 * ‖f‖ₑ))
        (fun k ↦ hz.ennreal_ofReal.mul
          ((f.continuous.measurable.comp (hY _)).sub (f.continuous.measurable.comp hy)).eNorm)
        (fun k ↦ ae_of_all _ fun ω ↦ by
          dsimp only
          gcongr
          calc ‖f (Y (ns (ms k)) ω) - f (y ω)‖ₑ
              = ENNReal.ofReal ‖f (Y (ns (ms k)) ω) - f (y ω)‖ := (ofReal_norm _).symm
            _ ≤ ENNReal.ofReal (2 * ‖f‖) := ENNReal.ofReal_le_ofReal (by
                rw [← dist_eq_norm]
                exact f.dist_le_two_norm _ _)
            _ = 2 * ‖f‖ₑ := by
                rw [ENNReal.ofReal_mul zero_le_two, ofReal_norm, ENNReal.ofReal_ofNat]) hbound
        (by
          filter_upwards [hae] with ω hω
          have h0 : Tendsto (fun k ↦ ‖f (Y (ns (ms k)) ω) - f (y ω)‖ₑ) atTop (𝓝 0) := by
            have := ((f.continuous.tendsto (y ω)).comp hω).sub_const (f (y ω))
            have h' := (continuous_eNorm.tendsto _).comp this
            simpa [Function.comp_def] using h'
          simpa using ENNReal.Tendsto.const_mul h0 (Or.inr ENNReal.ofReal_ne_top))
      simpa using h
    refine tendsto_integral_of_L1 _ ((hz.mul (f.continuous.measurable.comp hy)).aestronglyMeasurable
      |>.restrict) (Eventually.of_forall fun n ↦ ((hZi n).mul_bdd
        (f.continuous.measurable.comp (hY n)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ f.norm_coe_le_norm _)).restrict) ?_
    have hpt : ∀ n ω, ‖Z n ω * f (Y n ω) - z ω * f (y ω)‖ₑ ≤
        ‖f‖ₑ * ‖Z n ω - z ω‖ₑ + ENNReal.ofReal (z ω) * ‖f (Y n ω) - f (y ω)‖ₑ := by
      intro n ω
      have heq : Z n ω * f (Y n ω) - z ω * f (y ω) =
          (Z n ω - z ω) * f (Y n ω) + z ω * (f (Y n ω) - f (y ω)) := by ring
      rw [heq]
      refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [eNorm_mul, mul_comm]
        gcongr
        rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (f.norm_coe_le_norm _)
      · rw [eNorm_mul, Real.eNorm_eq_ofReal (hz0 ω)]
    have hsum : Tendsto (fun n ↦ ‖f‖ₑ * ∫⁻ ω, ‖Z n ω - z ω‖ₑ ∂P +
        ∫⁻ ω, ENNReal.ofReal (z ω) * ‖f (Y n ω) - f (y ω)‖ₑ ∂P) atTop (𝓝 0) := by
      simpa using (ENNReal.Tendsto.const_mul hZz (Or.inr eNorm_ne_top)).add hosc
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ bot_le)
      fun n ↦ ?_
    calc ∫⁻ ω in A, ‖Z n ω * f (Y n ω) - z ω * f (y ω)‖ₑ ∂P
        ≤ ∫⁻ ω, ‖Z n ω * f (Y n ω) - z ω * f (y ω)‖ₑ ∂P := setLIntegral_le_lintegral _ _
      _ ≤ ∫⁻ ω, (‖f‖ₑ * ‖Z n ω - z ω‖ₑ +
            ENNReal.ofReal (z ω) * ‖f (Y n ω) - f (y ω)‖ₑ) ∂P := lintegral_mono (hpt n)
      _ = _ := by
          rw [lintegral_add_left' (f := fun ω ↦ ‖f‖ₑ * ‖Z n ω - z ω‖ₑ)
              ((((hZ n).sub hz).eNorm.const_mul _).aemeasurable),
            lintegral_const_mul' _ _ eNorm_ne_top]
  -- The limit factorization.
  have hfin : IsFiniteMeasure (Q A • γ) := ⟨by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (measure_lt_top Q A) (measure_lt_top γ _)⟩
  have hμ : (Q.restrict A).map y = Q A • γ := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
    rw [integral_map_restrict_withDensity hz hz0 hy hA f, integral_smul_measure,
      toReal_withDensity_apply hz0 hzi hA, smul_eq_mul]
    refine tendsto_nhds_unique (hfun f) ?_
    simp_rw [setIntegral_mul_comp_eq (hZ _) (hZ0 _) (hZi _) (hY _) hA (hfac _) f]
    exact hmass.mul_const _
  have h := congrArg (fun μ : Measure E ↦ μ B) hμ
  simp only [Measure.map_apply hy hB, Measure.restrict_apply (hy hB), smul_apply,
    smul_eq_mul] at h
  rw [inter_comm, h]

end Transfer

/-! ### Truncation of a square integrable function -/

section Truncation

theorem abs_max_neg_min_le_abs {n : ℝ} (hn : 0 ≤ n) (x : ℝ) : |max (-n) (min x n)| ≤ |x| :=
  abs_le.2 ⟨le_max_of_le_right (le_min (neg_abs_le x) (by linarith [abs_nonneg x])),
    max_le (by linarith [abs_nonneg x]) ((min_le_left _ _).trans (le_abs_self x))⟩

/-- The truncations `max (-n) (min f n)` of a square integrable function converge to it in
`L²`, on a finite measure space. -/
theorem tendsto_eLpNorm_max_neg_min_sub {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : MemLp f 2 μ) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun x ↦ max (-(n : ℝ)) (min (f x) n) - f x) 2 μ) atTop
      (𝓝 0) := by
  have hcont : ∀ n : ℕ, Continuous fun x : ℝ ↦ max (-(n : ℝ)) (min x n) := fun n ↦ by fun_prop
  have hm : ∀ n : ℕ, AEStronglyMeasurable (fun x ↦ max (-(n : ℝ)) (min (f x) n)) μ := fun n ↦
    (hcont n).comp_aestronglyMeasurable hf.aestronglyMeasurable
  refine tendsto_Lp_finite_of_tendsto_ae (by norm_num) (by norm_num) hm hf
    ((unifIntegrable_const (by norm_num) (by norm_num) hf).ae_mono hm fun n ↦ ae_of_all _
      fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
  · simp only [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (abs_max_neg_min_le_abs (Nat.cast_nonneg n) _)
  · refine tendsto_atTop_of_eventually_const (i₀ := ⌈|f x|⌉₊) fun n hn ↦ ?_
    have hn' : |f x| ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.2 hn)
    have h₁ : f x ≤ n := (le_abs_self _).trans hn'
    have h₂ : -(n : ℝ) ≤ f x := by linarith [neg_abs_le (f x)]
    rw [min_eq_left h₁, max_eq_right h₂]

end Truncation

/-! ### Novikov's condition for a Brownian drift -/

section Brownian

variable {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {u : ℝ≥0 → Ω → ℝ}

/-- The energy on a shorter horizon is smaller. -/
theorem wienerDriftEnergy_le_of_le {q r : ℝ≥0} (hqr : q ≤ r) {ω : Ω}
    (h : Integrable (fun x ↦ u x ω ^ 2) (timeMeasure r)) :
    wienerDriftEnergy q u ω ≤ wienerDriftEnergy r u ω :=
  integral_mono_measure (timeMeasure_mono hqr) (ae_of_all _ fun _ ↦ sq_nonneg _) h

private theorem le_two_mul_exp_half {x : ℝ} : x ≤ 2 * exp (x / 2) := by
  linarith [Real.add_one_le_exp (x / 2), exp_pos (x / 2)]

/-- Novikov's condition on a horizon gives it on every shorter horizon. -/
theorem integrable_exp_wienerDriftEnergy_of_le (hu : IsStronglyPredictable ℱ u) {q r : ℝ≥0}
    (hqr : q ≤ r) (hsq : ∀ᵐ ω ∂P, Integrable (fun x ↦ u x ω ^ 2) (timeMeasure r))
    (hnov : Integrable (fun ω ↦ exp (wienerDriftEnergy r u ω / 2)) P) :
    Integrable (fun ω ↦ exp (wienerDriftEnergy q u ω / 2)) P := by
  refine hnov.mono'
    (((stronglyMeasurable_wienerDriftEnergy hu q).measurable.div_const 2).exp.aestronglyMeasurable)
    ?_
  filter_upwards [hsq] with ω hω
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  gcongr
  exact wienerDriftEnergy_le_of_le hqr hω

/-- **Novikov's condition gives a square integrable drift.** -/
theorem memLp_uncurry_of_novikov [IsFiniteMeasure P] (hu : IsStronglyPredictable ℱ u)
    {r : ℝ≥0} (hsq : ∀ᵐ ω ∂P, Integrable (fun x ↦ u x ω ^ 2) (timeMeasure r))
    (hnov : Integrable (fun ω ↦ exp (wienerDriftEnergy r u ω / 2)) P) :
    MemLp (Function.uncurry u) 2 (ℱ.predictableMeasure P r) := by
  rw [ℱ.memLp_predictableMeasure_iff (P := P) hu r 2]
  have hm : AEStronglyMeasurable (Function.uncurry u) ((timeMeasure r).prod P) :=
    (hu.mono ℱ.predictable_le_prod).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm, integrable_prod_iff'
    (f := fun p ↦ Function.uncurry u p ^ 2) (hm.pow 2)]
  refine ⟨hsq, ?_⟩
  refine (hnov.const_mul 2).mono' ?_ (ae_of_all _ fun ω ↦ ?_)
  · exact ((hu.mono ℱ.predictable_le_prod).pow 2).norm.integral_prod_left.aestronglyMeasurable
  · have heq : ∫ x, ‖Function.uncurry u (x, ω) ^ 2‖ ∂timeMeasure r = wienerDriftEnergy r u ω := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp [Function.uncurry]
    rw [heq, Real.norm_eq_abs, abs_of_nonneg (wienerDriftEnergy_nonneg r u ω)]
    exact le_two_mul_exp_half

/-- The drift integral is linear in a square integrable drift. -/
theorem wienerDriftIntegral_const_mul_ae_eq (hW : IsFilteredPreBrownianReal ℱ W P) {r : ℝ≥0}
    (h : MemLp (Function.uncurry u) 2 (ℱ.predictableMeasure P r)) (c : ℝ) :
    wienerDriftIntegral hW r (fun x ω ↦ c * u x ω) =ᵐ[P]
      fun ω ↦ c * wienerDriftIntegral hW r u ω := by
  have hc : MemLp (Function.uncurry fun x ω ↦ c * u x ω) 2 (ℱ.predictableMeasure P r) :=
    h.const_smul c
  rw [wienerDriftIntegral_of_memLp hW hc, wienerDriftIntegral_of_memLp hW h]
  have hto : hc.toLp _ = c • h.toLp (Function.uncurry u) := MemLp.toLp_const_smul c h
  rw [hto, map_smul]
  filter_upwards [Lp.coeFn_smul c (hW.l2Integral r (h.toLp _))] with ω hω
  rw [hω]
  rfl

theorem wienerDriftEnergy_const_mul (r : ℝ≥0) (u : ℝ≥0 → Ω → ℝ) (c : ℝ) (ω : Ω) :
    wienerDriftEnergy r (fun x ω ↦ c * u x ω) ω = c ^ 2 * wienerDriftEnergy r u ω := by
  rw [wienerDriftEnergy, wienerDriftEnergy, ← integral_const_mul]
  congr 1
  funext x
  ring

/-- Time-product `L²` approximation of a square integrable drift gives convergence in
probability of the drift integrals. -/
theorem tendstoInMeasure_wienerDriftIntegral_of_memLp (hW : IsFilteredPreBrownianReal ℱ W P)
    {h : ℕ → ℝ≥0 → Ω → ℝ} {r : ℝ≥0}
    (hmem : ∀ k, MemLp (Function.uncurry (h k)) 2 (ℱ.predictableMeasure P r))
    (hmu : MemLp (Function.uncurry u) 2 (ℱ.predictableMeasure P r))
    (hlim : Tendsto (fun k ↦ eLpNorm (Function.uncurry (h k) - Function.uncurry u) 2
      (ℱ.predictableMeasure P r)) atTop (𝓝 0)) :
    TendstoInMeasure P (fun k ↦ wienerDriftIntegral hW r (h k)) atTop
      (wienerDriftIntegral hW r u) := by
  have heq : (fun k ↦ wienerDriftIntegral hW r (h k)) =
      fun k ↦ ⇑(hW.l2Integral r ((hmem k).toLp _)) :=
    funext fun k ↦ wienerDriftIntegral_of_memLp hW (hmem k)
  rw [heq, wienerDriftIntegral_of_memLp hW hmu]
  exact tendstoInMeasure_of_tendsto_Lp ((hW.l2Integral r).continuous.tendsto _ |>.comp
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hmem _ hmu).2 hlim))

end Brownian

/-! ### Girsanov's theorem under Novikov's condition -/

section Girsanov

variable {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {u : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

theorem isStronglyPredictable_max_neg_min (hu : IsStronglyPredictable ℱ u) (n : ℕ) :
    IsStronglyPredictable ℱ fun x ω ↦ max (-(n : ℝ)) (min (u x ω) n) :=
  (show Continuous fun y : ℝ ↦ max (-(n : ℝ)) (min y n) by fun_prop).comp_stronglyMeasurable hu

theorem abs_max_neg_min_le_natCast (n : ℕ) (y : ℝ) : |max (-(n : ℝ)) (min y n)| ≤ n :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_right _ _)⟩

theorem tendsto_max_neg_min_natCast (x : ℝ) :
    Tendsto (fun n : ℕ ↦ max (-(n : ℝ)) (min x n)) atTop (𝓝 x) := by
  refine tendsto_atTop_of_eventually_const (i₀ := ⌈|x|⌉₊) fun n hn ↦ ?_
  have hn' : |x| ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.2 hn)
  rw [min_eq_left ((le_abs_self _).trans hn'), max_eq_right (by linarith [neg_abs_le x])]

/-- The path integral `∫_0^t u` of a drift whose paths are square integrable on `(0, T]` is the
limit of the path integrals of its truncations. -/
theorem tendsto_wienerDriftShift_max_neg_min (hu : IsStronglyPredictable ℱ u) {t : ℝ≥0}
    (htT : t ≤ T) {ω : Ω} (hω : Integrable (fun x ↦ u x ω ^ 2) (timeMeasure T)) :
    Tendsto (fun n : ℕ ↦ wienerDriftShift t (fun x ω ↦ max (-(n : ℝ)) (min (u x ω) n)) ω) atTop
      (𝓝 (wienerDriftShift t u ω)) := by
  have hsec : ∀ (v : ℝ≥0 → Ω → ℝ), IsStronglyPredictable ℱ v →
      AEStronglyMeasurable (fun x ↦ v x ω) (timeMeasure t) := fun v hv ↦
    ((hv.mono ℱ.predictable_le_prod).comp_measurable
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hi : Integrable (fun x ↦ u x ω) (timeMeasure t) :=
    (((memLp_two_iff_integrable_sq (hsec u hu)).2
      (hω.mono_measure (timeMeasure_mono htT))).integrable (by norm_num))
  exact tendsto_integral_of_dominated_convergence (fun x ↦ |u x ω|)
    (fun n ↦ hsec _ (isStronglyPredictable_max_neg_min hu n)) hi.abs
    (fun n ↦ ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]
      exact abs_max_neg_min_le_abs (Nat.cast_nonneg n) _)
    (ae_of_all _ fun x ↦ tendsto_max_neg_min_natCast _)

/-- Truncation decreases the energy. -/
theorem wienerDriftEnergy_max_neg_min_le {q : ℝ≥0} {ω : Ω}
    (hω : Integrable (fun x ↦ u x ω ^ 2) (timeMeasure q)) (n : ℕ) :
    wienerDriftEnergy q (fun x ω ↦ max (-(n : ℝ)) (min (u x ω) n)) ω ≤ wienerDriftEnergy q u ω := by
  refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hω (ae_of_all _ fun x ↦ ?_)
  change max (-(n : ℝ)) (min (u x ω) n) ^ 2 ≤ u x ω ^ 2
  rw [← sq_abs, ← sq_abs (u x ω)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_max_neg_min_le_abs (Nat.cast_nonneg n) _) 2

/-- The energies of the truncations converge in probability, when the paths are square
integrable. -/
theorem tendstoInMeasure_wienerDriftEnergy_max_neg_min [IsFiniteMeasure P]
    (hu : IsStronglyPredictable ℱ u) {q : ℝ≥0}
    (hsq : ∀ᵐ ω ∂P, Integrable (fun x ↦ u x ω ^ 2) (timeMeasure q)) :
    TendstoInMeasure P (fun n : ℕ ↦ wienerDriftEnergy q
      (fun x ω ↦ max (-(n : ℝ)) (min (u x ω) n))) atTop (wienerDriftEnergy q u) := by
  refine tendstoInMeasure_of_tendsto_ae (fun n ↦ (stronglyMeasurable_wienerDriftEnergy
    (isStronglyPredictable_max_neg_min hu n) q).aestronglyMeasurable) ?_
  filter_upwards [hsq] with ω hω
  refine tendsto_integral_of_dominated_convergence (fun x ↦ u x ω ^ 2)
    (fun n ↦ ((((isStronglyPredictable_max_neg_min hu n).mono ℱ.predictable_le_prod).comp_measurable
      (measurable_id.prodMk measurable_const)).pow 2).aestronglyMeasurable) hω
    (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ (tendsto_max_neg_min_natCast _).pow 2)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, ← sq_abs (u x ω)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_max_neg_min_le_abs (Nat.cast_nonneg n) _) 2

/-- The drift integrals of the truncations converge in probability, under Novikov's condition. -/
theorem tendstoInMeasure_wienerDriftIntegral_max_neg_min (hW : IsFilteredPreBrownianReal ℱ W P)
    (hu : IsStronglyPredictable ℱ u) {q : ℝ≥0}
    (hsq : ∀ᵐ ω ∂P, Integrable (fun x ↦ u x ω ^ 2) (timeMeasure q))
    (hnov : Integrable (fun ω ↦ exp (wienerDriftEnergy q u ω / 2)) P) :
    TendstoInMeasure P (fun n : ℕ ↦ wienerDriftIntegral hW q
      (fun x ω ↦ max (-(n : ℝ)) (min (u x ω) n))) atTop (wienerDriftIntegral hW q u) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hmu := memLp_uncurry_of_novikov hu hsq hnov
  exact tendstoInMeasure_wienerDriftIntegral_of_memLp hW (fun n ↦ memLp_uncurry_of_bound
    (isStronglyPredictable_max_neg_min hu n)
    (fun x ω ↦ abs_max_neg_min_le_natCast n (u x ω)) q) hmu (tendsto_eLpNorm_max_neg_min_sub hmu)

/-- **Novikov's condition: the truncated densities.** Under Novikov's condition on `[0, T]` and
for `q ≤ T`, the density of `u` on the horizon `q` has expectation one, and the densities of the
truncations `max (-n) (min u n)` converge to it in `L¹`. -/
theorem lintegral_wienerDriftDensity_eq_one_and_tendsto (hW : IsFilteredPreBrownianReal ℱ W P)
    (hu : IsStronglyPredictable ℱ u)
    (hsq : ∀ᵐ ω ∂P, Integrable (fun x ↦ u x ω ^ 2) (timeMeasure T))
    (hnov : Integrable (fun ω ↦ exp (wienerDriftEnergy T u ω / 2)) P) {q : ℝ≥0} (hqT : q ≤ T) :
    ∫⁻ ω, ENNReal.ofReal (wienerDriftDensity hW q u ω) ∂P = 1 ∧
      Tendsto (fun n : ℕ ↦ ∫⁻ ω, ‖wienerDriftDensity hW q
        (fun x ω ↦ max (-(n : ℝ)) (min (u x ω) n)) ω - wienerDriftDensity hW q u ω‖ₑ ∂P)
        atTop (𝓝 0) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hsq' : ∀ᵐ ω ∂P, Integrable (fun x ↦ u x ω ^ 2) (timeMeasure q) :=
    hsq.mono fun ω hω ↦ hω.mono_measure (timeMeasure_mono hqT)
  have hnov' := integrable_exp_wienerDriftEnergy_of_le hu hqT hsq hnov
  set v : ℕ → ℝ≥0 → Ω → ℝ := fun n x ω ↦ max (-(n : ℝ)) (min (u x ω) n)
  have hv : ∀ n, IsStronglyPredictable ℱ (v n) := isStronglyPredictable_max_neg_min hu
  have hvK : ∀ n x ω, |v n x ω| ≤ n := fun n x ω ↦ abs_max_neg_min_le_natCast n (u x ω)
  have hmv : ∀ n, MemLp (Function.uncurry (v n)) 2 (ℱ.predictableMeasure P q) := fun n ↦
    memLp_uncurry_of_bound (hv n) (hvK n) q
  have hI := tendstoInMeasure_wienerDriftIntegral_max_neg_min hW hu hsq' hnov'
  have hE := tendstoInMeasure_wienerDriftEnergy_max_neg_min (P := P) hu hsq'
  have hVle : ∀ n, wienerDriftEnergy q (v n) ≤ᵐ[P] wienerDriftEnergy q u := fun n ↦ by
    filter_upwards [hsq'] with ω hω
    exact wienerDriftEnergy_max_neg_min_le hω n
  have hone : ∀ n, ∀ a : ℝ, 0 < a → a ≤ 1 → ∫⁻ ω, ENNReal.ofReal (exp (a *
      wienerDriftIntegral hW q (v n) ω - a ^ 2 * wienerDriftEnergy q (v n) ω / 2)) ∂P = 1 := by
    intro n a ha _
    have hav : IsStronglyPredictable ℱ fun x ω ↦ a * v n x ω := (hv n).const_mul a
    have haK : ∀ x ω, |a * v n x ω| ≤ |a| * n := fun x ω ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hvK n x ω) (abs_nonneg a)
    have h1 := integral_wienerDriftDensity hW hav haK q
    rw [← ENNReal.ofReal_one, ← h1, ofReal_integral_eq_lintegral_ofReal
      (integrable_wienerDriftDensity hW hav haK q)
      (ae_of_all _ fun ω ↦ (wienerDriftDensity_pos hW q _ ω).le)]
    refine lintegral_congr_ae ?_
    filter_upwards [wienerDriftIntegral_const_mul_ae_eq hW (hmv n) a] with ω hω
    rw [wienerDriftDensity, hω, wienerDriftEnergy_const_mul]
  have hnovl : ∫⁻ ω, ENNReal.ofReal (exp (wienerDriftEnergy q u ω / 2)) ∂P ≠ ∞ :=
    hnov'.lintegral_lt_top.ne
  have hIm : ∀ n, AEStronglyMeasurable (wienerDriftIntegral hW q (v n)) P := fun n ↦
    (stronglyMeasurable_wienerDriftIntegral hW q _).aestronglyMeasurable
  have hEm : ∀ n, AEStronglyMeasurable (wienerDriftEnergy q (v n)) P := fun n ↦
    (stronglyMeasurable_wienerDriftEnergy (hv n) q).aestronglyMeasurable
  have hv0 : 0 ≤ᵐ[P] wienerDriftEnergy q u := ae_of_all _ (wienerDriftEnergy_nonneg q u)
  exact ⟨lintegral_ofReal_exp_sub_half_eq_one hIm hEm hI hE hVle hv0 hnovl hone,
    tendsto_lintegral_enorm_exp_sub_half hIm hEm hI hE hVle hv0 hnovl hone⟩

/-- **Novikov's condition: normalization.** If the paths of a strongly predictable drift `u` are
square integrable on `(0, T]` and `E exp (½ ∫_0^T u²) < ∞`, then
`E exp(∫_0^T u dW - ½ ∫_0^T u²) = 1`. -/
theorem integral_wienerDriftDensity_of_novikov (hW : IsFilteredPreBrownianReal ℱ W P)
    (hu : IsStronglyPredictable ℱ u)
    (hsq : ∀ᵐ ω ∂P, Integrable (fun x ↦ u x ω ^ 2) (timeMeasure T))
    (hnov : Integrable (fun ω ↦ exp (wienerDriftEnergy T u ω / 2)) P) :
    ∫ ω, wienerDriftDensity hW T u ω ∂P = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ (wienerDriftDensity_pos hW T u ω).le)
    (measurable_wienerDriftDensity hW hu T).aestronglyMeasurable,
    (lintegral_wienerDriftDensity_eq_one_and_tendsto hW hu hsq hnov le_rfl).1, ENNReal.toReal_one]

theorem integrable_wienerDriftDensity_of_novikov (hW : IsFilteredPreBrownianReal ℱ W P)
    (hu : IsStronglyPredictable ℱ u)
    (hsq : ∀ᵐ ω ∂P, Integrable (fun x ↦ u x ω ^ 2) (timeMeasure T))
    (hnov : Integrable (fun ω ↦ exp (wienerDriftEnergy T u ω / 2)) P) :
    Integrable (wienerDriftDensity hW T u) P :=
  Integrable.of_integral_ne_zero (by
    rw [integral_wienerDriftDensity_of_novikov hW hu hsq hnov]
    simp)

/-- Under Novikov's condition, `Q = exp(∫_0^T u dW - ½ ∫_0^T u²) · P` is a probability measure. -/
theorem isProbabilityMeasure_withDensity_wienerDriftDensity_of_novikov
    (hW : IsFilteredPreBrownianReal ℱ W P) (hu : IsStronglyPredictable ℱ u)
    (hsq : ∀ᵐ ω ∂P, Integrable (fun x ↦ u x ω ^ 2) (timeMeasure T))
    (hnov : Integrable (fun ω ↦ exp (wienerDriftEnergy T u ω / 2)) P) :
    IsProbabilityMeasure
      (P.withDensity fun ω ↦ ENNReal.ofReal (wienerDriftDensity hW T u ω)) :=
  ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    (lintegral_wienerDriftDensity_eq_one_and_tendsto hW hu hsq hnov le_rfl).1]⟩

/-- **Novikov's condition: the density is a martingale.** Under Novikov's condition on
`[0, T]`, for `s ≤ r ≤ T` and an event `A` known at `s`, the densities on the horizons `r` and
`s` have the same integral on `A`. -/
theorem setIntegral_wienerDriftDensity_eq_of_novikov (hW : IsFilteredPreBrownianReal ℱ W P)
    (hu : IsStronglyPredictable ℱ u)
    (hsq : ∀ᵐ ω ∂P, Integrable (fun x ↦ u x ω ^ 2) (timeMeasure T))
    (hnov : Integrable (fun ω ↦ exp (wienerDriftEnergy T u ω / 2)) P) {s r : ℝ≥0}
    (hsr : s ≤ r) (hrT : r ≤ T) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, wienerDriftDensity hW r u ω ∂P = ∫ ω in A, wienerDriftDensity hW s u ω ∂P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  set v : ℕ → ℝ≥0 → Ω → ℝ := fun n x ω ↦ max (-(n : ℝ)) (min (u x ω) n)
  have hv : ∀ n, IsStronglyPredictable ℱ (v n) := isStronglyPredictable_max_neg_min hu
  have hvK : ∀ n x ω, |v n x ω| ≤ n := fun n x ω ↦ abs_max_neg_min_le_natCast n (u x ω)
  have hlim : ∀ q ≤ T, Tendsto (fun n ↦ ∫ ω in A, wienerDriftDensity hW q (v n) ω ∂P) atTop
      (𝓝 (∫ ω in A, wienerDriftDensity hW q u ω ∂P)) := by
    intro q hqT
    obtain ⟨h1, hL⟩ := lintegral_wienerDriftDensity_eq_one_and_tendsto hW hu hsq hnov hqT
    have hzi : Integrable (wienerDriftDensity hW q u) P := by
      refine ⟨(measurable_wienerDriftDensity hW hu q).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω ↦ (wienerDriftDensity_pos hW q u ω).le),
        h1]
      exact ENNReal.one_lt_top
    exact tendsto_integral_of_L1 _ hzi.aestronglyMeasurable.restrict
      (Eventually.of_forall fun n ↦ (integrable_wienerDriftDensity hW (hv n) (hvK n) q).restrict)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL (fun _ ↦ bot_le)
        fun n ↦ setLIntegral_le_lintegral _ _)
  exact tendsto_nhds_unique ((hlim r hrT).congr fun n ↦
    setIntegral_wienerDriftDensity_eq hW (hv n) (hvK n) hsr hA) (hlim s (hsr.trans hrT))

/-- **Girsanov's theorem under Novikov's condition, transition form.** Under
`Q = exp(∫_0^T u dW - ½ ∫_0^T u²) · P`, for `s ≤ t ≤ T`, an event `A` known at `s` and the
increment of `X = W - ∫_0^· u` over `(s, t]` factor, the latter with the law `N(0, t - s)`. -/
theorem withDensity_wienerDriftDensity_inter_preimage_of_novikov
    (hW : IsFilteredPreBrownianReal ℱ W P) (hu : IsStronglyPredictable ℱ u)
    (hsq : ∀ᵐ ω ∂P, Integrable (fun x ↦ u x ω ^ 2) (timeMeasure T))
    (hnov : Integrable (fun ω ↦ exp (wienerDriftEnergy T u ω / 2)) P) {s t : ℝ≥0} (hst : s ≤ t)
    (htT : t ≤ T) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) {B : Set ℝ} (hB : MeasurableSet B) :
    P.withDensity (fun ω ↦ ENNReal.ofReal (wienerDriftDensity hW T u ω))
        (A ∩ (fun ω ↦ (W t ω - wienerDriftShift t u ω) - (W s ω - wienerDriftShift s u ω)) ⁻¹'
          B) =
      P.withDensity (fun ω ↦ ENNReal.ofReal (wienerDriftDensity hW T u ω)) A *
        gaussianReal 0 (t - s) B := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  set v : ℕ → ℝ≥0 → Ω → ℝ := fun n x ω ↦ max (-(n : ℝ)) (min (u x ω) n)
  have hv : ∀ n, IsStronglyPredictable ℱ (v n) := isStronglyPredictable_max_neg_min hu
  have hvK : ∀ n x ω, |v n x ω| ≤ n := fun n x ω ↦ abs_max_neg_min_le_natCast n (u x ω)
  obtain ⟨h1, hL⟩ := lintegral_wienerDriftDensity_eq_one_and_tendsto hW hu hsq hnov le_rfl
  have hY : ∀ w : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ w →
      Measurable fun ω ↦ (W t ω - wienerDriftShift t w ω) - (W s ω - wienerDriftShift s w ω) :=
    fun w hw ↦ ((hW.adapted.measurable).sub
      (stronglyMeasurable_wienerDriftShift hw t).measurable).sub
        ((hW.adapted.measurable).sub (stronglyMeasurable_wienerDriftShift hw s).measurable)
  refine withDensity_inter_preimage_of_tendsto (fun n ↦ measurable_wienerDriftDensity hW (hv n) T)
    (measurable_wienerDriftDensity hW hu T) (fun n ω ↦ (wienerDriftDensity_pos hW T _ ω).le)
    (fun ω ↦ (wienerDriftDensity_pos hW T u ω).le)
    (fun n ↦ integrable_wienerDriftDensity hW (hv n) (hvK n) T)
    (integrable_wienerDriftDensity_of_novikov hW hu hsq hnov) hL (fun n ↦ hY _ (hv n)) (hY u hu)
    ?_ (ℱ.le s A hA) (fun n B hB ↦
      withDensity_wienerDriftDensity_inter_preimage hW (hv n) (hvK n) hst htT hA hB) hB
  refine tendstoInMeasure_of_tendsto_ae (fun n ↦ (hY _ (hv n)).aestronglyMeasurable) ?_
  filter_upwards [hsq] with ω hω
  exact (tendsto_const_nhds.sub (tendsto_wienerDriftShift_max_neg_min hu htT hω)).sub
    (tendsto_const_nhds.sub (tendsto_wienerDriftShift_max_neg_min hu (hst.trans htT) hω))

/-- **Girsanov's theorem under Novikov's condition.** Under
`Q = exp(∫_0^T u dW - ½ ∫_0^T u²) · P`, every increment of `W - ∫_0^· u` over `(s, t]`, with
`s ≤ t ≤ T`, has law `N(0, t - s)`. -/
theorem hasLaw_sub_withDensity_wienerDriftDensity_of_novikov
    (hW : IsFilteredPreBrownianReal ℱ W P) (hu : IsStronglyPredictable ℱ u)
    (hsq : ∀ᵐ ω ∂P, Integrable (fun x ↦ u x ω ^ 2) (timeMeasure T))
    (hnov : Integrable (fun ω ↦ exp (wienerDriftEnergy T u ω / 2)) P) {s t : ℝ≥0} (hst : s ≤ t)
    (htT : t ≤ T) :
    HasLaw (fun ω ↦ (W t ω - wienerDriftShift t u ω) - (W s ω - wienerDriftShift s u ω))
      (gaussianReal 0 (t - s))
      (P.withDensity fun ω ↦ ENNReal.ofReal (wienerDriftDensity hW T u ω)) := by
  have := isProbabilityMeasure_withDensity_wienerDriftDensity_of_novikov hW hu hsq hnov
  have hY : Measurable fun ω ↦ (W t ω - wienerDriftShift t u ω) -
      (W s ω - wienerDriftShift s u ω) :=
    ((hW.adapted.measurable).sub (stronglyMeasurable_wienerDriftShift hu t).measurable).sub
      ((hW.adapted.measurable).sub (stronglyMeasurable_wienerDriftShift hu s).measurable)
  refine ⟨hY.aemeasurable, Measure.ext fun B hB ↦ ?_⟩
  rw [Measure.map_apply hY hB]
  simpa using withDensity_wienerDriftDensity_inter_preimage_of_novikov hW hu hsq hnov hst htT
    (A := univ) MeasurableSet.univ hB

/-- **Girsanov's theorem under Novikov's condition, independence.** Under
`Q = exp(∫_0^T u dW - ½ ∫_0^T u²) · P`, every increment of `W - ∫_0^· u` over `(s, t]`, with
`s ≤ t ≤ T`, is independent of `ℱ s`. -/
theorem indep_sub_withDensity_wienerDriftDensity_of_novikov
    (hW : IsFilteredPreBrownianReal ℱ W P) (hu : IsStronglyPredictable ℱ u)
    (hsq : ∀ᵐ ω ∂P, Integrable (fun x ↦ u x ω ^ 2) (timeMeasure T))
    (hnov : Integrable (fun ω ↦ exp (wienerDriftEnergy T u ω / 2)) P) {s t : ℝ≥0} (hst : s ≤ t)
    (htT : t ≤ T) :
    Indep (.comap (fun ω ↦ (W t ω - wienerDriftShift t u ω) -
        (W s ω - wienerDriftShift s u ω)) inferInstance) (ℱ s)
      (P.withDensity fun ω ↦ ENNReal.ofReal (wienerDriftDensity hW T u ω)) := by
  rw [Indep_iff]
  intro B A hB hA
  obtain ⟨B, hBmeas, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
  have hlaw := hasLaw_sub_withDensity_wienerDriftDensity_of_novikov hW hu hsq hnov hst htT
  rw [inter_comm, withDensity_wienerDriftDensity_inter_preimage_of_novikov hW hu hsq hnov hst htT
    hA hBmeas, ← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable hBmeas,
    mul_comm]

end Girsanov

end ProbabilityTheory
