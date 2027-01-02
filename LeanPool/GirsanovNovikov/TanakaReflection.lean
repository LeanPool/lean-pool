/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import LeanPool.GirsanovNovikov.Bounded
public import LeanPool.GirsanovNovikov.GroupAveraging
public import TauCeti.MeasureTheory.Function.Sign
public import TauCeti.Basic.Real.Sign
public import Mathlib.Probability.Process.FiniteDimensionalLaws

/-!
# Tanaka's map `∫ sgn(W) dW`: a Brownian motion that does not determine `W`

On the Wiener space in dimension one, the map `g(ω) = ∫_0^· sgn(ω_s) dω_s` is adapted and preserves
the law of the Brownian motion, and no measurable map recovers `ω` from `g(ω)`: the sign of `ω_t`
is independent of `g(ω)`. This is the reason why Tanaka's equation `dX = sgn(X) dB` has no strong
solution (Revuz–Yor, Chapter IX); the equation itself is not treated here.

## Setting and conventions

* `W` is a pre-Brownian motion relative to a raw filtration `ℱ`
  (`TauCeti.Probability.IsFilteredPreBrownianReal`), strongly predictable, with almost surely
  continuous paths. Tau Ceti's `exists_isStronglyPredictable_isBrownianReal_indist` gives such a
  version of every Brownian motion; the coordinate process of `C(ℝ≥0, ℝ)` is one. Time is `ℝ≥0`.
* `sgn` is `Real.sign`, with `sgn 0 = 0`, an odd function. `∫_0^t sgn(W) dW` is Tau Ceti's
  predictable `L²` integral on the horizon `t`, read as `wienerDriftIntegral`.
* **The map `g`.** The Itô integral is an `L²` class at each time, not a functional of the path.
  `tanakaMap φ : (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ)` is one: `g(w)_t` is the limit along the subsequence `φ t`
  of the left-point Riemann sums `∑_j sgn(w τ_j) (w τ_{j+1} - w τ_j)` on the dyadic grid of
  `[0, t]`, using `limUnder` with an unspecified value if the limit does not exist.
  `exists_tendsto_signRiemannSum` gives subsequences along which the sums converge almost
  surely to `∫_0^t sgn(W) dW` for each `t`. They are chosen for the given `W` and `P`.
  For such `φ` the process `g(W)` is adapted and agrees with the integral almost surely
  at each time.
* Path spaces carry the product σ-algebra; "no left inverse" is for measurable maps on it.

## Main results

* `tanakaMap_ae_eq`: `g(W)_t = ∫_0^t sgn(W) dW` almost surely, for every `t`;
  `adapted_tanakaMap` and `tanakaMap_congr`: `g` is adapted, and causal path by path.
* `wienerDriftEnergy_sign_ae_eq`: `∫_0^t sgn(W_s)² ds = t` almost surely, because the zero
  set of `W` has zero occupation time.
* `setIntegral_exp_tanakaMap_sub`: `E[1_A exp(θ (M_t - M_s))] = exp(θ² (t - s) / 2) P(A)` for
  `M = g(W)` and `A ∈ ℱ_s`; `hasLaw_tanakaMap_sub`, `indep_tanakaMap_sub` and
  `isFilteredPreBrownianReal_tanakaMap`: **`M` is a pre-Brownian motion for `ℱ`**;
  `map_tanakaMap`: `g` preserves the path law of `W`.
* `tanakaMap_neg`: `g(-w) = g(w)` for every path `w`; `map_neg_eq_map_of_isPreBrownianReal`:
  `-W` has the law of `W`.
* `indepFun_tanakaMap_parity`: for `t > 0` the parity `1_{W_t > 0}` is uniform on `ZMod 2` and
  independent of the whole process `g(W)`; `not_exists_measurable_ae_eq_tanakaMap` and
  `not_exists_measurable_ae_comp_tanakaMap_eq`: **`g` has no left inverse**. These hold for every
  measurable even functional of the path (`indepFun_parity_of_neg_eq`,
  `not_exists_measurable_ae_eq_of_neg_eq`, `not_exists_measurable_ae_comp_eq_of_neg_eq`), and for
  every choice of `φ`.

## Proof

1. *Riemann sums.* The integral of the left-point step process `signHolding` is the Riemann sum
   (`wienerDriftIntegral_signHolding`, from Tau Ceti's `coeFn_l2Integral_simpleHolding`). The step
   processes converge to `sgn(W) 1_{[0, t]}` in time-product `L²` on every horizon
   (`tendsto_eLpNorm_signHolding_sub`): `sgn(W)` is locally constant near a time where the path is
   continuous and does not vanish (`tendsto_signHolding`), and the zero set `{W = 0}` is
   `dt ⊗ P`-null since `W_r` is `N(0, r)` (`timeMeasure_prod_setOf_eq_zero`). So the sums converge
   in probability to `∫_0^T sgn(W) 1_{[0, t]} dW` on every horizon `T ≥ t`
   (`tendstoInMeasure_signRiemannSum`), which identifies the integrals on different horizons.
2. *Brownian motion.* The martingale property of `exp(∫_0^r u dW - ½ ∫_0^r u²)`
   (`setIntegral_wienerDriftDensity_eq`) for the bounded drift `u = θ sgn(W) 1_{(s, t]}`, whose
   integral is `θ (M_t - M_s)` and whose energy is `θ² (t - s)`, gives the exponential formula.
   Moment generating functions determine laws (Tau Ceti's `Measure.ext_of_mgf`), and Tau Ceti's
   `Adapted.isFilteredPreBrownianReal` concludes. Neither Lévy's characterisation nor an Itô
   formula is used.
3. *Reflection.* The Riemann sums are even in the path, since `sgn` is odd; `-W` is pre-Brownian
   (Mathlib's `IsPreBrownianReal.neg`). Averaging over a group
   (`indepFun_of_forall_map_add_eq`, here `ZMod 2`) and
   `not_exists_measurable_comap_ae_eq_of_indepFun` conclude.

## Differences from the textbook account

* `σ(g) = σ(|ω|)` is **not proved**: it needs Tanaka's formula `|W_t| = ∫_0^t sgn(W) dW + L_t`
  and the local time `L`, which none of the libraries has. The non-invertibility does not need
  it: the sign of `ω_t` is independent of `σ(g)`, so `σ(g) ≠ σ(ω)` modulo null sets.
* The usual proof that `g` preserves the law of `W` is Lévy's characterisation; here the
  exponential martingale of a bounded drift replaces it.

## References

* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Springer, 1999,
  doi:10.1007/978-3-662-06400-9, Chapter IX, §1, Exercise A.19 (Tanaka's equation), and
  Chapter VI, §1, Theorem (1.2) (Tanaka's formula).
* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.2 (the `L²` integral as a limit of simple integrals).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Real TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-! ### Riemann sums and the Tanaka map -/

section Riemann

/-- The dyadic grid of `[0, t]` with `2 ^ n` cells: `τ_j = t j / 2 ^ n`. -/
def tanakaGrid (t : ℝ≥0) (n j : ℕ) : ℝ≥0 :=
  t * ((j : ℝ≥0) / 2 ^ n)

/-- The left-point Riemann sum `∑_j sgn(w τ_j) (w τ_{j+1} - w τ_j)` of `∫_0^t sgn(w) dw` on the
dyadic grid of `[0, t]` with `2 ^ n` cells. -/
def signRiemannSum (n : ℕ) (t : ℝ≥0) (w : ℝ≥0 → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ n), Real.sign (w (tanakaGrid t n j)) *
    (w (tanakaGrid t n (j + 1)) - w (tanakaGrid t n j))

/-- **The Tanaka map** along the subsequences `φ t`: `g(w)_t` is the limit in `k` of the Riemann
sums with `2 ^ (φ t k)` cells, using `limUnder` with an unspecified value if the limit
does not exist. -/
def tanakaMap (φ : ℝ≥0 → ℕ → ℕ) (w : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  limUnder atTop fun k ↦ signRiemannSum (φ t k) t w

@[simp]
theorem tanakaGrid_zero (t : ℝ≥0) (n : ℕ) : tanakaGrid t n 0 = 0 := by
  simp [tanakaGrid]

@[simp]
theorem tanakaGrid_two_pow (t : ℝ≥0) (n : ℕ) : tanakaGrid t n (2 ^ n) = t := by
  simp [tanakaGrid]

theorem monotone_tanakaGrid (t : ℝ≥0) (n : ℕ) : Monotone (tanakaGrid t n) := fun i j hij ↦ by
  unfold tanakaGrid
  gcongr

theorem tanakaGrid_le {t : ℝ≥0} {n j : ℕ} (hj : j ≤ 2 ^ n) : tanakaGrid t n j ≤ t :=
  (monotone_tanakaGrid t n hj).trans_eq (tanakaGrid_two_pow t n)

theorem coe_tanakaGrid_succ_sub (t : ℝ≥0) (n j : ℕ) :
    (tanakaGrid t n (j + 1) : ℝ) - tanakaGrid t n j = t / 2 ^ n := by
  simp only [tanakaGrid]
  push_cast
  ring

/-- **Reflection.** The Riemann sums of `∫ sgn(w) dw` are even in the path, since `sgn` is odd. -/
theorem signRiemannSum_neg (n : ℕ) (t : ℝ≥0) (w : ℝ≥0 → ℝ) :
    signRiemannSum n t (-w) = signRiemannSum n t w := by
  unfold signRiemannSum
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.neg_apply, Real.sign_neg]
  ring

/-- **Reflection.** The Tanaka map is even: `g(-w) = g(w)` for every path `w`. -/
theorem tanakaMap_neg (φ : ℝ≥0 → ℕ → ℕ) (w : ℝ≥0 → ℝ) : tanakaMap φ (-w) = tanakaMap φ w := by
  funext t
  simp only [tanakaMap, signRiemannSum_neg]

/-- The Riemann sums up to `t` only read the path on `[0, t]`. -/
theorem signRiemannSum_congr {n : ℕ} {t : ℝ≥0} {w w' : ℝ≥0 → ℝ} (h : ∀ s ≤ t, w s = w' s) :
    signRiemannSum n t w = signRiemannSum n t w' := by
  unfold signRiemannSum
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range.1 hj
  rw [h _ (tanakaGrid_le hj'.le), h _ (tanakaGrid_le hj')]

/-- **Causality.** `g(w)_t` only reads the path `w` on `[0, t]`. -/
theorem tanakaMap_congr (φ : ℝ≥0 → ℕ → ℕ) {t : ℝ≥0} {w w' : ℝ≥0 → ℝ}
    (h : ∀ s ≤ t, w s = w' s) : tanakaMap φ w t = tanakaMap φ w' t := by
  simp only [tanakaMap, signRiemannSum_congr h]

@[simp]
theorem signRiemannSum_zero_right (n : ℕ) (w : ℝ≥0 → ℝ) : signRiemannSum n 0 w = 0 := by
  simp [signRiemannSum, tanakaGrid]

@[simp]
theorem tanakaMap_zero_right (φ : ℝ≥0 → ℕ → ℕ) (w : ℝ≥0 → ℝ) : tanakaMap φ w 0 = 0 := by
  simp only [tanakaMap, signRiemannSum_zero_right]
  exact tendsto_const_nhds.limUnder_eq

/-- A Riemann sum up to `t` of a process is measurable for every σ-algebra for which the process
is measurable on `[0, t]`. -/
theorem measurable_signRiemannSum_comp {m : MeasurableSpace Ω} {X : ℝ≥0 → Ω → ℝ} {n : ℕ}
    {t : ℝ≥0} (hX : ∀ s ≤ t, Measurable[m] (X s)) :
    Measurable[m] fun ω ↦ signRiemannSum n t (X · ω) := by
  unfold signRiemannSum
  refine Finset.measurable_sum _ fun j hj ↦ ?_
  have hj' := Finset.mem_range.1 hj
  exact (TauCeti.measurable_real_sign.comp (hX _ (tanakaGrid_le hj'.le))).mul
    ((hX _ (tanakaGrid_le hj')).sub (hX _ (tanakaGrid_le hj'.le)))

/-- The Tanaka map at time `t` of a process is strongly measurable for every σ-algebra for which
the process is measurable on `[0, t]`. -/
theorem stronglyMeasurable_tanakaMap_comp {m : MeasurableSpace Ω} {X : ℝ≥0 → Ω → ℝ}
    (φ : ℝ≥0 → ℕ → ℕ) {t : ℝ≥0} (hX : ∀ s ≤ t, Measurable[m] (X s)) :
    StronglyMeasurable[m] fun ω ↦ tanakaMap φ (X · ω) t := by
  let _ : MeasurableSpace Ω := m
  exact StronglyMeasurable.limUnder fun k ↦ (measurable_signRiemannSum_comp hX).stronglyMeasurable

theorem measurable_signRiemannSum (n : ℕ) (t : ℝ≥0) : Measurable (signRiemannSum n t) :=
  measurable_signRiemannSum_comp (X := fun s (w : ℝ≥0 → ℝ) ↦ w s) fun s _ ↦ measurable_pi_apply s

/-- The Tanaka map is measurable on path space, with the product σ-algebra. -/
theorem measurable_tanakaMap (φ : ℝ≥0 → ℕ → ℕ) : Measurable (tanakaMap φ) :=
  measurable_pi_iff.2 fun _ ↦ (stronglyMeasurable_tanakaMap_comp
    (X := fun s (w : ℝ≥0 → ℝ) ↦ w s) φ fun s _ ↦ measurable_pi_apply s).measurable

end Riemann

/-! ### Step processes of `sgn(W)` -/

section Holding

/-- The left-point step process of `sgn(W)` on the dyadic grid of `[0, t]` with `2 ^ n` cells. -/
def signHolding (W : ℝ≥0 → Ω → ℝ) (n : ℕ) (t : ℝ≥0) : ℝ≥0 → Ω → ℝ :=
  TauCeti.Finance.simpleHolding (tanakaGrid t n) (2 ^ n)
    fun j ω ↦ Real.sign (W (tanakaGrid t n j) ω)

/-- The integrand `sgn(W_r) 1_{r ≤ t}`. -/
def signIntegrand (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) : ℝ≥0 → Ω → ℝ :=
  fun r ω ↦ if r ≤ t then Real.sign (W r ω) else 0

private theorem sign_sq_of_ne_zero_aux {x : ℝ} (hx : x ≠ 0) : Real.sign x ^ 2 = 1 := by
  rcases Real.sign_apply_eq_of_ne_zero x hx with h | h <;> simp [h]

theorem abs_signHolding_le (n : ℕ) (t r : ℝ≥0) (ω : Ω) : |signHolding W n t r ω| ≤ 1 :=
  abs_simpleHolding_le ((monotone_tanakaGrid t n).monotoneOn _) zero_le_one
    (fun _ _ ↦ Real.abs_sign_le_one _) r ω

theorem abs_signIntegrand_le (t r : ℝ≥0) (ω : Ω) : |signIntegrand W t r ω| ≤ 1 := by
  unfold signIntegrand
  split_ifs
  · exact Real.abs_sign_le_one _
  · simp

theorem isStronglyPredictable_signHolding (hW : Adapted ℱ W) (n : ℕ) (t : ℝ≥0) :
    IsStronglyPredictable ℱ (signHolding W n t) :=
  TauCeti.Finance.isStronglyPredictable_simpleHolding fun _ _ ↦
    (TauCeti.measurable_real_sign.comp (hW _)).stronglyMeasurable

theorem isStronglyPredictable_signIntegrand (hWp : IsStronglyPredictable ℱ W) (t : ℝ≥0) :
    IsStronglyPredictable ℱ (signIntegrand W t) :=
  Measurable.isStronglyPredictable_ite_zero
    (f := fun p : ℝ≥0 × Ω ↦ Real.sign (W p.1 p.2))
    (TauCeti.measurable_real_sign.comp hWp.measurable) (P := (· ≤ t)) measurableSet_Iic

theorem isStronglyPredictable_sign (hWp : IsStronglyPredictable ℱ W) :
    IsStronglyPredictable ℱ fun r ω ↦ Real.sign (W r ω) :=
  (TauCeti.measurable_real_sign.comp hWp.measurable).stronglyMeasurable

/-- The integral of the step process is the Riemann sum, on every horizon `T ≥ t`. -/
theorem wienerDriftIntegral_signHolding (hW : IsFilteredPreBrownianReal ℱ W P) (n : ℕ)
    {t T : ℝ≥0} (htT : t ≤ T) :
    wienerDriftIntegral hW T (signHolding W n t) =ᵐ[P] fun ω ↦ signRiemannSum n t (W · ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hmem := memLp_uncurry_of_bound (P := P) (isStronglyPredictable_signHolding hW.adapted n t)
    (abs_signHolding_le n t) T
  rw [wienerDriftIntegral_of_memLp hW hmem]
  refine (hW.coeFn_l2Integral_simpleHolding ((monotone_tanakaGrid t n).monotoneOn _)
    (fun j _ ↦ (TauCeti.measurable_real_sign.comp (hW.adapted _)).stronglyMeasurable) T
    hmem).trans (ae_of_all _ fun ω ↦ ?_)
  simp only [TauCeti.Finance.simpleGains_def, signRiemannSum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range.1 hj
  rw [min_eq_left ((tanakaGrid_le hj').trans htT), min_eq_left ((tanakaGrid_le hj'.le).trans htT)]
  rfl

/-- **Pointwise convergence of the step processes.** At a time `r > 0` where the path is
continuous and does not vanish, `sgn(W)` is locally constant, so the left-point step processes
are eventually equal to `sgn(W_r) 1_{r ≤ t}`. -/
theorem tendsto_signHolding {ω : Ω} (hcω : Continuous fun s ↦ W s ω) {t r : ℝ≥0} (hr : 0 < r)
    (hW0 : W r ω ≠ 0) :
    Tendsto (fun n ↦ signHolding W n t r ω) atTop (𝓝 (signIntegrand W t r ω)) := by
  by_cases hrt : r ≤ t
  · simp only [signIntegrand, hrt, ↓reduceIte]
    have hev : ∀ᶠ x in 𝓝 r, Real.sign (W x ω) = Real.sign (W r ω) := by
      rcases hW0.lt_or_gt with hneg | hpos
      · filter_upwards [hcω.continuousAt.eventually_lt continuousAt_const hneg] with x hx
        rw [Real.sign_of_neg hx, Real.sign_of_neg hneg]
      · filter_upwards [continuousAt_const.eventually_lt hcω.continuousAt hpos] with x hx
        rw [Real.sign_of_pos hx, Real.sign_of_pos hpos]
    obtain ⟨δ, hδ, hδx⟩ := Metric.eventually_nhds_iff.1 hev
    have h0 : Tendsto (fun n : ℕ ↦ (t : ℝ) / 2 ^ n) atTop (𝓝 0) := by
      have h := (tendsto_inv_atTop_zero.comp
        (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))).const_mul (t : ℝ)
      simpa [div_eq_mul_inv] using h
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h0.eventually (gt_mem_nhds hδ)] with n hn
    have hmem : r ∈ Ioc (tanakaGrid t n 0) (tanakaGrid t n (2 ^ n)) := by
      rw [tanakaGrid_zero, tanakaGrid_two_pow]
      exact ⟨hr, hrt⟩
    obtain ⟨j, hj, hjr⟩ := TauCeti.exists_lt_mem_Ioc_of_mem_Ioc hmem
    rw [signHolding, TauCeti.Finance.simpleHolding_of_mem_Ioc
      ((monotone_tanakaGrid t n).monotoneOn _) hj hjr]
    refine (hδx ?_).symm
    have h1 : (tanakaGrid t n j : ℝ) ≤ r := NNReal.coe_le_coe.2 hjr.1.le
    have h2 : (r : ℝ) ≤ tanakaGrid t n (j + 1) := NNReal.coe_le_coe.2 hjr.2
    have h3 := coe_tanakaGrid_succ_sub t n j
    rw [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h1)]
    linarith
  · simp only [signIntegrand, hrt, ↓reduceIte]
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
    refine (TauCeti.Finance.simpleHolding_of_notMem_Ioc
      ((monotone_tanakaGrid t n).monotoneOn _) ?_ ω).symm
    rw [tanakaGrid_zero, tanakaGrid_two_pow]
    exact fun h ↦ hrt h.2

end Holding

/-! ### The zero set of Brownian motion -/

section ZeroSet

/-- The zero set `{(r, ω) : W_r(ω) = 0}` of a pre-Brownian motion is null for the time-product
measure: `W_r` is Gaussian of variance `r > 0`. -/
theorem timeMeasure_prod_setOf_eq_zero (hW : IsPreBrownianReal W P)
    (hWm : Measurable (Function.uncurry W)) (T : ℝ≥0) :
    (timeMeasure T).prod P {p | W p.1 p.2 = 0} = 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hS : MeasurableSet {p : ℝ≥0 × Ω | W p.1 p.2 = 0} := hWm (measurableSet_singleton 0)
  rw [Measure.prod_apply hS]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [ae_mem_Ioc_timeMeasure T] with r hr
  have := nullSingletonClass_gaussianReal (μ := 0) hr.1.ne'
  have h := hW.hasLaw_eval r
  change P (W r ⁻¹' {0}) = 0
  rw [← Measure.map_apply_of_aemeasurable h.aemeasurable (measurableSet_singleton 0), h.map_eq]
  exact measure_singleton 0

/-- Almost every path of a pre-Brownian motion spends zero Lebesgue time at `0`. -/
theorem ae_timeMeasure_setOf_eq_zero (hW : IsPreBrownianReal W P)
    (hWm : Measurable (Function.uncurry W)) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, timeMeasure T {r | W r ω = 0} = 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hS : MeasurableSet {p : ℝ≥0 × Ω | W p.1 p.2 = 0} := hWm (measurableSet_singleton 0)
  have h := timeMeasure_prod_setOf_eq_zero hW hWm T
  rw [Measure.prod_apply_symm hS] at h
  exact (lintegral_eq_zero_iff (measurable_measure_prodMk_right hS)).1 h

/-- **Density `1`.** The energy of `sgn(W)` on `[0, t]` is `t`, almost surely: `sgn(W)² = 1`
outside the zero set of `W`. -/
theorem wienerDriftEnergy_sign_ae_eq (hW : IsPreBrownianReal W P)
    (hWm : Measurable (Function.uncurry W)) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, wienerDriftEnergy t (fun r ω ↦ Real.sign (W r ω)) ω = t := by
  filter_upwards [ae_timeMeasure_setOf_eq_zero hW hWm t] with ω hω
  have h1 : ∀ᵐ r ∂timeMeasure t, Real.sign (W r ω) ^ 2 = 1 :=
    (measure_eq_zero_iff_ae_notMem.1 hω).mono fun r hr ↦ sign_sq_of_ne_zero_aux hr
  rw [wienerDriftEnergy, integral_congr_ae h1, integral_const, smul_eq_mul, mul_one,
    measureReal_def, timeMeasure_univ, ENNReal.coe_toReal]

end ZeroSet

/-! ### Convergence of the Riemann sums to the Itô integral -/

section Convergence

theorem wienerDriftIntegral_sign_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWp : IsStronglyPredictable ℱ W) (t : ℝ≥0) :
    wienerDriftIntegral hW t (fun r ω ↦ Real.sign (W r ω)) =
      wienerDriftIntegral hW t (signIntegrand W t) :=
  wienerDriftIntegral_congr_of_eqOn_Ioc hW (isStronglyPredictable_signIntegrand hWp t)
    (isStronglyPredictable_sign hWp) (abs_signIntegrand_le t) (fun _ _ ↦ Real.abs_sign_le_one _)
    fun x hx ω ↦ by simp [signIntegrand, hx.2]

/-- The left-point step processes converge to `sgn(W) 1_{[0, t]}` in time-product `L²` on every
horizon `T`: pointwise off the zero set of `W` and off the null set of discontinuous paths,
with the bound `2`. -/
theorem tendsto_eLpNorm_signHolding_sub (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWp : IsStronglyPredictable ℱ W) (hc : ∀ᵐ ω ∂P, Continuous fun s ↦ W s ω) (t T : ℝ≥0) :
    Tendsto (fun n ↦ eLpNorm (fun p ↦ signHolding W n t p.1 p.2 - signIntegrand W t p.1 p.2) 2
      ((timeMeasure T).prod P)) atTop (𝓝 0) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hWm : Measurable (Function.uncurry W) := (hWp.mono ℱ.predictable_le_prod).measurable
  have hne : ∀ᵐ p ∂(timeMeasure T).prod P, W p.1 p.2 ≠ 0 :=
    measure_eq_zero_iff_ae_notMem.1 (timeMeasure_prod_setOf_eq_zero hW.toIsPreBrownianReal hWm T)
  have hlim : ∀ᵐ p ∂(timeMeasure T).prod P, Tendsto (fun n ↦ signHolding W n t p.1 p.2) atTop
      (𝓝 (signIntegrand W t p.1 p.2)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_mem_Ioc_timeMeasure T),
      Measure.quasiMeasurePreserving_snd.ae hc, hne] with p h1 h2 h3
    exact tendsto_signHolding h2 h1.1 h3
  have hbound : ∀ (n : ℕ) (p : ℝ≥0 × Ω),
      ‖signHolding W n t p.1 p.2 - signIntegrand W t p.1 p.2‖ₑ ≤ (2 : ℝ≥0) * ‖(1 : ℝ)‖ₑ := by
    intro n p
    have ha := abs_le.1 (abs_signHolding_le (W := W) n t p.1 p.2)
    have hb := abs_le.1 (abs_signIntegrand_le (W := W) t p.1 p.2)
    have hab : |signHolding W n t p.1 p.2 - signIntegrand W t p.1 p.2| ≤ 2 :=
      abs_le.2 ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
    rw [eNorm_one, mul_one, Real.eNorm_eq_ofReal_abs]
    calc ENNReal.ofReal |signHolding W n t p.1 p.2 - signIntegrand W t p.1 p.2|
        ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal hab
      _ = ((2 : ℝ≥0) : ℝ≥0∞) := by simp
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ signHolding W n t p.1 p.2)
      ((timeMeasure T).prod P) := fun n ↦
    ((isStronglyPredictable_signHolding hW.adapted n t).mono
      ℱ.predictable_le_prod).aestronglyMeasurable
  have hone : MemLp (fun _ : ℝ≥0 × Ω ↦ (1 : ℝ)) 2 ((timeMeasure T).prod P) := memLp_const 1
  exact TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (by norm_num)
    (Eventually.of_forall hmeas) hone (Eventually.of_forall fun n ↦ ae_of_all _ (hbound n)) hlim

/-- **The Riemann sums converge in probability** to `∫_0^T sgn(W) 1_{[0, t]} dW`, on every
horizon `T ≥ t`. -/
theorem tendstoInMeasure_signRiemannSum (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWp : IsStronglyPredictable ℱ W) (hc : ∀ᵐ ω ∂P, Continuous fun s ↦ W s ω) {t T : ℝ≥0}
    (htT : t ≤ T) :
    TendstoInMeasure P (fun n ω ↦ signRiemannSum n t (W · ω)) atTop
      (wienerDriftIntegral hW T (signIntegrand W t)) :=
  (tendstoInMeasure_wienerDriftIntegral hW (isStronglyPredictable_signIntegrand hWp t)
    (abs_signIntegrand_le t) (fun n ↦ isStronglyPredictable_signHolding hW.adapted n t)
    (fun n ↦ abs_signHolding_le n t) le_rfl
    (tendsto_eLpNorm_signHolding_sub hW hWp hc t T)).congr_left
    fun n ↦ wienerDriftIntegral_signHolding hW n htT

/-- **Subsequences along which the Riemann sums converge almost surely** to the Itô integral
`∫_0^t sgn(W) dW`, for every `t`. -/
theorem exists_tendsto_signRiemannSum (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWp : IsStronglyPredictable ℱ W) (hc : ∀ᵐ ω ∂P, Continuous fun s ↦ W s ω) :
    ∃ φ : ℝ≥0 → ℕ → ℕ, (∀ t, StrictMono (φ t)) ∧ ∀ t, ∀ᵐ ω ∂P,
      Tendsto (fun k ↦ signRiemannSum (φ t k) t (W · ω)) atTop
        (𝓝 (wienerDriftIntegral hW t (fun r ω ↦ Real.sign (W r ω)) ω)) := by
  have h : ∀ t : ℝ≥0, ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂P,
      Tendsto (fun k ↦ signRiemannSum (ns k) t (W · ω)) atTop
        (𝓝 (wienerDriftIntegral hW t (signIntegrand W t) ω)) :=
    fun t ↦ (tendstoInMeasure_signRiemannSum hW hWp hc le_rfl).exists_seq_tendsto_ae
  choose φ hφm hφ using h
  exact ⟨φ, hφm, fun t ↦ by rw [wienerDriftIntegral_sign_eq hW hWp t]; exact hφ t⟩

/-- The Tanaka map of `W` is adapted. -/
theorem adapted_tanakaMap (hW : Adapted ℱ W) (φ : ℝ≥0 → ℕ → ℕ) :
    Adapted ℱ fun t ω ↦ tanakaMap φ (W · ω) t := fun _ ↦
  (stronglyMeasurable_tanakaMap_comp φ fun s hs ↦ (hW s).mono (ℱ.mono hs) le_rfl).measurable

variable (hW : IsFilteredPreBrownianReal ℱ W P) {φ : ℝ≥0 → ℕ → ℕ}
  (hφ : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun k ↦ signRiemannSum (φ t k) t (W · ω)) atTop
    (𝓝 (wienerDriftIntegral hW t (fun r ω ↦ Real.sign (W r ω)) ω)))
include hφ

/-- **The Tanaka map is a version of the Itô integral**: `g(W)_t = ∫_0^t sgn(W) dW` almost
surely, for every `t`. -/
theorem tanakaMap_ae_eq (t : ℝ≥0) :
    (fun ω ↦ tanakaMap φ (W · ω) t) =ᵐ[P]
      wienerDriftIntegral hW t (fun r ω ↦ Real.sign (W r ω)) := by
  filter_upwards [hφ t] with ω h
  exact h.limUnder_eq

/-- On a longer horizon `T ≥ t`, `g(W)_t = ∫_0^T sgn(W) 1_{[0, t]} dW` almost surely. -/
theorem tanakaMap_ae_eq_signIntegrand (hWp : IsStronglyPredictable ℱ W)
    (hc : ∀ᵐ ω ∂P, Continuous fun s ↦ W s ω) {t T : ℝ≥0} (htT : t ≤ T) :
    (fun ω ↦ tanakaMap φ (W · ω) t) =ᵐ[P] wienerDriftIntegral hW T (signIntegrand W t) := by
  refine (tanakaMap_ae_eq hW hφ t).trans ?_
  rw [wienerDriftIntegral_sign_eq hW hWp t]
  exact tendstoInMeasure_ae_unique (tendstoInMeasure_signRiemannSum hW hWp hc le_rfl)
    (tendstoInMeasure_signRiemannSum hW hWp hc htT)

end Convergence

/-! ### `∫ sgn(W) dW` is a Brownian motion -/

section Brownian

variable (hW : IsFilteredPreBrownianReal ℱ W P) (hWp : IsStronglyPredictable ℱ W)
  (hc : ∀ᵐ ω ∂P, Continuous fun s ↦ W s ω) {φ : ℝ≥0 → ℕ → ℕ}
  (hφ : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun k ↦ signRiemannSum (φ t k) t (W · ω)) atTop
    (𝓝 (wienerDriftIntegral hW t (fun r ω ↦ Real.sign (W r ω)) ω)))
include hWp hc hφ

/-- **The exponential martingale of `M = ∫ sgn(W) dW`.** For `s ≤ t`, an event `A` known at `s`
and a real `θ`, `E[1_A exp(θ (M_t - M_s))] = exp(θ² (t - s) / 2) P(A)`. This is the martingale
property of `exp(∫ u dW - ½ ∫ u²)` for the bounded drift `u = θ sgn(W) 1_{(s, t]}`, whose energy
is `θ² (t - s)` because `W` spends zero time at `0`. -/
theorem setIntegral_exp_tanakaMap_sub {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω}
    (hA : MeasurableSet[ℱ s] A) (θ : ℝ) :
    ∫ ω in A, exp (θ * (tanakaMap φ (W · ω) t - tanakaMap φ (W · ω) s)) ∂P =
      exp (θ ^ 2 * ((t : ℝ) - s) / 2) * P.real A := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hWm : Measurable (Function.uncurry W) := (hWp.mono ℱ.predictable_le_prod).measurable
  set u : ℝ≥0 → Ω → ℝ := fun r ω ↦ θ * (signIntegrand W t r ω - signIntegrand W s r ω)
    with hudef
  have hpt := isStronglyPredictable_signIntegrand hWp t
  have hps := isStronglyPredictable_signIntegrand hWp s
  have hu : IsStronglyPredictable ℱ u := by
    change StronglyMeasurable[ℱ.predictable]
      (fun p : ℝ≥0 × Ω ↦ θ * (signIntegrand W t p.1 p.2 - signIntegrand W s p.1 p.2))
    exact (StronglyMeasurable.sub hpt hps).const_mul θ
  have hK : ∀ x ω, |u x ω| ≤ 2 * |θ| := fun x ω ↦ by
    have ha := abs_le.1 (abs_signIntegrand_le (W := W) t x ω)
    have hb := abs_le.1 (abs_signIntegrand_le (W := W) s x ω)
    have hab : |signIntegrand W t x ω - signIntegrand W s x ω| ≤ 2 :=
      abs_le.2 ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
    rw [hudef, abs_mul, mul_comm 2]
    exact mul_le_mul_of_nonneg_left hab (abs_nonneg θ)
  -- The density on the horizon `s` is `1`.
  have h0 : IsStronglyPredictable ℱ fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ) := stronglyMeasurable_const
  have hcongr := wienerDriftDensity_congr hW h0 hu (K := 2 * |θ|) (s := s)
    (fun _ _ ↦ by simp) hK (fun x hx ω ↦ by
      simp [hudef, signIntegrand, hx.2, hx.2.trans hst])
  have hZs : wienerDriftDensity hW s u =ᵐ[P] 1 := by
    have hm0 := memLp_uncurry_of_bound (P := P) h0 (K := 0) (fun _ _ ↦ by simp) s
    have hz : hm0.toLp (Function.uncurry fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) = 0 :=
      Lp.ext (hm0.coeFn_toLp.trans (Lp.coeFn_zero _ _ _).symm)
    have hI : wienerDriftIntegral hW s (fun _ _ ↦ (0 : ℝ)) =ᵐ[P] 0 := by
      rw [wienerDriftIntegral_of_memLp hW hm0, hz, map_zero]
      exact Lp.coeFn_zero _ _ _
    rw [hcongr]
    filter_upwards [hI] with ω hω
    simp [wienerDriftDensity, wienerDriftEnergy, hω]
  -- The density on the horizon `t`.
  have hmt := memLp_uncurry_of_bound (P := P) hpt (abs_signIntegrand_le t) t
  have hms := memLp_uncurry_of_bound (P := P) hps (abs_signIntegrand_le s) t
  have hmu := memLp_uncurry_of_bound (P := P) hu hK t
  have hsplit : hmu.toLp (Function.uncurry u) =
      θ • (hmt.toLp (Function.uncurry (signIntegrand W t)) -
        hms.toLp (Function.uncurry (signIntegrand W s))) := by
    apply Lp.ext
    filter_upwards [hmu.coeFn_toLp, Lp.coeFn_smul θ (hmt.toLp _ - hms.toLp _),
      Lp.coeFn_sub (hmt.toLp _) (hms.toLp _), hmt.coeFn_toLp, hms.coeFn_toLp]
      with p h1 h2 h3 h4 h5
    rw [h1, h2, Pi.smul_apply, h3, Pi.sub_apply, h4, h5, smul_eq_mul]
    rfl
  have hI : wienerDriftIntegral hW t u =ᵐ[P]
      fun ω ↦ θ * (tanakaMap φ (W · ω) t - tanakaMap φ (W · ω) s) := by
    have ht' := tanakaMap_ae_eq_signIntegrand hW hφ hWp hc (le_refl t)
    have hs' := tanakaMap_ae_eq_signIntegrand hW hφ hWp hc hst
    rw [wienerDriftIntegral_of_memLp hW hmt] at ht'
    rw [wienerDriftIntegral_of_memLp hW hms] at hs'
    rw [wienerDriftIntegral_of_memLp hW hmu, hsplit, map_smul, map_sub]
    filter_upwards [Lp.coeFn_smul θ (hW.l2Integral t (hmt.toLp _) - hW.l2Integral t (hms.toLp _)),
      Lp.coeFn_sub (hW.l2Integral t (hmt.toLp _)) (hW.l2Integral t (hms.toLp _)), ht', hs']
      with ω h1 h2 h3 h4
    rw [h1, Pi.smul_apply, h2, Pi.sub_apply, smul_eq_mul, h3, h4]
  have hE : ∀ᵐ ω ∂P, wienerDriftEnergy t u ω = θ ^ 2 * ((t : ℝ) - s) := by
    filter_upwards [ae_timeMeasure_setOf_eq_zero hW.toIsPreBrownianReal hWm t] with ω hω
    have h1 : ∀ᵐ r ∂timeMeasure t, u r ω ^ 2 = θ ^ 2 * (Ioc s t).indicator 1 r := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hω, ae_mem_Ioc_timeMeasure t]
        with r hr hrt
      have hr' : W r ω ≠ 0 := hr
      by_cases hrs : r ≤ s
      · have hn : r ∉ Ioc s t := fun h ↦ not_le.mpr h.1 hrs
        simp [hudef, signIntegrand, hrt.2, hrs, hn]
      · have hm : r ∈ Ioc s t := ⟨not_le.mp hrs, hrt.2⟩
        simp [hudef, signIntegrand, hrt.2, hrs, hm, mul_pow, sign_sq_of_ne_zero_aux hr']
    rw [wienerDriftEnergy, integral_congr_ae h1, integral_const_mul,
      integral_indicator_one measurableSet_Ioc, measureReal_def, timeMeasure_Ioc, min_self,
      ENNReal.toReal_ofReal (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))]
  have hZt : wienerDriftDensity hW t u =ᵐ[P] fun ω ↦
      exp (θ * (tanakaMap φ (W · ω) t - tanakaMap φ (W · ω) s) - θ ^ 2 * ((t : ℝ) - s) / 2) := by
    filter_upwards [hI, hE] with ω h1 h2
    rw [wienerDriftDensity, h1, h2]
  have hmart := setIntegral_wienerDriftDensity_eq hW hu hK hst hA
  rw [integral_congr_ae (ae_restrict_of_ae hZt), integral_congr_ae (ae_restrict_of_ae hZs),
    Pi.one_def, setIntegral_const, smul_eq_mul, mul_one] at hmart
  calc ∫ ω in A, exp (θ * (tanakaMap φ (W · ω) t - tanakaMap φ (W · ω) s)) ∂P
      = ∫ ω in A, exp (θ * (tanakaMap φ (W · ω) t - tanakaMap φ (W · ω) s) -
          θ ^ 2 * ((t : ℝ) - s) / 2) * exp (θ ^ 2 * ((t : ℝ) - s) / 2) ∂P := by
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        simp only [← exp_add, sub_add_cancel]
    _ = exp (θ ^ 2 * ((t : ℝ) - s) / 2) * P.real A := by
        rw [integral_mul_const, hmart, mul_comm]

/-- **Gaussian increments independent of the past**, transition form: for `s ≤ t`, `A` known at
`s` and a Borel set `B`, `P(A, M_t - M_s ∈ B) = P(A) N(0, t - s)(B)`. -/
theorem measure_inter_preimage_tanakaMap_sub {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω}
    (hA : MeasurableSet[ℱ s] A) {B : Set ℝ} (hB : MeasurableSet B) :
    P (A ∩ (fun ω ↦ tanakaMap φ (W · ω) t - tanakaMap φ (W · ω) s) ⁻¹' B) =
      P A * gaussianReal 0 (t - s) B := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  set Y : Ω → ℝ := fun ω ↦ tanakaMap φ (W · ω) t - tanakaMap φ (W · ω) s
  have hX := adapted_tanakaMap hW.adapted φ
  have hY : Measurable Y :=
    ((hX t).mono (ℱ.le t) le_rfl).sub ((hX s).mono (ℱ.le s) le_rfl)
  set ν : Measure ℝ := P A • gaussianReal 0 (t - s)
  set μA : Measure ℝ := (P.restrict A).map Y
  have hν : ν = μA := by
    refine TauCeti.Measure.ext_of_mgf ?_ (Eventually.of_forall fun c ↦ ?_)
    · have huniv : integrableExpSet id ν = univ := Set.eq_univ_of_forall fun c ↦
        (integrable_exp_mul_gaussianReal (μ := 0) (v := t - s) c).smul_measure
          (measure_ne_top P A)
      simp [huniv]
    · change mgf id (P A • gaussianReal 0 (t - s)) c = mgf id ((P.restrict A).map Y) c
      rw [mgf_smul_measure, mgf_id_gaussianReal, mgf, integral_map hY.aemeasurable (by fun_prop)]
      simp only [id, Y]
      rw [setIntegral_exp_tanakaMap_sub hW hWp hc hφ hst hA c, measureReal_def,
        NNReal.coe_sub hst]
      ring_nf
  have h := congrArg (fun μ : Measure ℝ ↦ μ B) hν
  simp only [ν, μA, smul_apply, smul_eq_mul, Measure.map_apply hY hB,
    Measure.restrict_apply (hY hB)] at h
  rw [inter_comm, ← h]

/-- The increments of `M = ∫ sgn(W) dW` are Gaussian: `M_t - M_s ~ N(0, t - s)`. -/
theorem hasLaw_tanakaMap_sub {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun ω ↦ tanakaMap φ (W · ω) t - tanakaMap φ (W · ω) s) (gaussianReal 0 (t - s)) P := by
  have hX := adapted_tanakaMap hW.adapted φ
  have hY : Measurable fun ω ↦ tanakaMap φ (W · ω) t - tanakaMap φ (W · ω) s :=
    ((hX t).mono (ℱ.le t) le_rfl).sub ((hX s).mono (ℱ.le s) le_rfl)
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨hY.aemeasurable, Measure.ext fun B hB ↦ ?_⟩
  rw [Measure.map_apply hY hB]
  simpa using measure_inter_preimage_tanakaMap_sub hW hWp hc hφ hst (A := univ)
    MeasurableSet.univ hB

/-- The increments of `M = ∫ sgn(W) dW` are independent of the past. -/
theorem indep_tanakaMap_sub {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (.comap (fun ω ↦ tanakaMap φ (W · ω) t - tanakaMap φ (W · ω) s) inferInstance)
      (ℱ s) P := by
  rw [Indep_iff]
  intro B A hB hA
  obtain ⟨B, hBmeas, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
  have hlaw := hasLaw_tanakaMap_sub hW hWp hc hφ hst
  rw [inter_comm, measure_inter_preimage_tanakaMap_sub hW hWp hc hφ hst hA hBmeas,
    ← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable hBmeas, mul_comm]

/-- **`∫ sgn(W) dW` is a Brownian motion** (pre-Brownian, in the filtration of `W`): the Tanaka
map of `W` is a filtered pre-Brownian motion. The proof goes through the exponential
martingale and not through Lévy's characterisation. -/
theorem isFilteredPreBrownianReal_tanakaMap :
    IsFilteredPreBrownianReal ℱ (fun t ω ↦ tanakaMap φ (W · ω) t) P :=
  isFilteredPreBrownianReal_of_hasLaw_sub (adapted_tanakaMap hW.adapted φ)
    (ae_of_all _ fun _ ↦ tanakaMap_zero_right φ _)
    (fun _ _ hst ↦ hasLaw_tanakaMap_sub hW hWp hc hφ hst)
    (fun _ _ hst ↦ indep_tanakaMap_sub hW hWp hc hφ hst)

/-- **The Tanaka map preserves the Wiener measure**: the path law of `g(W)` is that of `W`. -/
theorem map_tanakaMap :
    P.map (fun ω ↦ tanakaMap φ (W · ω)) = P.map (fun ω t ↦ W t ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hX := isFilteredPreBrownianReal_tanakaMap hW hWp hc hφ
  have hXm := adapted_tanakaMap hW.adapted φ
  exact (map_eq_iff_forall_finset_map_restrict_eq
    (X := fun t ω ↦ tanakaMap φ (W · ω) t) (Y := W)
    (measurable_pi_iff.2 fun t ↦ (hXm t).mono (ℱ.le t) le_rfl).aemeasurable
    (measurable_pi_iff.2 fun _ ↦ hW.adapted.measurable).aemeasurable).2
    fun I ↦ (hX.hasLaw I).map_eq.trans (hW.hasLaw I).map_eq.symm

end Brownian

/-! ### Reflection: `W_t` is not a function of `∫ sgn(W) dW` -/

section Reflection

/-- **Reflection invariance of the Wiener measure**: `-W` has the path law of `W`. -/
theorem map_neg_eq_map_of_isPreBrownianReal (hW : IsPreBrownianReal W P)
    (hWm : ∀ t, Measurable (W t)) :
    P.map (fun ω t ↦ -W t ω) = P.map (fun ω t ↦ W t ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact (map_eq_iff_forall_finset_map_restrict_eq (X := -W) (Y := W)
    (measurable_pi_iff.2 fun t ↦ (hWm t).neg).aemeasurable
    (measurable_pi_iff.2 hWm).aemeasurable).2
    fun I ↦ (hW.neg.hasLaw I).map_eq.trans (hW.hasLaw I).map_eq.symm

/-- A pre-Brownian motion does not vanish at a time `t > 0`, almost surely. -/
theorem ae_ne_zero_of_isPreBrownianReal (hW : IsPreBrownianReal W P) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, W t ω ≠ 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) ht.ne'
  have h := hW.hasLaw_eval t
  rw [ae_iff]
  simp only [ne_eq, not_not]
  change P (W t ⁻¹' {0}) = 0
  rw [← Measure.map_apply_of_aemeasurable h.aemeasurable (measurableSet_singleton 0), h.map_eq]
  exact measure_singleton 0

/-- **The sign of `W_t` is invisible to an even functional of the path.** Let `F` be a measurable
functional of the path with `F(-w) = F(w)`. For `t > 0` the parity `1_{W_t > 0}` is uniform on
`ZMod 2` and independent of `F(W)`. The proof is an averaging over the group `ZMod 2`
(`indepFun_of_forall_map_add_eq`): the reflection `W ↦ -W` preserves the law,
fixes `F(W)` and adds `1` to the parity, since `W_t ≠ 0` almost surely. -/
theorem indepFun_parity_of_neg_eq {β : Type*} [MeasurableSpace β] (hW : IsPreBrownianReal W P)
    (hWm : ∀ t, Measurable (W t)) {F : (ℝ≥0 → ℝ) → β} (hF : Measurable F)
    (hFneg : ∀ w, F (-w) = F w) {t : ℝ≥0} (ht : 0 < t) :
    IndepFun (fun ω ↦ F (W · ω)) (fun ω ↦ if 0 < W t ω then (1 : ZMod 2) else 0) P ∧
      P.map (fun ω ↦ if 0 < W t ω then (1 : ZMod 2) else 0) =
        (2⁻¹ : ℝ≥0∞) • Measure.count := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have : IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • (Measure.count : Measure (ZMod 2))) := by
    constructor
    rw [smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card, ZMod.card, smul_eq_mul]
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  set ρ : (ℝ≥0 → ℝ) → ZMod 2 := fun w ↦ if 0 < w t then 1 else 0 with hρdef
  have hρ : Measurable ρ :=
    Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply t)) measurable_const
      measurable_const
  have hWpath : Measurable fun ω t ↦ W t ω := measurable_pi_iff.2 hWm
  have hWneg : Measurable fun ω t ↦ -W t ω := measurable_pi_iff.2 fun t ↦ (hWm t).neg
  have hne := ae_ne_zero_of_isPreBrownianReal hW ht
  refine indepFun_of_forall_map_add_eq (hF.comp hWpath) (hρ.comp hWpath)
    fun c ↦ ?_
  rcases (show c = 0 ∨ c = 1 by revert c; decide) with rfl | rfl
  · simp only [add_zero]
  · calc P.map (fun ω ↦ ((F ∘ fun ω t ↦ W t ω) ω, (ρ ∘ fun ω t ↦ W t ω) ω + 1))
        = P.map ((fun w ↦ (F w, ρ w)) ∘ fun ω t ↦ -W t ω) := by
          refine Measure.map_congr ?_
          filter_upwards [hne] with ω hω
          simp only [Function.comp_apply, Prod.mk.injEq]
          refine ⟨(hFneg fun s ↦ W s ω).symm, ?_⟩
          rcases hω.lt_or_gt with h | h
          · simp [hρdef, h.not_gt, neg_pos.2 h]
          · simp only [hρdef, h, ↓reduceIte, Left.neg_pos_iff, h.not_gt]
            decide
      _ = (P.map fun ω t ↦ -W t ω).map (fun w ↦ (F w, ρ w)) :=
          (Measure.map_map (hF.prodMk hρ) hWneg).symm
      _ = (P.map fun ω t ↦ W t ω).map (fun w ↦ (F w, ρ w)) := by
          rw [map_neg_eq_map_of_isPreBrownianReal hW hWm]
      _ = P.map (fun ω ↦ ((F ∘ fun ω t ↦ W t ω) ω, (ρ ∘ fun ω t ↦ W t ω) ω)) :=
          Measure.map_map (hF.prodMk hρ) hWpath

/-- **No even functional of the path determines `W_t`**, for `t > 0`: `W_t` is not almost surely
a measurable function of `F(W)`. -/
theorem not_exists_measurable_ae_eq_of_neg_eq {β : Type*} [MeasurableSpace β]
    (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t)) {F : (ℝ≥0 → ℝ) → β}
    (hF : Measurable F) (hFneg : ∀ w, F (-w) = F w) {t : ℝ≥0} (ht : 0 < t) :
    ¬ ∃ h : β → ℝ, Measurable h ∧ ∀ᵐ ω ∂P, h (F (W · ω)) = W t ω := by
  rintro ⟨h, hh, hae⟩
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨hind, hlaw⟩ := indepFun_parity_of_neg_eq hW hWm hF hFneg ht
  have hR : Measurable fun ω ↦ if 0 < W t ω then (1 : ZMod 2) else 0 :=
    Measurable.ite (measurableSet_lt measurable_const (hWm t)) measurable_const measurable_const
  have hμ : ∃ B, MeasurableSet B ∧ ((2⁻¹ : ℝ≥0∞) • (Measure.count : Measure (ZMod 2))) B ≠ 0 ∧
      ((2⁻¹ : ℝ≥0∞) • (Measure.count : Measure (ZMod 2))) B ≠ 1 := by
    refine ⟨{0}, measurableSet_singleton 0, ?_, ?_⟩ <;>
      rw [smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]
    · exact ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top
    · rw [Ne, ENNReal.inv_eq_one]
      exact OfNat.ofNat_ne_one 2
  refine not_exists_measurable_comap_ae_eq_of_indepFun hR hind hlaw hμ
    ⟨fun ω ↦ if 0 < h (F (W · ω)) then 1 else 0, ?_, ?_⟩
  · let _ : MeasurableSpace Ω := MeasurableSpace.comap (fun ω ↦ F (W · ω)) inferInstance
    have hS : MeasurableSet {ω | 0 < h (F (W · ω))} :=
      ⟨{y | 0 < h y}, measurableSet_lt measurable_const hh, rfl⟩
    exact Measurable.ite hS measurable_const measurable_const
  · filter_upwards [hae] with ω hω
    simp only [hω]

/-- **An even functional of the path has no left inverse**: no measurable `Z` recovers the path
`W` from `F(W)` almost surely. -/
theorem not_exists_measurable_ae_comp_eq_of_neg_eq {β : Type*} [MeasurableSpace β]
    (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t)) {F : (ℝ≥0 → ℝ) → β}
    (hF : Measurable F) (hFneg : ∀ w, F (-w) = F w) :
    ¬ ∃ Z : β → ℝ≥0 → ℝ, Measurable Z ∧ ∀ᵐ ω ∂P, Z (F (W · ω)) = fun t ↦ W t ω := by
  rintro ⟨Z, hZ, hae⟩
  refine not_exists_measurable_ae_eq_of_neg_eq hW hWm hF hFneg (t := 1) one_pos
    ⟨fun y ↦ Z y 1, (measurable_pi_apply 1).comp hZ, ?_⟩
  filter_upwards [hae] with ω hω
  simp only [hω]

/-- **Tanaka, reflection.** For `t > 0` the parity `1_{W_t > 0}` is uniform and independent of
the whole Tanaka process `g(W)`, for every choice of the subsequences `φ`. -/
theorem indepFun_tanakaMap_parity (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (φ : ℝ≥0 → ℕ → ℕ) {t : ℝ≥0} (ht : 0 < t) :
    IndepFun (fun ω ↦ tanakaMap φ (W · ω)) (fun ω ↦ if 0 < W t ω then (1 : ZMod 2) else 0) P ∧
      P.map (fun ω ↦ if 0 < W t ω then (1 : ZMod 2) else 0) =
        (2⁻¹ : ℝ≥0∞) • Measure.count :=
  indepFun_parity_of_neg_eq hW hWm (measurable_tanakaMap φ) (tanakaMap_neg φ) ht

/-- **Tanaka, no left inverse.** For `t > 0`, `W_t` is not almost surely a measurable function of
the Tanaka process `g(W)`. -/
theorem not_exists_measurable_ae_eq_tanakaMap (hW : IsPreBrownianReal W P)
    (hWm : ∀ t, Measurable (W t)) (φ : ℝ≥0 → ℕ → ℕ) {t : ℝ≥0} (ht : 0 < t) :
    ¬ ∃ h : (ℝ≥0 → ℝ) → ℝ, Measurable h ∧ ∀ᵐ ω ∂P, h (tanakaMap φ (W · ω)) = W t ω :=
  not_exists_measurable_ae_eq_of_neg_eq hW hWm (measurable_tanakaMap φ) (tanakaMap_neg φ) ht

/-- **Tanaka, no left inverse**, path form: no measurable `Z` has `Z(g(W)) = W` almost surely. -/
theorem not_exists_measurable_ae_comp_tanakaMap_eq (hW : IsPreBrownianReal W P)
    (hWm : ∀ t, Measurable (W t)) (φ : ℝ≥0 → ℕ → ℕ) :
    ¬ ∃ Z : (ℝ≥0 → ℝ) → ℝ≥0 → ℝ, Measurable Z ∧
      ∀ᵐ ω ∂P, Z (tanakaMap φ (W · ω)) = fun t ↦ W t ω :=
  not_exists_measurable_ae_comp_eq_of_neg_eq hW hWm (measurable_tanakaMap φ) (tanakaMap_neg φ)

end Reflection

end ProbabilityTheory
