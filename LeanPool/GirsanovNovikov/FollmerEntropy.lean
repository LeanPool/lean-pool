/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import LeanPool.GirsanovNovikov.Bounded
public import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import LeanPool.StochasticAnalysisToolkit.KLDivergenceSufficiency

/-!
# Föllmer's entropy identity and the entropy of a Wiener shift

For the Girsanov measure `Q` of a bounded predictable drift `u`, the relative entropy of `Q` with
respect to `P` is the mean energy `½ E_Q ∫_0^T u²` (Föllmer). The entropy of the law of the shifted
path `W - ∫_0^{· ∧ T} u` with respect to the law of `W` is at most `½ E_P ∫_0^T u²` (Üstünel), with
equality exactly when the shifted path is sufficient for the pair `(P, Q)`. The densities come from
`Bounded`.

## Setting and conventions

As in `Bounded`: `W` is a pre-Brownian motion relative to a raw filtration `ℱ` under `P`
(Tau Ceti's `IsFilteredPreBrownianReal`), dimension one, time `ℝ≥0`, a finite horizon `T`, and a
strongly predictable drift bounded by `K`. The density is `Z^u_T = exp(∫_0^T u dW - ½ ∫_0^T u²)`
(`wienerDriftDensity`), the Girsanov measure `Q = Z^u_T · P`. Entropies are Mathlib's `klDiv`,
in `[0, ∞]`. Paths live in `ℝ≥0 → ℝ` with the product σ-algebra; no continuity is used.
`wienerDriftPath W T u ω` is the path `t ↦ W_t - ∫_0^{t ∧ T} u`, the drift stopped at `T`.

## Main results

* `integral_wienerDriftDensity_mul_sub_eq_zero`, `integral_sub_withDensity_wienerDriftDensity`:
  **mean zero under `Q`**: `E_Q (∫_0^T v dW - ∫_0^T v u) = 0` for bounded predictable `v`, the
  integral of `v` against the `Q`-Brownian motion `W - ∫_0^· u`.
* `klDiv_withDensity_wienerDriftDensity_left`: **Föllmer's identity**, `KL(Q | P) = ½ E_Q ∫_0^T u²`.
* `klDiv_withDensity_wienerDriftDensity_right`: the reverse entropy, `KL(P | Q) = ½ E_P ∫_0^T u²`.
* `wienerDriftIntegral_indicator_Ioc`, `wienerDriftDensity_indicator_Ioc`: **horizon
  consistency**: on a horizon `T' ≥ T`, the drift stopped at `T` has the integral and the density
  of the drift on the horizon `T`.
* `stronglyAdapted_wienerDriftShift`: `∫_0^t u` is `ℱ t`-measurable.
* `isFilteredPreBrownianReal_withDensity_wienerDriftDensity`,
  `map_wienerDriftPath_withDensity_wienerDriftDensity`: **Girsanov's theorem on the whole time
  axis**: under `Q`, `W - ∫_0^{· ∧ T} u` is a pre-Brownian motion relative to `ℱ`, and its path has
  the law of the path of `W` under `P`. This adds to `Bounded` the increments
  after `T` and the joint law.
* `klDiv_map_wienerDriftPath_le`: **Üstünel's entropic inequality**,
  `KL(law of W - ∫_0^{· ∧ T} u | law of W) ≤ ½ E_P ∫_0^T u²`;
  `map_wienerDriftPath_equivalent`: the two laws are equivalent.
* `klDiv_map_wienerDriftPath_eq_iff`: **equality is sufficiency**: it holds iff
  `½ ∫_0^T u² - ∫_0^T u dW = log dP/dQ` is a measurable function of the shifted path;
  `klDiv_map_wienerDriftPath_eq_of_leftInverse`: a measurable left inverse gives equality.

## Proof

1. *Mean zero under `Q`, without an Itô formula.* For every real `c`, `E Z^{u + c v}_T = 1`
   (`integral_wienerDriftDensity`, the drift `u + c v` being bounded), and
   `Z^{u + c v}_T = Z^u_T exp(c D - c² ∫ v² / 2)` with `D = ∫ v dW - ∫ v u`, by linearity of the
   integral (`wienerDriftIntegral_add_mul_ae_eq`) and of the energy. With `exp y ≥ 1 + y`,
   `c E_Q D ≤ c² E_Q ∫ v² / 2` for every `c`, hence `E_Q D = 0`. Integrability: `Z^u_T ∈ L²`
   (`memLp_two_wienerDriftDensity`, `Z_T² ≤ e^{K² T} Z^{2u}_T`). With `v = u` this is
   `E_Q ∫ u dW = E_Q ∫ u²`, and Föllmer's identity follows from `log Z = ∫ u dW - ½ ∫ u²`.
2. *Horizon consistency.* The case of a bounded drift of
   `wienerDriftIntegral_eq_indicator` (`Bounded`): the
   continuous linear maps `f ↦ ∫_0^{T'} (extension of f by zero) dW` and `f ↦ ∫_0^T f dW` on
   predictable `L²` agree on Tau Ceti's predictable rectangles (`l2Integral_unique`). The cuts
   `1_{(0, T]}` and `1_{[0, T]}` differ only at the time `0`, which carries no mass.
3. *Path space.* For `s ≤ t`, the theorem of `Bounded` on the horizon `max t T`, for the drift
   stopped at `T`, gives the increments of `W - ∫_0^{· ∧ T} u` under the same `Q`; Tau Ceti's
   `Adapted.isFilteredPreBrownianReal` gives a pre-Brownian motion, and Mathlib's projective
   limits give the law on `ℝ≥0 → ℝ`.
4. *Entropy.* Data processing (`klDiv_map_le`) along the shifted path, which carries `Q` to the
   law of `W`, bounds the entropy by `KL(P | Q)`; `InformationTheory.klDiv_map_eq_iff_rnDeriv`
   (Kullback–Leibler) gives the equality case.

## Not treated

The converse "equality implies a left inverse" (Üstünel 2009, through the representation of the
density of the image law by an adapted drift, an Itô representation theorem that the pinned Tau Ceti
does not have); unbounded drifts (Novikov's condition); dimension `d`.

## References

* H. Föllmer, *Time reversal on Wiener space*, in *Stochastic Processes — Mathematics and Physics*
  (Bielefeld, 1984), Lecture Notes in Math. 1158, Springer, 1986, 119–129,
  doi:10.1007/BFb0080212 (the identity `H(Q | P) = ½ E_Q ∫ |u|²`).
* A. S. Üstünel, *Entropy, invertibility and variational calculus of adapted shifts on Wiener
  space*, J. Funct. Anal. 257 (2009), 3655–3689, doi:10.1016/j.jfa.2009.03.015 (the inequality
  `H(U_# μ | μ) ≤ ½ E_μ |u|²_H` and its equality case).
* S. Kullback and R. A. Leibler, *On information and sufficiency*, Ann. Math. Statist. 22 (1951),
  79–86, doi:10.1214/aoms/1177729694 (equality in data processing).
* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.5 (Girsanov's theorem, through `Bounded`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Real TauCeti.Probability InformationTheory
open scoped NNReal ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {u v : ℝ≥0 → Ω → ℝ} {K L : ℝ}

/-! ### Linearity of the drift integral and of the energy -/

section Linear

private theorem abs_add_mul_le_of_bound (hK : ∀ x ω, |u x ω| ≤ K) (hL : ∀ x ω, |v x ω| ≤ L) (c : ℝ)
    (x : ℝ≥0) (ω : Ω) : |u x ω + c * v x ω| ≤ K + |c| * L :=
  (abs_add_le _ _).trans (add_le_add (hK x ω) (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hL x ω) (abs_nonneg c)))

theorem integrable_timeSection_mul_of_bound (hu : IsStronglyPredictable ℱ u)
    (hv : IsStronglyPredictable ℱ v) (hK : ∀ x ω, |u x ω| ≤ K) (hL : ∀ x ω, |v x ω| ≤ L)
    (T : ℝ≥0) (ω : Ω) : Integrable (fun x ↦ v x ω * u x ω) (timeMeasure T) := by
  have hiu := integrable_timeSection_of_bound hu hK T ω
  have hiv := integrable_timeSection_of_bound hv hL T ω
  refine Integrable.of_bound (C := L * K)
    (hiv.aestronglyMeasurable.mul hiu.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hL x ω) (hK x ω) (abs_nonneg _) ((abs_nonneg _).trans (hL x ω))

/-- The cross energy `∫_0^T v u` of two bounded drifts is at most `L K T`. -/
theorem abs_integral_timeSection_mul_le (hK : ∀ x ω, |u x ω| ≤ K) (hL : ∀ x ω, |v x ω| ≤ L)
    (T : ℝ≥0) (ω : Ω) : |∫ x, v x ω * u x ω ∂timeMeasure T| ≤ L * K * T := by
  have h := norm_integral_le_of_norm_le_const (μ := timeMeasure T)
    (f := fun x ↦ v x ω * u x ω) (C := L * K) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hL x ω) (hK x ω) (abs_nonneg _) ((abs_nonneg _).trans (hL x ω)))
  simpa [measureReal_def, timeMeasure_univ] using h

/-- The energy of a drift bounded by `K` on the horizon `T` is at most `K² T`. -/
theorem wienerDriftEnergy_le (hK : ∀ x ω, |u x ω| ≤ K) (T : ℝ≥0) (ω : Ω) :
    wienerDriftEnergy T u ω ≤ K ^ 2 * T := by
  have h := norm_integral_le_of_norm_le_const (μ := timeMeasure T)
    (f := fun x ↦ u x ω ^ 2) (C := K ^ 2) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hK x ω) 2)
  rw [Real.norm_eq_abs] at h
  simpa [measureReal_def, timeMeasure_univ, wienerDriftEnergy] using (le_abs_self _).trans h

/-- The drift integral is linear: `∫ (u + c v) dW = ∫ u dW + c ∫ v dW`, almost surely. -/
theorem wienerDriftIntegral_add_mul_ae_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hu : IsStronglyPredictable ℱ u) (hv : IsStronglyPredictable ℱ v) (hK : ∀ x ω, |u x ω| ≤ K)
    (hL : ∀ x ω, |v x ω| ≤ L) (T : ℝ≥0) (c : ℝ) :
    wienerDriftIntegral hW T (fun x ω ↦ u x ω + c * v x ω) =ᵐ[P]
      fun ω ↦ wienerDriftIntegral hW T u ω + c * wienerDriftIntegral hW T v ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hmu := memLp_uncurry_of_bound (P := P) hu hK T
  have hmv := memLp_uncurry_of_bound (P := P) hv hL T
  have hmw : MemLp (Function.uncurry fun x ω ↦ u x ω + c * v x ω) 2
      (ℱ.predictableMeasure P T) := hmu.add (hmv.const_smul c)
  have hto : hmw.toLp (Function.uncurry fun x ω ↦ u x ω + c * v x ω) =
      hmu.toLp (Function.uncurry u) + c • hmv.toLp (Function.uncurry v) := by
    rw [← MemLp.toLp_const_smul, ← MemLp.toLp_add]
    rfl
  rw [wienerDriftIntegral_of_memLp hW hmw, wienerDriftIntegral_of_memLp hW hmu,
    wienerDriftIntegral_of_memLp hW hmv, hto, map_add, map_smul]
  filter_upwards [Lp.coeFn_add (hW.l2Integral T (hmu.toLp _))
      (c • hW.l2Integral T (hmv.toLp _)), Lp.coeFn_smul c (hW.l2Integral T (hmv.toLp _))]
    with ω h₁ h₂
  rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, smul_eq_mul]

/-- The energy expands: `∫ (u + c v)² = ∫ u² + 2 c ∫ v u + c² ∫ v²`. -/
theorem wienerDriftEnergy_add_mul (hu : IsStronglyPredictable ℱ u)
    (hv : IsStronglyPredictable ℱ v) (hK : ∀ x ω, |u x ω| ≤ K) (hL : ∀ x ω, |v x ω| ≤ L)
    (T : ℝ≥0) (c : ℝ) (ω : Ω) :
    wienerDriftEnergy T (fun x ω ↦ u x ω + c * v x ω) ω =
      wienerDriftEnergy T u ω + 2 * c * ∫ x, v x ω * u x ω ∂timeMeasure T +
        c ^ 2 * wienerDriftEnergy T v ω := by
  have huu := integrable_timeSection_mul_of_bound hu hu hK hK T ω
  have hvu := integrable_timeSection_mul_of_bound hu hv hK hL T ω
  have hvv := integrable_timeSection_mul_of_bound hv hv hL hL T ω
  have heq : (fun x ↦ (u x ω + c * v x ω) ^ 2) =
      fun x ↦ (u x ω * u x ω + 2 * c * (v x ω * u x ω)) + c ^ 2 * (v x ω * v x ω) := by
    funext x
    ring
  have hu2 : (fun x ↦ u x ω ^ 2) = fun x ↦ u x ω * u x ω := funext fun x ↦ sq _
  have hv2 : (fun x ↦ v x ω ^ 2) = fun x ↦ v x ω * v x ω := funext fun x ↦ sq _
  simp only [wienerDriftEnergy]
  rw [heq, hu2, hv2, integral_add (f := fun x ↦ u x ω * u x ω + 2 * c * (v x ω * u x ω))
    (huu.add (hvu.const_mul _)) (hvv.const_mul _),
    integral_add (f := fun x ↦ u x ω * u x ω) huu (hvu.const_mul _), integral_const_mul,
    integral_const_mul]

/-- For a bounded drift, the density `Z_T` is square integrable: `Z_T² ≤ e^{K² T} Z^{2u}_T`. -/
theorem memLp_two_wienerDriftDensity (hW : IsFilteredPreBrownianReal ℱ W P)
    (hu : IsStronglyPredictable ℱ u) (hK : ∀ x ω, |u x ω| ≤ K) (T : ℝ≥0) :
    MemLp (wienerDriftDensity hW T u) 2 P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have h2 : IsStronglyPredictable ℱ fun x ω ↦ u x ω + 1 * u x ω := hu.add (hu.const_mul 1)
  have hle : ∀ᵐ ω ∂P, ‖wienerDriftDensity hW T u ω ^ 2‖ ≤
      exp (K ^ 2 * T) * wienerDriftDensity hW T (fun x ω ↦ u x ω + 1 * u x ω) ω := by
    filter_upwards [wienerDriftIntegral_add_mul_ae_eq hW hu hu hK hK T 1] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), wienerDriftDensity, wienerDriftDensity,
      hω, wienerDriftEnergy_add_mul hu hu hK hK T 1 ω]
    have hE : ∫ x, u x ω * u x ω ∂timeMeasure T = wienerDriftEnergy T u ω := by
      simp only [wienerDriftEnergy, sq]
    rw [hE, sq, ← exp_add, ← exp_add]
    have := wienerDriftEnergy_le hK T ω
    exact exp_le_exp.2 (by linarith)
  exact (memLp_two_iff_integrable_sq
    (measurable_wienerDriftDensity hW hu T).aestronglyMeasurable).2
    (((integrable_wienerDriftDensity hW h2 (abs_add_mul_le_of_bound hK hK 1) T).const_mul _).mono'
      ((measurable_wienerDriftDensity hW hu T).pow_const 2).aestronglyMeasurable hle)

end Linear

/-! ### Mean zero of the drift-corrected integral under the Girsanov measure -/

section ZeroMean

theorem memLp_two_wienerDriftIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hu : IsStronglyPredictable ℱ u) (hK : ∀ x ω, |u x ω| ≤ K) (T : ℝ≥0) :
    MemLp (wienerDriftIntegral hW T u) 2 P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [wienerDriftIntegral_of_memLp hW (memLp_uncurry_of_bound hu hK T)]
  exact Lp.memLp _

/-- The drift integral `∫_0^T u dW` of a bounded drift has mean zero under `P`. -/
theorem integral_wienerDriftIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hu : IsStronglyPredictable ℱ u) (hK : ∀ x ω, |u x ω| ≤ K) (T : ℝ≥0) :
    ∫ ω, wienerDriftIntegral hW T u ω ∂P = 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [wienerDriftIntegral_of_memLp hW (memLp_uncurry_of_bound hu hK T)]
  exact hW.integral_l2Integral T _

private theorem eq_zero_of_forall_mul_le {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ c : ℝ, c * a ≤ c ^ 2 / 2 * b) : a = 0 := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c * (b + 1) :=
    ⟨a / (b + 1), (div_mul_cancel₀ a (by linarith)).symm⟩
  have h1 := h c
  have hc2 : c ^ 2 ≤ 0 := by nlinarith [mul_nonneg (sq_nonneg c) hb]
  rw [pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hc2 (sq_nonneg _)), zero_mul]

/-- **The drift-corrected integral has mean zero under the Girsanov measure.** For bounded
strongly predictable `u` and `v`,
`∫ Z^u_T (∫_0^T v dW - ∫_0^T v u) dP = 0`, that is `E_Q ∫_0^T v dX = 0` for `Q = Z^u_T · P` and
`X = W - ∫_0^· u`. The proof differentiates nothing: `E Z^{u + c v}_T = 1` for every real `c`
(`integral_wienerDriftDensity`), `Z^{u + c v}_T = Z^u_T exp(c D - c² ∫ v² / 2)` with `D` the
drift-corrected integral, and `exp y ≥ 1 + y` give `c E_Q D ≤ c² E_Q ∫ v² / 2` for every `c`. -/
theorem integral_wienerDriftDensity_mul_sub_eq_zero (hW : IsFilteredPreBrownianReal ℱ W P)
    (hu : IsStronglyPredictable ℱ u) (hv : IsStronglyPredictable ℱ v) (hK : ∀ x ω, |u x ω| ≤ K)
    (hL : ∀ x ω, |v x ω| ≤ L) (T : ℝ≥0) :
    ∫ ω, wienerDriftDensity hW T u ω *
      (wienerDriftIntegral hW T v ω - ∫ x, v x ω * u x ω ∂timeMeasure T) ∂P = 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hZi := integrable_wienerDriftDensity hW hu hK T
  have hJm : StronglyMeasurable fun ω ↦ ∫ x, v x ω * u x ω ∂timeMeasure T :=
    StronglyMeasurable.integral_prod_left (f := fun x ω ↦ v x ω * u x ω)
      ((hv.mono ℱ.predictable_le_prod).mul (hu.mono ℱ.predictable_le_prod))
  have hD2 : MemLp (fun ω ↦ wienerDriftIntegral hW T v ω -
      ∫ x, v x ω * u x ω ∂timeMeasure T) 2 P :=
    (memLp_two_wienerDriftIntegral hW hv hL T).sub (MemLp.of_bound hJm.aestronglyMeasurable
      (L * K * T) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact abs_integral_timeSection_mul_le hK hL T ω))
  have hZD : Integrable (fun ω ↦ wienerDriftDensity hW T u ω *
      (wienerDriftIntegral hW T v ω - ∫ x, v x ω * u x ω ∂timeMeasure T)) P :=
    (memLp_two_wienerDriftDensity hW hu hK T).integrable_mul hD2
  have hZE : Integrable (fun ω ↦ wienerDriftDensity hW T u ω * wienerDriftEnergy T v ω) P :=
    hZi.mul_bdd (c := L ^ 2 * T)
      (stronglyMeasurable_wienerDriftEnergy hv T).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (wienerDriftEnergy_nonneg T v ω)]
        exact wienerDriftEnergy_le hL T ω)
  have hb : 0 ≤ ∫ ω, wienerDriftDensity hW T u ω * wienerDriftEnergy T v ω ∂P :=
    integral_nonneg fun ω ↦ mul_nonneg (wienerDriftDensity_pos hW T u ω).le
      (wienerDriftEnergy_nonneg T v ω)
  refine eq_zero_of_forall_mul_le hb fun c ↦ ?_
  have hcv : IsStronglyPredictable ℱ fun x ω ↦ u x ω + c * v x ω := hu.add (hv.const_mul c)
  have hc := integral_wienerDriftDensity hW hcv (abs_add_mul_le_of_bound hK hL c) T
  have hle : ∀ᵐ ω ∂P, wienerDriftDensity hW T u ω + c * (wienerDriftDensity hW T u ω *
      (wienerDriftIntegral hW T v ω - ∫ x, v x ω * u x ω ∂timeMeasure T)) -
      c ^ 2 / 2 * (wienerDriftDensity hW T u ω * wienerDriftEnergy T v ω) ≤
      wienerDriftDensity hW T (fun x ω ↦ u x ω + c * v x ω) ω := by
    filter_upwards [wienerDriftIntegral_add_mul_ae_eq hW hu hv hK hL T c] with ω hω
    have hexp : wienerDriftDensity hW T (fun x ω ↦ u x ω + c * v x ω) ω =
        wienerDriftDensity hW T u ω * exp (c * (wienerDriftIntegral hW T v ω -
          ∫ x, v x ω * u x ω ∂timeMeasure T) - c ^ 2 / 2 * wienerDriftEnergy T v ω) := by
      rw [wienerDriftDensity, hω, wienerDriftEnergy_add_mul hu hv hK hL T c ω,
        wienerDriftDensity, ← exp_add]
      congr 1
      ring
    rw [hexp]
    have h1 := add_one_le_exp (c * (wienerDriftIntegral hW T v ω -
      ∫ x, v x ω * u x ω ∂timeMeasure T) - c ^ 2 / 2 * wienerDriftEnergy T v ω)
    have h2 := (wienerDriftDensity_pos hW T u ω).le
    nlinarith
  have hint := integral_mono_ae (μ := P)
    (f := fun ω ↦ wienerDriftDensity hW T u ω + c * (wienerDriftDensity hW T u ω *
      (wienerDriftIntegral hW T v ω - ∫ x, v x ω * u x ω ∂timeMeasure T)) -
      c ^ 2 / 2 * (wienerDriftDensity hW T u ω * wienerDriftEnergy T v ω))
    ((hZi.add (hZD.const_mul c)).sub (hZE.const_mul _))
    (integrable_wienerDriftDensity hW hcv (abs_add_mul_le_of_bound hK hL c) T) hle
  rw [integral_sub (f := fun ω ↦ wienerDriftDensity hW T u ω + c * (wienerDriftDensity hW T u ω *
      (wienerDriftIntegral hW T v ω - ∫ x, v x ω * u x ω ∂timeMeasure T)))
      (hZi.add (hZD.const_mul c)) (hZE.const_mul _),
    integral_add (f := wienerDriftDensity hW T u) hZi (hZD.const_mul c), integral_const_mul,
    integral_const_mul, integral_wienerDriftDensity hW hu hK T, hc] at hint
  linarith

/-- **Mean zero under the Girsanov measure**: under
`Q = Z^u_T · P`, the integral `∫_0^T v dX` of a bounded strongly predictable `v` against
`X = W - ∫_0^· u`, that is `∫_0^T v dW - ∫_0^T v u`, has mean zero. -/
theorem integral_sub_withDensity_wienerDriftDensity (hW : IsFilteredPreBrownianReal ℱ W P)
    (hu : IsStronglyPredictable ℱ u) (hv : IsStronglyPredictable ℱ v) (hK : ∀ x ω, |u x ω| ≤ K)
    (hL : ∀ x ω, |v x ω| ≤ L) (T : ℝ≥0) :
    ∫ ω, (wienerDriftIntegral hW T v ω - ∫ x, v x ω * u x ω ∂timeMeasure T)
      ∂P.withDensity (fun ω ↦ ENNReal.ofReal (wienerDriftDensity hW T u ω)) = 0 := by
  rw [integral_withDensity_eq_integral_toReal_smul
    (measurable_wienerDriftDensity hW hu T).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (wienerDriftDensity_pos hW T u _).le, smul_eq_mul]
  exact integral_wienerDriftDensity_mul_sub_eq_zero hW hu hv hK hL T

end ZeroMean

/-! ### Föllmer's identity and the reverse entropy -/

section Entropy

private theorem integrable_wienerDriftEnergy_of_bound [IsFiniteMeasure P]
    (hu : IsStronglyPredictable ℱ u) (hK : ∀ x ω, |u x ω| ≤ K) (T : ℝ≥0) :
    Integrable (wienerDriftEnergy T u) P :=
  Integrable.of_bound (C := K ^ 2 * T)
    (stronglyMeasurable_wienerDriftEnergy hu T).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (wienerDriftEnergy_nonneg T u ω)]
      exact wienerDriftEnergy_le hK T ω)

/-- **Föllmer's identity** on a finite horizon, for a bounded drift. For
`Q = exp(∫_0^T u dW - ½ ∫_0^T u²) · P`, `KL(Q | P) = ½ E_Q ∫_0^T u²`. Under `Q`, `W` is
`X + ∫_0^· u` with `X` Brownian on `[0, T]` (`hasLaw_sub_withDensity_wienerDriftDensity`): the
entropy of the law of a drifted Brownian motion is half the energy of the drift **under that
law**, along the drifted path. -/
theorem klDiv_withDensity_wienerDriftDensity_left (hW : IsFilteredPreBrownianReal ℱ W P)
    (hu : IsStronglyPredictable ℱ u) (hK : ∀ x ω, |u x ω| ≤ K) (T : ℝ≥0) :
    klDiv (P.withDensity fun ω ↦ ENNReal.ofReal (wienerDriftDensity hW T u ω)) P =
      ENNReal.ofReal ((∫ ω, wienerDriftEnergy T u ω
        ∂P.withDensity fun ω ↦ ENNReal.ofReal (wienerDriftDensity hW T u ω)) / 2) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hQ := isProbabilityMeasure_withDensity_wienerDriftDensity hW hu hK T
  have hZm := measurable_wienerDriftDensity hW hu T
  have hgm : Measurable fun ω ↦ wienerDriftIntegral hW T u ω - wienerDriftEnergy T u ω / 2 :=
    (stronglyMeasurable_wienerDriftIntegral hW T u).measurable.sub
      ((stronglyMeasurable_wienerDriftEnergy hu T).measurable.div_const 2)
  have hllr : llr (P.withDensity fun ω ↦ ENNReal.ofReal (wienerDriftDensity hW T u ω)) P =ᵐ[P]
      fun ω ↦ wienerDriftIntegral hW T u ω - wienerDriftEnergy T u ω / 2 :=
    TauCeti.llr_withDensity_exp hgm.aemeasurable
  have hac : P.withDensity (fun ω ↦ ENNReal.ofReal (wienerDriftDensity hW T u ω)) ≪ P :=
    withDensity_absolutelyContinuous _ _
  have hint : ∀ f : Ω → ℝ, ∫ ω, f ω
      ∂P.withDensity (fun ω ↦ ENNReal.ofReal (wienerDriftDensity hW T u ω)) =
      ∫ ω, wienerDriftDensity hW T u ω * f ω ∂P := fun f ↦ by
    rw [integral_withDensity_eq_integral_toReal_smul hZm.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (wienerDriftDensity_pos hW T u _).le, smul_eq_mul]
  have hZI : Integrable (fun ω ↦ wienerDriftDensity hW T u ω * wienerDriftIntegral hW T u ω) P :=
    (memLp_two_wienerDriftDensity hW hu hK T).integrable_mul
      (memLp_two_wienerDriftIntegral hW hu hK T)
  have hZE : Integrable (fun ω ↦ wienerDriftDensity hW T u ω * wienerDriftEnergy T u ω) P :=
    (integrable_wienerDriftDensity hW hu hK T).mul_bdd (c := K ^ 2 * T)
      (stronglyMeasurable_wienerDriftEnergy hu T).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (wienerDriftEnergy_nonneg T u ω)]
        exact wienerDriftEnergy_le hK T ω)
  have hgQ : Integrable (fun ω ↦ wienerDriftIntegral hW T u ω - wienerDriftEnergy T u ω / 2)
      (P.withDensity fun ω ↦ ENNReal.ofReal (wienerDriftDensity hW T u ω)) := by
    rw [integrable_withDensity_iff_integrable_smul' hZm.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (wienerDriftDensity_pos hW T u _).le, smul_eq_mul]
    simp only [mul_sub, mul_div_assoc']
    exact hZI.sub (hZE.div_const 2)
  have hzero := integral_wienerDriftDensity_mul_sub_eq_zero hW hu hu hK hK T
  have hE : ∀ ω, ∫ x, u x ω * u x ω ∂timeMeasure T = wienerDriftEnergy T u ω := fun ω ↦ by
    simp only [wienerDriftEnergy, sq]
  simp only [hE, mul_sub] at hzero
  rw [integral_sub hZI hZE] at hzero
  rw [klDiv_of_ac_of_integrable hac ((integrable_congr (hac.ae_le hllr)).2 hgQ),
    integral_congr_ae (hac.ae_le hllr), probReal_univ, probReal_univ, add_sub_cancel_right,
    hint, hint]
  congr 1
  simp only [mul_sub, mul_div_assoc']
  rw [integral_sub hZI (hZE.div_const 2), integral_div]
  linarith

private theorem withDensity_exp_withDensity_wienerDriftDensity
    (hW : IsFilteredPreBrownianReal ℱ W P) (hu : IsStronglyPredictable ℱ u) (T : ℝ≥0) :
    (P.withDensity fun ω ↦ ENNReal.ofReal (wienerDriftDensity hW T u ω)).withDensity
      (fun ω ↦ ENNReal.ofReal (exp (wienerDriftEnergy T u ω / 2 -
        wienerDriftIntegral hW T u ω))) = P := by
  have h := withDensity_inv_same (μ := P)
    (f := fun ω ↦ ENNReal.ofReal (wienerDriftDensity hW T u ω))
    (measurable_wienerDriftDensity hW hu T).ennreal_ofReal
    (ae_of_all _ fun ω ↦ by simp [wienerDriftDensity_pos hW T u ω])
    (ae_of_all _ fun ω ↦ ENNReal.ofReal_ne_top)
  rw [show (fun ω ↦ ENNReal.ofReal (exp (wienerDriftEnergy T u ω / 2 -
      wienerDriftIntegral hW T u ω))) =
      fun ω ↦ (ENNReal.ofReal (wienerDriftDensity hW T u ω))⁻¹ from funext fun ω ↦ by
    rw [wienerDriftDensity, ← ENNReal.ofReal_inv_of_pos (exp_pos _), ← exp_neg, neg_sub]]
  exact h

private theorem measurable_energy_sub_integral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hu : IsStronglyPredictable ℱ u) (T : ℝ≥0) :
    Measurable fun ω ↦ wienerDriftEnergy T u ω / 2 - wienerDriftIntegral hW T u ω :=
  ((stronglyMeasurable_wienerDriftEnergy hu T).measurable.div_const 2).sub
    (stronglyMeasurable_wienerDriftIntegral hW T u).measurable

/-- The Girsanov measure and `P` are equivalent: `P ≪ Z_T · P`, since `Z_T > 0`. -/
theorem absolutelyContinuous_withDensity_wienerDriftDensity
    (hW : IsFilteredPreBrownianReal ℱ W P) (hu : IsStronglyPredictable ℱ u) (T : ℝ≥0) :
    P ≪ P.withDensity fun ω ↦ ENNReal.ofReal (wienerDriftDensity hW T u ω) :=
  withDensity_absolutelyContinuous'
    (measurable_wienerDriftDensity hW hu T).ennreal_ofReal.aemeasurable
    (ae_of_all _ fun ω ↦ by simp [wienerDriftDensity_pos hW T u ω])

/-- The likelihood ratio of `P` against the Girsanov measure is
`exp(½ ∫_0^T u² - ∫_0^T u dW)`. -/
theorem rnDeriv_withDensity_wienerDriftDensity (hW : IsFilteredPreBrownianReal ℱ W P)
    (hu : IsStronglyPredictable ℱ u) (hK : ∀ x ω, |u x ω| ≤ K) (T : ℝ≥0) :
    P.rnDeriv (P.withDensity fun ω ↦ ENNReal.ofReal (wienerDriftDensity hW T u ω)) =ᵐ[
      P.withDensity fun ω ↦ ENNReal.ofReal (wienerDriftDensity hW T u ω)]
      fun ω ↦ ENNReal.ofReal
        (exp (wienerDriftEnergy T u ω / 2 - wienerDriftIntegral hW T u ω)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have := isProbabilityMeasure_withDensity_wienerDriftDensity hW hu hK T
  have h := Measure.rnDeriv_withDensity
    (P.withDensity fun ω ↦ ENNReal.ofReal (wienerDriftDensity hW T u ω))
    (measurable_energy_sub_integral hW hu T).exp.ennreal_ofReal
  rwa [withDensity_exp_withDensity_wienerDriftDensity hW hu T] at h

/-- **The reverse entropy of the Girsanov measure.** For `Q = exp(∫_0^T u dW - ½ ∫_0^T u²) · P`,
`KL(P | Q) = ½ E_P ∫_0^T u²`: the energy of the drift **under `P`**, since `∫_0^T u dW` has mean
zero under `P`. -/
theorem klDiv_withDensity_wienerDriftDensity_right (hW : IsFilteredPreBrownianReal ℱ W P)
    (hu : IsStronglyPredictable ℱ u) (hK : ∀ x ω, |u x ω| ≤ K) (T : ℝ≥0) :
    klDiv P (P.withDensity fun ω ↦ ENNReal.ofReal (wienerDriftDensity hW T u ω)) =
      ENNReal.ofReal ((∫ ω, wienerDriftEnergy T u ω ∂P) / 2) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hQ := isProbabilityMeasure_withDensity_wienerDriftDensity hW hu hK T
  have hllr := TauCeti.llr_withDensity_exp
    (R := P.withDensity fun ω ↦ ENNReal.ofReal (wienerDriftDensity hW T u ω))
    (measurable_energy_sub_integral hW hu T).aemeasurable
  rw [withDensity_exp_withDensity_wienerDriftDensity hW hu T] at hllr
  have hac := absolutelyContinuous_withDensity_wienerDriftDensity hW hu T
  have hI := (memLp_two_wienerDriftIntegral hW hu hK T).integrable one_le_two
  have hE := (integrable_wienerDriftEnergy_of_bound (P := P) hu hK T).div_const 2
  rw [klDiv_of_ac_of_integrable hac ((integrable_congr (hac.ae_le hllr)).2 (hE.sub hI)),
    integral_congr_ae (hac.ae_le hllr), probReal_univ, probReal_univ, add_sub_cancel_right,
    integral_sub hE hI, integral_wienerDriftIntegral hW hu hK T, integral_div, sub_zero]

end Entropy

/-! ### The drift stopped at a horizon -/

section Horizon

/-- The drift stopped at `T`, `1_{(0, T]} u`, is strongly predictable. -/
theorem isStronglyPredictable_indicator_Ioc_zero (hu : IsStronglyPredictable ℱ u) (T : ℝ≥0) :
    IsStronglyPredictable ℱ fun x ω ↦ (Ioc 0 T).indicator (fun x ↦ u x ω) x := by
  have h := (isStronglyPredictable_indicator_Ioc (ℱ := ℱ) (s := 0) (t := T)
    (ξ := fun _ : Ω ↦ (1 : ℝ)) stronglyMeasurable_const).mul hu
  have heq : (fun x ω ↦ (Ioc 0 T).indicator (fun x ↦ u x ω) x) =
      fun x ω ↦ (Ioc 0 T).indicator (fun _ ↦ (1 : ℝ)) x * u x ω := by
    funext x ω
    by_cases hx : x ∈ Ioc 0 T <;> simp [hx]
  rw [heq]
  exact h

theorem abs_indicator_Ioc_le (hK : ∀ x ω, |u x ω| ≤ K) (T x : ℝ≥0) (ω : Ω) :
    |(Ioc 0 T).indicator (fun x ↦ u x ω) x| ≤ K := by
  by_cases hx : x ∈ Ioc 0 T
  · simpa [hx] using hK x ω
  · simpa [hx] using (abs_nonneg _).trans (hK x ω)

/-- The drift of the stopped drift: `∫_0^r 1_{(0, T]} u = ∫_0^{r ∧ T} u`. -/
theorem wienerDriftShift_indicator_Ioc (r T : ℝ≥0) (u : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    wienerDriftShift r (fun x ω ↦ (Ioc 0 T).indicator (fun x ↦ u x ω) x) ω =
      wienerDriftShift (min r T) u ω := by
  simp only [wienerDriftShift]
  rw [integral_indicator measurableSet_Ioc, timeMeasure_restrict, min_comm]

/-- **Horizon consistency of the drift integral.** For `T ≤ T'`, the integral on the horizon `T'`
of the drift stopped at `T` is the integral of the drift on the horizon `T`: the case of
`wienerDriftIntegral_eq_indicator`, the cuts `1_{(0, T]}` and `1_{[0, T]}`
differing only at the time `0`, which carries no mass. -/
theorem wienerDriftIntegral_indicator_Ioc_of_memLp (hW : IsFilteredPreBrownianReal ℱ W P)
    {T T' : ℝ≥0} (hT : T ≤ T') (hm : MemLp (Function.uncurry u) 2 (ℱ.predictableMeasure P T)) :
    wienerDriftIntegral hW T' (fun x ω ↦ (Ioc 0 T).indicator (fun x ↦ u x ω) x) =
      wienerDriftIntegral hW T u := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hae : Function.uncurry (fun x ω ↦ (Ioc 0 T).indicator (fun x ↦ u x ω) x)
      =ᵐ[ℱ.predictableMeasure P T'] Function.uncurry
        (fun r ω ↦ {r' : ℝ≥0 | r' ≤ T}.indicator (fun r' ↦ u r' ω) r) := by
    refine ae_iff.2 (measure_mono_null (fun p hp ↦ ?_)
      (ℱ.predictableMeasure_singleton_zero_prod P T' MeasurableSet.univ))
    refine ⟨?_, mem_univ _⟩
    by_contra h0
    have h0' : 0 < p.1 := pos_iff_ne_zero.2 h0
    by_cases h : p.1 ≤ T
    · exact hp (by simp [Function.uncurry, indicator, h0', h])
    · exact hp (by simp [Function.uncurry, indicator, h])
  have hm' : MemLp (Function.uncurry
      (fun r ω ↦ {r' : ℝ≥0 | r' ≤ T}.indicator (fun r' ↦ u r' ω) r)) 2
      (ℱ.predictableMeasure P T') :=
    uncurry_indicator_fst_le u T ▸
      memLp_indicator_fst_le hT hm
  have hmuT := hm'.ae_eq hae.symm
  rw [wienerDriftIntegral_eq_indicator hW hT hm,
    wienerDriftIntegral_of_memLp hW hmuT, wienerDriftIntegral_of_memLp hW hm',
    MemLp.toLp_congr hmuT hm' hae]

/-- The case of a bounded drift of `wienerDriftIntegral_indicator_Ioc_of_memLp`. -/
theorem wienerDriftIntegral_indicator_Ioc (hW : IsFilteredPreBrownianReal ℱ W P)
    (hu : IsStronglyPredictable ℱ u) (hK : ∀ x ω, |u x ω| ≤ K) {T T' : ℝ≥0} (hT : T ≤ T') :
    wienerDriftIntegral hW T' (fun x ω ↦ (Ioc 0 T).indicator (fun x ↦ u x ω) x) =
      wienerDriftIntegral hW T u := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact wienerDriftIntegral_indicator_Ioc_of_memLp hW hT (memLp_uncurry_of_bound hu hK T)

theorem sq_indicator_Ioc (T x : ℝ≥0) (u : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    (Ioc 0 T).indicator (fun x ↦ u x ω) x ^ 2 = (Ioc 0 T).indicator (fun x ↦ u x ω ^ 2) x := by
  by_cases hx : x ∈ Ioc 0 T <;> simp [hx]

/-- The energy of the stopped drift: `∫_0^{T'} (1_{(0, T]} u)² = ∫_0^T u²` for `T ≤ T'`. -/
theorem wienerDriftEnergy_indicator_Ioc {T T' : ℝ≥0} (hT : T ≤ T') (u : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    wienerDriftEnergy T' (fun x ω ↦ (Ioc 0 T).indicator (fun x ↦ u x ω) x) ω =
      wienerDriftEnergy T u ω := by
  simp only [wienerDriftEnergy, sq_indicator_Ioc]
  rw [integral_indicator measurableSet_Ioc, timeMeasure_restrict, min_eq_left hT]

/-- **Horizon consistency of the density.** For `T ≤ T'`, `Z_{T'}` of the drift stopped at `T` is
`Z_T` of the drift. -/
theorem wienerDriftDensity_indicator_Ioc (hW : IsFilteredPreBrownianReal ℱ W P)
    (hu : IsStronglyPredictable ℱ u) (hK : ∀ x ω, |u x ω| ≤ K) {T T' : ℝ≥0} (hT : T ≤ T') :
    wienerDriftDensity hW T' (fun x ω ↦ (Ioc 0 T).indicator (fun x ↦ u x ω) x) =
      wienerDriftDensity hW T u := by
  funext ω
  rw [wienerDriftDensity, wienerDriftDensity, wienerDriftIntegral_indicator_Ioc hW hu hK hT,
    wienerDriftEnergy_indicator_Ioc hT]

/-- **The drift is adapted.** For a strongly predictable `u`, `∫_0^t u` is `ℱ t`-measurable. -/
theorem stronglyAdapted_wienerDriftShift (hu : IsStronglyPredictable ℱ u) :
    StronglyAdapted ℱ fun t ↦ wienerDriftShift t u := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  have hm : StronglyMeasurable[MeasurableSpace.prod inferInstance (ℱ t)]
      (fun p : ℝ≥0 × Ω ↦ u (min p.1 t) p.2) :=
    (hu.isStronglyProgressive t).comp_measurable
      (((measurable_fst.min measurable_const).subtype_mk
        (h := fun _ ↦ min_le_right _ _)).prodMk measurable_snd)
  have hi := hm.integral_prod_left' (μ := timeMeasure t)
  convert hi using 1
  funext ω
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_Ioc_timeMeasure t] with x hx
  rw [min_eq_left hx.2]

end Horizon

/-! ### Girsanov's theorem on the path space -/

section Path

/-- The path `t ↦ W_t - ∫_0^{t ∧ T} u` of `W` minus the drift stopped at the horizon `T`. -/
def wienerDriftPath (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (u : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ≥0 → ℝ :=
  fun t ↦ W t ω - wienerDriftShift (min t T) u ω

theorem measurable_wienerDriftPath (hW : IsFilteredPreBrownianReal ℱ W P)
    (hu : IsStronglyPredictable ℱ u) (T : ℝ≥0) : Measurable (wienerDriftPath W T u) :=
  measurable_pi_iff.2 fun _ ↦
    hW.adapted.measurable.sub (stronglyMeasurable_wienerDriftShift hu _).measurable

/-- **Girsanov's theorem on the whole time axis, for the drift stopped at `T`.** Under
`Q = exp(∫_0^T u dW - ½ ∫_0^T u²) · P`, the process `W - ∫_0^{· ∧ T} u` is a pre-Brownian motion
relative to `ℱ`: its increments after `T` too are Gaussian and independent of the past. On
`[0, T]` this is `hasLaw_sub_withDensity_wienerDriftDensity`; after `T` it is the same
theorem for the stopped drift on a longer horizon, by `wienerDriftDensity_indicator_Ioc`. -/
theorem isFilteredPreBrownianReal_withDensity_wienerDriftDensity
    (hW : IsFilteredPreBrownianReal ℱ W P) (hu : IsStronglyPredictable ℱ u)
    (hK : ∀ x ω, |u x ω| ≤ K) (T : ℝ≥0) :
    IsFilteredPreBrownianReal ℱ (fun t ω ↦ wienerDriftPath W T u ω t)
      (P.withDensity fun ω ↦ ENNReal.ofReal (wienerDriftDensity hW T u ω)) := by
  have huT := isStronglyPredictable_indicator_Ioc_zero hu T
  have hKuT := abs_indicator_Ioc_le hK T
  have hQ : ∀ {T' : ℝ≥0}, T ≤ T' →
      (P.withDensity fun ω ↦ ENNReal.ofReal (wienerDriftDensity hW T'
        (fun x ω ↦ (Ioc 0 T).indicator (fun x ↦ u x ω) x) ω)) =
      P.withDensity fun ω ↦ ENNReal.ofReal (wienerDriftDensity hW T u ω) := fun hT' ↦ by
    rw [wienerDriftDensity_indicator_Ioc hW hu hK hT']
  have hX : ∀ s t : ℝ≥0, (fun ω ↦ wienerDriftPath W T u ω t) -
      (fun ω ↦ wienerDriftPath W T u ω s) =
      fun ω ↦ (W t ω - wienerDriftShift t (fun x ω ↦ (Ioc 0 T).indicator (fun x ↦ u x ω) x) ω) -
        (W s ω - wienerDriftShift s (fun x ω ↦ (Ioc 0 T).indicator (fun x ↦ u x ω) x) ω) :=
    fun s t ↦ funext fun ω ↦ by
      simp only [Pi.sub_apply, wienerDriftPath, wienerDriftShift_indicator_Ioc]
  refine TauCeti.Probability.isFilteredPreBrownianReal_of_hasLaw_sub (fun t ↦ ?_) ?_
    (fun s t hst ↦ ?_) (fun s t hst ↦ ?_)
  · exact (hW.adapted t).sub (((stronglyAdapted_wienerDriftShift hu (min t T)).measurable).mono
      (ℱ.mono (min_le_left _ _)) le_rfl)
  · filter_upwards [(withDensity_absolutelyContinuous P _).ae_le hW.eval_zero_ae_eq_zero]
      with ω hω
    simp [wienerDriftPath, wienerDriftShift, timeMeasure_zero, hω]
  · have h := hasLaw_sub_withDensity_wienerDriftDensity hW huT hKuT hst (le_max_left t T)
    rw [hQ (le_max_right t T)] at h
    rw [hX]
    exact h
  · have h := indep_sub_withDensity_wienerDriftDensity hW huT hKuT hst (le_max_left t T)
    rw [hQ (le_max_right t T)] at h
    rw [hX]
    exact h

/-- **Girsanov's theorem as an equality of laws on the path space.** Under
`Q = exp(∫_0^T u dW - ½ ∫_0^T u²) · P`, the path of `W - ∫_0^{· ∧ T} u` has the law of the path
of `W` under `P`, on `ℝ≥0 → ℝ` with the product σ-algebra. -/
theorem map_wienerDriftPath_withDensity_wienerDriftDensity
    (hW : IsFilteredPreBrownianReal ℱ W P) (hu : IsStronglyPredictable ℱ u)
    (hK : ∀ x ω, |u x ω| ≤ K) (T : ℝ≥0) :
    (P.withDensity fun ω ↦ ENNReal.ofReal (wienerDriftDensity hW T u ω)).map
        (wienerDriftPath W T u) = P.map fun ω t ↦ W t ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have := isProbabilityMeasure_withDensity_wienerDriftDensity hW hu hK T
  have hX := isFilteredPreBrownianReal_withDensity_wienerDriftDensity hW hu hK T
  have h₁ := isProjectiveLimit_map
    (P := P.withDensity fun ω ↦ ENNReal.ofReal (wienerDriftDensity hW T u ω))
    (X := fun t ω ↦ wienerDriftPath W T u ω t) (measurable_wienerDriftPath hW hu T).aemeasurable
  have h₂ := isProjectiveLimit_map (P := P) (X := W)
    (measurable_pi_iff.2 fun _ ↦ hW.adapted.measurable).aemeasurable
  have hfdd : ∀ I : Finset ℝ≥0,
      (P.withDensity fun ω ↦ ENNReal.ofReal (wienerDriftDensity hW T u ω)).map
        (fun ω ↦ I.restrict fun t ↦ wienerDriftPath W T u ω t) =
      P.map fun ω ↦ I.restrict fun t ↦ W t ω := fun I ↦
    (hX.hasLaw I).map_eq.trans (hW.hasLaw I).map_eq.symm
  simp_rw [hfdd] at h₁
  exact h₁.unique h₂

end Path

/-! ### The entropy of a Wiener shift -/

section Shift

/-- **The entropic inequality for a Wiener shift** (Üstünel's inequality, on a finite horizon, for
a bounded drift). The law of `W - ∫_0^{· ∧ T} u` has entropy at most `½ E_P ∫_0^T u²` relative to
the law of `W`: data processing (`klDiv_map_le`) along the path map, which carries the Girsanov
measure to the law of `W` (`map_wienerDriftPath_withDensity_wienerDriftDensity`), and the reverse
entropy `KL(P | Q) = ½ E_P ∫_0^T u²` (`klDiv_withDensity_wienerDriftDensity_right`). -/
theorem klDiv_map_wienerDriftPath_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hu : IsStronglyPredictable ℱ u) (hK : ∀ x ω, |u x ω| ≤ K) (T : ℝ≥0) :
    klDiv (P.map (wienerDriftPath W T u)) (P.map fun ω t ↦ W t ω) ≤
      ENNReal.ofReal ((∫ ω, wienerDriftEnergy T u ω ∂P) / 2) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have := isProbabilityMeasure_withDensity_wienerDriftDensity hW hu hK T
  rw [← map_wienerDriftPath_withDensity_wienerDriftDensity hW hu hK T,
    ← klDiv_withDensity_wienerDriftDensity_right hW hu hK T]
  exact klDiv_map_le _ _ (measurable_wienerDriftPath hW hu T)

/-- The law of the shifted path and the law of `W` are equivalent. -/
theorem map_wienerDriftPath_equivalent (hW : IsFilteredPreBrownianReal ℱ W P)
    (hu : IsStronglyPredictable ℱ u) (hK : ∀ x ω, |u x ω| ≤ K) (T : ℝ≥0) :
    P.map (wienerDriftPath W T u) ≪ P.map (fun ω t ↦ W t ω) ∧
      P.map (fun ω t ↦ W t ω) ≪ P.map (wienerDriftPath W T u) := by
  rw [← map_wienerDriftPath_withDensity_wienerDriftDensity hW hu hK T]
  exact ⟨(absolutelyContinuous_withDensity_wienerDriftDensity hW hu T).map
      (measurable_wienerDriftPath hW hu T),
    (withDensity_absolutelyContinuous _ _).map (measurable_wienerDriftPath hW hu T)⟩

/-- **The equality case is sufficiency.** Equality holds in `klDiv_map_wienerDriftPath_le` if
and only if `½ ∫_0^T u² - ∫_0^T u dW`, the log-likelihood of `P` against the Girsanov measure,
is almost surely a measurable function of the shifted path. -/
theorem klDiv_map_wienerDriftPath_eq_iff (hW : IsFilteredPreBrownianReal ℱ W P)
    (hu : IsStronglyPredictable ℱ u) (hK : ∀ x ω, |u x ω| ≤ K) (T : ℝ≥0) :
    klDiv (P.map (wienerDriftPath W T u)) (P.map fun ω t ↦ W t ω) =
        ENNReal.ofReal ((∫ ω, wienerDriftEnergy T u ω ∂P) / 2) ↔
      ∃ g : (ℝ≥0 → ℝ) → ℝ, Measurable g ∧
        (fun ω ↦ wienerDriftEnergy T u ω / 2 - wienerDriftIntegral hW T u ω) =ᵐ[P]
          g ∘ wienerDriftPath W T u := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have := isProbabilityMeasure_withDensity_wienerDriftDensity hW hu hK T
  have hac := absolutelyContinuous_withDensity_wienerDriftDensity hW hu T
  have hac' : P.withDensity (fun ω ↦ ENNReal.ofReal (wienerDriftDensity hW T u ω)) ≪ P :=
    withDensity_absolutelyContinuous _ _
  have hrn := rnDeriv_withDensity_wienerDriftDensity hW hu hK T
  rw [← map_wienerDriftPath_withDensity_wienerDriftDensity hW hu hK T,
    ← klDiv_withDensity_wienerDriftDensity_right hW hu hK T,
    InformationTheory.klDiv_map_eq_iff_rnDeriv (measurable_wienerDriftPath hW hu T)
      (by rw [klDiv_withDensity_wienerDriftDensity_right hW hu hK T]; exact ENNReal.ofReal_ne_top)]
  constructor
  · rintro ⟨G, hG, hGe⟩
    refine ⟨fun y ↦ log (G y).toReal, hG.ennreal_toReal.log, hac.ae_le ?_⟩
    filter_upwards [hrn, hGe] with ω h₁ h₂
    rw [h₁, Function.comp_apply] at h₂
    rw [Function.comp_apply, ← h₂, ENNReal.toReal_ofReal (exp_pos _).le, log_exp]
  · rintro ⟨g, hg, hge⟩
    refine ⟨fun y ↦ ENNReal.ofReal (exp (g y)), hg.exp.ennreal_ofReal, ?_⟩
    filter_upwards [hrn, hac'.ae_le hge] with ω h₁ h₂
    rw [h₁, Function.comp_apply, ← Function.comp_apply (f := g), ← h₂]

/-- **A left inverse gives equality.** If the input `ω` is a measurable function of the shifted
path, almost surely, then equality holds in `klDiv_map_wienerDriftPath_le`. -/
theorem klDiv_map_wienerDriftPath_eq_of_leftInverse (hW : IsFilteredPreBrownianReal ℱ W P)
    (hu : IsStronglyPredictable ℱ u) (hK : ∀ x ω, |u x ω| ≤ K) (T : ℝ≥0)
    {V : (ℝ≥0 → ℝ) → Ω} (hV : Measurable V) (hVU : ∀ᵐ ω ∂P, V (wienerDriftPath W T u ω) = ω) :
    klDiv (P.map (wienerDriftPath W T u)) (P.map fun ω t ↦ W t ω) =
      ENNReal.ofReal ((∫ ω, wienerDriftEnergy T u ω ∂P) / 2) := by
  refine (klDiv_map_wienerDriftPath_eq_iff hW hu hK T).2
    ⟨(fun ω ↦ wienerDriftEnergy T u ω / 2 - wienerDriftIntegral hW T u ω) ∘ V,
      (((stronglyMeasurable_wienerDriftEnergy hu T).measurable.div_const 2).sub
        (stronglyMeasurable_wienerDriftIntegral hW T u).measurable).comp hV, ?_⟩
  filter_upwards [hVU] with ω hω
  simp only [Function.comp_apply, hω]

end Shift

end ProbabilityTheory
