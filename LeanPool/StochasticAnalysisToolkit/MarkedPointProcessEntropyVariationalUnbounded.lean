/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessEntropyVariationalGeneral

/-!
# The variational formula for functions unbounded below

`MarkedPointProcessEntropyVariationalGeneral` proves the variational formula (Girsanov form,
random initial point) for `f` bounded, and for `f` bounded below with
`E_P[e^f] < ∞`. This file removes the lower bound.

**General measures.** For a probability measure `P` and `f` measurable with `E_P[e^f] < ∞` and no
other assumption, `log E_P[e^f]` is the least upper bound of `E_Q[f] - H(Q | P)` over the
probability measures `Q` with `H(Q | P) < ∞` under which `f` is integrable (Donsker–Varadhan).
The upper bound is the Donsker–Varadhan inequality. The bound is approached by the tilted laws of
the one-sided truncations `min f m`: `e^{min f m} |f| ≤ e^m e^f + 1`, so `f` is integrable under
them, and `E_Q[f] - H(Q | P) ≥ E_Q[min f m] - H(Q | P) = log E_P[e^{min f m}] → log E_P[e^f]`.

**Marked point processes.** The Girsanov–Poisson laws with bounded factors have densities
`(dμ₀'/dμ₀)(ω₀) · Λ(ω)` with `Λ` bounded above and below, so the tilted law of `min f m`, whose
density is not bounded below, is in general not of this form. We use instead the two-sided
truncations `fₙ = max (min f n) (-n)`, which are bounded, so that their tilted laws `Pₙ` are
Girsanov–Poisson laws with bounded factors
(`exists_integral_sub_toReal_klDiv_sub_lintegral_klFun_eq_log_integral_exp`). Under the
hypothesis `f ∈ L¹(P)`, `f` is `Pₙ`-integrable (the density of `Pₙ` is at most `e^{2n}`), and
since `e^{fₙ} (f - fₙ) ≥ -e^{-n} |f|`,
`log E_P[e^{fₙ}] - e^{-n} E_P|f| / E_P[e^{fₙ}] ≤ E_{Pₙ}[f] - H(Pₙ | P) ≤ log E_P[e^f]`,
and both bounds tend to `log E_P[e^f]`. The admissible set is restricted to the laws `P'ʸ` under
which `f` is integrable. Given `E_P[e^f] < ∞`, `f ∈ L¹(P)` means `E_P[f⁻] < ∞`. For a
deterministic initial point (not formalised here) the hypothesis cannot be dropped: every `P'ʸ`
then has a density bounded above and below with respect to `P`, so if `E_P[f⁻] = ∞` no `P'ʸ`
integrates `f` and the admissible set is empty.

## Main results

* `InformationTheory.isLUB_integral_sub_toReal_klDiv`: **Donsker–Varadhan formula for `f`
  unbounded below**,
  `log E_P[e^f] = sup {E_Q[f] - H(Q | P) : H(Q | P) < ∞, f ∈ L¹(Q)}`, assuming only
  `E_P[e^f] < ∞`.
* `integrable_and_tendsto_integral_sub_toReal_klDiv_tilted_max_min`: for `f ∈ L¹(P)` with
  `E_P[e^f] < ∞`, the tilted laws of `max (min f n) (-n)` integrate `f` and
  `E_{Pₙ}[f] - H(Pₙ | P) → log E_P[e^f]`.
* `isLUB_integral_sub_toReal_klDiv_sub_lintegral_klFun_of_integrable`: **the variational
  formula for `f ∈ L¹(P)` with `E_P[e^f] < ∞`**, as a supremum over initial laws `μ₀'` and
  bounded predictable factors `y` such that `f` is `P'ʸ`-integrable.

## References

* M. D. Donsker and S. R. S. Varadhan, *Asymptotic evaluation of certain Markov process
  expectations for large time, I*, Comm. Pure Appl. Math. 28 (1975), 1–47,
  doi:10.1002/cpa.3160280102.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.MarkedPointProcess

/-! ### The Donsker–Varadhan formula for functions unbounded below -/

section DonskerVaradhan

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `|e^{min a m} a| ≤ e^m e^a + 1` for `m ≥ 0`. -/
private theorem abs_exp_min_mul_le (a : ℝ) {m : ℝ} (hm : 0 ≤ m) :
    |Real.exp (min a m) * a| ≤ Real.exp m * Real.exp a + 1 := by
  have hpos := Real.exp_pos (min a m)
  rcases lt_or_ge a 0 with ha | ha
  · rw [min_eq_left (by linarith), abs_of_neg (mul_neg_of_pos_of_neg (Real.exp_pos a) ha)]
    have h1 := Real.add_one_le_exp (-a)
    have h2 : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos a, Real.exp_pos m]
  · rw [abs_of_nonneg (mul_nonneg hpos.le ha)]
    have h1 := Real.add_one_le_exp a
    have h2 : Real.exp (min a m) ≤ Real.exp m := Real.exp_le_exp.2 (min_le_right _ _)
    nlinarith [Real.exp_pos a, Real.exp_pos m]

/-- `|e^{min a m} min a m| ≤ e^m e^a + 1` for `m ≥ 0`. -/
private theorem abs_exp_min_mul_min_le (a : ℝ) {m : ℝ} (hm : 0 ≤ m) :
    |Real.exp (min a m) * min a m| ≤ Real.exp m * Real.exp a + 1 := by
  have h := abs_exp_min_mul_le (min a m) hm
  rw [min_eq_left (min_le_right a m)] at h
  have : Real.exp (min a m) ≤ Real.exp a := Real.exp_le_exp.2 (min_le_left _ _)
  nlinarith [Real.exp_pos m]

/-- **Donsker–Varadhan formula for a function unbounded below.** Let `P` be a probability measure
and `f` measurable with `E_P[e^f] < ∞`. Then `log E_P[e^f]` is the least upper bound of
`E_Q[f] - H(Q | P)` over the probability measures `Q` with `H(Q | P) < ∞` under which `f` is
integrable. It is approached by the tilted laws of the truncations `min f m`, under which `f` is
integrable since `e^{min f m} |f| ≤ e^m e^f + 1`. -/
theorem _root_.InformationTheory.isLUB_integral_sub_toReal_klDiv {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f)
    (hexp : Integrable (fun ω => Real.exp (f ω)) P) :
    IsLUB {v : ℝ | ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧
      InformationTheory.klDiv Q P ≠ ⊤ ∧ Integrable f Q ∧
        v = ∫ ω, f ω ∂Q - (InformationTheory.klDiv Q P).toReal}
      (Real.log (∫ ω, Real.exp (f ω) ∂P)) := by
  refine ⟨?_, fun b hb => ?_⟩
  · rintro v ⟨Q, hQ, hQP, hfQ, rfl⟩
    have h1 := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hfQ hexp
    have h2 := (ENNReal.ofReal_le_iff_le_toReal hQP).1 h1
    linarith
  set h : ℕ → Ω → ℝ := fun m ω => min (f ω) m with hhdef
  have hmeas : ∀ m, Measurable (h m) := fun m => hf.min measurable_const
  have hexpm : ∀ m, Integrable (fun ω => Real.exp (h m ω)) P := fun m =>
    hexp.mono' (hmeas m).exp.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (min_le_left _ _))
  have hdom : ∀ m : ℕ, Integrable (fun ω => Real.exp m * Real.exp (f ω) + 1) P := fun m =>
    (hexp.const_mul _).add (integrable_const 1)
  have hmul : ∀ m : ℕ, Integrable (fun ω => Real.exp (h m ω) * f ω) P := fun m =>
    (hdom m).mono' ((hmeas m).exp.mul hf).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact abs_exp_min_mul_le (f ω) (Nat.cast_nonneg m))
  have hmul2 : ∀ m : ℕ, Integrable (fun ω => Real.exp (h m ω) * h m ω) P := fun m =>
    (hdom m).mono' ((hmeas m).exp.mul (hmeas m)).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact abs_exp_min_mul_min_le (f ω) (Nat.cast_nonneg m))
  have hn : ∀ m : ℕ, Real.log (∫ ω, Real.exp (h m ω) ∂P) ≤ b := by
    intro m
    have hT := isProbabilityMeasure_tilted (hexpm m)
    have hfT : Integrable f (P.tilted (h m)) := (integrable_tilted_iff (hexpm m) f).2 (hmul m)
    have hhT : Integrable (h m) (P.tilted (h m)) :=
      (integrable_tilted_iff (hexpm m) (h m)).2 (hmul2 m)
    have hfin : InformationTheory.klDiv (P.tilted (h m)) P ≠ ⊤ := by
      refine InformationTheory.klDiv_ne_top (tilted_absolutelyContinuous P (h m)) ?_
      unfold llr
      rw [integrable_congr ((tilted_absolutelyContinuous P (h m)).ae_eq
        (log_rnDeriv_tilted_left_self (hexpm m)))]
      exact hhT.sub (integrable_const _)
    have hDV := InformationTheory.integral_sub_toReal_klDiv_tilted (hexpm m) (hmul2 m)
    have hv := hb ⟨_, hT, hfin, hfT, rfl⟩
    have hmono := integral_mono hhT hfT fun ω => min_le_left _ _
    linarith
  have hlim : Tendsto (fun m : ℕ => Real.log (∫ ω, Real.exp (h m ω) ∂P)) atTop
      (𝓝 (Real.log (∫ ω, Real.exp (f ω) ∂P))) := by
    refine (Real.continuousAt_log (integral_exp_pos hexp).ne').tendsto.comp
      (tendsto_integral_of_dominated_convergence (fun ω => Real.exp (f ω))
        (fun m => (hmeas m).exp.aestronglyMeasurable) hexp
        (fun m => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_))
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (min_le_left _ _)
    · exact tendsto_atTop_of_eventually_const (i₀ := ⌈f ω⌉₊) fun m hm => by
        simp only [hhdef]
        rw [min_eq_left ((Nat.le_ceil _).trans (Nat.cast_le.2 hm))]
  exact le_of_tendsto' hlim hn

/-- `e^{g} (a - g) ≥ -e^{-n} |a|` for the two-sided truncation `g = max (min a n) (-n)`, `n ≥ 0`. -/
private theorem neg_exp_neg_mul_abs_le (a : ℝ) {n : ℝ} (hn : 0 ≤ n) :
    -(Real.exp (-n) * |a|) ≤ Real.exp (max (min a n) (-n)) * (a - max (min a n) (-n)) := by
  rcases lt_or_ge a (-n) with h | h
  · rw [min_eq_left (by linarith), max_eq_right (by linarith), abs_of_neg (by linarith)]
    nlinarith [Real.exp_pos (-n)]
  · have hg : max (min a n) (-n) ≤ a := max_le (min_le_left _ _) h
    nlinarith [Real.exp_pos (max (min a n) (-n)), Real.exp_pos (-n), abs_nonneg a]

/-- **Approximation of the Donsker–Varadhan value by bounded tilts.** Let `P` be a probability
measure and `f` measurable and `P`-integrable with `E_P[e^f] < ∞`, and `fₙ = max (min f n) (-n)`.
Then `f` is integrable under the tilted law `Pₙ = e^{fₙ} P / E_P[e^{fₙ}]`, whose density is bounded
above and below, and `E_{Pₙ}[f] - H(Pₙ | P) → log E_P[e^f]`. Indeed
`log E_P[e^{fₙ}] - e^{-n} E_P|f| / E_P[e^{fₙ}] ≤ E_{Pₙ}[f] - H(Pₙ | P) ≤ log E_P[e^f]`. -/
theorem integrable_and_tendsto_integral_sub_toReal_klDiv_tilted_max_min {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f) (hfi : Integrable f P)
    (hexp : Integrable (fun ω => Real.exp (f ω)) P) :
    (∀ n : ℕ, Integrable f (P.tilted fun ω => max (min (f ω) n) (-n))) ∧
      Tendsto (fun n : ℕ => ∫ ω, f ω ∂(P.tilted fun ω => max (min (f ω) n) (-n)) -
          (InformationTheory.klDiv (P.tilted fun ω => max (min (f ω) n) (-n)) P).toReal) atTop
        (𝓝 (Real.log (∫ ω, Real.exp (f ω) ∂P))) := by
  set g : ℕ → Ω → ℝ := fun n ω => max (min (f ω) n) (-n) with hgdef
  have hmeas : ∀ n, Measurable (g n) := fun n => (hf.min measurable_const).max measurable_const
  have hgB : ∀ n ω, |g n ω| ≤ n := fun n ω => abs_le.2
    ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])⟩
  have hexpg : ∀ n, Integrable (fun ω => Real.exp (g n ω)) P := fun n =>
    integrable_of_abs_le (hmeas n).exp.aestronglyMeasurable fun ω => by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 ((le_abs_self _).trans (hgB n ω))
  have hmulg : ∀ n, Integrable (fun ω => Real.exp (g n ω) * g n ω) P := fun n =>
    integrable_of_abs_le ((hmeas n).exp.mul (hmeas n)).aestronglyMeasurable
      (D := Real.exp n * n) fun ω => by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (Real.exp_le_exp.2 ((le_abs_self _).trans (hgB n ω))) (hgB n ω)
          (abs_nonneg _) (Real.exp_pos _).le
  have hfT : ∀ n, Integrable f (P.tilted (g n)) := fun n =>
    (integrable_tilted_iff (hexpg n) f).2 ((hfi.abs.const_mul (Real.exp n)).mono'
      ((hmeas n).exp.mul hf).aestronglyMeasurable (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ((le_abs_self _).trans (hgB n ω)))
          (abs_nonneg _)))
  refine ⟨hfT, ?_⟩
  set Z : ℕ → ℝ := fun n => ∫ ω, Real.exp (g n ω) ∂P with hZdef
  have hZpos : ∀ n, 0 < Z n := fun n => integral_exp_pos (hexpg n)
  set A := ∫ ω, |f ω| ∂P
  have hbounds : ∀ n : ℕ, Real.log (Z n) - Real.exp (-n) * A / Z n ≤
      ∫ ω, f ω ∂(P.tilted (g n)) - (InformationTheory.klDiv (P.tilted (g n)) P).toReal ∧
      ∫ ω, f ω ∂(P.tilted (g n)) - (InformationTheory.klDiv (P.tilted (g n)) P).toReal ≤
        Real.log (∫ ω, Real.exp (f ω) ∂P) := by
    intro n
    have hT := isProbabilityMeasure_tilted (hexpg n)
    have hgT : Integrable (g n) (P.tilted (g n)) :=
      integrable_of_abs_le (hmeas n).aestronglyMeasurable (hgB n)
    have hfin : InformationTheory.klDiv (P.tilted (g n)) P ≠ ⊤ := by
      refine InformationTheory.klDiv_ne_top (tilted_absolutelyContinuous P (g n)) ?_
      unfold llr
      rw [integrable_congr ((tilted_absolutelyContinuous P (g n)).ae_eq
        (log_rnDeriv_tilted_left_self (hexpg n)))]
      exact hgT.sub (integrable_const _)
    have hDV := InformationTheory.integral_sub_toReal_klDiv_tilted (hexpg n) (hmulg n)
    refine ⟨?_, ?_⟩
    · have hdiff : ∫ ω, f ω ∂(P.tilted (g n)) - ∫ ω, g n ω ∂(P.tilted (g n)) =
          ∫ ω, (Real.exp (g n ω) / Z n) • (f ω - g n ω) ∂P := by
        rw [← integral_sub (hfT n) hgT, integral_tilted]
      have hint : Integrable (fun ω => (Real.exp (g n ω) / Z n) • (f ω - g n ω)) P :=
        (((integrable_tilted_iff (hexpg n) _).1 ((hfT n).sub hgT)).div_const (Z n)).congr
          (ae_of_all _ fun ω => by simp only [smul_eq_mul, Pi.sub_apply]; ring)
      have hlow : ∫ ω, -(Real.exp (-n) * |f ω|) / Z n ∂P ≤
          ∫ ω, (Real.exp (g n ω) / Z n) • (f ω - g n ω) ∂P := by
        refine integral_mono ((hfi.abs.const_mul _).neg.div_const _) hint fun ω => ?_
        simp only [smul_eq_mul]
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (neg_exp_neg_mul_abs_le (f ω) (Nat.cast_nonneg n))
          (hZpos n).le
      rw [integral_div, integral_neg, integral_const_mul] at hlow
      have : -(Real.exp (-n) * A) / Z n = -(Real.exp (-n) * A / Z n) := neg_div _ _
      linarith
    · have h1 := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (hfT n) hexp
      have h2 := (ENNReal.ofReal_le_iff_le_toReal hfin).1 h1
      linarith
  have hZlim : Tendsto Z atTop (𝓝 (∫ ω, Real.exp (f ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => Real.exp (f ω) + 1)
      (fun n => (hmeas n).exp.aestronglyMeasurable) (hexp.add (integrable_const 1))
      (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      change Real.exp (max (min (f ω) n) (-n)) ≤ _
      rcases le_total (min (f ω) n) (-n) with h | h
      · rw [max_eq_right h]
        have : Real.exp (-(n : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.2 (neg_nonpos.2 (Nat.cast_nonneg n))
        linarith [Real.exp_pos (f ω)]
      · rw [max_eq_left h]
        linarith [Real.exp_le_exp.2 (min_le_left (f ω) n)]
    · refine tendsto_atTop_of_eventually_const (i₀ := ⌈|f ω|⌉₊) fun n hn => ?_
      have hn' : |f ω| ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.2 hn)
      simp only [hgdef]
      rw [min_eq_left ((le_abs_self _).trans hn'),
        max_eq_left (neg_le.1 ((neg_le_abs _).trans hn'))]
  have hexp0 : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hZ0 := (integral_exp_pos hexp).ne'
  have hlow : Tendsto (fun n : ℕ => Real.log (Z n) - Real.exp (-n) * A / Z n) atTop
      (𝓝 (Real.log (∫ ω, Real.exp (f ω) ∂P))) := by
    have := ((Real.continuousAt_log hZ0).tendsto.comp hZlim).sub
      ((hexp0.mul_const A).div hZlim hZ0)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun n => (hbounds n).1) fun n => (hbounds n).2

end DonskerVaradhan

/-! ### The variational formula for functions unbounded below -/

section Poisson

variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [StandardBorelSpace E]
  [Nonempty E] {ν : Measure E} [IsFiniteMeasure ν]

/-- **The variational formula for `f` unbounded below.** Let `P` be the Poisson process with
finite mark intensity `ν` and initial law `μ₀`, and `f` measurable and `P`-integrable with
`E_P[e^f] < ∞`. Then `log E_P[e^f]` is the least upper bound of
`E_{P'ʸ}[f] - H(μ₀' | μ₀) - E'ʸ[∫_{(T₀, ∞] × E} (φ log φ - φ + 1) ds ν(dz)]`,
`φ = mppPredFactor y`, over the initial laws `μ₀'` with `H(μ₀' | μ₀) < ∞` and the measurable
predictable factors `ε ≤ y ≤ C` (`0 < ε`, `C < ∞`) of finite entropy under whose
Girsanov–Poisson law `P'ʸ` the function `f` is integrable. The supremum is approached by the
optimal laws of the two-sided truncations `max (min f n) (-n)`. -/
theorem isLUB_integral_sub_toReal_klDiv_sub_lintegral_klFun_of_integrable (z₀ : E)
    (μ₀ : Measure (ℝ≥0∞ × E)) [IsProbabilityMeasure μ₀] {f : (ℕ → ℝ≥0∞ × E) → ℝ}
    (hf : Measurable f) (hfi : Integrable f (mppLaw (poissonMPPKernel ν z₀) μ₀))
    (hexp : Integrable (fun ω => Real.exp (f ω)) (mppLaw (poissonMPPKernel ν z₀) μ₀)) :
    IsLUB {v : ℝ | ∃ (μ₀' : Measure (ℝ≥0∞ × E)) (_ : IsProbabilityMeasure μ₀')
      (y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞) (hy : ∀ n, Measurable (y n))
      (ε C : ℝ≥0) (hε : ε ≠ 0) (hyε : ∀ n p, (ε : ℝ≥0∞) ≤ y n p) (hyC : ∀ n p, y n p ≤ C),
      letI := fun n => isMarkovKernel_girsanovKernel (poissonMPPKernel ν z₀ n) (hy n)
        fun x => girsanovAdmissible_poissonNextKernel z₀ (ENNReal.coe_ne_zero.2 hε)
          ENNReal.coe_ne_top (fun q => hyε n (x, q)) (fun q => hyC n (x, q)) (x (Fin.last n)).1
      InformationTheory.klDiv μ₀' μ₀ ≠ ⊤ ∧
        (∫⁻ ω, (∫⁻ p in Ioi (seqTime 0 ω) ×ˢ univ,
            ENNReal.ofReal (InformationTheory.klFun (mppPredFactor y ω p).toReal)
              ∂(ennvolume.prod ν))
          ∂mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀') ≠ ⊤ ∧
        Integrable f (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀') ∧
        v = ∫ ω, f ω ∂mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀' -
          (InformationTheory.klDiv μ₀' μ₀).toReal -
          (∫⁻ ω, (∫⁻ p in Ioi (seqTime 0 ω) ×ˢ univ,
            ENNReal.ofReal (InformationTheory.klFun (mppPredFactor y ω p).toReal)
              ∂(ennvolume.prod ν))
          ∂mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀').toReal}
      (Real.log (∫ ω, Real.exp (f ω) ∂mppLaw (poissonMPPKernel ν z₀) μ₀)) := by
  set P := mppLaw (poissonMPPKernel ν z₀) μ₀ with hPdef
  refine ⟨?_, fun b hb => ?_⟩
  · rintro v ⟨μ₀', hμ₀', y, hy, ε, C, hε, hyε, hyC, h0, hH, hfint, rfl⟩
    have hadm : ∀ n x, GirsanovAdmissible (poissonMPPKernel ν z₀ n x) (fun q => y n (x, q)) z₀ :=
      fun n x => girsanovAdmissible_poissonNextKernel z₀ (ENNReal.coe_ne_zero.2 hε)
        ENNReal.coe_ne_top (fun q => hyε n (x, q)) (fun q => hyC n (x, q)) (x (Fin.last n)).1
    have _ := fun n => isMarkovKernel_girsanovKernel (poissonMPPKernel ν z₀ n) (hy n) (hadm n)
    have hkl := klDiv_mppLaw_girsanovKernel_poissonMPPKernel_eq_add (ν := ν) z₀ hy hε hyε hyC μ₀
      μ₀'
    have h1 := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hfint hexp
    rw [hkl] at h1
    have h2 := (ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.2 ⟨h0, hH⟩)).1 h1
    rw [ENNReal.toReal_add h0 hH] at h2
    change _ ≤ Real.log (∫ ω, Real.exp (f ω) ∂P)
    linarith
  obtain ⟨hfT, hlim⟩ := integrable_and_tendsto_integral_sub_toReal_klDiv_tilted_max_min hf hfi hexp
  refine le_of_tendsto' hlim fun n => ?_
  have hgB : ∀ ω, |max (min (f ω) n) (-n)| ≤ n := fun ω => abs_le.2
    ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])⟩
  obtain ⟨μ₀', hμ₀', y, hy, ε, C, hε, hyε, hyC, hQ, h0, hH, -⟩ :=
    exists_integral_sub_toReal_klDiv_sub_lintegral_klFun_eq_log_integral_exp (ν := ν) z₀ μ₀
      ((hf.min measurable_const).max measurable_const) hgB
  have hadm : ∀ n x, GirsanovAdmissible (poissonMPPKernel ν z₀ n x) (fun q => y n (x, q)) z₀ :=
    fun n x => girsanovAdmissible_poissonNextKernel z₀ (ENNReal.coe_ne_zero.2 hε)
      ENNReal.coe_ne_top (fun q => hyε n (x, q)) (fun q => hyC n (x, q)) (x (Fin.last n)).1
  have _ := fun n => isMarkovKernel_girsanovKernel (poissonMPPKernel ν z₀ n) (hy n) (hadm n)
  have hkl := klDiv_mppLaw_girsanovKernel_poissonMPPKernel_eq_add (ν := ν) z₀ hy hε hyε hyC μ₀
    μ₀'
  have hv := hb ⟨μ₀', hμ₀', y, hy, ε, C, hε, hyε, hyC, h0, hH, by rw [hQ]; exact hfT n, rfl⟩
  rw [← hQ, hkl, ENNReal.toReal_add h0 hH]
  linarith

end Poisson

end ProbabilityTheory.MarkedPointProcess
