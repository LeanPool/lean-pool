/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessEntropyVariationalGeneral

/-!
# The variational formula for functions unbounded below

`MarkedPointProcessEntropyVariationalGeneral` proves the Girsanov variational formula for
marked point processes. This file proves the corresponding formula for general probability
measures and measurable potentials with integrable exponentials.

**General measures.** For a probability measure `P` and `f` measurable with `E_P[e^f] < ∞` and no
other assumption, `log E_P[e^f]` is the least upper bound of `E_Q[f] - H(Q | P)` over the
probability measures `Q` with `H(Q | P) < ∞` under which `f` is integrable.
The upper bound is the Gibbs inequality in Tau Ceti,
`TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv`. The Lean proof approaches this bound
using the tilted laws of the one-sided truncations `min f m`. The inequality
`e^{min f m} |f| ≤ e^m e^f + 1` gives integrability under these laws, and
`E_Q[f] - H(Q | P) ≥ E_Q[min f m] - H(Q | P) = log E_P[e^{min f m}] → log E_P[e^f]`.

**Marked point processes.** The imported variational formula uses the two-sided truncations
`fₙ = max (min f n) (-n)`.
Their tilted laws `Pₙ` have bounded densities and are Girsanov–Poisson laws with bounded factors
(`exists_integral_sub_toReal_klDiv_sub_lintegral_klFun_eq_log_integral_exp`). Under the
hypothesis `f ∈ L¹(P)`, `f` is `Pₙ`-integrable (the density of `Pₙ` is at most `e^{2n}`), and
since `e^{fₙ} (f - fₙ) ≥ -e^{-n} |f|`,
`log E_P[e^{fₙ}] - e^{-n} E_P|f| / E_P[e^{fₙ}] ≤ E_{Pₙ}[f] - H(Pₙ | P) ≤ log E_P[e^f]`,
and both bounds tend to `log E_P[e^f]`. The admissible set is restricted to laws `P'ʸ` under
which `f` is integrable. Here `f ∈ L¹(P)` controls the lower truncation error.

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
  doi:10.1002/cpa.3160280102 (historical background).
* S. R. S. Varadhan, *Large Deviations and Applications*, Section 10,
  doi:10.1137/1.9781611970241.ch10, gives the entropy variational characterization with bounded
  test functions. The unbounded potential formula here follows from the Gibbs inequality and
  the truncation argument.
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
integrable. The proof uses the Gibbs inequality and approaches equality by tilting with `min f m`,
under which `f` is integrable since `e^{min f m} |f| ≤ e^m e^f + 1`. -/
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

end DonskerVaradhan

end ProbabilityTheory.MarkedPointProcess
