/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessEntropyVariational
public import LeanPool.StochasticAnalysisToolkit.KLDivergenceInvertible
public import Mathlib.InformationTheory.KullbackLeibler.ChainRule

/-!
# The variational formula with a random initial point, unbounded functions and densities

Let `P = mppLaw (poissonMPPKernel ν z₀) μ₀` be the Poisson process with finite mark intensity `ν`
and initial law `μ₀` on the canonical space `ℕ → [0, ∞] × E`, and `P'ʸ` the law with initial law
`μ₀'` and compensator `φ(t, z) dt ν(dz)`, `φ = mppPredFactor y`, for a random predictable factor
`y`. `MarkedPointProcessEntropyVariational` proves the variational formula in its
Girsanov form for bounded `f` and a deterministic initial point, and identifies the laws with a
density bounded above and below as Girsanov transforms. This file extends both.

**Random initial point.** The relative entropy of marked point process laws satisfies the chain
rule `H(mppLaw G' μ' | mppLaw G μ) = H(μ' | μ) + H(mppLaw G' μ' | mppLaw G μ')`: the map
`ω ↦ (ω₀, ω)` sends `mppLaw G μ` to `μ ⊗ Kᴳ`, `Kᴳ(x)` the law started at `x`, and is injective,
and the chain rule for composition products applies. Hence, for bounded `f`,

`log E_P[e^f] = max_{μ₀', y} (E_{P'ʸ}[f] - H(μ₀' | μ₀) - E'ʸ[∫_{(T₀, ∞] × E} (φ log φ - φ + 1)])`,

the maximum being attained at the tilted law, whose initial law is the law `μ₀'` of `(T₀, Z₀)`
under `e^f P / E_P[e^f]`, and which is comparable to `mppLaw (poissonMPPKernel ν z₀) μ₀'`.

**Unbounded `f`.** If `f ∈ L¹(P)` and `E_P[e^f] < ∞`, the tilted laws of the two-sided
truncations `max (min f n) (-n)` approach the supremum `log E_P[e^f]` and integrate `f`. If
`f` is bounded below, the finite-entropy condition already implies integrability under each
admissible law, including `P` itself, so the same approximation proves the formula.

**Unbounded densities.** For `Q` with `H(Q | P) < ∞` and `L = dQ/dP`, the tilted laws of the
truncations `log (max (min L (k + 1)) (k + 1)⁻¹)` have densities bounded above and below, so they
are Girsanov laws with bounded factors, and they converge to `Q` in total variation and in
entropy, by dominated convergence (`|Lₖ log Lₖ| ≤ |L log L| + 1`).

## Main results

* `integrable_and_integral_sub_toReal_klDiv_le_log_integral_exp`: for `f` bounded below with
  `E_P[e^f] < ∞` and `H(Q | P) < ∞`, `f` is `Q`-integrable and
  `E_Q[f] - H(Q | P) ≤ log E_P[e^f]`.
* `tendsto_klDiv_tilted_log_max_min`: the tilted laws of the truncated log-densities converge to
  `Q` in entropy and in total variation.
* `map_prodMk_apply_zero_mppLaw`, `mppLaw_le_smul_mppLaw`: the law of `(ω₀, ω)` is a composition
  product, and `mppLaw G` is monotone in the initial law.
* `klDiv_mppLaw_eq_add`: **chain rule** `H(mppLaw G' μ' | mppLaw G μ) = H(μ' | μ) +
  H(mppLaw G' μ' | mppLaw G μ')`.
* `klDiv_mppLaw_girsanovKernel_poissonMPPKernel_eq_add`:
  `H(P'ʸ | P) = H(μ₀' | μ₀) + E'ʸ[∫ (φ log φ - φ + 1)]`.
* `isGreatest_integral_sub_toReal_klDiv_sub_lintegral_klFun`: **the variational formula for a
  random initial point**, bounded `f`, maximum over `(μ₀', y)`.
* `isLUB_integral_sub_toReal_klDiv_sub_lintegral_klFun_of_integrable`: **the variational
  formula for `f ∈ L¹(P)` with `E_P[e^f] < ∞`**, as a supremum over Girsanov laws that
  integrate `f`.
* `isLUB_integral_sub_toReal_klDiv_sub_lintegral_klFun`: the bounded-below specialization.
* `exists_tendsto_mppLaw_dirac_girsanovKernel_of_klDiv_ne_top`: **approximation of unbounded
  densities**: for `H(Q | P) < ∞` and a deterministic initial point, Girsanov laws `Pʸᵏ` with
  bounded factors converge to `Q` in total variation, with `H(Pʸᵏ | P) → H(Q | P)`.
* `exists_tendsto_mppLaw_girsanovKernel_of_klDiv_ne_top`: the same for a random initial point,
  with a change of initial law.

The form of the formula with changes of points `Γ_φ` is false for finite `ν`.

## References

* J. Jacod, *Multivariate point processes: predictable projection, Radon–Nikodym derivatives,
  representation of martingales*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 31 (1975),
  235–253, doi:10.1007/BF00536010.
* M. D. Donsker and S. R. S. Varadhan, *Asymptotic evaluation of certain Markov process
  expectations for large time, I*, Comm. Pure Appl. Math. 28 (1975), 1–47,
  doi:10.1002/cpa.3160280102.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.MarkedPointProcess

/-! ### The Donsker–Varadhan bound for functions bounded below -/

section DonskerVaradhan

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A truncation `min a c` of a number `a ≥ -B` at a level `c ≥ 0` is bounded by `max B c`. -/
private theorem abs_min_le_max {a B c : ℝ} (hc : 0 ≤ c) (ha : -B ≤ a) :
    |min a c| ≤ max B c := by
  refine abs_le.2 ⟨?_, (min_le_right _ _).trans (le_max_right _ _)⟩
  rcases le_total a c with h | h
  · rw [min_eq_left h]; linarith [le_max_left B c]
  · rw [min_eq_right h]; linarith [le_max_right B c]

/-- **Donsker–Varadhan bound for a function bounded below.** If `f` is measurable and bounded
below, `E_P[e^f] < ∞` and `H(Q | P) < ∞`, then `f` is `Q`-integrable and
`E_Q[f] - H(Q | P) ≤ log E_P[e^f]`. -/
theorem integrable_and_integral_sub_toReal_klDiv_le_log_integral_exp {Q P : Measure Ω}
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f) {B : ℝ}
    (hfB : ∀ ω, -B ≤ f ω) (hexp : Integrable (fun ω => Real.exp (f ω)) P)
    (hQP : InformationTheory.klDiv Q P ≠ ⊤) :
    Integrable f Q ∧
      ∫ ω, f ω ∂Q - (InformationTheory.klDiv Q P).toReal ≤
        Real.log (∫ ω, Real.exp (f ω) ∂P) := by
  obtain ⟨B, hB0, hfB⟩ : ∃ B' : ℝ, 0 ≤ B' ∧ ∀ ω, -B' ≤ f ω :=
    ⟨max B 0, le_max_right _ _, fun ω => (neg_le_neg (le_max_left _ _)).trans (hfB ω)⟩
  set K := (InformationTheory.klDiv Q P).toReal
  set L := Real.log (∫ ω, Real.exp (f ω) ∂P)
  have hmeas : ∀ n : ℕ, Measurable fun ω => min (f ω) n := fun n => hf.min measurable_const
  have habs : ∀ (n : ℕ) ω, |min (f ω) n| ≤ max B n := fun n ω =>
    abs_min_le_max (Nat.cast_nonneg n) (hfB ω)
  have hexpn : ∀ n : ℕ, Integrable (fun ω => Real.exp (min (f ω) n)) P := fun n =>
    integrable_of_abs_le (Real.continuous_exp.measurable.comp (hmeas n)).aestronglyMeasurable
      fun ω => by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.2 ((le_abs_self _).trans (habs n ω))
  have hbound : ∀ n : ℕ, ∫ ω, min (f ω) n ∂Q ≤ K + L := fun n => by
    have h1 := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (μ := Q) (ν := P)
      (integrable_of_abs_le (hmeas n).aestronglyMeasurable (habs n)) (hexpn n)
    have h2 := (ENNReal.ofReal_le_iff_le_toReal hQP).1 h1
    have h3 : Real.log (∫ ω, Real.exp (min (f ω) n) ∂P) ≤ L :=
      Real.log_le_log (integral_exp_pos (hexpn n)) (integral_mono (hexpn n) hexp fun ω =>
        Real.exp_le_exp.2 (min_le_left _ _))
    linarith
  have hlin : ∫⁻ ω, ENNReal.ofReal (f ω + B) ∂Q ≤ ENNReal.ofReal (K + L + B) := by
    refine le_of_tendsto' (lintegral_tendsto_of_tendsto_of_monotone
      (f := fun (n : ℕ) ω => ENNReal.ofReal (min (f ω) n + B))
      (fun n => (ENNReal.measurable_ofReal.comp ((hmeas n).add_const B)).aemeasurable)
      (ae_of_all _ fun ω m n hmn => ENNReal.ofReal_le_ofReal (by
        gcongr))
      (ae_of_all _ fun ω => tendsto_atTop_of_eventually_const (i₀ := ⌈f ω⌉₊) fun n hn => by
        rw [min_eq_left ((Nat.le_ceil _).trans (Nat.cast_le.2 hn))])) fun n => ?_
    have hn : Integrable (fun ω => min (f ω) n + B) Q :=
      (integrable_of_abs_le (hmeas n).aestronglyMeasurable (habs n)).add (integrable_const B)
    rw [← ofReal_integral_eq_lintegral_ofReal hn (ae_of_all _ fun ω => by
      have := hfB ω
      have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rcases le_total (f ω) n with h | h
      · simp only [Pi.zero_apply, min_eq_left h]; linarith
      · simp only [Pi.zero_apply, min_eq_right h]; linarith)]
    rw [integral_add (integrable_of_abs_le (hmeas n).aestronglyMeasurable (habs n))
      (integrable_const B), integral_const, probReal_univ, one_smul]
    exact ENNReal.ofReal_le_ofReal (by linarith [hbound n])
  have hint : Integrable (fun ω => f ω + B) Q :=
    ⟨(hf.add_const B).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => by
      have := hfB ω
      simp only [Pi.zero_apply]; linarith)).2 (hlin.trans_lt ENNReal.ofReal_lt_top)⟩
  have hfQ : Integrable f Q :=
    (hint.sub (integrable_const B)).congr (ae_of_all _ fun ω => by simp)
  refine ⟨hfQ, ?_⟩
  have h1 := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (μ := Q) (ν := P) hfQ hexp
  have h2 := (ENNReal.ofReal_le_iff_le_toReal hQP).1 h1
  linarith

/-- The truncated log-density `log (max (min x (n + 1)) (n + 1)⁻¹)` is bounded by `log (n + 1)`. -/
theorem abs_log_max_min_le (x : ℝ) (n : ℕ) :
    |Real.log (max (min x (n + 1)) ((n : ℝ) + 1)⁻¹)| ≤ Real.log (n + 1) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hpos : 0 < max (min x (n + 1)) ((n : ℝ) + 1)⁻¹ := lt_max_of_lt_right (inv_pos.2 hn)
  have hle : max (min x (n + 1)) ((n : ℝ) + 1)⁻¹ ≤ n + 1 :=
    max_le (min_le_right _ _) ((inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ)
      ≤ n)])).trans (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
  have h1 := Real.log_le_log (inv_pos.2 hn) (le_max_right (min x (n + 1)) ((n : ℝ) + 1)⁻¹)
  rw [Real.log_inv] at h1
  exact abs_le.2 ⟨h1, Real.log_le_log hpos hle⟩

/-- **Approximation of a density by bounded densities.** Let `Q ≪ P` be probability measures
with `H(Q | P) < ∞` and `L = dQ/dP`. The tilted laws `Qₙ = Lₙ P / E_P[Lₙ]` of the truncations
`Lₙ = max (min L (n + 1)) (n + 1)⁻¹`, whose densities are bounded above and below, satisfy
`H(Qₙ | P) → H(Q | P)` and `E_P|dQₙ/dP - dQ/dP| → 0` (convergence in total variation). -/
theorem tendsto_klDiv_tilted_log_max_min {Q P : Measure Ω} [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P] (hKL : InformationTheory.klDiv Q P ≠ ⊤) :
    Tendsto (fun n : ℕ => InformationTheory.klDiv (P.tilted fun ω =>
        Real.log (max (min (Q.rnDeriv P ω).toReal (n + 1)) ((n : ℝ) + 1)⁻¹)) P) atTop
      (𝓝 (InformationTheory.klDiv Q P)) ∧
    Tendsto (fun n : ℕ => ∫ ω, |((P.tilted fun ω =>
        Real.log (max (min (Q.rnDeriv P ω).toReal (n + 1)) ((n : ℝ) + 1)⁻¹)).rnDeriv P ω).toReal -
          (Q.rnDeriv P ω).toReal| ∂P) atTop (𝓝 0) := by
  obtain ⟨hQP, hllr⟩ := InformationTheory.klDiv_ne_top_iff.1 hKL
  set L : Ω → ℝ := fun ω => (Q.rnDeriv P ω).toReal with hLdef
  set c : ℕ → Ω → ℝ := fun n ω => max (min (L ω) (n + 1)) ((n : ℝ) + 1)⁻¹ with hcdef
  set f : ℕ → Ω → ℝ := fun n ω => Real.log (c n ω) with hfdef
  have hn1 : ∀ n : ℕ, (1 : ℝ) ≤ n + 1 := fun n => by
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hcpos : ∀ n ω, 0 < c n ω := fun n ω => lt_max_of_lt_right (inv_pos.2 (by positivity))
  have hexpf : ∀ n ω, Real.exp (f n ω) = c n ω := fun n ω => Real.exp_log (hcpos n ω)
  have hLnn : ∀ ω, 0 ≤ L ω := fun ω => ENNReal.toReal_nonneg
  have hLmeas : Measurable L := (Q.measurable_rnDeriv P).ennreal_toReal
  have hcmeas : ∀ n, Measurable (c n) := fun n =>
    (hLmeas.min measurable_const).max measurable_const
  have hfmeas : ∀ n, Measurable (f n) := fun n => (hcmeas n).log
  have hfB : ∀ n ω, |f n ω| ≤ Real.log (n + 1) := fun n ω => abs_log_max_min_le (L ω) n
  have hLint : Integrable L P := Measure.integrable_toReal_rnDeriv
  have hL1 : ∫ ω, L ω ∂P = 1 := by
    rw [Measure.integral_toReal_rnDeriv hQP, probReal_univ]
  have hcL : ∀ n ω, c n ω ≤ L ω + 1 := fun n ω =>
    max_le ((min_le_left _ _).trans (by linarith)) ((inv_le_one_of_one_le₀ (hn1 n)).trans
      (by linarith [hLnn ω]))
  have hcint : ∀ n, Integrable (c n) P := fun n =>
    integrable_of_abs_le (hcmeas n).aestronglyMeasurable (D := n + 1) fun ω => by
      rw [abs_of_pos (hcpos n ω)]
      exact max_le (min_le_right _ _) ((inv_le_one_of_one_le₀ (hn1 n)).trans (hn1 n))
  have hctend : ∀ ω, Tendsto (fun n => c n ω) atTop (𝓝 (L ω)) := fun ω => by
    have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simp only [one_div] at h0
    have h1 : Tendsto (fun n : ℕ => max (L ω) ((n : ℝ) + 1)⁻¹) atTop (𝓝 (L ω)) := by
      simpa [max_eq_left (hLnn ω)] using (tendsto_const_nhds (x := L ω)).max h0
    refine h1.congr' (eventually_atTop.2 ⟨⌈L ω⌉₊, fun n hn => ?_⟩)
    simp only [hcdef]
    rw [min_eq_left ((Nat.le_ceil _).trans ((Nat.cast_le.2 hn).trans (by linarith)))]
  have hZ : Tendsto (fun n => ∫ ω, c n ω ∂P) atTop (𝓝 1) := by
    rw [← hL1]
    refine tendsto_integral_of_dominated_convergence (fun ω => L ω + 1)
      (fun n => (hcmeas n).aestronglyMeasurable) (hLint.add (integrable_const 1))
      (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ hctend)
    rw [Real.norm_eq_abs, abs_of_pos (hcpos n ω)]
    exact hcL n ω
  have hZpos : ∀ n, 0 < ∫ ω, c n ω ∂P := fun n => by
    simpa only [hexpf] using integral_exp_pos (μ := P) (f := f n)
      (by simpa only [hexpf] using hcint n)
  have hLlog : Integrable (fun ω => L ω * Real.log (L ω)) P :=
    (integrable_rnDeriv_mul_log_iff hQP).2 hllr
  have hcl : Tendsto (fun n => ∫ ω, c n ω * Real.log (c n ω) ∂P) atTop
      (𝓝 (∫ ω, L ω * Real.log (L ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => |L ω * Real.log (L ω)| + 1)
      (fun n => ((hcmeas n).mul (hcmeas n).log).aestronglyMeasurable)
      (hLlog.abs.add (integrable_const 1)) (fun n => ae_of_all _ fun ω => ?_)
      (ae_of_all _ fun ω => (Real.continuous_mul_log.tendsto (L ω)).comp (hctend ω))
    rw [Real.norm_eq_abs]
    by_cases h : c n ω ≤ 1
    · have := Real.abs_log_mul_self_lt _ (hcpos n ω) h
      rw [mul_comm] at this
      linarith [abs_nonneg (L ω * Real.log (L ω))]
    · rw [not_le] at h
      have hcL' : c n ω ≤ L ω := by
        rcases max_choice (min (L ω) (n + 1)) ((n : ℝ) + 1)⁻¹ with h' | h'
        · simp only [hcdef, h']
          exact min_le_left _ _
        · simp only [hcdef, h'] at h
          linarith [inv_le_one_of_one_le₀ (hn1 n)]
      have h1L : 1 < L ω := h.trans_le hcL'
      rw [abs_of_nonneg (mul_nonneg (hcpos n ω).le (Real.log_nonneg h.le)),
        abs_of_nonneg (mul_nonneg (by linarith) (Real.log_nonneg h1L.le))]
      have := mul_le_mul hcL' (Real.log_le_log (hcpos n ω) hcL') (Real.log_nonneg h.le)
        (by linarith)
      linarith
  have hexpint : ∀ n, Integrable (fun ω => Real.exp (f n ω)) P := fun n => by
    simpa only [hexpf] using hcint n
  have hexpmul : ∀ n, Integrable (fun ω => Real.exp (f n ω) * f n ω) P := fun n =>
    integrable_of_abs_le ((hfmeas n).exp.mul (hfmeas n)).aestronglyMeasurable
      (D := (n + 1) * Real.log (n + 1)) fun ω => by
        rw [abs_mul, abs_of_pos (Real.exp_pos _), hexpf]
        exact mul_le_mul (max_le (min_le_right _ _) ((inv_le_one_of_one_le₀ (hn1 n)).trans
          (hn1 n))) (hfB n ω) (abs_nonneg _) (by linarith)
  have hfin : ∀ n, InformationTheory.klDiv (P.tilted (f n)) P ≠ ⊤ := fun n => by
    have := isProbabilityMeasure_tilted (hexpint n)
    refine InformationTheory.klDiv_ne_top (tilted_absolutelyContinuous P (f n)) ?_
    have hfT : Integrable (f n) (P.tilted (f n)) :=
      integrable_of_abs_le (hfmeas n).aestronglyMeasurable (hfB n)
    unfold llr
    rw [integrable_congr ((tilted_absolutelyContinuous P (f n)).ae_eq
      (log_rnDeriv_tilted_left_self (hexpint n)))]
    exact hfT.sub (integrable_const _)
  have hKLn : ∀ n, (InformationTheory.klDiv (P.tilted (f n)) P).toReal =
      (∫ ω, c n ω * Real.log (c n ω) ∂P) / (∫ ω, c n ω ∂P) - Real.log (∫ ω, c n ω ∂P) := by
    intro n
    have hDV := InformationTheory.integral_sub_toReal_klDiv_tilted (hexpint n) (hexpmul n)
    rw [integral_tilted] at hDV
    simp only [hexpf, smul_eq_mul, div_mul_eq_mul_div, integral_div] at hDV
    linarith
  have hKL0 : (InformationTheory.klDiv Q P).toReal = ∫ ω, L ω * Real.log (L ω) ∂P := by
    rw [InformationTheory.toReal_klDiv_of_measure_eq hQP (by simp),
      ← integral_rnDeriv_mul_log hQP]
  refine ⟨?_, ?_⟩
  · have hlim : Tendsto (fun n => (InformationTheory.klDiv (P.tilted (f n)) P).toReal) atTop
        (𝓝 (InformationTheory.klDiv Q P).toReal) := by
      simp only [hKLn, hKL0]
      have := (hcl.div hZ one_ne_zero).sub ((Real.continuousAt_log one_ne_zero).tendsto.comp hZ)
      simpa using this
    have := ENNReal.tendsto_ofReal hlim
    simp only [ENNReal.ofReal_toReal (hfin _), ENNReal.ofReal_toReal hKL] at this
    exact this
  · have hrn : ∀ n, (fun ω => |((P.tilted (f n)).rnDeriv P ω).toReal - L ω|) =ᵐ[P]
        fun ω => |c n ω / (∫ ω, c n ω ∂P) - L ω| := fun n => by
      filter_upwards [rnDeriv_tilted_left_self (hfmeas n).aemeasurable] with ω hω
      rw [hω, ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le
        (integral_nonneg fun _ => (Real.exp_pos _).le))]
      simp only [hexpf]
    refine (tendsto_congr fun n => integral_congr_ae (hrn n)).2 ?_
    rw [show (0 : ℝ) = ∫ _, (0 : ℝ) ∂P by simp]
    refine tendsto_integral_filter_of_dominated_convergence (fun ω => 2 * (L ω + 1) + L ω)
      (Eventually.of_forall fun n => (continuous_abs.measurable.comp
        (((hcmeas n).div_const _).sub hLmeas)).aestronglyMeasurable)
      ?_ (((hLint.add (integrable_const 1)).const_mul 2).add hLint)
      (ae_of_all _ fun ω => ?_)
    · filter_upwards [hZ.eventually (eventually_ge_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn
      refine ae_of_all _ fun ω => ?_
      rw [Real.norm_eq_abs, abs_abs]
      have h1 : c n ω / (∫ ω, c n ω ∂P) ≤ 2 * (L ω + 1) := by
        rw [div_le_iff₀ (hZpos n)]
        nlinarith [hcL n ω, hcpos n ω, hLnn ω]
      have h2 : 0 ≤ c n ω / (∫ ω, c n ω ∂P) := div_nonneg (hcpos n ω).le (hZpos n).le
      rw [abs_le]
      constructor <;> linarith [hLnn ω]
    · have := (((hctend ω).div hZ one_ne_zero).sub (tendsto_const_nhds (x := L ω))).abs
      simpa using this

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

/-- Gibbs' inequality when the relative entropy splits into two finite summands. -/
private theorem integral_sub_toReal_add_le_log_integral_exp {Q P : Measure Ω}
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] {f : Ω → ℝ} {a b : ℝ≥0∞}
    (hf : Integrable f Q) (hexp : Integrable (fun ω => Real.exp (f ω)) P)
    (hkl : InformationTheory.klDiv Q P = a + b) (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    ∫ ω, f ω ∂Q - a.toReal - b.toReal ≤ Real.log (∫ ω, Real.exp (f ω) ∂P) := by
  have hle := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hf hexp
  rw [hkl] at hle
  have hle' := (ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.2 ⟨ha, hb⟩)).1 hle
  rw [ENNReal.toReal_add ha hb] at hle'
  linarith

end DonskerVaradhan

section Initial

variable {E : Type*} [MeasurableSpace E] {G : ∀ n, Kernel (Fin (n + 1) → ℝ≥0∞ × E) (ℝ≥0∞ × E)}
  [∀ n, IsMarkovKernel (G n)]

/-- Under the trajectory kernel started at `x`, the first point is `x`. -/
theorem ae_apply_zero_traj_mppKernel [MeasurableSingletonClass E] (x : ℝ≥0∞ × E) :
    ∀ᵐ ω ∂(Kernel.traj (mppKernel G) 0).comap
      (MeasurableEquiv.piUnique fun _ : Finset.Iic 0 => ℝ≥0∞ × E).symm
      (MeasurableEquiv.measurable _) x, (ω : ℕ → ℝ≥0∞ × E) 0 = x := by
  set u := (MeasurableEquiv.piUnique fun _ : Finset.Iic 0 => ℝ≥0∞ × E).symm x
  have h := Kernel.traj_map_frestrictLe_apply (X := fun _ => ℝ≥0∞ × E) (κ := mppKernel G)
    0 0 u
  rw [Kernel.partialTraj_self, Kernel.id_apply] at h
  rw [Kernel.comap_apply]
  have h' : ∀ᵐ v ∂(Kernel.traj (mppKernel G) 0 u).map
      (Preorder.frestrictLe (π := fun _ => ℝ≥0∞ × E) 0), v = u := by
    rw [h, ae_dirac_eq]
    exact Filter.eventually_pure.2 rfl
  have := ae_of_ae_map (Preorder.measurable_frestrictLe 0).aemeasurable h'
  filter_upwards [this] with ω hω
  have := congrFun hω ⟨0, Finset.mem_Iic.2 le_rfl⟩
  simpa [u] using this

/-- The law of the marked point process is the mixture over the initial point of the laws started
at a point. -/
theorem mppLaw_eq_comp (μ₀ : Measure (ℝ≥0∞ × E)) :
    mppLaw G μ₀ = (Kernel.traj (mppKernel G) 0).comap
      (MeasurableEquiv.piUnique fun _ : Finset.Iic 0 => ℝ≥0∞ × E).symm
      (MeasurableEquiv.measurable _) ∘ₘ μ₀ := by
  ext s hs
  rw [mppLaw, Kernel.trajMeasure, Measure.bind_apply hs (Kernel.aemeasurable _),
    Measure.bind_apply hs (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ hs) (MeasurableEquiv.measurable _)]
  rfl

/-- The joint law of the initial point and of the path is the composition product of the initial
law with the laws started at a point. -/
theorem map_prodMk_apply_zero_mppLaw [MeasurableSingletonClass E] (μ₀ : Measure (ℝ≥0∞ × E))
    [SFinite μ₀] :
    (mppLaw G μ₀).map (fun ω => (ω 0, ω)) = μ₀ ⊗ₘ (Kernel.traj (mppKernel G) 0).comap
      (MeasurableEquiv.piUnique fun _ : Finset.Iic 0 => ℝ≥0∞ × E).symm
      (MeasurableEquiv.measurable _) := by
  have he : Measurable fun ω : ℕ → ℝ≥0∞ × E => (ω 0, ω) :=
    (measurable_pi_apply 0).prodMk measurable_id
  ext s hs
  rw [Measure.map_apply he hs, Measure.compProd_apply hs, mppLaw_eq_comp,
    Measure.bind_apply (he hs) (Kernel.aemeasurable _)]
  refine lintegral_congr fun x => measure_congr ?_
  filter_upwards [ae_apply_zero_traj_mppKernel (G := G) x] with ω hω
  change ((ω 0, ω) ∈ s ↔ (x, ω) ∈ s)
  rw [hω]

/-- The law of the marked point process is monotone in the initial law: `μ ≤ c μ'` gives
`mppLaw G μ ≤ c mppLaw G μ'`. -/
theorem mppLaw_le_smul_mppLaw {μ μ' : Measure (ℝ≥0∞ × E)} {c : ℝ≥0∞} (h : μ ≤ c • μ') :
    mppLaw G μ ≤ c • mppLaw G μ' := by
  rw [mppLaw_eq_comp, mppLaw_eq_comp]
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), smul_apply,
    Measure.bind_apply hs (Kernel.aemeasurable _), smul_eq_mul, ← smul_eq_mul,
    ← lintegral_smul_measure c]
  exact lintegral_mono' h le_rfl

/-- **Chain rule for the relative entropy of marked point process laws**: the relative entropy
splits into the relative entropy of the initial laws and that of the laws with the same initial
law, `H(mppLaw G' μ' | mppLaw G μ) = H(μ' | μ) + H(mppLaw G' μ' | mppLaw G μ')`. -/
theorem klDiv_mppLaw_eq_add [MeasurableSingletonClass E]
    {G' : ∀ n, Kernel (Fin (n + 1) → ℝ≥0∞ × E) (ℝ≥0∞ × E)} [∀ n, IsMarkovKernel (G' n)]
    (μ μ' : Measure (ℝ≥0∞ × E)) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] :
    InformationTheory.klDiv (mppLaw G' μ') (mppLaw G μ) =
      InformationTheory.klDiv μ' μ + InformationTheory.klDiv (mppLaw G' μ') (mppLaw G μ') := by
  have he : Measurable fun ω : ℕ → ℝ≥0∞ × E => (ω 0, ω) :=
    (measurable_pi_apply 0).prodMk measurable_id
  have hkl : ∀ M M' : Measure (ℕ → ℝ≥0∞ × E), [IsFiniteMeasure M] → [IsFiniteMeasure M'] →
      InformationTheory.klDiv M M' = InformationTheory.klDiv (M.map fun ω => (ω 0, ω))
        (M'.map fun ω => (ω 0, ω)) := fun M M' _ _ =>
    (InformationTheory.klDiv_map_eq_of_ae_leftInverse he measurable_snd
      (ae_of_all _ fun _ => rfl) (ae_of_all _ fun _ => rfl)).symm
  rw [hkl (mppLaw G' μ') (mppLaw G μ), hkl (mppLaw G' μ') (mppLaw G μ'),
    map_prodMk_apply_zero_mppLaw, map_prodMk_apply_zero_mppLaw, map_prodMk_apply_zero_mppLaw]
  exact InformationTheory.klDiv_compProd_eq_add _ _ _ _

end Initial

/-! ### The variational formula with a change of the initial law -/

section Poisson

variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] {ν : Measure E}
  [IsFiniteMeasure ν] {y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞}

/-- **Relative entropy of a Girsanov–Poisson law with a changed initial law.** For the Poisson
process `P` with finite mark intensity `ν` and initial law `μ₀`, a predictable factor
`ε ≤ y ≤ C` (`0 < ε`, `C < ∞`) and another initial law `μ₀'`,
`H(P'ʸ | P) = H(μ₀' | μ₀) + E'ʸ[∫_{(T₀, ∞] × E} (φ log φ - φ + 1) ds ν(dz)]`, where `P'ʸ` is the
Girsanov–Poisson law with factor `y` and initial law `μ₀'`. -/
theorem klDiv_mppLaw_girsanovKernel_poissonMPPKernel_eq_add (z₀ : E) (hy : ∀ n, Measurable (y n))
    {ε C : ℝ≥0} (hε : ε ≠ 0) (hyε : ∀ n p, (ε : ℝ≥0∞) ≤ y n p) (hyC : ∀ n p, y n p ≤ C)
    (μ₀ μ₀' : Measure (ℝ≥0∞ × E)) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₀'] :
    letI := isMarkovKernel_girsanovKernel_poissonMPPKernel_of_bounds (ν := ν) z₀ hy hε hyε hyC
    InformationTheory.klDiv (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀')
        (mppLaw (poissonMPPKernel ν z₀) μ₀) =
      InformationTheory.klDiv μ₀' μ₀ +
        ∫⁻ ω, (∫⁻ p in Ioi (seqTime 0 ω) ×ˢ univ,
            ENNReal.ofReal (InformationTheory.klFun (mppPredFactor y ω p).toReal)
              ∂(ennvolume.prod ν))
          ∂mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀' := by
  have _ := isMarkovKernel_girsanovKernel_poissonMPPKernel_of_bounds (ν := ν) z₀ hy hε hyε hyC
  rw [klDiv_mppLaw_eq_add, klDiv_mppLaw_girsanovKernel_poissonMPPKernel z₀ hy hε hyε hyC]

/-- **Variational upper bound with a change of the initial law.** For `f` bounded and measurable,
an initial law `μ₀'` with `H(μ₀' | μ₀) < ∞` and a factor `ε ≤ y ≤ C` of finite entropy,
`E_{P'ʸ}[f] - H(μ₀' | μ₀) - E'ʸ[∫_{(T₀, ∞] × E} (φ log φ - φ + 1) ds ν(dz)] ≤ log E_P[e^f]`. -/
theorem integral_sub_toReal_klDiv_sub_toReal_lintegral_klFun_le_log_integral_exp (z₀ : E)
    (hy : ∀ n, Measurable (y n)) {ε C : ℝ≥0} (hε : ε ≠ 0) (hyε : ∀ n p, (ε : ℝ≥0∞) ≤ y n p)
    (hyC : ∀ n p, y n p ≤ C) {μ₀ μ₀' : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ₀'] {f : (ℕ → ℝ≥0∞ × E) → ℝ} (hf : Measurable f) {B : ℝ}
    (hfB : ∀ ω, |f ω| ≤ B) (h0 : InformationTheory.klDiv μ₀' μ₀ ≠ ⊤) :
    letI := isMarkovKernel_girsanovKernel_poissonMPPKernel_of_bounds (ν := ν) z₀ hy hε hyε hyC
    (∫⁻ ω, (∫⁻ p in Ioi (seqTime 0 ω) ×ˢ univ,
          ENNReal.ofReal (InformationTheory.klFun (mppPredFactor y ω p).toReal)
            ∂(ennvolume.prod ν))
        ∂mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀') ≠ ⊤ →
    ∫ ω, f ω ∂mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀' -
        (InformationTheory.klDiv μ₀' μ₀).toReal -
        (∫⁻ ω, (∫⁻ p in Ioi (seqTime 0 ω) ×ˢ univ,
          ENNReal.ofReal (InformationTheory.klFun (mppPredFactor y ω p).toReal)
            ∂(ennvolume.prod ν))
        ∂mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀').toReal ≤
      Real.log (∫ ω, Real.exp (f ω) ∂mppLaw (poissonMPPKernel ν z₀) μ₀) := by
  intro hH
  have _ := isMarkovKernel_girsanovKernel_poissonMPPKernel_of_bounds (ν := ν) z₀ hy hε hyε hyC
  refine integral_sub_toReal_add_le_log_integral_exp
    (integrable_of_abs_le hf.aestronglyMeasurable hfB) ?_
    (klDiv_mppLaw_girsanovKernel_poissonMPPKernel_eq_add z₀ hy hε hyε hyC μ₀ μ₀') h0 hH
  exact integrable_of_abs_le (Real.continuous_exp.measurable.comp hf).aestronglyMeasurable
    fun ω => by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 ((le_abs_self _).trans (hfB ω))

/-- **The optimal law of the Donsker–Varadhan formula, for a random initial point.** Let `P` be
the Poisson process with finite mark intensity `ν` and initial law `μ₀`, and `f` bounded and
measurable. The tilted law `e^f P / E_P[e^f]` is the Girsanov–Poisson law `P'ʸ` with initial law
`μ₀' = law of (T₀, Z₀)` under the tilted law and a measurable predictable factor `ε ≤ y ≤ C`
(`0 < ε`, `C < ∞`), the entropies `H(μ₀' | μ₀)` and
`E'ʸ[∫_{(T₀, ∞] × E} (φ log φ - φ + 1) ds ν(dz)]` are finite, and
`E_{P'ʸ}[f] - H(μ₀' | μ₀) - E'ʸ[∫ (φ log φ - φ + 1)] = log E_P[e^f]`. -/
theorem exists_integral_sub_toReal_klDiv_sub_lintegral_klFun_eq_log_integral_exp
    [StandardBorelSpace E] [Nonempty E] (z₀ : E) (μ₀ : Measure (ℝ≥0∞ × E))
    [IsProbabilityMeasure μ₀] {f : (ℕ → ℝ≥0∞ × E) → ℝ} (hf : Measurable f) {B : ℝ}
    (hfB : ∀ ω, |f ω| ≤ B) :
    ∃ (μ₀' : Measure (ℝ≥0∞ × E)) (_ : IsProbabilityMeasure μ₀')
      (y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞) (hy : ∀ n, Measurable (y n))
      (ε C : ℝ≥0) (hε : ε ≠ 0) (hyε : ∀ n p, (ε : ℝ≥0∞) ≤ y n p) (hyC : ∀ n p, y n p ≤ C),
      letI := isMarkovKernel_girsanovKernel_poissonMPPKernel_of_bounds (ν := ν) z₀ hy hε hyε hyC
      mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀' =
          (mppLaw (poissonMPPKernel ν z₀) μ₀).tilted f ∧
        InformationTheory.klDiv μ₀' μ₀ ≠ ⊤ ∧
        (∫⁻ ω, (∫⁻ p in Ioi (seqTime 0 ω) ×ˢ univ,
            ENNReal.ofReal (InformationTheory.klFun (mppPredFactor y ω p).toReal)
              ∂(ennvolume.prod ν))
          ∂mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀') ≠ ⊤ ∧
        ∫ ω, f ω ∂mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀' -
          (InformationTheory.klDiv μ₀' μ₀).toReal -
          (∫⁻ ω, (∫⁻ p in Ioi (seqTime 0 ω) ×ˢ univ,
            ENNReal.ofReal (InformationTheory.klFun (mppPredFactor y ω p).toReal)
              ∂(ennvolume.prod ν))
          ∂mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀').toReal =
        Real.log (∫ ω, Real.exp (f ω) ∂mppLaw (poissonMPPKernel ν z₀) μ₀) := by
  set P := mppLaw (poissonMPPKernel ν z₀) μ₀ with hPdef
  have hint : Integrable (fun ω => Real.exp (f ω)) P :=
    integrable_of_abs_le (Real.continuous_exp.measurable.comp hf).aestronglyMeasurable
      fun ω => by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.2 ((le_abs_self _).trans (hfB ω))
  have hint2 : Integrable (fun ω => Real.exp (f ω) * f ω) P :=
    integrable_of_abs_le ((Real.continuous_exp.measurable.comp hf).mul hf).aestronglyMeasurable
      (D := Real.exp B * B) fun ω => by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (Real.exp_le_exp.2 ((le_abs_self _).trans (hfB ω))) (hfB ω)
          (abs_nonneg _) (Real.exp_pos _).le
  have := isProbabilityMeasure_tilted hint
  obtain ⟨hQP, hPQ⟩ := tilted_le_smul_and_le_smul_tilted P hf hfB
  set c := ENNReal.ofReal (Real.exp (2 * B)) with hcdef
  set μ₀' := (P.tilted f).map (fun ω => ω 0) with hμ₀'
  have hμ₀'P : IsProbabilityMeasure μ₀' :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).2 inferInstance
  have h1 : μ₀' ≤ c • μ₀ := by
    have h := map_le_smul_map hQP (measurable_pi_apply 0)
    rwa [hPdef, map_apply_zero_mppLaw] at h
  have h2 : μ₀ ≤ c • μ₀' := by
    have h := map_le_smul_map hPQ (measurable_pi_apply 0)
    rwa [hPdef, map_apply_zero_mppLaw] at h
  set P' := mppLaw (poissonMPPKernel ν z₀) μ₀' with hP'def
  have hP'P : P' ≤ c • P := mppLaw_le_smul_mppLaw h1
  have hPP' : P ≤ c • P' := mppLaw_le_smul_mppLaw h2
  have hQP' : P.tilted f ≤ c ^ 2 • P' := by
    calc P.tilted f ≤ c • P := hQP
      _ ≤ c • (c • P') := smul_le_smul_of_le c hPP'
      _ = c ^ 2 • P' := by rw [smul_smul, pow_two]
  have hP'Q : P' ≤ c ^ 2 • P.tilted f := by
    calc P' ≤ c • P := hP'P
      _ ≤ c • (c • P.tilted f) := smul_le_smul_of_le c hPQ
      _ = c ^ 2 • P.tilted f := by rw [smul_smul, pow_two]
  have hadm1 : ∀ s : ℝ≥0∞, GirsanovAdmissible (poissonNextKernel ν z₀ s) (fun _ => 1) z₀ :=
    fun s => girsanovAdmissible_poissonNextKernel z₀ one_ne_zero ENNReal.one_ne_top
      (fun _ => le_rfl) (fun _ => le_rfl) s
  have hc2 : c ^ 2 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  obtain ⟨y, hy, hyl, hyu, hM, hQ⟩ := exists_mem_Icc_eq_mppLaw_girsanovKernel
    (G := poissonMPPKernel ν z₀) (fun n x => (hadm1 (x (Fin.last n)).1).noAtom)
    (fun n x => (hadm1 (x (Fin.last n)).1).mark_top) hc2 hQP' hP'Q rfl
  set d := (c ^ 2) ^ 4 with hd
  have hc4 : d ≠ ⊤ := ENNReal.pow_ne_top hc2
  have hc4' : d⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (pow_ne_zero _ (pow_ne_zero _ (by
    rw [hcdef]
    exact ENNReal.ofReal_ne_zero_iff.2 (Real.exp_pos _))))
  have hε : (d⁻¹).toNNReal ≠ 0 :=
    (ENNReal.toNNReal_pos (ENNReal.inv_ne_zero.2 hc4) hc4').ne'
  have hyε : ∀ n p, ((d⁻¹).toNNReal : ℝ≥0∞) ≤ y n p := fun n p => by
    rw [ENNReal.coe_toNNReal hc4']; exact hyl n p
  have hyC : ∀ n p, y n p ≤ (d.toNNReal : ℝ≥0∞) := fun n p => by
    rw [ENNReal.coe_toNNReal hc4]; exact hyu n p
  refine ⟨μ₀', hμ₀'P, y, hy, (d⁻¹).toNNReal, d.toNNReal, hε, hyε, hyC, ?_⟩
  have hkl := klDiv_mppLaw_girsanovKernel_poissonMPPKernel_eq_add (ν := ν) z₀ hy hε hyε hyC μ₀ μ₀'
  have hQ' : mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀' =
      P.tilted f := hQ.symm
  rw [hQ'] at hkl ⊢
  have hfin : InformationTheory.klDiv (P.tilted f) P ≠ ⊤ := by
    refine InformationTheory.klDiv_ne_top (tilted_absolutelyContinuous P f) ?_
    have hfT : Integrable f (P.tilted f) := integrable_of_abs_le hf.aestronglyMeasurable hfB
    unfold llr
    rw [integrable_congr ((tilted_absolutelyContinuous P f).ae_eq
      (log_rnDeriv_tilted_left_self hint))]
    exact hfT.sub (integrable_const _)
  rw [hkl] at hfin
  obtain ⟨hfin1, hfin2⟩ := ENNReal.add_ne_top.1 hfin
  refine ⟨rfl, hfin1, hfin2, ?_⟩
  have hDV := InformationTheory.integral_sub_toReal_klDiv_tilted hint hint2
  rw [hkl, ENNReal.toReal_add hfin1 hfin2] at hDV
  linarith

/-- **Random initial point: variational representation of
`log E_P[e^f]` with a change of initial law and random predictable factors.** Let `P` be the
Poisson process with finite mark intensity `ν` and initial law `μ₀`, and `f` bounded and
measurable. Then `log E_P[e^f]` is the greatest value of
`E_{P'ʸ}[f] - H(μ₀' | μ₀) - E'ʸ[∫_{(T₀, ∞] × E} (φ log φ - φ + 1) ds ν(dz)]`,
`φ = mppPredFactor y`, over the initial laws `μ₀'` with `H(μ₀' | μ₀) < ∞` and the measurable
predictable factors `ε ≤ y ≤ C` (`0 < ε`, `C < ∞`) of finite entropy, where `P'ʸ` is the
Girsanov–Poisson law with initial law `μ₀'` and factor `y`; the maximum is attained at the
tilted law `e^f P / E_P[e^f]`. -/
theorem isGreatest_integral_sub_toReal_klDiv_sub_lintegral_klFun [StandardBorelSpace E]
    [Nonempty E] (z₀ : E) (μ₀ : Measure (ℝ≥0∞ × E)) [IsProbabilityMeasure μ₀]
    {f : (ℕ → ℝ≥0∞ × E) → ℝ} (hf : Measurable f) {B : ℝ} (hfB : ∀ ω, |f ω| ≤ B) :
    IsGreatest {v : ℝ | ∃ (μ₀' : Measure (ℝ≥0∞ × E)) (_ : IsProbabilityMeasure μ₀')
      (y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞) (hy : ∀ n, Measurable (y n))
      (ε C : ℝ≥0) (hε : ε ≠ 0) (hyε : ∀ n p, (ε : ℝ≥0∞) ≤ y n p) (hyC : ∀ n p, y n p ≤ C),
      letI := isMarkovKernel_girsanovKernel_poissonMPPKernel_of_bounds (ν := ν) z₀ hy hε hyε hyC
      InformationTheory.klDiv μ₀' μ₀ ≠ ⊤ ∧
        (∫⁻ ω, (∫⁻ p in Ioi (seqTime 0 ω) ×ˢ univ,
            ENNReal.ofReal (InformationTheory.klFun (mppPredFactor y ω p).toReal)
              ∂(ennvolume.prod ν))
          ∂mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀') ≠ ⊤ ∧
        v = ∫ ω, f ω ∂mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀' -
          (InformationTheory.klDiv μ₀' μ₀).toReal -
          (∫⁻ ω, (∫⁻ p in Ioi (seqTime 0 ω) ×ˢ univ,
            ENNReal.ofReal (InformationTheory.klFun (mppPredFactor y ω p).toReal)
              ∂(ennvolume.prod ν))
          ∂mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀').toReal}
      (Real.log (∫ ω, Real.exp (f ω) ∂mppLaw (poissonMPPKernel ν z₀) μ₀)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨μ₀', hμ₀', y, hy, ε, C, hε, hyε, hyC, -, h0, hH, heq⟩ :=
      exists_integral_sub_toReal_klDiv_sub_lintegral_klFun_eq_log_integral_exp (ν := ν) z₀ μ₀ hf
        hfB
    exact ⟨μ₀', hμ₀', y, hy, ε, C, hε, hyε, hyC, h0, hH, heq.symm⟩
  · rintro v ⟨μ₀', hμ₀', y, hy, ε, C, hε, hyε, hyC, h0, hH, rfl⟩
    exact integral_sub_toReal_klDiv_sub_toReal_lintegral_klFun_le_log_integral_exp z₀ hy hε hyε
      hyC hf hfB h0 hH

end Poisson

section IntegrablePotential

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
      letI := isMarkovKernel_girsanovKernel_poissonMPPKernel_of_bounds (ν := ν) z₀ hy hε hyε hyC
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
  refine ⟨?_, fun b hb => ?_⟩
  · rintro v ⟨μ₀', hμ₀', y, hy, ε, C, hε, hyε, hyC, h0, hH, hfint, rfl⟩
    have _ := isMarkovKernel_girsanovKernel_poissonMPPKernel_of_bounds (ν := ν) z₀ hy hε hyε hyC
    have hkl := klDiv_mppLaw_girsanovKernel_poissonMPPKernel_eq_add (ν := ν) z₀ hy hε hyε hyC μ₀
      μ₀'
    exact integral_sub_toReal_add_le_log_integral_exp hfint hexp hkl h0 hH
  obtain ⟨hfT, hlim⟩ := integrable_and_tendsto_integral_sub_toReal_klDiv_tilted_max_min hf hfi hexp
  refine le_of_tendsto' hlim fun n => ?_
  have hgB : ∀ ω, |max (min (f ω) n) (-n)| ≤ n := fun ω => abs_le.2
    ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])⟩
  obtain ⟨μ₀', hμ₀', y, hy, ε, C, hε, hyε, hyC, hQ, h0, hH, -⟩ :=
    exists_integral_sub_toReal_klDiv_sub_lintegral_klFun_eq_log_integral_exp (ν := ν) z₀ μ₀
      ((hf.min measurable_const).max measurable_const) hgB
  have _ := isMarkovKernel_girsanovKernel_poissonMPPKernel_of_bounds (ν := ν) z₀ hy hε hyε hyC
  have hkl := klDiv_mppLaw_girsanovKernel_poissonMPPKernel_eq_add (ν := ν) z₀ hy hε hyε hyC μ₀
    μ₀'
  have hv := hb ⟨μ₀', hμ₀', y, hy, ε, C, hε, hyε, hyC, h0, hH, by rw [hQ]; exact hfT n, rfl⟩
  rw [← hQ, hkl, ENNReal.toReal_add h0 hH]
  linarith

end IntegrablePotential

section Poisson

variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] {ν : Measure E}
  [IsFiniteMeasure ν]

/-- **The variational formula for `f` bounded below with `E_P[e^f] < ∞`.** Let `P` be the
Poisson process with finite mark intensity `ν` and initial law `μ₀`, and `f` measurable, bounded
below, with `E_P[e^f] < ∞`. Then `log E_P[e^f]` is the least upper bound of
`E_{P'ʸ}[f] - H(μ₀' | μ₀) - E'ʸ[∫_{(T₀, ∞] × E} (φ log φ - φ + 1) ds ν(dz)]`,
`φ = mppPredFactor y`, over the initial laws `μ₀'` with `H(μ₀' | μ₀) < ∞` and the measurable
predictable factors `ε ≤ y ≤ C` (`0 < ε`, `C < ∞`) of finite entropy; for each of them `f` is
`P'ʸ`-integrable (`integrable_and_integral_sub_toReal_klDiv_le_log_integral_exp`). -/
theorem isLUB_integral_sub_toReal_klDiv_sub_lintegral_klFun [StandardBorelSpace E]
    [Nonempty E] (z₀ : E) (μ₀ : Measure (ℝ≥0∞ × E)) [IsProbabilityMeasure μ₀]
    {f : (ℕ → ℝ≥0∞ × E) → ℝ} (hf : Measurable f) {B : ℝ} (hfB : ∀ ω, -B ≤ f ω)
    (hexp : Integrable (fun ω => Real.exp (f ω)) (mppLaw (poissonMPPKernel ν z₀) μ₀)) :
    IsLUB {v : ℝ | ∃ (μ₀' : Measure (ℝ≥0∞ × E)) (_ : IsProbabilityMeasure μ₀')
      (y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞) (hy : ∀ n, Measurable (y n))
      (ε C : ℝ≥0) (hε : ε ≠ 0) (hyε : ∀ n p, (ε : ℝ≥0∞) ≤ y n p) (hyC : ∀ n p, y n p ≤ C),
      letI := isMarkovKernel_girsanovKernel_poissonMPPKernel_of_bounds (ν := ν) z₀ hy hε hyε hyC
      InformationTheory.klDiv μ₀' μ₀ ≠ ⊤ ∧
        (∫⁻ ω, (∫⁻ p in Ioi (seqTime 0 ω) ×ˢ univ,
            ENNReal.ofReal (InformationTheory.klFun (mppPredFactor y ω p).toReal)
              ∂(ennvolume.prod ν))
          ∂mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀') ≠ ⊤ ∧
        v = ∫ ω, f ω ∂mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀' -
          (InformationTheory.klDiv μ₀' μ₀).toReal -
          (∫⁻ ω, (∫⁻ p in Ioi (seqTime 0 ω) ×ˢ univ,
            ENNReal.ofReal (InformationTheory.klFun (mppPredFactor y ω p).toReal)
              ∂(ennvolume.prod ν))
          ∂mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀').toReal}
      (Real.log (∫ ω, Real.exp (f ω) ∂mppLaw (poissonMPPKernel ν z₀) μ₀)) := by
  have hfi :=
    (integrable_and_integral_sub_toReal_klDiv_le_log_integral_exp
      (Q := mppLaw (poissonMPPKernel ν z₀) μ₀) hf hfB hexp
      (by rw [InformationTheory.klDiv_self]; exact ENNReal.zero_ne_top)).1
  have hlub := isLUB_integral_sub_toReal_klDiv_sub_lintegral_klFun_of_integrable z₀ μ₀ hf hfi hexp
  refine ⟨?_, fun b hb => hlub.2 ?_⟩
  · rintro v ⟨μ₀', hμ₀', y, hy, ε, C, hε, hyε, hyC, h0, hH, hv⟩
    have _ := isMarkovKernel_girsanovKernel_poissonMPPKernel_of_bounds (ν := ν) z₀ hy hε hyε hyC
    have hkl := klDiv_mppLaw_girsanovKernel_poissonMPPKernel_eq_add (ν := ν) z₀ hy hε hyε hyC μ₀
      μ₀'
    have hfint := (integrable_and_integral_sub_toReal_klDiv_le_log_integral_exp hf hfB hexp
      (by rw [hkl]; exact ENNReal.add_ne_top.2 ⟨h0, hH⟩)).1
    exact hlub.1 ⟨μ₀', hμ₀', y, hy, ε, C, hε, hyε, hyC, h0, hH, hfint, hv⟩
  · rintro v ⟨μ₀', hμ₀', y, hy, ε, C, hε, hyε, hyC, h0, hH, -, hv⟩
    exact hb ⟨μ₀', hμ₀', y, hy, ε, C, hε, hyε, hyC, h0, hH, hv⟩

/-- **Unbounded densities: approximation by Girsanov laws with bounded factors.** Let `P` be the
Poisson process with finite mark intensity `ν` started at `x₀`, and `Q` a probability on the
canonical space with `H(Q | P) < ∞`. There are measurable predictable factors `εₖ ≤ yₖ ≤ Cₖ`
(`0 < εₖ`, `Cₖ < ∞`) whose Girsanov–Poisson laws `Pʸᵏ` (started at `x₀`) converge to `Q` in total
variation, `E_P|dPʸᵏ/dP - dQ/dP| → 0`, with convergence of the entropies:
`Eʸᵏ[∫_{(T₀, ∞] × E} (φₖ log φₖ - φₖ + 1) ds ν(dz)] = H(Pʸᵏ | P) → H(Q | P)`. The law `Pʸᵏ` is
`Lₖ P / E_P[Lₖ]` for the truncation `Lₖ = max (min (dQ/dP) (k + 1)) (k + 1)⁻¹`. -/
theorem exists_tendsto_mppLaw_dirac_girsanovKernel_of_klDiv_ne_top [StandardBorelSpace E]
    [Nonempty E] (z₀ : E) (x₀ : ℝ≥0∞ × E) {Q : Measure (ℕ → ℝ≥0∞ × E)} [IsProbabilityMeasure Q]
    (hKL : InformationTheory.klDiv Q (mppLaw (poissonMPPKernel ν z₀) (Measure.dirac x₀)) ≠ ⊤) :
    ∃ (y : ℕ → ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞)
      (hy : ∀ k n, Measurable (y k n)) (ε C : ℕ → ℝ≥0) (hε : ∀ k, ε k ≠ 0)
      (hyε : ∀ k n p, (ε k : ℝ≥0∞) ≤ y k n p) (hyC : ∀ k n p, y k n p ≤ C k),
      letI := fun k =>
        isMarkovKernel_girsanovKernel_poissonMPPKernel_of_bounds (ν := ν) z₀
          (hy k) (hε k) (hyε k) (hyC k)
      Tendsto (fun k => ∫⁻ ω, (∫⁻ p in Ioi (seqTime 0 ω) ×ˢ univ,
            ENNReal.ofReal (InformationTheory.klFun (mppPredFactor (y k) ω p).toReal)
              ∂(ennvolume.prod ν))
          ∂mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y k n))
            (Measure.dirac x₀)) atTop
        (𝓝 (InformationTheory.klDiv Q (mppLaw (poissonMPPKernel ν z₀) (Measure.dirac x₀)))) ∧
      Tendsto (fun k => ∫ ω, |((mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y k n))
            (Measure.dirac x₀)).rnDeriv (mppLaw (poissonMPPKernel ν z₀) (Measure.dirac x₀))
              ω).toReal -
          (Q.rnDeriv (mppLaw (poissonMPPKernel ν z₀) (Measure.dirac x₀)) ω).toReal|
          ∂mppLaw (poissonMPPKernel ν z₀) (Measure.dirac x₀)) atTop (𝓝 0) := by
  set P := mppLaw (poissonMPPKernel ν z₀) (Measure.dirac x₀) with hPdef
  set f : ℕ → (ℕ → ℝ≥0∞ × E) → ℝ := fun k ω =>
    Real.log (max (min (Q.rnDeriv P ω).toReal (k + 1)) ((k : ℝ) + 1)⁻¹) with hfdef
  have hfmeas : ∀ k, Measurable (f k) := fun k =>
    ((((Q.measurable_rnDeriv P).ennreal_toReal).min measurable_const).max measurable_const).log
  choose y hy ε C hε hyε hyC hQk using fun k =>
    exists_integral_sub_lintegral_klFun_eq_log_integral_exp (ν := ν) z₀ x₀ (hfmeas k)
      (fun ω => abs_log_max_min_le _ k)
  refine ⟨y, hy, ε, C, hε, hyε, hyC, ?_⟩
  have _ := fun k =>
    isMarkovKernel_girsanovKernel_poissonMPPKernel_of_bounds (ν := ν) z₀
      (hy k) (hε k) (hyε k) (hyC k)
  obtain ⟨h1, h2⟩ := tendsto_klDiv_tilted_log_max_min (Q := Q) (P := P) hKL
  refine ⟨?_, ?_⟩
  · refine h1.congr fun k => ?_
    rw [← klDiv_mppLaw_girsanovKernel_poissonMPPKernel z₀ (hy k) (hε k) (hyε k) (hyC k),
      (hQk k).1]
  · refine h2.congr fun k => ?_
    rw [(hQk k).1]

/-- **Approximation of unbounded densities with a random initial point.** Let `P` be the Poisson
process with finite mark intensity `ν` and initial law `μ₀`, and `Q` a probability on the
canonical space with `H(Q | P) < ∞`. There are initial laws `μₖ` and measurable predictable
factors `εₖ ≤ yₖ ≤ Cₖ` (`0 < εₖ`, `Cₖ < ∞`) whose Girsanov–Poisson laws `Pₖ` (initial law `μₖ`,
factor `yₖ`) converge to `Q` in total variation, `E_P|dPₖ/dP - dQ/dP| → 0`, with
`H(μₖ | μ₀) + Eₖ[∫_{(T₀, ∞] × E} (φₖ log φₖ - φₖ + 1) ds ν(dz)] = H(Pₖ | P) → H(Q | P)`. -/
theorem exists_tendsto_mppLaw_girsanovKernel_of_klDiv_ne_top [StandardBorelSpace E] [Nonempty E]
    (z₀ : E) (μ₀ : Measure (ℝ≥0∞ × E)) [IsProbabilityMeasure μ₀] {Q : Measure (ℕ → ℝ≥0∞ × E)}
    [IsProbabilityMeasure Q]
    (hKL : InformationTheory.klDiv Q (mppLaw (poissonMPPKernel ν z₀) μ₀) ≠ ⊤) :
    ∃ (μ : ℕ → Measure (ℝ≥0∞ × E)) (_ : ∀ k, IsProbabilityMeasure (μ k))
      (y : ℕ → ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞)
      (hy : ∀ k n, Measurable (y k n)) (ε C : ℕ → ℝ≥0) (hε : ∀ k, ε k ≠ 0)
      (hyε : ∀ k n p, (ε k : ℝ≥0∞) ≤ y k n p) (hyC : ∀ k n p, y k n p ≤ C k),
      letI := fun k =>
        isMarkovKernel_girsanovKernel_poissonMPPKernel_of_bounds (ν := ν) z₀
          (hy k) (hε k) (hyε k) (hyC k)
      Tendsto (fun k => InformationTheory.klDiv (μ k) μ₀ +
          ∫⁻ ω, (∫⁻ p in Ioi (seqTime 0 ω) ×ˢ univ,
            ENNReal.ofReal (InformationTheory.klFun (mppPredFactor (y k) ω p).toReal)
              ∂(ennvolume.prod ν))
          ∂mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y k n)) (μ k)) atTop
        (𝓝 (InformationTheory.klDiv Q (mppLaw (poissonMPPKernel ν z₀) μ₀))) ∧
      Tendsto (fun k => ∫ ω, |((mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y k n))
            (μ k)).rnDeriv (mppLaw (poissonMPPKernel ν z₀) μ₀) ω).toReal -
          (Q.rnDeriv (mppLaw (poissonMPPKernel ν z₀) μ₀) ω).toReal|
          ∂mppLaw (poissonMPPKernel ν z₀) μ₀) atTop (𝓝 0) := by
  set P := mppLaw (poissonMPPKernel ν z₀) μ₀ with hPdef
  set f : ℕ → (ℕ → ℝ≥0∞ × E) → ℝ := fun k ω =>
    Real.log (max (min (Q.rnDeriv P ω).toReal (k + 1)) ((k : ℝ) + 1)⁻¹) with hfdef
  have hfmeas : ∀ k, Measurable (f k) := fun k =>
    ((((Q.measurable_rnDeriv P).ennreal_toReal).min measurable_const).max measurable_const).log
  choose μ hμ y hy ε C hε hyε hyC hQk using fun k =>
    exists_integral_sub_toReal_klDiv_sub_lintegral_klFun_eq_log_integral_exp (ν := ν) z₀ μ₀
      (hfmeas k) (fun ω => abs_log_max_min_le _ k)
  refine ⟨μ, hμ, y, hy, ε, C, hε, hyε, hyC, ?_⟩
  have _ := fun k =>
    isMarkovKernel_girsanovKernel_poissonMPPKernel_of_bounds (ν := ν) z₀
      (hy k) (hε k) (hyε k) (hyC k)
  obtain ⟨h1, h2⟩ := tendsto_klDiv_tilted_log_max_min (Q := Q) (P := P) hKL
  refine ⟨?_, ?_⟩
  · refine h1.congr fun k => ?_
    rw [← klDiv_mppLaw_girsanovKernel_poissonMPPKernel_eq_add z₀ (hy k) (hε k) (hyε k) (hyC k),
      (hQk k).1]
  · refine h2.congr fun k => ?_
    rw [(hQk k).1]

end Poisson

end ProbabilityTheory.MarkedPointProcess
