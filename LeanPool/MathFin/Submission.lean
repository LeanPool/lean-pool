/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.MathFin.Models.Binomial.Market
public import LeanPool.MathFin.Models.ModelFree.RoperConverse
public import LeanPool.MathFin.Models.Rates.VasicekMarket
public import LeanPool.MathFin.Pricing.FTAP.MarketFTAP
public import LeanPool.MathFin.Risk.AcceptanceSet
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_noArbitrage_iff_exists_isPricingMeasure_of_finite.{u_1} :
    ∀ {Ω : Type u_1} {_mΩ : MeasurableSpace Ω} {M : MathFin.Market Unit Ω} {t : ℕ → NNReal}
      (ht : Monotone t) {N : ℕ} [Finite Ω] [Nonempty Ω] [MeasurableSingletonClass Ω]
      [MeasureTheory.IsFiniteMeasure M.P],
      (∀ (ω : Ω), 0 < (M.P : Set Ω → ENNReal) {ω}) →
        (M.NoArbitrage ht N ↔
          ∃ (Q : MeasureTheory.Measure Ω), (M.onGrid ht N).IsPricingMeasure (↑N : NNReal) Q) :=
  _root_.MathFin.Market.noArbitrage_iff_exists_isPricingMeasure_of_finite

public theorem problem_price_pay_eq_binomialPrice_of_isPricingMeasure :
    ∀ {u d ρ h : ℝ} {q : NNReal} {P Q : MeasureTheory.Measure (ℕ → Bool)} {S₀ : ℝ}
      {T : NNReal} {N : ℕ},
      0 < S₀ →
        MathFin.BinomialNoArb u d ρ →
          MathFin.crrUpProb u d ρ = (↑q : ℝ) →
            ∀ (hh : 0 < h),
              (↑T : ℝ) / h = (↑N : ℝ) →
                ∀ {a : MathFin.Contracts.Payoff Unit} {g : ℝ → ℝ},
                  (∀ (s : MathFin.Contracts.Scenario Unit),
                      MathFin.Contracts.Payoff.eval s a = g (s () T)) →
                    (MathFin.Contracts.Binomial.market P S₀ u d ρ
                            (LT.lt.le hh)).IsPricingMeasure
                        T Q →
                      (MathFin.Contracts.Binomial.market P S₀ u d ρ (LT.lt.le hh)).price Q
                          (MathFin.Contracts.Contract.pay T a) =
                        MathFin.binomialPrice u d ρ g N S₀ :=
  _root_.MathFin.Contracts.Binomial.price_pay_eq_binomialPrice_of_isPricingMeasure

public theorem problem_exists_market_of_isNormalizedCallPrice :
    ∀ {C : ℝ → ℝ},
      MathFin.IsNormalizedCallPrice C →
        ∃ (M : MathFin.Market Unit ℝ) (Q : MeasureTheory.Measure ℝ),
          (∀ (t : NNReal) (ω : ℝ), M.numeraire t ω = 1) ∧
            (∀ (ω : ℝ), 0 ≤ M.asset () 1 ω) ∧
              M.IsPricingMeasure 1 Q ∧
                M.price Q
                      (MathFin.Contracts.Contract.pay 1
                        (MathFin.Contracts.Payoff.obs () 1)) =
                    1 ∧
                  ∀ k > 0, M.price Q (MathFin.Contracts.europeanCall k 1) = C k :=
  _root_.MathFin.exists_market_of_isNormalizedCallPrice

public theorem problem_price_pay_vasicekMarket.{u_1} :
    ∀ {Ω : Type u_1} [_mΩ : MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
      {B : NNReal → Ω → ℝ} [MeasureTheory.IsProbabilityMeasure μ]
      (hB : ProbabilityTheory.IsPreBrownianReal B μ)
      (hBm : ∀ (s : NNReal), Measurable (B s)) (r₀ θ σ : ℝ) {κ : ℝ} (hκ : 0 < κ)
      (T : NNReal),
      (MathFin.Rates.vasicekMarket hB hBm r₀ θ σ hκ T).price μ
          (MathFin.Contracts.Contract.pay T (MathFin.Contracts.Payoff.const 1)) =
        MathFin.vasicekBondA θ σ κ (↑T : ℝ) *
          Real.exp (-(MathFin.vasicekBondB κ (↑T : ℝ) * r₀)) :=
  _root_.MathFin.Rates.price_pay_vasicekMarket

public theorem problem_coherentRisk_isLUB.{u_1} :
    ∀ {ι : Type u_1} [Fintype ι] [MeasurableSpace ι]
      [MeasurableSingletonClass ι] {P : MeasureTheory.Measure ι}
      [MeasureTheory.IsFiniteMeasure P] {ρ : (ι → ℝ) → ℝ},
      MathFin.IsCoherentRiskMeasure P ρ →
        ∀ (L : ι → ℝ),
          IsLUB ((fun (q : ι → ℝ) ↦ ∑ i : ι, q i * L i) '' MathFin.representingSet ρ) (ρ L) :=
  _root_.MathFin.coherentRisk_isLUB
