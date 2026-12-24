/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.DoleansProjection
import TauCeti.Probability.Process.LevelLocalizer

/-!
# Doléans measures of predictable increasing processes (Jacod 1979, 1.33(iii))

J. Jacod, *Calcul stochastique et problèmes de martingales*, Lecture Notes in Mathematics 714,
Springer (1979), doi:10.1007/BFb0064907, Theorem 1.33 (p. 15), condition (iii), necessity,
predictable case, in projection-free form, for real-valued processes indexed by `ℝ≥0`: the
Doléans measure $`M^P_A`$ of a predictable increasing process `A` sees a process only through its
expectations at predictable times.

## Method

As for the optional case (`LeanPool.StochasticAnalysisToolkit.DoleansProjection`), by the change
of time: for $`A\in\mathcal V^+`$ and $`\tau_s=\inf\lbrace t:A_t\ge s\rbrace`$ (Mathlib's
`hittingAfter A (Ici s) 0`), $`M^P_A(X)=\int_0^\infty E(X_{\tau_s};\tau_s<\infty)\,ds`$
(`MeasureTheory.IsIncreasingProcess.lintegral_doleansMeasure_eq_lintegral_hittingAfter`). If `A`
is predictable, $`[\![0,\tau_s[\![=\lbrace A<s\rbrace`$ is predictable, so every $`\tau_s`$ is a
predictable time in Jacod's sense (0.27), with no usual condition and no début theorem.

## Conventions

As for `MeasureTheory.doleansMeasure`. The predictability of `A` is the measurability of
`uncurry A` for `MeasureTheory.Filtration.predictable`.

## Main results

* `MeasureTheory.IsIncreasingProcess.isPredictableTime_hittingAfter_Ici`: for a predictable
  $`A\in\mathcal V^+`$, the times $`\tau_s`$ are predictable.
* `MeasureTheory.IsIncreasingProcess.lintegral_doleansMeasure_eq_of_forall_isPredictableTime`
  and `integral_doleansMeasure_eq_of_forall_isPredictableTime` in the same namespace: for a
  predictable $`A\in\mathcal V^+`$, two processes with the same expectation at every predictable
  time have the same Doléans integral. No usual condition and no section theorem.

## What remains

To compare a process with its predictable projection (`MeasureTheory.IsPredictableProjection`,
defined with times announced at every `ω`) at the times $`\tau_s`$, these must be announced. For
a set of levels of positive measure $`\tau_s`$ is a jump time of `A`, and that such a predictable
time is announced is the converse of Jacod's 1.9(b), which rests on the predictable section
theorem (1.16). That theorem is not formalised, so the predictable half of (iii) for a given
projection, the uniqueness of a predictable `A` given $`M^P_A`$ on the predictable σ-field, and
Proposition 1.47 are not included; nor is the sufficiency in Theorem 1.33 (Dellacherie, IV T 41).

## References

* J. Jacod, *Calcul stochastique et problèmes de martingales*, LNM 714, Springer (1979),
  doi:10.1007/BFb0064907, Theorem 1.33 (p. 15).
* C. Dellacherie, *Capacités et processus stochastiques*, Springer (1972), IV T 41.
-/

@[expose] public section

open Filter Set Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace MeasureTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 m} {P : Measure Ω}
  {A : ℝ≥0 → Ω → ℝ}

/-! ### The levels of a predictable increasing process are reached at predictable times -/

namespace IsIncreasingProcess

variable (hA : IsIncreasingProcess ℱ A)
include hA

/-- The first time `A` reaches the level `s` is at most `t` iff $`A_t\ge s`$ (Tau Ceti's
`Monotone.hittingAfter_Ici_le_iff`). -/
private theorem hittingAfter_Ici_le_coe_iff (s : ℝ) (t : ℝ≥0) (ω : Ω) :
    hittingAfter A (Ici s) 0 ω ≤ t ↔ s ≤ A t ω := by
  rw [(hA.monotone ω).hittingAfter_Ici_le_iff fun u ↦
    continuousWithinAt_Ioi_iff_Ici.1 ((hA.isCadlag ω).isRightContinuous u)]
  exact and_iff_right zero_le

/-- **The levels of a predictable increasing process are reached at predictable times**: for a
predictable element `A` of $`\mathcal V^+`$, the first time $`\tau_s`$ that `A` reaches the level
`s` is a predictable time in Jacod's sense (0.27), since $`[\![0,\tau_s[\![`$ is the predictable
set $`\lbrace A<s\rbrace`$. No usual condition is needed. -/
theorem isPredictableTime_hittingAfter_Ici (hAp : Measurable[ℱ.predictable] (uncurry A))
    (s : ℝ) : IsPredictableTime ℱ (hittingAfter A (Ici s) 0) := by
  have he : {p : ℝ≥0 × Ω | (p.1 : WithTop ℝ≥0) < hittingAfter A (Ici s) 0 p.2} =
      {p | A p.1 p.2 < s} := by
    ext p
    simp only [mem_ofPred_eq, ← not_le, hA.hittingAfter_Ici_le_coe_iff]
  rw [IsPredictableTime, he]
  exact measurableSet_lt hAp measurable_const

/-- **The Doléans measure of a predictable increasing process sees a process only through its
predictable times**: for a predictable element `A` of $`\mathcal V^+`$, if two nonnegative
processes `X` and `Y` have $`E(X_T;T<\infty)=E(Y_T;T<\infty)`$ for every predictable time `T`
(Jacod's (0.27)), then $`M^P_A(X)=M^P_A(Y)`$. Only the first times `A` reaches a level are
used. -/
theorem lintegral_doleansMeasure_eq_of_forall_isPredictableTime [SFinite P]
    (hAp : Measurable[ℱ.predictable] (uncurry A)) {X Y : ℝ≥0 → Ω → ℝ≥0∞}
    (hX : AEMeasurable (uncurry X) (doleansMeasure A P))
    (hY : AEMeasurable (uncurry Y) (doleansMeasure A P))
    (h : ∀ T, IsPredictableTime ℱ T →
      ∫⁻ ω, stoppedValueTerminal X 0 T ω ∂P = ∫⁻ ω, stoppedValueTerminal Y 0 T ω ∂P) :
    ∫⁻ p, X p.1 p.2 ∂doleansMeasure A P = ∫⁻ p, Y p.1 p.2 ∂doleansMeasure A P := by
  rw [hA.lintegral_doleansMeasure_eq_lintegral_hittingAfter hX,
    hA.lintegral_doleansMeasure_eq_lintegral_hittingAfter hY]
  exact lintegral_congr fun s ↦ h _ (hA.isPredictableTime_hittingAfter_Ici hAp s)

/-- **The Doléans measure of a predictable increasing process sees a process only through its
predictable times**: for a predictable element `A` of $`\mathcal V^+`$, if two processes `X` and
`Y`, integrable for $`M^P_A`$, have $`E(X_T;T<\infty)=E(Y_T;T<\infty)`$ for every predictable time
`T`, then $`M^P_A(X)=M^P_A(Y)`$. -/
theorem integral_doleansMeasure_eq_of_forall_isPredictableTime [SFinite P]
    (hAp : Measurable[ℱ.predictable] (uncurry A)) {X Y : ℝ≥0 → Ω → ℝ}
    (hX : Integrable (uncurry X) (doleansMeasure A P))
    (hY : Integrable (uncurry Y) (doleansMeasure A P))
    (h : ∀ T, IsPredictableTime ℱ T →
      ∫ ω, stoppedValueTerminal X 0 T ω ∂P = ∫ ω, stoppedValueTerminal Y 0 T ω ∂P) :
    ∫ p, X p.1 p.2 ∂doleansMeasure A P = ∫ p, Y p.1 p.2 ∂doleansMeasure A P := by
  rw [hA.integral_doleansMeasure_eq_integral_hittingAfter hX,
    hA.integral_doleansMeasure_eq_integral_hittingAfter hY]
  exact congr_arg _ (funext fun s ↦ h _ (hA.isPredictableTime_hittingAfter_Ici hAp s))

end IsIncreasingProcess

end MeasureTheory
