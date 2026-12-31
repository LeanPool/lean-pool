/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import LeanPool.StochasticAnalysisToolkit.DoleansMeasure
public import LeanPool.StochasticAnalysisToolkit.Projection
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Process.LevelLocalizer

/-!
# Doléans measures and optional projections (Jacod 1979, 1.33(iii) and 1.46)

J. Jacod, *Calcul stochastique et problèmes de martingales*, Lecture Notes in Mathematics 714,
Springer (1979), doi:10.1007/BFb0064907, for real-valued processes indexed by `ℝ≥0`:

* Theorem 1.33 (p. 15), condition (iii), necessity, optional case: the Doléans measure
  $`M^P_A`$ of an increasing process `A` satisfies $`M^P_A(X)=M^P_A(Y)`$ for every optional
  projection `Y` of `X`;
* Proposition 1.46 (p. 21): for $`A\in\mathcal A^+_{\mathrm{loc}}`$, a nonnegative
  $`M\in\mathcal M`$ and a stopping time `T`, $`E(M_TA_T)=E\int_{[0,T]}M_s\,dA_s`$.

## Method

Jacod obtains 1.46 from 1.23 and 1.33, and refers to Dellacherie for 1.33. Here both come from
the change of time. For $`A\in\mathcal V^+`$ let $`\tau_s=\inf\lbrace t:A_t\ge s\rbrace`$, Mathlib's
`hittingAfter A (Ici s) 0`; it is a stopping time with $`\lbrace\tau_s\le t\rbrace=\lbrace
A_t\ge s\rbrace`$ (Tau Ceti's `MeasureTheory.Adapted.isStoppingTime_hittingAfter_Ici_of_monotone`).
The Stieltjes measure $`dA(\omega)`$ is the image of Lebesgue measure on the levels
$`s\in(0,\infty)`$ reached by $`A(\omega)`$ under $`s\mapsto\tau_s(\omega)`$, hence
$`M^P_A(X)=\int_0^\infty E(X_{\tau_s};\tau_s<\infty)\,ds`$. So $`M^P_A(X)`$ depends on `X` only
through the expectations of its values at stopping times, which an optional projection
preserves, and which optional sampling (Jacod's 1.18) computes for a martingale. This route
needs no usual condition and no section theorem.

## Conventions

* As for `MeasureTheory.doleansMeasure`: one process with every path regular, sets of `ℝ≥0 × Ω`
  written time first, and Jacod's convention $`A_{0-}=0`$ (the pathwise measure
  `MeasureTheory.pathStieltjesMeasure A ω` has the atom $`A_0(\omega)`$ at `0`).
* The value of `X` at a random time `T` is `MeasureTheory.stoppedValueTerminal X 0 T`, `0` on
  `{T = ∞}`. For $`M\in\mathcal M`$, $`M_T`$ is `stoppedValueTerminal M (ℱ.limitProcess M P) T`,
  the terminal variable $`M_\infty`$ on `{T = ∞}`; for an increasing `A`, $`A_T`$ is $`A_\infty`$
  there: $`\sup_tA_t`$ in $`[0,\infty]`$ in the nonnegative statements, and the real supremum
  `⨆ t, A t ω` (`0` for an unbounded path, a null event when $`E(A_\infty)<\infty`$) in the real
  ones. $`\int_{[0,T]}M_s\,dA_s`$ integrates over `{t | ↑t ≤ T ω}`.

## Main results

* `MeasureTheory.IsIncreasingProcess.pathStieltjesMeasure_eq_map_hittingAfter` and
  `MeasureTheory.IsIncreasingProcess.doleansMeasure_eq_map_hittingAfter`: the change of time, for
  $`dA(\omega)`$ and for $`M^P_A`$; `lintegral_doleansMeasure_eq_lintegral_hittingAfter` and
  `integral_doleansMeasure_eq_integral_hittingAfter` in the same namespace:
  $`M^P_A(X)=\int_0^\infty E(X_{\tau_s};\tau_s<\infty)\,ds`$.
* `MeasureTheory.IsIncreasingProcess.lintegral_doleansMeasure_eq_of_forall_isStoppingTime` and
  `MeasureTheory.IsIncreasingProcess.integral_doleansMeasure_eq_of_forall_isStoppingTime`: two
  processes with the same expectation at every stopping time have the same Doléans integral.
* `MeasureTheory.IsIncreasingProcess.integral_doleansMeasure`: (1.32) for integrable `X`.
* **1.33(iii)**: `MeasureTheory.IsOptionalProjection.integral_doleansMeasure_eq`, for
  $`A\in\mathcal V^+`$, a measurable `X` integrable for $`M^P_A`$ and any optional projection `Y`
  of `X` (which is integrable, `MeasureTheory.IsOptionalProjection.integrable_doleansMeasure`);
  `MeasureTheory.IsOptionalProjection.integral_doleansMeasure_eq_of_abs_le`, for
  $`A\in\mathcal A^+`$ and a bounded `X`. The projection is one in the sense of
  `MeasureTheory.IsOptionalProjection`, with Mathlib's conditional expectation (`0` for a
  non-integrable variable): it is Jacod's $`{}^oX`$ when every
  $`X_T\mathbf 1_{\lbrace T<\infty\rbrace}`$ is integrable, for instance for a bounded `X`.
* **1.46**: `MeasureTheory.IsUniformlyIntegrableMartingale.lintegral_stoppedValueTerminal_mul_eq`,
  for a nonnegative $`M\in\mathcal M`$ and any $`A\in\mathcal V^+`$, in $`[0,\infty]`$; this
  contains Jacod's $`A\in\mathcal A^+_{\mathrm{loc}}`$, since no integrability of `A` is used.
  The case `T = ∞`: `lintegral_limitProcess_mul_eq`. For a bounded $`M\in\mathcal M`$ and
  $`A\in\mathcal A^+`$, the real identities `integral_stoppedValueTerminal_mul_eq` and
  `integral_limitProcess_mul_eq`, in the same namespace.

## What remains

* The sufficiency in Theorem 1.33 (a finite measure with (i)–(iii) is a Doléans measure,
  Dellacherie's IV T 41), in both cases. The necessity in the predictable case is in
  `LeanPool.StochasticAnalysisToolkit.DoleansPredictable`, in a form without projections.
* (iii) for nonnegative unbounded `X`: (iii) is stated here for any given projection, and
  optional projections are constructed for bounded `X` only, in
  `LeanPool.StochasticAnalysisToolkit.ProjectionExistence`. That module also proves the
  uniqueness of `A` given $`M^P_A`$ on the optional σ-field alone
  (`MeasureTheory.IsIntegrableIncreasingProcess.indist_of_doleansMeasure_optional_eq`).

## References

* J. Jacod, *Calcul stochastique et problèmes de martingales*, LNM 714, Springer (1979),
  doi:10.1007/BFb0064907, Theorem 1.33 (p. 15) and Proposition 1.46 (p. 21).
* C. Dellacherie, *Capacités et processus stochastiques*, Springer (1972).
* C. Dellacherie and P.-A. Meyer, *Probabilités et potentiel*, Hermann.
-/

@[expose] public section

open Filter Set Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace MeasureTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 m} {P : Measure Ω}
  {A B M : ℝ≥0 → Ω → ℝ}

/-! ### The value at a random time, `0` where the time is infinite -/

/-- The value of `X` at a random time `T`, with terminal value `0`, is Mathlib's
`stoppedValue X T` on `{T ≠ ⊤}` and `0` elsewhere. -/
theorem stoppedValueTerminal_zero_eq_indicator {E : Type*} [Zero E] (X : ℝ≥0 → Ω → E)
    (T : Ω → WithTop ℝ≥0) :
    stoppedValueTerminal X 0 T = {ω | T ω ≠ ⊤}.indicator (stoppedValue X T) := by
  funext ω
  by_cases h : T ω = ⊤
  · simp [stoppedValueTerminal_of_eq_top h, h]
  · simp [stoppedValueTerminal_of_ne_top h, h]

/-- The value of a jointly measurable process at a measurable random time, `0` where the time is
infinite, is measurable. -/
theorem measurable_stoppedValueTerminal_zero {E : Type*} [Zero E] [MeasurableSpace E]
    {X : ℝ≥0 → Ω → E} (hX : Measurable (uncurry X)) {T : Ω → WithTop ℝ≥0} (hT : Measurable T) :
    Measurable (stoppedValueTerminal X 0 T) := by
  rw [stoppedValueTerminal_zero_eq_indicator]
  exact (hX.comp (hT.untopA.prodMk measurable_id)).indicator
    (hT (measurableSet_singleton ⊤).compl)

/-! ### The change of time -/

namespace IsIncreasingProcess

variable (hA : IsIncreasingProcess ℱ A)
include hA

private theorem continuousWithinAt_Ici (ω : Ω) (s : ℝ≥0) :
    ContinuousWithinAt (A · ω) (Ici s) s :=
  continuousWithinAt_Ioi_iff_Ici.1 ((hA.isCadlag ω).isRightContinuous s)

/-- For $`A\in\mathcal V^+`$, the first time `A` reaches the level `s` is at most `t` iff
$`A_t\ge s`$ (Tau Ceti's `Monotone.hittingAfter_Ici_le_iff`). -/
theorem hittingAfter_Ici_le_coe_iff (s : ℝ) (t : ℝ≥0) (ω : Ω) :
    Function.hittingAfter (A · ω) (Ici s) 0 ≤ t ↔ s ≤ A t ω := by
  rw [(hA.monotone ω).hittingAfter_Ici_le_iff (hA.continuousWithinAt_Ici ω)]
  exact and_iff_right zero_le

/-- The first time `A` reaches a level is a stopping time, by Tau Ceti's
`MeasureTheory.Adapted.isStoppingTime_hittingAfter_Ici_of_monotone`. -/
private theorem isStoppingTime_hittingAfter_Ici (s : ℝ) :
    IsStoppingTime ℱ (fun ω ↦ Function.hittingAfter (A · ω) (Ici s) 0) :=
  hA.stronglyAdapted.adapted.isStoppingTime_hittingAfter_Ici_of_monotone
    (fun ω ↦ hA.continuousWithinAt_Ici ω) hA.monotone s 0

/-- The first time `A` reaches the level `s`, as a function of `(s, ω)`, is measurable. -/
private theorem measurable_hittingAfter_Ici :
    Measurable fun p : ℝ × Ω ↦ Function.hittingAfter (A · p.2) (Ici p.1) 0 := by
  refine measurable_of_Iic fun x ↦ ?_
  induction x using WithTop.recTopCoe with
  | top => simp
  | coe t =>
    simp_rw [preimage, mem_Iic, hA.hittingAfter_Ici_le_coe_iff]
    exact measurableSet_le measurable_fst
      (((hA.stronglyAdapted t).measurable.mono (ℱ.le t) le_rfl).comp measurable_snd)

/-- **The change of time**: the Stieltjes measure $`dA(\omega)`$ (with $`A_{0-}=0`$) is the image of
Lebesgue measure on `(0, ∞)` by $`s\mapsto\tau_s(\omega)`$, the first time `A` reaches `s`,
restricted to the levels that are reached. -/
theorem pathStieltjesMeasure_eq_map_hittingAfter (ω : Ω) :
    pathStieltjesMeasure A ω =
      (volume.restrict ({s : ℝ | Function.hittingAfter (A · ω) (Ici s) 0 ≠ ⊤} ∩ Ioi 0)).map
        fun s ↦ (Function.hittingAfter (A · ω) (Ici s) 0).untopA := by
  have hτ : Measurable fun s : ℝ ↦ (Function.hittingAfter (A · ω) (Ici s) 0).untopA :=
    (hA.measurable_hittingAfter_Ici.comp measurable_prodMk_right).untopA
  refine Measure.ext_of_generateFrom_of_iUnion _ (fun n : ℕ ↦ Iic (n : ℝ≥0))
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic ℝ≥0)) isPiSystem_Iic
    (iUnion_Iic_of_not_bddAbove_range (not_bddAbove_of_tendsto_atTop tendsto_natCast_atTop_atTop))
    (fun n ↦ ⟨n, rfl⟩) (fun n ↦ by rw [hA.pathStieltjesMeasure_Iic]; exact ENNReal.ofReal_ne_top) ?_
  rintro _ ⟨t, rfl⟩
  rw [hA.pathStieltjesMeasure_Iic, Measure.map_apply hτ measurableSet_Iic,
    Measure.restrict_apply (hτ measurableSet_Iic)]
  have hset : (fun s ↦ (Function.hittingAfter (A · ω) (Ici s) 0).untopA) ⁻¹' Iic t ∩
      ({s : ℝ | Function.hittingAfter (A · ω) (Ici s) 0 ≠ ⊤} ∩ Ioi 0) = Ioc 0 (A t ω) := by
    ext s
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_ofPred_eq, mem_Ioi, mem_Ioc,
      ← hA.hittingAfter_Ici_le_coe_iff s t ω]
    induction Function.hittingAfter (A · ω) (Ici s) 0 using WithTop.recTopCoe <;>
      simp only [WithTop.untopD_coe, ne_eq, WithTop.coe_ne_top, top_le_iff, WithTop.coe_le_coe,
        not_true_eq_false, not_false_eq_true, false_and, true_and, and_comm]
  rw [hset, Real.volume_Ioc, sub_zero]

/-- The set of `(s, ω)` such that `A(ω)` reaches the level `s`. -/
private theorem measurableSet_hittingAfter_Ici_ne_top :
    MeasurableSet {p : ℝ × Ω | Function.hittingAfter (A · p.2) (Ici p.1) 0 ≠ ⊤} :=
  hA.measurable_hittingAfter_Ici (measurableSet_singleton ⊤).compl

private theorem measurable_untopA_hittingAfter_Ici :
    Measurable fun p : ℝ × Ω ↦ ((Function.hittingAfter (A · p.2) (Ici p.1) 0).untopA, p.2) :=
  hA.measurable_hittingAfter_Ici.untopA.prodMk measurable_snd

/-- **The Doléans measure under the change of time**: $`M^P_A`$ is the image of the product of
Lebesgue measure on `(0, ∞)` and `P`, restricted to the pairs `(s, ω)` such that `A(ω)` reaches
`s`, by $`(s,\omega)\mapsto(\tau_s(\omega),\omega)`$, where $`\tau_s`$ is the first time `A`
reaches `s`. -/
theorem doleansMeasure_eq_map_hittingAfter [SFinite P] :
    doleansMeasure A P = ((((volume : Measure ℝ).restrict (Ioi 0)).prod P).restrict
      {p | Function.hittingAfter (A · p.2) (Ici p.1) 0 ≠ ⊤}).map
        fun p ↦ ((Function.hittingAfter (A · p.2) (Ici p.1) 0).untopA, p.2) := by
  have hG := hA.measurableSet_hittingAfter_Ici_ne_top
  have hΨ := hA.measurable_untopA_hittingAfter_Ici
  ext S hS
  rw [hA.doleansMeasure_apply hS, Measure.map_apply hΨ hS, Measure.restrict_apply (hΨ hS),
    Measure.prod_apply_symm ((hΨ hS).inter hG)]
  refine lintegral_congr fun ω ↦ ?_
  have hτ : Measurable fun s : ℝ ↦ (Function.hittingAfter (A · ω) (Ici s) 0).untopA :=
    (hA.measurable_hittingAfter_Ici.comp measurable_prodMk_right).untopA
  rw [hA.pathStieltjesMeasure_eq_map_hittingAfter ω, Measure.map_apply hτ
    (measurable_prodMk_right hS), Measure.restrict_apply (hτ (measurable_prodMk_right hS)),
    Measure.restrict_apply (((hΨ hS).inter hG).preimage measurable_prodMk_right), ← inter_assoc]
  rfl

omit hA in
/-- The value at the first time `A` reaches `s` of a process, `0` if the level is not reached,
in terms of the change of time. -/
private theorem stoppedValueTerminal_hittingAfter_Ici {E : Type*} [Zero E] (X : ℝ≥0 → Ω → E)
    (s : ℝ) (ω : Ω) :
    stoppedValueTerminal X 0 (fun ω ↦ Function.hittingAfter (A · ω) (Ici s) 0) ω =
      {p : ℝ × Ω | Function.hittingAfter (A · p.2) (Ici p.1) 0 ≠ ⊤}.indicator
        (uncurry X ∘ fun p ↦ ((Function.hittingAfter (A · p.2) (Ici p.1) 0).untopA, p.2)) (s, ω) :=
  congr_fun (stoppedValueTerminal_zero_eq_indicator X _) ω

/-- **Doléans measures by the change of time**:
$`M^P_A(X)=\int_0^\infty E(X_{\tau_s};\tau_s<\infty)\,ds`$ for every nonnegative `X`, where
$`\tau_s`$ is the first time `A` reaches `s`, a stopping time
(Tau Ceti's `MeasureTheory.Adapted.isStoppingTime_hittingAfter_Ici_of_monotone`). -/
theorem lintegral_doleansMeasure_eq_lintegral_hittingAfter [SFinite P] {X : ℝ≥0 → Ω → ℝ≥0∞}
    (hX : AEMeasurable (uncurry X) (doleansMeasure A P)) :
    ∫⁻ p, X p.1 p.2 ∂doleansMeasure A P =
      ∫⁻ s in Ioi 0, ∫⁻ ω,
        stoppedValueTerminal X 0 (fun ω ↦ Function.hittingAfter (A · ω) (Ici s) 0) ω ∂P := by
  have hG := hA.measurableSet_hittingAfter_Ici_ne_top
  have hΨ := hA.measurable_untopA_hittingAfter_Ici
  simp_rw [stoppedValueTerminal_hittingAfter_Ici (A := A)]
  rw [hA.doleansMeasure_eq_map_hittingAfter] at hX ⊢
  change ∫⁻ p, uncurry X p ∂_ = _
  rw [lintegral_map' hX hΨ.aemeasurable, ← lintegral_indicator hG]
  exact lintegral_prod _ ((aemeasurable_indicator_iff hG).2 (hX.comp_aemeasurable hΨ.aemeasurable))

/-- **Doléans measures by the change of time**, for an `X` integrable for $`M^P_A`$:
$`M^P_A(X)=\int_0^\infty E(X_{\tau_s};\tau_s<\infty)\,ds`$, where $`\tau_s`$ is the first time `A`
reaches `s`. -/
theorem integral_doleansMeasure_eq_integral_hittingAfter [SFinite P] {X : ℝ≥0 → Ω → ℝ}
    (hX : Integrable (uncurry X) (doleansMeasure A P)) :
    ∫ p, X p.1 p.2 ∂doleansMeasure A P =
      ∫ s in Ioi 0, ∫ ω,
        stoppedValueTerminal X 0 (fun ω ↦ Function.hittingAfter (A · ω) (Ici s) 0) ω ∂P := by
  have hG := hA.measurableSet_hittingAfter_Ici_ne_top
  have hΨ := hA.measurable_untopA_hittingAfter_Ici
  simp_rw [stoppedValueTerminal_hittingAfter_Ici (A := A)]
  rw [hA.doleansMeasure_eq_map_hittingAfter] at hX ⊢
  change ∫ p, uncurry X p ∂_ = _
  rw [integral_map hΨ.aemeasurable hX.aestronglyMeasurable, ← integral_indicator hG]
  exact integral_prod _
    (IntegrableOn.integrable_indicator ((integrable_map_measure hX.1 hΨ.aemeasurable).1 hX) hG)

/-- **Jacod (1.32)** for integrable processes: $`M^P_A(X)=E\int_{[0,\infty[}X_s\,dA_s`$ for every
`X` integrable for $`M^P_A`$. -/
theorem integral_doleansMeasure [SFinite P] {X : ℝ≥0 × Ω → ℝ}
    (hX : Integrable X (doleansMeasure A P)) :
    ∫ p, X p ∂doleansMeasure A P = ∫ ω, ∫ t, X (t, ω) ∂pathStieltjesMeasure A ω ∂P := by
  rw [hA.doleansMeasure_eq_map_compProd] at hX ⊢
  rw [integral_map measurable_swap.aemeasurable hX.aestronglyMeasurable]
  exact Measure.integral_compProd ((integrable_map_measure hX.1 measurable_swap.aemeasurable).1 hX)

/-- **The Doléans measure sees a process only through its stopping times**: if two nonnegative
processes `X` and `Y` have $`E(X_T;T<\infty)=E(Y_T;T<\infty)`$ for every stopping time `T`, then
$`M^P_A(X)=M^P_A(Y)`$. Only the first times `A` reaches a level are used. -/
theorem lintegral_doleansMeasure_eq_of_forall_isStoppingTime [SFinite P]
    {X Y : ℝ≥0 → Ω → ℝ≥0∞} (hX : AEMeasurable (uncurry X) (doleansMeasure A P))
    (hY : AEMeasurable (uncurry Y) (doleansMeasure A P))
    (h : ∀ T, IsStoppingTime ℱ T →
      ∫⁻ ω, stoppedValueTerminal X 0 T ω ∂P = ∫⁻ ω, stoppedValueTerminal Y 0 T ω ∂P) :
    ∫⁻ p, X p.1 p.2 ∂doleansMeasure A P = ∫⁻ p, Y p.1 p.2 ∂doleansMeasure A P := by
  rw [hA.lintegral_doleansMeasure_eq_lintegral_hittingAfter hX,
    hA.lintegral_doleansMeasure_eq_lintegral_hittingAfter hY]
  exact lintegral_congr fun s ↦ h _ (hA.isStoppingTime_hittingAfter_Ici s)

/-- **The Doléans measure sees a process only through its stopping times**: if two processes
`X` and `Y`, integrable for $`M^P_A`$, have $`E(X_T;T<\infty)=E(Y_T;T<\infty)`$ for every stopping
time `T`, then $`M^P_A(X)=M^P_A(Y)`$. -/
theorem integral_doleansMeasure_eq_of_forall_isStoppingTime [SFinite P] {X Y : ℝ≥0 → Ω → ℝ}
    (hX : Integrable (uncurry X) (doleansMeasure A P))
    (hY : Integrable (uncurry Y) (doleansMeasure A P))
    (h : ∀ T, IsStoppingTime ℱ T →
      ∫ ω, stoppedValueTerminal X 0 T ω ∂P = ∫ ω, stoppedValueTerminal Y 0 T ω ∂P) :
    ∫ p, X p.1 p.2 ∂doleansMeasure A P = ∫ p, Y p.1 p.2 ∂doleansMeasure A P := by
  rw [hA.integral_doleansMeasure_eq_integral_hittingAfter hX,
    hA.integral_doleansMeasure_eq_integral_hittingAfter hY]
  exact congr_arg _ (funext fun s ↦ h _ (hA.isStoppingTime_hittingAfter_Ici s))

end IsIncreasingProcess

/-! ### Optional projections: Jacod's 1.33(iii) -/

/-- The value at a random time of `G ∘ u`, with terminal variable `ζ = G ∘ ξ`. -/
private theorem stoppedValueTerminal_comp {E F : Type*} (G : E → F) (u : ℝ≥0 → Ω → E)
    (ξ : Ω → E) (ζ : Ω → F) (hζ : ∀ ω, G (ξ ω) = ζ ω) (T : Ω → WithTop ℝ≥0) :
    stoppedValueTerminal (fun t ω ↦ G (u t ω)) ζ T = fun ω ↦ G (stoppedValueTerminal u ξ T ω) := by
  funext ω
  cases h : T ω with
  | top => simp [stoppedValueTerminal_of_eq_top h, hζ]
  | coe t => simp [stoppedValueTerminal_of_eq_coe h]

namespace IsOptionalProjection

variable {X Y : ℝ≥0 → Ω → ℝ}

/-- An optional projection `Y` of a measurable process `X` integrable for the Doléans measure
$`M^P_A`$ of an element `A` of $`\mathcal V^+`$ is integrable for $`M^P_A`$: by the change of
time, $`M^P_A(\lvert Y\rvert)`$ is at most $`M^P_A(\lvert X\rvert)`$. -/
theorem integrable_doleansMeasure [IsFiniteMeasure P] (hA : IsIncreasingProcess ℱ A)
    (hXm : Measurable (uncurry X)) (hX : Integrable (uncurry X) (doleansMeasure A P))
    (hY : IsOptionalProjection ℱ P X Y) : Integrable (uncurry Y) (doleansMeasure A P) := by
  have hYm : Measurable (uncurry Y) := hY.measurable.mono ℱ.optional_le_prod le_rfl
  refine ⟨hYm.aestronglyMeasurable, lt_of_le_of_lt ?_ hX.2⟩
  have h := hA.lintegral_doleansMeasure_eq_lintegral_hittingAfter (P := P)
    (X := fun t ω ↦ ‖Y t ω‖ₑ) hYm.eNorm.aemeasurable
  have h' := hA.lintegral_doleansMeasure_eq_lintegral_hittingAfter (P := P)
    (X := fun t ω ↦ ‖X t ω‖ₑ) hXm.eNorm.aemeasurable
  refine h.trans_le (le_of_le_of_eq (lintegral_mono fun s ↦ ?_) h'.symm)
  have hT := hA.isStoppingTime_hittingAfter_Ici (ℱ := ℱ) s
  rw [stoppedValueTerminal_comp _ Y 0 0 fun _ ↦ eNorm_zero,
    stoppedValueTerminal_comp _ X 0 0 fun _ ↦ eNorm_zero,
    ← eLpNorm_one_eq_lintegral_eNorm
      (measurable_stoppedValueTerminal_zero hXm hT.measurable').aestronglyMeasurable]
  refine (lintegral_congr_ae ((hY.ae_eq_condExp hT).fun_comp (‖·‖ₑ))).trans_le ?_
  exact lintegral_eNorm_le_eLpNorm_one.trans (eLpNorm_condExp_le_eLpNorm _ le_rfl)

/-- **Jacod (1979), Theorem 1.33(iii), necessity, optional case**: for an element `A` of
$`\mathcal V^+`$ and a measurable process `X` integrable for its Doléans measure, every optional
projection `Y` of `X` has $`M^P_A(Y)=M^P_A(X)`$. No usual condition and no section theorem are
needed. -/
theorem integral_doleansMeasure_eq [IsFiniteMeasure P] (hA : IsIncreasingProcess ℱ A)
    (hXm : Measurable (uncurry X)) (hX : Integrable (uncurry X) (doleansMeasure A P))
    (hY : IsOptionalProjection ℱ P X Y) :
    ∫ p, Y p.1 p.2 ∂doleansMeasure A P = ∫ p, X p.1 p.2 ∂doleansMeasure A P :=
  hA.integral_doleansMeasure_eq_of_forall_isStoppingTime (hY.integrable_doleansMeasure hA hXm hX)
    hX fun T hT ↦ by
      rw [integral_congr_ae (hY.ae_eq_condExp hT), integral_condExp hT.measurableSpace_le]

/-- **Jacod (1979), Theorem 1.33(iii), necessity, optional case, for bounded processes**: for an
element `A` of $`\mathcal A^+`$ and a bounded measurable process `X`, every optional projection
`Y` of `X` has $`M^P_A(Y)=M^P_A(X)`$. -/
theorem integral_doleansMeasure_eq_of_abs_le [IsFiniteMeasure P]
    (hA : IsIntegrableIncreasingProcess ℱ A P) (hXm : Measurable (uncurry X)) {C : ℝ}
    (hC : ∀ t ω, |X t ω| ≤ C) (hY : IsOptionalProjection ℱ P X Y) :
    ∫ p, Y p.1 p.2 ∂doleansMeasure A P = ∫ p, X p.1 p.2 ∂doleansMeasure A P :=
  have := hA.isFiniteMeasure_doleansMeasure
  hY.integral_doleansMeasure_eq hA.toIsIncreasingProcess hXm
    (Integrable.of_bound hXm.aestronglyMeasurable C (ae_of_all _ fun p ↦ hC p.1 p.2))

end IsOptionalProjection

/-! ### Proposition 1.46 -/

/-- The value at `σ` of $`\mathbf 1_{[0,T]}(t)f_t`$ is $`f_\sigma`$ on
$`\lbrace\sigma<\infty,\sigma\le T\rbrace`$ and `0` elsewhere. -/
private theorem stoppedValueTerminal_indicator_le {E : Type*} [Zero E] (f : ℝ≥0 → Ω → E)
    (g : Ω → E) (T σ : Ω → WithTop ℝ≥0) :
    stoppedValueTerminal (fun t ω ↦ {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ T ω}.indicator
        (fun s ↦ f s ω) t) 0 σ =
      {ω | σ ω ≠ ⊤ ∧ σ ω ≤ T ω}.indicator (stoppedValueTerminal f g σ) := by
  funext ω
  cases h : σ ω with
  | top => simp [stoppedValueTerminal_of_eq_top h, h]
  | coe t =>
    simp only [indicator, mem_ofPred_eq, stoppedValueTerminal_of_eq_coe h, h, ne_eq,
      WithTop.coe_ne_top, not_false_eq_true, true_and]

/-- The value at a random time of a process constant in time. -/
private theorem stoppedValueTerminal_const_time {E : Type*} (ξ : Ω → E) (T : Ω → WithTop ℝ≥0) :
    stoppedValueTerminal (fun _ ω ↦ ξ ω) ξ T = ξ := by
  funext ω
  cases h : T ω with
  | top => simp [stoppedValueTerminal_of_eq_top h]
  | coe t => simp [stoppedValueTerminal_of_eq_coe h]

private theorem measurableSet_coe_le {T : Ω → WithTop ℝ≥0} (hT : IsStoppingTime ℱ T) :
    MeasurableSet {p : ℝ≥0 × Ω | (p.1 : WithTop ℝ≥0) ≤ T p.2} :=
  measurableSet_le (WithTop.measurable_coe.comp measurable_fst) (hT.measurable'.comp measurable_snd)

private theorem measurableSet_coe_le_apply (T : Ω → WithTop ℝ≥0) (ω : Ω) :
    MeasurableSet {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ T ω} :=
  measurableSet_le WithTop.measurable_coe measurable_const

namespace IsIncreasingProcess

variable (hA : IsIncreasingProcess ℱ A)
include hA

/-- The pathwise Stieltjes measure of `[0, T(ω)]` is $`A_T(\omega)`$, with
$`A_\infty=\sup_tA_t`$. -/
private theorem pathStieltjesMeasure_le (T : Ω → WithTop ℝ≥0) (ω : Ω) :
    pathStieltjesMeasure A ω {s | (s : WithTop ℝ≥0) ≤ T ω} =
      stoppedValueTerminal (fun t ω ↦ ENNReal.ofReal (A t ω))
        (fun ω ↦ ⨆ t, ENNReal.ofReal (A t ω)) T ω := by
  cases h : T ω with
  | top =>
    rw [stoppedValueTerminal_of_eq_top h, ← hA.pathStieltjesMeasure_univ]
    simp only [le_top, ofPred_true]
  | coe u =>
    rw [stoppedValueTerminal_of_eq_coe h, ← hA.pathStieltjesMeasure_Iic]
    simp only [WithTop.coe_le_coe]
    rfl

/-- The real pathwise Stieltjes measure of `[0, T(ω)]` is $`A_T(\omega)`$, with
$`A_\infty=\sup_tA_t`$ (`0` for an unbounded path, as both sides). -/
private theorem measureReal_pathStieltjesMeasure_le (T : Ω → WithTop ℝ≥0) (ω : Ω) :
    (pathStieltjesMeasure A ω).real {s | (s : WithTop ℝ≥0) ≤ T ω} =
      stoppedValueTerminal A (fun ω ↦ ⨆ t, A t ω) T ω := by
  rw [measureReal_def, hA.pathStieltjesMeasure_le]
  cases h : T ω with
  | top =>
    rw [stoppedValueTerminal_of_eq_top h, stoppedValueTerminal_of_eq_top h,
      ENNReal.toReal_iSup fun _ ↦ ENNReal.ofReal_ne_top]
    simp_rw [ENNReal.toReal_ofReal (hA.nonneg _ ω)]
  | coe u =>
    rw [stoppedValueTerminal_of_eq_coe h, stoppedValueTerminal_of_eq_coe h,
      ENNReal.toReal_ofReal (hA.nonneg u ω)]

/-- A property that holds `P`-almost surely holds $`M^P_A`$-almost everywhere. -/
private theorem ae_doleansMeasure {p : Ω → Prop} (h : ∀ᵐ ω ∂P, p ω) :
    ∀ᵐ q ∂doleansMeasure A P, p q.2 :=
  ae_iff.2 (hA.doleansMeasure_eq_zero_of_ae_forall_notMem (h.mono fun _ hω _ ht ↦ ht hω))

end IsIncreasingProcess

namespace IsUniformlyIntegrableMartingale

variable [IsFiniteMeasure P] (hM : IsUniformlyIntegrableMartingale M ℱ P)
include hM

/-- Optional sampling on $`\lbrace\sigma<\infty,\sigma\le T\rbrace`$:
$`E(M_\sigma;\sigma<\infty,\sigma\le T)=E(M_T;\sigma<\infty,\sigma\le T)`$. -/
private theorem setIntegral_stoppedValueTerminal_eq {σ T : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime ℱ σ) (hT : IsStoppingTime ℱ T) :
    ∫ ω in {ω | σ ω ≠ ⊤ ∧ σ ω ≤ T ω}, stoppedValueTerminal M (ℱ.limitProcess M P) σ ω ∂P =
      ∫ ω in {ω | σ ω ≠ ⊤ ∧ σ ω ≤ T ω}, stoppedValueTerminal M (ℱ.limitProcess M P) T ω ∂P := by
  have hle := hσ.measurableSet_le_stopping_time hT
  have hE : MeasurableSet[hσ.measurableSpace] {ω | σ ω ≠ ⊤ ∧ σ ω ≤ T ω} :=
    (hσ.measurable (measurableSet_singleton ⊤).compl).inter hle
  have h := (ae_restrict_iff' (hσ.measurableSpace_le _ hle)).1
    (hM.stoppedValueTerminal_ae_eq_condExp_restrict_le hσ hT)
  rw [setIntegral_congr_ae (hσ.measurableSpace_le _ hE) (h.mono fun ω h' hω ↦ h' hω.2),
    setIntegral_condExp hσ.measurableSpace_le (hM.integrable_stoppedValueTerminal hT) hE]

/-- If the paths of an element of $`\mathcal M`$ lie a.s. in a closed set, so do its values at
all random times. -/
private theorem ae_forall_stoppedValueTerminal_mem {S : Set ℝ} (hS : IsClosed S)
    (hMS : ∀ᵐ ω ∂P, ∀ t, M t ω ∈ S) :
    ∀ᵐ ω ∂P, ∀ T : Ω → WithTop ℝ≥0, stoppedValueTerminal M (ℱ.limitProcess M P) T ω ∈ S := by
  filter_upwards [hM.ae_tendsto_limitProcess, hMS] with ω hω hωS T
  cases h : T ω with
  | top =>
    rw [stoppedValueTerminal_of_eq_top h]
    exact hS.mem_of_tendsto hω (Eventually.of_forall hωS)
  | coe t =>
    rw [stoppedValueTerminal_of_eq_coe h]
    exact hωS t

omit [IsFiniteMeasure P] in
private theorem measurable_uncurry : Measurable (uncurry M) :=
  (ℱ.measurable_optional hM.martingale.stronglyAdapted.adapted hM.isCadlag).mono
    ℱ.optional_le_prod le_rfl

omit [IsFiniteMeasure P] in
private theorem measurable_stoppedValueTerminal' {T : Ω → WithTop ℝ≥0}
    (hT : IsStoppingTime ℱ T) : Measurable (stoppedValueTerminal M (ℱ.limitProcess M P) T) :=
  (hM.stronglyMeasurable_stoppedValueTerminal hT).measurable.mono hT.measurableSpace_le le_rfl

/-- The nonnegative processes $`\mathbf 1_{[0,T]}(t)M_t`$ and $`\mathbf 1_{[0,T]}(t)M_T`$ have the
same expectation at every stopping time. -/
private theorem lintegral_indicator_le_eq (hM0 : ∀ᵐ ω ∂P, ∀ t, 0 ≤ M t ω)
    {σ T : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ) (hT : IsStoppingTime ℱ T) :
    ∫⁻ ω, stoppedValueTerminal (fun t ω ↦ {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ T ω}.indicator
        (fun s ↦ ENNReal.ofReal (M s ω)) t) 0 σ ω ∂P =
      ∫⁻ ω, stoppedValueTerminal (fun t ω ↦ {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ T ω}.indicator
        (fun _ ↦ ENNReal.ofReal (stoppedValueTerminal M (ℱ.limitProcess M P) T ω)) t) 0 σ ω ∂P := by
  have hE : MeasurableSet {ω | σ ω ≠ ⊤ ∧ σ ω ≤ T ω} :=
    (hσ.measurable' (measurableSet_singleton ⊤).compl).inter
      (hσ.measurableSpace_le _ (hσ.measurableSet_le_stopping_time hT))
  have h0 := hM.ae_forall_stoppedValueTerminal_mem isClosed_Ici hM0
  rw [stoppedValueTerminal_indicator_le _ (fun ω ↦ ENNReal.ofReal (ℱ.limitProcess M P ω)),
    stoppedValueTerminal_indicator_le _ (fun ω ↦ ENNReal.ofReal
      (stoppedValueTerminal M (ℱ.limitProcess M P) T ω)),
    stoppedValueTerminal_comp ENNReal.ofReal _ _ _ fun _ ↦ rfl, stoppedValueTerminal_const_time,
    lintegral_indicator hE, lintegral_indicator hE,
    ← ofReal_integral_eq_lintegral_ofReal (hM.integrable_stoppedValueTerminal hσ).integrableOn
      (ae_restrict_of_ae (h0.mono fun ω h ↦ h σ)),
    ← ofReal_integral_eq_lintegral_ofReal (hM.integrable_stoppedValueTerminal hT).integrableOn
      (ae_restrict_of_ae (h0.mono fun ω h ↦ h T)), hM.setIntegral_stoppedValueTerminal_eq hσ hT]

/-- **Jacod (1979), Proposition 1.46**: for a nonnegative element `M` of $`\mathcal M`$, an
element `A` of $`\mathcal V^+`$ and a stopping time `T`,
$`E(M_TA_T)=E\int_{[0,T]}M_s\,dA_s`$ in $`[0,\infty]`$, with $`A_{0-}=0`$,
$`M_\infty`$ the terminal variable and $`A_\infty=\sup_tA_t`$ on $`\lbrace T=\infty\rbrace`$.
No integrability of `A` is needed, so this contains Jacod's statement for
$`A\in\mathcal A^+_{\mathrm{loc}}`$. -/
theorem lintegral_stoppedValueTerminal_mul_eq (hM0 : ∀ᵐ ω ∂P, ∀ t, 0 ≤ M t ω)
    (hA : IsIncreasingProcess ℱ A) {T : Ω → WithTop ℝ≥0} (hT : IsStoppingTime ℱ T) :
    ∫⁻ ω, ENNReal.ofReal (stoppedValueTerminal M (ℱ.limitProcess M P) T ω) *
        stoppedValueTerminal (fun t ω ↦ ENNReal.ofReal (A t ω))
          (fun ω ↦ ⨆ t, ENNReal.ofReal (A t ω)) T ω ∂P =
      ∫⁻ ω, ∫⁻ t in {t | (t : WithTop ℝ≥0) ≤ T ω}, ENNReal.ofReal (M t ω)
        ∂pathStieltjesMeasure A ω ∂P := by
  have hI := measurableSet_coe_le hT
  have hX : Measurable (uncurry fun t ω ↦ {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ T ω}.indicator
      (fun s ↦ ENNReal.ofReal (M s ω)) t) :=
    (ENNReal.measurable_ofReal.comp hM.measurable_uncurry).indicator hI
  have hY : Measurable (uncurry fun t ω ↦ {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ T ω}.indicator
      (fun _ ↦ ENNReal.ofReal (stoppedValueTerminal M (ℱ.limitProcess M P) T ω)) t) :=
    (ENNReal.measurable_ofReal.comp ((hM.measurable_stoppedValueTerminal' hT).comp
      measurable_snd)).indicator hI
  have h := hA.lintegral_doleansMeasure_eq_of_forall_isStoppingTime (P := P) hX.aemeasurable
    hY.aemeasurable fun σ hσ ↦ hM.lintegral_indicator_le_eq hM0 hσ hT
  calc _ = ∫⁻ ω, ∫⁻ t, {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ T ω}.indicator
          (fun _ ↦ ENNReal.ofReal (stoppedValueTerminal M (ℱ.limitProcess M P) T ω)) t
          ∂pathStieltjesMeasure A ω ∂P :=
        lintegral_congr fun ω ↦ by
          rw [lintegral_indicator_const (measurableSet_coe_le_apply T ω),
            hA.pathStieltjesMeasure_le]
    _ = _ := (hA.lintegral_doleansMeasure hY).symm
    _ = _ := h.symm
    _ = _ := hA.lintegral_doleansMeasure hX
    _ = _ := lintegral_congr fun ω ↦ lintegral_indicator (measurableSet_coe_le_apply T ω) _

/-- **Jacod (1979), Proposition 1.46 at `T = ∞`**: for a nonnegative element `M` of
$`\mathcal M`$ and an element `A` of $`\mathcal V^+`$, $`E(M_\infty A_\infty)=E\int M_s\,dA_s`$ in
$`[0,\infty]`$, with $`A_{0-}=0`$. -/
theorem lintegral_limitProcess_mul_eq (hM0 : ∀ᵐ ω ∂P, ∀ t, 0 ≤ M t ω)
    (hA : IsIncreasingProcess ℱ A) :
    ∫⁻ ω, ENNReal.ofReal (ℱ.limitProcess M P ω) * ⨆ t, ENNReal.ofReal (A t ω) ∂P =
      ∫⁻ ω, ∫⁻ t, ENNReal.ofReal (M t ω) ∂pathStieltjesMeasure A ω ∂P := by
  refine (hM.lintegral_stoppedValueTerminal_mul_eq hM0 hA (T := fun _ ↦ ⊤)
    fun _ ↦ by simp).trans (lintegral_congr fun ω ↦ ?_)
  simp only [le_top, ofPred_true, Measure.restrict_univ]

/-- The processes $`\mathbf 1_{[0,T]}(t)M_t`$ and $`\mathbf 1_{[0,T]}(t)M_T`$ have the same
expectation at every stopping time. -/
private theorem integral_indicator_le_eq {σ T : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ)
    (hT : IsStoppingTime ℱ T) :
    ∫ ω, stoppedValueTerminal (fun t ω ↦ {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ T ω}.indicator
        (fun s ↦ M s ω) t) 0 σ ω ∂P =
      ∫ ω, stoppedValueTerminal (fun t ω ↦ {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ T ω}.indicator
        (fun _ ↦ stoppedValueTerminal M (ℱ.limitProcess M P) T ω) t) 0 σ ω ∂P := by
  have hE : MeasurableSet {ω | σ ω ≠ ⊤ ∧ σ ω ≤ T ω} :=
    (hσ.measurable' (measurableSet_singleton ⊤).compl).inter
      (hσ.measurableSpace_le _ (hσ.measurableSet_le_stopping_time hT))
  rw [stoppedValueTerminal_indicator_le _ (ℱ.limitProcess M P),
    stoppedValueTerminal_indicator_le _ (stoppedValueTerminal M (ℱ.limitProcess M P) T),
    stoppedValueTerminal_const_time, integral_indicator hE, integral_indicator hE,
    hM.setIntegral_stoppedValueTerminal_eq hσ hT]

/-- **Jacod (1979), Proposition 1.46, bounded case**: for a bounded element `M` of
$`\mathcal M`$, an element `A` of $`\mathcal A^+`$ and a stopping time `T`,
$`E(M_TA_T)=E\int_{[0,T]}M_s\,dA_s`$, with $`A_{0-}=0`$, $`M_\infty`$ the terminal variable and
$`A_\infty=\sup_tA_t`$ on $`\lbrace T=\infty\rbrace`$. -/
theorem integral_stoppedValueTerminal_mul_eq {C : ℝ} (hMC : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ C)
    (hA : IsIntegrableIncreasingProcess ℱ A P) {T : Ω → WithTop ℝ≥0} (hT : IsStoppingTime ℱ T) :
    ∫ ω, stoppedValueTerminal M (ℱ.limitProcess M P) T ω *
        stoppedValueTerminal A (fun ω ↦ ⨆ t, A t ω) T ω ∂P =
      ∫ ω, ∫ t in {t | (t : WithTop ℝ≥0) ≤ T ω}, M t ω ∂pathStieltjesMeasure A ω ∂P := by
  have := hA.isFiniteMeasure_doleansMeasure
  have hA' := hA.toIsIncreasingProcess
  have hI := measurableSet_coe_le hT
  have hC := hA'.ae_doleansMeasure (hMC.and (hM.ae_forall_stoppedValueTerminal_mem isClosed_Icc
    (hMC.mono fun ω h t ↦ abs_le.1 (h t))))
  have hX : Integrable (uncurry fun t ω ↦ {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ T ω}.indicator
      (fun s ↦ M s ω) t) (doleansMeasure A P) :=
    Integrable.of_bound (hM.measurable_uncurry.indicator hI).aestronglyMeasurable C
      (hC.mono fun p hp ↦ (norm_indicator_le_norm_self (fun s ↦ M s p.2) p.1).trans (hp.1 p.1))
  have hY : Integrable (uncurry fun t ω ↦ {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ T ω}.indicator
      (fun _ ↦ stoppedValueTerminal M (ℱ.limitProcess M P) T ω) t) (doleansMeasure A P) :=
    Integrable.of_bound (((hM.measurable_stoppedValueTerminal' hT).comp
      measurable_snd).indicator hI).aestronglyMeasurable C
      (hC.mono fun p hp ↦ (norm_indicator_le_norm_self
        (fun _ ↦ stoppedValueTerminal M (ℱ.limitProcess M P) T p.2) p.1).trans (abs_le.2 (hp.2 T)))
  have h := hA'.integral_doleansMeasure_eq_of_forall_isStoppingTime hX hY
    fun σ hσ ↦ hM.integral_indicator_le_eq hσ hT
  calc _ = ∫ ω, ∫ t, {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ T ω}.indicator
          (fun _ ↦ stoppedValueTerminal M (ℱ.limitProcess M P) T ω) t
          ∂pathStieltjesMeasure A ω ∂P :=
        integral_congr_ae (ae_of_all _ fun ω ↦ by
          beta_reduce
          rw [integral_indicator (measurableSet_coe_le_apply T ω), setIntegral_const,
            hA'.measureReal_pathStieltjesMeasure_le, smul_eq_mul, mul_comm])
    _ = _ := (hA'.integral_doleansMeasure hY).symm
    _ = _ := h.symm
    _ = _ := hA'.integral_doleansMeasure hX
    _ = _ := integral_congr_ae (ae_of_all _ fun ω ↦
      integral_indicator (measurableSet_coe_le_apply T ω))

/-- **Jacod (1979), Proposition 1.46 at `T = ∞`, bounded case**: for a bounded element `M` of
$`\mathcal M`$ and an element `A` of $`\mathcal A^+`$, $`E(M_\infty A_\infty)=E\int M_s\,dA_s`$,
with $`A_{0-}=0`$ and $`A_\infty=\sup_tA_t`$. -/
theorem integral_limitProcess_mul_eq {C : ℝ} (hMC : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ C)
    (hA : IsIntegrableIncreasingProcess ℱ A P) :
    ∫ ω, ℱ.limitProcess M P ω * ⨆ t, A t ω ∂P =
      ∫ ω, ∫ t, M t ω ∂pathStieltjesMeasure A ω ∂P := by
  refine (hM.integral_stoppedValueTerminal_mul_eq hMC hA (T := fun _ ↦ ⊤)
    fun _ ↦ by simp).trans (integral_congr_ae (ae_of_all _ fun ω ↦ ?_))
  simp only [le_top, ofPred_true, Measure.restrict_univ]

end IsUniformlyIntegrableMartingale

end MeasureTheory
