/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.OptionalSampling
public import LeanPool.StochasticAnalysisToolkit.JumpTimes
public import LeanPool.StochasticAnalysisToolkit.StrictPast
import Mathlib.Probability.Martingale.Convergence

/-!
# The jump of a uniformly integrable martingale at an announced time

Lemma 1.21 of J. Jacod, *Calcul stochastique et problèmes de martingales*, Lecture Notes in
Mathematics 714, Springer, 1979, doi:10.1007/BFb0064907: for `X` in the class $`\mathcal M`$ and a
predictable time `T`, the variable $`\Delta X_T\,\mathbf 1_{\lbrace T<\infty\rbrace}`$ is
integrable and $`E(\Delta X_T\mid\mathcal F_{T-})=0`$ almost surely on $`\lbrace0<T<\infty\rbrace`$.
It is proved here for times `T` announced at every `ω` by stopping times.

## Setting

* `X` is in $`\mathcal M`$ (`MeasureTheory.IsUniformlyIntegrableMartingale`), with terminal
  variable $`X_\infty`$ = `𝓕.limitProcess X μ`; the measure is finite.
* $`\Delta X_T\,\mathbf 1_{\lbrace T<\infty\rbrace}`$ is
  `stoppedValueTerminal (jumpProcess X) 0 T`: the jump $`\Delta X_t=X_t-X_{t-}`$ of
  `MeasureTheory.jumpProcess` (with Jacod's convention $`X_{0-}=0`$) at `t = T ω` where `T ω` is
  finite, and `0` on `{T = ∞}`. $`\mathcal F_{T-}`$ is `𝓕.strictPast T`.
* The left limit $`X_{T-}`$ is `stoppedValueTerminal (fun t ω ↦ leftLim (X · ω) t) X_∞ T`, equal
  to $`X_\infty`$ on `{T = ∞}`; only its values on `{0 < T}` matter here.
* `T` is announced at every `ω` by stopping times (Tau Ceti's `TauCeti.IsPredictableTime`), and
  the filtration is arbitrary: neither right continuity nor completeness is used. Passing to
  Jacod's predictable times (`MeasureTheory.IsPredictableTime`, definition (0.27)) needs the
  converse of his 1.9(b), which rests on the predictable section theorem (1.16); that theorem is
  not formalised, and the results that need it are not included.
* The conditional expectation is shown to vanish on `{0 < T}`, which contains Jacod's statement on
  `{0 < T < ∞}`; on `{T = ∞}` the variable is zero.

## Proof

Let `T n` announce `T`. Optional sampling (Jacod's 1.18) gives
$`X_{T_n}=E(X_\infty\mid\mathcal F_{T_n})`$; by Lévy's upward theorem and
$`\mathcal F_{T-}=\bigvee_n\mathcal F_{T_n}`$ (Jacod's 1.9(a),
`TauCeti.IsAnnouncingSequence.strictPast_eq_iSup`), $`X_{T_n}\to E(X_\infty\mid\mathcal F_{T-})`$
almost surely. On `{0 < T}` the times `T n` increase strictly to `T`, so $`X_{T_n}\to X_{T-}`$ along
every càdlàg path (to $`X_\infty`$ where `T = ∞`). Hence $`X_{T-}=E(X_\infty\mid\mathcal F_{T-})`$
on `{0 < T}`, while $`E(X_T\mid\mathcal F_{T-})=E(X_\infty\mid\mathcal F_{T-})`$ by optional
sampling and the tower property, since $`\mathcal F_{T-}\subset\mathcal F_T`$. On `{T = 0}` the
jump is $`X_0`$, which is integrable. Jacod's proof passes to the limit in
$`E(X_T-X_{T_n}\mid\mathcal F_{T_n})=0`$ instead; the two routes use the same ingredients.

## Main results

In the namespace `MeasureTheory.IsUniformlyIntegrableMartingale`:

* `ae_stoppedValueTerminal_leftLim_eq_condExp`: for an announced time `T`,
  $`X_{T-}=E(X_\infty\mid\mathcal F_{T-})`$ almost surely on `{0 < T}`.
* `integrable_stoppedValueTerminal_jumpProcess` and
  `ae_condExp_stoppedValueTerminal_jumpProcess_eq_zero`: **Lemma 1.21 for an announced time**.

## References

* J. Jacod, *Calcul stochastique et problèmes de martingales*, LNM 714, Springer (1979),
  doi:10.1007/BFb0064907, Proposition 1.9, Theorem 1.18 and Lemma 1.21.
-/

@[expose] public section

open Filter Set Function
open scoped NNReal ENNReal Topology

namespace MeasureTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
  {X : ℝ≥0 → Ω → ℝ} {σ : ℕ → Ω → WithTop ℝ≥0} {τ : Ω → WithTop ℝ≥0}

/-- The discrete filtration `n ↦ 𝓕_{σ n}` of an announcing sequence. -/
private def announcingFiltration (h : TauCeti.IsAnnouncingSequence 𝓕 σ τ) : Filtration ℕ m where
  seq n := (h.isStoppingTime n).measurableSpace
  mono' _ _ hij := (h.isStoppingTime _).measurableSpace_mono (h.isStoppingTime _)
    fun ω ↦ h.monotone ω hij
  le' n := (h.isStoppingTime n).measurableSpace_le

/-- Along a càdlàg path with limit `ξ ω` at infinity, the values at times `σ n ω` increasing
strictly to `τ ω` converge to the left limit at `τ ω`, or to `ξ ω` if `τ ω = ∞`. -/
private theorem tendsto_stoppedValueTerminal_of_lt {ξ : Ω → ℝ} {ω : Ω}
    (hc : IsCadlag (X · ω)) (hξ : Tendsto (X · ω) atTop (𝓝 (ξ ω)))
    (hlt : ∀ n, σ n ω < τ ω) (hσ : Tendsto (σ · ω) atTop (𝓝 (τ ω))) :
    Tendsto (fun n ↦ stoppedValueTerminal X ξ (σ n) ω) atTop
      (𝓝 (stoppedValueTerminal (fun t ω ↦ leftLim (X · ω) t) ξ τ ω)) := by
  set s : ℕ → ℝ≥0 := fun n ↦ (σ n ω).untop (hlt n).ne_top
  have hs (n : ℕ) : σ n ω = s n := (WithTop.coe_untop _ _).symm
  have hval (n : ℕ) : stoppedValueTerminal X ξ (σ n) ω = X (s n) ω :=
    stoppedValueTerminal_of_eq_coe (hs n)
  simp only [hval]
  simp only [hs] at hσ hlt
  cases hτ : τ ω with
  | top =>
    rw [stoppedValueTerminal_of_eq_top hτ]
    rw [hτ, WithTop.tendsto_nhds_top_iff] at hσ
    exact hξ.comp (tendsto_atTop.2 fun b ↦ (hσ b).mono fun n hn ↦ (WithTop.coe_lt_coe.1 hn).le)
  | coe t =>
    simp only [hτ, WithTop.coe_lt_coe] at hσ hlt
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨s 0, hlt 0⟩
    obtain ⟨l, hl⟩ := hc.tendsto_nhdsLT t
    rw [stoppedValueTerminal_of_eq_coe hτ, leftLim_eq_of_tendsto hl]
    exact hl.comp (tendsto_nhdsWithin_iff.2
      ⟨WithTop.isEmbedding_coe.tendsto_nhds_iff.2 hσ, Eventually.of_forall hlt⟩)

/-- On `{0 < τ}`, the jump at `τ` (zero where `τ = ∞`) is the value at `τ` minus the left limit
at `τ` (both equal to `ξ` where `τ = ∞`). -/
private theorem stoppedValueTerminal_jumpProcess_eq {ξ : Ω → ℝ} {ω : Ω} (hpos : 0 < τ ω) :
    stoppedValueTerminal (jumpProcess X) 0 τ ω = stoppedValueTerminal X ξ τ ω -
      stoppedValueTerminal (fun t ω ↦ leftLim (X · ω) t) ξ τ ω := by
  cases hτ : τ ω with
  | top => simp [stoppedValueTerminal_of_eq_top hτ]
  | coe t =>
    have ht : t ≠ 0 := by
      rintro rfl
      exact hpos.ne' hτ
    rw [stoppedValueTerminal_of_eq_coe hτ, stoppedValueTerminal_of_eq_coe hτ,
      stoppedValueTerminal_of_eq_coe hτ, jumpProcess_of_ne_zero X ht]

/-- On `{τ = 0}`, the jump at `τ` is `X 0`, by Jacod's convention $`X_{0-}=0`$. -/
private theorem stoppedValueTerminal_jumpProcess_of_not_pos {ω : Ω} (hpos : ¬0 < τ ω) :
    stoppedValueTerminal (jumpProcess X) 0 τ ω = X 0 ω := by
  have h0 : τ ω = ((0 : ℝ≥0) : WithTop ℝ≥0) := by
    rw [WithTop.coe_zero]
    exact nonpos_iff_eq_zero.1 (not_lt.1 hpos)
  rw [stoppedValueTerminal_of_eq_coe h0, jumpProcess_zero]

/-- The event `{0 < τ}` is strictly before `τ`. -/
private theorem measurableSet_strictPast_pos :
    MeasurableSet[𝓕.strictPast τ] {ω | 0 < τ ω} :=
  Filtration.measurable_strictPast 𝓕 τ measurableSet_Ioi

namespace IsUniformlyIntegrableMartingale

variable [IsFiniteMeasure μ]

/-- **The left limit at an announced time**: for `X` in $`\mathcal M`$ and a time `τ` announced
at every `ω` (Tau Ceti's `TauCeti.IsPredictableTime`),
$`X_{\tau-}=E(X_\infty\mid\mathcal F_{\tau-})`$ almost surely on `{0 < τ}`; the left limit is
$`X_\infty`$ where `τ = ∞`. The filtration is arbitrary.

This is the core of the proof of Lemma 1.21 of J. Jacod, *Calcul stochastique et problèmes de
martingales*, LNM 714, Springer 1979, doi:10.1007/BFb0064907. -/
theorem ae_stoppedValueTerminal_leftLim_eq_condExp (hX : IsUniformlyIntegrableMartingale X 𝓕 μ)
    (hτ : TauCeti.IsPredictableTime 𝓕 τ) :
    ∀ᵐ ω ∂μ, 0 < τ ω →
      stoppedValueTerminal (fun t ω ↦ leftLim (X · ω) t) (𝓕.limitProcess X μ) τ ω =
        μ[𝓕.limitProcess X μ | 𝓕.strictPast τ] ω := by
  obtain ⟨σ, h⟩ := TauCeti.isPredictableTime_iff.1 hτ
  set ξ := 𝓕.limitProcess X μ
  have hsup : ⨆ n, announcingFiltration h n = 𝓕.strictPast τ := h.strictPast_eq_iSup.symm
  have hlevy := tendsto_ae_condExp (μ := μ) (ℱ := announcingFiltration h) ξ
  rw [hsup] at hlevy
  have hsamp : ∀ᵐ ω ∂μ, ∀ n,
      stoppedValueTerminal X ξ (σ n) ω = μ[ξ | announcingFiltration h n] ω :=
    ae_all_iff.2 fun n ↦ hX.stoppedValueTerminal_ae_eq_condExp (h.isStoppingTime n)
  filter_upwards [hsamp, hlevy, hX.ae_tendsto_limitProcess] with ω hω hlev hlim hpos
  refine tendsto_nhds_unique (tendsto_stoppedValueTerminal_of_lt (hX.isCadlag ω) hlim
    (fun n ↦ h.lt n ω hpos) (h.tendsto ω)) ?_
  exact hlev.congr fun n ↦ (hω n).symm

/-- On `{0 < τ}`, the jump at an announced time is $`X_\tau-E(X_\infty\mid\mathcal F_{\tau-})`$
almost surely. -/
private theorem indicator_stoppedValueTerminal_jumpProcess_ae_eq
    (hX : IsUniformlyIntegrableMartingale X 𝓕 μ) (hτ : TauCeti.IsPredictableTime 𝓕 τ) :
    {ω | 0 < τ ω}.indicator (stoppedValueTerminal (jumpProcess X) 0 τ) =ᵐ[μ]
      {ω | 0 < τ ω}.indicator (stoppedValueTerminal X (𝓕.limitProcess X μ) τ -
        μ[𝓕.limitProcess X μ | 𝓕.strictPast τ]) := by
  filter_upwards [hX.ae_stoppedValueTerminal_leftLim_eq_condExp hτ] with ω hω
  by_cases hpos : 0 < τ ω
  · have hmem : ω ∈ {ω | 0 < τ ω} := hpos
    rw [indicator_of_mem hmem, indicator_of_mem hmem, Pi.sub_apply,
      stoppedValueTerminal_jumpProcess_eq (ξ := 𝓕.limitProcess X μ) hpos, hω hpos]
  · have hmem : ω ∉ {ω | 0 < τ ω} := hpos
    rw [indicator_of_notMem hmem, indicator_of_notMem hmem]

/-- **Lemma 1.21 of J. Jacod, *Calcul stochastique et problèmes de martingales*, LNM 714,
Springer 1979, doi:10.1007/BFb0064907, integrability, for an announced time**: for `X` in
$`\mathcal M`$ and a time `τ` announced at every `ω` (Tau Ceti's `TauCeti.IsPredictableTime`),
$`\Delta X_\tau\,\mathbf 1_{\lbrace\tau<\infty\rbrace}`$ is integrable. The filtration is
arbitrary. -/
theorem integrable_stoppedValueTerminal_jumpProcess (hX : IsUniformlyIntegrableMartingale X 𝓕 μ)
    (hτ : TauCeti.IsPredictableTime 𝓕 τ) :
    Integrable (stoppedValueTerminal (jumpProcess X) 0 τ) μ := by
  have hT := TauCeti.IsPredictableTime.isStoppingTime hτ
  have hA : MeasurableSet {ω | 0 < τ ω} := hT.strictPast_le _ measurableSet_strictPast_pos
  have hzero : {ω | 0 < τ ω}ᶜ.indicator (stoppedValueTerminal (jumpProcess X) 0 τ) =
      {ω | 0 < τ ω}ᶜ.indicator (X 0) :=
    indicator_congr fun ω hω ↦ stoppedValueTerminal_jumpProcess_of_not_pos hω
  rw [← indicator_self_add_compl {ω | 0 < τ ω} (stoppedValueTerminal (jumpProcess X) 0 τ),
    hzero]
  exact ((((hX.integrable_stoppedValueTerminal hT).sub integrable_condExp).indicator hA).congr
    (hX.indicator_stoppedValueTerminal_jumpProcess_ae_eq hτ).symm).add
    ((hX.martingale.integrable 0).indicator hA.compl)

/-- **Lemma 1.21 of J. Jacod, *Calcul stochastique et problèmes de martingales*, LNM 714,
Springer 1979, doi:10.1007/BFb0064907, for an announced time**: for `X` in $`\mathcal M`$ and a
time `τ` announced at every `ω` (Tau Ceti's `TauCeti.IsPredictableTime`),
$`E(\Delta X_\tau\,\mathbf 1_{\lbrace\tau<\infty\rbrace}\mid\mathcal F_{\tau-})=0`$ almost surely
on `{0 < τ}`, hence on Jacod's `{0 < τ < ∞}`. The filtration is arbitrary. -/
theorem ae_condExp_stoppedValueTerminal_jumpProcess_eq_zero
    (hX : IsUniformlyIntegrableMartingale X 𝓕 μ) (hτ : TauCeti.IsPredictableTime 𝓕 τ) :
    ∀ᵐ ω ∂μ, 0 < τ ω → μ[stoppedValueTerminal (jumpProcess X) 0 τ | 𝓕.strictPast τ] ω = 0 := by
  have hT := TauCeti.IsPredictableTime.isStoppingTime hτ
  have hAG : MeasurableSet[𝓕.strictPast τ] {ω | 0 < τ ω} := measurableSet_strictPast_pos
  have hXT := hX.integrable_stoppedValueTerminal hT
  -- `E(X_τ | 𝓕_{τ-}) = E(X_∞ | 𝓕_{τ-})`, by optional sampling and the tower property.
  have htower : μ[stoppedValueTerminal X (𝓕.limitProcess X μ) τ | 𝓕.strictPast τ] =ᵐ[μ]
      μ[𝓕.limitProcess X μ | 𝓕.strictPast τ] :=
    (condExp_congr_ae (hX.stoppedValueTerminal_ae_eq_condExp hT)).trans
      (condExp_condExp_of_le hT.strictPast_le_measurableSpace hT.measurableSpace_le)
  -- On `{0 < τ}`, `E(ΔX_τ | 𝓕_{τ-}) = E(X_τ - E(X_∞ | 𝓕_{τ-}) | 𝓕_{τ-}) = 0`.
  have hind : {ω | 0 < τ ω}.indicator
      (μ[stoppedValueTerminal (jumpProcess X) 0 τ | 𝓕.strictPast τ]) =ᵐ[μ]
      {ω | 0 < τ ω}.indicator (μ[stoppedValueTerminal X (𝓕.limitProcess X μ) τ -
        μ[𝓕.limitProcess X μ | 𝓕.strictPast τ] | 𝓕.strictPast τ]) :=
    (condExp_indicator (hX.integrable_stoppedValueTerminal_jumpProcess hτ) hAG).symm.trans <|
      (condExp_congr_ae (hX.indicator_stoppedValueTerminal_jumpProcess_ae_eq hτ)).trans
        (condExp_indicator (hXT.sub integrable_condExp) hAG)
  filter_upwards [hind, condExp_sub hXT integrable_condExp (𝓕.strictPast τ), htower]
    with ω hω hsub htow hpos
  rwa [indicator_of_mem (show ω ∈ {ω | 0 < τ ω} from hpos),
    indicator_of_mem (show ω ∈ {ω | 0 < τ ω} from hpos), hsub, Pi.sub_apply, htow,
    condExp_of_stronglyMeasurable hT.strictPast_le stronglyMeasurable_condExp
      integrable_condExp, sub_self] at hω

end IsUniformlyIntegrableMartingale

end MeasureTheory
