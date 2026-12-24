/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.Projection
public import LeanPool.StochasticAnalysisToolkit.LocalMartingale
import TauCeti.Probability.Process.Predictable.Basic

/-!
# The predictable projection of a uniformly integrable martingale (Jacod 1979, Corollary 1.29)

J. Jacod, *Calcul stochastique et problèmes de martingales*, Lecture Notes in Mathematics 714,
Springer (1979), doi:10.1007/BFb0064907, Corollary 1.29 (p. 15): for `X` in
$`\mathcal M_{\mathrm{loc}}`$, the predictable projection of `X` is
$`X_-+X_0\mathbf 1_{[\![0]\!]}`$ and that of its jump process $`\Delta X`$ is
$`X_0\mathbf 1_{[\![0]\!]}`$, with Jacod's convention $`X_{0-}=0`$. Jacod obtains it from Lemma
1.21 by localisation. This file proves it for `X` in the class $`\mathcal M`$, and its localised
form for `X` in $`\mathcal M_{\mathrm{loc}}`$.

## Setting

* `X` is in $`\mathcal M`$ (`MeasureTheory.IsUniformlyIntegrableMartingale`: a martingale with
  every path càdlàg and uniformly integrable values). The filtration is arbitrary, with no usual
  condition, and the measure is finite.
* The predictable projection is `MeasureTheory.IsPredictableProjection` (Jacod's Theorem 1.23),
  for the times announced at every `ω` (Tau Ceti's `TauCeti.IsPredictableTime`). Its definition
  does not ask `X` to be bounded, only the identity $`Y_T=E(X_T\mid\mathcal F_{T-})`$ with
  Mathlib's conditional expectation, which is `0` for a non-integrable variable. For `X` in
  $`\mathcal M`$ the variables $`X_T\mathbf 1_{\lbrace T<\infty\rbrace}`$
  (`MeasureTheory.IsUniformlyIntegrableMartingale.integrable_stoppedValueTerminal_zero`) and
  $`\Delta X_T\mathbf 1_{\lbrace T<\infty\rbrace}`$ (Lemma 1.21) are integrable, so these are
  genuine conditional expectations: the definition applies as it stands, and Jacod's extension
  (1.28) of the projection to all measurable processes is not needed.
* $`X_-+X_0\mathbf 1_{[\![0]\!]}`$ is the left-limit process `fun t ω ↦ leftLim (X · ω) t`, since
  Mathlib's left limit at `0` is `X 0` (`MeasureTheory.leftLim_eq_sub_jumpProcess_add_ite`), and
  $`X_0\mathbf 1_{[\![0]\!]}`$ is `fun t ω ↦ if t = 0 then X 0 ω else 0`. Values at `T` are
  `MeasureTheory.stoppedValueTerminal _ 0 T`, zero on `{T = ∞}`.
* Jacod's $`{}^pX`$ is the projection up to indistinguishability; its uniqueness uses the
  predictable section theorem (Jacod's 1.16), which is not formalised. What is proved is that the
  processes above are predictable projections, not that every predictable projection is
  indistinguishable from them.

## Main results

* `MeasureTheory.Adapted.isStronglyPredictable_leftLim`: the left-limit process of an adapted
  càdlàg process is predictable; `MeasureTheory.isStronglyPredictable_ite_eq_zero`: so is
  $`\xi\mathbf 1_{[\![0]\!]}`$ for an $`\mathcal F_0`$-measurable `ξ`.
* `MeasureTheory.IsUniformlyIntegrableMartingale.isPredictableProjection_leftLim` and
  `MeasureTheory.IsUniformlyIntegrableMartingale.isPredictableProjection_jumpProcess`:
  **Corollary 1.29 for `X` in $`\mathcal M`$**.
* `MeasureTheory.indicator_stoppedValueTerminal_leftLim_ae_eq_condExp`,
  `MeasureTheory.indicator_stoppedValueTerminal_ite_ae_eq_condExp_jumpProcess` and
  `MeasureTheory.exists_isLocalizingSequence_indicator_ae_eq_condExp`: the localised form, for
  `X` stopped in $`\mathcal M`$ and for `X` in $`\mathcal M_{\mathrm{loc}}`$.

## The class $`\mathcal M_{\mathrm{loc}}`$

For `X` in $`\mathcal M_{\mathrm{loc}}`$ (`ProbabilityTheory.LocallyStopped`, Jacod's 0.39) the
variable $`X_T`$ need not be integrable, so `MeasureTheory.IsPredictableProjection` is not
Jacod's statement there: that needs his projection (1.28) of a non-integrable process and the
generalised conditional expectation (0.14), neither of which is formalised. Moreover such an `X`
is adapted and càdlàg only up to a null set, while Mathlib's predictable σ-algebra ignores null
sets. What is proved is the localised identity: if $`X^S\in\mathcal M`$ for a stopping time
`S`, then at every announced time `T`,
$`\mathbf 1_{\lbrace T\le S\rbrace}X_{T-}=E(\mathbf 1_{\lbrace T\le S\rbrace}X_T\mid
\mathcal F_{T-})`$, with $`\lbrace T\le S\rbrace\in\mathcal F_{T-}`$ and an integrable right-hand
side, and likewise for $`\Delta X`$. Along a localising sequence $`\tau_n`$, which tends to `∞`
almost surely, the events $`\lbrace T\le\tau_n\rbrace`$ exhaust $`\lbrace T<\infty\rbrace`$ up to
a null set.

## Proof

The left-limit process is adapted, being $`X_t-\Delta X_t+X_0\mathbf 1_{\lbrace t=0\rbrace}`$
with $`\Delta X`$ progressive (`MeasureTheory.isProgressive_jumpProcess`), and left-continuous,
hence predictable by Tau Ceti's
`MeasureTheory.StronglyAdapted.isStronglyPredictable_of_isLeftContinuous`; so is
$`X_0\mathbf 1_{[\![0]\!]}`$. At an announced time `T`: on `{0 < T}` the identities are Lemma 1.21
(`MeasureTheory.IsUniformlyIntegrableMartingale.ae_stoppedValueTerminal_leftLim_eq_condExp` and
`MeasureTheory.IsUniformlyIntegrableMartingale.ae_condExp_stoppedValueTerminal_jumpProcess_eq_zero`)
with optional sampling and the tower property; on `{T = 0}`, an event of
$`\mathcal F_0\subset\mathcal F_{T-}`$, both $`X_T`$ and $`\Delta X_T`$ are the
$`\mathcal F_0`$-measurable $`X_0`$; on `{T = ∞}` both sides vanish. For the localisation, on
`{T ≤ S}` the paths of `X` and $`X^S`$ agree on `[0, T]`, hence so do their values and left
limits at `T`; $`\lbrace S<T\rbrace\in\mathcal F_{T-}`$ is
`MeasureTheory.IsStoppingTime.measurableSet_strictPast_inter_lt`.

## References

* J. Jacod, *Calcul stochastique et problèmes de martingales*, LNM 714, Springer (1979),
  doi:10.1007/BFb0064907, (0.14), (0.39), Lemma 1.21, Theorem 1.23, (1.28) and Corollary 1.29.
-/

@[expose] public section

open Filter Set Function
open scoped NNReal Topology

namespace MeasureTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
  {X : ℝ≥0 → Ω → ℝ} {S T : Ω → WithTop ℝ≥0}

/-- Jacod's process $`X_-+X_0\mathbf 1_{[\![0]\!]}`$, with his convention $`X_{0-}=0`$, is the
left-limit process `t ↦ leftLim (X · ω) t`: Mathlib's left limit at `0` is `X 0`. -/
theorem leftLim_eq_sub_jumpProcess_add_ite (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    leftLim (X · ω) t = X t ω - jumpProcess X t ω + if t = 0 then X 0 ω else 0 := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [jumpProcess_zero, leftLim_eq_of_isBot (a := (0 : ℝ≥0)) fun _ ↦ zero_le]
  · simp [jumpProcess_of_ne_zero X ht, ht]

/-- **The left-limit process of an adapted càdlàg process is predictable**, with
`X_{0-} = X_0`: it is adapted (its value at `t` is `X_t - ΔX_t`, plus `X_0` at `t = 0`) and
left-continuous. No usual condition is needed. -/
theorem Adapted.isStronglyPredictable_leftLim (hX : Adapted 𝓕 X)
    (hc : ∀ ω, IsCadlag (X · ω)) :
    IsStronglyPredictable 𝓕 fun t ω ↦ leftLim (X · ω) t := by
  have hJ := (isProgressive_jumpProcess hX hc).adapted
  refine StronglyAdapted.isStronglyPredictable_of_isLeftContinuous (fun t ↦ ?_) fun ω a ↦
    (continuousWithinAt_leftLim_Iic ((hc ω).tendsto_nhdsLT_leftLim a)).mono Iio_subset_Iic_self
  have h0 : Measurable[𝓕 t] fun ω ↦ if t = 0 then X 0 ω else 0 := by
    rcases eq_or_ne t 0 with rfl | ht
    · simpa using hX 0
    · simp [ht]
  simp_rw [leftLim_eq_sub_jumpProcess_add_ite X t]
  exact (((hX t).sub (hJ t)).add h0).stronglyMeasurable

/-- **The process $`\xi\mathbf 1_{[\![0]\!]}`$ is predictable** for an `𝓕 0`-measurable `ξ`: it
is adapted and left-continuous. -/
theorem isStronglyPredictable_ite_eq_zero {ξ : Ω → ℝ} (hξ : Measurable[𝓕 0] ξ) :
    IsStronglyPredictable 𝓕 fun t ω ↦ if t = 0 then ξ ω else 0 := by
  refine StronglyAdapted.isStronglyPredictable_of_isLeftContinuous (fun t ↦ ?_) fun ω a ↦ ?_
  · rcases eq_or_ne t 0 with rfl | ht
    · simpa using hξ.stronglyMeasurable
    · simpa [ht] using stronglyMeasurable_const
  · rcases eq_or_ne a 0 with rfl | ha
    · simp [ContinuousWithinAt]
    · exact continuousWithinAt_const.congr_of_eventuallyEq (eventually_nhdsWithin_of_eventually_nhds
        ((eventually_ne_nhds ha).mono fun _ h ↦ ite_eq_right h)) (ite_eq_right ha)

/-- On `{T = 0}`, the conditional expectation given `𝓕_{T-}` of an integrable variable equal
there to an integrable `𝓕 0`-measurable `Y` is `Y`. -/
private theorem ae_condExp_strictPast_eq_of_eq_zero [IsFiniteMeasure μ] (hT : IsStoppingTime 𝓕 T)
    {Z Y : Ω → ℝ} (hZ : Integrable Z μ) (hY : StronglyMeasurable[𝓕 0] Y) (hYi : Integrable Y μ)
    (hZY : ∀ ω, T ω = 0 → Z ω = Y ω) :
    ∀ᵐ ω ∂μ, T ω = 0 → μ[Z | 𝓕.strictPast T] ω = Y ω := by
  set A : Set Ω := {ω | T ω = 0}
  have hA0 : MeasurableSet[𝓕 0] A := hT.measurableSet_eq 0
  have hAG : MeasurableSet[𝓕.strictPast T] A := Filtration.le_strictPast 𝓕 T _ hA0
  have hYA : μ[A.indicator Y | 𝓕.strictPast T] = A.indicator Y :=
    condExp_of_stronglyMeasurable hT.strictPast_le
      ((hY.indicator hA0).mono (Filtration.le_strictPast 𝓕 T)) (hYi.indicator (𝓕.le 0 _ hA0))
  filter_upwards [condExp_indicator (m := 𝓕.strictPast T) hZ hAG] with ω hω (h0 : ω ∈ A)
  rwa [indicator_congr fun ω hω ↦ hZY ω hω, hYA, indicator_of_mem h0, indicator_of_mem h0,
    eq_comm] at hω

/-- The value at `T` of a process, zero on `{T = ∞}`, is that with terminal value `ξ` times the
indicator of `{T < ∞}`. -/
private theorem stoppedValueTerminal_zero_eq_indicator (X : ℝ≥0 → Ω → ℝ) (ξ : Ω → ℝ)
    (T : Ω → WithTop ℝ≥0) :
    stoppedValueTerminal X 0 T = {ω | T ω ≠ ⊤}.indicator (stoppedValueTerminal X ξ T) := by
  funext ω
  by_cases h : T ω = ⊤
  · simp [stoppedValueTerminal_of_eq_top h, h]
  · rw [indicator_of_mem h, stoppedValueTerminal_of_ne_top h, stoppedValueTerminal_of_ne_top h]

namespace IsUniformlyIntegrableMartingale

variable [IsFiniteMeasure μ] (hX : IsUniformlyIntegrableMartingale X 𝓕 μ)
include hX

/-- For `X` in $`\mathcal M`$ and a stopping time `T`, $`X_T\mathbf 1_{\lbrace T<\infty\rbrace}`$
is integrable: the conditional expectations in `MeasureTheory.IsPredictableProjection 𝓕 μ X`
are those of integrable variables. -/
theorem integrable_stoppedValueTerminal_zero (hT : IsStoppingTime 𝓕 T) :
    Integrable (stoppedValueTerminal X 0 T) μ := by
  rw [stoppedValueTerminal_zero_eq_indicator X (𝓕.limitProcess X μ)]
  exact (hX.integrable_stoppedValueTerminal hT).indicator
    (hT.measurableSpace_le _ (hT.measurable (measurableSet_singleton ⊤).compl))

/-- **Corollary 1.29 of J. Jacod, *Calcul stochastique et problèmes de martingales*, LNM 714,
Springer 1979, doi:10.1007/BFb0064907, for `X` in $`\mathcal M`$, first part**: the left-limit
process $`X_-+X_0\mathbf 1_{[\![0]\!]}`$ (`MeasureTheory.leftLim_eq_sub_jumpProcess_add_ite`)
is a predictable projection of `X`. The filtration is arbitrary and the measure finite. -/
theorem isPredictableProjection_leftLim :
    IsPredictableProjection 𝓕 μ X fun t ω ↦ leftLim (X · ω) t where
  measurable := (hX.martingale.stronglyAdapted.adapted.isStronglyPredictable_leftLim
    hX.isCadlag).measurable
  ae_eq_condExp T hT := by
    have hTs := TauCeti.IsPredictableTime.isStoppingTime hT
    set ξ := 𝓕.limitProcess X μ
    have hB : MeasurableSet[𝓕.strictPast T] {ω | T ω ≠ ⊤} :=
      Filtration.measurable_strictPast 𝓕 T (measurableSet_singleton ⊤).compl
    -- `E(X_T 1_{T<∞} | 𝓕_{T-}) = 1_{T<∞} E(X_∞ | 𝓕_{T-})`: optional sampling, tower property.
    have hW := (condExp_indicator (hX.integrable_stoppedValueTerminal hTs) hB).trans
      ((condExp_congr_ae (hX.stoppedValueTerminal_ae_eq_condExp hTs)).trans
        (condExp_condExp_of_le hTs.strictPast_le_measurableSpace hTs.measurableSpace_le)).indicator
    have h0 := ae_condExp_strictPast_eq_of_eq_zero hTs
      (hX.integrable_stoppedValueTerminal_zero hTs) (hX.martingale.stronglyAdapted 0)
      (hX.martingale.integrable 0) fun ω h ↦
        stoppedValueTerminal_of_eq_coe (h.trans WithTop.coe_zero.symm)
    rw [stoppedValueTerminal_zero_eq_indicator X ξ T] at h0 ⊢
    filter_upwards [hW, hX.ae_stoppedValueTerminal_leftLim_eq_condExp hT, h0] with ω h1 h2 h3
    rcases eq_zero_or_pos (T ω) with h | hpos
    · rw [h3 h, stoppedValueTerminal_of_eq_coe (h.trans WithTop.coe_zero.symm)]
      exact leftLim_eq_of_isBot fun _ ↦ zero_le
    rw [h1]
    by_cases htop : T ω = ⊤
    · rw [stoppedValueTerminal_of_eq_top htop, indicator_of_notMem (by simp [htop]), Pi.zero_apply]
    rw [indicator_of_mem htop, ← h2 hpos, stoppedValueTerminal_of_ne_top htop,
      stoppedValueTerminal_of_ne_top htop]

/-- **Corollary 1.29 of J. Jacod, *Calcul stochastique et problèmes de martingales*, LNM 714,
Springer 1979, doi:10.1007/BFb0064907, for `X` in $`\mathcal M`$, second part**: the process
$`X_0\mathbf 1_{[\![0]\!]}`$ is a predictable projection of the jump process
$`\Delta X`$ (`MeasureTheory.jumpProcess`, with $`X_{0-}=0`$). The filtration is arbitrary and
the measure finite. -/
theorem isPredictableProjection_jumpProcess :
    IsPredictableProjection 𝓕 μ (jumpProcess X) fun t ω ↦ if t = 0 then X 0 ω else 0 where
  measurable :=
    (isStronglyPredictable_ite_eq_zero (hX.martingale.stronglyAdapted 0).measurable).measurable
  ae_eq_condExp T hT := by
    have hTs := TauCeti.IsPredictableTime.isStoppingTime hT
    have h0 := ae_condExp_strictPast_eq_of_eq_zero hTs
      (hX.integrable_stoppedValueTerminal_jumpProcess hT) (hX.martingale.stronglyAdapted 0)
      (hX.martingale.integrable 0) fun ω h ↦ by
        rw [stoppedValueTerminal_of_eq_coe (h.trans WithTop.coe_zero.symm), jumpProcess_zero]
    filter_upwards [hX.ae_condExp_stoppedValueTerminal_jumpProcess_eq_zero hT, h0] with ω h1 h2
    rcases eq_zero_or_pos (T ω) with h | hpos
    · rw [h2 h, stoppedValueTerminal_of_eq_coe (h.trans WithTop.coe_zero.symm), ite_eq_left rfl]
    rw [h1 hpos]
    cases h : T ω with
    | top => exact stoppedValueTerminal_of_eq_top h
    | coe t => rw [stoppedValueTerminal_of_eq_coe h, ite_eq_right (by rintro rfl; simp [h] at hpos)]

end IsUniformlyIntegrableMartingale

/-! ### Localisation -/

/-- Two functions equal on `[0, t]` have the same left limit at `t`. -/
private theorem leftLim_congr_of_eqOn {f g : ℝ≥0 → ℝ} {t : ℝ≥0} (h : EqOn f g (Iic t)) :
    leftLim f t = leftLim g t := by
  by_cases hb : 𝓝[<] t = ⊥
  · rw [leftLim_eq_of_eq_bot f hb, leftLim_eq_of_eq_bot g hb, h self_mem_Iic]
  have : (𝓝[<] t).NeBot := ⟨hb⟩
  have he : f =ᶠ[𝓝[<] t] g :=
    eventually_nhdsWithin_of_forall fun s hs ↦ h (mem_Iic.2 (le_of_lt hs))
  by_cases hf : ∃ y, Tendsto f (𝓝[<] t) (𝓝 y)
  · obtain ⟨y, hy⟩ := hf
    rw [leftLim_eq_of_tendsto hy, leftLim_eq_of_tendsto (hy.congr' he)]
  · rw [leftLim_eq_of_not_tendsto f hf, leftLim_eq_of_not_tendsto g fun ⟨y, hy⟩ ↦
      hf ⟨y, hy.congr' he.symm⟩, h self_mem_Iic]

/-- If `V' = E(U' | G)` almost surely and `A ∈ G`, with `U = U'` and `V = V'` on `A`, then
`1_A V = E(1_A U | G)` almost surely. -/
private theorem indicator_ae_eq_condExp_indicator_of_eqOn {G : MeasurableSpace Ω} {A : Set Ω}
    (hA : MeasurableSet[G] A) {U U' V V' : Ω → ℝ} (hU' : Integrable U' μ)
    (hV' : V' =ᵐ[μ] μ[U' | G]) (hU : EqOn U U' A) (hV : EqOn V V' A) :
    A.indicator V =ᵐ[μ] μ[A.indicator U | G] := by
  rw [indicator_congr hV, indicator_congr hU]
  exact hV'.indicator.trans (condExp_indicator hU' hA).symm

/-- On `{T ≤ S}`, the value at `T` of a functional `F` of the path up to time `t` is the same for
a process and for the process stopped at `S`. -/
private theorem stoppedValueTerminal_of_le_of_eqOn {Y : ℝ≥0 → Ω → ℝ} {ω : Ω}
    {F : (ℝ≥0 → ℝ) → ℝ≥0 → ℝ}
    (hF : ∀ f g t, EqOn f g (Iic t) → F f t = F g t) (hω : T ω ≤ S ω) :
    stoppedValueTerminal (fun t ω ↦ F (stoppedProcess Y S · ω) t) 0 T ω =
      stoppedValueTerminal (fun t ω ↦ F (Y · ω) t) 0 T ω := by
  cases h : T ω with
  | top => rw [stoppedValueTerminal_of_eq_top h, stoppedValueTerminal_of_eq_top h]
  | coe t =>
    rw [stoppedValueTerminal_of_eq_coe h, stoppedValueTerminal_of_eq_coe h]
    refine hF _ _ t fun s hs ↦ stoppedProcess_eq_of_le ?_
    exact (WithTop.coe_le_coe.2 (mem_Iic.1 hs)).trans (h ▸ hω)

/-- The event `{T ≤ S}` is strictly before `T`, for a stopping time `S`. -/
private theorem measurableSet_strictPast_le (hS : IsStoppingTime 𝓕 S) :
    MeasurableSet[𝓕.strictPast T] {ω | T ω ≤ S ω} := by
  have h := hS.measurableSet_strictPast_inter_lt (τ := T) (@MeasurableSet.univ _ hS.measurableSpace)
  simpa only [univ_inter, compl_ofPred, not_lt] using h.compl

variable [IsFiniteMeasure μ]

/-- **Localisation of Corollary 1.29, first part**: if the process `X` stopped at a stopping
time `S` is in $`\mathcal M`$, then at every time `T` announced at every `ω`,
$`\mathbf 1_{\lbrace T\le S\rbrace}X_{T-}=E(\mathbf 1_{\lbrace T\le S\rbrace}X_T\mid
\mathcal F_{T-})`$ almost surely, with $`X_{0-}=X_0`$ and the values at `T` taken to be `0` on
`{T = ∞}`. The variable $`\mathbf 1_{\lbrace T\le S\rbrace}X_T`$ is integrable; `X` itself
need not be adapted or càdlàg. -/
theorem indicator_stoppedValueTerminal_leftLim_ae_eq_condExp (hS : IsStoppingTime 𝓕 S)
    (hXS : IsUniformlyIntegrableMartingale (stoppedProcess X S) 𝓕 μ)
    (hT : TauCeti.IsPredictableTime 𝓕 T) :
    {ω | T ω ≤ S ω}.indicator (stoppedValueTerminal (fun t ω ↦ leftLim (X · ω) t) 0 T) =ᵐ[μ]
      μ[{ω | T ω ≤ S ω}.indicator (stoppedValueTerminal X 0 T) | 𝓕.strictPast T] :=
  indicator_ae_eq_condExp_indicator_of_eqOn (measurableSet_strictPast_le hS)
    (hXS.integrable_stoppedValueTerminal_zero (TauCeti.IsPredictableTime.isStoppingTime hT))
    (hXS.isPredictableProjection_leftLim.ae_eq_condExp hT)
    (fun _ hω ↦ (stoppedValueTerminal_of_le_of_eqOn (F := fun f t ↦ f t)
      (fun _ _ _ h ↦ h self_mem_Iic) hω).symm)
    fun _ hω ↦ (stoppedValueTerminal_of_le_of_eqOn (fun _ _ _ ↦ leftLim_congr_of_eqOn) hω).symm

/-- **Localisation of Corollary 1.29, second part**: if the process `X` stopped at a stopping
time `S` is in $`\mathcal M`$, then at every time `T` announced at every `ω`,
$`\mathbf 1_{\lbrace T\le S\rbrace}X_0\mathbf 1_{\lbrace T=0\rbrace}=
E(\mathbf 1_{\lbrace T\le S\rbrace}\Delta X_T\mid\mathcal F_{T-})`$ almost surely, the jump
being taken to be `0` on `{T = ∞}`. -/
theorem indicator_stoppedValueTerminal_ite_ae_eq_condExp_jumpProcess (hS : IsStoppingTime 𝓕 S)
    (hXS : IsUniformlyIntegrableMartingale (stoppedProcess X S) 𝓕 μ)
    (hT : TauCeti.IsPredictableTime 𝓕 T) :
    {ω | T ω ≤ S ω}.indicator
        (stoppedValueTerminal (fun t ω ↦ if t = 0 then X 0 ω else 0) 0 T) =ᵐ[μ]
      μ[{ω | T ω ≤ S ω}.indicator (stoppedValueTerminal (jumpProcess X) 0 T) |
        𝓕.strictPast T] := by
  have hF : ∀ (f g : ℝ≥0 → ℝ) t, EqOn f g (Iic t) →
      f t - (if t = 0 then 0 else leftLim f t) = g t - (if t = 0 then 0 else leftLim g t) :=
    fun f g t h ↦ by rw [h self_mem_Iic, leftLim_congr_of_eqOn h]
  have hF0 : ∀ (f g : ℝ≥0 → ℝ) t, EqOn f g (Iic t) →
      (if t = 0 then f 0 else 0) = if t = 0 then g 0 else 0 :=
    fun f g t h ↦ by rw [h (mem_Iic.2 zero_le)]
  exact indicator_ae_eq_condExp_indicator_of_eqOn (measurableSet_strictPast_le hS)
    (hXS.integrable_stoppedValueTerminal_jumpProcess hT)
    (hXS.isPredictableProjection_jumpProcess.ae_eq_condExp hT)
    (fun _ hω ↦ (stoppedValueTerminal_of_le_of_eqOn (Y := X) hF hω).symm)
    fun _ hω ↦ (stoppedValueTerminal_of_le_of_eqOn (Y := X) hF0 hω).symm

/-- **Corollary 1.29 of J. Jacod, *Calcul stochastique et problèmes de martingales*, LNM 714,
Springer 1979, doi:10.1007/BFb0064907, for `X` in $`\mathcal M_{\mathrm{loc}}`$, localised**:
for `X` in Jacod's $`\mathcal M_{\mathrm{loc}}`$ there is a localising sequence `τ` such that,
for every `n` and every time `T` announced at every `ω`, almost surely
$`\mathbf 1_{\lbrace T\le\tau_n\rbrace}X_{T-}=E(\mathbf 1_{\lbrace T\le\tau_n\rbrace}X_T
\mid\mathcal F_{T-})`$ and $`\mathbf 1_{\lbrace T\le\tau_n\rbrace}X_0
\mathbf 1_{\lbrace T=0\rbrace}=E(\mathbf 1_{\lbrace T\le\tau_n\rbrace}\Delta X_T\mid
\mathcal F_{T-})`$. The events $`\lbrace T\le\tau_n\rbrace`$ are in $`\mathcal F_{T-}`$; as
`τ n → ∞` almost surely, by definition of a localising sequence, they cover
$`\lbrace T<\infty\rbrace`$ up to a null set. -/
theorem exists_isLocalizingSequence_indicator_ae_eq_condExp
    (hX : ProbabilityTheory.LocallyStopped (IsUniformlyIntegrableMartingale · 𝓕 μ) 𝓕 X μ) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, ProbabilityTheory.IsLocalizingSequence 𝓕 τ μ ∧
      ∀ n ⦃T : Ω → WithTop ℝ≥0⦄, TauCeti.IsPredictableTime 𝓕 T →
        {ω | T ω ≤ τ n ω}.indicator (stoppedValueTerminal (fun t ω ↦ leftLim (X · ω) t) 0 T)
            =ᵐ[μ] μ[{ω | T ω ≤ τ n ω}.indicator (stoppedValueTerminal X 0 T) | 𝓕.strictPast T] ∧
          {ω | T ω ≤ τ n ω}.indicator
              (stoppedValueTerminal (fun t ω ↦ if t = 0 then X 0 ω else 0) 0 T) =ᵐ[μ]
            μ[{ω | T ω ≤ τ n ω}.indicator (stoppedValueTerminal (jumpProcess X) 0 T) |
              𝓕.strictPast T] := by
  obtain ⟨τ, hτ, hXτ⟩ := hX
  exact ⟨τ, hτ, fun n _ hT ↦
    ⟨indicator_stoppedValueTerminal_leftLim_ae_eq_condExp (hτ.isStoppingTime n) (hXτ n) hT,
      indicator_stoppedValueTerminal_ite_ae_eq_condExp_jumpProcess (hτ.isStoppingTime n) (hXτ n)
        hT⟩⟩

end MeasureTheory
