/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import LeanPool.StochasticAnalysisToolkit.UniformlyIntegrable
import Mathlib.Probability.Martingale.OptionalStopping
import TauCeti.Probability.Martingale.ContinuousStopping
import TauCeti.Probability.Martingale.Convergence
import TauCeti.Probability.Process.Progressive

/-!
# Optional sampling at arbitrary stopping times

J. Jacod, *Calcul stochastique et problèmes de martingales*, Lecture Notes in Mathematics 714,
Springer (1979), doi:10.1007/BFb0064907, Theorem 1.18 (p. 12), after Meyer, VI T 13
(P.-A. Meyer, *Probabilités et potentiel*): let `X` be a supermartingale with
$`X_t\ge E(Y\mid\mathcal F_t)`$ for every `t`, for an integrable `Y`; for any two stopping times
`S`, `T`, the variables $`X_S`$ and $`X_T`$ are integrable and $`X_S\ge E(X_T\mid\mathcal F_S)`$ on
$`\{S\le T\}`$. Such an `X` has $`\sup_t E(X_t^-)<\infty`$, so it has a terminal variable
$`X_\infty`$ by Theorem 1.17, and $`X_S=X_\infty`$ on $`\{S=\infty\}`$. For an element of the class
$`\mathcal M`$ the inequality is an equality: $`X_S=E(X_\infty\mid\mathcal F_S)`$.

## Setting

* Time is `ℝ≥0` and stopping times take values in `WithTop ℝ≥0`. The filtration is arbitrary:
  neither right continuity nor completeness is assumed. The measure is finite.
* The value of a process at a possibly infinite time is `MeasureTheory.stoppedValueTerminal u ξ τ`:
  `u (τ ω) ω` where `τ ω` is finite and `ξ ω` where `τ ω = ⊤`. Mathlib's `stoppedValue` takes an
  arbitrary time instead on `{τ = ⊤}`. The terminal variable is Mathlib's `𝓕.limitProcess X μ`.
* Jacod's processes are càdlàg. Here the supermartingale is strongly progressive with almost surely
  right-continuous paths, as in Tau Ceti's bounded optional sampling for martingales; an adapted
  process with right-continuous paths is strongly progressive
  (`MeasureTheory.StronglyAdapted.isStronglyProgressive_of_isRightContinuous`).
* `Y` is not assumed integrable: Mathlib's conditional expectation of a non-integrable function is
  `0`, and the hypothesis then says that `X` is nonnegative, a case where the theorem also holds.
* The σ-algebra $`\mathcal F_\tau`$ is Mathlib's `IsStoppingTime.measurableSpace`, whose events are
  measurable for $`\mathcal F_\infty=\bigvee_t\mathcal F_t`$, as Jacod's.

## Main definitions

* `MeasureTheory.stoppedValueTerminal u ξ τ`: the value $`u_\tau`$, equal to `ξ` on `{τ = ⊤}`.

## Main results

* `MeasureTheory.IsUniformlyIntegrableMartingale.stoppedValueTerminal_ae_eq_condExp`: for `X` in
  $`\mathcal M`$ and any stopping time `τ`, $`X_\tau=E(X_\infty\mid\mathcal F_\tau)`$ almost surely;
  with `integrable_stoppedValueTerminal`, `stronglyMeasurable_stoppedValueTerminal` (measurability
  for $`\mathcal F_\tau`$), `integral_stoppedValueTerminal` ($`E(X_\tau)=E(X_0)`$),
  `stoppedValueTerminal_ae_eq_condExp_of_le` ($`X_\sigma=E(X_\tau\mid\mathcal F_\sigma)`$ if
  `σ ≤ τ`) and `stoppedValueTerminal_ae_eq_condExp_restrict_le` (the same on
  $`\{\sigma\le\tau\}`$ for any `σ`, `τ`: Theorem 1.18 for $`\mathcal M`$), in the same namespace.
* `MeasureTheory.stoppedValueTerminal_ae_eq_condExp_of_ae_eq_condExp`: the first identity for a
  strongly progressive, almost surely right-continuous process with $`X_t=E(\xi\mid\mathcal F_t)`$,
  for an integrable $`\mathcal F_\infty`$-measurable `ξ`.
* `MeasureTheory.Supermartingale.condExp_stoppedValue_ae_le_of_le_of_ae_isRightContinuous`: for a
  right-continuous supermartingale and stopping times `σ ≤ τ ≤ K`,
  $`E(X_\tau\mid\mathcal F_\sigma)\le X_\sigma`$, with integrability
  `MeasureTheory.Supermartingale.integrable_stoppedValue_of_le_const_of_ae_isRightContinuous`.
* `MeasureTheory.bddAbove_integral_negPart_of_condExp_le`: $`X_t\ge E(Y\mid\mathcal F_t)`$ implies
  $`\sup_t E(X_t^-)\le E\lvert Y\rvert`$.
* **Theorem 1.18**: `MeasureTheory.Supermartingale.integrable_stoppedValueTerminal_of_condExp_le`,
  `MeasureTheory.Supermartingale.condExp_stoppedValueTerminal_ae_le_of_le` (for `σ ≤ τ`) and
  `MeasureTheory.Supermartingale.condExp_stoppedValueTerminal_ae_le_restrict_le` (on
  $`\{\sigma\le\tau\}`$).

## Implementation notes

The bounded case samples the supermartingale on the grid of mesh `2⁻ⁿ` at the dyadic ceilings
(Tau Ceti's `TauCeti.dyadicCeilTime`) of the stopping times, where Mathlib's discrete optional
stopping `MeasureTheory.Submartingale.expected_stoppedValue_mono` applies, and lets `n → ∞` using
right continuity. At the ceilings `σₙ` of the smaller time,
$`E(X_{\sigma_m}\mid\mathcal F_{\sigma_n})\le X_{\sigma_n}`$ for `n ≥ m` passes to the limit by
Lévy's downward theorem (Tau Ceti's `MeasureTheory.tendsto_ae_condExp_iInf`); at the ceilings of
the larger time, Fatou's lemma applies above the minorant $`E(X_K\mid\mathcal F_{\tau_n})`$. The
unbounded case stops at `τ ∧ n` and applies Fatou's lemma above the minorant
$`E(Y\mid\mathcal F_{\tau\wedge n})`$, which converges by Lévy's upward theorem. No uniform
integrability of stopped values is needed.

## References

* J. Jacod, *Calcul stochastique et problèmes de martingales*, LNM 714, Springer (1979),
  doi:10.1007/BFb0064907, Theorem 1.18.
* P.-A. Meyer, *Probabilités et potentiel*, Hermann (1966), VI T 13.
-/

@[expose] public section

open Filter Set TopologicalSpace
open scoped NNReal ENNReal Topology

namespace MeasureTheory

section Definition

variable {Ω ι β : Type*}

/-- The value of a process `u` at a random time `τ` that may be infinite, with the terminal
variable `ξ` on `{τ = ⊤}`. -/
def stoppedValueTerminal (u : ι → Ω → β) (ξ : Ω → β) (τ : Ω → WithTop ι) : Ω → β :=
  fun ω ↦ WithTop.recTopCoe (motive := fun _ ↦ β) (ξ ω) (u · ω) (τ ω)

variable {u : ι → Ω → β} {ξ : Ω → β} {σ τ : Ω → WithTop ι} {ω : Ω}

/-- On `{τ = ⊤}`, the value is the terminal variable. -/
theorem stoppedValueTerminal_of_eq_top (h : τ ω = ⊤) : stoppedValueTerminal u ξ τ ω = ξ ω := by
  simp only [stoppedValueTerminal, h, WithTop.recTopCoe_top]

/-- At a finite time `t`, the value is `u t`. -/
theorem stoppedValueTerminal_of_eq_coe {t : ι} (h : τ ω = t) :
    stoppedValueTerminal u ξ τ ω = u t ω := by
  simp only [stoppedValueTerminal, h, WithTop.recTopCoe_coe]

/-- At a deterministic finite time `t`, the value is `u t`. -/
@[simp]
theorem stoppedValueTerminal_const (t : ι) : stoppedValueTerminal u ξ (fun _ ↦ t) = u t := rfl

/-- At the time `⊤`, the value is the terminal variable. -/
@[simp]
theorem stoppedValueTerminal_top : stoppedValueTerminal u ξ (fun _ ↦ ⊤) = ξ := rfl

/-- Where `τ` is finite, the value is Mathlib's `stoppedValue`. -/
theorem stoppedValueTerminal_of_ne_top [Nonempty ι] (h : τ ω ≠ ⊤) :
    stoppedValueTerminal u ξ τ ω = stoppedValue u τ ω := by
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 h
  simp [stoppedValueTerminal_of_eq_coe ht.symm, stoppedValue, ← ht]

/-- For a finite random time, the value is Mathlib's `stoppedValue`. -/
theorem stoppedValueTerminal_eq_stoppedValue [Nonempty ι] (h : ∀ ω, τ ω ≠ ⊤) :
    stoppedValueTerminal u ξ τ = stoppedValue u τ :=
  funext fun _ ↦ stoppedValueTerminal_of_ne_top (h _)

/-- Where `σ ≤ τ`, the value at `σ ∧ τ` is the value at `σ`. -/
theorem stoppedValueTerminal_min_of_le [LinearOrder ι] (h : σ ω ≤ τ ω) :
    stoppedValueTerminal u ξ (fun ω ↦ min (σ ω) (τ ω)) ω = stoppedValueTerminal u ξ σ ω := by
  simp only [stoppedValueTerminal, min_eq_left h]

/-- Where `τ ≤ i`, the value is that of Mathlib's `stoppedValue` at the bounded time `τ ∧ i`. -/
theorem stoppedValueTerminal_of_le [LinearOrder ι] [Nonempty ι] {i : ι} (h : τ ω ≤ i) :
    stoppedValueTerminal u ξ τ ω = stoppedValue u (fun ω ↦ min (τ ω) i) ω := by
  rw [stoppedValueTerminal_of_ne_top (ne_top_of_le_ne_top WithTop.coe_ne_top h), stoppedValue,
    stoppedValue, min_eq_left h]

end Definition

section Measurability

variable {Ω ι : Type*} {m : MeasurableSpace Ω} {τ : Ω → WithTop ι}

/-- An event of `⨆ i, f i` contained in `{τ = ⊤}` is in the σ-algebra of the stopping time `τ`. -/
theorem IsStoppingTime.measurableSet_of_subset_eq_top [Preorder ι] {f : Filtration ι m}
    (hτ : IsStoppingTime f τ) {s : Set Ω} (hs : MeasurableSet[⨆ i, f i] s)
    (hsτ : s ⊆ {ω | τ ω = ⊤}) : MeasurableSet[hτ.measurableSpace] s := by
  refine ⟨hs, fun i ↦ ?_⟩
  have : s ∩ {ω | τ ω ≤ i} = ∅ :=
    eq_empty_of_forall_notMem fun ω ⟨hω, hle⟩ ↦ by
      rw [mem_ofPred_eq, hsτ hω] at hle
      exact WithTop.not_top_le_coe i hle
  rw [this]
  exact @MeasurableSet.empty _ (f i)

variable [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
  {f : Filtration ι m}

/-- On `{τ = ⊤}`, conditioning on the σ-algebra of `τ` is conditioning on `⨆ i, f i`. -/
theorem condExp_stopping_time_ae_eq_restrict_eq_top {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hτ : IsStoppingTime f τ) (g : Ω → E) :
    μ[g | hτ.measurableSpace] =ᵐ[μ.restrict {ω | τ ω = ⊤}] μ[g | ⨆ i, f i] :=
  condExp_ae_eq_restrict_of_measurableSpace_eq_on hτ.measurableSpace_le (iSup_le f.le)
    (hτ.measurable (measurableSet_singleton ⊤)) fun _ ↦
      ⟨fun h ↦ hτ.measurableSpace_le' _ h,
        fun h ↦ hτ.measurableSet_of_subset_eq_top h inter_subset_left⟩

variable [MeasurableSpace ι] [BorelSpace ι] [Nonempty ι] {β : Type*} [TopologicalSpace β]
  [PseudoMetrizableSpace β] [MeasurableSpace β] [BorelSpace β] {u : ι → Ω → β} {ξ : Ω → β}

/-- The value at a stopping time `τ` of a progressively measurable process, with a terminal
variable measurable for `⨆ i, f i` on `{τ = ⊤}`, is measurable for the σ-algebra of `τ`. -/
theorem measurable_stoppedValueTerminal (hu : IsStronglyProgressive f u)
    (hξ : Measurable[⨆ i, f i] ξ) (hτ : IsStoppingTime f τ) :
    Measurable[hτ.measurableSpace] (stoppedValueTerminal u ξ τ) := by
  intro B hB
  have heq : stoppedValueTerminal u ξ τ ⁻¹' B =
      (stoppedValue u τ ⁻¹' B ∩ {ω | τ ω = ⊤}ᶜ) ∪ (ξ ⁻¹' B ∩ {ω | τ ω = ⊤}) := by
    ext ω
    by_cases h : τ ω = ⊤
    · simp [stoppedValueTerminal_of_eq_top h, h]
    · simp [stoppedValueTerminal_of_ne_top h, h]
  rw [heq]
  exact ((measurable_stoppedValue hu hτ hB).inter
    (hτ.measurable (measurableSet_singleton ⊤)).compl).union
      (hτ.measurableSet_of_subset_eq_top ((hξ hB).inter hτ.measurableSet_eq_top')
        inter_subset_right)

end Measurability

section ClosedMartingale

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → E} {ξ : Ω → E} {σ τ : Ω → WithTop ℝ≥0}

/-- **Optional sampling for a closed martingale**: if `X` is strongly progressive with almost
surely right-continuous paths and $`X_t=E(\xi\mid\mathcal F_t)`$ for all `t`, for an integrable
$`\mathcal F_\infty`$-measurable `ξ`, then $`X_\tau=E(\xi\mid\mathcal F_\tau)`$ almost surely for
every stopping time `τ`, with $`X_\tau=\xi`$ on $`\{\tau=\infty\}`$. -/
theorem stoppedValueTerminal_ae_eq_condExp_of_ae_eq_condExp (hprog : IsStronglyProgressive 𝓕 X)
    (hrc : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω)) (hξ : StronglyMeasurable[⨆ t, 𝓕 t] ξ)
    (hξi : Integrable ξ μ) (hXξ : ∀ t, X t =ᵐ[μ] μ[ξ | 𝓕 t]) (hτ : IsStoppingTime 𝓕 τ) :
    stoppedValueTerminal X ξ τ =ᵐ[μ] μ[ξ | hτ.measurableSpace] := by
  have hM : Martingale X 𝓕 μ :=
    (martingale_condExp ξ 𝓕 μ).congr hprog.stronglyAdapted fun t ↦ (hXξ t).symm
  -- On `{τ ≤ n}`: bounded optional sampling at `τ ∧ n`, then `X n = E(ξ | 𝓕 n)`.
  have hfin (n : ℕ) : ∀ᵐ ω ∂μ, τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0) →
      stoppedValueTerminal X ξ τ ω = μ[ξ | hτ.measurableSpace] ω := by
    have hτn := hτ.min_const (n : ℝ≥0)
    have hb (ω : Ω) : min (τ ω) (n : ℝ≥0) ≤ ((n : ℝ≥0) : WithTop ℝ≥0) := min_le_right _ _
    have h1 := (hM.stoppedValue_ae_eq_condExp_of_le_const_of_ae_isRightContinuous hprog hrc hτn
      hb).trans ((condExp_congr_ae (hXξ n)).trans
        (condExp_condExp_of_le (hτn.measurableSpace_le_of_le_const hb) (𝓕.le _)))
    have h2 := (ae_restrict_iff' (𝓕.le _ _ (hτ (n : ℝ≥0)))).1
      (condExp_min_stopping_time_ae_eq_restrict_le_const (f := ξ) (μ := μ) hτ (n : ℝ≥0))
    filter_upwards [h1, h2] with ω h1 h2 hle
    rw [stoppedValueTerminal_of_le hle, h1, h2 hle]
  have htop : ∀ᵐ ω ∂μ, τ ω = ⊤ →
      stoppedValueTerminal X ξ τ ω = μ[ξ | hτ.measurableSpace] ω := by
    have h := (ae_restrict_iff' hτ.measurableSet_eq_top).1
      (condExp_stopping_time_ae_eq_restrict_eq_top (μ := μ) hτ ξ)
    rw [condExp_of_stronglyMeasurable (iSup_le 𝓕.le) hξ hξi] at h
    filter_upwards [h] with ω h hω
    rw [stoppedValueTerminal_of_eq_top hω, h hω]
  filter_upwards [ae_all_iff.2 hfin, htop] with ω hfin htop
  cases hω : τ ω with
  | top => exact htop hω
  | coe t =>
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact hfin n (hω ▸ WithTop.coe_le_coe.2 hn)

/-- The value at a stopping time of a martingale closed by `ξ`, with `ξ` on `{τ = ⊤}`, is
integrable. -/
theorem integrable_stoppedValueTerminal_of_ae_eq_condExp (hprog : IsStronglyProgressive 𝓕 X)
    (hrc : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω)) (hξ : StronglyMeasurable[⨆ t, 𝓕 t] ξ)
    (hξi : Integrable ξ μ) (hXξ : ∀ t, X t =ᵐ[μ] μ[ξ | 𝓕 t]) (hτ : IsStoppingTime 𝓕 τ) :
    Integrable (stoppedValueTerminal X ξ τ) μ :=
  integrable_condExp.congr
    (stoppedValueTerminal_ae_eq_condExp_of_ae_eq_condExp hprog hrc hξ hξi hXξ hτ).symm

end ClosedMartingale

namespace IsUniformlyIntegrableMartingale

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ} {σ τ : Ω → WithTop ℝ≥0}
  (hX : IsUniformlyIntegrableMartingale X 𝓕 μ)
include hX

omit [IsFiniteMeasure μ] in
/-- An element of $`\mathcal M`$ is progressively measurable. -/
theorem isStronglyProgressive : IsStronglyProgressive 𝓕 X :=
  hX.martingale.stronglyAdapted.isStronglyProgressive_of_isRightContinuous
    fun ω ↦ (hX.isCadlag ω).isRightContinuous

/-- **Optional sampling in $`\mathcal M`$** (Jacod, Theorem 1.18 for $`\mathcal M`$): for every
stopping time `τ`, possibly infinite, $`X_\tau=E(X_\infty\mid\mathcal F_\tau)`$ almost surely,
with $`X_\tau=X_\infty`$ on $`\{\tau=\infty\}`$. -/
theorem stoppedValueTerminal_ae_eq_condExp (hτ : IsStoppingTime 𝓕 τ) :
    stoppedValueTerminal X (𝓕.limitProcess X μ) τ =ᵐ[μ]
      μ[𝓕.limitProcess X μ | hτ.measurableSpace] :=
  stoppedValueTerminal_ae_eq_condExp_of_ae_eq_condExp hX.isStronglyProgressive
    (ae_of_all μ fun ω ↦ (hX.isCadlag ω).isRightContinuous)
    Filtration.stronglyMeasurable_limitProcess hX.integrable_limitProcess
    hX.ae_eq_condExp_limitProcess hτ

/-- The value of an element of $`\mathcal M`$ at a stopping time is integrable. -/
theorem integrable_stoppedValueTerminal (hτ : IsStoppingTime 𝓕 τ) :
    Integrable (stoppedValueTerminal X (𝓕.limitProcess X μ) τ) μ :=
  integrable_condExp.congr (hX.stoppedValueTerminal_ae_eq_condExp hτ).symm

omit [IsFiniteMeasure μ] in
/-- The value of an element of $`\mathcal M`$ at a stopping time `τ` is measurable for
$`\mathcal F_\tau`$. -/
theorem stronglyMeasurable_stoppedValueTerminal (hτ : IsStoppingTime 𝓕 τ) :
    StronglyMeasurable[hτ.measurableSpace] (stoppedValueTerminal X (𝓕.limitProcess X μ) τ) :=
  (measurable_stoppedValueTerminal hX.isStronglyProgressive
    Filtration.stronglyMeasurable_limitProcess.measurable hτ).stronglyMeasurable

/-- The expectation of an element of $`\mathcal M`$ at a stopping time is its initial expectation,
$`E(X_\tau)=E(X_0)`$: the necessity in Jacod's Lemma 1.20. -/
theorem integral_stoppedValueTerminal (hτ : IsStoppingTime 𝓕 τ) :
    ∫ ω, stoppedValueTerminal X (𝓕.limitProcess X μ) τ ω ∂μ = ∫ ω, X 0 ω ∂μ := by
  rw [integral_congr_ae (hX.stoppedValueTerminal_ae_eq_condExp hτ),
    integral_condExp hτ.measurableSpace_le, integral_congr_ae (hX.ae_eq_condExp_limitProcess 0),
    integral_condExp (𝓕.le 0)]

/-- **Optional sampling in $`\mathcal M`$** between two ordered stopping times:
$`X_\sigma=E(X_\tau\mid\mathcal F_\sigma)`$ almost surely if `σ ≤ τ`. -/
theorem stoppedValueTerminal_ae_eq_condExp_of_le (hσ : IsStoppingTime 𝓕 σ)
    (hτ : IsStoppingTime 𝓕 τ) (hle : σ ≤ τ) :
    stoppedValueTerminal X (𝓕.limitProcess X μ) σ =ᵐ[μ]
      μ[stoppedValueTerminal X (𝓕.limitProcess X μ) τ | hσ.measurableSpace] :=
  (hX.stoppedValueTerminal_ae_eq_condExp hσ).trans
    ((condExp_condExp_of_le (hσ.measurableSpace_mono hτ hle) hτ.measurableSpace_le).symm.trans
      (condExp_congr_ae (hX.stoppedValueTerminal_ae_eq_condExp hτ).symm))

/-- **Jacod (1979), Theorem 1.18, for $`\mathcal M`$**: for any two stopping times `σ`, `τ`,
$`X_\sigma=E(X_\tau\mid\mathcal F_\sigma)`$ almost surely on $`\{\sigma\le\tau\}`$. -/
theorem stoppedValueTerminal_ae_eq_condExp_restrict_le (hσ : IsStoppingTime 𝓕 σ)
    (hτ : IsStoppingTime 𝓕 τ) :
    stoppedValueTerminal X (𝓕.limitProcess X μ) σ =ᵐ[μ.restrict {ω | σ ω ≤ τ ω}]
      μ[stoppedValueTerminal X (𝓕.limitProcess X μ) τ | hσ.measurableSpace] := by
  refine EventuallyEq.trans ?_ (condExp_min_stopping_time_ae_eq_restrict_le hσ hτ)
  rw [EventuallyEq,
    ae_restrict_iff' (hσ.measurableSpace_le _ (hσ.measurableSet_le_stopping_time hτ))]
  filter_upwards [hX.stoppedValueTerminal_ae_eq_condExp_of_le (hσ.min hτ) hτ
    fun _ ↦ min_le_right _ _] with ω h hle
  rw [← stoppedValueTerminal_min_of_le hle, h]

end IsUniformlyIntegrableMartingale

/-! ### Supermartingales -/

section Fatou

variable {Ω : Type*} {m : MeasurableSpace Ω} {ν : Measure Ω}

/-- **Fatou's lemma with a convergent minorant**: if `g n ≤ f n`, `f n → F` and `g n → G` almost
everywhere, `∫ g n → ∫ G` and eventually `∫ f n ≤ c`, then `F` is integrable and `∫ F ≤ c`. -/
private lemma integrable_and_integral_le_of_tendsto_of_ae_le {f g : ℕ → Ω → ℝ} {F G : Ω → ℝ} {c : ℝ}
    (hf : ∀ n, Integrable (f n) ν) (hg : ∀ n, Integrable (g n) ν) (hG : Integrable G ν)
    (hgf : ∀ n, g n ≤ᵐ[ν] f n) (hfF : ∀ᵐ ω ∂ν, Tendsto (f · ω) atTop (𝓝 (F ω)))
    (hgG : ∀ᵐ ω ∂ν, Tendsto (g · ω) atTop (𝓝 (G ω)))
    (hgi : Tendsto (fun n ↦ ∫ ω, g n ω ∂ν) atTop (𝓝 (∫ ω, G ω ∂ν)))
    (hc : ∀ᶠ n in atTop, ∫ ω, f n ω ∂ν ≤ c) : Integrable F ν ∧ ∫ ω, F ω ∂ν ≤ c := by
  have hFm : AEStronglyMeasurable F ν :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hf n).1) hfF
  have hnn (n : ℕ) : 0 ≤ᵐ[ν] f n - g n := (hgf n).mono fun ω h ↦ sub_nonneg.2 h
  have hFG : 0 ≤ᵐ[ν] F - G := by
    filter_upwards [hfF, hgG, ae_all_iff.2 hgf] with ω h₁ h₂ h₃
    exact ge_of_tendsto' (h₁.sub h₂) fun n ↦ sub_nonneg.2 (h₃ n)
  have hcG : 0 ≤ c - ∫ ω, G ω ∂ν := by
    refine ge_of_tendsto (tendsto_const_nhds.sub hgi) (hc.mono fun n hn ↦ ?_)
    have := integral_nonneg_of_ae (hnn n)
    rw [integral_sub' (hf n) (hg n)] at this
    linarith
  have hlim : ∫⁻ ω, ENNReal.ofReal ((F - G) ω) ∂ν ≤ ENNReal.ofReal (c - ∫ ω, G ω ∂ν) := by
    calc ∫⁻ ω, ENNReal.ofReal ((F - G) ω) ∂ν
        = ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal ((f n - g n) ω)) atTop ∂ν := by
          refine lintegral_congr_ae ?_
          filter_upwards [hfF, hgG] with ω h₁ h₂
          exact ((ENNReal.continuous_ofReal.tendsto _).comp (h₁.sub h₂)).liminf_eq.symm
      _ ≤ liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal ((f n - g n) ω) ∂ν) atTop :=
          lintegral_liminf_le' fun n ↦ ((hf n).sub (hg n)).aemeasurable.ennreal_ofReal
      _ ≤ liminf (fun n ↦ ENNReal.ofReal (c - ∫ ω, g n ω ∂ν)) atTop := by
          refine liminf_le_liminf (hc.mono fun n hn ↦ ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal ((hf n).sub (hg n)) (hnn n),
            integral_sub' (hf n) (hg n)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
      _ = ENNReal.ofReal (c - ∫ ω, G ω ∂ν) :=
          ((ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.sub hgi)).liminf_eq
  have hint : Integrable (F - G) ν :=
    ⟨hFm.sub hG.1, (hasFiniteIntegral_iff_ofReal hFG).2 (hlim.trans_lt ENNReal.ofReal_lt_top)⟩
  have hFi : Integrable F ν := by simpa using hint.add hG
  refine ⟨hFi, ?_⟩
  have h := ENNReal.toReal_le_of_le_ofReal hcG hlim
  rw [← integral_eq_lintegral_of_nonneg_ae hFG hint.1, integral_sub' hFi hG] at h
  linarith

end Fatou

section Supermartingale

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ} {Y : Ω → ℝ}

omit [IsFiniteMeasure μ] in
/-- A process bounded below by the conditional expectations $`E(Y\mid\mathcal F_t)`$ of one
variable has $`\sup_t E(X_t^-)\le E\lvert Y\rvert`$, the hypothesis of Theorem 1.17 when `Y` is
integrable. -/
theorem bddAbove_integral_negPart_of_condExp_le (hX : ∀ t, Integrable (X t) μ)
    (hXY : ∀ t, μ[Y | 𝓕 t] ≤ᵐ[μ] X t) : BddAbove (range fun t ↦ ∫ ω, (X t ω)⁻ ∂μ) := by
  refine ⟨∫ ω, |Y ω| ∂μ, ?_⟩
  rintro _ ⟨t, rfl⟩
  refine (integral_mono_ae (hX t).neg_part (integrable_condExp (m := 𝓕 t)).abs ?_).trans
    (integral_abs_condExp_le (m := 𝓕 t) Y)
  filter_upwards [hXY t] with ω hω
  exact max_le (by linarith [neg_abs_le (μ[Y | 𝓕 t] ω)]) (abs_nonneg _)

end Supermartingale

/-! ### Optional sampling for supermartingales at dyadic stopping times -/

section Dyadic

open TauCeti

/-- The point `k / 2ⁿ` of the dyadic grid of mesh `2⁻ⁿ`. -/
private noncomputable def dyadicGrid (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / 2 ^ n

private lemma monotone_dyadicGrid (n : ℕ) : Monotone (dyadicGrid n) := fun _ _ h ↦ by
  unfold dyadicGrid
  gcongr

/-- The index on the grid of mesh `2⁻ⁿ` of the dyadic ceiling of a time. -/
private noncomputable def dyadicIndex (n : ℕ) (u : WithTop ℝ≥0) : WithTop ℕ :=
  u.map fun t ↦ ⌈t * 2 ^ n⌉₊

private lemma map_dyadicIndex (n : ℕ) (u : WithTop ℝ≥0) :
    (dyadicIndex n u).map (dyadicGrid n) = dyadicCeilTime n u := by
  cases u with
  | top => rw [dyadicCeilTime_top]; rfl
  | coe t => rw [dyadicCeilTime_coe]; rfl

private lemma dyadicIndex_le_iff (n k : ℕ) (u : WithTop ℝ≥0) :
    dyadicIndex n u ≤ WithTop.some k ↔ dyadicCeilTime n u ≤ (dyadicGrid n k : WithTop ℝ≥0) := by
  cases u with
  | top =>
    rw [dyadicCeilTime_top]
    exact iff_of_false (WithTop.not_top_le_coe _) (WithTop.not_top_le_coe _)
  | coe t =>
    rw [dyadicCeilTime_coe, WithTop.coe_le_coe, dyadicGrid,
      div_le_div_iff_of_pos_right (by positivity), Nat.cast_le]
    exact WithTop.coe_le_coe

private lemma monotone_dyadicIndex (n : ℕ) : Monotone (dyadicIndex n) :=
  Monotone.withTop_map fun _ _ h ↦ Nat.ceil_mono (mul_le_mul_of_nonneg_right h (by positivity))

private lemma dyadicIndex_le_of_le {n : ℕ} {u : WithTop ℝ≥0} {K : ℝ≥0} (hu : u ≤ K) :
    dyadicIndex n u ≤ WithTop.some ⌈K * 2 ^ n⌉₊ := by
  rw [dyadicIndex_le_iff]
  refine (monotone_dyadicCeilTime n hu).trans_eq ?_
  rw [dyadicCeilTime_coe]
  rfl

/-- A dyadic ceiling of mesh `2⁻ᵐ` is fixed by the dyadic ceiling of finer mesh `2⁻ⁿ`. -/
private lemma dyadicCeilTime_dyadicCeilTime_of_le {m n : ℕ} (hmn : m ≤ n) (u : WithTop ℝ≥0) :
    dyadicCeilTime n (dyadicCeilTime m u) = dyadicCeilTime m u := by
  cases u with
  | top => simp
  | coe t =>
    have h : (⌈t * 2 ^ m⌉₊ : ℝ≥0) / 2 ^ m =
        ((⌈t * 2 ^ m⌉₊ * 2 ^ (n - m) : ℕ) : ℝ≥0) / 2 ^ n := by
      rw [← Nat.add_sub_cancel' hmn, pow_add]
      push_cast
      rw [Nat.add_sub_cancel_left]
      field_simp
    rw [dyadicCeilTime_coe m t, h, dyadicCeilTime_dyadic]

/-- A natural time is fixed by every dyadic ceiling. -/
private lemma dyadicCeilTime_natCast (n K : ℕ) :
    dyadicCeilTime n ((K : ℝ≥0) : WithTop ℝ≥0) = ((K : ℝ≥0) : WithTop ℝ≥0) := by
  have h := dyadicCeilTime_dyadic n (K * 2 ^ n)
  have h' : ((K * 2 ^ n : ℕ) : ℝ≥0) / 2 ^ n = K := by
    push_cast
    field_simp
  rwa [h'] at h

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ} {σ τ : Ω → WithTop ℝ≥0}

private lemma isStoppingTime_dyadicIndex (hτ : IsStoppingTime 𝓕 τ) (n : ℕ) :
    IsStoppingTime (𝓕.comp (monotone_dyadicGrid n)) fun ω ↦ dyadicIndex n (τ ω) := by
  intro k
  simp only [dyadicIndex_le_iff]
  exact (Filtration.measurableSet_comp_iff _ _ _).2 (hτ.dyadicCeilTime n _)

/-- On the grid, the value at the dyadic ceiling of a bounded time is that of the sampled
process `k ↦ X (k / 2ⁿ)`. -/
private lemma stoppedValue_dyadicIndex {K : ℝ≥0} (hK : ∀ ω, τ ω ≤ K) (n : ℕ) :
    stoppedValue (fun k ↦ X (dyadicGrid n k)) (fun ω ↦ dyadicIndex n (τ ω)) =
      stoppedValue X fun ω ↦ dyadicCeilTime n (τ ω) := by
  ext ω
  rw [stoppedValue_comp_of_ne_top (σ := fun ω ↦ dyadicIndex n (τ ω))
    (mt WithTop.map_eq_top_iff.1 (ne_top_of_le_ne_top WithTop.coe_ne_top (hK ω)))]
  simp only [map_dyadicIndex]

omit [IsFiniteMeasure μ] in
/-- The value of a supermartingale at the dyadic ceiling of a bounded stopping time is
integrable. -/
private lemma integrable_stoppedValue_dyadicCeilTime (hX : Supermartingale X 𝓕 μ)
    (hτ : IsStoppingTime 𝓕 τ) {K : ℝ≥0} (hK : ∀ ω, τ ω ≤ K) (n : ℕ) :
    Integrable (stoppedValue X fun ω ↦ dyadicCeilTime n (τ ω)) μ :=
  stoppedValue_dyadicIndex hK n ▸ integrable_stoppedValue ℕ (isStoppingTime_dyadicIndex hτ n)
    (hX.comp (monotone_dyadicGrid n)).integrable fun ω ↦ dyadicIndex_le_of_le (hK ω)

/-- **Discrete optional sampling**: for a supermartingale and bounded stopping times `σ ≤ τ`,
$`\int_A X_{\tau_n}\le\int_A X_{\sigma_n}`$ for every event `A` of $`\mathcal F_{\sigma_n}`$,
where `σₙ`, `τₙ` are the dyadic ceilings of mesh `2⁻ⁿ`. -/
private lemma setIntegral_stoppedValue_dyadicCeilTime_le (hX : Supermartingale X 𝓕 μ)
    (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ) (hle : σ ≤ τ) {K : ℝ≥0}
    (hK : ∀ ω, τ ω ≤ K) (n : ℕ) {A : Set Ω}
    (hA : MeasurableSet[(hσ.dyadicCeilTime n).measurableSpace] A) :
    ∫ ω in A, stoppedValue X (fun ω ↦ dyadicCeilTime n (τ ω)) ω ∂μ ≤
      ∫ ω in A, stoppedValue X (fun ω ↦ dyadicCeilTime n (σ ω)) ω ∂μ := by
  classical
  have hg := monotone_dyadicGrid n
  have hσK (ω : Ω) : σ ω ≤ K := (hle ω).trans (hK ω)
  have hτ' := isStoppingTime_dyadicIndex hτ n
  have hbdd (ω : Ω) := dyadicIndex_le_of_le (n := n) (hK ω)
  have hσi := integrable_stoppedValue ℕ (isStoppingTime_dyadicIndex hσ n) (hX.comp hg).integrable
    fun ω ↦ dyadicIndex_le_of_le (n := n) (hσK ω)
  have hτi := integrable_stoppedValue ℕ hτ' (hX.comp hg).integrable hbdd
  -- On the grid, the values at `σₙ` and `τₙ` are those of the supermartingale `k ↦ X (k / 2ⁿ)`.
  rw [← stoppedValue_dyadicIndex hK n, ← stoppedValue_dyadicIndex hσK n]
  have hAm : MeasurableSet A := (hσ.dyadicCeilTime n).measurableSpace_le _ hA
  -- The time equal to `σₙ` on `A` and to `τₙ` off `A`, on the grid.
  let ρ : Ω → WithTop ℕ :=
    A.piecewise (fun ω ↦ dyadicIndex n (σ ω)) fun ω ↦ dyadicIndex n (τ ω)
  have hρ : IsStoppingTime (𝓕.comp hg) ρ := fun k ↦ by
    have h₁ := hA.2 (dyadicGrid n k)
    have h₂ := (hσ.dyadicCeilTime n).measurableSpace_mono (hτ.dyadicCeilTime n)
      (fun ω ↦ monotone_dyadicCeilTime n (hle ω)) _ hA.compl |>.2 (dyadicGrid n k)
    simp only [← dyadicIndex_le_iff] at h₁ h₂
    convert (Filtration.measurableSet_comp_iff _ hg _).2 (h₁.union h₂) using 1
    ext ω
    by_cases hω : ω ∈ A <;> simp [ρ, Set.piecewise, hω]
  have hρτ : ρ ≤ fun ω ↦ dyadicIndex n (τ ω) := fun ω ↦ by
    by_cases hω : ω ∈ A <;> simp [ρ, hω, monotone_dyadicIndex n (hle ω)]
  have hρv : stoppedValue (fun k ↦ X (dyadicGrid n k)) ρ =
      A.piecewise (stoppedValue (fun k ↦ X (dyadicGrid n k)) fun ω ↦ dyadicIndex n (σ ω))
        (stoppedValue (fun k ↦ X (dyadicGrid n k)) fun ω ↦ dyadicIndex n (τ ω)) :=
    (piecewise_op A _ _ fun ω (k : WithTop ℕ) ↦ X (dyadicGrid n k.untopA) ω).symm
  have hmono := Submartingale.expected_stoppedValue_mono (hX.comp hg).neg hρ hτ' hρτ hbdd
  simp only [stoppedValue_neg, integral_neg', neg_le_neg_iff] at hmono
  rw [hρv, integral_piecewise hAm hσi.integrableOn hτi.integrableOn,
    ← integral_add_compl hAm hτi] at hmono
  linarith

end Dyadic

/-! ### Optional sampling for right-continuous supermartingales at bounded stopping times -/

section Bounded

open TauCeti

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]

/-- If `∫_B g ≤ ∫_B f` on every event `B` of a sub-σ-algebra `m'` for which `f` is measurable,
then `E(g | m') ≤ f` almost everywhere. -/
private lemma condExp_ae_le_of_forall_setIntegral_le {m' : MeasurableSpace Ω} (hm : m' ≤ m)
    {f g : Ω → ℝ} (hfm : StronglyMeasurable[m'] f) (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ B, MeasurableSet[m'] B → ∫ ω in B, g ω ∂μ ≤ ∫ ω in B, f ω ∂μ) :
    μ[g | m'] ≤ᵐ[μ] f := by
  refine ae_le_of_ae_le_trim (hm := hm) ?_
  refine ae_le_of_forall_setIntegral_le (integrable_condExp.trim hm stronglyMeasurable_condExp)
    (hf.trim hm hfm) fun B hB _ ↦ ?_
  rw [← setIntegral_trim hm stronglyMeasurable_condExp hB, ← setIntegral_trim hm hfm hB,
    setIntegral_condExp hm hg hB]
  exact h B hB

variable {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ} {σ τ : Ω → WithTop ℝ≥0}

/-- Fatou's lemma along the dyadic approximations of a bounded stopping time: if
$`\int_A X_{\tau_n}\le c`$ for every `n`, then $`X_\tau`$ is integrable on `A` and
$`\int_A X_\tau\le c`$. -/
private lemma integrableOn_stoppedValue_and_setIntegral_le (hX : Supermartingale X 𝓕 μ)
    (hprog : IsStronglyProgressive 𝓕 X) (hrc : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω))
    (hτ : IsStoppingTime 𝓕 τ) {K : ℝ≥0} (hK : ∀ ω, τ ω ≤ K) {A : Set Ω}
    {c : ℝ} (hc : ∀ n, ∫ ω in A, stoppedValue X (fun ω ↦ dyadicCeilTime n (τ ω)) ω ∂μ ≤ c) :
    IntegrableOn (stoppedValue X τ) A μ ∧ ∫ ω in A, stoppedValue X τ ω ∂μ ≤ c := by
  have hKc (ω : Ω) : τ ω ≤ ((⌈K⌉₊ : ℝ≥0) : WithTop ℝ≥0) :=
    (hK ω).trans (WithTop.coe_le_coe.2 (Nat.le_ceil K))
  have hτn (n : ℕ) := hτ.dyadicCeilTime n
  let G : ℕ → MeasurableSpace Ω := fun n ↦ (hτn n).measurableSpace
  have hG : Antitone G := fun i j hij ↦
    (hτn j).measurableSpace_mono (hτn i) fun ω ↦ antitone_dyadicCeilTime (τ ω) hij
  have hG0 : G 0 ≤ m := (hτn 0).measurableSpace_le
  have hmin (n : ℕ) : μ[X (⌈K⌉₊ : ℝ≥0) | G n] ≤ᵐ[μ]
      stoppedValue X fun ω ↦ dyadicCeilTime n (τ ω) := by
    refine condExp_ae_le_of_forall_setIntegral_le (hτn n).measurableSpace_le
      (measurable_stoppedValue hprog (hτn n)).stronglyMeasurable
      (integrable_stoppedValue_dyadicCeilTime hX hτ hK n) (hX.integrable _) fun B hB ↦ ?_
    have h := setIntegral_stoppedValue_dyadicCeilTime_le hX hτ
      (isStoppingTime_const 𝓕 (⌈K⌉₊ : ℝ≥0)) hKc (fun _ ↦ le_rfl) n hB
    simpa only [dyadicCeilTime_natCast, stoppedValue_const] using h
  have hconv : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ stoppedValue X (fun ω ↦ dyadicCeilTime n (τ ω)) ω)
      atTop (𝓝 (stoppedValue X τ ω)) := by
    filter_upwards [hrc] with ω hω
    exact tendsto_stoppedValue_dyadicCeilTime X τ ω
      (ne_top_of_le_ne_top WithTop.coe_ne_top (hK ω)) (continuousWithinAt_Ioi_iff_Ici.mp (hω _))
  exact integrable_and_integral_le_of_tendsto_of_ae_le (ν := μ.restrict A)
    (fun n ↦ (integrable_stoppedValue_dyadicCeilTime hX hτ hK n).restrict)
    (fun _ ↦ integrable_condExp.restrict) integrable_condExp.restrict
    (fun n ↦ ae_restrict_of_ae (hmin n)) (ae_restrict_of_ae hconv)
    (ae_restrict_of_ae (tendsto_ae_condExp_iInf hG hG0 _))
    (tendsto_setIntegral_of_L1' _ (.of_forall fun _ ↦ integrable_condExp)
      (tendsto_eLpNorm_condExp_iInf hG hG0 _) A)
    (.of_forall hc)

/-- **Optional sampling for a right-continuous supermartingale at bounded stopping times**:
the value at a bounded stopping time is integrable. -/
theorem Supermartingale.integrable_stoppedValue_of_le_const_of_ae_isRightContinuous
    (hX : Supermartingale X 𝓕 μ) (hprog : IsStronglyProgressive 𝓕 X)
    (hrc : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω)) (hτ : IsStoppingTime 𝓕 τ) {K : ℝ≥0}
    (hK : ∀ ω, τ ω ≤ K) : Integrable (stoppedValue X τ) μ := by
  refine integrableOn_univ.1 (integrableOn_stoppedValue_and_setIntegral_le hX hprog hrc hτ hK
    (A := univ) (c := ∫ ω, X 0 ω ∂μ) fun n ↦ ?_).1
  have h := setIntegral_stoppedValue_dyadicCeilTime_le hX (isStoppingTime_const 𝓕 0) hτ
    (fun _ ↦ zero_le) hK n (A := univ) MeasurableSet.univ
  simp only [WithTop.coe_zero, dyadicCeilTime_zero, setIntegral_univ] at h ⊢
  rwa [← WithTop.coe_zero, stoppedValue_const] at h

/-- For a right-continuous supermartingale and a bounded stopping time `τ`,
$`\int_A X_{\tau_n}\le\int_A X_\tau`$ for every event `A` of $`\mathcal F_\tau`$, where `τₙ` is
the dyadic ceiling of mesh `2⁻ⁿ`. The proof passes to the limit along finer meshes with Lévy's
downward theorem. -/
private lemma setIntegral_stoppedValue_dyadicCeilTime_le_setIntegral (hX : Supermartingale X 𝓕 μ)
    (hprog : IsStronglyProgressive 𝓕 X) (hrc : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω))
    (hτ : IsStoppingTime 𝓕 τ) {K : ℝ≥0} (hK : ∀ ω, τ ω ≤ K) (n₀ : ℕ) {A : Set Ω}
    (hA : MeasurableSet[hτ.measurableSpace] A) :
    ∫ ω in A, stoppedValue X (fun ω ↦ dyadicCeilTime n₀ (τ ω)) ω ∂μ ≤
      ∫ ω in A, stoppedValue X τ ω ∂μ := by
  have hτn (n : ℕ) := hτ.dyadicCeilTime n
  let G : ℕ → MeasurableSpace Ω := fun n ↦ (hτn n).measurableSpace
  have hG : Antitone G := fun i j hij ↦
    (hτn j).measurableSpace_mono (hτn i) fun ω ↦ antitone_dyadicCeilTime (τ ω) hij
  have hG0 : G 0 ≤ m := (hτn 0).measurableSpace_le
  have hGinf : ⨅ n, G n ≤ m := (iInf_le G 0).trans hG0
  set Z := stoppedValue X fun ω ↦ dyadicCeilTime n₀ (τ ω)
  have hZ : Integrable Z μ := integrable_stoppedValue_dyadicCeilTime hX hτ hK n₀
  -- `E(X_{τₙ₀} | 𝓕_{τₙ}) ≤ X_{τₙ}` for `n ≥ n₀`, by discrete optional sampling at mesh `2⁻ⁿ`.
  have hle (n : ℕ) : ∀ᵐ ω ∂μ, n₀ ≤ n →
      μ[Z | G n] ω ≤ stoppedValue X (fun ω ↦ dyadicCeilTime n (τ ω)) ω := by
    refine eventually_imp_distrib_left.2 fun hn ↦ condExp_ae_le_of_forall_setIntegral_le
      (hτn n).measurableSpace_le (measurable_stoppedValue hprog (hτn n)).stronglyMeasurable
      (integrable_stoppedValue_dyadicCeilTime hX hτ hK n) hZ fun B hB ↦ ?_
    have h := setIntegral_stoppedValue_dyadicCeilTime_le hX hτ (hτn n₀)
      (fun ω ↦ le_dyadicCeilTime n₀ (τ ω))
      (fun ω ↦ (monotone_dyadicCeilTime n₀ (hK ω)).trans_eq (dyadicCeilTime_coe n₀ K)) n hB
    simpa only [dyadicCeilTime_dyadicCeilTime_of_le hn] using h
  have hlim : μ[Z | ⨅ n, G n] ≤ᵐ[μ] stoppedValue X τ := by
    filter_upwards [tendsto_ae_condExp_iInf hG hG0 Z, ae_all_iff.2 hle, hrc] with ω h₁ h₂ h₃
    exact le_of_tendsto_of_tendsto h₁ (tendsto_stoppedValue_dyadicCeilTime X τ ω
      (ne_top_of_le_ne_top WithTop.coe_ne_top (hK ω)) (continuousWithinAt_Ioi_iff_Ici.mp (h₃ _)))
      (eventually_atTop.2 ⟨n₀, fun n hn ↦ h₂ n hn⟩)
  have hAG : MeasurableSet[⨅ n, G n] A := MeasurableSpace.measurableSet_iInf.2 fun n ↦
    hτ.measurableSpace_mono (hτn n) (fun ω ↦ le_dyadicCeilTime n (τ ω)) _ hA
  rw [← setIntegral_condExp hGinf hZ hAG]
  exact setIntegral_mono_ae integrable_condExp.integrableOn
    (hX.integrable_stoppedValue_of_le_const_of_ae_isRightContinuous hprog hrc hτ hK).integrableOn
      hlim

/-- **Optional sampling for a right-continuous supermartingale at bounded stopping times**, in
integrated form: if `σ ≤ τ ≤ K`, then $`\int_A X_\tau\le\int_A X_\sigma`$ for every event `A` of
$`\mathcal F_\sigma`$. -/
private lemma setIntegral_stoppedValue_le_of_le_const (hX : Supermartingale X 𝓕 μ)
    (hprog : IsStronglyProgressive 𝓕 X) (hrc : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω))
    (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ) (hle : σ ≤ τ) {K : ℝ≥0}
    (hK : ∀ ω, τ ω ≤ K) {A : Set Ω} (hA : MeasurableSet[hσ.measurableSpace] A) :
    ∫ ω in A, stoppedValue X τ ω ∂μ ≤ ∫ ω in A, stoppedValue X σ ω ∂μ :=
  (integrableOn_stoppedValue_and_setIntegral_le hX hprog hrc hτ hK fun n ↦
    (setIntegral_stoppedValue_dyadicCeilTime_le hX hσ hτ hle hK n
      (hσ.measurableSpace_mono (hσ.dyadicCeilTime n) (fun ω ↦ le_dyadicCeilTime n (σ ω)) _
        hA)).trans
      (setIntegral_stoppedValue_dyadicCeilTime_le_setIntegral hX hprog hrc hσ
        (fun ω ↦ (hle ω).trans (hK ω)) n hA)).2

/-- **Optional sampling for a right-continuous supermartingale at bounded stopping times**:
if `σ ≤ τ ≤ K`, then $`E(X_\tau\mid\mathcal F_\sigma)\le X_\sigma`$ almost surely. -/
theorem Supermartingale.condExp_stoppedValue_ae_le_of_le_of_ae_isRightContinuous
    (hX : Supermartingale X 𝓕 μ) (hprog : IsStronglyProgressive 𝓕 X)
    (hrc : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω)) (hσ : IsStoppingTime 𝓕 σ)
    (hτ : IsStoppingTime 𝓕 τ) (hle : σ ≤ τ) {K : ℝ≥0} (hK : ∀ ω, τ ω ≤ K) :
    μ[stoppedValue X τ | hσ.measurableSpace] ≤ᵐ[μ] stoppedValue X σ :=
  condExp_ae_le_of_forall_setIntegral_le hσ.measurableSpace_le
    (measurable_stoppedValue hprog hσ).stronglyMeasurable
    (hX.integrable_stoppedValue_of_le_const_of_ae_isRightContinuous hprog hrc hσ
      fun ω ↦ (hle ω).trans (hK ω))
    (hX.integrable_stoppedValue_of_le_const_of_ae_isRightContinuous hprog hrc hτ hK) fun _ hB ↦
      setIntegral_stoppedValue_le_of_le_const hX hprog hrc hσ hτ hle hK hB

end Bounded

/-! ### Theorem 1.18: unbounded stopping times -/

section Closed

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ} {Y : Ω → ℝ} {σ τ : Ω → WithTop ℝ≥0}

/-- Fatou's lemma along the stopping times `τ ∧ n`, for a supermartingale bounded below by
$`E(Y\mid\mathcal F_t)`$: if eventually $`\int_A X_{\tau\wedge n}\le c`$, then $`X_\tau`$ (equal to
$`X_\infty`$ on $`\{\tau=\infty\}`$) is integrable on `A` and $`\int_A X_\tau\le c`$. -/
private lemma integrableOn_stoppedValueTerminal_and_setIntegral_le (hX : Supermartingale X 𝓕 μ)
    (hprog : IsStronglyProgressive 𝓕 X) (hrc : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω))
    (hXY : ∀ t, μ[Y | 𝓕 t] ≤ᵐ[μ] X t) (hτ : IsStoppingTime 𝓕 τ) {A : Set Ω} {c : ℝ}
    (hc : ∀ᶠ n : ℕ in atTop,
      ∫ ω in A, stoppedValue X (fun ω ↦ min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)) ω ∂μ ≤ c) :
    IntegrableOn (stoppedValueTerminal X (𝓕.limitProcess X μ) τ) A μ ∧
      ∫ ω in A, stoppedValueTerminal X (𝓕.limitProcess X μ) τ ω ∂μ ≤ c := by
  have hlim := hX.ae_tendsto_limitProcess_of_isRightContinuous
    (bddAbove_integral_negPart_of_condExp_le hX.integrable hXY) hrc
  have hτn (n : ℕ) := hτ.min_const (n : ℝ≥0)
  let G : Filtration ℕ m :=
    ⟨fun n ↦ (hτn n).measurableSpace, fun i j hij ↦ (hτn i).measurableSpace_mono (hτn j)
      fun ω ↦ min_le_min_left _ (WithTop.coe_le_coe.2 (Nat.cast_le.2 hij)),
      fun n ↦ (hτn n).measurableSpace_le⟩
  have hint (n : ℕ) : Integrable (stoppedValue X fun ω ↦ min (τ ω) (n : ℝ≥0)) μ :=
    hX.integrable_stoppedValue_of_le_const_of_ae_isRightContinuous hprog hrc (hτn n)
      fun _ ↦ min_le_right _ _
  -- The minorant `E(Y | 𝓕_{τ ∧ n}) ≤ X_{τ ∧ n}`.
  have hmin (n : ℕ) : μ[Y | G n] ≤ᵐ[μ] stoppedValue X fun ω ↦ min (τ ω) (n : ℝ≥0) := by
    have h₁ : μ[X n | G n] ≤ᵐ[μ] stoppedValue X fun ω ↦ min (τ ω) (n : ℝ≥0) := by
      have h := hX.condExp_stoppedValue_ae_le_of_le_of_ae_isRightContinuous hprog hrc (hτn n)
        (isStoppingTime_const 𝓕 (n : ℝ≥0)) (fun ω ↦ min_le_right _ _) fun _ ↦ le_rfl
      rwa [stoppedValue_const] at h
    have h₂ : μ[Y | G n] =ᵐ[μ] μ[μ[Y | 𝓕 n] | G n] :=
      (condExp_condExp_of_le ((hτn n).measurableSpace_le_of_le_const fun _ ↦ min_le_right _ _)
        (𝓕.le _)).symm
    exact h₂.trans_le ((condExp_mono integrable_condExp (hX.integrable _) (hXY _)).trans h₁)
  have hconv : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ stoppedValue X (fun ω ↦ min (τ ω) (n : ℝ≥0)) ω)
      atTop (𝓝 (stoppedValueTerminal X (𝓕.limitProcess X μ) τ ω)) := by
    filter_upwards [hlim] with ω hω
    cases h : τ ω with
    | top =>
      rw [stoppedValueTerminal_of_eq_top h]
      exact (hω.comp tendsto_natCast_atTop_atTop).congr fun n ↦
        (stoppedValue_of_eq (by simp [h])).symm
    | coe t =>
      exact tendsto_atTop_of_eventually_const (i₀ := ⌈t⌉₊) fun n hn ↦ (stoppedValueTerminal_of_le
        (h ▸ WithTop.coe_le_coe.2 ((Nat.le_ceil t).trans (Nat.cast_le.2 hn)))).symm
  exact integrable_and_integral_le_of_tendsto_of_ae_le (ν := μ.restrict A)
    (fun n ↦ (hint n).restrict) (fun _ ↦ integrable_condExp.restrict) integrable_condExp.restrict
    (fun n ↦ ae_restrict_of_ae (hmin n)) (ae_restrict_of_ae hconv)
    (ae_restrict_of_ae (tendsto_ae_condExp (ℱ := G) Y))
    (tendsto_setIntegral_of_L1' _ (.of_forall fun _ ↦ integrable_condExp)
      (tendsto_eLpNorm_condExp (ℱ := G) Y) A) hc

/-- **Jacod (1979), Theorem 1.18, integrability**: if `X` is a right-continuous supermartingale
with $`X_t\ge E(Y\mid\mathcal F_t)`$ for all `t`, its value $`X_\tau`$ at any stopping time `τ`,
with $`X_\tau=X_\infty`$ on $`\{\tau=\infty\}`$, is integrable. -/
theorem Supermartingale.integrable_stoppedValueTerminal_of_condExp_le
    (hX : Supermartingale X 𝓕 μ) (hprog : IsStronglyProgressive 𝓕 X)
    (hrc : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω)) (hXY : ∀ t, μ[Y | 𝓕 t] ≤ᵐ[μ] X t)
    (hτ : IsStoppingTime 𝓕 τ) : Integrable (stoppedValueTerminal X (𝓕.limitProcess X μ) τ) μ := by
  refine integrableOn_univ.1 (integrableOn_stoppedValueTerminal_and_setIntegral_le hX hprog hrc
    hXY hτ (A := univ) (c := ∫ ω, X 0 ω ∂μ) (.of_forall fun n ↦ ?_)).1
  have h := setIntegral_stoppedValue_le_of_le_const hX hprog hrc (isStoppingTime_const 𝓕 0)
    (hτ.min_const (n : ℝ≥0)) (fun _ ↦ zero_le) (fun _ ↦ min_le_right _ _) (A := univ)
    MeasurableSet.univ
  simp only [stoppedValue_const, setIntegral_univ] at h ⊢
  exact h

/-- The integrated form of Theorem 1.18 for ordered stopping times: if `σ ≤ τ`, then
$`\int_A X_\tau\le\int_A X_\sigma`$ for every event `A` of $`\mathcal F_\sigma`$. -/
private lemma setIntegral_stoppedValueTerminal_le (hX : Supermartingale X 𝓕 μ)
    (hprog : IsStronglyProgressive 𝓕 X) (hrc : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω))
    (hXY : ∀ t, μ[Y | 𝓕 t] ≤ᵐ[μ] X t) (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ)
    (hle : σ ≤ τ) {A : Set Ω} (hA : MeasurableSet[hσ.measurableSpace] A) :
    ∫ ω in A, stoppedValueTerminal X (𝓕.limitProcess X μ) τ ω ∂μ ≤
      ∫ ω in A, stoppedValueTerminal X (𝓕.limitProcess X μ) σ ω ∂μ := by
  have hZσ := hX.integrable_stoppedValueTerminal_of_condExp_le hprog hrc hXY hσ
  have hZτ := hX.integrable_stoppedValueTerminal_of_condExp_le hprog hrc hXY hτ
  have hAm : MeasurableSet A := hσ.measurableSpace_le _ hA
  have hmeas (k : ℕ) : MeasurableSet (A ∩ {ω | σ ω ≤ ((k : ℝ≥0) : WithTop ℝ≥0)}) :=
    hAm.inter (𝓕.le _ _ (hσ _))
  -- On `A ∩ {σ ≤ k}`, compare with the bounded times `σ ∧ n ≤ τ ∧ n` for `n ≥ k`.
  have hk (k : ℕ) : ∫ ω in A ∩ {ω | σ ω ≤ ((k : ℝ≥0) : WithTop ℝ≥0)},
      stoppedValueTerminal X (𝓕.limitProcess X μ) τ ω ∂μ ≤
        ∫ ω in A ∩ {ω | σ ω ≤ ((k : ℝ≥0) : WithTop ℝ≥0)},
          stoppedValueTerminal X (𝓕.limitProcess X μ) σ ω ∂μ := by
    refine (integrableOn_stoppedValueTerminal_and_setIntegral_le hX hprog hrc hXY hτ
      (eventually_atTop.2 ⟨k, fun n hn ↦ ?_⟩)).2
    have hkn : ((k : ℝ≥0) : WithTop ℝ≥0) ≤ ((n : ℝ≥0) : WithTop ℝ≥0) :=
      WithTop.coe_le_coe.2 (Nat.cast_le.2 hn)
    have hσn := hσ.min_const (n : ℝ≥0)
    have hB : MeasurableSet[hσn.measurableSpace] (A ∩ {ω | σ ω ≤ ((k : ℝ≥0) : WithTop ℝ≥0)}) :=
      (hσ.measurableSet_min_const_iff _).2
        ⟨hA.inter (hσ.measurableSet_le' _), 𝓕.mono (Nat.cast_le.2 hn) _ (hA.2 _)⟩
    refine (setIntegral_stoppedValue_le_of_le_const hX hprog hrc hσn (hτ.min_const (n : ℝ≥0))
      (fun ω ↦ min_le_min_right _ (hle ω)) (fun _ ↦ min_le_right _ _) hB).trans_eq ?_
    exact setIntegral_congr_fun (hmeas k) fun ω hω ↦
      (stoppedValueTerminal_of_le (hω.2.trans hkn)).symm
  have hU : ⋃ k : ℕ, A ∩ {ω | σ ω ≤ ((k : ℝ≥0) : WithTop ℝ≥0)} = A \ {ω | σ ω = ⊤} := by
    ext ω
    simp only [mem_iUnion, mem_inter_iff, Set.mem_sdiff, mem_ofPred_eq, exists_and_left]
    refine and_congr_right fun _ ↦ ⟨fun ⟨_, hk⟩ ↦ ne_top_of_le_ne_top WithTop.coe_ne_top hk,
      fun htop ↦ ?_⟩
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 htop
    exact (exists_nat_ge t).imp fun k hk ↦ ht ▸ WithTop.coe_le_coe.2 hk
  have hmono : Monotone fun k : ℕ ↦ A ∩ {ω | σ ω ≤ ((k : ℝ≥0) : WithTop ℝ≥0)} :=
    fun i j hij ↦ inter_subset_inter_right _ fun ω (hω : σ ω ≤ _) ↦
      show σ ω ≤ _ from hω.trans (WithTop.coe_le_coe.2 (Nat.cast_le.2 hij))
  have hfin : ∫ ω in A \ {ω | σ ω = ⊤}, stoppedValueTerminal X (𝓕.limitProcess X μ) τ ω ∂μ ≤
      ∫ ω in A \ {ω | σ ω = ⊤}, stoppedValueTerminal X (𝓕.limitProcess X μ) σ ω ∂μ := by
    rw [← hU]
    exact le_of_tendsto_of_tendsto' (tendsto_setIntegral_of_monotone hmeas hmono hZτ.integrableOn)
      (tendsto_setIntegral_of_monotone hmeas hmono hZσ.integrableOn) hk
  have htop : ∫ ω in A ∩ {ω | σ ω = ⊤}, stoppedValueTerminal X (𝓕.limitProcess X μ) τ ω ∂μ =
      ∫ ω in A ∩ {ω | σ ω = ⊤}, stoppedValueTerminal X (𝓕.limitProcess X μ) σ ω ∂μ :=
    setIntegral_congr_fun (hAm.inter hσ.measurableSet_eq_top) fun ω hω ↦ by
      rw [stoppedValueTerminal_of_eq_top hω.2,
        stoppedValueTerminal_of_eq_top (top_le_iff.1 (hω.2 ▸ hle ω))]
  rw [← integral_inter_add_sdiff hσ.measurableSet_eq_top hZτ.integrableOn,
    ← integral_inter_add_sdiff hσ.measurableSet_eq_top hZσ.integrableOn, htop]
  linarith

/-- **Jacod (1979), Theorem 1.18**, for ordered stopping times: if `X` is a right-continuous
supermartingale with $`X_t\ge E(Y\mid\mathcal F_t)`$ for all `t` and `σ ≤ τ` are stopping times,
then $`X_\sigma\ge E(X_\tau\mid\mathcal F_\sigma)`$ almost surely, with $`X_\infty`$ at infinite
times. -/
theorem Supermartingale.condExp_stoppedValueTerminal_ae_le_of_le (hX : Supermartingale X 𝓕 μ)
    (hprog : IsStronglyProgressive 𝓕 X) (hrc : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω))
    (hXY : ∀ t, μ[Y | 𝓕 t] ≤ᵐ[μ] X t) (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ)
    (hle : σ ≤ τ) :
    μ[stoppedValueTerminal X (𝓕.limitProcess X μ) τ | hσ.measurableSpace] ≤ᵐ[μ]
      stoppedValueTerminal X (𝓕.limitProcess X μ) σ :=
  condExp_ae_le_of_forall_setIntegral_le hσ.measurableSpace_le
    (measurable_stoppedValueTerminal hprog Filtration.stronglyMeasurable_limitProcess.measurable
      hσ).stronglyMeasurable
    (hX.integrable_stoppedValueTerminal_of_condExp_le hprog hrc hXY hσ)
    (hX.integrable_stoppedValueTerminal_of_condExp_le hprog hrc hXY hτ) fun _ hB ↦
      setIntegral_stoppedValueTerminal_le hX hprog hrc hXY hσ hτ hle hB

/-- **Jacod (1979), Theorem 1.18** (Meyer, VI T 13): if `X` is a right-continuous supermartingale
with $`X_t\ge E(Y\mid\mathcal F_t)`$ for all `t`, then for any two stopping times `σ`, `τ`,
$`X_\sigma\ge E(X_\tau\mid\mathcal F_\sigma)`$ almost surely on $`\{\sigma\le\tau\}`$, with
$`X_\infty`$ at infinite times. -/
theorem Supermartingale.condExp_stoppedValueTerminal_ae_le_restrict_le
    (hX : Supermartingale X 𝓕 μ) (hprog : IsStronglyProgressive 𝓕 X)
    (hrc : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω)) (hXY : ∀ t, μ[Y | 𝓕 t] ≤ᵐ[μ] X t)
    (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ) :
    μ[stoppedValueTerminal X (𝓕.limitProcess X μ) τ | hσ.measurableSpace]
      ≤ᵐ[μ.restrict {ω | σ ω ≤ τ ω}] stoppedValueTerminal X (𝓕.limitProcess X μ) σ := by
  refine (condExp_min_stopping_time_ae_eq_restrict_le hσ hτ).symm.trans_le ?_
  rw [EventuallyLE,
    ae_restrict_iff' (hσ.measurableSpace_le _ (hσ.measurableSet_le_stopping_time hτ))]
  filter_upwards [hX.condExp_stoppedValueTerminal_ae_le_of_le hprog hrc hXY (hσ.min hτ) hτ
    fun _ ↦ min_le_right _ _] with ω h hle
  rwa [stoppedValueTerminal_min_of_le hle] at h

end Closed

end MeasureTheory
