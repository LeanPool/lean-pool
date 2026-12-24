/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.OptionalSampling
public import LeanPool.StochasticAnalysisToolkit.IntegrableVariation
public import TauCeti.Probability.Martingale.ClassD
import TauCeti.MeasureTheory.Function.UniformIntegrable
import TauCeti.Probability.Martingale.LpLimit
import TauCeti.Probability.Process.Stopping

/-!
# Local martingales and class (D): Lemma 1.19 of Jacod (1979)

The class $`\mathcal M_{\mathrm{loc}}`$ of local martingales (0.39, 0.43), Jacod's class (D), and
Lemma 1.19 of J. Jacod, *Calcul stochastique et problèmes de martingales*, Lecture Notes in
Mathematics 714, Springer, 1979, doi:10.1007/BFb0064907, for real-valued processes indexed by
`ℝ≥0`.

Lemma 1.19: (a) every martingale is a local martingale; (b) an element `X` of
$`\mathcal M_{\mathrm{loc}}`$ is in $`\mathcal M`$ iff it is of class (D).

## Conventions

* $`\mathcal M_{\mathrm{loc}}`$ is the localisation (0.39) of the class $`\mathcal M`$
  (`MeasureTheory.IsUniformlyIntegrableMartingale`), written
  `LocallyStopped (IsUniformlyIntegrableMartingale · 𝓕 μ) 𝓕 X μ`: there is a localising sequence
  `τ` with every stopped process $`X^{\tau_n}`$ in $`\mathcal M`$. No new name is introduced.
  Mathlib's `ProbabilityTheory.Locally` asks this of $`\mathbf 1_{\{\tau_n>0\}}X^{\tau_n}`$
  instead, a larger class: a process constant in time equal to a non-integrable
  $`\mathcal F_0`$-measurable `ξ` is locally in $`\mathcal M`$ in Mathlib's sense (stop at `0` on
  `{|ξ| > n}` and never on `{|ξ| ≤ n}`) but not in Jacod's, where $`X_0=X^{\tau_n}_0`$ is
  integrable. Both agree for processes null at `0` (`ProbabilityTheory.locallyStopped_iff_locally`),
  so Jacod's $`\mathcal L=\mathcal M_{0,\mathrm{loc}}`$ may be written with either.
* Jacod's class (D) asks the values $`X_T`$ at the finite stopping times `T` to be uniformly
  integrable. Here a finite stopping time is finite at **every** `ω` (`∀ ω, τ ω ≠ ⊤`), so that
  $`X_T`$ is Mathlib's `stoppedValue X T`. Tau Ceti's `TauCeti.IsClassD` uses the stopping times
  bounded by a constant instead; the two notions agree for every process
  (`TauCeti.isClassD_iff_uniformIntegrable_stoppedValue`): $`X_T`$ is the pointwise limit of the
  values $`X_{T\wedge n}`$ at bounded stopping times, and uniform integrability passes to almost
  sure limits. No new predicate is needed, and Lemma 1.19(b) is stated with `TauCeti.IsClassD`.
* Jacod's processes are classes up to `P`-indistinguishability. An element of
  $`\mathcal M_{\mathrm{loc}}`$ is càdlàg and adapted only up to the null set where the localising
  sequence does not tend to `∞`, so the sufficiency in (b) assumes `X` strongly adapted with every
  path càdlàg, as the predicate `IsUniformlyIntegrableMartingale` requires. The filtration is
  arbitrary and the measure finite.

## Main results

* `MeasureTheory.Martingale.locallyStopped_isUniformlyIntegrableMartingale`: **Lemma 1.19(a)**, a
  martingale with càdlàg paths is in $`\mathcal M_{\mathrm{loc}}`$, localised by the constant
  times `n`.
* `MeasureTheory.IsUniformlyIntegrableMartingale.locallyStopped`:
  $`\mathcal M\subset\mathcal M_{\mathrm{loc}}`$.
* `TauCeti.isClassD_iff_uniformIntegrable_stoppedValue`: class (D) over bounded stopping times
  is class (D) over finite stopping times.
* `MeasureTheory.IsUniformlyIntegrableMartingale.uniformIntegrable_stoppedValueTerminal`: for
  $`X\in\mathcal M`$, the values $`X_T`$ at **all** stopping times, with $`X_T=X_\infty`$ on
  $`\{T=\infty\}`$, are uniformly integrable; hence
  `MeasureTheory.IsUniformlyIntegrableMartingale.uniformIntegrable_stoppedValue` (Jacod's class
  (D)) and `MeasureTheory.IsUniformlyIntegrableMartingale.isClassD`.
* `MeasureTheory.isUniformlyIntegrableMartingale_of_isClassD`: the sufficiency in (b), from class
  (D) over bounded stopping times.
* `MeasureTheory.isUniformlyIntegrableMartingale_iff_isClassD` and
  `MeasureTheory.isUniformlyIntegrableMartingale_iff_uniformIntegrable_stoppedValue`:
  **Lemma 1.19(b)**, with Tau Ceti's and with Jacod's class (D).

## Implementation notes

Sufficiency in (b), as in Jacod's proof: class (D) makes the families $`(X_t)_{t\ge0}`$ and
$`(X_{\tau_n\wedge t})_n`$ uniformly integrable; the second converges almost surely to $`X_t`$,
hence in $`L^1`$ (Vitali), and an $`L^1`$ limit at fixed times of martingales is a martingale (Tau
Ceti's `MeasureTheory.martingale_of_tendsto_eLpNorm_one`). Tau Ceti's
`MeasureTheory.StronglyAdapted.martingale_of_uniformIntegrable_stoppedProcess` does the same for
Mathlib's stopped stages $`\mathbf 1_{\{\tau_n>0\}}X^{\tau_n}`$, which are not Jacod's.

## References

* J. Jacod, *Calcul stochastique et problèmes de martingales*, LNM 714, Springer (1979),
  doi:10.1007/BFb0064907, (0.39), (0.43) and Lemma 1.19.
-/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

/-! ### Class (D) over bounded and over finite stopping times -/

namespace TauCeti

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup E]
  {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → E}

/-- **Jacod's class (D)** (before Lemma 1.19 of J. Jacod, *Calcul stochastique et problèmes de
martingales*, LNM 714, 1979): Tau Ceti's class (D), over the stopping times bounded by a constant,
is the uniform integrability of the values $`X_T`$ at the stopping times `T` finite at every `ω`.
No regularity of `X` is needed: $`X_T`$ is the pointwise limit of $`X_{T\wedge n}`$. -/
theorem isClassD_iff_uniformIntegrable_stoppedValue :
    IsClassD X 𝓕 μ ↔ UniformIntegrable
      (fun τ : {τ : Ω → WithTop ℝ≥0 // IsStoppingTime 𝓕 τ ∧ ∀ ω, τ ω ≠ ⊤} ↦
        stoppedValue X τ.1) 1 μ := by
  constructor
  · intro h
    have hlim (τ : {τ : Ω → WithTop ℝ≥0 // IsStoppingTime 𝓕 τ ∧ ∀ ω, τ ω ≠ ⊤}) :
        ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ stoppedValue X (fun ω ↦ min (τ.1 ω) (n : ℝ≥0)) ω) atTop
          (𝓝 (stoppedValue X τ.1 ω)) := by
      refine ae_of_all _ fun ω ↦ tendsto_const_nhds.congr' ?_
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (τ.2.2 ω)
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop t] with n hn
      simp only [stoppedValue, ← ht, ← WithTop.coe_min, min_eq_left hn]
    exact (h.uniformIntegrable.uniformIntegrable_of_ae_tendsto atTop).comp
      fun τ : {τ : Ω → WithTop ℝ≥0 // IsStoppingTime 𝓕 τ ∧ ∀ ω, τ ω ≠ ⊤} ↦
        ⟨stoppedValue X τ.1, fun n : ℕ ↦ ⟨fun ω ↦ min (τ.1 ω) (n : ℝ≥0), τ.2.1.min_const _, n,
          fun _ ↦ min_le_right _ _⟩, hlim τ⟩
  · intro h
    rw [isClassD_iff]
    exact h.comp fun τ : FiniteHorizonStoppingTime 𝓕 ↦
      ⟨τ.1, τ.2.1, fun ω ↦ ne_top_of_le_ne_top WithTop.coe_ne_top (τ.2.2.choose_spec ω)⟩

end TauCeti

namespace MeasureTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {μ : Measure Ω}
  {X : ℝ≥0 → Ω → ℝ}

/-! ### Lemma 1.19(a) -/

section Localisation

/-- A càdlàg path stopped at any random time is càdlàg. Private: the same statement is private in
`LeanPool.StochasticAnalysisToolkit.IntegrableVariation`, and Tau Ceti `main` has
`IsCadlag.stoppedProcess`, not yet in the pinned revision. -/
private theorem isCadlag_stoppedProcess {τ : Ω → WithTop ℝ≥0} {ω : Ω} (hX : IsCadlag (X · ω)) :
    IsCadlag (stoppedProcess X τ · ω) where
  isRightContinuous t := (hX.isRightContinuous t).stoppedProcess
  tendsto_nhdsLT t := by
    cases hτ : τ ω with
    | top =>
      simpa only [stoppedProcess, hτ, min_top_right, WithTop.untopA, WithTop.untopD_coe] using
        hX.tendsto_nhdsLT t
    | coe u =>
      by_cases htu : t ≤ u
      · obtain ⟨l, hl⟩ := hX.tendsto_nhdsLT t
        refine ⟨l, hl.congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
        refine (stoppedProcess_eq_of_le ?_).symm
        rw [hτ]
        exact_mod_cast hs.le.trans htu
      · refine ⟨X u ω, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [Ioo_mem_nhdsLT (lt_of_not_ge htu)] with s hs
        rw [stoppedProcess_eq_of_ge (by rw [hτ]; exact_mod_cast hs.1.le), hτ]
        rfl

/-- $`\mathcal M\subset\mathcal M_{\mathrm{loc}}`$: an element of $`\mathcal M`$ is localised by
the sequence constantly equal to `∞`. -/
theorem IsUniformlyIntegrableMartingale.locallyStopped
    (hX : IsUniformlyIntegrableMartingale X 𝓕 μ) :
    LocallyStopped (IsUniformlyIntegrableMartingale · 𝓕 μ) 𝓕 X μ :=
  ⟨fun _ _ ↦ ⊤, isLocalizingSequence_const_top 𝓕 μ, fun _ ↦ by
    simpa only [stoppedProcess_const_top] using hX⟩

/-- **Lemma 1.19(a)** of J. Jacod, *Calcul stochastique et problèmes de martingales*, LNM 714,
Springer 1979, doi:10.1007/BFb0064907: a martingale with càdlàg paths is a local martingale, in
Jacod's $`\mathcal M_{\mathrm{loc}}`$. The stopped process $`X^n`$ at the constant time `n` is
$`E(X_n\mid\mathcal F_t)`$ at time `t`, hence in $`\mathcal M`$. -/
theorem Martingale.locallyStopped_isUniformlyIntegrableMartingale [IsFiniteMeasure μ]
    (hX : Martingale X 𝓕 μ) (hcadlag : ∀ ω, IsCadlag (X · ω)) :
    LocallyStopped (IsUniformlyIntegrableMartingale · 𝓕 μ) 𝓕 X μ := by
  refine ⟨fun n _ ↦ ((n : ℝ≥0) : WithTop ℝ≥0),
    ⟨⟨fun _ ↦ isStoppingTime_const 𝓕 _, ae_of_all _ fun _ ↦
      WithTop.tendsto_coe_atTop.comp tendsto_natCast_atTop_atTop⟩,
      ae_of_all _ fun _ _ _ hab ↦ WithTop.coe_le_coe.2 (Nat.cast_le.2 hab)⟩, fun n ↦ ?_⟩
  set c : ℝ≥0 := (n : ℝ≥0)
  have hstop : stoppedProcess X (fun _ ↦ (c : WithTop ℝ≥0)) = fun t ↦ X (min t c) := by
    ext t ω
    simp only [stoppedProcess, ← WithTop.coe_min, WithTop.untopA, WithTop.untopD_coe]
  refine isUniformlyIntegrableMartingale_of_ae_eq_condExp (hX.integrable c) ?_
    (fun ω ↦ isCadlag_stoppedProcess (hcadlag ω)) fun t ↦ ?_
  · rw [hstop]
    exact fun t ↦ (hX.stronglyAdapted (min t c)).mono (𝓕.mono (min_le_left t c))
  · rw [hstop]
    rcases le_total t c with htc | hct
    · simpa only [min_eq_left htc] using (hX.condExp_ae_eq htc).symm
    · simp only [min_eq_right hct]
      rw [condExp_of_stronglyMeasurable (𝓕.le t) ((hX.stronglyAdapted c).mono (𝓕.mono hct))
        (hX.integrable c)]

end Localisation

/-! ### Lemma 1.19(b) -/

section ClassD

variable [IsFiniteMeasure μ]

namespace IsUniformlyIntegrableMartingale

variable (hX : IsUniformlyIntegrableMartingale X 𝓕 μ)
include hX

/-- The values of an element of $`\mathcal M`$ at **all** stopping times `T`, with
$`X_T=X_\infty`$ on $`\{T=\infty\}`$, form a uniformly integrable family: they are the conditional
expectations $`E(X_\infty\mid\mathcal F_T)`$ of one integrable variable. -/
theorem uniformIntegrable_stoppedValueTerminal :
    UniformIntegrable (fun τ : {τ : Ω → WithTop ℝ≥0 // IsStoppingTime 𝓕 τ} ↦
      stoppedValueTerminal X (𝓕.limitProcess X μ) τ.1) 1 μ :=
  (hX.integrable_limitProcess.uniformIntegrable_condExp fun τ ↦ τ.2.measurableSpace_le).ae_eq
    fun τ ↦ (hX.stoppedValueTerminal_ae_eq_condExp τ.2).symm

/-- The necessity in **Lemma 1.19(b)** of J. Jacod, *Calcul stochastique et problèmes de
martingales*, LNM 714, 1979, with Jacod's class (D): for an element of $`\mathcal M`$, the values
$`X_T`$ at the stopping times `T` finite at every `ω` are uniformly integrable. -/
theorem uniformIntegrable_stoppedValue :
    UniformIntegrable (fun τ : {τ : Ω → WithTop ℝ≥0 // IsStoppingTime 𝓕 τ ∧ ∀ ω, τ ω ≠ ⊤} ↦
      stoppedValue X τ.1) 1 μ :=
  (hX.uniformIntegrable_stoppedValueTerminal.comp fun τ ↦ ⟨τ.1, τ.2.1⟩).ae_eq fun τ ↦
    (stoppedValueTerminal_eq_stoppedValue τ.2.2).eventuallyEq

/-- An element of $`\mathcal M`$ is of class (D) in Tau Ceti's sense (`TauCeti.IsClassD`, over
bounded stopping times). -/
theorem isClassD : TauCeti.IsClassD X 𝓕 μ :=
  TauCeti.isClassD_iff_uniformIntegrable_stoppedValue.2 hX.uniformIntegrable_stoppedValue

end IsUniformlyIntegrableMartingale

/-- The sufficiency in **Lemma 1.19(b)** of J. Jacod, *Calcul stochastique et problèmes de
martingales*, LNM 714, 1979: a strongly adapted process with càdlàg paths in
$`\mathcal M_{\mathrm{loc}}`$, of class (D) over bounded stopping times (`TauCeti.IsClassD`), is in
$`\mathcal M`$. -/
theorem isUniformlyIntegrableMartingale_of_isClassD
    (hloc : LocallyStopped (IsUniformlyIntegrableMartingale · 𝓕 μ) 𝓕 X μ)
    (hadp : StronglyAdapted 𝓕 X) (hcadlag : ∀ ω, IsCadlag (X · ω))
    (hD : TauCeti.IsClassD X 𝓕 μ) : IsUniformlyIntegrableMartingale X 𝓕 μ := by
  obtain ⟨τ, hτ, hM⟩ := hloc
  -- The values at fixed times, and those of the stopped stages at a fixed time `t`, are values
  -- at bounded stopping times.
  have hUI : UniformIntegrable X 1 μ := hD.uniformIntegrable.comp fun t : ℝ≥0 ↦
    (⟨fun _ ↦ (t : WithTop ℝ≥0), isStoppingTime_const 𝓕 t, t, fun _ ↦ le_rfl⟩ :
      TauCeti.FiniteHorizonStoppingTime 𝓕)
  have hUIt (t : ℝ≥0) : UniformIntegrable (fun n ↦ stoppedProcess X (τ n) t) 1 μ :=
    hD.uniformIntegrable.comp fun n : ℕ ↦
      (⟨fun ω ↦ min (t : WithTop ℝ≥0) (τ n ω), (isStoppingTime_const 𝓕 t).min
        (hτ.isStoppingTime n), t, fun _ ↦ min_le_left _ _⟩ : TauCeti.FiniteHorizonStoppingTime 𝓕)
  refine ⟨martingale_of_tendsto_eLpNorm_one (fun n ↦ (hM n).martingale) hadp fun t ↦ ?_,
    hcadlag, hUI⟩
  refine tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    (fun n ↦ (hUIt t).aestronglyMeasurable n) (hUI.memLp t) (hUIt t).unifIntegrable ?_
  filter_upwards [hτ.tendsto_top] with ω hω
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hω.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))] with n hn
  exact (stoppedProcess_eq_of_le hn.le).symm

/-- **Lemma 1.19(b)** of J. Jacod, *Calcul stochastique et problèmes de martingales*, LNM 714,
Springer 1979, doi:10.1007/BFb0064907, with Tau Ceti's class (D): a strongly adapted process with
càdlàg paths in $`\mathcal M_{\mathrm{loc}}`$ is in $`\mathcal M`$ iff it is of class (D). -/
theorem isUniformlyIntegrableMartingale_iff_isClassD
    (hloc : LocallyStopped (IsUniformlyIntegrableMartingale · 𝓕 μ) 𝓕 X μ)
    (hadp : StronglyAdapted 𝓕 X) (hcadlag : ∀ ω, IsCadlag (X · ω)) :
    IsUniformlyIntegrableMartingale X 𝓕 μ ↔ TauCeti.IsClassD X 𝓕 μ :=
  ⟨IsUniformlyIntegrableMartingale.isClassD,
    isUniformlyIntegrableMartingale_of_isClassD hloc hadp hcadlag⟩

/-- **Lemma 1.19(b)** of J. Jacod, *Calcul stochastique et problèmes de martingales*, LNM 714,
Springer 1979, doi:10.1007/BFb0064907, with Jacod's class (D): a strongly adapted process `X` with
càdlàg paths in $`\mathcal M_{\mathrm{loc}}`$ is in $`\mathcal M`$ iff the values $`X_T`$ at the
stopping times `T` finite at every `ω` are uniformly integrable. -/
theorem isUniformlyIntegrableMartingale_iff_uniformIntegrable_stoppedValue
    (hloc : LocallyStopped (IsUniformlyIntegrableMartingale · 𝓕 μ) 𝓕 X μ)
    (hadp : StronglyAdapted 𝓕 X) (hcadlag : ∀ ω, IsCadlag (X · ω)) :
    IsUniformlyIntegrableMartingale X 𝓕 μ ↔ UniformIntegrable
      (fun τ : {τ : Ω → WithTop ℝ≥0 // IsStoppingTime 𝓕 τ ∧ ∀ ω, τ ω ≠ ⊤} ↦
        stoppedValue X τ.1) 1 μ :=
  (isUniformlyIntegrableMartingale_iff_isClassD hloc hadp hcadlag).trans
    TauCeti.isClassD_iff_uniformIntegrable_stoppedValue

end ClassD

end MeasureTheory
