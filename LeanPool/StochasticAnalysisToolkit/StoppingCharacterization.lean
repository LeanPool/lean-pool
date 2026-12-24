/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.OptionalSampling

/-!
# The class $`\mathcal M`$ characterised by expectations at stopping times

J. Jacod, *Calcul stochastique et problèmes de martingales*, Lecture Notes in Mathematics 714,
Springer (1979), doi:10.1007/BFb0064907, Lemma 1.20 (p. 13): an adapted càdlàg process `X` with a
terminal variable $`X_\infty=\lim_{t\to\infty}X_t`$ is in the class $`\mathcal M`$ if and only if
$`X_0`$ is integrable and $`E(X_T)=E(X_0)`$ for every stopping time `T`, possibly infinite, where
$`X_T=X_\infty`$ on $`\{T=\infty\}`$.

## Setting

* Time is `ℝ≥0`, stopping times take values in `WithTop ℝ≥0`, and the value at a stopping time is
  `MeasureTheory.stoppedValueTerminal X ξ T`, equal to the terminal variable `ξ` on `{T = ⊤}`.
  The filtration is arbitrary. The measure is finite, except for the closure
  $`X_t=E(\xi\mid\mathcal F_t)`$, which only needs `MeasureTheory.SigmaFiniteFiltration`.
* Mathlib's integral of a non-integrable function is `0`, so the condition reads: for every
  stopping time `T`, $`X_T`$ is integrable and $`E(X_T)=E(X_0)`$. Integrability of $`X_0`$ is the
  case `T = 0`, so it is not stated separately.
* Jacod's terminal variable is the limit of $`X_t`$; here it is any almost sure limit `ξ`
  (`MeasureTheory.isUniformlyIntegrableMartingale_iff_integral_stoppedValueTerminal`). A variant
  takes instead any `ξ` almost surely measurable for $`\mathcal F_\infty`$, the σ-algebra
  `⨆ t, 𝓕 t`, and puts $`X_\infty=\xi`$ in the conclusion, where $`X_\infty`$ is Mathlib's
  `𝓕.limitProcess X μ` (`MeasureTheory.isUniformlyIntegrableMartingale_and_limitProcess_ae_eq_iff`).
* The sufficiency needs no hypothesis tying `ξ` to `X`: integrability at the constant times and at
  `T = ⊤`, and the equalities, already force $`X_t=E(\xi\mid\mathcal F_t)`$.

## Main results

* `MeasureTheory.ae_eq_condExp_of_integral_stoppedValueTerminal`: if every $`X_t`$ and `ξ` are
  integrable and $`E(X_T)=E(X_0)`$ for every stopping time `T`, then $`X_t=E(\xi\mid\mathcal F_t)`$
  almost surely. As in Jacod's proof, the equality is only used at `T = ⊤` and at the times
  $`t_A`$, equal to `t` on an event `A` of $`\mathcal F_t`$ and to `⊤` off `A`.
* `MeasureTheory.isUniformlyIntegrableMartingale_of_integral_stoppedValueTerminal`: such an `X`,
  adapted and càdlàg, is in $`\mathcal M`$ (the sufficiency in Lemma 1.20).
* `MeasureTheory.IsUniformlyIntegrableMartingale.integral_stoppedValueTerminal_of_ae_eq` and
  `MeasureTheory.IsUniformlyIntegrableMartingale.integrable_stoppedValueTerminal_of_ae_eq`: the
  necessity, for any `ξ` almost surely equal to $`X_\infty`$, through
  `MeasureTheory.stoppedValueTerminal_congr_ae`.
* **Lemma 1.20**: `MeasureTheory.isUniformlyIntegrableMartingale_iff_integral_stoppedValueTerminal`
  and `MeasureTheory.isUniformlyIntegrableMartingale_and_limitProcess_ae_eq_iff`.

## References

* J. Jacod, *Calcul stochastique et problèmes de martingales*, LNM 714, Springer (1979),
  doi:10.1007/BFb0064907, Lemma 1.20.
-/

@[expose] public section

open Filter Set
open scoped NNReal ENNReal Topology

namespace MeasureTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

section Values

variable {ι β : Type*} {u : ι → Ω → β} {ξ ξ' : Ω → β} {τ : Ω → WithTop ι}

/-- Almost surely equal terminal variables give almost surely equal values at a random time. -/
theorem stoppedValueTerminal_congr_ae (h : ξ =ᵐ[μ] ξ') :
    stoppedValueTerminal u ξ τ =ᵐ[μ] stoppedValueTerminal u ξ' τ := by
  filter_upwards [h] with ω hω
  cases hτ : τ ω with
  | top => rw [stoppedValueTerminal_of_eq_top hτ, stoppedValueTerminal_of_eq_top hτ, hω]
  | coe t => rw [stoppedValueTerminal_of_eq_coe hτ, stoppedValueTerminal_of_eq_coe hτ]

/-- The value at the time $`t_A`$, equal to `t` on `A` and to `⊤` off `A`, is $`u_t`$ on `A` and
`ξ` off `A`. -/
private theorem stoppedValueTerminal_piecewise_coe_top {t : ι} {A : Set Ω}
    [DecidablePred (· ∈ A)] :
    stoppedValueTerminal u ξ (A.piecewise (fun _ ↦ (t : WithTop ι)) fun _ ↦ ⊤) =
      A.piecewise (u t) ξ := by
  ext ω
  by_cases hω : ω ∈ A
  · rw [piecewise_eq_of_mem _ _ _ hω]
    exact stoppedValueTerminal_of_eq_coe (piecewise_eq_of_mem _ _ _ hω)
  · rw [piecewise_eq_of_notMem _ _ _ hω]
    exact stoppedValueTerminal_of_eq_top (piecewise_eq_of_notMem _ _ _ hω)

end Values

section Sufficiency

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {X : ℝ≥0 → Ω → E} {ξ : Ω → E}

/-- The time identically `⊤` is a stopping time. -/
private theorem isStoppingTime_const_top : IsStoppingTime 𝓕 fun _ ↦ (⊤ : WithTop ℝ≥0) :=
  fun _ ↦ by simp

/-- The time $`t_A`$, equal to `t` on an event `A` of $`\mathcal F_t`$ and to `⊤` off `A`, is a
stopping time. -/
private theorem isStoppingTime_piecewise_coe_top {t : ℝ≥0} {A : Set Ω} [DecidablePred (· ∈ A)]
    (hA : MeasurableSet[𝓕 t] A) :
    IsStoppingTime 𝓕 (A.piecewise (fun _ ↦ (t : WithTop ℝ≥0)) fun _ ↦ ⊤) :=
  (isStoppingTime_const 𝓕 t).piecewise_of_le isStoppingTime_const_top (fun _ ↦ le_rfl)
    (fun _ ↦ le_top) hA

/-- **Jacod (1979), proof of Lemma 1.20**: if $`X_t`$ and the terminal variable `ξ` are integrable
and $`E(X_T)=E(X_0)`$ for every stopping time `T`, with $`X_T=\xi`$ on $`\{T=\infty\}`$, then
$`X_t=E(\xi\mid\mathcal F_t)`$ almost surely. -/
theorem ae_eq_condExp_of_integral_stoppedValueTerminal [SigmaFiniteFiltration μ 𝓕]
    (hadp : StronglyAdapted 𝓕 X) (hX : ∀ t, Integrable (X t) μ) (hξ : Integrable ξ μ)
    (heq : ∀ τ, IsStoppingTime 𝓕 τ →
      ∫ ω, stoppedValueTerminal X ξ τ ω ∂μ = ∫ ω, X 0 ω ∂μ) (t : ℝ≥0) :
    X t =ᵐ[μ] μ[ξ | 𝓕 t] := by
  classical
  refine ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le t) hξ (fun _ _ _ ↦ (hX t).integrableOn)
    (fun A hA _ ↦ ?_) (hadp t).aestronglyMeasurable
  have hAm := 𝓕.le t A hA
  have h := (heq _ (isStoppingTime_piecewise_coe_top hA)).trans
    (heq _ isStoppingTime_const_top).symm
  rw [stoppedValueTerminal_piecewise_coe_top, stoppedValueTerminal_top,
    integral_piecewise hAm (hX t).integrableOn hξ.integrableOn, ← integral_add_compl hAm hξ]
    at h
  exact add_right_cancel h

/-- **Jacod (1979), Lemma 1.20, sufficiency**: an adapted càdlàg process `X` with $`X_t`$ and the
terminal variable `ξ` integrable and $`E(X_T)=E(X_0)`$ for every stopping time `T`, with
$`X_T=\xi`$ on $`\{T=\infty\}`$, is in $`\mathcal M`$. -/
theorem isUniformlyIntegrableMartingale_of_integral_stoppedValueTerminal [IsFiniteMeasure μ]
    {X : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ} (hadp : StronglyAdapted 𝓕 X)
    (hcadlag : ∀ ω, IsCadlag (X · ω)) (hX : ∀ t, Integrable (X t) μ) (hξ : Integrable ξ μ)
    (heq : ∀ τ, IsStoppingTime 𝓕 τ →
      ∫ ω, stoppedValueTerminal X ξ τ ω ∂μ = ∫ ω, X 0 ω ∂μ) :
    IsUniformlyIntegrableMartingale X 𝓕 μ :=
  isUniformlyIntegrableMartingale_of_ae_eq_condExp hξ hadp hcadlag
    (ae_eq_condExp_of_integral_stoppedValueTerminal hadp hX hξ heq)

end Sufficiency

namespace IsUniformlyIntegrableMartingale

variable [IsFiniteMeasure μ] {X : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ} {τ : Ω → WithTop ℝ≥0}
  (hX : IsUniformlyIntegrableMartingale X 𝓕 μ) (hξ : 𝓕.limitProcess X μ =ᵐ[μ] ξ)
include hX hξ

/-- The value at a stopping time of an element of $`\mathcal M`$, with a terminal variable `ξ`
almost surely equal to $`X_\infty`$, is integrable. -/
theorem integrable_stoppedValueTerminal_of_ae_eq (hτ : IsStoppingTime 𝓕 τ) :
    Integrable (stoppedValueTerminal X ξ τ) μ :=
  (hX.integrable_stoppedValueTerminal hτ).congr (stoppedValueTerminal_congr_ae hξ)

/-- **Jacod (1979), Lemma 1.20, necessity**: for an element of $`\mathcal M`$ and a terminal
variable `ξ` almost surely equal to $`X_\infty`$, $`E(X_T)=E(X_0)`$ for every stopping time `T`. -/
theorem integral_stoppedValueTerminal_of_ae_eq (hτ : IsStoppingTime 𝓕 τ) :
    ∫ ω, stoppedValueTerminal X ξ τ ω ∂μ = ∫ ω, X 0 ω ∂μ := by
  rw [← integral_congr_ae (stoppedValueTerminal_congr_ae hξ), hX.integral_stoppedValueTerminal hτ]

end IsUniformlyIntegrableMartingale

section Characterization

variable {X : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ}

/-- The condition of Lemma 1.20 gives integrability of every $`X_t`$ and of `ξ`. -/
private theorem integrable_of_forall_integrable_stoppedValueTerminal
    (h : ∀ τ, IsStoppingTime 𝓕 τ → Integrable (stoppedValueTerminal X ξ τ) μ) :
    (∀ t, Integrable (X t) μ) ∧ Integrable ξ μ :=
  ⟨fun t ↦ h _ (isStoppingTime_const 𝓕 t), h _ isStoppingTime_const_top⟩

variable [IsFiniteMeasure μ]

/-- **Jacod (1979), Lemma 1.20**: an adapted càdlàg process `X` converging almost surely to `ξ` is
in $`\mathcal M`$ if and only if, for every stopping time `T`, $`X_T`$ is integrable and
$`E(X_T)=E(X_0)`$, with $`X_T=\xi`$ on $`\{T=\infty\}`$. -/
theorem isUniformlyIntegrableMartingale_iff_integral_stoppedValueTerminal
    (hadp : StronglyAdapted 𝓕 X) (hcadlag : ∀ ω, IsCadlag (X · ω))
    (hξ : ∀ᵐ ω ∂μ, Tendsto (X · ω) atTop (𝓝 (ξ ω))) :
    IsUniformlyIntegrableMartingale X 𝓕 μ ↔ ∀ τ, IsStoppingTime 𝓕 τ →
      Integrable (stoppedValueTerminal X ξ τ) μ ∧
        ∫ ω, stoppedValueTerminal X ξ τ ω ∂μ = ∫ ω, X 0 ω ∂μ := by
  refine ⟨fun hX τ hτ ↦ ?_, fun h ↦ ?_⟩
  · have hlim := hX.limitProcess_ae_eq_of_ae_tendsto hξ
    exact ⟨hX.integrable_stoppedValueTerminal_of_ae_eq hlim hτ,
      hX.integral_stoppedValueTerminal_of_ae_eq hlim hτ⟩
  · obtain ⟨hXi, hξi⟩ := integrable_of_forall_integrable_stoppedValueTerminal fun τ hτ ↦ (h τ hτ).1
    exact isUniformlyIntegrableMartingale_of_integral_stoppedValueTerminal hadp hcadlag hXi hξi
      fun τ hτ ↦ (h τ hτ).2

/-- **Jacod (1979), Lemma 1.20**, for a terminal variable given in advance: an adapted càdlàg
process `X` is in $`\mathcal M`$ with $`X_\infty=\xi`$ almost surely, for a `ξ` almost surely
measurable for $`\mathcal F_\infty=\bigvee_t\mathcal F_t`$, if and only if, for every stopping
time `T`, $`X_T`$ is integrable and $`E(X_T)=E(X_0)`$, with $`X_T=\xi`$ on $`\{T=\infty\}`$. -/
theorem isUniformlyIntegrableMartingale_and_limitProcess_ae_eq_iff
    (hadp : StronglyAdapted 𝓕 X) (hcadlag : ∀ ω, IsCadlag (X · ω))
    (hξ : AEStronglyMeasurable[⨆ t, 𝓕 t] ξ μ) :
    IsUniformlyIntegrableMartingale X 𝓕 μ ∧ 𝓕.limitProcess X μ =ᵐ[μ] ξ ↔
      ∀ τ, IsStoppingTime 𝓕 τ → Integrable (stoppedValueTerminal X ξ τ) μ ∧
        ∫ ω, stoppedValueTerminal X ξ τ ω ∂μ = ∫ ω, X 0 ω ∂μ := by
  refine ⟨fun ⟨hX, hlim⟩ τ hτ ↦ ⟨hX.integrable_stoppedValueTerminal_of_ae_eq hlim hτ,
    hX.integral_stoppedValueTerminal_of_ae_eq hlim hτ⟩, fun h ↦ ?_⟩
  obtain ⟨hXi, hξi⟩ := integrable_of_forall_integrable_stoppedValueTerminal fun τ hτ ↦ (h τ hτ).1
  have hcond := ae_eq_condExp_of_integral_stoppedValueTerminal hadp hXi hξi fun τ hτ ↦ (h τ hτ).2
  have hX := isUniformlyIntegrableMartingale_of_ae_eq_condExp hξi hadp hcadlag hcond
  exact ⟨hX, (hX.limitProcess_ae_eq_condExp_iSup hξi hcond).trans
    (condExp_of_aestronglyMeasurable' (iSup_le 𝓕.le) hξ hξi)⟩

end Characterization

end MeasureTheory
