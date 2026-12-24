/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import LeanPool.StochasticAnalysisToolkit.SupermartingaleConvergence
import TauCeti.MeasureTheory.Integral.PiSystem

/-!
# Uniformly integrable martingales: the class $`\mathcal M`$

The class $`\mathcal M(\mathbf F,P)`$ (0.36) of J. Jacod, *Calcul stochastique et problèmes de
martingales*, Lecture Notes in Mathematics 714, Springer, 1979, doi:10.1007/BFb0064907, for
real-valued processes indexed by `ℝ≥0`: the martingales (0.35) whose family of values
$`(X_t)_{t\ge0}`$ is uniformly integrable.

## Conventions

* Jacod's martingales (0.35) are adapted, càdlàg, with integrable values and the martingale
  property; here this is Mathlib's `MeasureTheory.Martingale` together with càdlàg paths
  (`IsCadlag`).
* Jacod's $`\mathcal M`$ consists of classes of processes up to $`P`$-indistinguishability. As for
  the classes $`\mathcal V^+`$ and $`\mathcal V`$ (`MeasureTheory.IsIncreasingProcess`), the
  predicate here bears on one process, and **every** path is càdlàg.
* Uniform integrability is Mathlib's `MeasureTheory.UniformIntegrable X 1 μ`, which includes the
  bound $`\sup_t E\lvert X_t\rvert<\infty`$.
* The filtration is arbitrary: neither right continuity nor completeness is assumed. The
  measure is finite where needed.

## Main definitions

* `MeasureTheory.IsUniformlyIntegrableMartingale X 𝓕 μ`: $`X\in\mathcal M(\mathbf F,P)`$.

## Main results

* `MeasureTheory.IsUniformlyIntegrableMartingale.ae_tendsto_limitProcess`: $`X_t\to X_\infty`$
  almost surely, where $`X_\infty`$ is Mathlib's `𝓕.limitProcess X μ` (by Jacod's Theorem 1.17,
  `MeasureTheory.Submartingale.ae_tendsto_limitProcess_of_isRightContinuous`).
* `MeasureTheory.IsUniformlyIntegrableMartingale.tendsto_eLpNorm_one_limitProcess`:
  $`X_t\to X_\infty`$ in $`L^1`$ (Vitali's theorem along every sequence of times).
* `MeasureTheory.IsUniformlyIntegrableMartingale.ae_eq_condExp_limitProcess`: the closure
  $`X_t=E(X_\infty\mid\mathcal F_t)`$ almost surely.
* `MeasureTheory.isUniformlyIntegrableMartingale_of_ae_eq_condExp`: conversely, an adapted
  càdlàg process with $`X_t=E(Y\mid\mathcal F_t)`$ almost surely for an integrable `Y` is in
  $`\mathcal M`$; its terminal variable is then $`E(Y\mid\mathcal F_\infty)`$, with
  $`\mathcal F_\infty=\bigvee_t\mathcal F_t`$
  (`MeasureTheory.IsUniformlyIntegrableMartingale.limitProcess_ae_eq_condExp_iSup`).

## References

* J. Jacod, *Calcul stochastique et problèmes de martingales*, LNM 714, Springer (1979),
  doi:10.1007/BFb0064907, 0.35, 0.36 and Theorem 1.17.
-/

@[expose] public section

open Filter Set
open scoped NNReal ENNReal Topology

namespace MeasureTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {μ : Measure Ω}
  {X : ℝ≥0 → Ω → ℝ}

/-- Jacod's class $`\mathcal M`$ (0.36, with the martingales of 0.35), for one process with
every path regular: `X` is a martingale with càdlàg paths whose values $`(X_t)_{t\ge0}`$ form a
uniformly integrable family. -/
structure IsUniformlyIntegrableMartingale (X : ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 m)
    (μ : Measure Ω) : Prop where
  martingale : Martingale X 𝓕 μ
  isCadlag : ∀ ω, IsCadlag (X · ω)
  uniformIntegrable : UniformIntegrable X 1 μ

namespace IsUniformlyIntegrableMartingale

variable [IsFiniteMeasure μ] (hX : IsUniformlyIntegrableMartingale X 𝓕 μ)
include hX

/-- An element of $`\mathcal M`$ converges almost surely, as `t → ∞`, to its terminal variable
$`X_\infty`$ = `𝓕.limitProcess X μ` (Jacod's Theorem 1.17). -/
theorem ae_tendsto_limitProcess :
    ∀ᵐ ω ∂μ, Tendsto (X · ω) atTop (𝓝 (𝓕.limitProcess X μ ω)) :=
  hX.martingale.submartingale.ae_tendsto_limitProcess_of_isRightContinuous
    hX.uniformIntegrable.iSup_eLpNorm_lt
    (ae_of_all μ fun ω ↦ (hX.isCadlag ω).isRightContinuous)

/-- The terminal variable $`X_\infty`$ of an element of $`\mathcal M`$ is integrable. -/
theorem integrable_limitProcess : Integrable (𝓕.limitProcess X μ) μ :=
  hX.martingale.submartingale.integrable_limitProcess_of_isRightContinuous
    hX.uniformIntegrable.iSup_eLpNorm_lt
    (ae_of_all μ fun ω ↦ (hX.isCadlag ω).isRightContinuous)

/-- Any almost sure limit of an element of $`\mathcal M`$ is almost surely its terminal
variable. -/
theorem limitProcess_ae_eq_of_ae_tendsto {Y : Ω → ℝ}
    (hY : ∀ᵐ ω ∂μ, Tendsto (X · ω) atTop (𝓝 (Y ω))) : 𝓕.limitProcess X μ =ᵐ[μ] Y := by
  filter_upwards [hX.ae_tendsto_limitProcess, hY] with ω h₁ h₂ using tendsto_nhds_unique h₁ h₂

/-- An element of $`\mathcal M`$ converges in $`L^1`$, as `t → ∞`, to its terminal variable. -/
theorem tendsto_eLpNorm_one_limitProcess :
    Tendsto (fun t ↦ eLpNorm (X t - 𝓕.limitProcess X μ) 1 μ) atTop (𝓝 0) :=
  tendsto_iff_seq_tendsto.2 fun u hu ↦
    tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
      (fun n ↦ hX.uniformIntegrable.aestronglyMeasurable (u n))
      (memLp_one_iff_integrable.2 hX.integrable_limitProcess)
      (hX.uniformIntegrable.unifIntegrable.comp u)
      (hX.ae_tendsto_limitProcess.mono fun _ hω ↦ hω.comp hu)

/-- **Closure of an element of $`\mathcal M`$** by its terminal variable:
$`X_t=E(X_\infty\mid\mathcal F_t)`$ almost surely. -/
theorem ae_eq_condExp_limitProcess (t : ℝ≥0) : X t =ᵐ[μ] μ[𝓕.limitProcess X μ | 𝓕 t] := by
  have hint := hX.integrable_limitProcess
  rw [← sub_ae_eq_zero, ← eLpNorm_eq_zero_iff one_ne_zero]
  have hlim : Tendsto (fun s ↦ eLpNorm (μ[X s - 𝓕.limitProcess X μ | 𝓕 t]) 1 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      hX.tendsto_eLpNorm_one_limitProcess (fun _ ↦ zero_le)
      fun _ ↦ eLpNorm_condExp_le_eLpNorm _ le_rfl
  have hconst : ∀ s ≥ t, eLpNorm (μ[X s - 𝓕.limitProcess X μ | 𝓕 t]) 1 μ =
      eLpNorm (X t - μ[𝓕.limitProcess X μ | 𝓕 t]) 1 μ := by
    refine fun s hs ↦ eLpNorm_congr_ae
      ((condExp_sub (hX.martingale.integrable s) hint _).trans ?_)
    filter_upwards [hX.martingale.condExp_ae_eq hs] with ω hω
    simp only [hω, Pi.sub_apply]
  exact tendsto_nhds_unique (tendsto_atTop_of_eventually_const hconst) hlim

/-- The integral of $`X_t`$ over an event of $`\mathcal F_t`$ is that of the terminal
variable. -/
theorem setIntegral_eq_setIntegral_limitProcess {t : ℝ≥0} {A : Set Ω}
    (hA : MeasurableSet[𝓕 t] A) :
    ∫ ω in A, X t ω ∂μ = ∫ ω in A, 𝓕.limitProcess X μ ω ∂μ := by
  rw [← setIntegral_condExp (𝓕.le t) hX.integrable_limitProcess hA]
  exact setIntegral_congr_ae (𝓕.le t A hA)
    ((hX.ae_eq_condExp_limitProcess t).mono fun _ h _ ↦ h)

end IsUniformlyIntegrableMartingale

/-- **The converse of the closure**: an adapted process with càdlàg paths and
$`X_t=E(Y\mid\mathcal F_t)`$ almost surely for every `t`, for an integrable `Y`, is in
$`\mathcal M`$. -/
theorem isUniformlyIntegrableMartingale_of_ae_eq_condExp [IsFiniteMeasure μ] {Y : Ω → ℝ}
    (hY : Integrable Y μ) (hadp : StronglyAdapted 𝓕 X) (hcadlag : ∀ ω, IsCadlag (X · ω))
    (hXY : ∀ t, X t =ᵐ[μ] μ[Y | 𝓕 t]) : IsUniformlyIntegrableMartingale X 𝓕 μ where
  martingale := (martingale_condExp Y 𝓕 μ).congr hadp fun t ↦ (hXY t).symm
  isCadlag := hcadlag
  uniformIntegrable := (hY.uniformIntegrable_condExp 𝓕.le).ae_eq fun t ↦ (hXY t).symm

/-- If $`X\in\mathcal M`$ satisfies $`X_t=E(Y\mid\mathcal F_t)`$ almost surely for every `t`,
its terminal variable is $`X_\infty=E(Y\mid\mathcal F_\infty)`$ almost surely, where
$`\mathcal F_\infty=\bigvee_t\mathcal F_t`$. -/
theorem IsUniformlyIntegrableMartingale.limitProcess_ae_eq_condExp_iSup [IsFiniteMeasure μ]
    (hX : IsUniformlyIntegrableMartingale X 𝓕 μ) {Y : Ω → ℝ} (hY : Integrable Y μ)
    (hXY : ∀ t, X t =ᵐ[μ] μ[Y | 𝓕 t]) :
    𝓕.limitProcess X μ =ᵐ[μ] μ[Y | ⨆ t, 𝓕 t] := by
  have hle : ⨆ t, 𝓕 t ≤ m := iSup_le 𝓕.le
  have hint := hX.integrable_limitProcess
  -- On an event of `𝓕 t`, both integrals are that of `X t`.
  have hgen (t : ℝ≥0) (A : Set Ω) (hA : MeasurableSet[𝓕 t] A) :
      ∫ ω in A, (𝓕.limitProcess X μ - Y) ω ∂μ = 0 := by
    simp only [Pi.sub_apply]
    rw [integral_sub hint.integrableOn hY.integrableOn,
      ← hX.setIntegral_eq_setIntegral_limitProcess hA,
      ← setIntegral_condExp (𝓕.le t) hY hA, sub_eq_zero]
    exact setIntegral_congr_ae (𝓕.le t A hA) ((hXY t).mono fun _ h _ ↦ h)
  have hpi : IsPiSystem {s | ∃ t, MeasurableSet[𝓕 t] s} := by
    rw [Set.ofPred_exists]
    exact isPiSystem_iUnion_of_monotone _ (fun t ↦ (𝓕 t).isPiSystem_measurableSet)
      fun _ _ h ↦ 𝓕.mono h
  have hzero := TauCeti.setIntegral_eq_zero_of_isPiSystem hle
    (MeasurableSpace.measurableSpace_iSup_eq 𝓕) hpi (hint.sub hY)
    (by simpa using hgen 0 univ MeasurableSet.univ) fun s ⟨t, hs⟩ ↦ hgen t s hs
  refine ae_eq_condExp_of_forall_setIntegral_eq hle hY (fun _ _ _ ↦ hint.integrableOn)
    (fun A hA _ ↦ ?_) Filtration.stronglyMeasurable_limitProcess.aestronglyMeasurable
  rw [← sub_eq_zero, ← integral_sub hint.integrableOn hY.integrableOn]
  exact hzero A hA

end MeasureTheory
