/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P10aBridgeDisintegration.ScaledPathLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P10aBridgeDisintegration.BrownianSegment
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsParabolicAiryLineEnsembleLaw

/-! # Statements of DZ Lemma 2.8 / Dau24 Cor 1.3 (`k = 1`): literal U7 and mixture U7m

Dauvergne–Zhang arXiv:2412.13032v3, Lemma 2.8 (dz 738–741) cites Dauvergne arXiv:2302.00097v4,
Corollary 1.3 (dau 186–191, `k = 1`; Remark 1.2 for shorter windows): for the parabolic Airy₂
process `A` (the top line of the parabolic Airy line ensemble) and a window of length `ℓ`, the
law of `A(·) - A(0)` on `[0, ℓ]` has a bounded density with respect to Brownian motion with
**diffusion coefficient 2** started at `0` (dau 107–109; with coefficient 1 the laws are mutually
singular).

Author ruling R-U7 (2026-12-19) replaces this input by the weaker drift-mixture form
(`ledger/DAU24-PLAN.md` §1.4, §2.6): the law of `A(·) - A(0)` on `[0, ℓ]` is at most `C` times a
mixture over drifts `σ ~ ρ` of the laws of `W + σ·id`, `W` a rate-2 Brownian motion, where `ρ` has
exponential tails.

Objects (package carrier, `PathLaws`):
* `LineEnsemble = ℕ → C(ℝ, ℝ)`, line `0` is the top line; a parabolic Airy line ensemble law is
  `IsParabolicAiryLineEnsembleLaw P` (padded melon limit, DOV Definition 2.1 / Theorem 2.2).
* `wienerWindowLaw ℓ`: rate-2 Brownian motion on `[0, ℓ]` started at `0`, the image of
  `scaledPathLaw 2 standardWienerPathLaw` under `brownianSegment ℓ 0`.
* `driftedWienerWindowLaw ℓ σ`: the same plus the drift path `u ↦ σ u`.
* `airyIncrementWindow ℓ a L`: `u ↦ L₀(a + u) - L₀(a)` on `[0, ℓ]`.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace KPZIdentification.Dau24.Interface

open PathLaws PathLaws.DL PathLaws.DL.Draft PathLaws.BrownianBridgeGibbs

/-- The drift path `u ↦ σ u` on `[0, ℓ]`. -/
@[expose] def u7mDrift (ℓ : ℝ≥0) (σ : ℝ) : C(Icc (0 : ℝ) (ℓ : ℝ), ℝ) :=
  ⟨fun u => σ * u.val, by fun_prop⟩

/-- Rate-2 Brownian motion on `[0, ℓ]` started at `0` (variance `2u` at time `u`). -/
@[expose] noncomputable def wienerWindowLaw (ℓ : ℝ≥0) : Measure C(Icc (0 : ℝ) (ℓ : ℝ), ℝ) :=
  (scaledPathLaw 2 standardWienerPathLaw : Measure C(ℝ≥0, ℝ)).map (brownianSegment ℓ 0)

/-- Rate-2 Brownian motion on `[0, ℓ]` started at `0` with drift `σ`: the law of `W + σ·id`. -/
@[expose] noncomputable def driftedWienerWindowLaw (ℓ : ℝ≥0) (σ : ℝ) :
    Measure C(Icc (0 : ℝ) (ℓ : ℝ), ℝ) :=
  (scaledPathLaw 2 standardWienerPathLaw : Measure C(ℝ≥0, ℝ)).map
    (fun w => brownianSegment ℓ 0 w + u7mDrift ℓ σ)

/-- The increments `u ↦ L₀(a + u) - L₀(a)` of the top line on `[0, ℓ]`. -/
@[expose] def airyIncrementWindow (ℓ : ℝ≥0) (a : ℝ) (L : LineEnsemble) :
    C(Icc (0 : ℝ) (ℓ : ℝ), ℝ) :=
  ⟨fun u => L 0 (a + u.val) - L 0 a, by fun_prop⟩

theorem measurable_airyIncrementWindow (ℓ : ℝ≥0) (a : ℝ) :
    Measurable (airyIncrementWindow ℓ a) :=
  ContinuousMap.measurable_iff_eval.mpr fun u =>
    (((continuous_eval_const (a + u.val)).measurable).comp (measurable_pi_apply 0)).sub
      (((continuous_eval_const a).measurable).comp (measurable_pi_apply 0))

theorem measurable_driftedWienerPath (ℓ : ℝ≥0) (σ : ℝ) :
    Measurable (fun w : C(ℝ≥0, ℝ) => brownianSegment ℓ 0 w + u7mDrift ℓ σ) :=
  (ContinuousMap.measurable_iff_eval.mpr fun u =>
    measurable_const.add
      (continuous_eval_const (⟨u.val, u.property.1⟩ : ℝ≥0)).measurable).add_const _

instance (ℓ : ℝ≥0) (σ : ℝ) : IsProbabilityMeasure (driftedWienerWindowLaw ℓ σ) :=
  by unfold driftedWienerWindowLaw; infer_instance

/-- The mixture `∫ driftedWienerWindowLaw ℓ σ (U) ρ(dσ)` is measurable in the drift. -/
theorem measurable_driftedWienerWindowLaw_apply (ℓ : ℝ≥0) {U : Set C(Icc (0 : ℝ) (ℓ : ℝ), ℝ)}
    (hU : MeasurableSet U) : Measurable fun σ : ℝ => driftedWienerWindowLaw ℓ σ U := by
  have hj : Measurable fun p : ℝ × C(ℝ≥0, ℝ) => brownianSegment ℓ 0 p.2 + u7mDrift ℓ p.1 := by
    refine ContinuousMap.measurable_iff_eval.mpr fun u => ?_
    change Measurable fun p : ℝ × C(ℝ≥0, ℝ) => (0 + p.2 ⟨u.val, u.property.1⟩) + p.1 * u.val
    fun_prop
  have h := measurable_measure_prodMk_left (ν := (scaledPathLaw 2 standardWienerPathLaw :
    Measure C(ℝ≥0, ℝ))) (hj hU)
  convert h using 1
  funext σ
  simp only [driftedWienerWindowLaw]
  rw [Measure.map_apply (measurable_driftedWienerPath ℓ σ) hU]
  rfl

/-- **U7 (literal), `k = 1`: Dau24 Corollary 1.3 / DZ Lemma 2.8.** For a parabolic Airy line
ensemble and a window length `ℓ > 0`, the law of `A(·) - A(0)` on `[0, ℓ]` is at most `C` times
rate-2 Brownian motion. Superseded by `U7mStatement` (ruling R-U7); recorded for comparison. -/
@[expose] def U7LiteralStatement : Prop :=
  ∀ P : ProbabilityMeasure LineEnsemble, IsParabolicAiryLineEnsembleLaw P →
    ∀ ℓ : ℝ≥0, 0 < ℓ → ∃ C : ℝ≥0, ∀ U : Set C(Icc (0 : ℝ) (ℓ : ℝ), ℝ), MeasurableSet U →
      (P : Measure LineEnsemble).map (airyIncrementWindow ℓ 0) U ≤ C * wienerWindowLaw ℓ U

/-- **U7m (ruling R-U7; DAU24-PLAN §1.4, Theorem 2.6).** For a parabolic Airy line ensemble and
a window length `ℓ > 0` there are `C, c > 0` and a probability `ρ` on drifts with
`ρ{|σ| > u} ≤ C e^{-c u}` such that for every Borel `U ⊆ C([0, ℓ])`,
`P(A(·) - A(0) ∈ U) ≤ C ∫ P(W + σ·id ∈ U) ρ(dσ)`, `W` rate-2 Brownian motion from `0`. -/
@[expose] def U7mStatement : Prop :=
  ∀ P : ProbabilityMeasure LineEnsemble, IsParabolicAiryLineEnsembleLaw P →
    ∀ ℓ : ℝ≥0, 0 < ℓ → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧
        (∀ u : ℝ, 0 ≤ u → ρ {σ | u < |σ|} ≤ ENNReal.ofReal (C * Real.exp (-(c * u)))) ∧
        ∀ U : Set C(Icc (0 : ℝ) (ℓ : ℝ), ℝ), MeasurableSet U →
          (P : Measure LineEnsemble).map (airyIncrementWindow ℓ 0) U ≤
            ENNReal.ofReal C * ∫⁻ σ, driftedWienerWindowLaw ℓ σ U ∂ρ

/-- U7m on every window `[a, a + ℓ]`. Here `C`, `c` and `ρ` may depend on `a`, so this is not the
form
DZ §4 needs at a moving window: there, apply `U7mStatement` at `a = 0` (or on one large fixed
window)
and recentre with `map_airyIncrementWindow_shift`, which shifts the drift by `-2a`. -/
@[expose] def U7mWindowStatement : Prop :=
  ∀ P : ProbabilityMeasure LineEnsemble, IsParabolicAiryLineEnsembleLaw P →
    ∀ (ℓ : ℝ≥0), 0 < ℓ → ∀ a : ℝ, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧
        (∀ u : ℝ, 0 ≤ u → ρ {σ | u < |σ|} ≤ ENNReal.ofReal (C * Real.exp (-(c * u)))) ∧
        ∀ U : Set C(Icc (0 : ℝ) (ℓ : ℝ), ℝ), MeasurableSet U →
          (P : Measure LineEnsemble).map (airyIncrementWindow ℓ a) U ≤
            ENNReal.ofReal C * ∫⁻ σ, driftedWienerWindowLaw ℓ σ U ∂ρ

end KPZIdentification.Dau24.Interface

end
