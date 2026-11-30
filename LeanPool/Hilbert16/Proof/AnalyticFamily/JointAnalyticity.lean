/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.AnalyticFamily
public import LeanPool.Hilbert16.Proof.PositiveWord.ConsLegality
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Analytic.Constructions

/-! # Joint Analyticity -/

@[expose] public section

namespace Hilbert16.PositiveWordFamily

/-- Joint analyticity of the actual evaluator at any legal parameter/input pair.
Source: §1.1, lines 53–78, and §3.3, lines 350–378 of
`Hilbert16_PowerLowerBound_Proof.tex`. Induct over the segment list. Legality gives
a positive input for the first segment and legality of the tail at its output.
On a neighborhood of this positive input, replace the real power by exp(log(x)*nu).
Analytic composition gives the first segment and then the tail. This pointwise
statement also applies to inverse families on their moving image domains. -/
theorem analyticAt_eval (W : PositiveWordFamily) (t x : ℝ)
    (ha : AnalyticOn W {t}) (hl : (word W t).LegalOn {x}) :
    AnalyticAt ℝ (fun z : ℝ × ℝ ↦ (word W z.1).eval z.2) (t, x) := by
  induction W generalizing x with
  | nil => exact analyticAt_snd
  | cons s W ih =>
    have hs := ha s (by simp)
    have ht : AnalyticOn W {t} := fun v hv ↦ ha v (by simp [hv])
    have hh := (PositiveWord.legalOn_cons (s t) (word W t) {x}).mp hl
    have hx : 0 < x := hh.1 (Set.mem_singleton x)
    have he : AnalyticAt ℝ (fun z : ℝ × ℝ ↦ (s z.1).eval z.2) (t, x) := by
      have hfst : AnalyticAt ℝ (fun z : ℝ × ℝ ↦ z.1) (t, x) := analyticAt_fst
      have hsnd : AnalyticAt ℝ (fun z : ℝ × ℝ ↦ z.2) (t, x) := analyticAt_snd
      have h₁ := (hs.1 t (Set.mem_singleton t)).comp hfst
      have h₂ := (hs.2.1 t (Set.mem_singleton t)).comp hfst
      have h₃ := (hs.2.2 t (Set.mem_singleton t)).comp hfst
      have hp := analyticAt_rexp.comp (((analyticAt_log hx).comp hsnd).mul h₃)
      apply (h₁.add (h₂.mul hp)).congr
      filter_upwards [continuousAt_const.eventually_lt continuousAt_snd hx] with z hz
      simp only [PowerSegment.eval, Real.rpow_eq_pow, Real.rpow_def_of_pos hz,
        Function.comp_apply, Pi.add_apply, Pi.mul_apply]
    have htail : (word W t).LegalOn {(s t).eval x} := by
      intro y hy k hk
      rcases Set.mem_singleton_iff.mp hy with rfl
      exact hh.2 _ ⟨x, Set.mem_singleton x, rfl⟩ k hk
    exact (ih ((s t).eval x) ht htail).comp
      (f := fun z : ℝ × ℝ ↦ (z.1, (s z.1).eval z.2)) (analyticAt_fst.prod he)

end Hilbert16.PositiveWordFamily
