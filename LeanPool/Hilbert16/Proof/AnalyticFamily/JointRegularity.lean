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
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Joint Regularity -/

@[expose] public section

namespace Hilbert16.PositiveWordFamily

/-- Joint C² regularity of a legal analytic word family at a reference parameter.
Source: §1.1, lines 53–78 of `Hilbert16_PowerLowerBound_Proof.tex`.
Proof: induct over the actual segment list. The empty word is the spatial projection.
At a cons, legality makes the input positive and the tail legal at the first output.
Analytic scalar coefficients are C²; the positive-base variable power is C². Compose
this first segment, retaining the parameter, with the inductive tail evaluation. -/
theorem contDiffAt_eval (W : PositiveWordFamily) (t x : ℝ)
    (ha : AnalyticOn W {t}) (hl : (word W t).LegalOn {x}) :
    ContDiffAt ℝ 2 (fun z : ℝ × ℝ ↦ (word W z.1).eval z.2) (t, x) := by
  induction W generalizing x with
  | nil => exact contDiffAt_snd
  | cons s W ih =>
    have hs := ha s (by simp)
    have ht : AnalyticOn W {t} := fun v hv ↦ ha v (by simp [hv])
    have hh := (PositiveWord.legalOn_cons (s t) (word W t) {x}).mp hl
    have hx : 0 < x := hh.1 (Set.mem_singleton x)
    have he : ContDiffAt ℝ 2 (fun z : ℝ × ℝ ↦ (s z.1).eval z.2) (t, x) := by
      have h₁ := (hs.1 t (Set.mem_singleton t)).contDiffAt (n := 2)
      have h₂ := (hs.2.1 t (Set.mem_singleton t)).contDiffAt (n := 2)
      have h₃ := (hs.2.2 t (Set.mem_singleton t)).contDiffAt (n := 2)
      exact (h₁.comp (t, x) contDiffAt_fst).add
        ((h₂.comp (t, x) contDiffAt_fst).mul
          (contDiffAt_snd.rpow (h₃.comp (t, x) contDiffAt_fst) (ne_of_gt hx)))
    have htail : (word W t).LegalOn {(s t).eval x} := by
      intro y hy k hk
      rcases Set.mem_singleton_iff.mp hy with rfl
      exact hh.2 _ ⟨x, Set.mem_singleton x, rfl⟩ k hk
    exact (ih ((s t).eval x) ht htail).comp (t, x) (contDiffAt_fst.prodMk he)

end Hilbert16.PositiveWordFamily
