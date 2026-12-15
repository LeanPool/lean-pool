/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.AnalyticFamily.JointAnalyticity
public import LeanPool.Hilbert16.Proof.Analysis.AnalyticCoordinatePartials
public import LeanPool.Hilbert16.Proof.PositiveWord.LegalDomain

/-! # Analyticity of the first-variation quotient

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.2, lines 310–325.
The stored short base is used literally. No equality of endpoint derivatives with the
zero-parameter evaluator is needed for this regularity assertion.
-/

@[expose] public section

namespace Hilbert16

open Set
open scoped BigOperators

/-- The actual first variation divided by the stored base is analytic near the tube.
Source: §3.2, lines 310–315. Joint analyticity of the legal evaluator gives analyticity
of its parameter derivative. Restrict that derivative to parameter zero. The legal
short base is analytic and strictly positive, so division preserves analyticity.
This also covers singleton tubes and families with no selected roots. -/
theorem analytic_family_variation_quotient {n b M : ℕ} (A : AnalyticFamily n b M) :
    AnalyticOnNhd ℝ (fun x ↦ A.forward.firstVariation x / A.base.eval x)
      (Icc A.lower A.upper) := by
  intro x hx
  let H : ℝ × ℝ → ℝ := fun q ↦ (A.forward.word q.1).eval q.2
  let Ω := {q | AnalyticAt ℝ H q}
  have hΩ : IsOpen Ω := isOpen_analyticAt ℝ H
  have hzero : |(0 : ℝ)| ≤ A.radius := by simpa using A.radius_pos.le
  have hxΩ : (0, x) ∈ Ω := by
    apply PositiveWordFamily.analyticAt_eval
    · intro s hs
      obtain ⟨ha, hc, hn⟩ := A.forward_analytic s hs
      have hz : (0 : ℝ) ∈ Icc (-A.radius) A.radius :=
        ⟨neg_nonpos.mpr A.radius_pos.le, A.radius_pos.le⟩
      exact ⟨fun t ht ↦ by simpa only [mem_singleton_iff.mp ht] using ha 0 hz,
        fun t ht ↦ by simpa only [mem_singleton_iff.mp ht] using hc 0 hz,
        fun t ht ↦ by simpa only [mem_singleton_iff.mp ht] using hn 0 hz⟩
    · exact (A.forward_legal 0 hzero).mono (singleton_subset_iff.mpr hx)
  have hpartial := (analytic_coordinate_partials H Ω hΩ (fun _ h ↦ h)).1 (0, x) hxΩ
  have hv : AnalyticAt ℝ A.forward.firstVariation x :=
    hpartial.comp (analyticAt_const.prod analyticAt_id)
  have hlegal : A.base.LegalOn {x} := A.base_legal.mono (singleton_subset_iff.mpr hx)
  have hb := (PositiveWord.word_legal_domain A.base).2.2.2.2.2.2.2.2.1 x hlegal
  have hp : 0 < A.base.eval x := by
    simpa [PositiveWord.prefixEval] using A.base_legal x hx A.base.length le_rfl
  exact hv.div hb (ne_of_gt hp)

end Hilbert16
