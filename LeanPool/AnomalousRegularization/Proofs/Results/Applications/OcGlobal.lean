/-
Copyright (c) 2026 Scott Armstrong and Vlad Vicol. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Vlad Vicol
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.
module

import LeanPool.AnomalousRegularization.Proofs.FinalAssembly.Roots
import LeanPool.AnomalousRegularization.Proofs.Results.Construction.PreservationSuccessor
public import LeanPool.AnomalousRegularization.Statements.Construction.IsAdmissibleQ
public import LeanPool.AnomalousRegularization.Statements.Construction.IsFastProfile
public import LeanPool.AnomalousRegularization.Statements.Construction.IsOCStreamSeq
public import LeanPool.AnomalousRegularization.Statements.Construction.OcBandSet
public import LeanPool.AnomalousRegularization.Statements.Definitions.CsNormLe
public import LeanPool.AnomalousRegularization.Statements.Definitions.IsWeakSolutionOn

/-! Proof of `oc_global` (the statement below is a copy of its text): the conditional assembly
`ocGlobal_of_preservation` (module `Proofs.FinalAssembly.Roots`) at the `preservation_successor`
proof. -/

@[expose] public section

open MeasureTheory Filter Topology Homogenization AVenhance AVRegularity.Applications

namespace AVRegularity.Providers

/-- **Global interior regularity**. Theorem A of the paper follows from it. -/
theorem oc_global (α s : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 3)
    (hs₀ : 0 < s) (hs₁ : s < (1 - α) / 2) (q : ℝ) (hq : IsAdmissibleQ α s q)
    (ζ : ℝ → ℝ) (hζ : IsFastProfile ζ) :
    ∃ Λ₀ : ℕ, 128 ≤ Λ₀ ∧ ∀ Λ : ℕ, Λ₀ ≤ Λ →
      ∀ Φ : ℕ → ℝ → Vec 2 → ℝ, IsOCStreamSeq α q Λ ζ Φ →
        ∀ b : ℝ → Vec 2 → Vec 2,
          (∀ t x, Tendsto (fun M => streamVel (Φ M) t x) atTop (𝓝 (b t x))) →
          ∀ t₀ T : ℝ, 0 < t₀ → t₀ < T → ∃ C : ℝ,
            ∀ a : ℝ, ∀ κ ∈ ocBandSet α q Λ, ∀ f : Vec 2 → ℝ, MemL2On unitCube f →
            ∀ θ : ℝ → Vec 2 → ℝ, IsWeakSolutionOn b κ a (a + T) f θ →
              ∃ Θ : ℝ → Vec 2 → ℝ,
                ContinuousOn (fun p : ℝ × Vec 2 => Θ p.1 p.2)
                  (Set.Icc (a + t₀) (a + T) ×ˢ Set.univ) ∧
                ∀ t ∈ Set.Icc (a + t₀) (a + T),
                  IsZ2Periodic (Θ t) ∧ Θ t =ᵐ[volume.restrict unitCube] θ t ∧
                  CsNormLe s (Θ t) (C * Real.sqrt (l2NormSq f)) :=
  Endgame.ocGlobal_of_preservation preservation_successor α s hα₀ hα₁ hs₀ hs₁ q hq ζ hζ

end AVRegularity.Providers
