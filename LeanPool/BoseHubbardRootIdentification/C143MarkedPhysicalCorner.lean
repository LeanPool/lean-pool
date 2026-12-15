/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143FinitePhysicalCorner

/-!
# Marked corner transfer to the physical C143 jet

Combine the capped corner limit with the marked tail estimate, leaving the
actual uncapped-to-capped estimate as the interface from Appendix B.3.
-/

@[expose] public section

open Filter Set
open scoped Topology

noncomputable section
namespace AbPhLean.C143ActualFiniteFockJets

open AbPhLean.C143ActualPermittedAdjointWords
open AbPhLean.C143ActualFiniteFock
open C143MarkedCutoffTransfer

variable {V : Type*} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- The finite physical limit plugs into the exact marked transfer at the
scalar cutoff of Appendix B.4. The remaining premise concerns the actual
uncapped and capped observations at Boolean corners. -/
theorem uncappedCorner_tendsto_of_marked_bound (Q B : ℕ) (G : SimpleGraph (Option V))
    (J U : ℝ) (w : Word) (A : Mat V Q) (F : (Fin w.length → ℝ) → ℂ)
    (hCap : w.length ≤ 2 * Q) {a : ℝ} (ha : 0 ≤ a)
    (hMarked : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ b,
      ‖F (corner h b) - signal Q G J U w A (fun i => J * corner h b i)‖ ≤
        markedBound Q B (a * h)) :
    Tendsto (rectangularDifference F) (𝓝[>] 0)
      (𝓝 ((J : ℂ) ^ w.length * jetRight Q G J U w A)) := by
  let capped : (Fin w.length → ℝ) → ℂ := fun t => signal Q G J U w A (fun i => J * t i)
  let jet := (J : ℂ) ^ w.length * jetRight Q G J U w A
  have hCapped : Tendsto (rectangularDifference capped) (𝓝[>] 0) (𝓝 jet) :=
    finitePhysicalCorner_tendsto Q G J U w A
  have hError : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ b,
      ‖F (corner h b) - capped (corner h b)‖ ≤ markedBound Q B (a * h) := hMarked
  exact tendsto_of_marked_cutoff (m := w.length) (Q := Q) (B := B)
    F capped hCap (a := a) ha jet hError hCapped

end AbPhLean.C143ActualFiniteFockJets
