/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
/- Imports adapted for Lean Pool from WaveTurbulence-dev at 139ea3aa8612. -/

module

public import LeanPool.WaveTurbulence.Foundations.Incoh.RawSourceIntegral
public import LeanPool.WaveTurbulence.Foundations.Incoh.RootCausalSource

/-!
# Exact raw source agreement of the moving-cell tree extension

The finite cover need only cover each actual root momentum separately.
Pointwise Fubini and the actual causal source identity identify the full
moving-cell spectral extension with the raw unlocalized source operator.
-/

public section
noncomputable section
open MeasureTheory Set
open scoped ContDiff ENNReal

namespace WaveTurbulence.Incoh

/-- The literal raw source tree kernel with its original external causal root constraints. -/
@[expose] def MomentumTreeData.sourceTreeKernel {d n m w : ℕ}
    (P : MomentumTreeData n m w) (ζ : Circle) (R : RootCoordinates n)
    (L γ δ : ℝ) (Q : Fin n → LayerLink d) (I : Set (Fin n → Fin 2 → ℝ))
    (f : Fin m → Mom d → ℂ) (t : Fin 2 → ℝ) (k : Mom d) : ℂ :=
  P.sourceIntegral ζ L γ δ Q (I ∩ R.causalRootCut t) f k

end WaveTurbulence.Incoh
