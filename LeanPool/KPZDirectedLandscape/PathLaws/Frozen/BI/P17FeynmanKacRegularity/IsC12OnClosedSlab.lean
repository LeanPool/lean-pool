/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-! # Is C12 on closed slab -/

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

/-- Joint time and space regularity, with one time derivative and two spatial derivatives on the
slab. -/
def IsC12OnClosedSlab {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ≥0) (F timeDeriv : ℝ → E → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × E => F p.1 p.2) (Icc 0 (T : ℝ) ×ˢ univ) ∧
  (∀ q ∈ Icc 0 (T : ℝ), ContDiff ℝ 2 (F q)) ∧
  ContinuousOn (fun p : ℝ × E => fderiv ℝ (F p.1) p.2)
    (Icc 0 (T : ℝ) ×ˢ univ) ∧
  ContinuousOn (fun p : ℝ × E => fderiv ℝ (fderiv ℝ (F p.1)) p.2)
    (Icc 0 (T : ℝ) ×ˢ univ) ∧
  ContinuousOn (fun p : ℝ × E => timeDeriv p.1 p.2) (Icc 0 (T : ℝ) ×ˢ univ) ∧
  (∀ q ∈ Icc 0 (T : ℝ), ∀ x,
    HasDerivWithinAt (fun r => F r x) (timeDeriv q x) (Icc 0 (T : ℝ)) q)

end PathLaws

end
