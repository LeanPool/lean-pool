/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rich.Plots
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rich.Tactic.Sqrt

/-! # Penalty estimates for distances, norms and tails -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena
open NSA Growth
variable {g : Scale} {A : Arena g}

namespace Pt
variable {I : NSA.Obj.{3}} {v : I → A.Obj} {x y : ∀ i, (v i).Pt} {t : I → g.R}

@[rich] theorem penalty_d (hx : Richly x) (hy : Richly y) :
    Penalty (fun i => (x i).d (y i)) := by
  unfold d
  apply Penalty.sqrt
  · intro i; rw [← d_sq_pair]; exact sq_nonneg _
  · rich

@[rich] theorem penalty_norm (hx : Richly x) : Penalty (fun i => (x i).norm) := by
  have := petit_ambient hx
  unfold norm; rich

@[rich] theorem penalty_tail (hx : Richly x) (hy : Richly y) (ht : Petit t) :
    Penalty (fun i => (x i).tail (y i) (t i)) := by unfold tail; rich

end Pt
end OAI.NumberTheory.RankCircuits.Arena
