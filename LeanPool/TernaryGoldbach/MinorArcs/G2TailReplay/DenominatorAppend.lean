/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailNumCore

/-! # The state walk does not read previously appended denominators -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

/-- Preserve a previously constructed denominator suffix in the state. -/
def SV.appendDenominators (s : SV) (denominators : List ℕ) : SV :=
  {s with dl := s.dl ++ denominators}

theorem stepV_appendDenominators (k : ℕ) (s : SV) (denominators : List ℕ) :
    stepV k (s.appendDenominators denominators) = (stepV k s).appendDenominators denominators := by
  simp only [stepV, SV.appendDenominators]
  split_ifs <;> rfl

theorem walkV_appendDenominators (length k : ℕ) (s : SV) (denominators : List ℕ) :
    walkV length k (s.appendDenominators denominators) =
      (walkV length k s).appendDenominators denominators := by
  induction length generalizing k s with
  | zero => rfl
  | succ length ih => simp only [walkV, stepV_appendDenominators, ih]

theorem replay_with_denominator_suffix {length k : ℕ} {before after : SV} {new : List ℕ}
    (result : walkV length k { before with dl := [] } = { after with dl := new })
    (denominators : new ++ before.dl = after.dl) :
    walkV length k before = after := by
  have h := walkV_appendDenominators length k { before with dl := [] } before.dl
  rw [result] at h
  simpa only [SV.appendDenominators, List.nil_append, denominators] using h

end TernaryGoldbach.MinorArcs.G2TailNum
