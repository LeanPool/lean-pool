/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.CutAndProject.Basic
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_main_theorem_geometric_concrete :
    ∀ (α β : ℕ) (h_coprime : α.Coprime β) (ω : ℝ),
      0 ≤ ω →
        ∀ [NeZero (α ^ 2 + β ^ 2)],
          CutAndProject.HasPeriodLength
            (CutAndProject.differenceSequenceUnit α β ω (CutAndProject.multiplier α β h_coprime))
            (if α ^ 2 + β ^ 2 ∣ (⌊ω * (↑α : ℝ)⌋ + ⌊ω * (↑β : ℝ)⌋ + 1).toNat then
              (⌊ω * (↑α : ℝ)⌋ + ⌊ω * (↑β : ℝ)⌋ + 1).toNat / (α ^ 2 + β ^ 2)
            else (⌊ω * (↑α : ℝ)⌋ + ⌊ω * (↑β : ℝ)⌋ + 1).toNat) :=
  _root_.CutAndProject.main_theorem_geometric_concrete
