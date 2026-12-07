/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.PentagonalNumberTheoremAnalytic.Franklin.FormalPowerSeries
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_euler_pentagonal_number_theorem_packaged :
    ∀ (n : ℕ),
      (∃ (k : ℤ),
          (↑n : ℤ) = k * (3 * k - 1) / 2 ∧
            HSub.hSub (α := ℤ) (↑(PentagonalNumberTheorem.Franklin.pe n) : ℤ)
                (↑(PentagonalNumberTheorem.Franklin.po n) : ℤ) =
              (-1) ^ k.natAbs) ∨
        (¬∃ (k : ℤ), (↑n : ℤ) = k * (3 * k - 1) / 2) ∧
          HSub.hSub (α := ℤ) (↑(PentagonalNumberTheorem.Franklin.pe n) : ℤ)
              (↑(PentagonalNumberTheorem.Franklin.po n) : ℤ) =
            0 :=
  _root_.PentagonalNumberTheorem.Franklin.euler_pentagonal_number_theorem_packaged
