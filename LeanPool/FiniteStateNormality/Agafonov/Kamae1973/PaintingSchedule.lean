/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.PaintingParameters
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Predetermined tolerances and painting parameters

This module fixes the tolerance and finite-stage parameter package before any
stage endpoints are selected.  It formalizes the quantifier order used in
Kamae (1973), Section 3.5.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open Filter Topology

/-- The geometric tolerance assigned to stage `k` in the predetermined
painting schedule of Kamae (1973), Section 3.5. -/
noncomputable def paintingTolerance (k : ℕ) : ℝ :=
  1 / (2 : ℝ) ^ (k + 20)

/-- Every tolerance in the predetermined schedule is positive, as required in
the parameter choice of Kamae (1973), Section 3.5. -/
theorem paintingTolerance_pos (k : ℕ) :
    0 < paintingTolerance k := by
  unfold paintingTolerance
  exact one_div_pos.mpr
    (pow_pos (show (0 : ℝ) < 2 by norm_num) _)

/-- Every tolerance is at most `1 / 16`, so the finite-stage parameter theorem
applies at every stage of Kamae (1973), Section 3.5. -/
theorem paintingTolerance_le_sixteenth (k : ℕ) :
    paintingTolerance k ≤ 1 / 16 := by
  unfold paintingTolerance
  have hpow :
      (2 : ℝ) ^ 4 ≤ (2 : ℝ) ^ (k + 20) := by
    exact pow_le_pow_right₀
      (show (1 : ℝ) ≤ 2 by norm_num) (by omega)
  calc
    1 / (2 : ℝ) ^ (k + 20) ≤ 1 / (2 : ℝ) ^ 4 :=
      one_div_le_one_div_of_le
        (pow_pos (show (0 : ℝ) < 2 by norm_num) 4) hpow
    _ = 1 / 16 := by norm_num

/-- The finite painting parameters chosen before endpoint extraction at stage
`k`, following Kamae (1973), Section 3.5. -/
noncomputable def stageParameters {b : ℕ}
    (P : LetterDistribution b) (k : ℕ) :
    PaintingParameters P (k + 1) (paintingTolerance k) :=
  Classical.choice
    (exists_paintingParameters P (k + 1)
      (Nat.succ_le_succ (Nat.zero_le k))
      (paintingTolerance k)
      (paintingTolerance_pos k)
      (paintingTolerance_le_sixteenth k))

/-- The predetermined geometric tolerances converge to zero, as used in the
stage limit argument of Kamae (1973), Section 3.5. -/
theorem tendsto_paintingTolerance :
    Tendsto paintingTolerance atTop (𝓝 0) := by
  have hgeom :
      Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num) (by norm_num)
  have hshift :
      Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 20))
        atTop (𝓝 0) :=
    hgeom.comp (tendsto_add_atTop_nat 20)
  have hfun :
      paintingTolerance = fun k : ℕ => (1 / 2 : ℝ) ^ (k + 20) := by
    funext k
    exact (one_div_pow (2 : ℝ) (k + 20)).symm
  rw [hfun]
  exact hshift

end Agafonov.Kamae1973
