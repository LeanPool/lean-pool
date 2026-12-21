/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Config.Coordinates
import Mathlib.Probability.ConditionalProbability

/-! Strictly ordered integer coordinates gain at least one unit of spatial
separation per step in the reversed labels. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
theorem tasep_rev_spacing {N : ℕ} (z : Config N) {a b : Fin N} (hab : a ≤ b) :
    z.val a.rev + ((b.val : ℤ) - a.val) ≤ z.val b.rev := by
  cases N with
  | zero => exact Fin.elim0 a
  | succ N =>
    have hmono : Monotone (fun k : Fin (N + 1) => z.val k.rev - (k.val : ℤ)) := by
      apply Fin.monotone_iff_le_succ.mpr
      intro k
      have hstep : k.castSucc < k.succ := Fin.lt_def.mpr (Nat.lt_succ_self k.val)
      have hpos := z.property (Fin.rev_strictAnti hstep)
      change z.val k.castSucc.rev - (k.val : ℤ) ≤
        z.val k.succ.rev - ((k.val + 1 : ℕ) : ℤ)
      omega
    have hgap := hmono hab
    change z.val a.rev - (a.val : ℤ) ≤ z.val b.rev - (b.val : ℤ) at hgap
    omega

end KPZDirectedLandscape.TASEP
