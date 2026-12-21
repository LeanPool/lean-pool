/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonJumpPointwise
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonLongBoundWired

/-! # Brownian melon jump pointwise wired -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology ENNReal

namespace PathLaws.DL
open PathLaws.BrownianBridgeGibbs

section BrownianEnvironment
variable (β : ProbabilityMeasure SheetBrownianEnvironment)
variable (hB : ∀ i : ℤ, IsTwoSidedBrownianReal (fun B : SheetBrownianEnvironment => B i)
  β.toMeasure)
variable (hind : iIndepFun (fun i (B : SheetBrownianEnvironment) => B i) β.toMeasure)

include hB hind in
/-- DOV `L:zk-unif-bound`, `E:triangle2` to `E:with-part`, bounds the
probability of a seam that is both far away and above the deficit threshold.
This applies `brownian_melon_far_seam_summable_of_deps` to
`brownian_melon_longbound`. -/
theorem brownian_melon_far_seam_summable (x : ℝ) (hx : 0 < x) (y : ℝ)
    (ε : ℝ) (hε : 0 < ε) :
    let c := (min 1 (ε * Real.sqrt x)) ^ 2 / 4
    (∑' j : ℕ, Filter.limsup (fun n : ℕ =>
      if hj : j < n then
        let N : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
        let l := airySheetPhysicalStart N x
        let r := rescaledMelonTime N y
        if hg : l ≤ r then
          let I : TimeInterval := ⟨(l, r), hg⟩
          let size : {s : ℝ // 0 < s} := ⟨(n + 1 : ℝ), by positivity⟩
          β.toMeasure {B | ∃ s : Icc l r,
            ε * Real.sqrt (j + 1) <
              |airySheetClockInverse N s + Real.sqrt ((j + 1) / (2 * x))| ∧
            let f : RowProfiles (((n - j - 1) + 1) + j) := fun i =>
              sheetMelonRows (sheetBrownianMelon n B) ⟨i.val, by omega⟩
            (-c) * Real.sqrt ((j + 1) * x) <
              melonSeamF (n - j - 1) j f I size x s +
                melonSeamG (n - j - 1) j f I size y s}
        else 0
      else 0) atTop) ≠ ∞ := by
  have hlong := @brownian_melon_longbound
  exact @brownian_melon_far_seam_summable_of_deps β hB hind hlong x hx y ε hε

local macro "realJump(" n:term ", " B:term ", " j:term ", " x:term ", " y:term ", " hx:term ")" :
  term =>
  `(if hj : $j < $n then
      let N : ℕ+ := ⟨$n + 1, Nat.succ_pos $n⟩
      let l := airySheetPhysicalStart N $x
      let r := rescaledMelonTime N $y
      if hg : l ≤ r then sheetMelonJumpAt (sheetBrownianMelon $n $B) ⟨(l, r), hg⟩
        (by have h : 0 < $x := $hx; dsimp [l, airySheetPhysicalStart]; positivity) ⟨$j, hj⟩
      else 0
    else 0)

include hB hind in
/-- DOV `L:zk-unif-bound` and `E:Hnxy` give the pointwise summable
large-rank deviations of the actual greatest-optimizer jump. This applies
`brownian_melon_jump_pointwise_summable_of_deps` to `brownian_melon_longbound`. -/
theorem brownian_melon_jump_pointwise_summable (x : ℝ) (hx : 0 < x) (y : ℝ)
    (ε : ℝ) (hε : 0 < ε) :
    (∑' j : ℕ, Filter.limsup (fun n : ℕ =>
      β.toMeasure {B | ε * Real.sqrt (j + 1) <
        |realJump(n, B, j, x, y, hx) + Real.sqrt ((j + 1) / (2 * x))|}) atTop) ≠ ∞ := by
  have hlong := @brownian_melon_longbound
  exact @brownian_melon_jump_pointwise_summable_of_deps β hB hind hlong x hx y ε hε

end BrownianEnvironment
end PathLaws.DL
