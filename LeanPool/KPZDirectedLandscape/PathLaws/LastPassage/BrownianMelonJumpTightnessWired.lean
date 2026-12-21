/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonJumpTightness
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonJumpPointwiseWired

/-! # Brownian melon jump tightness wired -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal ProbabilityTheory
open PathLaws.DL

local macro "realJump(" n:term ", " B:term ", " j:term ", " x:term ", " y:term ", " hx:term ")" :
  term =>
  `(if hj : $j < $n then
      if hg : airySheetPhysicalStart ⟨$n + 1, Nat.succ_pos $n⟩ $x ≤
        rescaledMelonTime ⟨$n + 1, Nat.succ_pos $n⟩ $y then
        sheetMelonJumpAt (sheetBrownianMelon $n $B)
          ⟨(airySheetPhysicalStart ⟨$n + 1, Nat.succ_pos $n⟩ $x,
            rescaledMelonTime ⟨$n + 1, Nat.succ_pos $n⟩ $y), hg⟩
          (by
            have h : 0 < $x := $hx
            unfold airySheetPhysicalStart
            positivity) ⟨$j, hj⟩
      else 0
    else 0)

namespace PathLaws.LastPassage

variable (β : ProbabilityMeasure SheetBrownianEnvironment)
variable (hB : ∀ i : ℤ, IsTwoSidedBrownianReal (fun B : SheetBrownianEnvironment => B i)
  β.toMeasure)
variable (hind : iIndepFun (fun i (B : SheetBrownianEnvironment) => B i) β.toMeasure)

local notation "jointLaw(" law ")" => (fun n : ℕ =>
  ProbabilityMeasure.map law (sheetBrownianJointReadout n))

include hB hind in
/-- DOV `L:zk-unif-bound` supplies an eventual lower cutoff at a rank at
least the requested rank, by `PathLaws.LastPassage.brownian_melon_jump_eventual_lower_tail_of_deps`.
-/
theorem brownian_melon_jump_eventual_lower_tail (x : ℝ) (hx : 0 < x) (y : ℝ)
    (j : ℕ) (η : ℝ≥0∞) (hη : 0 < η) :
    ∃ k : ℕ, j ≤ k ∧ ∃ L : ℝ, ∀ᶠ n : ℕ in atTop,
      β.toMeasure {B | realJump(n, B, k, x, y, hx) < L} ≤ η := by
  exact brownian_melon_jump_eventual_lower_tail_of_deps β
    (PathLaws.DL.brownian_melon_jump_pointwise_summable β hB hind) x hx y j η hη

include hB hind in
/-- DOV `L:zk-unif-bound` gives tightness of each fixed-rank jump law, by
`PathLaws.LastPassage.brownian_melon_jump_fixed_rank_tight_of_deps`. -/
theorem brownian_melon_jump_fixed_rank_tight (x : ℝ) (hx : 0 < x) (y : ℝ) (j : ℕ) :
    IsTightMeasureSet (range fun n : ℕ =>
      (β.map (fun B => realJump(n, B, j, x, y, hx))).toMeasure) := by
  exact brownian_melon_jump_fixed_rank_tight_of_deps β
    (PathLaws.DL.brownian_melon_jump_pointwise_summable β hB hind) x hx y j

include hB hind in
/-- DOV `L:zk-unif-bound` gives tightness of the rational jump readouts, by
`PathLaws.LastPassage.sheet_melon_jump_marginal_tight_of_deps`. -/
theorem sheet_melon_jump_marginal_tight (a : SheetJumpIndex) :
    IsTightMeasureSet (range fun n : ℕ =>
      ((jointLaw(β) n).map (fun q => q.2.2.1 a)).toMeasure) := by
  exact sheet_melon_jump_marginal_tight_of_deps β
    (PathLaws.DL.brownian_melon_jump_pointwise_summable β hB hind) a

end PathLaws.LastPassage
