/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonJumpLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonJumpPointwiseWired

/-! # Brownian melon jump limit wired -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace PathLaws.DL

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

variable (β : ProbabilityMeasure SheetBrownianEnvironment)
variable (hB : ∀ j : ℤ, IsTwoSidedBrownianReal (fun B : SheetBrownianEnvironment => B j)
  β.toMeasure)
variable (hind : iIndepFun (fun j (B : SheetBrownianEnvironment) => B j) β.toMeasure)

include hB hind in
/-- DOV `E:kinfty` and `E:asym-Z` hold for the fixed-pair subsequential limit,
using `brownian_melon_jump_pointwise_summable` from DOV `L:zk-unif-bound`. -/
theorem ae_melon_jump_limit_asymptotic
    {Ω : Type*} [MeasurableSpace Ω] (μ : ProbabilityMeasure Ω)
    (x : ℝ) (hx : 0 < x) (y : ℝ) (d : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (U : ℕ → ℕ → Ω → ℝ) (hUm : ∀ n j, Measurable (U n j))
    (hU : ∀ n j, μ.map (U n j) = β.map (fun B => realJump(d n, B, j, x, y, hx)))
    (Z : ℕ → Ω → ℝ) (hZm : ∀ j, Measurable (Z j))
    (hZ : ∀ j, ∀ᵐ ω ∂μ.toMeasure, Tendsto (fun n => U n j ω) atTop (𝓝 (Z j ω))) :
    ∀ᵐ ω ∂μ.toMeasure,
      Tendsto (fun j : ℕ => Z j ω / Real.sqrt (j + 1)) atTop
        (𝓝 (-1 / Real.sqrt (2 * x))) ∧
      Tendsto (fun j : ℕ => Z j ω) atTop atBot := by
  exact ae_melon_jump_limit_asymptotic_of_deps β hB hind
    brownian_melon_jump_pointwise_summable μ x hx y d hd U hUm hU Z hZm hZ

include hB hind in
/-- DOV `E:asym-Z` holds simultaneously at rational pairs on the lifted
subsequential trajectory, using `brownian_melon_jump_pointwise_summable`
from DOV `L:zk-unif-bound`. -/
theorem ae_sheet_melon_jump_limit_asymptotic
    (d : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (Γ : ProbabilityMeasure ((ℕ → SheetJointSpace) × (ℕ → SheetBrownianEnvironment)))
    (hβ : ∀ n, Γ.map (fun u => u.2 n) = β)
    (hΓ : ∀ᵐ u ∂Γ.toMeasure,
      (∀ n, sheetBrownianJointReadout (d n) (u.2 n) = u.1 (n + 1)) ∧
      Tendsto (fun n => u.1 (n + 1)) atTop (𝓝 (u.1 0))) :
    ∀ᵐ u ∂Γ.toMeasure, ∀ (x : {x : ℚ // 0 < x}) (y : ℚ),
      Tendsto (fun j : ℕ => (u.1 0).2.2.1 (j, x, y) / Real.sqrt (j + 1)) atTop
        (𝓝 (-1 / Real.sqrt (2 * (x.val : ℝ)))) := by
  exact ae_sheet_melon_jump_limit_asymptotic_of_deps β hB hind
    brownian_melon_jump_pointwise_summable d hd Γ hβ hΓ

end PathLaws.DL
