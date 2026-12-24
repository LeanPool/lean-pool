/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonClosePathLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonJumpLimitWired
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonJumpTightnessWired

/-! # Brownian melon close path limit wired -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

namespace PathLaws.DL

open PathLaws.BrownianBridgeGibbs

noncomputable section

local macro "realJump(" n:term ", " B:term ", " j:term ", " x:term ", " y:term ", " hx:term ")" :
  term =>
  `(if hj : $j < $n then
      if hg : airySheetPhysicalStart ⟨$n + 1, Nat.succ_pos $n⟩ $x ≤
        rescaledMelonTime ⟨$n + 1, Nat.succ_pos $n⟩ $y then
        sheetMelonJumpAt (sheetBrownianMelon $n $B)
          ⟨(airySheetPhysicalStart ⟨$n + 1, Nat.succ_pos $n⟩ $x,
            rescaledMelonTime ⟨$n + 1, Nat.succ_pos $n⟩ $y), hg⟩
          (mul_nonneg (mul_nonneg zero_le_two (le_of_lt $hx))
            (Real.rpow_nonneg (Nat.cast_nonneg ($n + 1)) _)) ⟨$j, hj⟩
      else 0
    else 0)

local macro "closeProb(" β:term ", " x:term ", " y:term ", " z:term ", " ε:term ", " n:term ")" :
  term =>
  `(let h : ℝ := 2 * (($n + 2 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3)
    if ha : ($x - $ε) * h ≤ 1 + $y * h then
      if hb : ($x + $ε) * h ≤ 1 + $z * h then
        if hε : 0 < $ε then
          if hx : $ε < $x then
            if hyz : $y < $z then
              melonCloseDisjointProbability ($β).toMeasure $x $y $z $ε $n
                (fun i (B : SheetBrownianEnvironment) => sheetBrownianRows ($n + 1) B i)
                hyz hε hx ha hb
            else 0
          else 0
        else 0
      else 0
    else 0)

variable (β : ProbabilityMeasure SheetBrownianEnvironment)
variable (hB : ∀ j : ℤ,
  IsTwoSidedBrownianReal (fun B : SheetBrownianEnvironment => B j) β.toMeasure)
variable (hind : iIndepFun (fun j (B : SheetBrownianEnvironment) => B j) β.toMeasure)

include hB hind in
/-- DOV `E:brown-path'` and `L:close-not-dj` show that every subsequential
terminal jump limit is supported on strictly negative times.
Source: DOV `E:brown-path'` and `L:close-not-dj`. -/
theorem melon_close_top_jump_every_limit_negative_provider
    (y z : ℝ) (hyz : y < z) (d : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (T : ProbabilityMeasure ℝ)
    (hT : Tendsto (fun n => β.map (fun B =>
      realJump(d n, B, 0, 2 * (z - y), 0, mul_pos (by norm_num) (sub_pos.mpr hyz))))
      atTop (𝓝 T)) :
    T.toMeasure (Ici 0) = 0 := by
  exact melon_close_top_jump_every_limit_negative_of_deps β hB hind
    (PathLaws.LastPassage.brownian_melon_jump_fixed_rank_tight β hB hind)
    (ae_melon_jump_limit_asymptotic.{0} β hB hind)
    y z hyz d hd T hT

include hB hind in
/-- DOV `L:close-not-dj` and `E:close-not-dj` give the vanishing iterated
disjointness probability for nearby greatest-optimizer paths.
Source: DOV `L:close-not-dj` and `E:close-not-dj`. -/
theorem brownian_melon_close_path_iterated_probability_limit_provider
    (x : ℝ) (hx : 0 < x) (y z : ℝ) (hyz : y < z) :
    Tendsto (fun ε : ℝ => Filter.limsup (fun n : ℕ =>
      closeProb(β, x, y, z, ε, n)) atTop) (𝓝[>] 0) (𝓝 0) := by
  exact brownian_melon_close_path_iterated_probability_limit_of_deps β hB hind
    (PathLaws.LastPassage.brownian_melon_jump_fixed_rank_tight β hB hind)
    (ae_melon_jump_limit_asymptotic.{0} β hB hind)
    x hx y z hyz

end
end PathLaws.DL
