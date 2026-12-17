/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19ClockBias.Inference
meta import LeanPoolLinters.Challenge

/-! # Material clocks and transient C19 inference -/

challenge_pair

open LeanEinstein LeanEinstein.Stage2 Filter Dent Dent.Inference
open scoped Topology

public theorem problem_scalar_read :
    ∀ (x y : Dent.Slice) (i : Dent.Site), y.p i ≠ 0 →
      clockFrom (pulses (x.p i) (y.p i) ((advance x y).p i)) =
        V37CycleClockLoad.clock (state y) i :=
  Dent.Inference.scalar_read

public theorem problem_material_window :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), MaterialReadout s :=
  Dent.Inference.material_window

public theorem problem_scalar_witness :
    ∃ s : ℝ, 0 < s ∧ MaterialReadout s ∧
      0 < excess 5 s ∧ 2 * excess 5 s < source (path 5 s) O ∧
      source (path 5 s) O = source (path (-5) s) O ∧
      source (path (-5) s) O < excess (-5) s :=
  Dent.Inference.scalar_witness

public theorem problem_zero_tail :
    ∀ (q s : ℝ) (n : ℕ),
      Tendsto (fun i => latticeRadius i *
        (V37CycleClockLoad.clock (state (path q 0 n)) i -
          V37CycleClockLoad.clock (state (path q s n)) i)) cofinite (𝓝 0) :=
  Dent.Inference.zero_tail
