/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.RightSums
public import LeanPool.LiYau.Interval.Cutoff

/-! # Right endpoint sums in the Neumann form norm -/

@[expose] public section

open MeasureTheory Set Metric Filter Topology
open scoped ContDiff

namespace LiYau.Interval

lemma right_sums {g d : ℝ → F} {h : ℝ} (hh : 0 < h)
    (hd : ∀ t ∈ Icc 0 h, HasDerivAt g (d t) t) (hc : ContinuousOn d (Icc 0 h)) :
    Tendsto (fun n : ℕ => g h - g 0 - ∑ i ∈ Finset.range n,
      (h / n) • d (((i:ℝ)+1)*h/n)) atTop (𝓝 0) :=
  FormData.right_sums hh hd hc

end LiYau.Interval
