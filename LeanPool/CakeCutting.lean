/-
Copyright (c) 2026 Lorenzo Coacci. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lorenzo Coacci
-/

module

public import LeanPool.CakeCutting.Basic
public import LeanPool.CakeCutting.CutAndChoose
public import LeanPool.CakeCutting.DubinsSpanier
public import LeanPool.CakeCutting.LowerBound
public import LeanPool.CakeCutting.RobertsonWebb
public import LeanPool.CakeCutting.SelfridgeConway
public import LeanPool.CakeCutting.SharpBound
public import LeanPool.CakeCutting.ThreeAgents
public import LeanPool.CakeCutting.Tools
public import Mathlib.Probability.CDF
import Mathlib.Tactic.Linarith

/-!
# Query lower bounds for envy-free cake cutting

Source: url:https://hexagonmath.org/2612.02773v1
Authors: Lorenzo Coacci
Status: verified
Main declarations: `Cake.three_agents_six`, `Cake.combined_lower_bound`, `Cake.selfridge_conway`,
  `Cake.dubins_spanier`
Tags: cake-cutting, fair-division, query-complexity
MSC: 91B32, 68Q17
-/

/-
Upstream: https://github.com/lollococce/lean-envy-free-cake-cutting
Commit: fa71822dfe0b6d3df6096e31ae36388138dd1975

MIT License

Copyright (c) 2026 Lorenzo Coacci

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

public section

open MeasureTheory Set ProbabilityTheory Filter Topology

namespace Cake

/-- The CDF of an atomless probability measure on ℝ is continuous. -/
lemma continuous_cdf_of_noAtoms (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    Continuous (cdf ν) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [continuousAt_iff_continuous_left_right]
  refine ⟨?_, (cdf ν).right_continuous x⟩
  rw [← continuousWithinAt_Iio_iff_Iic, (cdf ν).mono.continuousWithinAt_Iio_iff_leftLim_eq]
  have h := (cdf ν).measure_singleton x
  rw [measure_cdf, MeasureTheory.measure_singleton] at h
  have h1 : cdf ν x - Function.leftLim (cdf ν) x ≤ 0 := ENNReal.ofReal_eq_zero.1 h.symm
  have h2 : Function.leftLim (cdf ν) x ≤ cdf ν x := (cdf ν).mono.leftLim_le le_rfl
  linarith

end Cake
