/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Options
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Relating a terminal-price problem to free-terminal reduced costs at the tilt slope. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

theorem repair_tilted_cost_difference {μ : PtNorm 1} {t tq : ℝ} {L : ℕ} {a b y w : ℤ}
    (ω : Config 1) (p : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b w)) :
    kernelCost μ t ω p - (deriv (slopeCost μ) tq - deriv (slopeCost μ) t) * (w : ℝ) =
      reducedCost μ tq (deriv (slopeCost μ) tq) ω p +
        ((slopeCost μ tq - deriv (slopeCost μ) tq * tq -
            dualSlopeCost μ (deriv (slopeCost μ) t)) * ((b - a : ℤ) * (L : ℤ)) -
          (deriv (slopeCost μ) tq - deriv (slopeCost μ) t) * y) := by
  simp only [kernelCost, kernelPrice, reducedCost, tangentLine, cutSite, vtx,
    Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  ring

theorem repair_abs_lineOffset_le {t tq : ℝ} {x : Vertex 1} :
    |lineOffset t 0 x| ≤ |lineOffset tq 0 x| + |tq - t| * |(x.1 : ℝ)| := by
  have he : lineOffset t 0 x = lineOffset tq 0 x + (tq - t) * x.1 := by
    unfold lineOffset
    ring
  rw [he, ← abs_mul]
  exact abs_add_le _ _

theorem repair_shifted_offset {t : ℝ} {L : ℕ} {a y s : ℤ} (z : Vertex 1) :
    lineOffset t 0 (z + vtx 0 s - cutSite L a (y + s)) =
      lineOffset t 0 (z - cutSite L a y) := by
  simp only [lineOffset, cutSite, vtx, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add, add_zero]
  ring

theorem repair_translate_height_bound {z : Vertex 1} {s : ℤ} :
    |(z.2 0 : ℝ)| ≤ |((z + vtx 0 s).2 0 : ℝ)| + |(s : ℝ)| := by
  simp only [Prod.snd_add, Pi.add_apply, vtx, Int.cast_add]
  simpa only [sub_zero, add_sub_cancel_right, zero_sub, abs_neg] using
    (abs_sub_le ((z.2 0 : ℝ) + s) 0 (s : ℝ))

end FPPCurvature
