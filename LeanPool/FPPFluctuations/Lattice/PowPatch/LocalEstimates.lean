/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowTest.Defs
import LeanPool.FPPFluctuations.Lattice.PowDirect.Tests
import LeanPool.FPPFluctuations.Lattice.PowTest.Consequences
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform local cost estimates for the switch geometry in power.tex, lines 446–451. -/

public section

open Filter
open scoped ENNReal NNReal Topology

namespace FPPLattice

open CurvatureVariance

private theorem powPatch_delta_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (powDelta a) atTop (𝓝 0) := by
  unfold powDelta
  have ha' : 0 < a / 10 := by positivity
  simpa only [Function.comp_def, neg_div] using
    (tendsto_rpow_neg_atTop ha').comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- At any radius above the regularity cutoff, the free cost and the strip cost have linear error
with an arbitrarily small coefficient. The strip upper bound requires the strip to be wider
than a fixed multiple of this error scale. -/
theorem powPatch_local_estimates (A a d : ℝ) (hA : 0 < A) (ha : 0 < a) (hd : 0 < d) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {μ : PtNorm 1} {n K : ℕ} {x u v : Vertex 1} {l R : ℝ}
      {ω : Config 1}, InStrip 0 n x → PowRegularFrom μ n x K A a l ω → M ≤ R → l ≤ R →
      ‖point u - point x‖ ≤ R → ‖point v - point x‖ ≤ R →
      |(passageTime ω u v : ℝ) - μ.val (point v - point u)| ≤ A * d * R ∧
      (InStrip 0 n u → InStrip 0 n v → 10 * d * R ≤ n →
        |(stripTime 0 n ω u v).toReal - μ.val (point v - point u)| ≤ A * d * R) ∧
      (InStrip 0 n u → InStrip 0 n v →
        ∃ p : (latticeGraph 1).Walk u v, IsStripWalk 0 n p ∧
          (walkCost ω p : ℝ) ≤ A * (‖point v - point u‖ + d * R)) := by
  have hsmall : ∀ᶠ r : ℕ in atTop, powDelta a r < d / 4 :=
    (powPatch_delta_tendsto ha).eventually (gt_mem_nhds (by positivity))
  obtain ⟨m, hm⟩ := eventually_atTop.mp hsmall
  refine ⟨max 1 (m : ℝ), le_max_left _ _, ?_⟩
  intro μ n K x u v l R ω _ hreg hMR hl hu hv
  have hR : 1 ≤ R := (le_max_left 1 (m : ℝ)).trans hMR
  obtain ⟨r, hdyadic, hRr, hrR⟩ := pow_direct_exists_dyadic_ge hR
  have hmr : m ≤ r := by exact_mod_cast (le_max_right 1 (m : ℝ)).trans (hMR.trans hRr)
  have hδ : 0 ≤ powDelta a r := Real.rpow_nonneg
    (Real.log_nonneg (hR.trans hRr)) _
  have herr : powDelta a r * r ≤ d * R := calc
    _ ≤ (d / 4) * r := mul_le_mul_of_nonneg_right (hm r hmr).le (Nat.cast_nonneg r)
    _ ≤ (d / 4) * (4 * R) := mul_le_mul_of_nonneg_left (hrR.trans (by linarith only [hR])) (by
    positivity)
    _ = _ := by ring
  have htest := hreg r hdyadic (hl.trans hRr)
  have hur := stripCompare_mem_box (hu.trans hRr)
  have hvr := stripCompare_mem_box (hv.trans hRr)
  have hb :=
    powLocalTest_passageTime_bounds (pow_direct_one_le_K_of_regularFrom hreg) hA.le hδ htest hur hvr
  have hAerr : A * powDelta a r * r ≤ A * d * R := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left herr hA.le
  refine ⟨hb.1.trans hAerr, ?_, ?_⟩
  · intro hus hvs hn
    have hs : 10 * powDelta a r * r ≤ n := by nlinarith only [herr, hn]
    exact (hb.2 hus hvs hs).trans hAerr
  · intro hus hvs
    obtain ⟨p, hp, _, _, hcost⟩ := ((htest.2.2 u hur v hvr hus hvs).1)
    exact ⟨p, hp, hcost.trans (mul_le_mul_of_nonneg_left (add_le_add_right herr _) hA.le)⟩

end FPPLattice
