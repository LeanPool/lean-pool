/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith

/-! Applying the shell tests and the central bounds to approaching walks and their competitors. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

theorem sep_shellZ_le {L d : ℕ} (hL : 0 < L) {r : ℝ} (hr : 0 < r)
    (μ : PtNorm 1) (t N c₁ uStar ε Cε lam Z : ℝ) (o : Site) (ω : RSample)
    (h : ShellTestOn μ t L d N c₁ uStar ε Cε lam Z r (fun _ => True) o ω) :
    shellZ μ t (((o.2 * d : ℤ) : ℝ) - t * ((o.1 : ℝ) * L))
      L N c₁ uStar ε Cε lam o.1 r (primaryField ω) ≤ ENNReal.ofReal Z := by
  apply Finset.sup_le
  intro I hI
  have hp : I.1 < I.2 := by
    simp only [shellIntervals, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_range] at hI
    rcases hI with ((rfl | rfl) | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩
    · norm_num
    · norm_num
    · have hpos : (0 : ℤ) < 2 ^ j := by positivity
      simp only [pow_succ]
      omega
    · have hpos : (0 : ℤ) < 2 ^ j := by positivity
      simp only [pow_succ]
      omega
  let χ := chiRatio (((I.2 : ℝ) - I.1) * L) r
  have hχ : 0 < χ := by
    have hh : (0 : ℝ) < (I.2 : ℝ) - I.1 := sub_pos.mpr (by exact_mod_cast hp)
    exact (by positivity : 0 < ((I.2 : ℝ) - I.1) * L / r).trans_le (le_max_left ..)
  change _ * ENNReal.ofReal (χ ^ (-lam)) ≤ _
  calc
    _ ≤ ENNReal.ofReal (Z * χ ^ lam) * ENNReal.ofReal (χ ^ (-lam)) :=
      by
        apply mul_le_mul' _ le_rfl
        simpa only [Int.cast_sub] using h.1 I hI trivial
    _ = ENNReal.ofReal Z := by
      rw [← ENNReal.ofReal_mul' (Real.rpow_nonneg hχ.le _), mul_assoc,
        ← Real.rpow_add hχ, add_neg_cancel, Real.rpow_zero, mul_one]

theorem sep_center_visit {L d : ℕ} (hL : 1 ≤ L) {r : ℝ} (_hr : 0 < r)
    (μ : PtNorm 1) (t : ℝ) (pr : LayerProblem) (o : Site) (ω : RSample) (D : ℝ)
    (ho : o.1 ≤ pr.m) (J : Cls) (W : FullWalk L pr.m)
    (hCenter : CenterBound μ t L d pr o r D ω)
    (hcost : fullValue μ t L pr J (primaryField ω) W ≤
      levelMin μ t L pr J (primaryField ω) + (scaleR μ r t : EReal))
    (hheight : |scaledY μ t (siteVertex L d o) r (cutPoint L o.1 W.walk)| ≤ 1) :
    (∀ i : ℕ, i ≤ W.walk.length → |scaledU (siteVertex L d o) r (W.walk.getVert i)| ≤ 8 →
      |scaledY μ t (siteVertex L d o) r (W.walk.getVert i)| ≤ D) ∧
    (∀ i j : ℕ, i ≤ j → j ≤ W.walk.length →
      |scaledU (siteVertex L d o) r (W.walk.getVert i)| ≤ 8 →
      |scaledU (siteVertex L d o) r (W.walk.getVert j)| ≤ 8 →
        |segmentReduced μ t (primaryField ω) W.walk i j| ≤ D * scaleR μ r t) := by
  have htime : scaledU (siteVertex L d o) r (cutPoint L o.1 W.walk) = 0 := by
    rw [sep_cutPoint_eq hL W (Int.natCast_nonneg _) (by exact_mod_cast ho),
      sep_scaledU_cutSite]
    simp
  obtain ⟨hy, hc, _⟩ := hCenter J W hcost ⟨o.1, by rw [htime, abs_zero]; norm_num, hheight⟩
  exact ⟨hy, hc⟩

theorem sep_center_height {L d : ℕ} {r : ℝ} (μ : PtNorm 1) (t : ℝ) (o : Site)
    {x : Vertex 1} (hW : 0 < scaleW μ r t) {η : ℝ}
    (h : |lineOffset t 0 (x - siteVertex L d o)| ≤ η * scaleW μ r t) :
    |scaledY μ t (siteVertex L d o) r x| ≤ η := by
  rwa [scaledY, abs_div, abs_of_pos hW, div_le_iff₀ hW]

theorem sep_small_power {C e : ℝ} (hC : 0 < C) (he : 0 < e) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 128 ∧ C * (3 * η) ^ (1 / 20 : ℝ) ≤ e := by
  let a := (e / C) ^ (20 : ℕ)
  have ha : 0 < a := by dsimp [a]; positivity
  let η := min (1 / 128 : ℝ) (a / 3)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hηa : 3 * η ≤ a := by have := min_le_right (1 / 128 : ℝ) (a / 3); linarith
  refine ⟨η, hη, min_le_left .., ?_⟩
  calc
    _ ≤ C * a ^ (1 / 20 : ℝ) := by gcongr
    _ = e := by
      dsimp [a]
      rw [← Real.rpow_natCast_mul (by positivity)]
      norm_num
      rw [mul_div_cancel₀ _ hC.ne']

end FPPCurvature
