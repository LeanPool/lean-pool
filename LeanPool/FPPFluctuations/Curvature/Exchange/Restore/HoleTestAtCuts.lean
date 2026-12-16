/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.OriginalCrossing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The original-sample crossing test evaluated at the two translated hole faces. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- At the hole's faces the available joined test gives a crossing for every admissible pair
of endpoint heights. -/
theorem restore_joined_at_hole_faces {L : ℕ} {μ : PtNorm 1} {t r h C₂ Cr : ℝ}
    {ω : Config 1} (o' : Site) (d : ℕ) {σ : ℤ}
    (hL : (0 : ℝ) < L) (hr : 0 < r) (hh : h < 1 / 16) (hσ : 1 ≤ σ)
    (hσr : h * r = (σ : ℝ) * L) :
    let O := siteVertex L d o'
    let Y := scaledY μ t O r
    (∀ a b y w : ℤ, (o'.1 : ℤ) - ⌊r / L⌋₊ ≤ a → a < b → b ≤ (o'.1 : ℤ) + ⌊r / L⌋₊ →
      ((b : ℝ) - a) * L ≤ r →
      |lineOffset t 0 (cutSite L b w - cutSite L a y)| ≤ 1 →
      |Y (cutSite L a y)| ≤ C₂ + 1 → |Y (cutSite L b w)| ≤ C₂ + 1 →
      ∃ q : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b w), IsLayeredWalk L a b q ∧
        reducedCost μ t (deriv (slopeCost μ) t) ω q ≤
          Cr * ((((b : ℝ) - a) * L) / r) ^ (1 / 20 : ℝ) * scaleR μ r t) →
    ∀ y w : ℤ,
      |lineOffset t 0 (cutSite L ((o'.1 : ℤ) + σ) w - cutSite L ((o'.1 : ℤ) - σ) y)| ≤ 1 →
      |Y (cutSite L ((o'.1 : ℤ) - σ) y)| ≤ C₂ →
      |Y (cutSite L ((o'.1 : ℤ) + σ) w)| ≤ C₂ + 1 →
      ∃ q : (latticeGraph 1).Walk (cutSite L ((o'.1 : ℤ) - σ) y) (cutSite L ((o'.1 : ℤ) + σ) w),
        IsLayeredWalk L ((o'.1 : ℤ) - σ) ((o'.1 : ℤ) + σ) q ∧
        reducedCost μ t (deriv (slopeCost μ) t) ω q ≤
          Cr * (2 * h) ^ (1 / 20 : ℝ) * scaleR μ r t := by
  intro O Y hcross y w hdisp hy hw
  have hn : 0 ≤ σ := zero_le_one.trans hσ
  have hσfloor : σ ≤ ⌊r / (L : ℝ)⌋₊ := by
    have hhσ : (σ : ℝ) ≤ r / L := (le_div_iff₀ hL).mpr
      (hσr ▸ mul_le_of_le_one_left hr.le (by linarith only [hh]))
    have hcast : ((σ.toNat : ℕ) : ℝ) ≤ r / L := by
      rwa [← Int.cast_natCast, Int.toNat_of_nonneg hn]
    exact (Int.toNat_of_nonneg hn).symm.trans_le (Int.ofNat_le.mpr
      ((Nat.le_floor_iff (div_nonneg hr.le hL.le)).mpr hcast))
  have hlen : ((((o'.1 : ℤ) + σ : ℤ) : ℝ) - (((o'.1 : ℤ) - σ : ℤ) : ℝ)) * L = 2 * h * r := by
    simp only [Int.cast_add, Int.cast_sub]
    calc
      _ = 2 * ((σ : ℝ) * L) := by ring
      _ = _ := by rw [← hσr]; ring
  exact restore_original_hole_crossing hr hh hlen fun hspan =>
    hcross ((o'.1 : ℤ) - σ) ((o'.1 : ℤ) + σ) y w
      (by omega) (by omega) (by omega) hspan hdisp (hy.trans (by linarith)) hw

end FPPCurvature
