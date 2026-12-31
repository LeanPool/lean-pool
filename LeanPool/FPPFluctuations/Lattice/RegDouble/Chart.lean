/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Lattice.Convex.Strict
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.Symmetry
import LeanPool.FPPFluctuations.Lattice.ScRegDet.Power
import LeanPool.FPPFluctuations.Lattice.ScRegDet.Holder
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Global regularity and strict derivative increase in the planar slope chart. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP Set

/-- The uniform quarter-power lower bound suffices for the strip comparison's circle regularity. -/
theorem regDouble_circle_of_quarter_power (μ : PtNorm 1)
    (hswap : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 b a))
    (hrefl : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b)))
    {c : ℝ} (hc : 0 < c)
    (hlower : ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, |t| ≤ 2 →
      c * (n : ℝ) ^ (1 / 4 : ℝ) ≤ scaleR μ n t) :
    IsC1HolderOnCircle μ (1 / 2) := by
  obtain ⟨C, _, hC⟩ := secondDiff_le_rpow_of_scaleR_ge_rpow μ
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) hc 1 hlower
  norm_num at hC
  simpa only [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] using
    isC1HolderOnCircle_of_secondDiff_le_rpow μ hswap hrefl
      (show (1 : ℝ) < 3 / 2 by norm_num) (by norm_num) hC

theorem regDouble_chart_differentiable (μ : PtNorm 1) {α : ℝ}
    (hC1 : IsC1HolderOnCircle μ α) : Differentiable ℝ (slopeCost μ) := by
  intro t
  have hchart : (fun s : ℝ => pt2 1 s) = fun s => pt2 1 0 + s • pt2 0 1 := by
    funext s
    apply ptCoord_injective
    funext k
    rw [ptCoord_add, ptCoord_smul]
    cases k <;> simp [ptCoord, pt2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hne : pt2 1 t ≠ 0 := by
    intro h
    have hh := congrFun (congrArg ptCoord h) none
    change (1 : ℝ) = 0 at hh
    exact one_ne_zero hh
  have hdiff : DifferentiableAt ℝ (fun s : ℝ => pt2 1 s) t := by
    rw [hchart]
    fun_prop
  exact (hC1.1 _ hne).comp t hdiff

theorem regDouble_deriv_strictMono (μ : PtNorm 1)
    (hd : Differentiable ℝ (slopeCost μ))
    (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}) :
    StrictMono (deriv (slopeCost μ)) := by
  have hm : Monotone (deriv (slopeCost μ)) := fun _ _ hxy =>
    (slopeCost_convexOn μ).monotoneOn_deriv (fun x _ => hd x) (mem_univ _) (mem_univ _) hxy
  intro x y hxy
  by_contra! h
  let z := (x + y) / 2
  have hxz : x < z := by dsimp [z]; linarith
  have hzy : z < y := by dsimp [z]; linarith
  obtain ⟨a, ha, hea⟩ := exists_deriv_eq_slope (slopeCost μ) hxz hd.continuous.continuousOn
    hd.differentiableOn
  obtain ⟨b, hb, heb⟩ := exists_deriv_eq_slope (slopeCost μ) hzy hd.continuous.continuousOn
    hd.differentiableOn
  have he : deriv (slopeCost μ) a = deriv (slopeCost μ) b :=
    le_antisymm (hm (ha.2.trans hb.1).le) ((hm hb.2.le).trans (h.trans (hm ha.1.le)))
  rw [hea, heb] at he
  have hgap : y - z = z - x := by dsimp [z]; ring
  rw [hgap] at he
  have haff := (div_left_inj₀ (sub_ne_zero.mpr hxz.ne')).mp he
  have hp := secondDiff_pos_of_strictConvex μ hS z (sub_ne_zero.mpr hxz.ne')
  rw [secondDiff, show z + (z - x) = y by dsimp [z]; ring,
    show z - (z - x) = x by ring] at hp
  linarith only [hp, haff]

theorem regDouble_deriv_continuous (μ : PtNorm 1)
    (hd : Differentiable ℝ (slopeCost μ)) (hm : StrictMono (deriv (slopeCost μ))) :
    Continuous (deriv (slopeCost μ)) := by
  apply (hm.isEmbedding_of_ordConnected ?_).continuous
  rw [← image_univ]
  exact (ordConnected_univ : OrdConnected (univ : Set ℝ)).image_deriv fun x _ => hd x

theorem regDouble_deriv_neg (μ : PtNorm 1) (hd : Differentiable ℝ (slopeCost μ))
    (hrefl : ∀ t : ℝ, slopeCost μ t = slopeCost μ (-t)) (t : ℝ) :
    deriv (slopeCost μ) (-t) = -deriv (slopeCost μ) t := by
  have heq : (slopeCost μ ∘ Neg.neg) = slopeCost μ := funext fun s => (hrefl s).symm
  have h := HasDerivAt.comp t (hd (-t)).hasDerivAt (hasDerivAt_neg t)
  rw [heq, mul_neg_one] at h
  linarith only [h.deriv]

end FPPLattice
