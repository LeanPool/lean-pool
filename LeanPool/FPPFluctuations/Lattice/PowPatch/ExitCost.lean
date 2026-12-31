/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowPinCore
public import LeanPool.FPPFluctuations.Lattice.PowTest.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Lattice.PowPatch.ExitHeight
import LeanPool.FPPFluctuations.Lattice.PowPatch.LocalEstimates
import LeanPool.FPPFluctuations.Lattice.PowPatch.Routes
import LeanPool.FPPFluctuations.Lattice.PowPatch.Terminal
import LeanPool.FPPFluctuations.Lattice.PowPinCore.LowerTail
import LeanPool.FPPFluctuations.Lattice.Contact.PlanarCosts
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing
import Mathlib.Algebra.Order.Round

/-! Comparing a terminal suffix with a rounded tangent-slope exit. -/

public section

open scoped ENNReal NNReal

namespace FPPLattice

open CurvatureVariance SimpleGraph

/-- A rounded exit at slope `t` bounds the tangent-reduced cost of a near-minimizing suffix.
The allowance accounts for rounding, the uniform local test error and the perturbed penalty. -/
theorem powPatch_exit_reduced_cost_le (μ : PtNorm 1) (hC1 : IsC1HolderOnCircle μ (1 / 4))
    (A a d B : ℝ) (hA : 0 < A) (ha : 0 < a) (hd : 0 < d) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {n K : ℕ} {z : Vertex 1} {l S t η : ℝ} {ω : Config 1}
      {f : ℤ → ℝ} {i y : ℤ} {q : (latticeGraph 1).Walk (vtx 0 i) (vtx n y)} {r : ℕ},
      2 ≤ n → InStrip 0 n z → PowRegularFrom μ n z K A a l ω → M ≤ S → l ≤ S →
      (n : ℝ) - z.1 ≤ 10 * S → ‖point (q.getVert r) - point z‖ ≤ 5 * S →
      |t| ≤ 3 / 2 → 0 ≤ η → 450 * d * S ≤ n →
      |(y : ℝ) - (q.getVert r).2 0| ≤ B * S →
      (∀ a b : ℤ, |f a - f b + deriv (slopeCost μ) t * ((a : ℝ) - b)| ≤ 2 * η * |(a : ℝ) - b|) →
      PowNearTerminal n ω f i y q 3 →
      (walkCost ω (q.drop r) : ℝ) -
        fderiv ℝ (fun w => μ.val w) (pt2 1 t) (point (vtx n y) - point (q.getVert r)) ≤
        μ.val (pt2 0 1) + 45 * A * d * S + (2 * η) * ((B + 23) * S) + 3 := by
  obtain ⟨M, hM, hlocal⟩ := powPatch_local_estimates A a d hA ha hd
  refine ⟨M, hM, ?_⟩
  intro n K z l S t η ω f i y q r hn hz hreg hMS hl hface hnear ht hη hnwidth hy hpen hroute
  let x := q.getVert r
  let W := (n : ℝ) - x.1
  let b := round (W * t + (x.2 0 : ℝ))
  let e := (b : ℝ) - (x.2 0 : ℝ) - W * t
  let D := fderiv ℝ (fun w => μ.val w) (pt2 1 t)
  have hS : 1 ≤ S := hM.trans hMS
  have hx : InStrip 0 n x := contact_support_inStrip q hroute.1
    ⟨le_rfl, Int.natCast_nonneg n⟩ (Walk.getVert_mem_support q r)
  have hb : InStrip 0 n (vtx n b) := ⟨Int.natCast_nonneg n, le_rfl⟩
  have hW₀ : 0 ≤ W := sub_nonneg.mpr (by exact_mod_cast hx.2)
  have hW : W ≤ 15 * S := by
    have h := (stripCompare_abs_fst_le_norm (point x - point z)).trans hnear
    change |(x.1 : ℝ) - z.1| ≤ _ at h
    dsimp [W]
    linarith only [hface, (abs_le.mp h).1]
  have he : |e| ≤ 1 / 2 := by
    have heq : e = (b : ℝ) - (W * t + (x.2 0 : ℝ)) := by dsimp [e]; ring
    rw [heq, abs_sub_comm]
    exact abs_sub_round _
  have hvert : |(b : ℝ) - x.2 0| ≤ 23 * S := by
    have heq : (b : ℝ) - x.2 0 = W * t + e := by dsimp [e]; ring
    rw [heq]
    have hab := abs_add_le (W * t) e
    rw [abs_mul, abs_of_nonneg hW₀] at hab
    have hprod := mul_le_mul hW ht (abs_nonneg _) (by linarith only [hS] : 0 ≤ 15 * S)
    linarith only [hab, hprod, he, hS]
  have hdistB := powPatch_vtx_sub_point x (n : ℤ) b
  have hdistY := powPatch_vtx_sub_point x (n : ℤ) y
  rw [Int.cast_natCast] at hdistB hdistY
  change point (vtx n b) - point x = pt2 W ((b : ℝ) - x.2 0) at hdistB
  change point (vtx n y) - point x = pt2 W ((y : ℝ) - x.2 0) at hdistY
  have hBx : ‖point (vtx n b) - point x‖ ≤ 38 * S := by
    rw [hdistB]
    have hc := pow_norm_pt2_le W ((b : ℝ) - x.2 0)
    rw [abs_of_nonneg hW₀] at hc
    linarith only [hc, hW, hvert]
  have hBz : ‖point (vtx n b) - point z‖ ≤ 45 * S := by
    have htri := norm_sub_le_norm_sub_add_norm_sub (point (vtx n b)) (point x) (point z)
    linarith only [htri, hBx, hnear, hS]
  have hS₄₅ : S ≤ 45 * S := by linarith only [hS]
  have hnx : ‖point x - point z‖ ≤ 45 * S := hnear.trans (by linarith only [hS])
  have hcond : 10 * d * (45 * S) ≤ (n : ℝ) := by linarith only [hnwidth]
  have hupper := (abs_le.mp ((hlocal hz hreg (hMS.trans hS₄₅) (hl.trans hS₄₅) hnx hBz).2.1
    hx hb hcond)).2
  have hcmp := powPatch_suffix_cost_le_stripTime hroute r (contact_stripTime_lt_top
    (by exact_mod_cast hn) ω hx hb).ne
  have hdiff : D (point (vtx n y) - point x) - D (point (vtx n b) - point x) =
      deriv (slopeCost μ) t * ((y : ℝ) - b) := by
    rw [hdistY, hdistB]
    have h := powPatch_support_vert_displacement μ hC1 t W ((y : ℝ) - x.2 0) ((b : ℝ) - x.2 0)
    change D _ - D _ = _ at h
    rw [sub_sub_sub_cancel_right] at h
    exact h
  have hround : μ.val (point (vtx n b) - point x) - D (point (vtx n b) - point x) ≤
      μ.val (pt2 0 1) :=
  by
    have h := powPatch_support_gap_of_rounding μ hC1 t W e hW₀
    have he' : W * t + e = (b : ℝ) - x.2 0 := by dsimp [e]; ring
    rw [he', ← hdistB] at h
    have hm := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * μ.val (pt2 0 1))
    change μ.val _ - D _ ≤ _ at h
    linarith only [h, hm]
  have hyb : |(y : ℝ) - b| ≤ (B + 23) * S := by
    rw [show (y : ℝ) - b = ((y : ℝ) - x.2 0) - ((b : ℝ) - x.2 0) by ring]
    exact (abs_sub _ _).trans (by linarith only [hy, hvert])
  have hpert := (le_abs_self _).trans ((hpen b y).trans
    (mul_le_mul_of_nonneg_left ((abs_sub_comm (b : ℝ) y).symm ▸ hyb) (by positivity)))
  change (walkCost ω (q.drop r) : ℝ) - D (point (vtx n y) - point x) ≤ _
  change (walkCost ω (q.drop r) : ℝ) + f y ≤ (stripTime 0 n ω x (vtx n b)).toReal + f b + 3 at hcmp
  linarith only [hcmp, hupper, hround, hdiff, hpert]

end FPPLattice
