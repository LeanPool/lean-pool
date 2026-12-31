/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowPinCore
public import LeanPool.FPPFluctuations.Lattice.PowTest.Defs
import LeanPool.FPPFluctuations.Lattice.PowPatch.LocalEstimates
import LeanPool.FPPFluctuations.Lattice.PowPatch.Routes
import LeanPool.FPPFluctuations.Lattice.PowPinCore.LowerTail
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing
import LeanPool.FPPFluctuations.Lattice.Contact.PlanarCosts
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! A horizontal competitor bounds the remaining height in the terminal-face regime. -/

public section

open scoped ENNReal NNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

theorem powPatch_vtx_sub_point (x : Vertex 1) (m y : ℤ) :
    point (vtx m y) - point x = pt2 ((m : ℝ) - x.1) ((y : ℝ) - x.2 0) := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · rfl
  · apply PiLp.ext
    intro j
    fin_cases j
    rfl

/-- With the switch near the terminal face, a uniform vertical gap in the penalty implies an
`O(S)` bound on the height of every remaining piece starting within distance `5S` of the switch. -/
theorem powPatch_exists_exitHeight_bound (μ : PtNorm 1) (A a k : ℝ)
    (hA : 0 < A) (ha : 0 < a) (hk : 0 < k) :
    ∃ B M : ℝ, 0 < B ∧ 1 ≤ M ∧ ∀ {n K : ℕ} {z : Vertex 1} {l S : ℝ} {ω : Config 1}
      {f : ℤ → ℝ} {i y : ℤ} {q : (latticeGraph 1).Walk (vtx 0 i) (vtx n y)} {r : ℕ},
      InStrip 0 n z → PowRegularFrom μ n z K A a l ω → M ≤ S → l ≤ S →
      (n : ℝ) - z.1 ≤ 10 * S → ‖point (q.getVert r) - point z‖ ≤ 5 * S →
      (∀ a b : ℤ, |f a - f b| ≤ (μ.val (pt2 0 1) - k) * |(a : ℝ) - b|) →
      PowNearTerminal n ω f i y q 3 → |(y : ℝ) - (q.getVert r).2 0| ≤ B * S := by
  let d := k / (2 * A)
  have hd : 0 < d := by positivity
  let μx := μ.val (pt2 1 0)
  have hμx : 0 ≤ μx := apply_nonneg μ.val _
  let B := (15 * (A + μx) + 40 * A * d + 3) / (k / 2)
  have hB : 0 < B := by positivity
  obtain ⟨M, hM, hlocal⟩ := powPatch_local_estimates A a d hA ha hd
  refine ⟨B, M, hB, hM, ?_⟩
  intro n K z l S ω f i y q r hz hreg hMS hl hface hnear hpen hroute
  let x := q.getVert r
  let D := (n : ℝ) - x.1
  let Y := |(y : ℝ) - x.2 0|
  let C := (walkCost ω (q.drop r) : ℝ)
  have hS : 1 ≤ S := hM.trans hMS
  have hx : InStrip 0 n x := contact_support_inStrip q hroute.1
    ⟨le_rfl, Int.natCast_nonneg n⟩ (Walk.getVert_mem_support q r)
  have hD₀ : 0 ≤ D := sub_nonneg.mpr (by exact_mod_cast hx.2)
  have hD : D ≤ 15 * S := by
    have hv := (stripCompare_abs_fst_le_norm (point x - point z)).trans hnear
    change |(x.1 : ℝ) - z.1| ≤ _ at hv
    dsimp [D]
    linarith only [hface, (abs_le.mp hv).1]
  have hterm_dist (b : ℤ) : ‖point (vtx n b) - point z‖ ≤ 20 * S + |(b : ℝ) - x.2 0| := by
    have ht := norm_sub_le_norm_sub_add_norm_sub (point (vtx n b)) (point x) (point z)
    have he := powPatch_vtx_sub_point x (n : ℤ) b
    rw [Int.cast_natCast] at he
    rw [he] at ht
    have hc := pow_norm_pt2_le D ((b : ℝ) - x.2 0)
    rw [abs_of_nonneg hD₀] at hc
    change ‖point x - point z‖ ≤ 5 * S at hnear
    linarith only [ht, hc, hnear, hD]
  let y₀ := x.2 0
  have hy₀ : ‖point (vtx n y₀) - point z‖ ≤ 20 * S := by
    simpa only [y₀, sub_self, abs_zero, add_zero] using hterm_dist y₀
  have hs₀ : InStrip 0 n (vtx n y₀) := ⟨Int.natCast_nonneg n, le_rfl⟩
  have hS₂₀ : S ≤ 20 * S := by linarith only [hS]
  have hnx : ‖point x - point z‖ ≤ 20 * S := hnear.trans (by linarith only [hS])
  obtain ⟨p, hp, hc⟩ := (hlocal hz hreg (hMS.trans hS₂₀) (hl.trans hS₂₀) hnx hy₀).2.2 hx hs₀
  have hchord : ‖point (vtx n y₀) - point x‖ ≤ D := by
    rw [powPatch_vtx_sub_point, Int.cast_natCast]
    simpa only [y₀, sub_self, abs_zero, add_zero, abs_of_nonneg hD₀] using pow_norm_pt2_le D 0
  have hcost : (walkCost ω p : ℝ) ≤ A * (15 * S + d * (20 * S)) :=
    hc.trans (mul_le_mul_of_nonneg_left (add_le_add_left (hchord.trans hD) _) hA.le)
  have hcmp := powPatch_suffix_cost_le_competitor hroute r p hp
  have hpen' := (le_abs_self (f y₀ - f y)).trans (hpen y₀ y)
  rw [abs_sub_comm] at hpen'
  have hYX : 0 ≤ Y := abs_nonneg _
  have hR : 20 * S ≤ 20 * S + Y := le_add_of_nonneg_right hYX
  have hf := (abs_le.mp (hlocal hz hreg (hMS.trans (hS₂₀.trans hR)) (hl.trans (hS₂₀.trans hR))
    (hnx.trans hR) (hterm_dist y)).1).1
  have ht := pow_timeConstant_pt2_lower μ D ((y : ℝ) - x.2 0)
  rw [abs_of_nonneg hD₀] at ht
  have he := powPatch_vtx_sub_point x (n : ℤ) y
  rw [Int.cast_natCast] at he
  rw [← show point (vtx n y) - point x = pt2 D ((y : ℝ) - x.2 0) from he] at ht
  change μ.val (pt2 0 1) * Y - μx * D ≤ _ at ht
  have hpass : (passageTime ω x (vtx n y) : ℝ) ≤ C :=
    NNReal.coe_le_coe.mpr (passageTime_le_walkCost ω (q.drop r))
  have hDm := mul_le_mul_of_nonneg_left hD hμx
  have hd' : A * d = k / 2 := by dsimp [d]; field_simp
  have hDy : k / 2 * Y ≤ (15 * (A + μx) + 40 * A * d + 3) * S := by
    change C + f y ≤ (walkCost ω p : ℝ) + f y₀ + 3 at hcmp
    change f y₀ - f y ≤ (μ.val (pt2 0 1) - k) * Y at hpen'
    change -(A * d * (20 * S + Y)) ≤ _ at hf
    rw [mul_add, hd'] at hf
    nlinarith only [hcmp, hpen', hcost, hf, ht, hpass, hDm, hS,
      congrArg (fun w : ℝ => w * S) hd']
  change Y ≤ B * S
  dsimp [B]
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (by positivity : 0 < k / 2)).mpr (by simpa only [mul_comm] using hDy)

end FPPLattice
