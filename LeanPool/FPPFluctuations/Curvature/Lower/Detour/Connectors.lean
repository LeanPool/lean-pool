/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowTest.Defs
import LeanPool.FPPFluctuations.Lattice.LocTest.Square
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPFluctuations.Lattice.PowDirect.Tests
import LeanPool.FPPFluctuations.Lattice.PowTest.Consequences
import LeanPool.FPPFluctuations.Lattice.PowSave.Staircase
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Local strip connectors with a controlled error in the original weights (pl:1522–1526). -/

public section

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice SimpleGraph Filter
open scoped NNReal ENNReal Topology

/-- At scale `S` the local tests give strip paths in a fixed multiple of the ball,
with cost at most the strip infimum plus `ε S`. -/
theorem detour_exists_local_connectors (μ : PtNorm 1) (K : ℕ) {A₀ a H ε : ℝ}
    (hA₀ : 0 < A₀) (ha : 0 < a) (hH : 1 ≤ H) (hε : 0 < ε) :
    ∃ D M : ℝ, H ≤ D ∧ 1 ≤ M ∧ ∀ {S : ℝ} {n : ℕ} {z u w : Vertex 1} {ω : Config 1},
      M ≤ S → S ≤ (n : ℝ) → PowRegularFrom μ n z K A₀ a (Real.sqrt S) ω →
      InStrip 0 n u → InStrip 0 n w → ‖point u - point z‖ ≤ H * S →
      ‖point w - point z‖ ≤ H * S →
      ∃ p : (latticeGraph 1).Walk u w, p.IsPath ∧ IsStripWalk 0 n p ∧
        (∀ x ∈ p.support, ‖point x - point z‖ ≤ D * S) ∧
        (walkCost ω p : ℝ) ≤ (stripTime 0 n ω u w).toReal + ε * S ∧
        (walkCost ω p : ℝ) ≤ μ.val (point w - point u) + ε * S := by
  let d := min (1 / 10) (ε / (4 * A₀))
  have hd : 0 < d := lt_min (by norm_num) (by positivity)
  have hHp : 0 < H := zero_lt_one.trans_le hH
  have hlim : Tendsto (powDelta a) atTop (𝓝 0) := by
    unfold powDelta
    have ha' : 0 < a / 10 := by positivity
    simpa only [Function.comp_def, neg_div] using
      (tendsto_rpow_neg_atTop ha').comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨m, hm⟩ := eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (show 0 < d / (4 * H) by positivity)))
  let D := max H (4 * K * H + 2)
  refine ⟨D, max 1 (m : ℝ), le_max_left _ _, le_max_left _ _, ?_⟩
  intro S n z u w ω hM hn hreg hu hw huz hwz
  have hS : 1 ≤ S := (le_max_left _ _).trans hM
  have hSp : 0 < S := zero_lt_one.trans_le hS
  have hHS : S ≤ H * S := le_mul_of_one_le_left hSp.le hH
  obtain ⟨r, hr, hRr, hrR⟩ := pow_direct_exists_dyadic_ge (hS.trans hHS)
  have hmr : m ≤ r := by
    exact_mod_cast (le_max_right 1 (m : ℝ)).trans (hM.trans (hHS.trans hRr))
  have hδ : 0 ≤ powDelta a r := Real.rpow_nonneg (Real.log_nonneg (hS.trans (hHS.trans hRr))) _
  have herr : powDelta a r * r ≤ d * S := calc
    _ ≤ (d / (4 * H)) * r := mul_le_mul_of_nonneg_right (hm r hmr).le (Nat.cast_nonneg r)
    _ ≤ (d / (4 * H)) * (4 * (H * S)) :=
      mul_le_mul_of_nonneg_left (hrR.trans (by linarith only [hS, hHS])) (by positivity)
    _ = _ := by field_simp
  have hwidth : 10 * powDelta a r * r ≤ (n : ℝ) := by
    have hd' : d ≤ 1 / 10 := min_le_left _ _
    nlinarith only [herr, hn, mul_le_mul_of_nonneg_right hd' hSp.le]
  have herror : A₀ * powDelta a r * r ≤ ε * S / 4 := by
    have hd' : d ≤ ε / (4 * A₀) := min_le_right _ _
    have hh := (le_div_iff₀ (show 0 < 4 * A₀ by positivity)).mp hd'
    have h := mul_le_mul_of_nonneg_left herr hA₀.le
    nlinarith only [h, mul_le_mul_of_nonneg_right hh hSp.le]
  have ht := hreg r hr ((Real.sqrt_le_self_iff.mpr (Or.inr hS)).trans (hHS.trans hRr))
  have hur := stripCompare_mem_box (huz.trans hRr)
  have hwr := stripCompare_mem_box (hwz.trans hRr)
  have hfree := (powLocalTest_passageTime_bounds
    (pow_direct_one_le_K_of_regularFrom hreg) hA₀.le hδ ht hur hwr).1
  have hupper := (ht.2.2 u hur w hwr hu hw).2 hwidth
  have hst := ((stripTime_le_squareTime 1 z (K * r + 1) n ω u w).trans hupper).trans_lt
    ENNReal.ofReal_lt_top
  have hlow := ENNReal.toReal_mono hst.ne (passageTime_le_stripTime 0 n ω u w)
  rw [ENNReal.coe_toReal] at hlow
  have hcost : squareTime 1 z (K * r + 1) n true ω u w <
      ENNReal.ofReal (μ.val (point w - point u) + ε * S / 2) := by
    refine hupper.trans_lt (ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨?_, ?_⟩)
    · linarith only [herror, mul_pos hε hSp]
    · linarith only [apply_nonneg μ.val (point w - point u), mul_pos hε hSp]
  simp only [squareTime, iInf_lt_iff] at hcost
  obtain ⟨p, hp, hc⟩ := hcost
  rw [← ENNReal.ofReal_coe_nnreal] at hc
  have hc' := (ENNReal.ofReal_lt_ofReal_iff'.mp hc).1
  have hbp : (walkCost ω p.bypass : ℝ) ≤ walkCost ω p := by
    exact_mod_cast walkCost_bypass_le ω p
  refine ⟨p.bypass, p.bypass_isPath, (hp.2 trivial).bypass, ?_, ?_, ?_⟩
  · intro x hx
    have hx' := hp.1 x (p.support_bypass_subset_support hx)
    apply (powSave_norm_le_abs_coords _).trans
    have hbox : |(x.1 : ℝ) - z.1| ≤ (K * (r : ℝ) + 1) ∧
        |(x.2 0 : ℝ) - z.2 0| ≤ (K * (r : ℝ) + 1) := by
      simpa only [InTestSquare, Int.cast_sub, one_mul] using hx'
    change |(x.1 : ℝ) - z.1| + |(x.2 0 : ℝ) - z.2 0| ≤ D * S
    have hkr := mul_le_mul_of_nonneg_left hrR (Nat.cast_nonneg K)
    have hD := mul_le_mul_of_nonneg_right (le_max_right H (4 * K * H + 2)) hSp.le
    nlinarith only [hbox.1, hbox.2, hkr, hD, hS]
  · linarith only [hc', hbp, (abs_le.mp hfree).1, hlow, herror, mul_pos hε hSp]
  · linarith only [hc', hbp, mul_pos hε hSp]

end FPPCurvature
