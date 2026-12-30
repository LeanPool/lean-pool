/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowPinCore
public import LeanPool.FPPFluctuations.Lattice.PowTest.Defs
import LeanPool.FPPFluctuations.Lattice.PowDirect.Subpaths
import LeanPool.FPPFluctuations.Lattice.PowPatch.LocalEstimates
import LeanPool.FPPFluctuations.Lattice.PowPatch.ExitHeight
import LeanPool.FPPFluctuations.Lattice.PowPinCore.LowerTail
import LeanPool.FPPFluctuations.Lattice.Contact.PlanarCosts
import LeanPool.FPPFluctuations.Lattice.LocTest.Square
import LeanPool.FPPFluctuations.Lattice.ApGeom.AngleChart
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Regularity at a single route vertex localizes the whole near-minimizing route. -/

public section

open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

/-- A terminal price with a vertical gap and regularity above a cutoff at most the strip
width give a box of radius proportional to the width about the regular center. -/
theorem pow_direct_exists_localization (μ : PtNorm 1) (A a κ : ℝ)
    (hA : 0 < A) (ha : 0 < a) (hκ : 0 < κ) :
    ∃ B M : ℝ, 1 ≤ B ∧ 1 ≤ M ∧ ∀ {n K : ℕ} {l : ℝ} {ω : Config 1}
      {f : ℤ → ℝ} {k y : ℤ} {γ : (latticeGraph 1).Walk (vtx 0 k) (vtx n y)} {j : ℕ},
      M ≤ (n : ℝ) → l ≤ n →
      PowRegularFrom μ n (γ.getVert j) K A a l ω →
      (∀ u v : ℤ, |f u - f v| ≤ (μ.val (pt2 0 1) - κ) * |(u : ℝ) - v|) →
      PowNearTerminal n ω f k y γ 3 →
      ∀ i : ℕ, ‖point (γ.getVert i) - point (γ.getVert j)‖ ≤ B * n := by
  let V := μ.val (pt2 0 1)
  let H := μ.val (pt2 1 0)
  have hH : 0 ≤ H := apply_nonneg _ _
  have hV : 0 ≤ V := apply_nonneg _ _
  let d := κ / (6 * A)
  have hd : 0 < d := by dsimp [d]; positivity
  have hdA : A * d = κ / 6 := by dsimp [d]; field_simp
  obtain ⟨M, hM, hlocal⟩ := powPatch_local_estimates A a d hA ha hd
  let L := (A + 2 * H + 3 + κ / 2) / (κ / 2)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let C := A + κ / 6 * (1 + L) + |V - κ| * L + 3
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let B := 1 + (C + 2 * H + V * L + κ / 6 * (1 + L)) / (κ / 2)
  have hB : 1 ≤ B := by
    have hh : 0 ≤ (C + 2 * H + V * L + κ / 6 * (1 + L)) / (κ / 2) := by positivity
    dsimp [B]
    linarith only [hh, hL]
  refine ⟨B, M, hB, hM, ?_⟩
  intro n K l ω f k y γ j hn hl hreg hpen hnear i
  let x := γ.getVert j
  let N := (n : ℝ)
  let U := |(k : ℝ) - x.2 0|
  let Y := |(y : ℝ) - x.2 0|
  have hN : 1 ≤ N := hM.trans hn
  have hU : 0 ≤ U := abs_nonneg _
  have hY : 0 ≤ Y := abs_nonneg _
  have hs : InStrip 0 n (vtx 0 k) := ⟨le_rfl, Int.natCast_nonneg n⟩
  have he (v : ℤ) : InStrip 0 n (vtx n v) := ⟨Int.natCast_nonneg n, le_rfl⟩
  have hin (i : ℕ) : InStrip 0 n (γ.getVert i) :=
    contact_support_inStrip γ hnear.1 hs (Walk.getVert_mem_support γ i)
  have hx : InStrip 0 n x := hin j
  have hκV : κ ≤ V := by
    have hh := hpen 1 0
    norm_num at hh
    linarith only [hh, abs_nonneg (f 1 - f 0)]
  have hα : 0 ≤ V - κ := sub_nonneg.mpr hκV
  have hcol {z : Vertex 1} (hz : InStrip 0 n z) : |(z.1 : ℝ) - x.1| ≤ N := by
    have h₁ : 0 ≤ (z.1 : ℝ) := by exact_mod_cast hz.1
    have h₂ : (z.1 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast hz.2
    have h₃ : 0 ≤ (x.1 : ℝ) := by exact_mod_cast hx.1
    have h₄ : (x.1 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast hx.2
    exact abs_le.mpr ⟨by linarith only [h₁, h₄], by linarith only [h₂, h₃]⟩
  have hpt (z : Vertex 1) :
      point z - point x = pt2 ((z.1 : ℝ) - x.1) ((z.2 0 : ℝ) - x.2 0) := by
    have hz : vtx z.1 (z.2 0) = z := by
      apply Prod.ext
      · rfl
      · funext i
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        rfl
    simpa only [hz] using powPatch_vtx_sub_point x z.1 (z.2 0)
  have hdist {z : Vertex 1} (hz : InStrip 0 n z) :
      ‖point z - point x‖ ≤ N + |(z.2 0 : ℝ) - x.2 0| := by
    rw [hpt]
    exact (pow_norm_pt2_le _ _).trans (add_le_add_left (hcol hz) _)
  have hnorm {z : Vertex 1} (hz : InStrip 0 n z) :
      V * |(z.2 0 : ℝ) - x.2 0| - H * N ≤ μ.val (point z - point x) := by
    rw [hpt]
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_left (hcol hz) hH) _).trans
      (pow_timeConstant_pt2_lower μ _ _)
  let S := N + U + Y
  have hNS : N ≤ S := by dsimp [S]; linarith only [hU, hY]
  have hstart : ‖point (vtx 0 k) - point x‖ ≤ S := by
    exact (hdist hs).trans (le_add_of_nonneg_right hY)
  have hend : ‖point (vtx n y) - point x‖ ≤ S := by
    exact (hdist (he y)).trans (show N + Y ≤ S by dsimp [S]; linarith only [hU])
  have hhor : ‖point (vtx n k) - point x‖ ≤ S := by
    exact (hdist (he k)).trans (le_add_of_nonneg_right hY)
  have hzero : ‖point x - point x‖ ≤ S := by rw [sub_self, norm_zero]; linarith only [hN, hNS]
  obtain ⟨p, hp, hpc⟩ := (hlocal hx hreg (hn.trans hNS) (hl.trans hNS) hstart hhor).2.2 hs (he k)
  have hhor' : ‖point (vtx n k) - point (vtx 0 k)‖ ≤ N := by
    rw [powPatch_vtx_sub_point, Int.cast_natCast]
    change ‖pt2 (N - ((0 : ℤ) : ℝ)) ((k : ℝ) - k)‖ ≤ N
    simpa only [Int.cast_zero, sub_zero, sub_self, abs_zero, add_zero,
      abs_of_nonneg (show 0 ≤ N from zero_le_one.trans hN)] using pow_norm_pt2_le N 0
  have hpc' := hpc.trans (mul_le_mul_of_nonneg_left (add_le_add_left hhor' _) hA.le)
  have hcmp := pow_direct_cost_le_terminal_competitor hnear p hp
  have hpen' := (le_abs_self (f k - f y)).trans (hpen k y)
  have hky : |(k : ℝ) - y| ≤ U + Y := by
    simpa only [U, Y, abs_sub_comm (x.2 0 : ℝ) y] using abs_sub_le (k : ℝ) (x.2 0) y
  have hpay := hpen'.trans (mul_le_mul_of_nonneg_left hky hα)
  have hpre := (abs_le.mp (hlocal hx hreg (hn.trans hNS) (hl.trans hNS) hstart hzero).1).1
  have hpost := (abs_le.mp (hlocal hx hreg (hn.trans hNS) (hl.trans hNS) hzero hend).1).1
  have hsμ := hnorm hs
  have hsμ' : V * U - H * N ≤ μ.val (point x - point (vtx 0 k)) := by
    change V * U - H * N ≤ μ.val (point (vtx 0 k) - point x) at hsμ
    simpa only [← neg_sub (point x), map_neg_eq_map] using hsμ
  have heμ : V * Y - H * N ≤ μ.val (point (vtx n y) - point x) := hnorm (he y)
  have hp₁ : (passageTime ω (vtx 0 k) x : ℝ) ≤ walkCost ω (γ.take j) :=
    NNReal.coe_le_coe.mpr (passageTime_le_walkCost ω (γ.take j))
  have hp₂ : (passageTime ω x (vtx n y) : ℝ) ≤ walkCost ω (γ.drop j) :=
    NNReal.coe_le_coe.mpr (passageTime_le_walkCost ω (γ.drop j))
  have hsplit : (walkCost ω γ : ℝ) =
      (walkCost ω (γ.take j) : ℝ) + walkCost ω (γ.drop j) := by
    rw [← NNReal.coe_add, ← walkCost_append, γ.append_take_drop_eq]
  have hsum : U + Y ≤ L * N := by
    have h₁ : (κ / 2) * (U + Y) ≤ (A + 2 * H + κ / 2 + 3) * N := by
      change -(A * d * S) ≤ (passageTime ω (vtx 0 k) x : ℝ) -
        μ.val (point x - point (vtx 0 k)) at hpre
      change -(A * d * S) ≤ (passageTime ω x (vtx n y) : ℝ) -
        μ.val (point (vtx n y) - point x) at hpost
      rw [hdA] at hpre hpost
      have hh : A * (N + d * S) = A * N + (κ / 6) * S := by rw [mul_add, ← mul_assoc, hdA]
      rw [hh] at hpc'
      dsimp only [S] at hpc' hpre hpost
      nlinarith only [hpre, hpost, hsμ', heμ, hp₁, hp₂, hsplit, hpay, hcmp, hpc', hN]
    have hL' : (κ / 2) * L = A + 2 * H + κ / 2 + 3 := by dsimp [L]; field_simp; ring
    exact (mul_le_mul_iff_right₀ (by positivity : 0 < κ / 2)).mp (by rwa [← mul_assoc, hL'])
  have hS' : S ≤ (1 + L) * N := by dsimp [S]; linarith only [hsum]
  have hcost : (walkCost ω γ : ℝ) ≤ C * N := by
    have hh : A * (N + d * S) = A * N + (κ / 6) * S := by rw [mul_add, ← mul_assoc, hdA]
    rw [hh] at hpc'
    have h₁ := mul_le_mul_of_nonneg_left hS' (show 0 ≤ κ / 6 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hsum hα
    have hab : |V - κ| = V - κ := abs_of_nonneg hα
    dsimp [C]
    rw [hab]
    nlinarith only [h₁, h₂, hpc', hcmp, hpay, hN]
  let Z := |((γ.getVert i).2 0 : ℝ) - x.2 0|
  have hZ : 0 ≤ Z := abs_nonneg _
  have hSZ : S ≤ S + Z := le_add_of_nonneg_right hZ
  have hdist' : ‖point (γ.getVert i) - point x‖ ≤ S + Z :=
    (hdist (hin i)).trans (add_le_add_left hNS Z)
  have hμ := hnorm (hin i)
  have hi₀ := (abs_le.mp (hlocal hx hreg (hn.trans (hNS.trans hSZ)) (hl.trans (hNS.trans hSZ))
    (hstart.trans hSZ) hdist').1).1
  have hpass : (passageTime ω (vtx 0 k) (γ.getVert i) : ℝ) ≤ walkCost ω γ :=
    (NNReal.coe_le_coe.mpr (passageTime_le_walkCost ω (γ.take i))).trans
      (locTest_real_walkCost_take_le ω γ i)
  have hμ' : V * Z - H * N - (V * U + H * N) ≤
      μ.val (point (γ.getVert i) - point (vtx 0 k)) := by
    have htri := map_add_le_add μ.val (point (γ.getVert i) - point (vtx 0 k))
      (point (vtx 0 k) - point x)
    rw [sub_add_sub_cancel] at htri
    have hadd : point (vtx 0 k) - point x =
        (((0 : ℝ) - x.1) : ℝ) • pt2 1 0 + ((k : ℝ) - x.2 0) • pt2 0 1 := by
      rw [hpt, apGeom_pt2_smul, apGeom_pt2_smul, mul_one, mul_zero, mul_zero, mul_one]
      apply WithLp.ofLp_injective
      apply Prod.ext
      · change ((0 : ℤ) : ℝ) - x.1 = (0 : ℝ) - x.1 + 0
        simp only [Int.cast_zero, add_zero]
      · apply PiLp.ext
        intro j
        have hj : j = 0 := Subsingleton.elim _ _
        subst j
        change (k : ℝ) - x.2 0 = 0 + ((k : ℝ) - x.2 0)
        rw [zero_add]
    have hup := map_add_le_add μ.val (((0 : ℝ) - x.1) • pt2 1 0)
      (((k : ℝ) - x.2 0) • pt2 0 1)
    rw [← hadd, map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs] at hup
    have hcol' : |(0 : ℝ) - x.1| ≤ N := by simpa only [vtx, Int.cast_zero] using hcol hs
    have hcolH := mul_le_mul_of_nonneg_right hcol' hH
    change μ.val (point (vtx 0 k) - point x) ≤ |(0 : ℝ) - x.1| * H + U * V at hup
    change V * Z - H * N ≤ μ.val (point (γ.getVert i) - point x) at hμ
    nlinarith only [hμ, htri, hup, hcolH]
  have hUL : U ≤ L * N := by linarith only [hsum, hY]
  have hZ' : (κ / 2) * Z ≤ (C + 2 * H + V * L + κ / 6 * (1 + L)) * N := by
    change -(A * d * (S + Z)) ≤ (passageTime ω (vtx 0 k) (γ.getVert i) : ℝ) -
      μ.val (point (γ.getVert i) - point (vtx 0 k)) at hi₀
    rw [hdA] at hi₀
    nlinarith only [hi₀, hμ', hpass, hcost, mul_le_mul_of_nonneg_left hS' (show 0 ≤ κ / 6 by
    positivity),
      mul_le_mul_of_nonneg_left hUL hV, mul_le_mul_of_nonneg_right hκV hZ, mul_nonneg hκ.le hZ]
  have hbound : Z ≤ ((C + 2 * H + V * L + κ / 6 * (1 + L)) / (κ / 2)) * N := by
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < κ / 2)).mp
    rw [← mul_assoc, mul_div_cancel₀ _ (show (κ / 2 : ℝ) ≠ 0 by positivity)]
    exact hZ'
  change ‖point (γ.getVert i) - point x‖ ≤ B * N
  exact (hdist (hin i)).trans (by dsimp [B]; linarith only [hbound, hN])

end FPPLattice
