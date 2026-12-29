/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice
public import LeanPool.FPPFluctuations.Curvature.Profile.Root.Minimizers
public import LeanPool.FPPFluctuations.Curvature.Profile.Root.Radial
import LeanPool.FPPFluctuations.Curvature.Profile.Root.Geometry
import LeanPool.FPPFluctuations.Lattice.Contact.PlanarCosts
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.MeanSkeleton
import Mathlib.Tactic.Ring

/-! Local passage-time tests control the nested chord defects for rooted minimizers. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal

theorem profileRoot_prefix_upper (μ : PtNorm 1) (t : ℝ) (N m : ℕ) {j : ℤ}
    (hN : 2 ≤ N) (ω : Config 1)
    (π : (latticeGraph 1).Walk (vtx 0 0) (vtx N j)) (hπ : IsProfileRootMinimizer μ t N ω π)
    (hbot : ⊥ < regFlat μ t (deriv (slopeCost μ) t) 0 N 0 ω)
    (K : ℝ) (hω : ProfileRootRadialGood μ N m K (vtx 0 0) ω) (k : ℕ)
    (hwidth : 10 * (2 * max (m : ℝ) ‖point (π.getVert k) - point (vtx 0 0)‖) ^ (9 / 10 : ℝ) ≤ N) :
    (walkCost ω (π.take k) : ℝ) ≤ μ.val (point (π.getVert k) - point (vtx 0 0)) +
      K * (max (m : ℝ) ‖point (π.getVert k) - point (vtx 0 0)‖) ^ (9 / 10 : ℝ) := by
  let x := vtx 0 0
  let y := π.getVert k
  have hx : InStrip 0 N x := ⟨le_rfl, Int.natCast_nonneg N⟩
  have h := hω x y
  dsimp only at h
  rw [sub_self, norm_zero, zero_add] at h
  have hstrip (hs : IsStripWalk 0 N π) :
      (walkCost ω (π.take k) : ℝ) ≤ (stripTime 0 N ω x y).toReal := by
    have hs' : InStrip 0 N y :=
      contact_support_inStrip π hs hx (π.getVert_mem_support k)
    have hfin := stripTime_lt_top (show (0 : ℤ) + 2 ≤ N by omega) ω hx hs'
    have hle : (walkCost ω (π.take k) : ℝ≥0∞) ≤ stripTime 0 N ω x y :=
      le_iInf₂ fun ρ hρ => ENNReal.coe_le_coe.mpr (profileRoot_prefix_le μ t N ω π hπ hbot k ρ hρ)
    simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono hfin.ne hle
  have hstrip' (hs : IsStripWalk 0 N π) :
      (walkCost ω (π.take k) : ℝ) ≤ μ.val (point y - point x) +
        K * (max (m : ℝ) ‖point y - point x‖) ^ (9 / 10 : ℝ) := by
    have hh := h.2 hx (contact_support_inStrip π hs hx (π.getVert_mem_support k)) hwidth
    linarith only [hstrip hs, (abs_le.mp hh).2]
  rcases hπ with ⟨hs, _⟩ | ⟨_, _, hs, _⟩ | ⟨_, hfree⟩
  · exact hstrip' hs
  · exact hstrip' hs
  · have hle : walkCost ω (π.take k) ≤ passageTime ω x y := by
      rw [passageTime]
      have : Nonempty ((latticeGraph 1).Walk x y) := ⟨π.take k⟩
      exact le_ciInf fun ρ => profileRoot_free_prefix_le π hfree k ρ
    have hh : (walkCost ω (π.take k) : ℝ) ≤ passageTime ω x y := by exact_mod_cast hle
    linarith only [hh, (abs_le.mp h.1).2]

theorem profileRoot_nested_defect (μ : PtNorm 1) (t : ℝ) (N m : ℕ) {j : ℤ}
    (hN : 2 ≤ N) (ω : Config 1)
    (π : (latticeGraph 1).Walk (vtx 0 0) (vtx N j)) (hπ : IsProfileRootMinimizer μ t N ω π)
    (hbot : ⊥ < regFlat μ t (deriv (slopeCost μ) t) 0 N 0 ω)
    {K : ℝ} (hK : 0 ≤ K) (hω : ProfileRootRadialGood μ N m K (vtx 0 0) ω)
    (v : ℕ → Pt 1) (hv : ∀ i, v i = point (π.getVert i) - point (vtx 0 0))
    {i k : ℕ} (hik : i ≤ k)
    (hwidth : 10 * (2 * max (m : ℝ) ‖v k‖) ^ (9 / 10 : ℝ) ≤ N) :
    μ.val (v i) + μ.val (v k - v i) - μ.val (v k) ≤
      3 * K * (max (m : ℝ) (‖v i‖ + ‖v k‖)) ^ (9 / 10 : ℝ) := by
  let z := π.getVert i
  let y := π.getVert k
  let pre := π.take k
  have hz : pre.getVert i = z := by rw [Walk.take_getVert, min_eq_right hik]
  have hcost₁ := passageTime_le_walkCost ω (pre.take i)
  have hcost₂ := passageTime_le_walkCost ω (pre.drop i)
  have hco : (passageTime ω (vtx 0 0) z : ℝ) + (passageTime ω z y : ℝ) ≤
      (walkCost ω pre : ℝ) := by
    exact_mod_cast (show passageTime ω (vtx 0 0) z + passageTime ω z y ≤ walkCost ω pre by
      rw [← hz, ← walkCost_take_add_drop ω pre i]
      exact add_le_add hcost₁ hcost₂)
  have hu := profileRoot_prefix_upper μ t N m hN ω π hπ hbot K hω k (hv k ▸ hwidth)
  have h₁ := (hω (vtx 0 0) z).1
  have h₂ := (hω z y).1
  rw [sub_self, norm_zero, zero_add, ← hv i] at h₁
  rw [← hv i, ← hv k, show point y - point z = v k - v i by rw [hv, hv]; abel] at h₂
  rw [← hv k] at hu
  let R := (max (m : ℝ) (‖v i‖ + ‖v k‖)) ^ (9 / 10 : ℝ)
  have hpow (s : ℝ) (hs : s ≤ ‖v i‖ + ‖v k‖) :
      K * (max (m : ℝ) s) ^ (9 / 10 : ℝ) ≤ K * R :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      ((Nat.cast_nonneg m).trans (le_max_left _ _)) (max_le_max_left _ hs) (by norm_num)) hK
  linarith only [(abs_le.mp h₁).1, (abs_le.mp h₂).1, hco, hu,
    hpow ‖v i‖ (le_add_of_nonneg_right (norm_nonneg _)),
    hpow ‖v k‖ (le_add_of_nonneg_left (norm_nonneg _))]

end FPPCurvature
