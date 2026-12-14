/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowPatch.Defs
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.Vtx
import LeanPool.FPPFluctuations.Lattice.PowPatch.LastApproach
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice

/-! Ordered cut vertices on the strict first prefix of a switch. -/

public section

open SimpleGraph

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

/-- The first prefix crosses radii `2S` and `S` in order on its final approach to the switch. -/
theorem powSave_exists_prefix_cuts {n s : ℕ} {i y : ℤ}
    (q : (latticeGraph 1).Walk (vtx 0 i) (vtx n y)) (hs : s ≤ q.length)
    {z : Vertex 1} {v : Pt 1} {S ε : ℝ} (hS : 2 ≤ S) (hv : ‖v‖ = 1)
    (hz : 20 * S < (z.1 : ℝ)) (hcut : ‖point (q.getVert s) - point z‖ ≤ 1)
    (hline : PowHalfLineNear q s z v S ε) :
    ∃ k l : ℕ, k ≤ l ∧ l ≤ s ∧
      ‖point (q.getVert k) - (point z - (2 * S) • v)‖ ≤ 2 * ε ^ 2 * S + 2 ∧
      ‖point (q.getVert l) - (point z - S • v)‖ ≤ 2 * ε ^ 2 * S + 2 := by
  let w := point (q.getVert s)
  let x (i : ℕ) := point (q.getVert (s - i)) - w
  have hw : ‖w - point z‖ ≤ 1 := hcut
  have hx₀ : x 0 = 0 := by simp only [x, w, Nat.sub_zero, sub_self]
  have hxₛ : 2 * S ≤ ‖x s‖ := by
    have hc := (stripCompare_abs_fst_le_norm (w - point z)).trans hw
    have h := stripCompare_abs_fst_le_norm (x s)
    change |w.fst - (z.1 : ℝ)| ≤ 1 at hc
    simp only [x, Nat.sub_self, Walk.getVert_zero] at h
    change |((0 : ℤ) : ℝ) - w.fst| ≤ ‖point (vtx 0 i) - w‖ at h
    rw [Int.cast_zero] at h
    simp only [x, Nat.sub_self, Walk.getVert_zero]
    linarith only [hz, hS, (abs_le.mp hc).1, h, neg_le_abs (0 - w.fst)]
  have hxStep (k : ℕ) (hk : k < s) : ‖x (k + 1) - x k‖ ≤ 1 := by
    dsimp only [x]
    rw [sub_sub_sub_cancel_right]
    have he : s - (k + 1) + 1 = s - k := by omega
    have ha := norm_point_sub_point_of_adj (q.adj_getVert_succ (i := s - (k + 1)) (by omega))
    rw [he] at ha
    exact ha.le
  obtain ⟨i₂, hi₂, hi₂l, hi₂u, _⟩ := powPatch_first_radius x (by linarith only [hS] : 0 < 2 * S)
    hx₀ hxₛ hxStep
  obtain ⟨i₁, hi₁, hi₁l, hi₁u, hprev⟩ := powPatch_first_radius x (by linarith only [hS] : 0 < S)
    hx₀ ((by linarith only [hS] : S ≤ 2 * S).trans hxₛ) hxStep
  have ho : i₁ ≤ i₂ := le_of_not_gt fun h => (hprev i₂ h).not_ge
    ((by linarith only [hS] : S ≤ 2 * S).trans hi₂l)
  have htarget (k : ℕ) {R : ℝ} (hR : R ≤ 2 * S) (hl : R ≤ ‖x k‖) (hu : ‖x k‖ ≤ R + 1) :
      ‖point (q.getVert (s - k)) - (point z - R • v)‖ ≤ 2 * ε ^ 2 * S + 2 := by
    let d := point (q.getVert (s - k)) - point z
    have hdx : d - x k = w - point z := by dsimp only [d, x]; abel
    have hnorm := (abs_norm_sub_norm_le d (x k))
    rw [hdx] at hnorm
    have h1 := abs_le.mp (hnorm.trans hw)
    have hrad : ‖d‖ ≤ 5 * S := by linarith only [h1.2, hu, hR, hS]
    obtain ⟨α, ha, hclose⟩ := hline.1 (s - k) (Nat.sub_le _ _) hrad
    have he : point (q.getVert (s - k)) - (point z - α • v) = d + α • v := by
      dsimp only [d]; abel
    rw [he] at hclose
    have hnorm' : |‖d‖ - α| ≤ ε ^ 2 * S := by
      have hh := abs_norm_sub_norm_le d (-(α • v))
      rw [norm_neg, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg ha, sub_neg_eq_add]
        at hh
      exact hh.trans hclose
    have hb := abs_le.mp hnorm'
    have hα : |R - α| ≤ ε ^ 2 * S + 2 := abs_le.mpr
      ⟨by linarith only [hb.1, h1.2, hu], by linarith only [hb.2, h1.1, hl]⟩
    have he' : point (q.getVert (s - k)) - (point z - R • v) = (d + α • v) + (R - α) • v := by
      dsimp only [d]; module
    rw [he']
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, hv, mul_one]
    linarith only [hα, hclose]
  exact ⟨s - i₂, s - i₁, by omega, Nat.sub_le _ _, htarget i₂ le_rfl hi₂l hi₂u,
    htarget i₁ (by linarith only [hS]) hi₁l hi₁u⟩

end FPPLattice
