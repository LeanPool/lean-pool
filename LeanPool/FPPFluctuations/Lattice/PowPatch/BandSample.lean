/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.PowPatch.Band
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Match a band vertex to a nearby projection on the incoming prefix. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

/-- A prefix vertex with approximately the same longitudinal projection as a band point is
within a short connection distance, and is still macroscopically far from the switch. -/
theorem powPatch_exists_band_sample {u v x : Vertex 1} (q : (latticeGraph 1).Walk u v)
    {s r : ℕ} (hsr : s ≤ r) (hr : r ≤ q.length) {e : Pt 1} {S ε : ℝ}
    (he : ‖e‖ = 1) (hS : 12 ≤ S) (hε : 0 < ε) (hε₀ : ε ≤ 1 / 100)
    (hstart : 4 * S ≤ ‖point (q.getVert s) - point (q.getVert r)‖)
    (hball : ∀ k, s ≤ k → k ≤ r → ‖point (q.getVert k) - point (q.getVert r)‖ ≤ 5 * S)
    (hray : PowHalfLineNear q r (q.getVert r) e S ε) (hx : PowPatchBand (q.getVert r) e S ε x) :
    ∃ k ≤ r, S - 4 ≤ ‖point (q.getVert k) - point (q.getVert r)‖ ∧
      ‖point (q.getVert k) - point (q.getVert r)‖ ≤ 5 * S ∧
      ‖point x - point (q.getVert k)‖ ≤ 1 + 3 * ε * S := by
  classical
  let z := q.getVert r
  let p := pt2 (-(e.snd 0)) e.fst
  let ξ (x : Vertex 1) := inner ℝ (point x - point z) e
  let η (x : Vertex 1) := inner ℝ (point x - point z) p
  obtain ⟨hl, hu, hside, hside'⟩ : -2 * S - 3 ≤ ξ x ∧ ξ x ≤ -S + 3 ∧
      ε * S / 2 ≤ η x ∧ η x ≤ 2 * ε * S := hx
  have hSpos : 0 < S := by linarith only [hS]
  have hε₁ : ε ≤ 1 := by linarith only [hε₀]
  have hεsq : ε ^ 2 * S ≤ ε * S := by
    have h := mul_le_mul_of_nonneg_right hε₁ (mul_nonneg hε.le hSpos.le)
    linarith only [h]
  have hεS := mul_le_mul_of_nonneg_right hε₀ hSpos.le
  have hp := powPatch_perp_unit e he
  have hpre (k : ℕ) (hsk : s ≤ k) (hkr : k ≤ r) :
      ∃ c : ℝ, 0 ≤ c ∧ |ξ (q.getVert k) + c| ≤ ε ^ 2 * S ∧ |η (q.getVert k)| ≤ ε ^ 2 * S ∧
        ‖point (q.getVert k) - point z‖ ≤ ε ^ 2 * S + c := by
    obtain ⟨c, hc, h⟩ := hray.1 k hkr (hball _ hsk hkr)
    have h' : ‖point (q.getVert k) - point z + c • e‖ ≤ ε ^ 2 * S := by
      rwa [show point (q.getVert k) - point z + c • e = point (q.getVert k) - (point z - c • e) by
      abel]
    have hξ := abs_real_inner_le_norm (point (q.getVert k) - point z + c • e) e
    have hη := abs_real_inner_le_norm (point (q.getVert k) - point z + c • e) p
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one,
      mul_one] at hξ
    rw [inner_add_left, real_inner_smul_left, powPatch_inner_perp, mul_zero, add_zero, hp, mul_one]
    at hη
    have hn := norm_sub_le (point (q.getVert k) - point z + c • e) (c • e)
    rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, he, mul_one] at hn
    exact ⟨c, hc, hξ.trans h', hη.trans h', by linarith only [hn, h']⟩
  have hslt : ξ (q.getVert s) < ξ x := by
    obtain ⟨c, _, hξ, _, hd⟩ := hpre s le_rfl hsr
    linarith only [(abs_le.mp hξ).2, hstart, hd, hl, hεsq, hεS, hS]
  have hhit : ∃ k : ℕ, ξ x ≤ ξ (q.getVert (s + k)) := by
    refine ⟨r - s, ?_⟩
    rw [Nat.add_sub_of_le hsr, show ξ (q.getVert r) = 0 by simp [ξ, z]]
    linarith only [hu, hS]
  let k := Nat.find hhit
  have hk : ξ x ≤ ξ (q.getVert (s + k)) := Nat.find_spec hhit
  have hkr : k ≤ r - s := Nat.find_min' hhit (by
    rw [Nat.add_sub_of_le hsr, show ξ (q.getVert r) = 0 by simp [ξ, z]]
    linarith only [hu, hS])
  have hkpos : 0 < k := by
    by_contra! h
    rw [show k = 0 by omega, Nat.add_zero] at hk
    exact hslt.not_ge hk
  let w := q.getVert (s + k)
  let w₀ := q.getVert (s + (k - 1))
  have hab : (latticeGraph 1).Adj w₀ w := by
    have h := q.adj_getVert_succ (i := s + (k - 1)) (by omega)
    rwa [show s + (k - 1) + 1 = s + k by omega] at h
  have hξstep : |ξ w - ξ w₀| ≤ 1 := by
    change |inner ℝ (point w - point z) e - inner ℝ (point w₀ - point z) e| ≤ _
    rw [← inner_sub_left, sub_sub_sub_cancel_right]
    have h := abs_real_inner_le_norm (point w - point w₀) e
    rw [norm_point_sub_point_of_adj hab.symm, he, mul_one] at h
    exact h
  have hprev : ξ w₀ < ξ x := lt_of_not_ge (Nat.find_min hhit (by omega))
  have hdistξ : |ξ x - ξ w| ≤ 1 := by
    change ξ x ≤ ξ w at hk
    rw [abs_of_nonpos (sub_nonpos.mpr hk)]
    linarith only [(abs_le.mp hξstep).2, hprev]
  obtain ⟨_, _, _, hdistη, _⟩ := hpre (s + k) (by omega) (by omega)
  have hdis : ‖point x - point w‖ ≤ 1 + 3 * ε * S := by
    have heq : point x - point w = (ξ x - ξ w) • e + (η x - η w) • p := by
      rw [sub_smul, sub_smul]
      have h₁ := powPatch_coord_decompose (point x - point z) e he
      have h₂ := powPatch_coord_decompose (point w - point z) e he
      change point x - point z = ξ x • e + η x • p at h₁
      change point w - point z = ξ w • e + η w • p at h₂
      calc
        point x - point w = (point x - point z) - (point w - point z) := by abel
        _ = _ := by rw [h₁, h₂]; abel
    have h := norm_add_le ((ξ x - ξ w) • e) ((η x - η w) • p)
    rw [norm_smul, norm_smul, he, hp, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, ← heq]
    at h
    have hd := abs_sub (η x) (η w)
    rw [abs_of_nonneg (by linarith only [hside, hεS, mul_nonneg hε.le hSpos.le] : 0 ≤ η x)] at hd
    linarith only [h, hd, hdistξ, hdistη, hside', hεsq]
  refine ⟨s + k, by omega, ?_, hball _ (by omega) (by omega), hdis⟩
  have h := abs_real_inner_le_norm (point w - point z) e
  rw [he, mul_one] at h
  change |ξ w| ≤ _ at h
  linarith only [neg_abs_le (ξ w), h, (abs_le.mp hdistξ).1, hu]

end FPPLattice
