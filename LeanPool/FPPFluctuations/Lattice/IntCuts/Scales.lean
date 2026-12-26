/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntCuts.Defs
public import LeanPool.FPPFluctuations.Lattice.ScWidth.Defs
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPFluctuations.Lattice.Convex.Defs
public import Mathlib.Algebra.Order.Round
import LeanPool.FPPFluctuations.Lattice.IntCoordinates
import LeanPool.FPPFluctuations.Lattice.ScWidth.Spec
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import LeanPool.FPPFluctuations.Frozen.Lattice.ScaleRSpec
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import Mathlib.Tactic.Linarith

/-! Scale comparisons and the rounding error in the reduced cost. -/

public section

namespace FPPLattice

open CurvatureVariance
open scoped NNReal BigOperators

theorem intCut_scale_spec (μ : PtNorm 1) {s t : ℝ} (hs : 1 ≤ s) :
    let Q := envelopeB μ (1 / 10) 1 s t
    let w := scWidth μ s t Q
    scaleR μ s t ≤ Q ∧ 0 < Q ∧ 0 < w ∧ s * secondDiff μ t (w / s) = Q := by
  intro Q w
  have hs₀ := zero_lt_one.trans_le hs
  have hRQ : scaleR μ s t ≤ Q := by
    simpa only [scaleRA_one] using
      scaleRA_le_envelopeB μ (by norm_num : (0 : ℝ) < 1 / 10) one_pos hs t
  have hQ := ((scaleR_spec μ hs₀ t).1).trans_le hRQ
  exact ⟨hRQ, hQ, scWidth_spec μ hs₀ hQ t⟩

theorem intCut_width_ratio (μ : PtNorm 1) {n N s t l r : ℝ} (hn : 1 ≤ n) (hN : n ≤ N)
    (hs : 1 ≤ s) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hlQ : envelopeB μ (1 / 10) 1 N t = l * envelopeB μ (1 / 10) 1 n t)
    (hrQ : envelopeB μ (1 / 10) 1 s t = r * envelopeB μ (1 / 10) 1 N t)
    (hnear : envelopeB μ (1 / 10) 1 n t ≤ 2 * scaleR μ n t) :
    scWidth μ s t (envelopeB μ (1 / 10) 1 s t) ≤
      (4 * l ^ 2 * r ^ 2) * scWidth μ N t (envelopeB μ (1 / 10) 1 N t) := by
  obtain ⟨hR, _, hw, he⟩ := intCut_scale_spec μ (hn.trans hN) (t := t)
  obtain ⟨hR', _, hw', he'⟩ := intCut_scale_spec μ hs (t := t)
  have hn₀ := zero_lt_one.trans_le hn
  have hww := int_width_bounds μ (hn₀.trans_le hN) hw t hR he
  have hww' := int_width_bounds μ (zero_lt_one.trans_le hs) hw' t hR' he'
  have hRn := (scaleR_spec μ hn₀ t).1
  have hlow := (pow_le_pow_left₀ hRn.le (scaleR_mono μ hn₀ hN t) 2).trans hww.1
  have hq : envelopeB μ (1 / 10) 1 s t ≤ r * (l * (2 * scaleR μ n t)) := by
    rw [hrQ, hlQ]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnear hl) hr
  calc
    _ ≤ _ := hww'.2.1.trans hww'.2.2
    _ ≤ (r * (l * (2 * scaleR μ n t))) ^ 2 :=
      pow_le_pow_left₀ ((scaleR_spec μ (zero_lt_one.trans_le hs) t).1.le.trans hR') hq 2
    _ = (4 * l ^ 2 * r ^ 2) * scaleR μ n t ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)

theorem intCut_abs_secant_le (μ : PtNorm 1) (t : ℝ) {u : ℝ} (hu : 0 < u) :
    |symmSecant μ t u| ≤ μ.val (pt2 0 1) := by
  rw [symmSecant, abs_div, abs_of_pos (by positivity : 0 < 2 * u), div_le_iff₀ (by positivity)]
  have h := abs_slopeCost_sub_le μ (t + u) (t - u)
  rw [show t + u - (t - u) = 2 * u by ring, abs_of_pos (by positivity : 0 < 2 * u)] at h
  exact h

theorem intCut_round_error (n : ℕ) (t : ℝ) :
    |(round ((n : ℝ) * t) : ℝ) - t * n| ≤ 1 / 2 := by
  rw [mul_comm t, abs_sub_comm]
  exact abs_sub_round _

theorem intCut_centered_le (μ : PtNorm 1) (n : ℕ) (t b cost H : ℝ)
    (hb : |b| ≤ μ.val (pt2 0 1))
    (hcost : cost - n * slopeCost μ t ≤ H) :
    cost - scLinear μ t b (vtx n (round ((n : ℝ) * t))) ≤ H + μ.val (pt2 0 1) / 2 := by
  have h := mul_le_mul hb (intCut_round_error n t) (abs_nonneg _) (apply_nonneg _ _)
  rw [← abs_mul] at h
  have hh := neg_le_abs (b * ((round ((n : ℝ) * t) : ℝ) - t * n))
  simp only [scLinear, vtx, Int.cast_natCast]
  linarith only [h, hh, hcost]

theorem intCut_sum_reduced (μ : PtNorm 1) (t b q : ℝ) {N k : ℕ}
    (W : IntCutWalks N k) (ω : Config 1) (h0 : W.height 0 = 0)
    (hz : W.height (Fin.last k) = round (((k * N : ℕ) : ℝ) * t))
    (hmin : (∑ j : Fin k, walkCost ω (W.piece j)) = passageTime ω 0
      (vtx (k * N : ℕ) (round (((k * N : ℕ) : ℝ) * t)))) :
    (∑ j : Fin k, ((walkCost ω (W.piece j) : ℝ) -
        scLinear μ t b (vtx ((j.val : ℤ) * N + N) (W.height j.succ) -
          vtx ((j.val : ℤ) * N) (W.height j.castSucc))) / q) =
      ((passageTime ω 0 (vtx (k * N : ℕ) (round (((k * N : ℕ) : ℝ) * t))) : ℝ) -
        scLinear μ t b (vtx (k * N : ℕ) (round (((k * N : ℕ) : ℝ) * t)))) / q := by
  let f (i : Fin (k + 1)) := scLinear μ t b (vtx ((i.val : ℤ) * N) (W.height i))
  have hs (j : Fin k) :
      scLinear μ t b (vtx ((j.val : ℤ) * N + N) (W.height j.succ) -
          vtx ((j.val : ℤ) * N) (W.height j.castSucc)) = f j.succ - f j.castSucc := by
    simp only [scLinear, f, vtx, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub, Int.cast_add,
      Int.cast_mul, Int.cast_natCast]
    ring
  have htelescope : (∑ j : Fin k, (f j.succ - f j.castSucc)) = f (Fin.last k) - f 0 := by
    rw [Finset.sum_sub_distrib]
    have h := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
    linarith only [h]
  have hf0 : f 0 = 0 := by
    simp only [f, Fin.val_zero, Nat.cast_zero, zero_mul, h0, scLinear, vtx, Int.cast_zero,
      sub_zero, mul_zero, add_zero]
  have hfk : f (Fin.last k) = scLinear μ t b
      (vtx (k * N : ℕ) (round (((k * N : ℕ) : ℝ) * t))) := by
    simp only [f, Fin.val_last, hz, Nat.cast_mul]
  simp_rw [hs]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, htelescope, hf0, sub_zero, hfk, ← NNReal.coe_sum,
    hmin]

end FPPLattice
