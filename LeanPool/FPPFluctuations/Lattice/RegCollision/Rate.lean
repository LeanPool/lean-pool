/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegPaths
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Frozen.Lattice.ScaleRSpec

/-!
# Height counts and the collision exponent

The extra integer in the height count is absorbed by the uniform positive
lower bound on the width. The exponential history length then pays for
the polynomial enlargement of the window.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

private theorem regCollision_height_card_le (μ : PtNorm 1) (η : ℝ) (n : ℕ) (t : ℝ) (i : ℤ) :
    ((regHeights μ η n t i).card : ℝ) ≤ 2 * ((n : ℝ) ^ η * scaleR μ n t ^ 2) + 1 := by
  let w := (n : ℝ) ^ η * scaleR μ n t ^ 2
  let a := t * (i : ℝ) - w
  let b := t * (i : ℝ) + w
  change ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) ≤ 2 * w + 1
  by_cases h : ⌈a⌉ ≤ ⌊b⌋ + 1
  · have h' : (0 : ℤ) ≤ ⌊b⌋ + 1 - ⌈a⌉ := by omega
    rw [Int.card_Icc, show (((⌊b⌋ + 1 - ⌈a⌉ : ℤ).toNat : ℕ) : ℝ) =
      ((⌊b⌋ + 1 - ⌈a⌉ : ℤ) : ℝ) by exact_mod_cast Int.toNat_of_nonneg h']
    push_cast
    linarith only [Int.floor_le b, Int.le_ceil a, show b - a = 2 * w by dsimp [a, b]; ring]
  · rw [Finset.Icc_eq_empty (by omega), Finset.card_empty, Nat.cast_zero]
    dsimp [w]
    positivity

/-- A slope-independent coefficient absorbs the integer rounding of both
height endpoints. The root equation and the vertical Lipschitz bound suffice. -/
theorem regCollision_exists_height_card_le (μ : PtNorm 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ {η : ℝ}, 0 ≤ η → ∀ {n : ℕ}, 1 ≤ n → ∀ t : ℝ, ∀ i : ℤ,
      ((regHeights μ η n t i).card : ℝ) ≤ B * (n : ℝ) ^ η * scaleR μ n t ^ 2 := by
  let A := μ.val (pt2 0 1)
  let K := A + 1
  have hA : 0 ≤ A := apply_nonneg _ _
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨2 + K ^ 2, by positivity, ?_⟩
  intro η hη n hn t i
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos := zero_lt_one.trans_le hnR
  let R := scaleR μ n t
  obtain ⟨hR, hroot⟩ := scaleR_spec μ hnpos t
  change 0 < R at hR
  change (n : ℝ) * secondDiff μ t (R ^ 2 / n) = R at hroot
  have hb := mul_le_mul_of_nonneg_left (secondDiff_le_mul_abs μ t (R ^ 2 / n)) hnpos.le
  rw [hroot, abs_of_nonneg (div_nonneg (sq_nonneg _) hnpos.le)] at hb
  change R ≤ (n : ℝ) * (A * (R ^ 2 / n)) at hb
  rw [show (n : ℝ) * (A * (R ^ 2 / n)) = (A * R) * R by field_simp] at hb
  have hAR : 1 ≤ A * R := le_of_mul_le_mul_right (by simpa only [one_mul] using hb) hR
  have hKR : 1 ≤ K * R := hAR.trans (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) hR.le)
  have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hKR 2
  rw [one_pow, mul_pow] at hsq
  have hw : 1 ≤ (n : ℝ) ^ η * (K ^ 2 * R ^ 2) :=
    hsq.trans (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hnR hη))
  have hcard := regCollision_height_card_le μ η n t i
  change ((regHeights μ η n t i).card : ℝ) ≤ 2 * ((n : ℝ) ^ η * R ^ 2) + 1 at hcard
  change ((regHeights μ η n t i).card : ℝ) ≤ (2 + K ^ 2) * (n : ℝ) ^ η * R ^ 2
  linarith only [hcard, hw]

/-- The window and the final lower bound can both use exponent `g * κ / 4`. -/
theorem regCollision_rate {n g κ lam k W B a m s e : ℝ}
    (hn : 0 < n) (hg : 0 < g) (hlam : 0 < lam)
    (hk : κ * Real.log n ≤ k) (hk₀ : 0 ≤ k) (hW : 0 < W) (hB : 0 < B)
    (ha : 1 / 2 ≤ a) (hm : m ≤ (g / (4 * lam)) * k) (hs : 0 ≤ s)
    (he : e ≤ B * n ^ (g * κ / 4) * W * Real.exp (-g * k))
    (h : a ^ 2 * Real.exp (-lam * m / a) ≤ s * e) :
    (1 / (4 * B)) * n ^ (g * κ / 4) / W ≤ s := by
  have ha₀ : 0 < a := by linarith only [ha]
  have hkγ : 0 ≤ g * k := mul_nonneg hg.le hk₀
  have hm' := mul_le_mul_of_nonneg_left hm hlam.le
  rw [show lam * (g / (4 * lam) * k) = g * k / 4 by field_simp] at hm'
  have hexp : -(g * k) / 2 ≤ -lam * m / a := by
    apply (le_div_iff₀ ha₀).2
    have hh := mul_le_mul_of_nonneg_left ha (show 0 ≤ g * k / 2 by positivity)
    linarith only [hh, hm']
  have hsq : (1 / 4 : ℝ) ≤ a ^ 2 := by
    convert pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) ha 2 using 1
    norm_num
  have hprod :=
    (mul_le_mul hsq (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le (sq_nonneg a)).trans
      (h.trans (mul_le_mul_of_nonneg_left he hs))
  have hc : (1 / 4 : ℝ) * Real.exp (g * k / 2) ≤ s * (B * n ^ (g * κ / 4) * W) := by
    apply (le_of_mul_le_mul_right ?_ (Real.exp_pos (-g * k)))
    rw [mul_assoc, ← Real.exp_add, show g * k / 2 + -g * k = -(g * k) / 2 by ring]
    simpa only [mul_assoc] using hprod
  have hr : n ^ (g * κ / 4) * n ^ (g * κ / 4) ≤ Real.exp (g * k / 2) := by
    rw [← Real.rpow_add hn, Real.rpow_def_of_pos hn]
    apply Real.exp_le_exp.mpr
    have hlog := mul_le_mul_of_nonneg_left hk (show 0 ≤ g / 2 by positivity)
    linarith only [hlog]
  have hs' := (mul_le_mul_of_nonneg_left hr (show 0 ≤ (1 / 4 : ℝ) by norm_num)).trans hc
  have hnη : 0 < n ^ (g * κ / 4) := Real.rpow_pos_of_pos hn _
  apply (div_le_iff₀ hW).2
  apply le_of_mul_le_mul_right _ (mul_pos (by positivity : 0 < 4 * B) hnη)
  calc
    (1 / (4 * B) * n ^ (g * κ / 4)) * (4 * B * n ^ (g * κ / 4)) =
        n ^ (g * κ / 4) * n ^ (g * κ / 4) := by field_simp
    _ ≤ (s * W) * (4 * B * n ^ (g * κ / 4)) := by linarith only [hs']

end FPPLattice
