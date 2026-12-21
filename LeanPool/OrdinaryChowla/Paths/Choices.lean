/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Paths.Powers

/-! # Scalar and central choices for the endpoint-size threshold -/

@[expose] public section
noncomputable section
namespace Chowla.Paths

variable {C d c J : ℝ}

/-- J = 0 gives the scalar threshold. In the central case J bounds the
number of sums of right horizontal constants for a pair of endpoints. -/
def testCut (C c d J : ℝ) := c * side C d ^ 4 / (1 + J)

theorem kappa_le_one (hc : 1 ≤ C) (hd : 0 < d) (hd1 : d ≤ 1) : kappa C d ≤ 1 := by
  have hc' := zero_lt_one.trans_le hc
  have h1 : d ^ 3 ≤ 1 := pow_le_one₀ hd.le hd1
  have h2 : d ^ 3 / C ≤ 1 := (div_le_one hc').mpr (h1.trans hc)
  have h3 := pow_le_one₀ (by positivity : 0 ≤ d ^ 3 / C) h2 (n := 2)
  refine (div_le_one (by positivity : 0 < 8 * (2 + 4 * C) ^ 2)).mpr (h3.trans ?_)
  have h4 := one_le_pow₀ (by linarith : 1 ≤ 2 + 4 * C) (n := 2)
  linarith

theorem side_le_one (hc : 1 ≤ C) (hd : 0 < d) (hd1 : d ≤ 1) : side C d ≤ 1 := by
  have h1 := mul_le_of_le_one_right hd.le (kappa_le_one hc hd hd1)
  unfold side
  linarith

theorem testCut_small (hc : 1 ≤ C) (hd : 0 < d) (hd1 : d ≤ 1)
    (hc₀ : 0 < c) (hsmall : 4 * C * c ≤ 1) (hj : 0 ≤ J) :
    0 < testCut C c d J ∧ C * testCut C c d J ≤ side C d / 2 / 2 := by
  have hc' := zero_lt_one.trans_le hc
  have hp := side_pos hc' hd
  have h1 : side C d ^ 4 ≤ side C d := by
    simpa only [pow_one] using pow_le_pow_of_le_one hp.le (side_le_one hc hd hd1)
      (show 1 ≤ 4 by decide)
  have h2 : testCut C c d J ≤ c * side C d :=
    (div_le_self (by positivity) (by linarith : 1 ≤ 1 + J)).trans
      (mul_le_mul_of_nonneg_left h1 hc₀.le)
  refine ⟨by unfold testCut; positivity, ?_⟩
  linarith [mul_le_mul_of_nonneg_left h2 hc'.le, mul_le_mul_of_nonneg_right hsmall hp.le]

/-- One fixed power and one fixed constant work for both applications.
In particular no constant depends on the number of central lifting steps. -/
theorem testCut_range (hc : 0 < C) (hc₀ : 0 < c) :
    ∃ A : ℝ, 0 < A ∧ ∀ d J : ℝ, 0 < d → d ≤ 1 → 0 ≤ J → (1 + J) * d ≤ 1 →
      Range A 29 d (testCut C c d J) := by
  obtain ⟨a, ha, h⟩ := bound_side 1 1 hc
  refine ⟨c * a ^ 4, by positivity, ?_⟩
  intro d J hd hd1 hj hj'
  have h1 : a * d ^ 7 ≤ side C d :=
    h d d ⟨hd, hd1, by simp⟩
  have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ a * d ^ 7) h1 4
  refine ⟨hd, hd1, ?_⟩
  rw [testCut, le_div_iff₀ (by positivity)]
  calc
    _ = c * (a * d ^ 7) ^ 4 * ((1 + J) * d) := by ring
    _ ≤ c * (a * d ^ 7) ^ 4 := mul_le_of_le_one_right (by positivity) hj'
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 hc₀.le

end Chowla.Paths
