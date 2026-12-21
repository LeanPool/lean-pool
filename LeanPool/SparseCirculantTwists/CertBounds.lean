/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.CertTable

/-! # Cert Bounds -/

@[expose] public section

noncomputable section
namespace Twist.Cert

open Gadget

/-- Shifted cosine used for the nonnegative interval computation at order 1019. -/
def Y (i : ℕ) : ℝ := 1 + wave 1019 i

theorem shift_nn (i : ℕ) : 0 ≤ Y i := by
  unfold Y wave
  linarith only [Real.neg_one_le_cos (2 * Real.pi * i / 1019)]

private theorem rec_eq {i j k e : ℕ} (ha : k + j = i) (hb : k = j + e) :
    Y i + Y e + 2 * (Y j + Y k) = 4 + 2 * Y j * Y k := by
  let u (x : ℕ) := 2 * Real.pi * x / 1019
  have he : Real.cos (u i) + Real.cos (u e) = 2 * Real.cos (u j) * Real.cos (u k) := by
    have h1 : u i = u k + u j := by unfold u; rw [← ha, Nat.cast_add]; ring
    have h2 : u e = u k - u j := by unfold u; rw [hb, Nat.cast_add]; ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]
    ring
  unfold u at he
  unfold Y wave
  norm_num
  linarith only [he]

private theorem interval_step {i j k e : ℕ}
    (loi : (lo i + hi e + 2 * (hi j + hi k)) * D ≤ 4 * D * D + 2 * lo j * lo k)
    (hii : 4 * D * D + 2 * hi j * hi k ≤ (hi i + lo e + 2 * (lo j + lo k)) * D)
    (heq : Y i + Y e + 2 * (Y j + Y k) = 4 + 2 * Y j * Y k)
    (he : (lo e : ℝ) ≤ D * Y e ∧ D * Y e ≤ hi e)
    (hj : (lo j : ℝ) ≤ D * Y j ∧ D * Y j ≤ hi j)
    (hk : (lo k : ℝ) ≤ D * Y k ∧ D * Y k ≤ hi k) :
    (lo i : ℝ) ≤ D * Y i ∧ D * Y i ≤ hi i := by
  have hD : (0 : ℝ) < D := by norm_num [D]
  have hu : (↑(lo i) + (hi e : ℝ) + 2 * (↑(hi j) + ↑(hi k))) * D ≤
      4 * (D : ℝ) * D + 2*↑(lo j)*↑(lo k) := by exact_mod_cast loi
  have hv : 4 * (D : ℝ) * D + 2*↑(hi j)*↑(hi k) ≤
      (↑(hi i) + (lo e : ℝ) + 2 * (↑(lo j) + ↑(lo k))) * D := by exact_mod_cast hii
  have hjk := mul_le_mul hj.1 hk.1 (Nat.cast_nonneg _) (mul_nonneg hD.le (shift_nn j))
  have hkj := mul_le_mul hj.2 hk.2 (mul_nonneg hD.le (shift_nn k)) (Nat.cast_nonneg _)
  have heq' := congrArg (fun a => (D : ℝ) * D * a) heq
  constructor
  · apply le_of_mul_le_mul_right _ hD
    linarith only [hu, hjk, heq', mul_le_mul_of_nonneg_right he.2 hD.le,
      mul_le_mul_of_nonneg_right hj.2 hD.le, mul_le_mul_of_nonneg_right hk.2 hD.le]
  · apply le_of_mul_le_mul_right _ hD
    linarith only [hv, hkj, heq', mul_le_mul_of_nonneg_right he.1 hD.le,
      mul_le_mul_of_nonneg_right hj.1 hD.le, mul_le_mul_of_nonneg_right hk.1 hD.le]

/-- Rational enclosure for the first cosine value in the order-1019 table. -/
def Seed : Prop := 999980990092788 / 1000000000000000 ≤ Real.cos (2 * Real.pi / 1019) ∧
    Real.cos (2 * Real.pi / 1019) ≤ 999980990092789 / 1000000000000000

theorem enclosure (seed : Seed) (i : ℕ) (hi' : i ≤ 509) :
    (lo i : ℝ) ≤ D * Y i ∧ D * Y i ≤ hi i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases h0 : i = 0
    · subst i
      rw [show lo 0 = 2000000000000000 by decide +kernel,
        show hi 0 = 2000000000000000 by decide +kernel]
      norm_num [D, Y, wave]
    by_cases h1 : i = 1
    · subst i
      rw [show lo 1 = 1999980990092788 by decide +kernel,
        show hi 1 = 1999980990092789 by decide +kernel]
      unfold Seed at seed
      norm_num [D, Y, wave]
      constructor <;> linarith only [seed.1, seed.2]
    have ht := extract steps (i := i - 2) (by omega)
    rw [Nat.sub_add_cancel (show 2 ≤ i by omega)] at ht
    unfold test at ht
    simp only [decide_eq_true_eq] at ht
    exact interval_step ht.1 ht.2 (rec_eq (by omega) (by omega))
      (ih (i % 2) (by omega) (by omega))
      (ih (i / 2) (by omega) (by omega))
      (ih (i - i / 2) (by omega) (by omega))

private theorem fold_eq (x : ℕ) : wave 1019 x = wave 1019 (fold x) := by
  rw [wave_congr (by decide : 0 < 1019) (Nat.mod_modEq x 1019).symm]
  unfold fold
  rcases le_total (x % 1019) (1019 - x % 1019) with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h]
  have ht : x % 1019 ≤ 1019 := by omega
  unfold wave
  rw [Nat.cast_sub ht]
  push_cast
  rw [show 2 * Real.pi * (1019 - ↑(x % 1019)) / 1019 =
    2 * Real.pi - 2 * Real.pi * ↑(x % 1019) / 1019 by ring, Real.cos_two_pi_sub]

/-- Contribution of jump `a` to the score at twist `p` and Fourier mode `k`. -/
def term (p k a : ℕ) : ℝ := wave 1019 (a * p) * (1 - wave 1019 (a * k))

theorem bound_term (seed : Seed) (p k a : ℕ) :
    term p k a * D * D + bot p k a ≤ (top p k a : ℝ) := by
  let j := fold (a * p)
  let l := fold (a * k)
  have hj := enclosure seed j (by unfold j fold; omega)
  have hl := enclosure seed l (by unfold l fold; omega)
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hprod := mul_le_mul hj.1 hl.1 (Nat.cast_nonneg _) (mul_nonneg hD (shift_nn j))
  have ht : term p k a = (Y j - 1) * (2 - Y l) := by
    unfold term Y j l
    rw [fold_eq (a * p), fold_eq (a * k)]
    ring
  rw [ht]
  unfold bot top
  push_cast
  change _ + (2 * (D : ℝ) * D + ↑(lo j)*↑(lo l)) ≤ (2 * (hi j : ℝ)+↑(hi l)) * D
  linarith only [hprod, mul_le_mul_of_nonneg_right hj.2 hD, mul_le_mul_of_nonneg_right hl.2 hD]

end Twist.Cert
