/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanTunnelingDerivation. -/
module

public import LeanPool.C19Tunneling.Transfer

/-! # Positive transmission and a width-uniform exponential bound -/

@[expose] public section
namespace Tunneling

noncomputable section

theorem strip_increment {r s : ℝ} (hrs : r * s = 1) (n : ℕ) :
    stripPoly (r + s) (n + 1) = r ^ n + s * stripPoly (r + s) n := by
  induction n with
  | zero => simp [stripPoly]
  | succ n ih =>
      rw [stripPoly, pow_succ]
      linear_combination r * ih + stripPoly (r + s) n * hrs

theorem strip_closed {r s : ℝ} (hrs : r * s = 1) (n : ℕ) :
    (r - s) * stripPoly (r + s) n = r ^ n - s ^ n := by
  induction n with
  | zero => simp [stripPoly]
  | succ n ih =>
      rw [strip_increment hrs, pow_succ, pow_succ]
      linear_combination s * ih

theorem strip_lower {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r * s = 1) (n : ℕ) :
    r ^ n ≤ stripPoly (r + s) (n + 1) := by
  have hnonneg (m : ℕ) : 0 ≤ stripPoly (r + s) m := by
    induction m with
    | zero => simp [stripPoly]
    | succ m ih => rw [strip_increment hrs]; positivity
  rw [strip_increment hrs]
  linarith [mul_nonneg hs (hnonneg n)]

theorem strip_upper {r s : ℝ} (hs : 0 ≤ s) (hgap : 0 < r - s) (hrs : r * s = 1) (n : ℕ) :
    stripPoly (r + s) n ≤ r ^ n / (r - s) := by
  apply (le_div_iff₀ hgap).mpr
  rw [mul_comm, strip_closed hrs]
  exact sub_le_self _ (pow_nonneg hs n)

/-- Squared interface coefficient in the constant-strip transmission denominator. -/
def mismatch (b : ℝ) (z : ℂ) : ℝ := (b - 2 * z.re) ^ 2 / (4 * z.im ^ 2)

theorem mismatch_positive {b : ℝ} {z : ℂ} (hz : 0 < z.im) (h : 2 * z.re < b) :
    0 < mismatch b z := by
  unfold mismatch
  exact div_pos (pow_pos (sub_pos.mpr h) 2) (by positivity)

theorem transmission_pow_bounds {z : ℂ} (hz : 0 < z.im) (hUnit : Complex.normSq z = 1)
    {r s : ℝ} (hr : 1 < r) (hs : 0 ≤ s) (hrs : r * s = 1) (hgap : 0 < r - s)
    (hm : 2 * z.re < r + s) (n : ℕ) :
    (1 + mismatch (r + s) z * (r / (r - s)) ^ 2)⁻¹ * (r⁻¹) ^ (2 * n) ≤
      transmission (r + s) z (n + 1) ∧
    transmission (r + s) z (n + 1) ≤ (mismatch (r + s) z)⁻¹ * (r⁻¹) ^ (2 * n) := by
  let k := mismatch (r + s) z
  let p := stripPoly (r + s) (n + 1)
  have hk : 0 < k := mismatch_positive hz hm
  have hr0 : 0 < r := by linarith
  have hp : r ^ n ≤ p := strip_lower hr0.le hs hrs n
  have hp0 : 0 ≤ p := (pow_nonneg hr0.le n).trans hp
  have hb : p ≤ r ^ (n + 1) / (r - s) := strip_upper hs hgap hrs (n + 1)
  have hpow : 1 ≤ (r ^ n) ^ 2 := one_le_pow₀ (one_le_pow₀ hr.le)
  have hlow : k * (r ^ n) ^ 2 ≤ 1 + k * p ^ 2 := by
    have hsq : (r ^ n) ^ 2 ≤ p ^ 2 := by gcongr
    linarith [mul_le_mul_of_nonneg_left hsq hk.le]
  have hupper : 1 + k * p ^ 2 ≤ (1 + k * (r / (r - s)) ^ 2) * (r ^ n) ^ 2 := by
    have hsquare : p ^ 2 ≤ (r ^ (n + 1) / (r - s)) ^ 2 := by gcongr
    have hcalc : (r ^ (n + 1) / (r - s)) ^ 2 = (r / (r - s)) ^ 2 * (r ^ n) ^ 2 := by
      rw [pow_succ]
      ring
    rw [hcalc] at hsquare
    linarith [mul_le_mul_of_nonneg_left hsquare hk.le]
  have hform : transmission (r + s) z (n + 1) = (1 + k * p ^ 2)⁻¹ := by
    rw [transmission_formula hz hUnit, one_div]
    unfold k p mismatch
    ring
  have he : (r⁻¹) ^ (2 * n) = ((r ^ n) ^ 2)⁻¹ := by
    rw [Nat.mul_comm 2 n, pow_mul]
    simp only [inv_pow]
  rw [hform, he, ← mul_inv, ← mul_inv]
  exact ⟨(inv_anti₀ (by positivity) hupper), (inv_anti₀ (by positivity) hlow)⟩

end

end Tunneling
