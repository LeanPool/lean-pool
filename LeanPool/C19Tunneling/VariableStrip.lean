/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanTunnelingDerivation. -/
module

public import LeanPool.C19Tunneling.Decay

/-! # Ordered real transfer with no requirement of a flat interior -/

@[expose] public section
namespace Tunneling

noncomputable section

/-- Process the rightmost row first, then the remaining rows towards the left. -/
def throughRows (z : ℂ) : List ℝ → Bond
  | [] => (z, 1)
  | b :: bs => back b (throughRows z bs)

theorem throughRows_current (z : ℂ) (rows : List ℝ) :
    current (throughRows z rows) = z.im := by
  induction rows with
  | nil => simp [throughRows, current]
  | cons b bs ih => rw [throughRows, back_current, ih]

theorem rows_flux_balance {z : ℂ} (hz : 0 < z.im) (rows : List ℝ) :
    Complex.normSq (incoming z (throughRows z rows)) =
      1 + Complex.normSq (reflected z (throughRows z rows)) := by
  have h := throughRows_current z rows
  conv at h => lhs; arg 1; rw [mode_decomposition hz (throughRows z rows)]
  rw [mode_current] at h
  have he : (Complex.normSq (incoming z (throughRows z rows)) -
      Complex.normSq (reflected z (throughRows z rows)) - 1) * z.im = 0 := by linarith
  have := (mul_eq_zero.mp he).resolve_right (ne_of_gt hz)
  linarith

theorem rows_dominance {z : ℂ} (hz : z.re ≤ 1) {rows : List ℝ}
    (bounded : ∀ b ∈ rows, 2 ≤ b) :
    1 ≤ (throughRows z rows).2.re ∧ (throughRows z rows).1.re ≤ (throughRows z rows).2.re := by
  induction rows with
  | nil => exact ⟨le_rfl, hz⟩
  | cons b bs ih =>
      have hb : 2 ≤ b := bounded b (by simp)
      obtain ⟨h₁, h₂⟩ := ih (fun d hd => bounded d (List.mem_cons_of_mem _ hd))
      simp only [throughRows, back, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have h := mul_nonneg (sub_nonneg.mpr hb) (le_trans zero_le_one h₁)
      constructor <;> nlinarith

theorem rows_growth {z : ℂ} (hz : z.re ≤ 1) {r s : ℝ} (hr : 0 ≤ r)
    (hrs : r * s = 1) (hgap : 2 ≤ r + s) {rows : List ℝ} (bounded : ∀ b ∈ rows, r + s ≤ b) :
    r ^ rows.length * (1 - s * z.re) ≤
      (throughRows z rows).2.re - s * (throughRows z rows).1.re := by
  induction rows with
  | nil => simp [throughRows]
  | cons b bs ih =>
      have htail d (hd : d ∈ bs) := bounded d (List.mem_cons_of_mem _ hd)
      have h₁ := (rows_dominance hz (fun d hd => hgap.trans (htail d hd))).1
      have hb := bounded b (by simp)
      have hg := mul_nonneg (sub_nonneg.mpr hb) (le_trans zero_le_one h₁)
      have hi := mul_le_mul_of_nonneg_left (ih htail) hr
      simp only [List.length_cons, pow_succ, throughRows, back, Complex.sub_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      nlinarith only [hg, hi, congrArg (fun x : ℝ => x * (throughRows z bs).1.re) hrs]

/-- The outgoing-to-incoming current ratio for the ordered variable strip. -/
def rowTransmission (z : ℂ) (rows : List ℝ) : ℝ :=
  (Complex.normSq (incoming z (throughRows z rows)))⁻¹

theorem row_transmission_positive {z : ℂ} (hz : 0 < z.im) (rows : List ℝ) :
    0 < rowTransmission z rows := by
  unfold rowTransmission
  rw [rows_flux_balance hz]
  exact inv_pos.mpr (by linarith [Complex.normSq_nonneg (reflected z (throughRows z rows))])

theorem row_transmission_bound {z : ℂ} (hz : 0 < z.im)
    (hlead : z.re ≤ 1) {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (hrs : r * s = 1)
    (hgap : 2 ≤ r + s) (hinc : 0 < 1 - s * z.re) {b : ℝ} {bs : List ℝ}
    (bounded : ∀ d ∈ b :: bs, r + s ≤ d) :
    rowTransmission z (b :: bs) ≤ 4 * ((1 - s * z.re)⁻¹) ^ 2 * (r⁻¹) ^ (2 * (b :: bs).length) := by
  let q := throughRows z (b :: bs)
  let A := incoming z q
  let B := reflected z q
  have htail : 1 ≤ q.1.re := by
    change 1 ≤ (throughRows z bs).2.re
    exact (rows_dominance hlead (fun d hd => hgap.trans (bounded d (List.mem_cons_of_mem _ hd)))).1
  have hg := rows_growth hlead hr.le hrs hgap bounded
  have hstart : r ^ (b :: bs).length * (1 - s * z.re) ≤ q.2.re := by
    have hq : 0 ≤ s * q.1.re := mul_nonneg hs (zero_le_one.trans htail)
    change r ^ (b :: bs).length * (1 - s * z.re) ≤ q.2.re - s * q.1.re at hg
    linarith
  have he : q.2 = A + B := congrArg Prod.snd (mode_decomposition hz q)
  have hb : ‖B‖ ≤ ‖A‖ := by
    have hf := rows_flux_balance hz (b :: bs)
    change Complex.normSq A = 1 + Complex.normSq B at hf
    simp only [Complex.normSq_eq_norm_sq] at hf
    by_contra! h
    have hg := mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg ((norm_nonneg A).trans_lt h)
      (norm_nonneg A))
    nlinarith only [hf, hg]
  have hA : r ^ (b :: bs).length * (1 - s * z.re) ≤ 2*‖A‖ := calc
    _ ≤ q.2.re := hstart
    _ ≤ ‖q.2‖ := Complex.re_le_norm _
    _ ≤ ‖A‖ + ‖B‖ := by rw [he]; exact norm_add_le _ _
    _ ≤ _ := by linarith
  have hpos : 0 < r ^ (b :: bs).length * (1 - s * z.re) / 2 := by positivity
  have hsq : (r ^ (b :: bs).length * (1 - s * z.re) / 2) ^ 2 ≤ ‖A‖^2 := by
    apply pow_le_pow_left₀ hpos.le
    linarith
  change (Complex.normSq A)⁻¹ ≤ _
  rw [Complex.normSq_eq_norm_sq]
  calc
    _ ≤ ((r ^ (b :: bs).length * (1 - s * z.re) / 2) ^ 2)⁻¹ := inv_anti₀ (by positivity) hsq
    _ = _ := by
      rw [Nat.mul_comm 2 (b :: bs).length, pow_mul]
      simp only [inv_pow]
      field_simp [ne_of_gt hr, ne_of_gt hinc]
      ring

end

end Tunneling
