/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! Logarithmic rates and summation over dyadic radii for the rare-contact estimate. -/

public section

open Filter
open scoped ENNReal Topology

namespace FPPLattice

/-- Decay rate given by the scale divided by a power of its logarithm. -/
@[expose] noncomputable def powRareRate (b x : ℝ) : ℝ := x / (Real.log x) ^ b

theorem powRareRate_nonneg (b : ℝ) {x : ℝ} (hx : 1 < x) : 0 ≤ powRareRate b x :=
  div_nonneg (by linarith) (Real.rpow_nonneg (Real.log_pos hx).le _)

theorem powRareRate_le_mul {b x y M : ℝ} (hb : 0 ≤ b) (hx : 1 < x)
    (hxy : x ≤ y) (hy : y ≤ M * x) : powRareRate b y ≤ M * powRareRate b x := by
  have hp := Real.log_pos hx
  have hlog := Real.log_le_log (by linarith : 0 < x) hxy
  unfold powRareRate
  rw [← mul_div_assoc]
  exact (div_le_div_of_nonneg_left (by linarith : 0 ≤ y) (Real.rpow_pos_of_pos hp _)
    (Real.rpow_le_rpow hp.le hlog hb)).trans
    (div_le_div_of_nonneg_right hy (Real.rpow_nonneg hp.le _))

theorem powRareRate_mono {b x y : ℝ} (hb : 0 < b) (hx : 1 < x) (hb' : b ≤ Real.log x)
    (hxy : x ≤ y) : powRareRate b x ≤ powRareRate b y := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := hx0.trans_le hxy
  have hp := Real.log_pos hx
  have hq := Real.log_pos (hx.trans_le hxy)
  have hlogs := Real.log_le_log hx0 hxy
  have hr : 1 ≤ Real.log y / Real.log x := (one_le_div hp).mpr hlogs
  have hlog := Real.log_le_sub_one_of_pos (div_pos hq hp)
  have hmul := mul_le_mul_of_nonneg_right hlog hb.le
  have hfactor := mul_le_mul_of_nonneg_right hb' (sub_nonneg.mpr hr)
  have he : b * Real.log (Real.log y / Real.log x) ≤ Real.log y - Real.log x := by
    calc
      _ ≤ b * (Real.log y / Real.log x - 1) := by simpa only [mul_comm] using hmul
      _ ≤ Real.log x * (Real.log y / Real.log x - 1) := hfactor
      _ = _ := by field_simp
  have hratio : (Real.log y / Real.log x) ^ b ≤ y / x := by
    rw [Real.rpow_def_of_pos (div_pos hq hp), mul_comm]
    rw [← Real.log_div hy0.ne' hx0.ne'] at he
    exact (Real.exp_le_exp.mpr he).trans_eq (Real.exp_log (div_pos hy0 hx0))
  rw [Real.div_rpow hq.le hp.le] at hratio
  unfold powRareRate
  apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos hq _)).mpr
  simpa only [mul_comm] using
    (div_le_div_iff₀ (Real.rpow_pos_of_pos hp _) hx0).mp hratio

theorem powRare_eventually_sqrt_le_rate (b : ℝ) :
    ∀ᶠ x : ℝ in atTop, x ^ (1 / 2 : ℝ) ≤ powRareRate b x := by
  have h := (isLittleO_log_rpow_rpow_atTop b
    (show (0 : ℝ) < 1 / 2 by norm_num)).bound one_pos
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with x he hx
  have hx0 : 0 ≤ x := by linarith
  have hp := Real.log_pos hx
  have he' : Real.log x ^ b ≤ x ^ (1 / 2 : ℝ) := by
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hp.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0 _), one_mul] using he
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hp _)).mpr
  calc
    _ ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left he' (by positivity)
    _ = x := by rw [← Real.rpow_add (show 0 < x by linarith)]; norm_num

theorem powRare_eventually_poly_le_exp (b d p : ℝ) (hd : 0 < d) :
    ∀ᶠ x : ℝ in atTop, x ^ p ≤ Real.exp (d * powRareRate b x) := by
  have ht := (tendsto_exp_mul_div_rpow_atTop (2 * p) d hd).comp
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num))
  filter_upwards [ht.eventually_ge_atTop 1, powRare_eventually_sqrt_le_rate b,
    eventually_gt_atTop (0 : ℝ)] with x he hs hx
  change 1 ≤ Real.exp (d * x ^ (1 / 2 : ℝ)) / (x ^ (1 / 2 : ℝ)) ^ (2 * p) at he
  rw [← Real.rpow_mul hx.le, show (1 / 2 : ℝ) * (2 * p) = p by ring,
    le_div_iff₀ (Real.rpow_pos_of_pos hx p), one_mul] at he
  exact he.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs hd.le))

theorem powRare_exists_dyadic {x : ℝ} (hx : 1 ≤ x) :
    ∃ j : ℕ, x ≤ ((2 ^ j : ℕ) : ℝ) ∧ ((2 ^ j : ℕ) : ℝ) ≤ 2 * x := by
  obtain ⟨i, hi⟩ := exists_nat_ge x
  have hex : ∃ j : ℕ, x ≤ ((2 ^ j : ℕ) : ℝ) :=
    ⟨i, hi.trans (by exact_mod_cast i.lt_two_pow_self.le)⟩
  let j := Nat.find hex
  refine ⟨j, Nat.find_spec hex, ?_⟩
  by_cases hj : j = 0
  · simpa only [hj, pow_zero, Nat.cast_one] using (show (1 : ℝ) ≤ 2 * x by linarith)
  · have hj' : j - 1 + 1 = j := by omega
    have hh := lt_of_not_ge (Nat.find_min hex (show j - 1 < j by omega))
    calc
      _ = ((2 ^ (j - 1) : ℕ) : ℝ) * 2 := by rw [← Nat.cast_ofNat (R := ℝ) (n := 2),
        ← Nat.cast_mul, ← pow_succ, hj']
      _ ≤ _ := by linarith

theorem powRare_eventually_delta (a δ₀ : ℝ) (ha : 0 < a) (hδ₀ : 0 < δ₀) :
    ∀ᶠ x : ℝ in atTop, x ^ (-1 / 10 : ℝ) ≤ Real.log x ^ (-a / 10) ∧
      Real.log x ^ (-a / 10) ≤ δ₀ := by
  have ht := (tendsto_rpow_neg_atTop (show 0 < a / 10 by positivity)).comp Real.tendsto_log_atTop
  have hs := (isLittleO_log_rpow_rpow_atTop (a / 10)
    (show (0 : ℝ) < 1 / 10 by norm_num)).bound one_pos
  filter_upwards [ht.eventually_lt_const hδ₀, hs, eventually_gt_atTop (1 : ℝ)] with x hsmall hs hx
  have hx0 : 0 < x := by linarith
  have hp := Real.log_pos hx
  have he : Real.log x ^ (a / 10) ≤ x ^ (1 / 10 : ℝ) := by
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hp.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul] using hs
  rw [show -a / 10 = -(a / 10) by ring, show (-1 / 10 : ℝ) = -(1 / 10) by ring]
  exact ⟨by
    rw [Real.rpow_neg hx0.le, Real.rpow_neg hp.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hp _) he, hsmall.le⟩

theorem powRare_delta_four {x a : ℝ} (hx : 1 < x) :
    (Real.log x ^ (-a / 10)) ^ (4 : ℕ) * x = powRareRate (4 * a / 10) x := by
  have hp := Real.log_pos hx
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
  norm_num only [Nat.cast_ofNat]
  rw [show -a / 10 * 4 = -(4 * a / 10) by ring, Real.rpow_neg hp.le,
    mul_comm, powRareRate]
  rfl

theorem powRare_dyadic_sum {b d D : ℝ} (hb : 0 < b) (hd : 0 < d) (hD : 0 < D) :
    ∃ B R : ℝ, 0 < B ∧ ∀ (l : ℝ), R ≤ l → 2 ≤ l → ∀ J : ℕ,
      l ≤ ((2 ^ J : ℕ) : ℝ) →
      (∑' n : ℕ, ENNReal.ofReal (D * Real.exp
        (-(d * powRareRate b ((2 ^ (J + n) : ℕ) : ℝ))))) ≤
        ENNReal.ofReal (B * Real.exp (-(d / 2 * powRareRate b l))) := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((powRare_eventually_sqrt_le_rate b).and (Real.tendsto_log_atTop.eventually_ge_atTop b))
  let f (n : ℕ) := Real.exp (-(d / 8 * (n : ℝ)))
  have hf : Summable f := by
    simpa only [f, mul_neg, mul_comm] using
      (Real.summable_exp_nat_mul_iff.mpr (show -(d / 8) < 0 by linarith))
  have hfpos : 0 < ∑' n, f n :=
    hf.tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  refine ⟨D * ∑' n, f n, R, mul_pos hD hfpos, ?_⟩
  intro l hl hl2 J hJ
  let G := D * Real.exp (-(d / 2 * powRareRate b l))
  rw [show D * (∑' n, f n) * Real.exp (-(d / 2 * powRareRate b l)) =
    G * ∑' n, f n by dsimp [G]; ring, ← tsum_mul_left,
    ENNReal.ofReal_tsum_of_nonneg (fun n => by dsimp [G, f]; positivity) (hf.mul_left G)]
  apply tsum_le_tsum
  intro n
  let r : ℝ := ((2 ^ (J + n) : ℕ) : ℝ)
  have hlr : l ≤ r := hJ.trans (by
    dsimp [r]
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.le_add_right J n)))
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity
  have hs : (n : ℝ) / 4 ≤ r ^ (1 / 2 : ℝ) := by
    have hh := one_add_mul_le_pow (a := (1 / 4 : ℝ)) (by norm_num) n
    have hp : (1 + 1 / 4 : ℝ) ^ n ≤ r ^ (1 / 2 : ℝ) := by
      have hpow : ((1 + 1 / 4 : ℝ) ^ n) ^ 2 ≤ r := by
        rw [← pow_mul, Nat.mul_comm, pow_mul]
        have hrn : (2 : ℝ) ^ n ≤ r := by
          dsimp [r]
          rw [Nat.cast_pow, Nat.cast_ofNat]
          exact pow_le_pow_right₀ (by norm_num) (Nat.le_add_left n J)
        exact (pow_le_pow_left₀ (by positivity) (by norm_num : (1 + 1 / 4 : ℝ) ^ 2 ≤ 2) n).trans hrn
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (show 0 ≤ (1 + 1 / 4 : ℝ) ^ n by positivity)]
      exact Real.sqrt_le_sqrt hpow
    linarith only [hh, hp]
  have h₁ := powRareRate_mono hb (by linarith : 1 < l) (hR l hl).2 hlr
  have h₂ := hs.trans (hR r (hl.trans hlr)).1
  apply ENNReal.ofReal_le_ofReal
  dsimp [G, f]
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hD.le
  nlinarith only [mul_le_mul_of_nonneg_left h₁ hd.le, mul_le_mul_of_nonneg_left h₂ hd.le]

end FPPLattice
