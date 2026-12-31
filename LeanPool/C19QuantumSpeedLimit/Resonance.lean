/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanQuantumSpeedLimitDerivation. -/
module

public import LeanPool.C19QuantumSpeedLimit.Fidelity
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Exact discrete resonance and imbalance for two modes -/

@[expose] public section

namespace C19SpeedLimit

open Complex
noncomputable section

/-- Two modal probabilities with the first weight specified by `p`. -/
def pairWeight (p : ℝ) : Fin 2 → ℝ := ![p, 1-p]

theorem pairWeight_sum (p : ℝ) : ∑ j, pairWeight p j = 1 := by
  simp [pairWeight, Fin.sum_univ_two]

private theorem normSq_phasor (x : ℝ) : normSq (Complex.exp ((x : ℂ)*I)) = 1 := by
  rw [normSq_eq_norm_sq, Complex.norm_exp]
  simp [Complex.mul_re]

private theorem pair_overlap_factor (p A B t : ℝ) :
    overlap (pairWeight p) (twoRates A B) t =
      Complex.exp (((t*A : ℝ) : ℂ)*I) *
        ((p : ℂ) + ((1-p : ℝ) : ℂ) * Complex.exp (((t*(B-A) : ℝ) : ℂ)*I)) := by
  have he : Complex.exp (((t*B : ℝ) : ℂ)*I) =
      Complex.exp (((t*A : ℝ) : ℂ)*I) * Complex.exp (((t*(B-A) : ℝ) : ℂ)*I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [overlap, Fin.sum_univ_two, pairWeight, twoRates, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [he]
  ring

/-- Exact survival probability for a weighted pair. This also records how
amplitude imbalance and failure to hit a half-turn limit cancellation. -/
theorem pair_overlap_sq (p A B t : ℝ) :
    normSq (overlap (pairWeight p) (twoRates A B) t) =
      (2*p-1)^2 + 2*p*(1-p)*(1+Real.cos (t*(B-A))) := by
  rw [pair_overlap_factor, normSq_mul, normSq_phasor, one_mul]
  let θ := t*(B-A)
  let z := Complex.exp ((θ : ℂ)*I)
  change normSq ((p : ℂ) + ((1-p : ℝ) : ℂ) * z) = _
  have hz := normSq_phasor θ
  change normSq z = 1 at hz
  have hre : z.re = Real.cos θ := Complex.exp_ofReal_mul_I_re θ
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, zero_add,
    add_zero] at hz ⊢
  rw [← show z.re = Real.cos (t*(B-A)) from hre]
  linear_combination (1-p)^2 * hz

theorem pair_overlap_imbalance {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (A B t : ℝ) :
    |2*p-1| ≤ ‖overlap (pairWeight p) (twoRates A B) t‖ := by
  have he := pair_overlap_sq p A B t
  rw [normSq_eq_norm_sq] at he
  have hc := Real.neg_one_le_cos (t*(B-A))
  have hle : (2*p-1)^2 ≤ ‖overlap (pairWeight p) (twoRates A B) t‖^2 := by
    rw [he]
    exact le_add_of_nonneg_right (mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hp) (sub_nonneg.mpr hp1)) (by linarith))
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
  simpa [sq_abs] using hle

private theorem rotation_neg_one_iff (θ : ℝ) :
    Complex.exp ((θ : ℂ)*I) = -1 ↔ ∃ m : ℤ, θ = (2 * m + 1) * Real.pi := by
  rw [← Complex.exp_pi_mul_I, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨m,hm⟩
    have he := congrArg Complex.im hm
    simp [Complex.mul_im, Complex.mul_re] at he
    exact ⟨m, by nlinarith⟩
  · rintro ⟨m,hm⟩
    refine ⟨m, ?_⟩
    rw [hm]
    push_cast
    ring

/-- At a fixed timestep, exact orthogonality of a two-mode readout requires
equal weights and an odd half-turn on an integer tick. -/
theorem fixed_tick_pair_zero_iff {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (h A B : ℝ) (n : ℕ) :
    overlap (pairWeight p) (fun j => tickAngle h (twoRates A B j)) n = 0 ↔
      p = 1/2 ∧ ∃ m : ℤ, (n : ℝ) * (tickAngle h B - tickAngle h A) =
        (2 * m + 1) * Real.pi := by
  have hω : (fun j => tickAngle h (twoRates A B j)) =
      twoRates (tickAngle h A) (tickAngle h B) := by
    funext j
    fin_cases j <;> rfl
  rw [hω]
  have hpEq : pairWeight (1/2) = equalWeight := by
    funext j
    fin_cases j <;> norm_num [pairWeight, equalWeight]
  constructor
  · intro hz
    have h := pair_overlap_imbalance hp hp1 (tickAngle h A) (tickAngle h B) n
    rw [hz, norm_zero] at h
    have hp' : p = 1/2 := by linarith [(abs_nonpos_iff.mp h)]
    rw [hp', hpEq, twoMode_overlap_zero_iff, rotation_neg_one_iff] at hz
    exact ⟨hp',hz⟩
  · rintro ⟨rfl, hm⟩
    rwa [hpEq, twoMode_overlap_zero_iff, rotation_neg_one_iff]

/-- If the phase-gap/π ratio is a reduced positive fraction, the eligible
ticks are multiples of its denominator with an odd multiple of the numerator.
In particular an even numerator never gives perfect cancellation. -/
theorem reduced_fraction_ticks {a b : ℕ} (hb : 0 < b) (hc : a.Coprime b)
    {δ : ℝ} (hδ : δ = ((a : ℝ) / b) * Real.pi) (n : ℕ) :
    (∃ m : ℤ, (n : ℝ) * δ = (2 * m + 1) * Real.pi) ↔ ∃ q : ℕ,
      n = b * q ∧ Odd (q * a) := by
  have hbr : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  constructor
  · rintro ⟨m,hm⟩
    have hcross : (n : ℝ)*a = b*(2*(m : ℝ)+1) := by
      rw [hδ] at hm
      have h := (mul_right_cancel₀ Real.pi_ne_zero (show ((n : ℝ)*((a : ℝ)/b))*Real.pi =
        (2*(m : ℝ)+1)*Real.pi by linarith only [hm])).trans rfl
      field_simp at h
      linarith
    have hm0 : 0 ≤ m := by
      have hm' : 0 ≤ (2*(m : ℝ)+1) := by
        apply nonneg_of_mul_nonneg_right (a := (b : ℝ)) _ (by positivity)
        rw [← hcross]
        positivity
      have hi : (0 : ℤ) ≤ 2*m+1 := by exact_mod_cast hm'
      omega
    have hk : n*a = b*(2*m.toNat+1) := by
      have ht := Int.toNat_of_nonneg hm0
      exact_mod_cast (show (n : ℝ)*a = b*(2*(m.toNat : ℝ)+1) by
        rw [show (m.toNat : ℝ) = (m : ℝ) by exact_mod_cast ht]; exact hcross)
    obtain ⟨q,hq⟩ := hc.symm.dvd_of_dvd_mul_right (show b ∣ n*a from ⟨_,hk⟩)
    refine ⟨q,hq, m.toNat, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left hb
    simpa [hq, mul_assoc, two_mul] using hk
  · rintro ⟨q,rfl,m,hm⟩
    refine ⟨m, ?_⟩
    rw [hδ]
    have hq : (q : ℝ)*a = 2*(m : ℝ)+1 := by exact_mod_cast (by simpa [two_mul] using hm)
    push_cast
    calc
      (b : ℝ)*q*(a/b*Real.pi) = ((q : ℝ)*a)*Real.pi := by field_simp
      _ = _ := by rw [hq]

/-- At a reduced gap, an odd numerator gives the first perfect cancellation
exactly at the denominator. -/
theorem odd_numerator_first_tick {a b : ℕ} (hb : 0 < b) (hc : a.Coprime b)
    (ha : Odd a) {δ : ℝ} (hδ : δ = ((a : ℝ) / b) * Real.pi) :
    (∃ m : ℤ, (b : ℝ) * δ = (2 * m + 1) * Real.pi) ∧
      ∀ n : ℕ, n < b → ¬ ∃ m : ℤ, (n : ℝ) * δ = (2 * m + 1) * Real.pi := by
  refine ⟨(reduced_fraction_ticks hb hc hδ b).mpr ⟨1, by simp, by simpa⟩, ?_⟩
  intro n hn hz
  obtain ⟨q,hq,hodd⟩ := (reduced_fraction_ticks hb hc hδ n).mp hz
  have hq0 : 0 < q := by
    by_contra! h
    have hzero : q = 0 := by omega
    simp [hzero] at hodd
  have hle : b ≤ n := by rw [hq]; exact Nat.le_mul_of_pos_right _ hq0
  omega

end

end C19SpeedLimit
