/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Shift.Product

/-! # A shift with a retained principal permanent -/

public section
namespace Lieb.Shift
open Real Finset Matrix MeasureTheory Lieb.Frame
open scoped ComplexOrder

variable {n : ℕ} {V : Mat n} {w : Fin n → ℂ}

theorem product_thin (hd : ∀ i, (V * Vᴴ) i i = 1)
    (p : ∀ i, Witness (‖(V *ᵥ w) i‖ ^ 2)) :
    exp (-Phase.energy w) * ((∏ i, (p i).G 1) *
      (thin (V * Vᴴ) (fun i => (p i).prob)).permanent.re) ≤
      (thin (V * Vᴴ) (fun i => (p i).t)).permanent.re := by
  let t := fun i => (p i).t
  have ht : ∀ i, 0 ≤ t i := fun i => (p i).ht
  have hu : ∀ i, t i ≤ 1 := fun i => (p i).hu
  obtain ⟨hi,he⟩ := integral_thin V ht hu
  have hp (z) : 0 ≤ integrand V t z := prod_nonneg fun i _ =>
    add_nonneg (sub_nonneg.mpr (hu i)) (mul_nonneg (ht i) (sq_nonneg _))
  obtain ⟨ha,ea⟩ := average_integral w (continuous_integrand V t) hp hi
  obtain ⟨hg,eg⟩ := total_integral p
  have herr := integrable_finsetSum univ (fun i _ => error_int p i)
  have hsum : Integrable (fun z => total V p z + ∑ i, error V p i z)
      (stdComplexGaussian (Fin n)) := hg.add herr
  have h := integral_mono ((hsum.const_mul (exp (-Phase.energy w))).const_mul (2*π))
    ha (phase_bound p)
  rw [integral_const_mul, integral_const_mul, integral_add hg herr, ea, he, eg,
    integral_finsetSum _ fun i _ => error_int p i] at h
  refine le_trans ?_ (le_of_mul_le_mul_left h two_pi_pos)
  exact mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (sum_nonneg fun i _ => error_nonneg p hd i)) (exp_pos _).le

theorem product_lower (hd : ∀ i, (V * Vᴴ) i i = 1)
    (p : ∀ i, Witness (‖(V *ᵥ w) i‖ ^ 2)) :
    exp (-Phase.energy w) * ((∏ i, (p i).G 1) *
      (thin (V * Vᴴ) (fun i => (p i).prob)).permanent.re) ≤ (V * Vᴴ).permanent.re :=
  (product_thin hd p).trans (thin_le (posSemidef_self_mul_conjTranspose V) hd
    (fun i => (p i).ht) (fun i => (p i).hu))

theorem deterministic (hd : ∀ i, (V * Vᴴ) i i = 1)
    (p : ∀ i, Witness (‖(V *ᵥ w) i‖ ^ 2)) {q : Fin n → ℝ}
    (hq : ∀ i, 0 ≤ q i) (hu : ∀ i, q i ≤ (p i).prob)
    (f : Fin n → ℝ) (hf : ∀ i, exp (f i) ≤ (p i).G 1) :
    - Phase.energy w + (∑ i, f i) + log (thin (V * Vᴴ) q).permanent.re ≤
      log (V * Vᴴ).permanent.re := by
  have ha := posSemidef_self_mul_conjTranspose V
  have h₁ := one_pos.trans_le (one_le_permanent_of_corr ha hd)
  have h₂ := one_pos.trans_le (one_le_permanent_of_corr
    (thin_psd V (q := q) fun i => (hu i).trans (p i).prob_mem.2) (thin_diag hd hq))
  rw [le_log_iff_exp_le h₁, exp_add, exp_log h₂, exp_add, exp_sum, mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul
    (Finset.prod_le_prod₀ (fun i _ => (exp_pos _).le) (fun i _ => hf i))
    (thin_mono ha hd hq hu fun i => (p i).prob_mem.2)
    h₂.le (prod_nonneg fun i _ => ((p i).pos zero_le_one).le)) (exp_pos _).le)
    (product_lower hd p)

end Lieb.Shift
