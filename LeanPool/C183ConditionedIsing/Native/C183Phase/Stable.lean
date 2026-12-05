/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Phase.Compare

/-! Stable actual logarithmic odds only on a verified bounded empty-log
window. An absolute mass error does not by itself control a log ratio. -/

@[expose] public section

namespace C183Phase
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset C183X C183Dipole C183Cold C183Walls C183Skeleton in
open C183Color C183Compat C183Mixed in
theorem log_abs_from_positive_denominator {z : ℝ} (low : (1 / 2 : ℝ) ≤ z) :
    |Real.log z|≤2*|z-1| := by
  have zp : 0<z := by linarith
  have up := Real.log_le_sub_one_of_pos zp
  have up' : Real.log z≤2*|z-1| := by
    linarith only [up,le_abs_self (z-1),abs_nonneg (z-1)]
  have inv := Real.log_le_sub_one_of_pos (inv_pos.mpr zp)
  rw [Real.log_inv] at inv
  have v : z⁻¹-1=(1-z)/z := by field_simp
  have small : (1-z)/z≤2*|z-1| := by
    apply (div_le_iff₀ zp).mpr
    calc
      _≤|z-1| := by linarith only [neg_abs_le (z-1)]
      _≤(2*z)*|z-1| := le_mul_of_one_le_left (abs_nonneg _) (by linarith)
      _=_ := by ring
  rw [v] at inv
  exact abs_le.mpr ⟨by linarith only [inv,small],up'⟩

open Classical Finset C183X C183Dipole C183Cold C183Walls C183Skeleton in
open C183Color C183Compat C183Mixed in
theorem true_empty_share_window_bound {β J t A : ℝ} (t0 : 0 ≤ t)
    (a : Mark L) {R : ℕ} (r : R ≤ L) (b : Bool)
    (window : |actualEmptyLogOdds β J t a r| ≤ A) :
    nativeEmptyTotal β J t a r≤
      (1+Real.exp A)*emptyMass β J t a r b := by
  let P := emptyMass β J t a r true
  let M := emptyMass β J t a r false
  have p : 0<P := positive_actual_empties t0 a r true
  have m : 0<M := positive_actual_empties t0 a r false
  rw [actual_empty_log_odds_is_two_log_masses] at window
  change |Real.log P-Real.log M|≤A at window
  obtain ⟨lo,hi⟩ := abs_le.mp window
  cases b
  · change P+M≤(1+Real.exp A)*M
    have exp := Real.exp_le_exp.mpr hi
    rw [Real.exp_sub,Real.exp_log p,Real.exp_log m] at exp
    have h := (div_le_iff₀ m).mp exp
    linarith only [h]
  · change P+M≤(1+Real.exp A)*P
    have h : Real.log M-Real.log P≤A := by linarith only [lo]
    have exp := Real.exp_le_exp.mpr h
    rw [Real.exp_sub,Real.exp_log m,Real.exp_log p] at exp
    have hh := (div_le_iff₀ p).mp exp
    linarith only [hh]

open Classical Finset C183X C183Dipole C183Cold C183Walls C183Skeleton in
open C183Color C183Compat C183Mixed in
theorem normalized_native_strict_mass_positive (β J t : ℝ) (a : Mark L) (b : Bool) :
    0<strictMass β J t a b := by
  rw [strict_normalization]
  exact div_pos (strict_positive β J t a b) (Real.exp_pos _)

open Classical Finset C183X C183Dipole C183Cold C183Walls C183Skeleton in
open C183Color C183Compat C183Mixed in
theorem native_strict_log_odds_stable_on_actual_empty_window {β J t A δ : ℝ}
    (t0 : 0 ≤ t) (δ0 : 0 ≤ δ) (a : Mark L) {R : ℕ} (r : R ≤ L)
    (window : |actualEmptyLogOdds β J t a r| ≤ A)
    (small : δ * (1 + Real.exp A) ≤ 1 / 2)
    (mass : ∀ b, |strictMass β J t a b - emptyMass β J t a r b| ≤
      δ * nativeEmptyTotal β J t a r) :
    |actualOdds β J t a-actualEmptyLogOdds β J t a r|≤4*δ*(1+Real.exp A) := by
  have one (b : Bool) :
      |Real.log (strictMass β J t a b)-Real.log (emptyMass β J t a r b)|≤
        2*(δ*(1+Real.exp A)) := by
    let E := emptyMass β J t a r b
    let G := strictMass β J t a b
    have E0 : 0<E := positive_actual_empties t0 a r b
    have G0 : 0<G := normalized_native_strict_mass_positive β J t a b
    have raw : |G-E|≤(δ*(1+Real.exp A))*E := by
      apply (mass b).trans
      calc
        _≤δ*((1+Real.exp A)*E) :=
          mul_le_mul_of_nonneg_left (true_empty_share_window_bound t0 a r b window) δ0
        _=_ := by ring
    have e : G/E-1=(G-E)/E := by rw [sub_div,div_self E0.ne']
    have q : |G/E-1|≤δ*(1+Real.exp A) := by
      rw [e,abs_div,abs_of_pos E0]
      exact (div_le_iff₀ E0).mpr raw
    have z : (1/2:ℝ)≤G/E := by
      have lo := (abs_le.mp q).1
      linarith only [lo,small]
    change |Real.log G-Real.log E|≤_
    rw [←Real.log_div G0.ne' E0.ne']
    exact (log_abs_from_positive_denominator z).trans
      (mul_le_mul_of_nonneg_left q (by norm_num))
  rw [actual_odds_normalized,actual_empty_log_odds_is_two_log_masses]
  have e :
      (Real.log (strictMass β J t a true)-Real.log (strictMass β J t a false))-
        (Real.log (emptyMass β J t a r true)-Real.log (emptyMass β J t a r false))=
      (Real.log (strictMass β J t a true)-Real.log (emptyMass β J t a r true))-
        (Real.log (strictMass β J t a false)-Real.log (emptyMass β J t a r false)) := by ring
  rw [e]
  exact ((abs_sub _ _).trans (add_le_add (one true) (one false))).trans_eq (by ring)

end
end C183Phase
