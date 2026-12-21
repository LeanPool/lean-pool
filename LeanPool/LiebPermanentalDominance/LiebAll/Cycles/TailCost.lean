/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Scalar
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.SupportProof
import Mathlib.Tactic.FieldSimp

/-! # The cost of supports above 140 -/

public section

namespace LiebAll.Cycles.Bands

open Lieb Real Finset

variable {m n l k : ℕ}

private theorem normalize_eq (hm : 2 ≤ m) (hk : 2 * k ≤ l) :
    (matchCap m k * k.factorial * (15/4:ℝ)^(l-2*k))^2 *
        derangementCount l k / l.factorial =
      normalized (m/2) l k * ((7/50:ℝ)^k)^2 := by
  have hJ : 0 < m/2 := by omega
  have hl := Nat.factorial_pos l
  rw [normalized, matchCap]
  generalize m/2 = J at *
  conv in ((15/4:ℝ)^2)^l => rw [← Nat.sub_add_cancel hk]
  rw [pow_add, pow_mul]
  simp only [mul_pow, div_pow, ← pow_mul]
  field_simp
  ring

theorem charCoeff_sq_le_scalar (p : Nat.Partition n) (hl : l ≤ n) (hm : 2 ≤ m)
    {R C : ℝ} (hR : 0 ≤ R) (hcap : R ≤ matchCap m k)
    (hc : 0 ≤ C) (he : Tableau.supportMass p hl ≤ C) :
    (charCoeff p hl k (15/4) R)^2 ≤ C * scalar (m/2) l * ((7/50:ℝ)^k)^2 := by
  by_cases hk : 2*k ≤ l
  · have h := mass_sq_le l k (charNorm p hl)
    rw [energy_charNorm] at h
    rw [charCoeff, mul_pow]
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (normalized_le_scalar (by omega : 0 < m/2) l k) hc)
      (sq_nonneg _))
    rw [mul_assoc C, ← normalize_eq hm hk]
    rw [show ∀ a b c d : ℝ, a*(b*c/d) = b*(a*c/d) by intros; ring]
    apply mul_le_mul _ _ (sq_nonneg _) (sq_nonneg _)
    · apply pow_le_pow_left₀ (by positivity)
      gcongr
    · exact h.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  · rw [charCoeff, mass_impossible _ (by omega), mul_zero, zero_pow (by decide : 2 ≠ 0)]
    positivity

/-- The fixed-point scale used to estimate the tail of the cycle expansion. -/
@[expose] def tailScale : ℕ := 10^40

/-- The rounded upper bound for the contribution of one tail support size. -/
@[expose] def tailTerm (t : Targets) (m l : ℕ) : ℕ :=
  let e := t.cost l
  rootBound (tailScale^2 * e.1 * scalar (m/2) l) (10^e.2)

/-- The sum of the first j tail terms, starting at support size 141. -/
@[expose] def tailCost (t : Targets) (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => tailCost t m j + tailTerm t m (j+141)

/-- Checks the range and the final exponential bound for the medium-band tail. -/
@[expose] def tailCheck (t : Targets) (m : ℕ) : Bool :=
  decide (13*m < 250*2^30 ∧
    101 * upperExp tailScale (13*m) 250 * tailCost t m (m-140) ≤ 5 * tailScale^2)

theorem tailScale_pos : 0 < tailScale := by decide +kernel

theorem tailTerm_sound (t : Targets) (p : Nat.Partition n) (hl : l ≤ n)
    (hm : 2 ≤ m) {R : ℝ} (hR : 0 ≤ R) (hcap : R ≤ matchCap m k)
    (he : Tableau.supportMass p hl ≤ t.cap l) :
    charCoeff p hl k (15/4) R ≤ tailTerm t m l / (tailScale:ℝ) * (7/50:ℝ)^k := by
  have hs : (0:ℝ) < tailScale := Nat.cast_pos.mpr tailScale_pos
  apply le_of_sq_le_sq _ (by positivity)
  apply (charCoeff_sq_le_scalar p hl hm hR hcap (by unfold Targets.cap; positivity) he).trans
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [div_pow, le_div_iff₀ (by positivity)]
  apply le_trans _ (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (rootUp_le_rootBound _ _)) 2)
  apply le_trans _ (rootUp_sq_ge _ _ (by positivity))
  simp only [Targets.cap, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem tailCost_eq (t : Targets) (m j : ℕ) :
    tailCost t m j = ∑ l ∈ Icc 141 (j+140), tailTerm t m l := by
  induction j with
  | zero => simp [tailCost]
  | succ j ih =>
    rw [tailCost, ih, show j+1+140 = (j+140)+1 by omega,
      sum_Icc_succ_top (by omega : 141 ≤ j+140+1)]

theorem tailCheck_sound {t : Targets} (h : tailCheck t m = true) :
    tailCost t m (m-140) / (tailScale:ℝ) ≤ 5/101 * exp (-(13*m/250)) := by
  obtain ⟨hd,hb⟩ := of_decide_eq_true h
  have he := upperExp_ge tailScale_pos (by decide : 0 < 250) hd
  simp only [Nat.cast_mul, Nat.cast_ofNat] at he
  have hs : (0:ℝ) < tailScale := Nat.cast_pos.mpr tailScale_pos
  have hu : 101 * (tailScale * exp (13*m/250)) * tailCost t m (m-140) ≤ 5 * (tailScale:ℝ)^2 := by
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
      (by norm_num : (0:ℝ) ≤ 101)) (Nat.cast_nonneg _))
    exact_mod_cast hb
  rw [exp_neg]
  field_simp
  apply le_of_mul_le_mul_left _ hs
  linarith only [hu]

end LiebAll.Cycles.Bands
