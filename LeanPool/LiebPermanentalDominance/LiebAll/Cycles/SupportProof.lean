/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.SupportTest
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Comparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Field

/-! # Soundness of the support tests for cap 15/4 -/

public section

namespace LiebAll.Cycles.Bands

open Equiv Finset Lieb

variable {l n m k : ℕ}

theorem units_pos : 0 < units := by decide +kernel

/-- A bound for the matching factor using the upper order in the band. -/
@[expose] noncomputable def matchCap (m k : ℕ) : ℝ :=
  (m/2).descFactorial k / (((m/2 : ℕ) : ℝ)^k)

theorem multiplier_ge (hm : 2 ≤ m) {R : ℝ} (hR : R ≤ matchCap m k) :
    (8 / (15/4:ℝ)^2)^k * (units * R) ≤ multiplier m k := by
  have hj : 0 < m/2 := by omega
  have h0 : 0 < 225^k * (m/2)^k := by positivity
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg units))
    (by positivity)).trans
  apply le_trans _ (ceilDiv_ge _ _ h0)
  simp only [matchCap, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [show 8 / (15/4:ℝ)^2 = 128/225 by norm_num, div_pow]
  exact le_of_eq (by ring)

theorem mass_impossible (r : Perm (Fin l) → ℝ) (hk : l < 2 * k) :
    mass l k r = 0 := by
  have : IsEmpty (Class (Fin l) k) := by
    constructor
    rintro ⟨π,_,hc⟩
    have h := twice_card_cycleType_le π
    rw [hc, Fintype.card_fin] at h
    exact hk.not_ge h
  rw [mass, sum_of_isEmpty, zero_div]

/-- A decimal support target as a real number. -/
@[expose] noncomputable def Targets.cap (t : Targets) (l : ℕ) : ℝ :=
  (t.cost l).1 / (10:ℝ)^(t.cost l).2

theorem term_sound (t : Targets) (p : Nat.Partition n)
    (hl : l ≤ n) (hl' : 21 ≤ l) (hm : 2 ≤ m)
    {R : ℝ} (hR : 0 ≤ R) (hcap : R ≤ matchCap m k)
    (he : Tableau.supportMass p hl ≤ t.cap l) :
    units * charCoeff p hl k (15/4) R ≤ term t m k l := by
  by_cases hk : 2*k ≤ l
  · rw [term, ite_eq_left ⟨hl',hk⟩, fastWeight_eq]
    apply le_trans _ (Nat.cast_le.mpr (rootUp_le_rootBound _ _))
    let e := t.cost l
    apply charCoeff_le_roundedTerm p hl hk (by norm_num) hR (Nat.cast_nonneg units) he
      (u := e.1 * 225^l) (v := 10^e.2 * 128^l * l.factorial)
      (multiplier_ge hm hcap) (by have := Nat.factorial_pos l; positivity)
    rw [show (15/4:ℝ)^2 / 8 = 225/128 by norm_num, div_pow]
    simp only [Targets.cap, e, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact le_of_eq (by ring)
  · rw [charCoeff, mass_impossible _ (lt_of_not_ge hk), mul_zero, mul_zero]
    exact Nat.cast_nonneg _

theorem partialCost_eq (t : Targets) (m k z : ℕ) :
    partialCost t m k z = ∑ l ∈ range (z+1), term t m k l := by
  induction z with
  | zero => simp [partialCost,term]
  | succ z ih => rw [partialCost, ih, sum_range_succ (n := z+1)]

/-- Sum over the first twenty support sizes before charging the longer
supports to the energy bounds. -/
@[expose] noncomputable def shortCoeff (p : Nat.Partition n) (R : ℝ) (k : ℕ) : ℝ :=
  ∑ l ∈ Icc 2 n with l ≤ 20, if hl : l ≤ n then charCoeff p hl k (15/4) R else 0

theorem accepts_sound (d : Band) (t : Targets) (p : Nat.Partition n)
    (hn : n ≤ d.top) (hd : 2 ≤ d.top) (R : ℕ → ℝ) {i : ℕ}
    (hR : 0 ≤ R (i + 1)) (hcap : R (i + 1) ≤ matchCap d.top (i + 1))
    (he : ∀ l, 21 ≤ l → ∀ hl : l ≤ n, Tableau.supportMass p hl ≤ t.cap l)
    (hs : units * shortCoeff p (R (i+1)) (i+1) ≤ t.head (i+1))
    (h : accepts d t i = true) :
    seriesCoeff p (15/4) R (i+1) ≤ (d.coeffs[i]?.getD 0 : ℕ) / (units : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr units_pos : (0:ℝ) < units), mul_comm]
  apply le_trans _ (Nat.cast_le.mpr (of_decide_eq_true h))
  rw [Nat.cast_add, seriesCoeff, ← sum_filter_add_sum_filter_not _ (fun l : ℕ => l ≤ 20),
    mul_add]
  apply add_le_add hs
  rw [mul_sum, partialCost_eq, Nat.cast_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (s := (Icc 2 n).filter (fun l => ¬l ≤ 20)) (t := range (d.top+1))
    (fun l hl => mem_range.mpr (Nat.lt_succ_of_le ((mem_Icc.mp (mem_filter.mp hl).1).2.trans hn)))
    (fun _ _ _ => Nat.cast_nonneg _))
  apply sum_le_sum
  intro l hl
  have hl₁ := (mem_Icc.mp (mem_filter.mp hl).1).2
  have hl₂ : 21 ≤ l := lt_of_not_ge (mem_filter.mp hl).2
  rw [dite_eq_left hl₁]
  exact term_sound t p hl₁ hl₂ hd hR hcap (he l hl₂ hl₁)

theorem matchCap_nonneg (m k : ℕ) : 0 ≤ matchCap m k :=
  div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)

/-- The matching factor may be evaluated at the larger order. -/
theorem matchCap_mono (hn : 2 ≤ n) (hm : n ≤ m) (hk : k ≤ n / 2) :
    matchCap n k ≤ matchCap m k := by
  have hn' : 0 < n/2 := by omega
  have hm' : 0 < m/2 := by omega
  have hn'' : (0:ℝ) < (↑(n/2 : ℕ) : ℝ) := Nat.cast_pos.mpr hn'
  have hm'' : (0:ℝ) < (↑(m/2 : ℕ) : ℝ) := Nat.cast_pos.mpr hm'
  induction k with
  | zero => simp only [matchCap, Nat.descFactorial_zero, Nat.cast_one, pow_zero, le_refl]
  | succ k ih =>
    have hkn := Nat.le_of_succ_le hk
    have hnm : n/2 ≤ m/2 := Nat.div_le_div_right hm
    have step (z : ℕ) (hz : k ≤ z/2) : matchCap z (k+1) =
        (((↑(z/2 : ℕ) : ℝ) - k) / (↑(z/2 : ℕ) : ℝ)) * matchCap z k := by
      rw [matchCap, matchCap, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hz, pow_succ]
      ring
    rw [step n hkn, step m (hkn.trans hnm)]
    apply mul_le_mul _ (ih hkn) (matchCap_nonneg n k)
      (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (hkn.trans hnm))) hm''.le)
    rw [div_le_div_iff₀ hn'' hm'']
    linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hnm)
      (Nat.cast_nonneg k : (0:ℝ) ≤ k)]

end LiebAll.Cycles.Bands
