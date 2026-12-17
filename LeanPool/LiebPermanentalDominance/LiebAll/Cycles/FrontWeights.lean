/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.FrontMass
import Mathlib.Tactic.FieldSimp

/-! # Weights through degree 110 for orders above 960 -/

public section

namespace LiebAll.Cycles.Mesh

open Lieb Bands Finset

/-- The common denominator for the rounded matching coefficients. -/
@[expose] def factorScale : ℕ := units * 10^14

theorem factorScale_pos : 0 < factorScale := by decide +kernel

/-- A rounded upper bound on the rescaled matching coefficient at support size m. -/
@[expose] def matchWeight (m k : ℕ) : ℕ :=
  if m = 0 then ceilDiv (factorScale * 128^k) (225^k)
  else ceilDiv (factorScale * 128^k * (m/2).descFactorial k) (225^k * (m/2)^k)

/-- The support-size contribution to one coefficient budget. -/
@[expose] def piece (z : Cell) (u : Targets) (k l : ℕ) : ℕ :=
  if initialSize z < l ∧ 2*k ≤ l then
    let e := target z u l
    rootBound (fastWeight l k * matchWeight z.hi k ^ 2 * (e.1 * 225^l))
      (10^e.2 * 128^l * l.factorial)
  else 0

/-- The cumulative support-size contributions through the last scanned index. -/
@[expose] def pieces (z : Cell) (u : Targets) (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | l+1 => pieces z u k l + piece z u k (l+1)

/-- The coefficient allowance combining the short prefix with support sizes through 220. -/
@[expose] def budget (z : Cell) (u : Targets) (k : ℕ) : ℕ :=
  10^14 * u.head k + pieces z u k 220

variable {n m k l : ℕ} {μ : Nat.Partition n} {t : Tier} {z : Cell} {u : Targets}

theorem matchWeight_ge (hn : 2 ≤ n) (hm : m ≠ 0 → n ≤ m) (hk : k ≤ n / 2) :
    (8 / (15/4:ℝ)^2)^k * (factorScale * matchCap n k) ≤ matchWeight m k := by
  have hn' : 0 < n/2 := by omega
  unfold matchWeight
  split
  · have h : matchCap n k ≤ 1 := by
      rw [matchCap, div_le_one (by positivity)]
      exact_mod_cast Nat.descFactorial_le_pow (n/2) k
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
      (Nat.cast_nonneg factorScale)) (by positivity)).trans
    apply le_trans _ (ceilDiv_ge _ _ (by positivity))
    rw [show 8 / (15/4:ℝ)^2 = 128/225 by norm_num, div_pow]
    push_cast
    exact le_of_eq (by ring)
  rename_i he
  have hm' := hm he
  have hj : 0 < m/2 := by omega
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (matchCap_mono hn hm' hk)
    (Nat.cast_nonneg factorScale)) (by positivity)).trans
  apply le_trans _ (ceilDiv_ge _ _ (by positivity))
  simp only [matchCap, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [show 8 / (15/4:ℝ)^2 = 128/225 by norm_num, div_pow]
  exact le_of_eq (by ring)

theorem FrontData.piece (h : FrontData μ t z u) (hl : l ≤ n) (hl' : initialSize z < l)
    (hk : k ≤ n / 2) (he : Tableau.supportMass μ hl ≤ energyCap z u l) :
    factorScale * charCoeff μ hl k (15/4) (matchCap n k) ≤ piece z u k l := by
  by_cases hkl : 2*k ≤ l
  · rw [Mesh.piece, ite_eq_left ⟨hl',hkl⟩, fastWeight_eq]
    apply le_trans _ (Nat.cast_le.mpr (rootUp_le_rootBound _ _))
    let e := target z u l
    apply charCoeff_le_roundedTerm μ hl hkl (by norm_num) (matchCap_nonneg ..)
      (Nat.cast_nonneg factorScale) he
      (u := e.1 * 225^l) (v := 10^e.2 * 128^l * l.factorial)
      (matchWeight_ge (by have := h.ht.hn; omega) h.hhi hk)
      (by have := Nat.factorial_pos l; positivity)
    rw [show (15/4:ℝ)^2 / 8 = 225/128 by norm_num, div_pow]
    simp only [energyCap, e, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact le_of_eq (by ring)
  rw [charCoeff, mass_impossible _ (lt_of_not_ge hkl), mul_zero, mul_zero]
  exact Nat.cast_nonneg _

theorem pieces_eq (z : Cell) (u : Targets) (k m : ℕ) :
    pieces z u k m = ∑ l ∈ range (m+1), piece z u k l := by
  induction m with
  | zero => simp [pieces,piece]
  | succ m ih => rw [pieces, ih, sum_range_succ (n := m+1)]

private theorem short_scale {x : ℝ} {m S T : ℕ} (h : (S : ℝ) * x ≤ m) :
    ((S*T:ℕ):ℝ)*x ≤ ((T*m:ℕ):ℝ) := by
  rw [Nat.cast_mul, Nat.cast_mul, mul_comm (S:ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

theorem FrontData.short (h : FrontData μ t z u) (hk : 1 ≤ k) :
    factorScale * (∑ l ∈ Icc 2 n with l ≤ initialSize z, if hl : l ≤ n then
      charCoeff μ hl k (15/4) (matchCap n k) else 0) ≤ ((10^14 * u.head k:ℕ):ℝ) := by
  unfold initialSize
  split
  · have hz : (Icc 2 n).filter (fun l => l ≤ 0) = ∅ := by ext; simp; omega
    rw [hz, sum_empty, mul_zero]
    exact Nat.cast_nonneg _
  rename_i he
  change (factorScale:ℝ) * shortCoeff μ (matchCap n k) k ≤ _
  by_cases h₁ : k ≤ 10
  · exact short_scale (T := 10^14) ((h.early he).2 k hk h₁)
  have hz : shortCoeff μ (matchCap n k) k = 0 := by
    apply sum_eq_zero
    intro l hl
    obtain ⟨hl,hl'⟩ := mem_filter.mp hl
    rw [dite_eq_left (mem_Icc.mp hl).2, charCoeff, mass_impossible _ (by omega), mul_zero]
  rw [hz, mul_zero]
  exact Nat.cast_nonneg _

theorem FrontData.budget (h : FrontData μ t z u)
    (hm : ∀ l ≤ 220, massTest t z u l = true) (hk : 1 ≤ k) (hk' : k ≤ n / 2) :
    factorScale * front μ (matchCap n k) k ≤ budget z u k := by
  rw [front, ← sum_filter_add_sum_filter_not _ (fun l : ℕ => l ≤ initialSize z),
    mul_add, Mesh.budget, Nat.cast_add]
  apply add_le_add
  · rw [filter_filter]
    have hH : initialSize z ≤ 220 := by unfold initialSize; split <;> decide
    simp_rw [show ∀ l : ℕ, (l ≤ 220 ∧ l ≤ initialSize z) ↔ l ≤ initialSize z by intro l; omega]
    exact h.short hk
  rw [mul_sum, pieces_eq, Nat.cast_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (s := ((Icc 2 n).filter (fun l => l ≤ 220)).filter (fun l => ¬l ≤ initialSize z))
    (t := range 221) (fun l hl => mem_range.mpr
      (Nat.lt_succ_of_le (mem_filter.mp (mem_filter.mp hl).1).2))
    (fun _ _ _ => Nat.cast_nonneg _))
  apply sum_le_sum
  intro l hl
  obtain ⟨hl,hl'⟩ := mem_filter.mp hl
  obtain ⟨hl,hmax⟩ := mem_filter.mp hl
  have hln := (mem_Icc.mp hl).2
  rw [dite_eq_left hln]
  exact h.piece hln (lt_of_not_ge hl') hk'
    (h.support hln (lt_of_not_ge hl') hmax (hm l hmax))

end LiebAll.Cycles.Mesh
