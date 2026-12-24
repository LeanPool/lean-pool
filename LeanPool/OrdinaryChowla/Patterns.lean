/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Sign patterns of Liouville at finitely many shifts

Expanding a product of indicator functions gives each pattern density from the
ordinary correlations. The converse only needs the patterns with every sign positive.
-/

@[expose] public section
open Filter
open scoped Topology
namespace Chowla

/-- Proportion of starts in {1, …, N} realizing the prescribed signs on s. -/
noncomputable def patternDensity (N : ℕ) (s : Finset ℕ) (ε : ℕ → ℝ) : ℝ :=
  (((Finset.range N).filter fun i => ∀ h ∈ s, L (i + 1 + h) = ε h).card : ℝ) / N

/-- Every pattern of signs at distinct shifts has the uniform natural density. -/
def PatternChowla : Prop :=
  ∀ s : Finset ℕ, s.Nonempty → ∀ ε : ℕ → ℝ, (∀ h ∈ s, ε h = 1 ∨ ε h = -1) →
    Tendsto (fun N => patternDensity N s ε) atTop (𝓝 (((2 : ℝ) ^ s.card)⁻¹))

private theorem shifted_sign (i h : ℕ) :
    L (i + 1 + h) = 1 ∨ L (i + 1 + h) = -1 := by
  rw [L, ArithmeticFunction.liouville_apply (by omega : i + 1 + h ≠ 0)]
  push_cast
  exact neg_one_pow_eq_or ℝ _

/-- The exact finite-interval formula for the pattern count divided by N. -/
theorem two_pow_mul_patternDensity (s : Finset ℕ) (ε : ℕ → ℝ)
    (hε : ∀ h ∈ s, ε h = 1 ∨ ε h = -1) (N : ℕ) :
    2 ^ s.card * patternDensity N s ε =
      mean N (fun n => ∏ h ∈ s, (1 + ε h * L (n + h))) := by
  rw [patternDensity, mean, ← mul_div_assoc, Finset.natCast_card_filter, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hp : ∀ h ∈ s, L (i + 1 + h) = ε h
  · rw [ite_eq_left hp, mul_one, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun h hh => ?_
    rw [hp h hh]
    rcases hε h hh with he | he <;> simp [he, one_add_one_eq_two]
  · rw [ite_eq_right hp, mul_zero]
    push Not at hp
    obtain ⟨h, hh, hne⟩ := hp
    symm
    apply Finset.prod_eq_zero hh
    rcases shifted_sign i h with hx | hx <;> rcases hε h hh with he | he <;>
      simp_all

private theorem mean_sum {ι : Type} (N : ℕ) (s : Finset ι) (f : ι → ℕ → ℝ) :
    mean N (fun n => ∑ i ∈ s, f i n) = ∑ i ∈ s, mean N (f i) := by
  unfold mean
  rw [Finset.sum_comm, Finset.sum_div]

private theorem mean_scale (N : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    mean N (fun n => a * f n) = a * mean N f := by
  simp only [mean, ← Finset.mul_sum, mul_div_assoc]

private theorem mean_one_limit :
    Tendsto (fun N => mean N (fun _ => 1)) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  simp [mean, hN.ne']

/-- Adding fixed constants to the factors preserves the product formula for moments. -/
private theorem add_constants (a : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (l : ℕ → ℝ)
    (hf : ∀ t : Finset ℕ,
      Tendsto (fun N => mean N (fun n => ∏ h ∈ t, f h n)) atTop (𝓝 (∏ h ∈ t, l h)))
    (s : Finset ℕ) :
    Tendsto (fun N => mean N (fun n => ∏ h ∈ s, (a h + f h n)))
      atTop (𝓝 (∏ h ∈ s, (a h + l h))) := by
  simp only [Finset.prod_add, mean_sum, mean_scale]
  exact tendsto_finsetSum _ fun t _ => (hf (s \ t)).const_mul _

theorem ShiftChowla.patternChowla (hc : ShiftChowla) : PatternChowla := by
  intro s _ ε hε
  have hm : ∀ t : Finset ℕ, Tendsto
      (fun N => mean N (fun n => ∏ h ∈ t, ε h * L (n + h)))
      atTop (𝓝 (∏ _h ∈ t, (0 : ℝ))) := by
    intro t
    rcases t.eq_empty_or_nonempty with ht | ht
    · simpa [ht] using mean_one_limit
    obtain ⟨i, hi⟩ := ht
    rw [Finset.prod_eq_zero hi (by rfl)]
    simp only [Finset.prod_mul_distrib, mean_scale]
    simpa using (hc t ⟨i, hi⟩).const_mul (∏ h ∈ t, ε h)
  have h := add_constants (fun _ => 1) (fun h n => ε h * L (n + h)) (fun _ => 0) hm s
  have h2 : (2 : ℝ) ^ s.card ≠ 0 := by positivity
  simpa only [← two_pow_mul_patternDensity s ε hε, add_zero, Finset.prod_const_one,
    inv_mul_cancel_left₀ h2, mul_one] using h.const_mul (((2 : ℝ) ^ s.card)⁻¹)

/-- Inclusion-exclusion recovers every shifted correlation from all-positive patterns. -/
theorem shiftChowla_of_positivePatterns
    (hp : ∀ t : Finset ℕ, t.Nonempty →
      Tendsto (fun N => patternDensity N t (fun _ => 1))
        atTop (𝓝 (((2 : ℝ) ^ t.card)⁻¹))) : ShiftChowla := by
  have hm : ∀ t : Finset ℕ, Tendsto
      (fun N => mean N (fun n => ∏ h ∈ t, (1 + L (n + h))))
      atTop (𝓝 (∏ _h ∈ t, (1 : ℝ))) := by
    intro t
    rcases t.eq_empty_or_nonempty with ht | ht
    · simpa [ht] using mean_one_limit
    have h2 : (2 : ℝ) ^ t.card ≠ 0 := by positivity
    have he := two_pow_mul_patternDensity t (fun _ => 1) (fun _ _ => Or.inl rfl)
    simpa only [he, one_mul, Finset.prod_const_one, mul_inv_cancel₀ h2] using
      (hp t ht).const_mul ((2 : ℝ) ^ t.card)
  intro s hs
  have h := add_constants (fun _ => -1) (fun h n => 1 + L (n + h)) (fun _ => 1) hm s
  obtain ⟨i, hi⟩ := hs
  have hzero : (∏ _h ∈ s, (0 : ℝ)) = 0 := Finset.prod_eq_zero hi rfl
  simpa only [neg_add_cancel_left, neg_add_cancel, hzero] using h

theorem PatternChowla.shiftChowla (hp : PatternChowla) : ShiftChowla :=
  shiftChowla_of_positivePatterns fun t ht => hp t ht (fun _ => 1) (fun _ _ => Or.inl rfl)

theorem shiftChowla_iff_patternChowla : ShiftChowla ↔ PatternChowla :=
  ⟨ShiftChowla.patternChowla, PatternChowla.shiftChowla⟩

end Chowla
