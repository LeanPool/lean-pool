/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Levels.Endpoints
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Support windows for the harmonic walk

At center y and radius r the support is in [y / 2^r, y * 2^r].
The centers include the base case j=0 and coincide with Z B^(j-1).
-/

@[expose] public section
noncomputable section

namespace Chowla.Levels.Harmonic

/-- The word is supported within a multiplicative factor `2 ^ r` of the center. -/
def InWindow (y r : ℝ) (a : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, a n ≠ 0 → y ≤ (n : ℝ) * (2 : ℝ) ^ r ∧ (n : ℝ) ≤ y * (2 : ℝ) ^ r

namespace InWindow

variable {y r r' : ℝ} {a b : ℕ → ℂ}

theorem finite (h : InWindow y r a) : Function.HasFiniteSupport a := by
  refine Set.Finite.subset (Finset.Iic ⌈y * (2 : ℝ) ^ r⌉₊).finite_toSet fun n hn => ?_
  apply Finset.mem_Iic.mpr
  exact_mod_cast ((h n hn).2.trans (Nat.le_ceil _))

theorem supported (h : InWindow y r a) (hy : 0 < y) {m : ℕ}
    (hm : (2 : ℝ) ^ r ≤ (m : ℝ)) : Supported a (m ^ 2) := by
  classical
  let S := (show (Function.support a).Finite from h.finite).toFinset
  have hs (n : ℕ) : n ∈ S ↔ a n ≠ 0 := by simp [S]
  refine ⟨S, ⟨?_, ?_⟩, ?_⟩
  · intro n hn
    have hl := (h n ((hs n).mp hn)).1
    by_contra! hzero
    have hn' : n = 0 := by omega
    apply (not_le.mpr hy)
    simpa [hn'] using hl
  · intro n hn k hk
    have hr : (n : ℝ) ≤ (k : ℝ) * ((m : ℝ) ^ 2) := by
      calc
        _ ≤ y * (2 : ℝ) ^ r := (h n ((hs n).mp hn)).2
        _ ≤ ((k : ℝ) * (2 : ℝ) ^ r) * (2 : ℝ) ^ r :=
          mul_le_mul_of_nonneg_right (h k ((hs k).mp hk)).1 (by positivity)
        _ = (k : ℝ) * ((2 : ℝ) ^ r) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm _) (by positivity)
    rw [mul_comm]
    exact_mod_cast hr
  · intro n hn
    exact of_not_not (fun hne => hn ((hs n).mpr hne))

theorem supported16 (h : InWindow y 2 a) (hy : 0 < y) : Supported a 16 := by
  simpa using h.supported hy (m := 4) (by norm_num)

theorem supported64 (h : InWindow y r a) (hy : 0 < y) (hr : r ≤ 3) : Supported a 64 := by
  have he : (2 : ℝ) ^ r ≤ (8 : ℕ) := by
    apply le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hr)
    norm_num
  simpa using h.supported hy he

theorem mono (h : InWindow y r a) (hy : 0 < y) (hr : r ≤ r') : InWindow y r' a := by
  intro n hn
  have he := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hr
  exact ⟨(h n hn).1.trans (mul_le_mul_of_nonneg_left he (by positivity)),
    (h n hn).2.trans (mul_le_mul_of_nonneg_left he hy.le)⟩

theorem scale (h : InWindow y r a) (t : ℝ) : InWindow y r (t • a) := by
  intro n hn
  apply h n
  intro hz
  exact hn (by simp [hz])

theorem sub (ha : InWindow y r a) (hb : InWindow y r b) : InWindow y r (a - b) := by
  intro n hn
  by_cases h : a n = 0
  · exact hb n (fun hb => hn (by simp [h, hb]))
  · exact ha n h

/-- The support cost of lowering is precisely one band width. -/
theorem lower {P : Finset ℕ} {z ξ : ℝ} (h : InWindow z r a)
    (hp : ∀ p ∈ P, Nat.Prime p)
    (hcent : ∀ p ∈ P, z ≤ (p : ℝ) * y ∧ (p : ℝ) * y ≤ z * (2 : ℝ) ^ ξ)
    (hy : 0 < y) (hξ : 0 ≤ ξ) : InWindow y (r + ξ) (Band.U P a) := by
  intro n hn
  have hhit : ∃ p ∈ P, a (p * n) ≠ 0 := by
    by_contra! hm
    apply hn
    exact Finset.sum_eq_zero fun p hmem => by rw [hm p hmem, smul_zero]
  obtain ⟨p, hmem, ha⟩ := hhit
  have hp₀ : 0 < (p : ℝ) := by exact_mod_cast (hp p hmem).pos
  obtain ⟨hl, hu⟩ := h _ ha
  rw [Nat.cast_mul] at hl hu
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  constructor
  · apply le_of_mul_le_mul_left _ hp₀
    calc
      _ ≤ z * (2 : ℝ) ^ ξ := (hcent p hmem).2
      _ ≤ ((p : ℝ) * n * (2 : ℝ) ^ r) * (2 : ℝ) ^ ξ :=
        mul_le_mul_of_nonneg_right hl (by positivity)
      _ = _ := by ring
  · apply le_of_mul_le_mul_left _ hp₀
    calc
      _ ≤ z * (2 : ℝ) ^ r := hu
      _ ≤ (p : ℝ) * y * (2 : ℝ) ^ r := mul_le_mul_of_nonneg_right (hcent p hmem).1 (by positivity)
      _ ≤ (p : ℝ) * y * (2 : ℝ) ^ r * (2 : ℝ) ^ ξ :=
        le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by norm_num) hξ)
      _ = _ := by ring

end InWindow

/-- The center at level one is Z and B is the lower edge of the narrow band. -/
def center (Z B : ℝ) (j : ℕ) : ℝ := Z / B * B ^ j

theorem center_pos {Z B : ℝ} (hZ : 0 < Z) (hB : 0 < B) (j : ℕ) :
    0 < center Z B j := by unfold center; positivity

theorem center_succ {Z B : ℝ} (hB : 0 < B) (j : ℕ) :
    center Z B (j + 1) = Z * B ^ j := by
  rw [center, pow_succ]
  field_simp

theorem center_shift (Z B : ℝ) (j : ℕ) :
    center Z B (j + 1) = B * center Z B j := by
  rw [center, center, pow_succ]
  ring

/-- Cost is allowed to depend on the level through the aligned block length. -/
abbrev Cost := ℕ → ℝ → (ℕ → ℂ) → Prop

/-- Required closure of the block costs. The lowering bound is the
three-block splitting bound. No support hypotheses occur here. -/
structure CostRules (cost : Cost) (P : Finset ℕ) : Prop where
  mono {j : ℕ} {k k' : ℝ} {a : ℕ → ℂ} : cost j k a → k ≤ k' → cost j k' a
  scale {j : ℕ} {k t : ℝ} {a : ℕ → ℂ} :
    cost j k a → 0 ≤ t → cost j (t * k) (t • a)
  sub {j : ℕ} {k l : ℝ} {a b : ℕ → ℂ} :
    cost j k a → cost j l b → cost j (k + l) (a - b)
  lower {j : ℕ} {k : ℝ} {a : ℕ → ℂ} : cost (j + 1) k a → cost j (3 * k) (Band.U P a)
  unit {a : ℕ → ℂ} : cost 1 1 a → ∀ n, ‖a n‖ ≤ 1

/-- Tests satisfying the support window and the level-dependent cost bound. -/
def tests (cost : Cost) (Z B : ℝ) : Tests :=
  fun j r k a => InWindow (center Z B j) r a ∧ cost j k a

theorem CostRules.closed {cost : Cost} {P : Finset ℕ} {Z B ξ : ℝ} (H : CostRules cost P)
    (hZ : 0 < Z) (hB : 0 < B) (hξ : 0 ≤ ξ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hband : ∀ p ∈ P, B ≤ (p : ℝ) ∧ (p : ℝ) ≤ B * (2 : ℝ) ^ ξ) :
    Closed (tests cost Z B) P ξ where
  finite ha := ha.1.finite
  weaken ha hr hk := ⟨ha.1.mono (center_pos hZ hB _) hr, H.mono ha.2 hk⟩
  scale ha ht := ⟨ha.1.scale _, H.scale ha.2 ht⟩
  sub ha hb := ⟨ha.1.sub hb.1, H.sub ha.2 hb.2⟩
  lower := by
    intro j r k a ha
    have hc := center_pos hZ hB j
    refine ⟨ha.1.lower hp ?_ hc hξ, H.lower ha.2⟩
    intro p hmem
    rw [center_shift]
    refine ⟨mul_le_mul_of_nonneg_right (hband p hmem).1 hc.le, ?_⟩
    calc
      _ ≤ B * (2 : ℝ) ^ ξ * center Z B j :=
        mul_le_mul_of_nonneg_right (hband p hmem).2 hc.le
      _ = _ := by ring

end Chowla.Levels.Harmonic
