/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.GroupTheory.Coxeter.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# The Coxeter matrix of a Schläfli symbol `{p, q}`

In a regular tiling with the Schläfli symbol `{p, q}` the faces have `p` sides and `q` of them meet
at every vertex. Its symmetry group is the Coxeter group with three generators `s₀, s₁, s₂` in which
`s₀ s₁` has order `p` (the rotation of a face), `s₁ s₂` has order `q` (the rotation about a vertex)
and `s₀ s₂` has order `2` (the half-turn about the middle of an edge).

An infinite order is written `0`, as in Mathlib's `CoxeterMatrix`. The number `1` is not allowed for
`p` or `q`, since a Coxeter matrix has no `1` outside the diagonal: the symbols `{1, q}` and
`{p, 1}` are the only ones left out.

## Main definitions

* `schlafliMatrix`: the Coxeter matrix, with entries `p`, `q` and `2`.
* `IsSpherical`, `IsEuclidean`, `IsHyperbolic`: `1 / p + 1 / q` is greater than, equal to, or less
  than `1 / 2`, with `1 / 0 = 0`.
* `coeff m = 2 cos (π / m)`, equal to `2` for `m = 0`.

## Main results

* `isSpherical_iff`, `isEuclidean_iff`: the lists of the spherical and of the Euclidean symbols.
* `isSpherical_iff_coeff`, `isEuclidean_iff_coeff`, `isHyperbolic_iff_coeff`: the three cases in
  terms of `cos² (π / p) + cos² (π / q)`.

## References

* H. S. M. Coxeter, W. O. J. Moser, *Generators and relations for discrete groups*, Springer
-/

@[expose] public section

namespace LeanPool.RegularTilings

variable {p q : ℕ}

/-- The Coxeter matrix of the Schläfli symbol `{p, q}`: `m₀₁ = p`, `m₁₂ = q`, `m₀₂ = 2`, an infinite
order being written `0`. -/
def schlafliMatrix (hp : p ≠ 1) (hq : q ≠ 1) : CoxeterMatrix (Fin 3) where
  M := !![1, p, 2; p, 1, q; 2, q, 1]
  isSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  diagonal i := by fin_cases i <;> rfl
  off_diagonal i j h := by fin_cases i <;> fin_cases j <;> simp_all

section Matrix

variable (hp : p ≠ 1) (hq : q ≠ 1)

theorem schlafliMatrix_zero_one : schlafliMatrix hp hq 0 1 = p := rfl

theorem schlafliMatrix_one_two : schlafliMatrix hp hq 1 2 = q := rfl

theorem schlafliMatrix_zero_two : schlafliMatrix hp hq 0 2 = 2 := rfl

/-- Reversing the order of the generators exchanges `p` and `q`. -/
theorem reindex_schlafliMatrix :
    (schlafliMatrix hp hq).reindex Fin.revPerm = schlafliMatrix hq hp := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- **Duality.** A Coxeter system for `{p, q}` is one for `{q, p}`, with the generators in the
reverse order. -/
theorem exists_dual {W : Type*} [Group W] (cs : CoxeterSystem (schlafliMatrix hp hq) W) :
    ∃ cs' : CoxeterSystem (schlafliMatrix hq hp) W, ∀ i, cs'.simple i = cs.simple i.rev := by
  have h : ∃ cs' : CoxeterSystem ((schlafliMatrix hp hq).reindex Fin.revPerm) W,
      ∀ i, cs'.simple i = cs.simple i.rev := ⟨cs.reindex Fin.revPerm, fun _ => rfl⟩
  rwa [reindex_schlafliMatrix] at h

end Matrix

/-! ### The three cases -/

/-- The symbol `{p, q}` is spherical if `1 / 2 < 1 / p + 1 / q`. An infinite order is written `0`,
and `1 / 0 = 0`. -/
def IsSpherical (p q : ℕ) : Prop := (1 / 2 : ℚ) < (p : ℚ)⁻¹ + (q : ℚ)⁻¹

/-- The symbol `{p, q}` is Euclidean if `1 / p + 1 / q = 1 / 2`. -/
def IsEuclidean (p q : ℕ) : Prop := (p : ℚ)⁻¹ + (q : ℚ)⁻¹ = 1 / 2

/-- The symbol `{p, q}` is hyperbolic if `1 / p + 1 / q < 1 / 2`. -/
def IsHyperbolic (p q : ℕ) : Prop := (p : ℚ)⁻¹ + (q : ℚ)⁻¹ < 1 / 2

theorem isSpherical_or_isEuclidean_or_isHyperbolic (p q : ℕ) :
    IsSpherical p q ∨ IsEuclidean p q ∨ IsHyperbolic p q := by
  rcases lt_trichotomy ((p : ℚ)⁻¹ + (q : ℚ)⁻¹) (1 / 2) with h | h | h
  exacts [Or.inr (Or.inr h), Or.inr (Or.inl h), Or.inl h]

theorem IsEuclidean.not_isSpherical (h : IsEuclidean p q) : ¬ IsSpherical p q := fun h' =>
  absurd h h'.ne'

theorem IsHyperbolic.not_isSpherical (h : IsHyperbolic p q) : ¬ IsSpherical p q := fun h' =>
  lt_asymm h h'

theorem IsHyperbolic.not_isEuclidean (h : IsHyperbolic p q) : ¬ IsEuclidean p q := fun h' =>
  absurd h' h.ne

private theorem inv_add_inv_eq (hp : p ≠ 0) (hq : q ≠ 0) :
    (p : ℚ)⁻¹ + (q : ℚ)⁻¹ - 1 / 2 = (2 * (p + q) - p * q) / (2 * (p * q)) := by
  have : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  have : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  field_simp
  ring

/-- For finite orders `{p, q}` is spherical if and only if `p q < 2 (p + q)`. -/
theorem isSpherical_iff_mul_lt (hp : p ≠ 0) (hq : q ≠ 0) :
    IsSpherical p q ↔ p * q < 2 * (p + q) := by
  have h : (0 : ℚ) < 2 * (p * q) := by exact_mod_cast (by positivity : 0 < 2 * (p * q))
  rw [IsSpherical, ← sub_pos, inv_add_inv_eq hp hq, div_pos_iff_of_pos_right h, sub_pos]
  exact_mod_cast Iff.rfl

/-- For finite orders `{p, q}` is Euclidean if and only if `p q = 2 (p + q)`. -/
theorem isEuclidean_iff_mul_eq (hp : p ≠ 0) (hq : q ≠ 0) :
    IsEuclidean p q ↔ p * q = 2 * (p + q) := by
  have h : (2 * (p * q) : ℚ) ≠ 0 := by exact_mod_cast (by positivity : 2 * (p * q) ≠ 0)
  rw [IsEuclidean, ← sub_eq_zero, inv_add_inv_eq hp hq, div_eq_zero_iff, or_iff_left h, sub_eq_zero,
    eq_comm]
  exact_mod_cast Iff.rfl

theorem IsSpherical.ne_zero (h : IsSpherical p q) (hp : p ≠ 1) (hq : q ≠ 1) : p ≠ 0 ∧ q ≠ 0 := by
  have key : ∀ m : ℕ, m ≠ 1 → ((m : ℚ)⁻¹) ≤ 1 / 2 := fun m hm => by
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · norm_num
    · have : (2 : ℚ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
      rw [one_div]
      exact inv_anti₀ two_pos this
  constructor <;> rintro rfl
  · have := key q hq
    simp only [IsSpherical, Nat.cast_zero, inv_zero, zero_add] at h
    linarith
  · have := key p hp
    simp only [IsSpherical, Nat.cast_zero, inv_zero, add_zero] at h
    linarith

/-- **The spherical symbols**, for `p, q ≠ 1`: `{2, q}` and `{p, 2}` with finite orders, and those
of the five regular polyhedra. -/
theorem isSpherical_iff (hp : p ≠ 1) (hq : q ≠ 1) : IsSpherical p q ↔
    (p = 2 ∧ q ≠ 0) ∨ (q = 2 ∧ p ≠ 0) ∨ (p = 3 ∧ q = 3) ∨ (p = 3 ∧ q = 4) ∨ (p = 4 ∧ q = 3) ∨
      (p = 3 ∧ q = 5) ∨ (p = 5 ∧ q = 3) := by
  constructor
  · intro h
    obtain ⟨hp0, hq0⟩ := h.ne_zero hp hq
    rw [isSpherical_iff_mul_lt hp0 hq0] at h
    by_contra! h'
    have hp3 : 3 ≤ p := by have := h'.1; omega
    have hq3 : 3 ≤ q := by have := h'.2.1; omega
    have hp6 : p < 6 := by nlinarith
    have hq6 : q < 6 := by nlinarith
    interval_cases p <;> interval_cases q <;> simp_all
  · intro h
    have h0 : p ≠ 0 ∧ q ≠ 0 := by omega
    rw [isSpherical_iff_mul_lt h0.1 h0.2]
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ <;> omega

/-- **The Euclidean symbols**: `{4, 4}`, `{3, 6}`, `{6, 3}`, and the degenerate ones `{2, ∞}` and
`{∞, 2}`. -/
theorem isEuclidean_iff : IsEuclidean p q ↔
    (p = 2 ∧ q = 0) ∨ (p = 0 ∧ q = 2) ∨ (p = 4 ∧ q = 4) ∨ (p = 3 ∧ q = 6) ∨ (p = 6 ∧ q = 3) := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos p with rfl | hp0
    · simp only [IsEuclidean, Nat.cast_zero, inv_zero, zero_add, one_div, inv_inj] at h
      have : q = 2 := by exact_mod_cast h
      simp [this]
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · simp only [IsEuclidean, Nat.cast_zero, inv_zero, add_zero, one_div, inv_inj] at h
      have : p = 2 := by exact_mod_cast h
      simp [this]
    rw [isEuclidean_iff_mul_eq hp0.ne' hq0.ne'] at h
    have hp3 : 3 ≤ p := by
      by_contra! h'
      interval_cases p <;> omega
    have hq3 : 3 ≤ q := by
      by_contra! h'
      interval_cases q <;> omega
    have hp6 : p ≤ 6 := by nlinarith
    interval_cases p <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      norm_num [IsEuclidean]

/-- For a hyperbolic symbol both orders are infinite or at least `3`. -/
theorem IsHyperbolic.three_le (h : IsHyperbolic p q) : (p = 0 ∨ 3 ≤ p) ∧ (q = 0 ∨ 3 ≤ q) := by
  have key : ∀ m n : ℕ, (m : ℚ)⁻¹ + (n : ℚ)⁻¹ < 1 / 2 → m = 0 ∨ 3 ≤ m := fun m n h => by
    have hn : (0 : ℚ) ≤ (n : ℚ)⁻¹ := by positivity
    by_contra! h'
    obtain rfl | rfl : m = 1 ∨ m = 2 := by omega
    all_goals norm_num at h; linarith
  exact ⟨key p q h, key q p ((add_comm _ _).trans_lt h)⟩

theorem IsHyperbolic.ne_one (h : IsHyperbolic p q) : p ≠ 1 ∧ q ≠ 1 := by
  have := h.three_le
  omega

theorem IsEuclidean.ne_one (h : IsEuclidean p q) : p ≠ 1 ∧ q ≠ 1 := by
  rcases isEuclidean_iff.1 h with h | h | h | h | h <;> omega

/-! ### The numbers `2 cos (π / m)` -/

section Cos

open Real

/-- The number `2 cos (π / m)`; it is `2` for `m = 0`, that is, for an infinite order. -/
noncomputable def coeff (m : ℕ) : ℝ := 2 * cos (π / m)

theorem coeff_zero : coeff 0 = 2 := by simp [coeff]

theorem coeff_two : coeff 2 = 0 := by simp [coeff]

theorem coeff_three : coeff 3 = 1 := by simp [coeff]

theorem coeff_four_sq : coeff 4 ^ 2 = 2 := by
  have h : √(2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
  simp only [coeff, Nat.cast_ofNat, cos_pi_div_four]
  linear_combination h

theorem coeff_mono {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n) : coeff m ≤ coeff n := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  unfold coeff
  gcongr
  refine cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
  · exact div_le_self pi_pos.le (by exact_mod_cast (by omega : 1 ≤ m))
  · gcongr

theorem one_le_coeff {m : ℕ} (hm : m = 0 ∨ 3 ≤ m) : 1 ≤ coeff m := by
  rcases hm with rfl | hm
  · rw [coeff_zero]; norm_num
  · exact coeff_three ▸ coeff_mono le_rfl hm

theorem two_le_coeff_sq {m : ℕ} (hm : m = 0 ∨ 4 ≤ m) : 2 ≤ coeff m ^ 2 := by
  rcases hm with rfl | hm
  · rw [coeff_zero]; norm_num
  · rw [← coeff_four_sq]
    have := one_le_coeff (m := 4) (by omega)
    exact pow_le_pow_left₀ (by linarith) (coeff_mono (by omega) hm) 2

theorem coeff_nonneg {m : ℕ} (hm : m ≠ 1) : 0 ≤ coeff m := by
  by_cases h2 : m = 2
  · rw [h2, coeff_two]
  · exact zero_le_one.trans (one_le_coeff (by omega))

theorem coeff_le_two (m : ℕ) : coeff m ≤ 2 := by
  rw [coeff]
  have := cos_le_one (π / m)
  linarith

theorem coeff_lt_two {m : ℕ} (hm : m ≠ 0) : coeff m < 2 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have h1 : cos (π / m) < cos 0 := cos_lt_cos_of_nonneg_of_le_pi le_rfl
    (div_le_self pi_pos.le (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm)) (by positivity)
  rw [coeff]
  rw [cos_zero] at h1
  linarith

theorem half_coeff_sq_lt {m : ℕ} (hm : m ≠ 0) (hm1 : m ≠ 1) : (coeff m / 2) ^ 2 < 1 := by
  have h1 := coeff_lt_two hm
  have h2 := coeff_nonneg hm1
  nlinarith

theorem coeff_sq (m : ℕ) : coeff m ^ 2 = 2 + 2 * cos (2 * (π / m)) := by
  rw [coeff, cos_two_mul]; ring

private theorem angle_mem {m : ℕ} (hm : m ≠ 1) : 2 * (π / m) ∈ Set.Icc 0 π := by
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | h0
  · simpa using pi_pos.le
  · have hm' : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith [pi_pos]

private theorem angle_sum : 2 * (π / p) + 2 * (π / q) - π =
    2 * π * (((p : ℚ)⁻¹ + (q : ℚ)⁻¹ - 1 / 2 : ℚ) : ℝ) := by
  push_cast
  ring

variable (hp : p ≠ 1) (hq : q ≠ 1)

include hp hq

/-- The hyperbolic case in terms of `cos² (π / p) + cos² (π / q)`. -/
theorem isHyperbolic_iff_coeff : IsHyperbolic p q ↔ 4 < coeff p ^ 2 + coeff q ^ 2 := by
  have h1 := angle_mem hp
  have h2 := angle_mem hq
  have h3 : π - 2 * (π / q) ∈ Set.Icc 0 π := ⟨by linarith [h2.2], by linarith [h2.1]⟩
  have h4 := strictAntiOn_cos.lt_iff_gt h3 h1
  rw [cos_pi_sub] at h4
  have h5 := angle_sum (p := p) (q := q)
  have h6 : IsHyperbolic p q ↔ 2 * (π / p) < π - 2 * (π / q) := by
    rw [IsHyperbolic, ← sub_neg, ← Rat.cast_lt_zero (K := ℝ),
      ← neg_pos, ← mul_pos_iff_of_pos_left (show 0 < 2 * π by positivity), mul_neg, ← h5]
    constructor <;> intro h <;> linarith
  rw [h6, ← h4, coeff_sq, coeff_sq]
  constructor <;> intro h <;> linarith

/-- The spherical case in terms of `cos² (π / p) + cos² (π / q)`. -/
theorem isSpherical_iff_coeff : IsSpherical p q ↔ coeff p ^ 2 + coeff q ^ 2 < 4 := by
  have h1 := angle_mem hp
  have h2 := angle_mem hq
  have h3 : π - 2 * (π / q) ∈ Set.Icc 0 π := ⟨by linarith [h2.2], by linarith [h2.1]⟩
  have h4 := strictAntiOn_cos.lt_iff_gt h1 h3
  rw [cos_pi_sub] at h4
  have h5 := angle_sum (p := p) (q := q)
  have h6 : IsSpherical p q ↔ π - 2 * (π / q) < 2 * (π / p) := by
    rw [IsSpherical, ← sub_pos, ← Rat.cast_pos (K := ℝ),
      ← mul_pos_iff_of_pos_left (show 0 < 2 * π by positivity), ← h5]
    constructor <;> intro h <;> linarith
  rw [h6, ← h4, coeff_sq, coeff_sq]
  constructor <;> intro h <;> linarith

/-- The Euclidean case in terms of `cos² (π / p) + cos² (π / q)`. -/
theorem isEuclidean_iff_coeff : IsEuclidean p q ↔ coeff p ^ 2 + coeff q ^ 2 = 4 := by
  have h1 := isHyperbolic_iff_coeff hp hq
  have h2 := isSpherical_iff_coeff hp hq
  rcases isSpherical_or_isEuclidean_or_isHyperbolic p q with h | h | h
  · exact iff_of_false (fun h' => h'.not_isSpherical h) (h2.1 h).ne
  · refine iff_of_true h (le_antisymm ?_ ?_)
    · exact not_lt.1 fun h' => (h1.2 h').not_isEuclidean h
    · exact not_lt.1 fun h' => h.not_isSpherical (h2.2 h')
  · exact iff_of_false h.not_isEuclidean (h1.1 h).ne'

end Cos

end LeanPool.RegularTilings
