/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.FixedWindow
public import LeanPool.EffectiveBGT.LogRank

/-! # Fixed rank in the approximate-group development -/

@[expose] public noncomputable section

namespace BGT.Fixed
open Finset Local.Paths Local.Chart LogRank
open scoped Pointwise

attribute [local irreducible] param length loss scale steps count

open Classical in
theorem budget (k : ℕ) :
    ∃ δ, Extraction k (length k) (steps k) δ := by
  let h := depth k
  let q := precision k
  let m := length k
  let z : ℝ := 2 ^ (128 * (h + 1)) * (q : ℝ) * q * ((k : ℝ) ^ m + 1)
  have ge : (1 : ℝ) ≤ q := prec_one k
  have pos : 0 < z := by unfold z; positivity
  refine ⟨1 / z, by positivity,?_,?_,?_⟩
  · apply one_div_le_one_div_of_le (by positivity)
    exact ((le_mul_of_one_le_right (by positivity) ge).trans
      (le_mul_of_one_le_right (by positivity) ge)).trans
        (le_mul_of_one_le_right (by positivity) (by simp))
  · intro n le
    have big : (10 : ℝ) ^ n ≤ q := by
      unfold q precision
      push_cast
      exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (10 : ℝ) ≤ 1000000000000) _).trans
        (pow_le_pow_right₀ (by norm_num) (le.trans (Nat.le_succ _)))
    have u : (10 : ℝ) ^ n ≤ 2 ^ (128 * (h + 1)) * (q : ℝ) :=
      big.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
    change ((k : ℝ) ^ m + 1) * (1 / z) * 10 ^ n ≤ 1 / (q : ℝ)
    unfold z
    field_simp
    exact u
  have pq : (q : ℝ) ≤ 2 ^ (40 * (h + 1)) := by
    unfold q precision
    push_cast
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have km : (k : ℝ) ^ m + 1 ≤ 2 ^ (k * m + 1) := by
    rw [pow_succ, pow_mul]
    have w : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self.le
    linarith [pow_le_pow_left₀ (Nat.cast_nonneg k) w m,
      one_le_pow₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)) (n := m)]
  rw [div_div, div_div]
  apply one_div_le_one_div_of_le (by have := growth_pos (depth k); positivity)
  have e := mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left pq
    (by positivity : 0 ≤ (2 : ℝ) ^ (128 * (h + 1)))) pq (by positivity) (by positivity))
      km (by positivity) (by positivity)) (growth_le_pow h) (growth_pos h).le (by positivity)
  apply e.trans
  apply le_trans _ (le_mul_of_one_le_left (by positivity) (by norm_num))
  simp only [← pow_add]
  exact two_pow_mono (by unfold steps h m; omega)

variable {G : Type} [Group G] [DecidableEq G] {A : Finset G}

open Classical in
theorem witness {K : ℝ} (hK : 1 ≤ K)
    (one : (1 : G) ∈ A) (sym : ∀ x ∈ A, x⁻¹ ∈ A)
    (cover : ∃ X : Finset G, X ⊆ A ^ 3 ∧ (X.card : ℝ) ≤ K ∧ A ^ 2 ⊆ X * A) :
    Witness A ⌊K⌋₊ (length (max 2 ⌈K⌉₊)) (loss (max 2 ⌈K⌉₊)) := by
  let k := max 2 ⌈K⌉₊
  obtain ⟨U, I, hn, _, _, sm, _, ⟨nil, cls⟩, _, idx⟩ := covered_structure K hK G A one sym cover
  obtain ⟨Z, S, eq⟩ := pull_series I cls
  obtain ⟨X, _, sz, cov⟩ := cover
  have cx := Nat.le_floor sz
  have ak : ⌊K⌋₊ ≤ k := (Nat.floor_le_ceil K).trans (le_max_right _ _)
  have base : Region U (Z 0) (slice (A ^ 4) U) (k ^ 7) := by
    apply slice_power one sym (cx.trans ak) cov (S.le 0)
    rw [eq]
    exact fun _ h => sm h
  have pd : param k = 64 ^ (2 * exponent (k ^ explicitRankExponent) (k ^ 7) (k ^
      explicitRankExponent)) := by rw [param]
  obtain ⟨B, h, inc, sub, R, tiny⟩ := S.fixed_window pd base
  have hp : 2 ≤ param k := by
    rw [pd]
    exact (by decide : 2 ≤ 64 ^ 1).trans (Nat.pow_le_pow_right (by decide)
      (by have := Series.exponent_pos (k ^ explicitRankExponent) (k ^ 7) (k ^
          explicitRankExponent); omega))
  obtain ⟨δ, w⟩ := budget k
  unfold loss
  exact from_window hp w (by rw [length, scale]) h inc sub R tiny
    (slice_large one sym idx) one sym cov cx ak (Nat.le_floor (by simpa using hK))

open Classical in
theorem logRankProgression : LogRankProgression := by
  intro K hK k G inst dec A one inv cover
  obtain ⟨P, r, ne, sub, large, rank, normal, _⟩ := Fixed.witness hK one inv cover
  exact ⟨P, r, ne, sub, large, rank, normal⟩

open Classical in
theorem logRankSubgroup : LogRankSubgroup := by
  intro K hK k G inst dec A one inv cover
  have w := Fixed.witness hK one inv cover
  obtain ⟨X, _, sz, cov⟩ := cover
  have cx : X.card ≤ k := (Nat.cast_le.mp (sz.trans (Nat.le_ceil K))).trans (le_max_right _ _)
  unfold count
  exact to_subgroup cx cov w

end BGT.Fixed
