/-
Copyright (c) 2026 Eric Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Li
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.RationalSlopeExponents.ProjectionBounds

/-! # The sampling inequality and rational complexity -/

@[expose] public section

open Finset
noncomputable section
namespace Slopes.Projections
open Dilates Slopes.Dilation Interpolation

open Classical in
/-- Sampling inequality in cardinality form, before rounding the cost
to a nonnegative integer. The number of differences is n and the
polynomial has degree strictly less than b. -/
theorem sampling {n b c w : ℕ} {A : Finset ℚ} {K : ℝ} {f : ℚ → ℚ} {r : ℚ}
    (hA : A.Nonempty) (hk : 1 ≤ K) (h1 : Good A 1 K)
    (hn : 0 < n) (hf : Low b f)
    {u : Fin (n + b) → ℚ} (hu : Function.Injective u) (hr : ∀ i, u i ≠ r)
    (hnode : ∀ i, Good A (u i - r) (K ^ c)) (hval : ∀ i, Good A (f (u i)) (K ^ w)) :
    (((minus A (scale (f r) A)).card : ℝ) / A.card) ^ n ≤
      K ^ ((w + (2 * n + b) * (c + 3)) * (n + b)) := by
  have hp : 0 < (A.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hA)
  have hK : 0 ≤ K := le_trans zero_le_one hk
  rw [div_pow, div_le_iff₀ (pow_pos hp n)]
  apply le_of_mul_le_mul_right _ (pow_pos hp b)
  calc
    _ ≤ ∏ i, ((longRow A f b n r (u i)).card : ℝ) := by
      exact_mod_cast long_lower A hn hf hu hr
    _ ≤ ∏ _ : Fin (n + b), K ^ (w + (n + b + n) * (c + 3)) * (A.card : ℝ) :=
      prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) (fun i _ ↦
        long_upper hA hk h1 (hnode i) (hval i))
    _ = _ := by
      rw [prod_const, card_univ, Fintype.card_fin, mul_pow, ← pow_mul,
        show n + b + n = 2 * n + b by omega, pow_add (A.card : ℝ)]
      ring

open Classical in
/-- The same formula with a real exponent. -/
theorem sample_root {n b c w : ℕ} {A : Finset ℚ} {K : ℝ} {f : ℚ → ℚ} {r : ℚ}
    (hA : A.Nonempty) (hk : 1 ≤ K) (h1 : Good A 1 K)
    (hn : 0 < n) (hf : Low b f)
    {u : Fin (n + b) → ℚ} (hu : Function.Injective u) (hr : ∀ i, u i ≠ r)
    (hnode : ∀ i, Good A (u i - r) (K ^ c)) (hval : ∀ i, Good A (f (u i)) (K ^ w)) :
    ((minus A (scale (f r) A)).card : ℝ) / A.card ≤
      K ^ ((1 + (b : ℝ) / n) * ((w : ℝ) + (2 * (n : ℝ) + b) * ((c : ℝ) + 3))) := by
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one hk
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  apply le_of_pow_le_pow_left₀ hn.ne' (by positivity)
  refine le_trans (sampling hA hk h1 hn hf hu hr hnode hval) ?_
  rw [← Real.rpow_mul_natCast hK.le, ← Real.rpow_natCast]
  apply le_of_eq
  congr 1
  push_cast
  field_simp

end Slopes.Projections

namespace Slopes.Projections
open Total

open Classical in
/-- Values in the boxes used for the reverse inequality, written using
the same multi-index set as for the complexity. -/
theorem box_iff {R : List ℚ} {d h : ℕ} {x : ℚ} :
    x ∈ T R d h ↔ ∃ c : List ℕ → ℕ,
      (∀ a ∈ indices R.length d, c a < 2 ^ h) ∧ evaluate R d (fun a ↦ (c a : ℤ)) = x := by
  induction R generalizing d x with
  | nil =>
    rw [Total.nil]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨fun _ ↦ a, fun _ _ ↦ ha, by simp [evaluate, indices, monoValue]⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨c [], hc [] (by simp [indices]), by simp [evaluate, indices, monoValue]⟩
  | cons r R ih =>
    rw [Total.cons]
    constructor
    · rintro ⟨y, hy, rfl⟩
      let z (i : ℕ) := if i < d + 1 then y i else 0
      have hz (i : ℕ) : ∃ c : List ℕ → ℕ,
          (∀ a ∈ indices R.length (d - i), c a < 2 ^ h) ∧
          evaluate R (d - i) (fun a ↦ (c a : ℤ)) = z i := by
        apply ih.mp
        unfold z
        split
        · exact hy i (by assumption)
        · exact Total.zero ..
      choose g hg eq using hz
      let c : List ℕ → ℕ
        | [] => 0
        | i :: a => g i a
      refine ⟨c, ?_, ?_⟩
      · rintro (_|⟨i, a⟩) ha
        · exact (by simp [indices] at ha)
        obtain ⟨h₁, h₂⟩ := mem_indices.mp ha
        simp only [List.length_cons, List.sum_cons] at h₁ h₂
        exact hg i a (mem_indices.mpr ⟨by omega, by omega⟩)
      · rw [expand]
        refine sum_congr rfl fun i hi ↦ ?_
        change r ^ i * evaluate R (d - i) (fun a ↦ (g i a : ℤ)) = _
        rw [eq, show z i = y i from ite_eq_left (mem_range.mp hi)]
    · rintro ⟨c, hc, rfl⟩
      refine ⟨fun i ↦ evaluate R (d - i) (fun a ↦ (c (i :: a) : ℤ)), ?_,
        (expand r R d (fun a ↦ (c a : ℤ))).symm⟩
      intro i hi
      apply ih.mpr
      refine ⟨fun a ↦ c (i :: a), fun a ha ↦ hc _ ?_, rfl⟩
      obtain ⟨h₁, h₂⟩ := mem_indices.mp ha
      exact mem_indices.mpr (by simp only [List.length_cons, List.sum_cons]; omega)

open Classical in
/-- Joint existence with no complexity witness supplied by the caller. -/
theorem all_slopes (R : List ℚ) (s : ℚ) :
    ∃ D σ, LeastComplexity R s D ∧ IsLeast {a | Cardinality R s a} σ ∧
      IsLeast {a | Entropic R s a} σ ∧
      1 / (360000 * ((R.length : ℝ) + 1) ^ 2 * ((Nat.log 2 (4 * R.length + 2) : ℝ) + 3) *
        D) ≤ 2 - σ ∧
      2 - σ ≤ 6 * (3 * (R.length : ℝ) + 1) * Real.log 2 / D := by
  obtain ⟨D, hd⟩ := least_exists R s
  exact ⟨D, SD R s, hd, projection_bounds rfl hd⟩

end Slopes.Projections
