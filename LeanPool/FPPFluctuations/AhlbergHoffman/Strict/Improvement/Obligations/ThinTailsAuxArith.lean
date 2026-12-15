/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Helpers for `thin_tails`: the constants

The index ranges `I = ⌈a N / F²⌉ + 1`, `J = ⌈δ N⌉ + 1` and the square side `b = K F` give the bound
`C N / F + C_F + C_F (N+1)/√T` of Lemma 6.3 (Part V, Section 6.2), where `δ ≤ F⁻²` is used to bound
`F δ N ≤ N / F`.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement.ThinTailsAux

/-- The index ranges are `O(N / F² + 1)` and `O(δ N + 1)`. -/
theorem index_range_le (a δ : ℝ) (ha : 0 < a) (hδ0 : 0 ≤ δ) (F N : ℕ) (hF : 1 ≤ F)
    (hδF : δ ≤ 1 / (F : ℝ) ^ 2) :
    (((⌈a * N / (F : ℝ) ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ a * ((N : ℝ) / (F : ℝ) ^ 2) + 2) ∧
    (((⌈δ * N⌉₊ + 1 : ℕ) : ℝ) ≤ (N : ℝ) / (F : ℝ) ^ 2 + 2) := by
  have hF1 : (1 : ℝ) ≤ F := by exact_mod_cast hF
  have hFp : (0 : ℝ) < (F : ℝ) ^ 2 := by positivity
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  constructor
  · have h0 : 0 ≤ a * N / (F : ℝ) ^ 2 := by positivity
    have := Nat.ceil_lt_add_one h0
    have hx : a * N / (F : ℝ) ^ 2 = a * ((N : ℝ) / (F : ℝ) ^ 2) := by ring
    push_cast
    linarith
  · have h0 : 0 ≤ δ * N := by positivity
    have h1 := Nat.ceil_lt_add_one h0
    have h2 : δ * N ≤ (N : ℝ) / (F : ℝ) ^ 2 := by
      calc δ * N ≤ 1 / (F : ℝ) ^ 2 * N := by gcongr
        _ = (N : ℝ) / (F : ℝ) ^ 2 := by ring
    push_cast
    linarith

/-- The final estimate of the constants. -/
theorem final_bound (a C₀ C₁ S T C₃ δ Cc CF : ℝ) (hS : 0 < S) (ha : 0 < a) (hC₀ : 0 ≤ C₀) (hC₁ : 0
  ≤ C₁)
    (hC₃ : 0 ≤ C₃) (m₀ K F N : ℕ) (hF : 1 ≤ F) (hδ0 : 0 ≤ δ) (hδF : δ ≤ 1 / (F : ℝ) ^ 2)
    (hT : 1 ≤ T)
    (hCc : Cc = 8 * m₀ * C₀ * S * K * (4 * a + 8) + 1)
    (hCF : CF = 1 + 8 * m₀ * (C₀ + 25 * C₀ * S * K * F + C₁) + 4 * m₀ * C₃ * (a + 5)) :
    8 * (m₀ : ℝ) * (C₀ * (1 + S * ((K * F : ℕ) : ℝ) *
        (4 * (((⌈a * N / (F : ℝ) ^ 2⌉₊ + 1 : ℕ) : ℝ) + 2 * ((⌈δ * N⌉₊ + 1 : ℕ) : ℝ)) + 1)) + C₁) +
      4 * m₀ * (C₃ * ((((⌈a * N / (F : ℝ) ^ 2⌉₊ + 1 : ℕ) : ℝ) + ((⌈δ * N⌉₊ + 1 : ℕ) : ℝ)) + 1) /
        Real.sqrt T) ≤
      Cc * N / F + CF + CF * ((N : ℝ) + 1) / Real.sqrt T := by
  obtain ⟨hI, hJ⟩ := index_range_le a δ ha hδ0 F N hF hδF
  have hF1 : (1 : ℝ) ≤ F := by exact_mod_cast hF
  have hFp : (0 : ℝ) < (F : ℝ) ^ 2 := by positivity
  have hF0 : (0 : ℝ) < F := by linarith
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hm : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg m₀
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 (by linarith)
  set t : ℝ := (N : ℝ) / (F : ℝ) ^ 2 with ht
  have ht0 : 0 ≤ t := by positivity
  have htN : t ≤ N := by
    rw [ht, div_le_iff₀ hFp]
    have hF2 : (1 : ℝ) ≤ (F : ℝ) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left hF2 hN
    linarith
  have hFt : (F : ℝ) * t = N / F := by
    rw [ht]; field_simp
  set I : ℝ := ((⌈a * N / (F : ℝ) ^ 2⌉₊ + 1 : ℕ) : ℝ) with hIdef
  set J : ℝ := ((⌈δ * N⌉₊ + 1 : ℕ) : ℝ) with hJdef
  set q : ℝ := (N : ℝ) / F with hq
  have hq0 : 0 ≤ q := by positivity
  set z : ℝ := ((N : ℝ) + 1) / Real.sqrt T with hz
  have hz0 : 0 ≤ z := by positivity
  have hbig : 4 * (I + 2 * J) + 1 ≤ (4 * a + 8) * t + 25 := by nlinarith
  have hIJ : (I + J) + 1 ≤ (a + 5) * ((N : ℝ) + 1) := by nlinarith
  have hu : C₀ * (1 + S * ((K * F : ℕ) : ℝ) * (4 * (I + 2 * J) + 1)) + C₁ ≤
      C₀ + C₀ * S * K * (4 * a + 8) * q + 25 * C₀ * S * K * F + C₁ := by
    push_cast
    have h1 : S * ((K : ℝ) * F) * (4 * (I + 2 * J) + 1) ≤ S * ((K : ℝ) * F) * ((4 * a + 8) * t +
      25) := by
      gcongr
    have h2 : S * ((K : ℝ) * F) * ((4 * a + 8) * t + 25) =
        S * K * (4 * a + 8) * ((F : ℝ) * t) + 25 * S * K * F := by ring
    rw [h2, hFt] at h1
    have h3 : C₀ * (S * ((K : ℝ) * F) * (4 * (I + 2 * J) + 1)) ≤
        C₀ * (S * K * (4 * a + 8) * q + 25 * S * K * F) := by
      gcongr
    nlinarith
  have hv : C₃ * ((I + J) + 1) / Real.sqrt T ≤ C₃ * (a + 5) * z := by
    rw [hz]
    calc C₃ * ((I + J) + 1) / Real.sqrt T ≤ C₃ * ((a + 5) * ((N : ℝ) + 1)) / Real.sqrt T := by
          gcongr
      _ = C₃ * (a + 5) * (((N : ℝ) + 1) / Real.sqrt T) := by ring
  have hlhs : 8 * (m₀ : ℝ) * (C₀ * (1 + S * ((K * F : ℕ) : ℝ) * (4 * (I + 2 * J) + 1)) + C₁) +
      4 * m₀ * (C₃ * ((I + J) + 1) / Real.sqrt T) ≤
      8 * m₀ * (C₀ + C₀ * S * K * (4 * a + 8) * q + 25 * C₀ * S * K * F + C₁) +
        4 * m₀ * (C₃ * (a + 5) * z) := by
    gcongr
  have hrhs : Cc * N / F + CF + CF * ((N : ℝ) + 1) / Real.sqrt T = Cc * q + CF + CF * z := by
    rw [hq, hz]; ring
  rw [hrhs]
  refine hlhs.trans ?_
  rw [hCc, hCF]
  have key : (8 * m₀ * C₀ * S * K * (4 * a + 8) + 1) * q +
      (1 + 8 * m₀ * (C₀ + 25 * C₀ * S * K * F + C₁) + 4 * m₀ * C₃ * (a + 5)) +
      (1 + 8 * m₀ * (C₀ + 25 * C₀ * S * K * F + C₁) + 4 * m₀ * C₃ * (a + 5)) * z -
      (8 * m₀ * (C₀ + C₀ * S * K * (4 * a + 8) * q + 25 * C₀ * S * K * F + C₁) +
        4 * m₀ * (C₃ * (a + 5) * z)) =
      q + 1 + 4 * m₀ * C₃ * (a + 5) +
        (1 + 8 * m₀ * (C₀ + 25 * C₀ * S * K * F + C₁)) * z := by ring
  have hpos : 0 ≤ q + 1 + 4 * m₀ * C₃ * (a + 5) +
        (1 + 8 * m₀ * (C₀ + 25 * C₀ * S * K * F + C₁)) * z := by positivity
  linarith

end AhlbergHoffman.Strict.Improvement.ThinTailsAux
