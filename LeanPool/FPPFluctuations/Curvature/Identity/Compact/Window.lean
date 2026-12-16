/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkEstimates
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A window of joined tests around the center cut contains the square and its occupied layers. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Rounding the padded time window to whole layers still leaves space for the endpoint layers. -/
theorem compact_square_window {L : ℕ} (hL : 1 ≤ L) {r B : ℝ} (hLr : (L : ℝ) ≤ r)
    (hB : 2 ≤ B) (i₀ y₀ : ℤ) :
    let s := (B + 2) * r
    let a : ℤ := i₀ - ⌊s / (L : ℝ)⌋₊
    let b : ℤ := i₀ + ⌊s / (L : ℝ)⌋₊
    ((b : ℝ) - a) * L ≤ 2 * s ∧
      ∀ x : Vertex 1, |scaledU (cutSite L i₀ y₀) r x| ≤ B →
        a * L ≤ x.1 - L ∧ x.1 + L ≤ b * L := by
  dsimp only
  let s := (B + 2) * r
  let m := ⌊s / (L : ℝ)⌋₊
  let a : ℤ := i₀ - m
  let b : ℤ := i₀ + m
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL' : 0 < (L : ℝ) := zero_lt_one.trans_le hL₁
  have hr := hL'.trans_le hLr
  have hB' : 0 ≤ B := by linarith
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hmlo : (m : ℝ) * L ≤ s :=
    (le_div_iff₀ hL').mp (Nat.floor_le (div_nonneg hs hL'.le))
  have hmhi : s < ((m : ℝ) + 1) * L := (div_lt_iff₀ hL').mp (Nat.lt_floor_add_one _)
  have hlo : (a : ℝ) * L = (i₀ : ℝ) * L - (m : ℝ) * L := by
    simp only [a, Int.cast_sub, Int.cast_natCast, sub_mul]
  have hhi : (b : ℝ) * L = (i₀ : ℝ) * L + (m : ℝ) * L := by
    simp only [b, Int.cast_add, Int.cast_natCast, add_mul]
  change ((b : ℝ) - a) * L ≤ 2 * s ∧ _
  refine ⟨?_, ?_⟩
  · rw [sub_mul, hlo, hhi]
    linarith only [hmlo]
  · intro x hx
    have hu : |(x.1 : ℝ) - (i₀ : ℝ) * L| ≤ B * r := by
      change |((x.1 - i₀ * (L : ℤ) : ℤ) : ℝ) / r| ≤ B at hx
      rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, abs_div, abs_of_pos hr] at hx
      exact (div_le_iff₀ hr).mp hx
    obtain ⟨hxl, hxu⟩ := abs_le.mp hu
    change a * (L : ℤ) ≤ _ ∧ _ ≤ b * (L : ℤ)
    have hmargin : B * r + L ≤ (m : ℝ) * L := by
      dsimp [s] at hmhi
      linarith only [hmhi, hLr]
    constructor
    · exact_mod_cast (show (a : ℝ) * L ≤ (x.1 : ℝ) - L by linarith only [hlo, hmargin, hxl])
    · exact_mod_cast (show (x.1 : ℝ) + L ≤ (b : ℝ) * L by linarith only [hhi, hmargin, hxu])

/-- The height argument of the joined-test error is bounded in terms of the scaled endpoints. -/
theorem compact_profileH_bound (μ : PtNorm 1) (t r s : ℝ) (L : ℕ) (i₀ y₀ : ℤ)
    {c : ℝ} (hc : 0 < c) (hQr : 0 < scaleR μ r t)
    (hQ : c * scaleR μ r t ≤ scaleR μ s t)
    {M : ℝ} (hM : 0 ≤ M) {x y : Vertex 1}
    (hx : |scaledY μ t (cutSite L i₀ y₀) r x| ≤ M)
    (hy : |scaledY μ t (cutSite L i₀ y₀) r y| ≤ M) :
    profileH μ t (y₀ - t * (i₀ * L)) s x y ≤ (2 + 2 / c ^ 2) * (1 + M) := by
  let W := scaleW μ r t
  let V := scaleW μ s t
  have hW : 0 < W := sq_pos_of_pos hQr
  have hV : 0 < V := sq_pos_of_pos ((mul_pos hc hQr).trans_le hQ)
  have hWV : c ^ 2 * W ≤ V := by
    change c ^ 2 * scaleR μ r t ^ 2 ≤ scaleR μ s t ^ 2
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hc.le hQr.le) hQ 2
  have hoff (z : Vertex 1) :
      lineOffset t (y₀ - t * (i₀ * L)) z = lineOffset t 0 (z - cutSite L i₀ y₀) := by
    change (z.2 0 : ℝ) - ((y₀ : ℝ) - t * ((i₀ : ℝ) * L)) - t * z.1 =
      ((z.2 0 - y₀ : ℤ) : ℝ) - 0 - t * ((z.1 - i₀ * (L : ℤ) : ℤ) : ℝ)
    push_cast
    ring
  have hz (z : Vertex 1) (hz' : |scaledY μ t (cutSite L i₀ y₀) r z| ≤ M) :
      |lineOffset t (y₀ - t * (i₀ * L)) z| ≤ M * W := by
    rw [hoff]
    apply (div_le_iff₀ hW).mp
    rwa [← abs_of_pos hW, ← abs_div]
  have hnum := add_le_add (hz x hx) (hz y hy)
  have hh : (|lineOffset t (y₀ - t * (i₀ * L)) x| +
      |lineOffset t (y₀ - t * (i₀ * L)) y|) / V ≤ (2 / c ^ 2) * M := by
    apply (div_le_iff₀ hV).mpr
    calc
      _ ≤ M * W + M * W := hnum
      _ = ((2 / c ^ 2) * M) * (c ^ 2 * W) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hWV (by positivity)
  change 2 + _ / V ≤ _
  nlinarith only [hh, hM, (show 0 ≤ 2 / c ^ 2 by positivity)]

end FPPCurvature
