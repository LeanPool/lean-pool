/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteAiryComplementaryTail
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteExtendedFiniteKernel
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteMehlerSeries

/-! # Hermite airy complementary kernel -/

@[expose] public section
namespace PathLaws
open Filter
open scoped Topology

/-- The positive-clock finite kernel, with rank compensation and spatial Jacobian,
is the signed complementary series in Adler–van Moerbeke, Proposition 7.1.
The kernel expansion is `hermiteExtendedFiniteKernel_eq_neg_tail`, and the
clock conversion is `hermite_clock_gauge`. -/
theorem complementary_finite_kernel_eq_series
    {d : ℝ} (hd : 0 < d) {x y clock : ℕ → ℝ}
    (hc : Tendsto clock atTop (𝓝 d)) :
    ∀ᶠ n : ℕ in atTop,
      let h := (n : ℝ)^(-(1 : ℝ)/3)
      Real.sqrt h * Real.exp (clock n * ((n : ℝ)*h)) *
        hermiteExtendedFiniteKernel n (clock n*h)
          (2*Real.sqrt n + Real.sqrt h*x n) (2*Real.sqrt n + Real.sqrt h*y n) =
      ∑' j : ℕ, -(Real.sqrt h * Real.exp (-clock n * ((j : ℝ)*h)) *
        hermiteMode (n+j) (2*Real.sqrt n + Real.sqrt h*x n) *
        hermiteMode (n+j) (2*Real.sqrt n + Real.sqrt h*y n)) := by
  -- Eventually the mesh and clock are positive, so the complementary branch applies.
  filter_upwards [eventually_gt_atTop 0, hc.eventually (Ioi_mem_nhds hd)] with n hn hc'
  let h := (n : ℝ)^(-(1 : ℝ)/3)
  have hh : 0 < h := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  have hcpos : 0 < clock n := Set.mem_Ioi.mp hc'
  dsimp only
  rw [hermiteExtendedFiniteKernel_eq_neg_tail n (clock n*h) _ _ (mul_pos hcpos hh)]
  -- The rank exponential cancels the degree-n part of each Mehler term.
  rw [← tsum_neg, ← Summable.tsum_mul_left]
  · apply tsum_congr
    intro j
    have he : Real.exp (clock n * ((n : ℝ)*h)) *
        Real.exp (-((j+n : ℕ) : ℝ) * (clock n*h)) =
        Real.exp (-clock n * ((j : ℝ)*h)) := by
      have hg := hermite_clock_gauge n (j+n) 0 (clock n*h)
      simp only [sub_zero, zero_sub, Nat.cast_add] at hg
      rw [show clock n * ((n : ℝ)*h) = (n : ℝ) * (clock n*h) by ring]
      rw [show ((j+n : ℕ) : ℝ) = (j : ℝ) + (n : ℝ) by push_cast; ring, hg]
      congr 1
      ring
    rw [Nat.add_comm j n] at he
    dsimp only [h] at he
    rw [← he]
    rw [Nat.add_comm j n]
    ring
  · exact ((summable_nat_add_iff n).mpr
      (hasSum_hermiteMode_mehler (clock n*h) _ _ (mul_pos hcpos hh)).2.summable).neg

end PathLaws
