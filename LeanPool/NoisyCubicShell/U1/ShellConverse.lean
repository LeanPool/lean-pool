/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.ShellCoefficients
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Shell Converse -/

@[expose] public section

namespace U1.Chi
open Finset Filter
open scoped Topology
noncomputable section

/-- The positive-radius shell indexed by its radius minus one. -/
abbrev CubeSites (r : ℕ) :=
  sites (r + 1)

/-- Actual rational-function shell labels on the distinct physical sites. -/
def cubeLabel (r : ℕ) (s : CubeSites r) : RF :=
  siteM s.val

/-- Side length of the cube when the natural index is radius minus one. -/
def sideLength (r : ℕ) : ℝ :=
  2 * ((r : ℝ) + 1) + 1

/-- The natural dimensionless squared-bias scale used in the converse. -/
def biasScale (r : ℕ) (u : ℝ) : ℝ :=
  (192 * Real.exp 1 * sideLength r) * u

/-- The actual all-order weighted relation sum for the prescribed label. -/
def cubeW (r : ℕ) (b : RF) (u : ℝ) : ℝ :=
  ambientW (cubeLabel r) b u

theorem sideLength_pos (r : ℕ) : 0 < sideLength r :=
  by
  unfold sideLength
  positivity

theorem cubeW_nonneg (r : ℕ) (b : RF) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ cubeW r b u :=
  by
  unfold cubeW
  rw [ambientW_eq_sum_weightedCount]
  exact sum_nonneg fun i _ => weightedCount_nonneg _ _ hu i

theorem cubeside_atTop : Tendsto sideLength atTop atTop :=
  by
  refine tendsto_atTop_mono (f := fun r : ℕ => (r : ℝ)) ?_ tendsto_natCast_atTop_atTop
  intro r
  have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
  unfold sideLength
  linarith

/--
Exact shifted first moment of the geometric series. The zero-order contribution is genuinely zero.
-/
theorem shiftedArithmeticGeometric {a : ℝ} (ha : 0 ≤ a) (h1 : a < 1) :
    HasSum (fun j : ℕ => ((j + 1 : ℕ) : ℝ) * a ^ (j + 1)) (a / (1 - a) ^ 2) :=
  by
  apply (hasSum_nat_add_iff (f := fun n : ℕ => (n : ℝ) * a ^ n) 1).mpr
  simpa using
    hasSum_coe_mul_geometric_of_norm_lt_one (r := a)
      (by simpa [Real.norm_eq_abs, abs_of_nonneg ha] using h1)

theorem cubeW_marked_le (r : ℕ) (b : RF) {u a₀ : ℝ} (hu : 0 ≤ u) (ha : biasScale r u ≤ a₀)
    (ha₁ : a₀ < 1)
    (hcount :
      ∀ k : ℕ,
        0 < k →
          (relationCount (cubeLabel r) b k : ℝ) ≤
            (16 * k / sideLength r) * (192 * Real.exp 1 * sideLength r) ^ k) :
    cubeW r b u ≤ 16 / sideLength r * (a₀ / (1 - a₀) ^ 2) :=
  by
  unfold cubeW
  rw [ambientW_eq_tsum_weightedCount]
  have ha₀ : 0 ≤ a₀ := (mul_nonneg (by unfold sideLength; positivity) hu).trans ha
  have hs := (shiftedArithmeticGeometric ha₀ ha₁).mul_left (16 / sideLength r)
  rw [← hs.tsum_eq]
  refine Summable.tsum_le_tsum (fun j => ?_) (weightedCount_summable _ _ _) hs.summable
  unfold weightedCount
  calc
    _ ≤
        (16 * ↑(j + 1) / sideLength r * (192 * Real.exp 1 * sideLength r) ^ (j + 1)) *
          u ^ (j + 1) :=
      mul_le_mul_of_nonneg_right (hcount (j + 1) (Nat.succ_pos _)) (pow_nonneg hu _)
    _ = (16 / sideLength r) * ((↑(j + 1) : ℝ) * biasScale r u ^ (j + 1)) :=
      by
      unfold biasScale
      rw [mul_pow]
      ring
    _ ≤ _ :=
      by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (by norm_num) (sideLength_pos r).le)
      exact
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by unfold biasScale sideLength; positivity) ha _) (by positivity)

/-- The weak-channel zero-label limit requires both the summable all-order envelope
and the vanishing fixed-size terms. The envelope by itself is insufficient. -/
theorem cubeW_zero_tendsto (u : ℕ → ℝ) {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : a₀ < 1)
    (henv : ∀ᶠ r in atTop, 0 ≤ u r ∧ biasScale r (u r) ≤ a₀)
    (hall :
      ∀ᶠ r in atTop,
        ∀ k : ℕ,
          0 < k →
            (relationCount (cubeLabel r) 0 k : ℝ) ≤ (192 * Real.exp 1 * sideLength r) ^ k)
    (hfixed : ∀ j, Tendsto (fun r => weightedCount (cubeLabel r) 0 (u r) j) atTop (𝓝 0)) :
    Tendsto (fun r => cubeW r 0 (u r)) atTop (𝓝 0) :=
  by
  have hs : Summable (fun j : ℕ => a₀ ^ (j + 1)) := by
    simpa [pow_succ] using (summable_geometric_of_lt_one ha₀ ha₁).mul_right a₀
  have ht :=
    tendsto_tsum_of_dominated_convergence hs (g := fun _ => (0 : ℝ)) hfixed
      (by
        filter_upwards [henv, hall] with r hr hc
        intro j
        rw [Real.norm_eq_abs, abs_of_nonneg (weightedCount_nonneg _ _ hr.1 _)]
        unfold weightedCount
        calc
          _ ≤ (192 * Real.exp 1 * sideLength r) ^ (j + 1) * u r ^ (j + 1) :=
            mul_le_mul_of_nonneg_right (hc _ (Nat.succ_pos _)) (pow_nonneg hr.1 _)
          _ = biasScale r (u r) ^ (j + 1) := by simp only [biasScale, mul_pow]
          _ ≤ _ :=
            pow_le_pow_left₀ (by unfold biasScale sideLength; positivity [hr.1]) hr.2 _)
  simpa only [cubeW, ambientW_eq_tsum_weightedCount, tsum_zero] using ht

/--
Under the manuscript's nonzero-target count, the marked weighted sum vanishes
at inverse side length.
-/
theorem cubeW_marked_tendsto (u : ℕ → ℝ) (b : RF) {a₀ : ℝ} (ha₁ : a₀ < 1)
    (henv : ∀ᶠ r in atTop, 0 ≤ u r ∧ biasScale r (u r) ≤ a₀)
    (hcount :
      ∀ᶠ r in atTop,
        ∀ k : ℕ,
          0 < k →
            (relationCount (cubeLabel r) b k : ℝ) ≤
              (16 * k / sideLength r) * (192 * Real.exp 1 * sideLength r) ^ k) :
    Tendsto (fun r => cubeW r b (u r)) atTop (𝓝 0) :=
  by
  have hd : Tendsto (fun r => (16 : ℝ) / sideLength r * (a₀ / (1 - a₀) ^ 2)) atTop (𝓝 0) :=
    by
    rw [show
        (fun r => (16 : ℝ) / sideLength r * (a₀ / (1 - a₀) ^ 2)) =
          (fun r => 16 * (sideLength r)⁻¹ * (a₀ / (1 - a₀) ^ 2))
        from funext fun r => by rw [div_eq_mul_inv (16 : ℝ) (sideLength r)]]
    simpa only [mul_zero, Function.comp_apply, zero_mul] using
      (((tendsto_const_nhds (x := (16 : ℝ))).mul
            (tendsto_inv_atTop_zero.comp cubeside_atTop)).mul
        (tendsto_const_nhds (x := a₀ / (1 - a₀) ^ 2)))
  exact
    squeeze_zero' (henv.mono fun r hr => cubeW_nonneg r b hr.1)
      (by
        filter_upwards [henv, hcount] with r hr hc
        exact cubeW_marked_le r b hr.1 hr.2 ha₁ hc)
      hd

end
end U1.Chi
