/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Paper.Interval
public import LeanPool.OrdinaryChowla.Reverse.Local
public import LeanPool.OrdinaryChowla.Paper.Lengths.Uniform
import Mathlib.Algebra.Order.Floor.Semifield

/-! # Comparing the real cube average with the native Gowers norm -/

public section
noncomputable section
open Filter ArithmeticFunction Chowla.Reverse
open scoped Topology

namespace OrdinaryChowla

/-- Both conventions count precisely the same signed-step cubes. -/
theorem intervalNorm_eq {s : ℕ} (hs : 0 < s) (H n : ℕ) :
    intervalNorm s H n = blockNorm s H n := by
  change ((∑' p : Chowla.Reverse.Cube s H, term p n) /
    Nat.card (Chowla.Reverse.Cube s H)) ^ (((2 ^ s : ℕ) : ℝ)⁻¹) = _
  rw [tsum_fintype, ← blockNorm_pow hs H n]
  exact Real.pow_rpow_inv_natCast (blockNorm_nonneg hs H n) (by positivity)

end OrdinaryChowla

namespace Chowla
open OrdinaryChowla

theorem intervalLocal_iff :
    (∀ s : ℕ, 2 ≤ s → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ H : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
        (∑ n ∈ Finset.Ico X (2 * X), intervalNorm s H n) / (X : ℝ) < ε) ↔
      LocalUniformity := by
  unfold LocalUniformity
  refine forall_congr' fun s => forall_congr' fun hs => ?_
  simp only [intervalNorm_eq (show 0 < s by omega), blockNorm]

theorem AllLengths.interval (ha : AllLengths) (s : ℕ) (hs : 2 ≤ s)
    (H : ℕ → ℕ) (hg : Tendsto H atTop atTop) (hle : ∀ᶠ X in atTop, H X ≤ X) :
    Tendsto (fun X : ℕ =>
      (∑ n ∈ Finset.Ico X (2 * X), intervalNorm s (H X) n) / (X : ℝ))
      atTop (𝓝 0) := by
  simp only [intervalNorm_eq (show 0 < s by omega), blockNorm]
  exact ha.tendsto hs H hg hle

/-! ## Real starting scales -/

open Finset

/-- Rounding the scale up can only enlarge the set of integer starts.
For large scales the denominator increases by at most a factor of two. -/
private theorem real_dyadic_mem {s H : ℕ} {x ε : ℝ} (hs : 2 ≤ s) (hx : 2⁻¹ ≤ x)
    (hε : 0 < ε) (h : dyadic ⌈x⌉₊ (blockNorm s H) < ε / 2) :
    (∑ n ∈ Ico ⌈x⌉₊ ⌈2 * x⌉₊, intervalNorm s H n) / x ∈ Set.Ico 0 ε := by
  have hs' : 0 < s := by omega
  have hx' : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hi : ⌈2 * x⌉₊ ≤ 2 * ⌈x⌉₊ := by simpa only [two_mul] using Nat.ceil_add_le x x
  simp only [intervalNorm_eq hs']
  refine ⟨div_nonneg (sum_nonneg fun n _ => blockNorm_nonneg hs' H n) hx'.le,
    (div_lt_iff₀ hx').mpr ?_⟩
  refine (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right hi)
    (fun n _ _ => blockNorm_nonneg hs' H n)).trans_lt ?_
  have hc : (0 : ℝ) < ⌈x⌉₊ := Nat.cast_pos.mpr (Nat.ceil_pos.mpr hx')
  refine ((div_lt_iff₀ hc).mp h).trans_le ?_
  exact (mul_le_mul_of_nonneg_left (Nat.ceil_le_two_mul hx) (half_pos hε).le).trans_eq
    (by rw [← mul_assoc, div_mul_cancel₀ ε two_ne_zero])

/-- The iterated local criterion with the scale tending to infinity through the reals. -/
theorem realIntervalLocal_iff :
    (∀ s : ℕ, 2 ≤ s → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ H : ℕ in atTop, ∀ᶠ x : ℝ in atTop,
        (∑ n ∈ Ico ⌈x⌉₊ ⌈2 * x⌉₊, intervalNorm s H n) / x < ε) ↔
      LocalUniformity := by
  constructor
  · intro h s hs ε hε
    filter_upwards [h s hs ε hε] with H hH
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually hH] with X hX
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul, Nat.ceil_natCast,
      Nat.ceil_natCast] at hX
    simpa only [intervalNorm_eq (show 0 < s by omega), blockNorm] using hX
  · intro h s hs ε hε
    filter_upwards [h s hs _ (half_pos hε)] with H hH
    filter_upwards [tendsto_nat_ceil_atTop.eventually hH, eventually_ge_atTop 2⁻¹] with x h hx
    exact (real_dyadic_mem (H := H) hs hx hε h).2

/-- At real starting scales the integer length may grow arbitrarily slowly. -/
theorem AllLengths.interval_real (ha : AllLengths) (s : ℕ) (hs : 2 ≤ s)
    (H : ℝ → ℕ) (hg : Tendsto H atTop atTop) (hle : ∀ᶠ x in atTop, (H x : ℝ) ≤ x) :
    Tendsto (fun x : ℝ =>
      (∑ n ∈ Ico ⌈x⌉₊ ⌈2 * x⌉₊, intervalNorm s (H x) n) / x) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨K, hK⟩ := ha s hs _ (half_pos hε)
  filter_upwards [hg.eventually (eventually_ge_atTop K), hle, eventually_ge_atTop 2⁻¹]
    with x hH hle' hx
  have hc : H x ≤ ⌈x⌉₊ := Nat.cast_le.mp (hle'.trans (Nat.le_ceil x))
  have h := real_dyadic_mem (H := H x) hs hx hε (hK _ _ hH hc)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h.1]
  exact h.2

end Chowla
