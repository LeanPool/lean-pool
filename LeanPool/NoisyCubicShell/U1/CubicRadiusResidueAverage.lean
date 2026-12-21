/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Data.ZMod.Basic

/-! # Cubic Radius Residue Average -/

@[expose] public section

open Finset Filter
open scoped Topology

namespace U1.N5

/-- Sample the first N+1 ordinary positive radii with equal weights. -/
noncomputable def radiusAverage (g : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ r ∈ range (N + 1), g (r + 1)) / (N + 1 : ℝ)

private theorem sum_residue_period (m : ℕ) [NeZero m] (g : ZMod m → ℝ) :
    (∑ r ∈ range m, g ((r + 1 : ℕ) : ZMod m)) = ∑ a, g a :=
  by
  rw [← Fin.sum_univ_eq_sum_range]
  let e : Fin m ≃ ZMod m := (ZMod.finEquiv m).toEquiv.trans (Equiv.addRight 1)
  have he (r : Fin m) : e r = ((r.val + 1 : ℕ) : ZMod m) :=
    by
    have h : (ZMod.finEquiv m) r = (r.val : ZMod m) := by
      cases m with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ m =>
        apply Fin.ext
        change r.val = ((r.val : ZMod (m + 1))).val
        rw [ZMod.val_natCast_of_lt r.isLt]
    change (ZMod.finEquiv m) r + 1 = _
    rw [Nat.cast_succ, h]
  simpa only [he] using e.sum_comp g

private theorem sum_residue_blocks (m : ℕ) [NeZero m] (g : ZMod m → ℝ) (q : ℕ) :
    (∑ r ∈ range (m * q), g ((r + 1 : ℕ) : ZMod m)) = q * ∑ a, g a := by
  induction q with
  | zero => simp
  | succ q
    ih =>
    have htail :
      (∑ r ∈ range m, g ((m * q + r + 1 : ℕ) : ZMod m)) =
        ∑ r ∈ range m, g ((r + 1 : ℕ) : ZMod m) :=
      by
      apply sum_congr rfl
      intro r _
      congr 1
      simp [Nat.cast_add, Nat.cast_mul]
    rw [Nat.mul_succ, sum_range_add, ih, htail, sum_residue_period, Nat.cast_succ, add_mul,
      one_mul]

/-- Ordinary positive radii are equidistributed in any fixed nonzero residue modulus. -/
theorem radiusAverage_zmod_tendsto (m : ℕ) [NeZero m] (g : ZMod m → ℝ) :
    Tendsto (radiusAverage fun r => g (r : ZMod m)) atTop (𝓝 ((∑ a, g a) / (m : ℝ))) := by
  classical
  let A : ℝ := (∑ a, g a) / (m : ℝ)
  let C : ℝ := ∑ a : ZMod m, |g a - A|
  have hC : 0 ≤ C := sum_nonneg fun _ _ => abs_nonneg _
  have hbound (a : ZMod m) : |g a - A| ≤ C :=
    single_le_sum (fun b _ => abs_nonneg (g b - A)) (mem_univ a)
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hsum : ∑ a : ZMod m, (g a - A) = 0 :=
    by
    rw [sum_sub_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    dsimp [A]
    field_simp
    ring
  have hlimit : Tendsto (fun N : ℕ => (m * C) / (N + 1 : ℝ)) atTop (𝓝 0) :=
    by
    have h :=
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).comp
        (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_apply, Nat.cast_add, Nat.cast_one, div_eq_mul_inv,
      mul_zero] using h.const_mul ((m : ℝ) * C)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hlimit
  let q := (N + 1) / m
  let t := (N + 1) % m
  have hqt : N + 1 = m * q + t := by
    simpa only [q, t, add_comm] using (Nat.mod_add_div (N + 1) m).symm
  have ht : t ≤ m := (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m))).le
  have hcenter :
    radiusAverage (fun r => g (r : ZMod m)) N - A =
      (∑ r ∈ range (N + 1), (g ((r + 1 : ℕ) : ZMod m) - A)) / (N + 1 : ℝ) :=
    by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_succ, sub_div]
    unfold radiusAverage
    field_simp
  have hblocks : (∑ r ∈ range (m * q), (g ((r + 1 : ℕ) : ZMod m) - A)) = 0 :=
    by
    change (∑ r ∈ range (m * q), (fun a => g a - A) ((r + 1 : ℕ) : ZMod m)) = 0
    rw [sum_residue_blocks m (fun a => g a - A) q, hsum, mul_zero]
  rw [hcenter, hqt, sum_range_add, hblocks, zero_add, Real.norm_eq_abs, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < N + 1)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∑ _r ∈ range t, C := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => hbound _)
    _ = (t : ℝ) * C := by simp [nsmul_eq_mul]
    _ ≤ (m : ℝ) * C := mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hC

end U1.N5
