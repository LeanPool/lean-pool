/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.WalkBlock

/-! A one-scale volume bound precludes small block variance in all directions. -/

@[expose] public noncomputable section
namespace BGT.Walks

/-- Exponent for the first walk length in the entropy argument. -/
def entropyScaleExponent : ℕ := 1200

/-- Exponent for the endpoint walk length in the entropy argument. -/
def entropyEndpointExponent : ℕ := entropyScaleExponent + 1

/-- Exponent for the block length in the entropy argument. -/
def entropyBlockExponent : ℕ := 512

open Finset
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {P : Law G}

theorem diffusion_impossible {L u m : ℕ} (hm : 0 < m) (eL : L = 2 ^ m)
    (hu : 1048576 ≤ u) (ul : u ≤ L)
    (unit : 1 ∈ P.dom) (sym : P.Symm)
    (vol : (P.dom ^ (L ^ entropyEndpointExponent)).card ≤ L ^ u)
    {q : G → ℝ} {F : G → G → ℝ}
    (rad : Radial P (2 * L ^ entropyEndpointExponent) L q)
    (diffuse : Blocks P (L ^ entropyEndpointExponent) (L ^ entropyBlockExponent) L (((L : ℝ) ^
        5000)⁻¹) (2 / ((u :
        ℝ) ^ 2)) q F) :
    False := by
  have up : 0 < (u : ℝ) := Nat.cast_pos.mpr (by omega)
  have ul' : (u : ℝ) ≤ L := Nat.cast_le.mpr ul
  have lp : 0 < L := by omega
  have lg : 1048576 ≤ (u : ℝ) := by exact_mod_cast hu
  have lo : 1 ≤ (L : ℝ) := by linarith
  have le : 1 ≤ L := lp
  have endeq : L ^ entropyScaleExponent * 2 ^ m = L ^ entropyEndpointExponent := by
    calc
      _ = L ^ entropyScaleExponent * L := congrArg (L ^ entropyScaleExponent * ·) eL.symm
      _ = _ := (pow_succ L entropyScaleExponent).symm
  have cap : (((P.walk (L ^ entropyScaleExponent * 2 ^ m)).dom.card) : ℝ) ≤ Real.exp (m * (u : ℝ))
      := by
    rw [P.walk_dom, endeq]
    refine (Nat.cast_le.mpr vol).trans ?_
    have e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
    rw [Nat.cast_pow, eL, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← Nat.cast_mul,
      ← mul_one (↑(m * u) : ℝ), Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by norm_num) e _
  obtain ⟨i, hi, h⟩ := P.entropy_scale hm cap
  let n := L ^ entropyScaleExponent * 2 ^ i
  have eq : n = (L ^ 688 * 2 ^ i) * L ^ entropyBlockExponent := by
    unfold n
    rw [mul_right_comm (L ^ 688), ← pow_add]
    rfl
  have low : (L : ℝ) ^ entropyScaleExponent ≤ n := by
    exact_mod_cast (Nat.le_mul_of_pos_right (L ^ entropyScaleExponent) (by positivity : 0 < 2 ^ i))
  have high : n ≤ L ^ entropyEndpointExponent := by
    rw [← endeq]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hi.le)
  have np : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) low
  have sm : 512 ^ 2 * (u : ℝ) * (2 / (u : ℝ) ^ 2) ≤ 1 := by field_simp; linarith
  have big : (L : ℝ) ^ 2 ≤ n := (pow_le_pow_right₀ lo (by decide : 2 ≤
      entropyScaleExponent)).trans low
  have tiny : 512 * (u : ℝ) * ((↑(L ^ entropyBlockExponent : ℕ) : ℝ) * L) ≤ Real.sqrt n := by
    rw [Nat.cast_pow]
    apply Real.le_sqrt_of_sq_le
    refine le_trans ?_ low
    calc
      _ ≤ ((L : ℝ) * L * (L ^ entropyBlockExponent * (L : ℝ))) ^ 2 := by gcongr; linarith
      _ = (L : ℝ) ^ ((entropyBlockExponent + 3) * 2) := by
        rw [pow_mul, pow_add]
        ring
      _ ≤ _ := pow_le_pow_right₀ lo (by decide)
  have drift : 512 * Real.sqrt n * (((L : ℝ) ^ 5000)⁻¹) ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    have hi' : (n : ℝ) ≤ (L : ℝ) ^ entropyEndpointExponent := by exact_mod_cast high
    have sn : Real.sqrt n ≤ (n : ℝ) := by
      apply (Real.sqrt_le_iff).mpr
      exact ⟨np.le, le_self_pow₀ ((one_le_pow₀ lo).trans big) (by decide)⟩
    calc
      _ ≤ (L : ℝ) * L ^ entropyEndpointExponent :=
        mul_le_mul (by linarith) (sn.trans hi') (Real.sqrt_nonneg _) (by positivity)
      _ = (L : ℝ) ^ (entropyEndpointExponent + 1) := (pow_succ' _ _).symm
      _ ≤ _ := pow_le_pow_right₀ lo (by decide)
  exact not_lt_of_ge h (diffuse.gain unit sym rad up sm eq np high big tiny drift)

end BGT.Walks
