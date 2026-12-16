/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Semiring

/-! A polynomial choice of width absorbs the entropy, rounding, and correction costs. -/

public section

namespace FPPLattice

private theorem corTube_rpow_neg_nat {δ : ℝ} (hδ : 0 ≤ δ) (D : ℕ) :
    δ ^ (-(D : ℝ)) = (δ ^ D)⁻¹ := by rw [Real.rpow_neg hδ, Real.rpow_natCast]

/-- At scale `m = ceil((10 V)^2 δ^{-3})`, both entropy and rounding errors fit within
`δ / 10`, and the entire width requirement is polynomial. -/
theorem corTube_exists_scale {V W : ℝ} (hV : 1 ≤ V) (hW : 1 ≤ W) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {δ h : ℝ}, 0 < δ → δ ≤ 1 → C * δ ^ (-4 : ℝ) ≤ h →
      ∃ m : ℕ, 0 < m ∧ V / (m : ℝ) ≤ δ / 10 ∧ V / Real.sqrt m ≤ δ / 10 ∧
        W * m ≤ δ * h := by
  let A := (10 * V) ^ 2
  have hA : 1 ≤ A := by dsimp [A]; nlinarith only [hV, sq_nonneg (V - 1)]
  refine ⟨(A + 1) * W, (le_mul_of_one_le_left (by linarith only [hW]) (by linarith only [hA] : 1 ≤ A
  + 1)).trans' hW, ?_⟩
  intro δ h hδ hδ₁ hh
  let m := ⌈A / δ ^ (3 : ℕ)⌉₊
  have hceil : A / δ ^ (3 : ℕ) ≤ (m : ℝ) := Nat.le_ceil _
  have hcube : (0 : ℝ) < δ ^ (3 : ℕ) := pow_pos hδ _
  have hcube₁ : δ ^ (3 : ℕ) ≤ 1 := pow_le_one₀ hδ.le hδ₁
  have hm₁ : (1 : ℝ) ≤ m := hA.trans ((le_div_self (by linarith only [hA]) hcube hcube₁).trans
  hceil)
  have hm : 0 < m := by exact_mod_cast (show (0 : ℝ) < m by linarith only [hm₁])
  have hmA : A ≤ m * δ ^ (2 : ℕ) := by
    have h := (div_le_iff₀ hcube).mp hceil
    have h' := mul_le_mul_of_nonneg_left hδ₁ (show 0 ≤ (m : ℝ) * δ ^ (2 : ℕ) by positivity)
    nlinarith only [h, h']
  have hroot : 1 ≤ Real.sqrt m := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hm₁
  have hrootSq := Real.sq_sqrt (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  have hroot_le : Real.sqrt m ≤ m := by
    nlinarith only [hrootSq, mul_nonneg (show 0 ≤ Real.sqrt m - 1 by linarith only [hroot])
      (Real.sqrt_nonneg (m : ℝ))]
  have hmul : 10 * V ≤ Real.sqrt m * δ := by
    have hsq : (10 * V) ^ 2 ≤ (Real.sqrt m * δ) ^ 2 := by
      simpa only [mul_pow, hrootSq, A] using hmA
    exact (sq_le_sq₀ (by linarith only [hV]) (by positivity)).mp hsq
  have hε : V / Real.sqrt m ≤ δ / 10 := by
    apply (div_le_iff₀ (by linarith only [hroot])).mpr
    linarith only [hmul]
  refine ⟨m, hm, (div_le_div_of_nonneg_left (by linarith only [hV])
    (by linarith only [hroot]) hroot_le).trans hε, hε, ?_⟩
  have hceil' : (m : ℝ) ≤ A / δ ^ (3 : ℕ) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hbound : (m : ℝ) ≤ (A + 1) / δ ^ (3 : ℕ) := by
    refine hceil'.trans ?_
    have h1 : (1 : ℝ) ≤ 1 / δ ^ (3 : ℕ) :=
      (le_div_iff₀ hcube).mpr (by simpa only [one_mul] using hcube₁)
    rw [add_div]
    exact add_le_add_right h1 _
  rw [show (-4 : ℝ) = -(↑(4 : ℕ) : ℝ) by norm_num,
    corTube_rpow_neg_nat hδ.le] at hh
  calc W * (m : ℝ) ≤ W * ((A + 1) / δ ^ (3 : ℕ)) :=
        mul_le_mul_of_nonneg_left hbound (by linarith only [hW])
    _ = δ * ((A + 1) * W * (δ ^ (4 : ℕ))⁻¹) := by field_simp
    _ ≤ δ * h := mul_le_mul_of_nonneg_left hh hδ.le

end FPPLattice
