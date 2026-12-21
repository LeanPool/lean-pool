/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.TriangleLocalError

/-! # Face Center Expansion -/

@[expose] public section

namespace U1.OpenFace
open Finset
noncomputable section

/-- Each of at most two monomial families in the binary expansion of y^n. -/
abbrev CenterIndex (n : ℕ) :=
  Fin (n / 2 + 1) × Bool

/-- Horizontal exponent of a surviving translated local-center summand. -/
def centerI {n : ℕ} (q : CenterIndex n) : ℕ :=
  q.1.val + if q.2 then 1 else 0

/-- Vertical exponent of a surviving translated local-center summand. -/
def centerJ {n : ℕ} (q : CenterIndex n) : ℕ :=
  n / 2 - q.1.val

/-- Use a scalar counting coefficient before reduction modulo 2, so no parity assumptions
on the ordinary radius enter the decomposition. -/
def centerMultiplicity {n : ℕ} (q : CenterIndex n) : ℕ :=
  if q.2 && decide (n % 2 = 0) then 0 else (n / 2).choose q.1.val

theorem center_index_count (n : ℕ) : Fintype.card (CenterIndex n) ≤ 2 * (n + 1) :=
  by
  simp only [CenterIndex, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

theorem center_index_bounds (n R : ℕ) (h : n ≤ R) (q : CenterIndex n) :
    centerI q ≤ R / 2 + 1 ∧ centerJ q ≤ R / 2 + 1 :=
  by
  have hq := q.1.isLt
  unfold centerI centerJ
  split <;> omega

variable {K : Type*} [Field K] [χ : CharP K 2]

omit χ in
theorem y_squared (x : K) : yVar x ^ 2 = x + zVar x :=
  by
  unfold yVar zVar
  ring_nf

omit χ in
/-- Exact two-family Laurent-label expansion used to split the center target into
translated local sub-bits. It does not require the radius to be a dyadic scale. -/
theorem center_label_expansion (x : K) (n : ℕ) :
    yVar x ^ n =
      ∑ q : CenterIndex n,
        (centerMultiplicity q : K) * (x ^ (centerI q) * (zVar x) ^ (centerJ q)) :=
  by
  let g (k : ℕ) := x ^ k * (zVar x) ^ (n / 2 - k) * ((n / 2).choose k : K)
  let h := if n % 2 = 0 then (1 : K) else x + 1
  have hterm (k : Fin (n / 2 + 1)) :
    (∑ b : Bool,
        (centerMultiplicity (k, b) : K) *
          (x ^ (centerI (k, b)) * (zVar x) ^ (centerJ (k, b)))) =
      g k.val * h :=
    by
    rw [Fintype.sum_bool]
    by_cases hh : n % 2 = 0 <;>
        simp [centerMultiplicity, centerI, centerJ, g, h, hh, pow_succ] <;>
      ring
  rw [Fintype.sum_prod_type]
  simp only [hterm, ← sum_mul]
  rw [Fin.sum_univ_eq_sum_range]
  have H : ∑ k ∈ range (n / 2 + 1), g k = (x + zVar x) ^ (n / 2) := (add_pow _ _ _).symm
  rw [H, ← y_squared]
  have hn : n = 2 * (n / 2) + n % 2 := by omega
  have htail : yVar x ^ (n % 2) = h :=
    by
    rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h₀ | h₁
    · simp [h, h₀]
    · simp [h, h₁, yVar]
  calc
    _ = yVar x ^ (2 * (n / 2) + n % 2) := congrArg (fun j : ℕ => yVar x ^ j) hn
    _ = _ := by rw [pow_add, pow_mul, htail]

omit χ in
theorem center_label_with_residual (x : K) (R r : ℕ) (hr : r ≤ R) :
    yVar x ^ R =
      ∑ q : CenterIndex (R - r),
        (centerMultiplicity q : K) *
          (x ^ (centerI q) * (zVar x) ^ (centerJ q) * yVar x ^ r) :=
  by
  have h : R = R - r + r := by omega
  calc
    _ = yVar x ^ (R - r) * yVar x ^ r := by rw [← pow_add, ← h]
    _ = _ := by
      rw [center_label_expansion, Finset.sum_mul]; apply sum_congr rfl; intro q _
      ring

/-- Exact XOR identity: one central clean bit equals the sum of the translated local
target bits weighted by the genuine mod-two coefficients. -/
theorem center_bit_expansion (ell : U1.Chi.RF →+ Bit) (R r : ℕ) (hr : r ≤ R) :
    ell (yVar (RatFunc.X : U1.Chi.RF) ^ R) =
      ∑ q : CenterIndex (R - r),
        (centerMultiplicity q : Bit) *
          ell
            ((RatFunc.X : U1.Chi.RF) ^ (centerI q) * (zVar RatFunc.X) ^ (centerJ q) *
              yVar RatFunc.X ^ r) :=
  by
  rw [center_label_with_residual _ R r hr, map_sum]
  apply sum_congr rfl
  intro q _
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

end
end U1.OpenFace
