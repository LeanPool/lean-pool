/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.FiniteKLSupport
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Rational Grid Law
-/

@[expose] public section

namespace Agafonov.LetterDistribution
open scoped BigOperators
noncomputable section

/-- Sum of the positive integer weights assigned by a grid point. -/
def gridTotal {b N : ℕ} (j : Fin b → Fin (N + 1)) : ℕ := ∑ a, ((j a).val + 1)

theorem gridTotal_pos {b N : ℕ} (hb : 0 < b) (j : Fin b → Fin (N + 1)) :
    0 < gridTotal j := by
  exact Finset.sum_pos (fun a _ => Nat.succ_pos _) ⟨⟨0, hb⟩, Finset.mem_univ _⟩

/-- A finite family of strictly positive rational laws, indexed by bounded
integer vectors. Its normalization is retained exactly. -/
def rationalGridLaw {b : ℕ} (hb : 0 < b) (N : ℕ) (j : Fin b → Fin (N + 1)) :
    LetterDistribution b where
  prob a := ((j a).val + 1 : ℕ) / (gridTotal j : ℝ)
  nonneg a := by positivity
  sum_eq_one := by
    rw [← Finset.sum_div, ← Nat.cast_sum]
    exact div_self (ne_of_gt (by exact_mod_cast gridTotal_pos hb j))

theorem rationalGridLaw_fullSupport {b : ℕ} (hb : 0 < b) (N : ℕ)
    (j : Fin b → Fin (N + 1)) : (rationalGridLaw hb N j).FullSupport := by
  intro a
  exact div_pos (by positivity) (by exact_mod_cast gridTotal_pos hb j)

theorem rationalGridLaw_rational {b : ℕ} (hb : 0 < b) (N : ℕ)
    (j : Fin b → Fin (N + 1)) (a : Fin b) :
    ∃ r : ℚ, (r : ℝ) = (rationalGridLaw hb N j).prob a := by
  refine ⟨((j a).val + 1 : ℕ) / (gridTotal j : ℚ), ?_⟩
  simp [rationalGridLaw]

/-- Choose grid coordinates from a letter law by rounding its masses. -/
def gridIndex {b : ℕ} (μ : LetterDistribution b) (N : ℕ) : Fin b → Fin (N+1) :=
  fun a => ⟨⌊(N : ℝ) * μ.prob a⌋₊, by
    have h : (N : ℝ) * μ.prob a ≤ N := by
      simpa using mul_le_mul_of_nonneg_left (μ.prob_le_one a) (Nat.cast_nonneg N)
    have hf : ⌊(N : ℝ) * μ.prob a⌋₊ ≤ N := by
      simpa using Nat.floor_mono h
    omega⟩

theorem gridTotal_gridIndex_le {b : ℕ} (μ : LetterDistribution b) (N : ℕ) :
    (gridTotal (μ.gridIndex N) : ℝ) ≤ N + b := by
  have hp (a : Fin b) : ((μ.gridIndex N a).val + 1 : ℕ) ≤
      (N : ℝ) * μ.prob a + 1 := by
    simp only [gridIndex, Nat.cast_add, Nat.cast_one]
    have h := Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (μ.nonneg a))
    linarith
  have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hp a)
  unfold gridTotal
  rw [Nat.cast_sum]
  simpa only [Finset.sum_add_distrib,
    ← Finset.mul_sum, μ.sum_eq_one, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h

theorem rationalGridLaw_lower {b : ℕ} (hb : 0 < b) (μ : LetterDistribution b)
    (N : ℕ) (hN : 0 < N) (a : Fin b) :
    (N : ℝ) * μ.prob a / (N+b) ≤ (rationalGridLaw hb N (μ.gridIndex N)).prob a := by
  have hnum : (N : ℝ) * μ.prob a ≤ ((μ.gridIndex N a).val + 1 : ℕ) := by
    simpa only [gridIndex, Nat.cast_add, Nat.cast_one] using
      (Nat.lt_floor_add_one ((N : ℝ) * μ.prob a)).le
  have htot : (0 : ℝ) < gridTotal (μ.gridIndex N) := by
    exact_mod_cast gridTotal_pos hb (μ.gridIndex N)
  change _ ≤ (((μ.gridIndex N a).val + 1 : ℕ) : ℝ) / gridTotal (μ.gridIndex N)
  calc
    _ ≤ (((μ.gridIndex N a).val + 1 : ℕ) : ℝ) / (N+b) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) htot (μ.gridTotal_gridIndex_le N)

end
end Agafonov.LetterDistribution
