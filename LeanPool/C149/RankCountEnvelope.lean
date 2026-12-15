/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# DRE43 rank-count envelope

This module proves the scalar finite-rank counting part of Proposition 43.4.
The counts are natural numbers. The scalar coefficients are real numbers.
No matrix decomposition, threshold integration, compact-profile equality, or
physical realization is assumed or concluded here.

A plane with zero, one, or two label-1 directions contributes at most
`beta * A`, `S`, or `alpha * A`, respectively. The two exact defect identities
below give the sharp count envelope once `(alpha + beta) * A <= 2 * S`.
-/

@[expose] public section

namespace C149DRE43RankCount

noncomputable section

/-- The unnormalized sum for the three possible plane counts. -/
def planeValue (n0 n1 n2 : ℕ) (alpha beta A S : ℝ) : ℝ :=
  (n0 : ℝ) * beta * A + (n1 : ℝ) * S + (n2 : ℝ) * alpha * A

/-- The normalized envelope in the stratum `j <= N`. -/
def lowEnvelope (N j : ℕ) (beta A S : ℝ) : ℝ :=
  (((N : ℝ) - (j : ℝ)) * beta * A + (j : ℝ) * S) / (N : ℝ)

/-- The normalized envelope in the stratum `N <= j <= 2 * N`. -/
def highEnvelope (N j : ℕ) (alpha A S : ℝ) : ℝ :=
  ((2 * (N : ℝ) - (j : ℝ)) * S + ((j : ℝ) - (N : ℝ)) * alpha * A) /
    (N : ℝ)

/-- The two rank strata of DRE43 equation (43.9), with natural rank `j`. -/
def rankEnvelope (N j : ℕ) (alpha beta A S : ℝ) : ℝ :=
  if j <= N then lowEnvelope N j beta A S else highEnvelope N j alpha A S

/-- Feasible plane counts automatically constrain the rank to `0 <= j <= 2N`. -/
theorem rank_le_twice
    {N j n0 n1 n2 : ℕ}
    (hcount : n0 + n1 + n2 = N)
    (hrank : n1 + 2 * n2 = j) :
    j <= 2 * N := by
  omega

/-- Exact low-rank defect identity; it is valid before imposing `j <= N`. -/
theorem low_defect_identity
    {N j n0 n1 n2 : ℕ} (alpha beta A S : ℝ)
    (hcount : n0 + n1 + n2 = N)
    (hrank : n1 + 2 * n2 = j) :
    planeValue n0 n1 n2 alpha beta A S =
      ((N : ℝ) - (j : ℝ)) * beta * A + (j : ℝ) * S +
        (n2 : ℝ) * ((alpha + beta) * A - 2 * S) := by
  have hcountR : (n0 : ℝ) + (n1 : ℝ) + (n2 : ℝ) = (N : ℝ) := by
    exact_mod_cast hcount
  have hrankR : (n1 : ℝ) + 2 * (n2 : ℝ) = (j : ℝ) := by
    exact_mod_cast hrank
  have h0 : (n0 : ℝ) = (N : ℝ) - (j : ℝ) + (n2 : ℝ) := by
    linarith
  have h1 : (n1 : ℝ) = (j : ℝ) - 2 * (n2 : ℝ) := by
    linarith
  unfold planeValue
  rw [h0, h1]
  ring

/-- Exact high-rank defect identity; it is valid before imposing `N <= j`. -/
theorem high_defect_identity
    {N j n0 n1 n2 : ℕ} (alpha beta A S : ℝ)
    (hcount : n0 + n1 + n2 = N)
    (hrank : n1 + 2 * n2 = j) :
    planeValue n0 n1 n2 alpha beta A S =
      (2 * (N : ℝ) - (j : ℝ)) * S + ((j : ℝ) - (N : ℝ)) * alpha * A +
        (n0 : ℝ) * ((alpha + beta) * A - 2 * S) := by
  have hcountR : (n0 : ℝ) + (n1 : ℝ) + (n2 : ℝ) = (N : ℝ) := by
    exact_mod_cast hcount
  have hrankR : (n1 : ℝ) + 2 * (n2 : ℝ) = (j : ℝ) := by
    exact_mod_cast hrank
  have h2 : (n2 : ℝ) = (j : ℝ) - (N : ℝ) + (n0 : ℝ) := by
    linarith
  have h1 : (n1 : ℝ) = 2 * (N : ℝ) - (j : ℝ) - 2 * (n0 : ℝ) := by
    linarith
  unfold planeValue
  rw [h1, h2]
  ring

/-- The low-stratum inequality from the nonpositive exact defect. -/
theorem plane_value_le_low
    {N j n0 n1 n2 : ℕ} (alpha beta A S : ℝ)
    (hN : 0 < N) (_hjN : j <= N)
    (hcount : n0 + n1 + n2 = N)
    (hrank : n1 + 2 * n2 = j)
    (hgap : (alpha + beta) * A <= 2 * S) :
    planeValue n0 n1 n2 alpha beta A S / (N : ℝ) <=
      lowEnvelope N j beta A S := by
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [low_defect_identity alpha beta A S hcount hrank]
  unfold lowEnvelope
  apply (div_le_div_iff_of_pos_right hNR).2
  exact add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n2) (sub_nonpos.mpr hgap))

/-- The high-stratum inequality from the nonpositive exact defect. -/
theorem plane_value_le_high
    {N j n0 n1 n2 : ℕ} (alpha beta A S : ℝ)
    (hN : 0 < N) (_hNj : N <= j)
    (hcount : n0 + n1 + n2 = N)
    (hrank : n1 + 2 * n2 = j)
    (hgap : (alpha + beta) * A <= 2 * S) :
    planeValue n0 n1 n2 alpha beta A S / (N : ℝ) <=
      highEnvelope N j alpha A S := by
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [high_defect_identity alpha beta A S hcount hrank]
  unfold highEnvelope
  apply (div_le_div_iff_of_pos_right hNR).2
  exact add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n0) (sub_nonpos.mpr hgap))

/-- Sharp upper envelope for every feasible natural rank. -/
theorem plane_value_le_rank_envelope
    {N j n0 n1 n2 : ℕ} (alpha beta A S : ℝ)
    (hN : 0 < N)
    (hcount : n0 + n1 + n2 = N)
    (hrank : n1 + 2 * n2 = j)
    (hgap : (alpha + beta) * A <= 2 * S) :
    planeValue n0 n1 n2 alpha beta A S / (N : ℝ) <=
      rankEnvelope N j alpha beta A S := by
  by_cases hjN : j <= N
  · simpa only [rankEnvelope, ite_eq_left hjN] using
      plane_value_le_low alpha beta A S hN hjN hcount hrank hgap
  · have hNj : N <= j := by omega
    simpa only [rankEnvelope, ite_eq_right hjN] using
      plane_value_le_high alpha beta A S hN hNj hcount hrank hgap

/-- The exact excess of the high-stratum envelope over the full-rank value. -/
theorem high_minus_full_identity
    {N j : ℕ} (alpha A S : ℝ) (hN : 0 < N) :
    highEnvelope N j alpha A S - S =
      ((j : ℝ) - (N : ℝ)) * (alpha * A - S) / (N : ℝ) := by
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  unfold highEnvelope
  (field_simp [hNR]; ring)

/-- Ranks at least `N` cannot improve the `N`-rank support envelope. -/
theorem high_envelope_le_full
    {N j : ℕ} (alpha A S : ℝ)
    (hN : 0 < N) (hNj : N <= j) (hS : alpha * A <= S) :
    highEnvelope N j alpha A S <= S := by
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hNjR : (N : ℝ) <= (j : ℝ) := by exact_mod_cast hNj
  have hdefect : highEnvelope N j alpha A S - S <= 0 := by
    rw [high_minus_full_identity alpha A S hN]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hNjR) (sub_nonpos.mpr hS))
      (le_of_lt hNR)
  exact sub_nonpos.mp hdefect

/-- At `j=N`, both source strata have the common value `S`. -/
theorem rank_envelope_at_full
    {N : ℕ} (alpha beta A S : ℝ) (hN : 0 < N) :
    rankEnvelope N N alpha beta A S = S := by
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  simp only [rankEnvelope, le_refl, ite_true, lowEnvelope, sub_self, zero_mul,
    zero_add]
  field_simp [hNR]

/-- The common piecewise envelope is also dominated at every rank `j>=N`. -/
theorem rank_envelope_le_full
    {N j : ℕ} (alpha beta A S : ℝ)
    (hN : 0 < N) (hNj : N <= j) (hS : alpha * A <= S) :
    rankEnvelope N j alpha beta A S <=
      rankEnvelope N N alpha beta A S := by
  rw [rank_envelope_at_full alpha beta A S hN]
  by_cases hjN : j <= N
  · have hj : j = N := Nat.le_antisymm hjN hNj
    subst j
    exact le_of_eq (rank_envelope_at_full alpha beta A S hN)
  · simpa only [rankEnvelope, ite_eq_right hjN] using
      high_envelope_le_full alpha A S hN hNj hS

/-- Exact feasible equality counts in the lower stratum. -/
theorem sharp_counts_low
    {N j : ℕ} (alpha beta A S : ℝ) (_hN : 0 < N) (hjN : j <= N) :
    ∃ n0 n1 n2 : ℕ,
      n0 + n1 + n2 = N ∧ n1 + 2 * n2 = j ∧
        planeValue n0 n1 n2 alpha beta A S / (N : ℝ) =
          lowEnvelope N j beta A S := by
  refine ⟨N - j, j, 0, ?_, ?_, ?_⟩
  · omega
  · omega
  · simp [planeValue, lowEnvelope, Nat.cast_sub hjN]

/-- Exact feasible equality counts in the upper stratum. -/
theorem sharp_counts_high
    {N j : ℕ} (alpha beta A S : ℝ) (_hN : 0 < N)
    (hNj : N <= j) (hjTwoN : j <= 2 * N) :
    ∃ n0 n1 n2 : ℕ,
      n0 + n1 + n2 = N ∧ n1 + 2 * n2 = j ∧
        planeValue n0 n1 n2 alpha beta A S / (N : ℝ) =
          highEnvelope N j alpha A S := by
  refine ⟨0, 2 * N - j, j - N, ?_, ?_, ?_⟩
  · omega
  · omega
  · simp [planeValue, highEnvelope, Nat.cast_sub hjTwoN, Nat.cast_sub hNj]

/-- Every natural rank in `[0,2N]` has counts attaining its envelope. -/
theorem sharp_counts_rank_envelope
    {N j : ℕ} (alpha beta A S : ℝ) (hN : 0 < N) (hjTwoN : j <= 2 * N) :
    ∃ n0 n1 n2 : ℕ,
      n0 + n1 + n2 = N ∧ n1 + 2 * n2 = j ∧
        planeValue n0 n1 n2 alpha beta A S / (N : ℝ) =
          rankEnvelope N j alpha beta A S := by
  by_cases hjN : j <= N
  · simpa only [rankEnvelope, ite_eq_left hjN] using sharp_counts_low alpha beta A S hN hjN
  · have hNj : N <= j := by omega
    simpa only [rankEnvelope, ite_eq_right hjN] using
      sharp_counts_high alpha beta A S hN hNj hjTwoN

/--
The arithmetic interface of Proposition 43.4: an attained sharp count bound,
with the exact scalar premises used by the source. It asserts no matrix or
physical realization of these counts.
-/
theorem sharp_rank_count_envelope
    {N j : ℕ} (alpha beta A S : ℝ)
    (hN : 0 < N) (hjTwoN : j <= 2 * N) (_hA : 0 <= A)
    (hgap : (alpha + beta) * A <= 2 * S) :
    (∀ n0 n1 n2 : ℕ, n0 + n1 + n2 = N → n1 + 2 * n2 = j →
      planeValue n0 n1 n2 alpha beta A S / (N : ℝ) <=
        rankEnvelope N j alpha beta A S) ∧
    (∃ n0 n1 n2 : ℕ, n0 + n1 + n2 = N ∧ n1 + 2 * n2 = j ∧
      planeValue n0 n1 n2 alpha beta A S / (N : ℝ) =
        rankEnvelope N j alpha beta A S) := by
  constructor
  · intro n0 n1 n2 hcount hrank
    exact plane_value_le_rank_envelope alpha beta A S hN hcount hrank hgap
  · exact sharp_counts_rank_envelope alpha beta A S hN hjTwoN


end

end C149DRE43RankCount
