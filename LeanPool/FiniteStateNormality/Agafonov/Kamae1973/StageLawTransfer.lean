/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.FiniteEmpiricalIntervals

/-!
# Transfer from prefix laws to a stage law

The empirical law on a nonempty interval is controlled by the laws at its two
endpoints.  The older endpoint need not be close to the target array: it is
compared through the newer empirical probability law, giving an absolute
`L¹` cost of at most two.  This is the endpoint-to-stage estimate in Kamae
(1973), Theorem 3, p. 139.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open scoped BigOperators

/-- Two positive-cutoff empirical laws are probability vectors, so inserting
one of them between an arbitrary target array and the other costs at most two
in finite `L¹`.  This is the repaired triangle step for the stage-law estimate
in Kamae (1973), Theorem 3, p. 139. -/
private theorem empiricalLaw_lOne_le_two_add {C : Type*}
    [Fintype C] [DecidableEq C]
    (x : ℕ → C) {M N L : ℕ} (hM : 0 < M) (hN : 0 < N)
    (q : (Fin L → C) → ℝ) :
    finiteLOne (empiricalLaw x M L) q ≤
      2 + finiteLOne (empiricalLaw x N L) q := by
  have hprob :
      finiteLOne (empiricalLaw x M L) (empiricalLaw x N L) ≤ 2 :=
    finiteLOne_le_two_of_probability
      (empiricalLaw x M L) (empiricalLaw x N L)
      (fun w => empiricalLaw_nonneg x M L w)
      (fun w => empiricalLaw_nonneg x N L w)
      (empiricalLaw_sum_eq_one x hM L)
      (empiricalLaw_sum_eq_one x hN L)
  have htriangle :=
    finiteLOne_triangle
      (empiricalLaw x M L) (empiricalLaw x N L) q
  linarith

/-- If the new endpoint law is accurate and the old prefix occupies only a
small fraction of the new endpoint, then the empirical law on the intervening
stage is accurate.  This is the exact prefix-to-stage transfer in Kamae
(1973), Theorem 3, p. 139. -/
theorem stageLaw_of_prefixLaws {C : Type*}
    [Fintype C] [DecidableEq C]
    (x : ℕ → C) {a N L : ℕ} (q : (Fin L → C) → ℝ)
    (haN : a < N)
    {β : ℝ} (hβ : 0 < β) (hβsmall : β ≤ 1 / 16)
    (hnew : finiteLOne (empiricalLaw x N L) q ≤ β / 8)
    (hratio : (a : ℝ) / (N : ℝ) ≤ β / 16) :
    finiteLOne (intervalEmpiricalLaw x a (N - a) L) q ≤ β := by
  by_cases haZero : a = 0
  · subst a
    have hzero :
        finiteLOne (intervalEmpiricalLaw x 0 N L) q ≤ β / 8 := by
      simpa [finiteLOne, intervalEmpiricalLaw, intervalWordCount,
        empiricalLaw] using hnew
    have hscale : β / 8 ≤ β := by
      linarith
    simpa using hzero.trans hscale
  · have haPos : 0 < a := Nat.pos_of_ne_zero haZero
    have hNPos : 0 < N := lt_of_le_of_lt (Nat.zero_le a) haN
    have hTPos : 0 < N - a := Nat.sub_pos_of_lt haN
    have haLe : a ≤ N := Nat.le_of_lt haN
    have hsum : a + (N - a) = N := by
      omega
    have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNPos
    have hTR : (0 : ℝ) < ((N - a : ℕ) : ℝ) :=
      Nat.cast_pos.mpr hTPos
    have hratioHalf :
        (a : ℝ) / (N : ℝ) ≤ (1 : ℝ) / 2 := by
      calc
        (a : ℝ) / (N : ℝ) ≤ β / 16 := hratio
        _ ≤ (1 : ℝ) / 2 := by
          linarith
    have haHalf :
        (a : ℝ) ≤ ((1 : ℝ) / 2) * (N : ℝ) :=
      (div_le_iff₀ hNR).1 hratioHalf
    have hNtwoT :
        (N : ℝ) ≤ 2 * ((N - a : ℕ) : ℝ) := by
      rw [Nat.cast_sub haLe]
      linarith
    have hNratio :
        (N : ℝ) / ((N - a : ℕ) : ℝ) ≤ 2 :=
      (div_le_iff₀ hTR).2 hNtwoT
    have hcross :
        (a : ℝ) * (N : ℝ) ≤
          ((2 : ℝ) * (a : ℝ)) * ((N - a : ℕ) : ℝ) := by
      calc
        (a : ℝ) * (N : ℝ) ≤
            (a : ℝ) * (2 * ((N - a : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hNtwoT (Nat.cast_nonneg a)
        _ = ((2 : ℝ) * (a : ℝ)) * ((N - a : ℕ) : ℝ) := by
          ring
    have hprefixRatio :
        (a : ℝ) / ((N - a : ℕ) : ℝ) ≤ β / 8 := by
      calc
        (a : ℝ) / ((N - a : ℕ) : ℝ) ≤
            ((2 : ℝ) * (a : ℝ)) / (N : ℝ) :=
          (div_le_div_iff₀ hTR hNR).2 hcross
        _ = 2 * ((a : ℝ) / (N : ℝ)) := by
          rw [mul_div_assoc]
        _ ≤ 2 * (β / 16) :=
          mul_le_mul_of_nonneg_left hratio (by norm_num)
        _ = β / 8 := by
          ring
    have hstage :=
      intervalLaw_lOne_le_of_endpoint_lOne
        (x := x) (n := L) (q := q) (a := a)
        (T := N - a) hTPos
    rw [hsum] at hstage
    have hold :=
      empiricalLaw_lOne_le_two_add
        (x := x) (M := a) (N := N) (L := L) haPos hNPos q
    have hnewNonneg :
        0 ≤ finiteLOne (empiricalLaw x N L) q :=
      finiteLOne_nonneg _ _
    have holdNonneg :
        0 ≤ finiteLOne (empiricalLaw x a L) q :=
      finiteLOne_nonneg _ _
    have hβeighthNonneg : 0 ≤ β / 8 := by
      linarith
    have holdThree :
        finiteLOne (empiricalLaw x a L) q ≤ 3 := by
      linarith
    have hfirst :
        (N : ℝ) / ((N - a : ℕ) : ℝ) *
            finiteLOne (empiricalLaw x N L) q ≤
          β / 4 := by
      calc
        (N : ℝ) / ((N - a : ℕ) : ℝ) *
              finiteLOne (empiricalLaw x N L) q ≤
            2 * finiteLOne (empiricalLaw x N L) q :=
          mul_le_mul_of_nonneg_right hNratio hnewNonneg
        _ ≤ 2 * (β / 8) :=
          mul_le_mul_of_nonneg_left hnew (by norm_num)
        _ = β / 4 := by
          ring
    have hsecond :
        (a : ℝ) / ((N - a : ℕ) : ℝ) *
            finiteLOne (empiricalLaw x a L) q ≤
          3 * β / 8 := by
      calc
        (a : ℝ) / ((N - a : ℕ) : ℝ) *
              finiteLOne (empiricalLaw x a L) q ≤
            (β / 8) * finiteLOne (empiricalLaw x a L) q :=
          mul_le_mul_of_nonneg_right hprefixRatio holdNonneg
        _ ≤ (β / 8) * 3 :=
          mul_le_mul_of_nonneg_left holdThree hβeighthNonneg
        _ = 3 * β / 8 := by
          ring
    calc
      finiteLOne (intervalEmpiricalLaw x a (N - a) L) q ≤
          (N : ℝ) / ((N - a : ℕ) : ℝ) *
              finiteLOne (empiricalLaw x N L) q +
            (a : ℝ) / ((N - a : ℕ) : ℝ) *
              finiteLOne (empiricalLaw x a L) q := hstage
      _ ≤ β / 4 + 3 * β / 8 := add_le_add hfirst hsecond
      _ ≤ β := by
        linarith

end Agafonov.Kamae1973
