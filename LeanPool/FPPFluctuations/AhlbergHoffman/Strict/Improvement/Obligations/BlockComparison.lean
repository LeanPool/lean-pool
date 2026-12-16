/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Cap

/-!
# A deterministic comparison inequality for the block price

Source: Part V, Section 9.4. A generic deterministic inequality: for a finite family of real numbers
`Z_i`
(`i ∈ I`, at most `K = b + a₁` of them), a real `U`, a cutoff `M > 0` and `Q ≥ 0`,
`min (∑ Z_i, U) ≤ ∑ w_M(Z_i) + 1_{U > M} ∑ Z_i⁺ 1_{Z_i > M} + (1 + K Q) M ∑ 1_{Z_i > M}`,
with `w_M = capClip Q M` (`Core/Cap.lean`). The paper's three cases: all `Z_i ≤ M` (lower clipping
only raises the
terms, `w_M(z) ≥ z` for `z ≤ M`); some `Z_i > M` and `U > M` (`Z_i = w_M(Z_i) + (Z_i - M) ≤ w_M(Z_i)
+ Z_i⁺` for
`Z_i > M`); some `Z_i > M` and `U ≤ M` (`min ≤ U ≤ M` while every clipped cost is at least `-Q M`
and the last term
is at least `(1 + K Q) M`). Only `0 < M` and `0 ≤ Q` are needed (the paper has `M ≥ T > 0`, `Q ≥
1`).
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement

/-- The three-case comparison for the cheaper of the primary sum and the alternative (Part V,
Section 9.4).
-/
theorem blockComparison {ι : Type} (I : Finset ι) (Z : ι → ℝ) (U Q M : ℝ) (K : ℕ)
    (hK : I.card ≤ K) (hQ : 0 ≤ Q) (hM : 0 < M) :
    min (∑ i ∈ I, Z i) U ≤
      ∑ i ∈ I, capClip Q M (Z i) +
        (if M < U then ∑ i ∈ I, (if M < Z i then max (Z i) 0 else 0) else 0) +
        (1 + (K : ℝ) * Q) * M * ∑ i ∈ I, (if M < Z i then (1 : ℝ) else 0) := by
  classical
  have hcount : 0 ≤ ∑ i ∈ I, (if M < Z i then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  have hfactor : 0 ≤ (1 + (K : ℝ) * Q) * M :=
    mul_nonneg (by positivity) hM.le
  have herror : 0 ≤ (1 + (K : ℝ) * Q) * M *
      ∑ i ∈ I, (if M < Z i then (1 : ℝ) else 0) := mul_nonneg hfactor hcount
  have htail : 0 ≤ (if M < U then
      ∑ i ∈ I, (if M < Z i then max (Z i) 0 else 0) else 0) := by
    split_ifs
    · refine Finset.sum_nonneg fun i _ => ?_
      split_ifs
      · exact le_max_right _ _
      · exact le_rfl
    · rfl
  by_cases hex : ∃ i ∈ I, M < Z i
  · by_cases hU : M < U
    · have hsum : ∑ i ∈ I, Z i ≤ ∑ i ∈ I, capClip Q M (Z i) +
          ∑ i ∈ I, (if M < Z i then max (Z i) 0 else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro i _
        rw [capClip_eq_clamp hQ hM.le]
        by_cases hi : M < Z i
        · rw [ite_eq_left hi, min_eq_right hi.le]
          have hc : 0 ≤ max (-(Q * M)) M := hM.le.trans (le_max_right _ _)
          exact (le_max_left (Z i) 0).trans (le_add_of_nonneg_left hc)
        · rw [ite_eq_right hi, min_eq_left (le_of_not_gt hi), add_zero]
          exact le_max_right _ _
      rw [ite_eq_left hU]
      exact (min_le_left _ _).trans (hsum.trans (le_add_of_nonneg_right herror))
    · obtain ⟨i, hi, hZi⟩ := hex
      have hone : (1 : ℝ) ≤ ∑ j ∈ I, (if M < Z j then (1 : ℝ) else 0) := by
        calc
          (1 : ℝ) = (if M < Z i then (1 : ℝ) else 0) := (ite_eq_left hZi).symm
          _ ≤ _ := Finset.single_le_sum (f := fun j => if M < Z j then (1 : ℝ) else 0)
            (fun j _ => by split_ifs <;> positivity) hi
      have hlarge := mul_le_mul_of_nonneg_left hone hfactor
      have hclip : -(K : ℝ) * (Q * M) ≤ ∑ j ∈ I, capClip Q M (Z j) := by
        have hs := Finset.sum_le_sum (s := I)
          (fun j _ => (capClip_mem_Icc hQ hM.le (Z j)).1)
        have hk : (I.card : ℝ) ≤ K := by exact_mod_cast hK
        have hp := mul_le_mul_of_nonneg_right hk (mul_nonneg hQ hM.le)
        simp only [Finset.sum_const, nsmul_eq_mul] at hs
        linarith only [hs, hp]
      rw [ite_eq_right hU, add_zero]
      have hbound : M ≤ ∑ j ∈ I, capClip Q M (Z j) +
          (1 + (K : ℝ) * Q) * M *
            ∑ j ∈ I, (if M < Z j then (1 : ℝ) else 0) := by
        simp only [mul_one] at hlarge
        linarith only [hclip, hlarge]
      exact (min_le_right _ _).trans ((le_of_not_gt hU).trans hbound)
  · have hsum : ∑ i ∈ I, Z i ≤ ∑ i ∈ I, capClip Q M (Z i) := by
      apply Finset.sum_le_sum
      intro i hi
      have hz : Z i ≤ M := le_of_not_gt (fun h => hex ⟨i, hi, h⟩)
      rw [capClip_eq_clamp hQ hM.le, min_eq_left hz]
      exact le_max_right _ _
    exact (min_le_left _ _).trans
      (hsum.trans ((le_add_of_nonneg_right htail).trans (le_add_of_nonneg_right herror)))

end AhlbergHoffman.Strict.Improvement
