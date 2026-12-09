/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.FSD.StatementsDLLM
public import Mathlib.Data.Fin.Basic

/-!
# Uniform bit windows of a complete row cycle

Dai, Lathrop, Lutz and Mayordomo (2004), Theorems 6.2 and 6.3.
Among all `a`-bit row numbers, a specified window of `k` bits leaves
exactly `a - k` bits free. Adding a multiple of `2 ^ a` to the row
number preserves every tested bit below `a`.
-/

@[expose] public section



namespace Agafonov.FSD

open scoped BigOperators

private theorem encodeBit_injective : Function.Injective encodeBit := by
  intro a b h
  cases a <;> cases b <;> simp [encodeBit] at h ⊢

private def encodedBits (k : ℕ) (q : Fin (2 ^ k)) : Fin k → Fin 2 :=
  fun j => encodeBit (q.val.testBit j)

private theorem encodedBits_bijective (k : ℕ) : Function.Bijective (encodedBits k) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by simp⟩
  intro a b h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < k
  · exact encodeBit_injective (congrFun h ⟨j, hj⟩)
  · have hpow : (2 : ℕ) ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (a.isLt.trans_le hpow),
      Nat.testBit_lt_two_pow (b.isLt.trans_le hpow)]

private theorem row_window_observes_middle (c k i : ℕ)
    (p : (Fin (2 ^ c) × Fin (2 ^ k)) × Fin (2 ^ i)) (j : Fin k) :
    (2 ^ i * (2 ^ k * p.1.1.val + p.1.2.val) + p.2.val).testBit (i + j.val) =
      p.1.2.val.testBit j.val := by
  rw [Nat.testBit_two_pow_mul_add _ p.2.isLt, ite_eq_right (by omega),
    Nat.add_sub_cancel_left, Nat.testBit_two_pow_mul_add _ p.1.2.isLt,
    ite_eq_left j.isLt]

private theorem row_window_middle_sum (c k i : ℕ) (u : Fin k → Fin 2) :
    (∑ p : (Fin (2 ^ c) × Fin (2 ^ k)) × Fin (2 ^ i),
      (if encodedBits k p.1.2 = u then (1 : ℝ) else 0)) =
      (2 : ℝ) ^ (c + i) := by
  classical
  obtain ⟨v, hv⟩ := (encodedBits_bijective k).2 u
  have he (q : Fin (2 ^ k)) : encodedBits k q = u ↔ q = v :=
    ⟨fun h => (encodedBits_bijective k).1 (h.trans hv.symm), fun h => h.symm ▸ hv⟩
  simp_rw [he]
  rw [Fintype.sum_prod_type]
  have hf (p : Fin (2 ^ c) × Fin (2 ^ k)) :
      (∑ _ : Fin (2 ^ i), (if p.2 = v then (1 : ℝ) else 0)) =
        if p.2 = v then (2 : ℝ) ^ i else 0 := by
    by_cases hp : p.2 = v <;> simp [hp]
  simp_rw [hf]
  rw [Fintype.sum_prod_type]
  have hs : (∑ q : Fin (2 ^ k), if q = v then (2 : ℝ) ^ i else 0) = (2 : ℝ) ^ i := by
    rw [Finset.sum_eq_single v]
    · rw [ite_eq_left rfl]
    · intro q _ hq
      rw [ite_eq_right hq]
    · simp
  simp [hs, pow_add, nsmul_eq_mul]

/-- The number of row indices realizing a specified data-lane window. -/
theorem spectrum_row_window_sum (a i k : ℕ) (hi : i + k ≤ a) (u : Fin k → Fin 2) :
    (∑ q : Fin (2 ^ a),
      (if (fun j : Fin k => encodeBit (q.val.testBit (i + j.val))) = u then (1 : ℝ) else 0)) =
      (2 : ℝ) ^ a * ((2 : ℝ) ^ k)⁻¹ := by
  classical
  let c := a - (i + k)
  have hc : c + k + i = a := by dsimp [c]; omega
  have hmul : ((2 : ℕ) ^ c * 2 ^ k) * 2 ^ i = 2 ^ a := by
    rw [← pow_add, ← pow_add, hc]
  let e : ((Fin (2 ^ c) × Fin (2 ^ k)) × Fin (2 ^ i)) ≃ Fin (2 ^ a) :=
    (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans (finProdFinEquiv.trans (finCongr hmul))
  have he (p : (Fin (2 ^ c) × Fin (2 ^ k)) × Fin (2 ^ i)) :
      (fun j : Fin k => encodeBit ((e p).val.testBit (i + j.val))) = encodedBits k p.1.2 := by
    funext j
    change encodeBit ((p.2.val + 2 ^ i * (p.1.2.val + 2 ^ k * p.1.1.val)).testBit
      (i + j.val)) = _
    rw [Nat.add_comm p.2.val, Nat.add_comm p.1.2.val, row_window_observes_middle]
    rfl
  calc
    _ = ∑ p : (Fin (2 ^ c) × Fin (2 ^ k)) × Fin (2 ^ i),
        (if encodedBits k p.1.2 = u then (1 : ℝ) else 0) := by
      refine (Fintype.sum_equiv e _ _ (fun p => ?_)).symm
      rw [he]
    _ = (2 : ℝ) ^ (c + i) := row_window_middle_sum c k i u
    _ = (2 : ℝ) ^ a * ((2 : ℝ) ^ k)⁻¹ := by
      conv_rhs => rw [← hc]
      rw [Nat.add_right_comm c k i, pow_add (2 : ℝ) (c + i) k, mul_assoc,
        mul_inv_cancel₀ (by positivity), mul_one]

end Agafonov.FSD
