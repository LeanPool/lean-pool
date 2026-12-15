/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SamplingRows
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Signs of all factors at the prescribed sampling rows

Source: §2.3, lines 219–221; DAG node `G04B_SamplingSigns`.
Pair consecutive roots of R. An A midpoint makes exactly one pair negative,
whereas every pair is positive at every B sampling height.
-/

@[expose] public section

noncomputable section
namespace Hilbert16.SamplingData
open ChebyshevData

/-- Pair the consecutive roots in the exact polynomial R. -/
theorem R_eval_pairs (s : ℕ) (y : ℝ) :
    (R s).eval y = ∏ i : Fin s,
      ((y - level s ⟨2 * i.val, by omega⟩) *
        (y - level s ⟨2 * i.val + 1, by omega⟩)) := by
  classical
  simp only [R, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  let e : Fin s × Fin 2 ≃ Fin (2 * s) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm s 2))
  rw [← Fintype.prod_equiv e _ _ (fun _ ↦ rfl), Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fin.prod_univ_two]
  congr 2 <;> apply congrArg (level s) <;> apply Fin.ext <;>
    simp [e, finProdFinEquiv, Nat.add_comm]

/-- The source product is strictly negative on every A sampling row. -/
theorem R_at_d_negative (s : ℕ) (hs : 2 ≤ s) (i : Fin s) :
    (R s).eval (d s i) < 0 := by
  classical
  have hm := (heightControl s hs).2.2.2.2.2.2.2.1
  have hmid : level s ⟨2 * i.val, by omega⟩ < d s i ∧
      d s i < level s ⟨2 * i.val + 1, by omega⟩ := by
    have h := hm (show (⟨2 * i.val, by omega⟩ : Fin (2*s)) <
      ⟨2 * i.val + 1, by omega⟩ from by simp)
    dsimp [d]
    constructor <;> linarith
  rw [R_eval_pairs, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  apply mul_neg_of_neg_of_pos
  · exact mul_neg_of_pos_of_neg (sub_pos.mpr hmid.1) (sub_neg.mpr hmid.2)
  · apply Finset.prod_pos
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    rcases lt_or_gt_of_ne hji with hlt | hgt
    · have h0 := hm (show (⟨2*j.val, by omega⟩ : Fin (2*s)) <
        ⟨2*i.val, by omega⟩ from by change 2*j.val < 2*i.val; omega)
      have h1 := hm (show (⟨2*j.val+1, by omega⟩ : Fin (2*s)) <
        ⟨2*i.val, by omega⟩ from by change 2*j.val+1 < 2*i.val; omega)
      exact mul_pos (by linarith [hmid.1]) (by linarith [hmid.1])
    · have h0 := hm (show (⟨2*i.val+1, by omega⟩ : Fin (2*s)) <
        ⟨2*j.val, by omega⟩ from by change 2*i.val+1 < 2*j.val; omega)
      have h1 := hm (show (⟨2*i.val+1, by omega⟩ : Fin (2*s)) <
        ⟨2*j.val+1, by omega⟩ from by change 2*i.val+1 < 2*j.val+1; omega)
      exact mul_pos_of_neg_of_neg (by linarith [hmid.2]) (by linarith [hmid.2])

/-- The source product is strictly positive on every B sampling row, including
both exterior rows. The midpoint lies between two adjacent root pairs. -/
theorem R_at_e_positive (s : ℕ) (hs : 2 ≤ s) (i : Fin (s + 1)) :
    0 < (R s).eval (e s i) := by
  have hlev := (heightControl s hs).2.2.2.2.2.2.1
  have hm := (heightControl s hs).2.2.2.2.2.2.2.1
  rw [R_eval_pairs]
  apply Finset.prod_pos
  intro j _
  by_cases hi0 : i.val = 0
  · simp only [e, dite_eq_left hi0]
    apply mul_pos_of_neg_of_neg <;> linarith [(hlev ⟨2*j.val, by omega⟩).1,
      (hlev ⟨2*j.val+1, by omega⟩).1]
  by_cases his : i.val = s
  · simp only [e, dite_eq_right hi0, dite_eq_left his]
    apply mul_pos <;> linarith [(hlev ⟨2*j.val, by omega⟩).2,
      (hlev ⟨2*j.val+1, by omega⟩).2]
  have hmid : level s ⟨2*i.val-1, by omega⟩ < e s i ∧
      e s i < level s ⟨2*i.val, by omega⟩ := by
    have h := hm (show (⟨2*i.val-1, by omega⟩ : Fin (2*s)) <
      ⟨2*i.val, by omega⟩ from by change 2*i.val-1 < 2*i.val; omega)
    simp only [e, dite_eq_right hi0, dite_eq_right his]
    constructor <;> linarith
  by_cases hji : j.val < i.val
  · have h0 := hm.monotone (show (⟨2*j.val, by omega⟩ : Fin (2*s)) ≤
        ⟨2*i.val-1, by omega⟩ from by change 2*j.val ≤ 2*i.val-1; omega)
    have h1 := hm.monotone (show (⟨2*j.val+1, by omega⟩ : Fin (2*s)) ≤
        ⟨2*i.val-1, by omega⟩ from by change 2*j.val+1 ≤ 2*i.val-1; omega)
    exact mul_pos (by linarith [hmid.1]) (by linarith [hmid.1])
  · have h0 := hm.monotone (show (⟨2*i.val, by omega⟩ : Fin (2*s)) ≤
        ⟨2*j.val, by omega⟩ from by change 2*i.val ≤ 2*j.val; omega)
    have h1 := hm.monotone (show (⟨2*i.val, by omega⟩ : Fin (2*s)) ≤
        ⟨2*j.val+1, by omega⟩ from by change 2*i.val ≤ 2*j.val+1; omega)
    exact mul_pos_of_neg_of_neg (by linarith [hmid.2]) (by linarith [hmid.2])

/-- All samples have precisely their designated zero factor and strictly negative
inactive factors, as required by the source's sampling construction. -/
theorem sampling_signs (s : ℕ) (hs : 2 ≤ s) :
    (∀ p ∈ samplesA s, A s p = 0 ∧ B s p < 0 ∧ C p < 0) ∧
    (∀ p ∈ samplesB s, B s p = 0 ∧ A s p < 0 ∧ C p < 0) ∧
    (∀ p ∈ samplesC, C p = 0 ∧ A s p < 0 ∧ B s p < 0) := by
  have heps := (heightControl s hs).2.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · rintro p ⟨⟨i, hi⟩, ha⟩
    have hR := mul_neg_of_pos_of_neg heps (R_at_d_negative s hs i)
    have hb := (d_bounds s i).1
    refine ⟨ha, ?_, ?_⟩
    · dsimp [A] at ha
      dsimp [B, H]
      rw [hi] at ha ⊢
      linarith
    · dsimp [C, bottomLevel]
      rw [hi]
      linarith
  · rintro p ⟨⟨i, hi⟩, hb⟩
    have hR := mul_pos heps (R_at_e_positive s hs i)
    have he := (e_bounds s i).1
    refine ⟨hb, ?_, ?_⟩
    · dsimp [B, H] at hb
      dsimp [A]
      rw [hi] at hb ⊢
      linarith
    · dsimp [C, bottomLevel]
      rw [hi]
      linarith
  · intro p hp
    have hp' : p = (0, bottomLevel) := hp
    subst p
    have hq : q s 0 ≤ 1 / 4 :=
      ((chebyshev_levels s (by omega)).2.1 0 (by norm_num)).2
    have hH := (heightControl s hs).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    refine ⟨by simp [C], ?_, ?_⟩
    · dsimp [A, bottomLevel]; linarith
    · dsimp [B]; linarith

end Hilbert16.SamplingData
