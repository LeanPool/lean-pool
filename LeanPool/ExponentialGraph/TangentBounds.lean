/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import LeanPool.ExponentialGraph.PolynomialBounds
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.TypeStar

/-! # Bounds on the first and second tangent polynomials -/

public section
namespace ExponentialGraph
open MvPolynomial Finset

/-- Tangent differentiation can be presented as two terms per input monomial. -/
theorem tangent_monomialSum {n : ℕ} {J : Type*} [Fintype J]
    (i : Fin n) (e : J → Vars n →₀ ℕ) (c : J → ℂ) (a : ℕ) (he : ∀ j v, e j v ≤ a) :
    ∃ (f : J ⊕ J → Vars n →₀ ℕ) (b : J ⊕ J → ℂ),
      tangent i (monomialSum e c) = monomialSum f b ∧ (∀ j v, f j v ≤ a) ∧
      (∑ j, ‖b j‖) ≤ 2 * (a : ℝ) * ∑ j, ‖c j‖ := by
  classical
  let f : J ⊕ J → Vars n →₀ ℕ := Sum.elim (fun j ↦ e j - Finsupp.single (Sum.inl i) 1) e
  let b : J ⊕ J → ℂ := Sum.elim (fun j ↦ c j * (e j (Sum.inl i) : ℂ))
    (fun j ↦ (e j (Sum.inr i) : ℂ) * c j)
  refine ⟨f, b, ?_, ?_, ?_⟩
  · simp only [monomialSum, tangent_sum, tangent_monomial, Finset.sum_add_distrib,
      Fintype.sum_sum_type, f, b, Sum.elim_inl, Sum.elim_inr, MvPolynomial.smul_monomial,
      nsmul_eq_mul]
  · intro j v
    cases j with
    | inl j =>
      have hj : e j - Finsupp.single (Sum.inl i) 1 ≤ e j := tsub_le_self
      exact (hj v).trans (he j v)
    | inr j => exact he j v
  · have h (v : Vars n) : (∑ j, ‖c j‖ * (e j v : ℝ)) ≤ (∑ j, ‖c j‖) * a := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (by exact_mod_cast he j v)
        (norm_nonneg _)
    simp only [Fintype.sum_sum_type, b, Sum.elim_inl, Sum.elim_inr, norm_mul, Complex.norm_natCast]
    simp_rw [mul_comm ((↑(e _ (Sum.inr i))) : ℝ)]
    linarith only [h (Sum.inl i), h (Sum.inr i)]

/-- Common scalar controlling both difference estimates and the second derivative. -/
theorem integralBox_uniform_bounds {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    (c : BoxExponents n (2 * k) → ℤ) (i : Fin n) (T U : ℝ)
    (hT : 0 ≤ T) (hU : 1 ≤ U) (hc : ∀ j, |(c j : ℝ)| ≤ T)
    (z w : Vars n → ℂ) (hz : ∀ j, ‖z j‖ ≤ U) (hw : ∀ j, ‖w j‖ ≤ U)
    (δ : ℝ) (hδ : 0 ≤ δ) (hd : ∀ j, ‖z j - w j‖ ≤ δ) :
    let N := Fintype.card (BoxExponents n (2 * k))
    let a := 2 * k
    let m := 2 * n
    let L := (N : ℝ) * T * (2 * (a : ℝ)) ^ 2 * m * U ^ (a * m)
    ‖(integralBox ℂ c).eval z - (integralBox ℂ c).eval w‖ ≤ L * δ ∧
    ‖(tangent i (integralBox ℂ c)).eval z - (tangent i (integralBox ℂ c)).eval w‖ ≤ L * δ ∧
    ‖(tangent i (tangent i (integralBox ℂ c))).eval z‖ ≤ L := by
  classical
  dsimp only
  let J := BoxExponents n (2 * k)
  let a := 2 * k
  let m := 2 * n
  let N := Fintype.card J
  let b : J → ℂ := fun j ↦ c j
  have hcard : Fintype.card (Vars n) = m := by simp [m, two_mul]
  have ha : (1 : ℝ) ≤ a := by
    have h : 1 ≤ a := by dsimp [a]; omega
    exact_mod_cast h
  have hm : (1 : ℝ) ≤ m := by
    have h : 1 ≤ m := by dsimp [m]; omega
    exact_mod_cast h
  have he (j : J) (v : Vars n) : boxExponent j v ≤ a := by rw [boxExponent_apply]; exact
    (j v).isLt.le
  have hP : integralBox ℂ c = monomialSum boxExponent b := rfl
  obtain ⟨f, g, hQ, hf, hg⟩ := tangent_monomialSum i boxExponent b a he
  obtain ⟨f', g', hS, hf', hg'⟩ := tangent_monomialSum i f g a hf
  have hb : (∑ j, ‖b j‖) ≤ (N : ℝ) * T := by
    calc
      _ ≤ ∑ _j : J, T := by
        apply Finset.sum_le_sum
        intro j _
        simpa only [b, Complex.norm_intCast] using hc j
      _ = _ := by simp [N, nsmul_eq_mul]
  have hgs : (∑ j, ‖g j‖) ≤ 2 * (a : ℝ) * ((N : ℝ) * T) :=
    hg.trans (mul_le_mul_of_nonneg_left hb (by positivity))
  have hgs' : (∑ j, ‖g' j‖) ≤ (N : ℝ) * T * (2 * (a : ℝ)) ^ 2 := by
    refine hg'.trans ((mul_le_mul_of_nonneg_left hgs (by positivity)).trans_eq ?_)
    ring
  rw [hP, hQ, hS]
  have h₁ := norm_monomialSum_sub_le boxExponent b a he U hU z w hz hw δ hδ hd
  have h₂ := norm_monomialSum_sub_le f g a hf U hU z w hz hw δ hδ hd
  have h₃ := norm_monomialSum_le f' g' a hf' U hU z hz
  rw [hcard, Nat.cast_mul] at h₁ h₂
  rw [hcard] at h₃
  have ha₂ : (a : ℝ) ≤ (2 * (a : ℝ)) ^ 2 := by nlinarith only [ha, sq_nonneg ((a : ℝ) - 1)]
  have ha₃ : (2 * (a : ℝ)) * a ≤ (2 * (a : ℝ)) ^ 2 := by nlinarith only [sq_nonneg (a : ℝ)]
  refine ⟨h₁.trans ?_, h₂.trans ?_, h₃.trans ?_⟩
  · calc
      _ = (∑ j, ‖b j‖) * a * (m * U ^ (a * m) * δ) := by ring
      _ ≤ ((N : ℝ) * T) * (2 * (a : ℝ)) ^ 2 * (m * U ^ (a * m) * δ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hb ha₂ (by positivity) (by positivity))
          (by positivity)
      _ = _ := by ring
  · calc
      _ = (∑ j, ‖g j‖) * a * (m * U ^ (a * m) * δ) := by ring
      _ ≤ (2 * (a : ℝ) * ((N : ℝ) * T)) * a * (m * U ^ (a * m) * δ) := by gcongr
      _ = ((N : ℝ) * T) * ((2 * (a : ℝ)) * a) * (m * U ^ (a * m) * δ) := by ring
      _ ≤ ((N : ℝ) * T) * (2 * (a : ℝ)) ^ 2 * (m * U ^ (a * m) * δ) := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ ((N : ℝ) * T * (2 * (a : ℝ)) ^ 2) * U ^ (a * m) :=
        mul_le_mul_of_nonneg_right hgs' (by positivity)
      _ ≤ _ := by
        change _ ≤ ((N : ℝ) * T * (2 * (a : ℝ)) ^ 2) * m * U ^ (a * m)
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hm) (by positivity)

end ExponentialGraph
