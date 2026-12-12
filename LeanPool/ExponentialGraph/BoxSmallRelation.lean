/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import LeanPool.ExponentialGraph.SmallRelation
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Polynomial.Basic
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
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Basify

/-! # Bounded integral relations in the first dependent monomial box -/

@[expose] public section
namespace ExponentialGraph
open Matrix Finset MvPolynomial

/-- In coordinates, the tangent rank on the evaluation kernel is at least
 the size of the preceding independent box. -/
theorem exists_tangent_rank {n k : ℕ} (γ : AlgebraicTuple n)
    (hα : ∀ j : Fin n, coordinate γ (Sum.inr j) ≠ 0)
    (hsmall : LinearIndependent ℚ (boxMonomial (k := k) γ))
    (hlarge : ¬LinearIndependent ℚ (boxMonomial (k := k + 1) γ)) :
    let E := (aeval (coordinate γ)).toLinearMap.comp (fromBox (n := n) (k := 2 * k))
    ∃ i : Fin n, Fintype.card (BoxExponents n k) ≤ Module.finrank ℚ
      ((((aeval (coordinate γ)).toLinearMap.comp (tangentLin i)).comp
        (fromBox (n := n) (k := 2 * k))).domRestrict E.ker).range := by
  classical
  dsimp only
  obtain ⟨P, i, _, hP, hli⟩ := independent_tangent_multiples γ hα hsmall hlarge
  let Q (e : BoxExponents n k) := P * monomial (boxExponent e) (1 : ℚ)
  let E := (aeval (coordinate γ)).toLinearMap.comp (fromBox (n := n) (k := 2 * k))
  let T := ((aeval (coordinate γ)).toLinearMap.comp (tangentLin i)).comp
    (fromBox (n := n) (k := 2 * k))
  let c (e : BoxExponents n k) : BoxExponents n (2 * k) → ℚ := fun d ↦ (Q e).coeff (boxExponent d)
  have hr (e : BoxExponents n k) : fromBox (c e) = Q e := fromBox_coeff (hP e).1
  have hE (e : BoxExponents n k) : c e ∈ E.ker := by
    change aeval (coordinate γ) (fromBox (c e)) = 0
    rw [hr]
    exact (hP e).2
  let v (e : BoxExponents n k) : (T.domRestrict E.ker).range :=
    ⟨T (c e), ⟨⟨c e, hE e⟩, rfl⟩⟩
  have hv (e : BoxExponents n k) : (v e : tupleField γ) = aeval (coordinate γ) (tangent i
    (Q e)) := by
    change aeval (coordinate γ) (tangent i (fromBox (c e))) = _
    rw [hr]
  have hcomp : (fun e ↦ ((T.domRestrict E.ker).range.subtype) (v e)) =
      (fun e ↦ aeval (coordinate γ) (tangent i (Q e))) := funext hv
  exact ⟨i, (LinearIndependent.of_comp (f := (T.domRestrict E.ker).range.subtype)
    (hcomp ▸ hli)).fintype_card_le_finrank⟩

/-- The radius bound after the arithmetic estimates, before absorbing the
 elementary numerical terms into a constant depending only on `n`. -/
theorem exists_bounded_box_relation {n k : ℕ} (γ : AlgebraicTuple n) (hk : 1 ≤ k)
    (hα : ∀ j : Fin n, coordinate γ (Sum.inr j) ≠ 0)
    (hsmall : LinearIndependent ℚ (boxMonomial (k := k) γ))
    (hlarge : ¬LinearIndependent ℚ (boxMonomial (k := k + 1) γ)) :
    let N := Fintype.card (BoxExponents n (2 * k))
    let B := (2 : ℝ) ^ (2 * n) * (Real.log N + Real.log (2 * N + 1) +
      (2 * (k : ℝ)) * ∑ j, NumberField.absLogHeight₁ (γ j : ℂ))
    ∃ (c : BoxExponents n (2 * k) → ℤ) (i : Fin n),
      aeval (coordinate γ) (fromBox (fun j ↦ (c j : ℚ))) = 0 ∧
      aeval (coordinate γ) (tangent i (fromBox (fun j ↦ (c j : ℚ)))) ≠ 0 ∧
      ∀ j, |(c j : ℝ)| ≤ Real.exp B := by
  classical
  dsimp only
  let J := BoxExponents n (2 * k)
  let N := Fintype.card J
  let t := Fintype.card (BoxExponents n k)
  have ht : 0 < t := by
    change 0 < Fintype.card (BoxExponents n k)
    rw [card_boxExponents]
    exact pow_pos (by omega) _
  let j₀ : J := fun _ ↦ ⟨0, by omega⟩
  let : Nonempty J := ⟨j₀⟩
  let E := (aeval (coordinate γ)).toLinearMap.comp (fromBox (n := n) (k := 2 * k))
  obtain ⟨i, hi⟩ := exists_tangent_rank γ hα hsmall hlarge
  let T := ((aeval (coordinate γ)).toLinearMap.comp (tangentLin i)).comp
    (fromBox (n := n) (k := 2 * k))
  obtain ⟨r, b, A, hb, hA, hu⟩ := exists_integral_presentation (boxMonomial (k := 2 * k) γ)
  obtain ⟨p, _, hmax⟩ := Finset.exists_max_image (univ : Finset (Fin r → J))
    (fun p ↦ (A.submatrix id p).det.natAbs) Finset.univ_nonempty
  have hmax' (p' : Fin r → J) := hmax p' (Finset.mem_univ p')
  have hp : (A.submatrix id p).det ≠ 0 := by
    intro hz
    obtain ⟨d, hd⟩ := exists_minors_sum_eq_one A hA
    have hz' (p' : Fin r → J) : (A.submatrix id p').det = 0 := by
      have h := hmax' p'
      rw [hz, Int.natAbs_zero, Nat.le_zero, Int.natAbs_eq_zero] at h
      exact h
    simp [hz'] at hd
  obtain ⟨c, hc, hd, hrad⟩ := exists_integral_relation_from_presentation (t := t) ht A hA b hb
    (boxMonomial γ) hu E T (eval_fromBox γ) hi p hp hmax'
  refine ⟨c, i, hc, hd, fun j ↦ (hrad j).trans ?_⟩
  let H := (A.submatrix id p).det.natAbs
  have hHp : (0 : ℝ) < H := by
    change (0 : ℝ) < ((A.submatrix id p).det.natAbs : ℝ)
    exact_mod_cast Int.natAbs_pos.mpr hp
  have hNp : 0 < N := Fintype.card_pos
  have hp' : Function.Injective p := by
    intro a b hab
    by_contra hne
    apply hp
    exact Matrix.det_zero_of_column_eq hne (fun i ↦ congrArg (A i) hab)
  have hrN : r ≤ N := by simpa [N] using Fintype.card_le_of_injective p hp'
  have hm := log_maximal_eval_minor_le (coordinate γ) (fun (j : J) (v : Vars n) ↦ (j v : ℕ)) (2 * k)
    (fun j v ↦ (j v).isLt.le) b hb A hA (fun j ↦ by simpa only [boxMonomial] using hu j) p hp hmax'
  simp only [Fintype.card_fin, logHeight_coordinate_eq, Nat.cast_mul, Nat.cast_ofNat] at hm
  have hdeg : (0 : ℝ) < tupleDegree γ := by exact_mod_cast tupleDegree_pos γ
  change Real.log (H : ℝ) ≤ Real.log (r.factorial : ℝ) + (r : ℝ) * (2 * (k : ℝ)) *
    (∑ v, (tupleDegree γ : ℝ) * NumberField.absLogHeight₁ (γ v : ℂ)) / (tupleDegree γ : ℝ) at hm
  rw [← Finset.mul_sum] at hm
  have hcancel : (r : ℝ) * (2 * (k : ℝ)) * ((tupleDegree γ : ℝ) *
       (∑ v, NumberField.absLogHeight₁ (γ v : ℂ))) / (tupleDegree γ : ℝ) =
      (r : ℝ) * (2 * (k : ℝ)) * ∑ v, NumberField.absLogHeight₁ (γ v : ℂ) := by
    field_simp
  rw [hcancel] at hm
  have hfact : Real.log (r.factorial : ℝ) ≤ (r : ℝ) * Real.log N := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast (Nat.factorial_le_pow r).trans (Nat.pow_le_pow_left hrN _)
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNp
  have hNratio : (r : ℝ) / t ≤ (2 : ℝ) ^ (2 * n) := by
    apply (div_le_iff₀ htR).mpr
    have he : N = 2 ^ (2 * n) * t := by
      change Fintype.card (BoxExponents n (2 * k)) = _
      rw [card_boxExponents, mul_pow, show t = k ^ (2 * n) from card_boxExponents n k]
    exact_mod_cast hrN.trans_eq he
  have hz (v : Vars n) : 0 ≤ NumberField.absLogHeight₁ (γ v : ℂ) := by
    rw [← mul_nonneg_iff_of_pos_left hdeg, ← logHeight_coordinate_eq]
    exact Height.zero_le_logHeight₁ _
  have hb₀ : 0 ≤ Real.log (N : ℝ) + Real.log (2 * (N : ℝ) + 1) +
      (2 * (k : ℝ)) * ∑ v, NumberField.absLogHeight₁ (γ v : ℂ) := by
    exact add_nonneg (add_nonneg (Real.log_nonneg (by exact_mod_cast hNp))
      (Real.log_nonneg (by linarith only [hNR]))) (mul_nonneg (by positivity) (Finset.sum_nonneg
        fun v _ ↦ hz v))
  change (((H * (2 * N + 1) ^ r : ℕ) : ℝ) ^ (1 / (t : ℝ))) ≤ _
  push_cast
  rw [Real.rpow_def_of_pos (mul_pos hHp (by positivity)), Real.exp_le_exp,
    Real.log_mul hHp.ne' (by positivity), Real.log_pow, mul_one_div]
  calc
    _ ≤ ((r : ℝ) * (Real.log (N : ℝ) + Real.log (2 * (N : ℝ) + 1) +
        (2 * (k : ℝ)) * ∑ v, NumberField.absLogHeight₁ (γ v : ℂ))) / t := by
      apply div_le_div_of_nonneg_right _ htR.le
      linarith only [hm, hfact]
    _ = (r : ℝ) / t * _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hNratio hb₀

end ExponentialGraph
