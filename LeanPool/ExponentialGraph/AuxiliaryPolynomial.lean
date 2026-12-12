/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import LeanPool.ExponentialGraph.BoxSmallRelation
public import LeanPool.ExponentialGraph.IntegerEvaluationHeight
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Basify
import Mathlib.Tactic.TypeStar
import Mathlib.Tactic.Lemma

/-! # The quantitative auxiliary polynomial -/

@[expose] public section
namespace ExponentialGraph
open MvPolynomial Finset

/-- Integral coefficient vector interpreted as a polynomial over any ring. -/
noncomputable def integralBox {n k : ℕ} (R : Type*) [CommRing R]
    (c : BoxExponents n k → ℤ) : MvPolynomial (Vars n) R :=
  ∑ e, monomial (boxExponent e) (c e : R)

lemma map_integralBox {n k : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (c : BoxExponents n k → ℤ) :
    MvPolynomial.map f (integralBox R c) = integralBox S c := by
  simp only [integralBox, map_sum, map_monomial, map_intCast]

lemma map_tangent {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (i : Fin n) (P : MvPolynomial (Vars n) R) :
    MvPolynomial.map f (tangent i P) = tangent i (MvPolynomial.map f P) := by
  ext e
  simp only [coeff_map, coeff_tangent, map_add, map_mul, map_natCast, map_one]

lemma tangent_sum {n : ℕ} {R J : Type*} [CommRing R] (i : Fin n) (s : Finset J)
    (P : J → MvPolynomial (Vars n) R) : tangent i (∑ j ∈ s, P j) = ∑ j ∈ s, tangent i (P j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tangent]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, tangent_add, ih]

/-- The two exponent vectors produced by the tangent action on each input monomial. -/
noncomputable def tangentMonomialExponent {n : ℕ} {J : Type*} (i : Fin n) (e : J → Vars n →₀ ℕ) :
    J ⊕ J → Vars n →₀ ℕ :=
  Sum.elim (fun j ↦ e j - Finsupp.single (Sum.inl i) 1) e

/-- The coefficient factors in the two branches of the tangent action. -/
def tangentMonomialCoefficient {n : ℕ} {R J : Type*} [CommRing R] (i : Fin n)
    (e : J → Vars n →₀ ℕ) (c : J → R) : J ⊕ J → R :=
  Sum.elim (fun j ↦ c j * (e j (Sum.inl i) : R)) (fun j ↦ (e j (Sum.inr i) : R) * c j)

/-- The tangent action gives two terms per monomial and preserves exponent bounds. -/
theorem tangent_sum_monomial {n : ℕ} {R J : Type*} [CommRing R] [Fintype J]
    (i : Fin n) (e : J → Vars n →₀ ℕ) (c : J → R) (a : ℕ) (he : ∀ j v, e j v ≤ a) :
    tangent i (∑ j, monomial (e j) (c j)) =
        ∑ j, monomial (tangentMonomialExponent i e j) (tangentMonomialCoefficient i e c j) ∧
      ∀ j v, tangentMonomialExponent i e j v ≤ a := by
  constructor
  · simp only [tangent_sum, tangent_monomial, Finset.sum_add_distrib, Fintype.sum_sum_type,
      tangentMonomialExponent, tangentMonomialCoefficient, Sum.elim_inl, Sum.elim_inr,
      MvPolynomial.smul_monomial, nsmul_eq_mul]
  · intro j v
    cases j with
    | inl j =>
      have hj : e j - Finsupp.single (Sum.inl i) 1 ≤ e j := tsub_le_self
      exact (hj v).trans (he j v)
    | inr j => exact he j v

lemma integralBox_rat {n k : ℕ} (c : BoxExponents n k → ℤ) :
    integralBox ℚ c = fromBox (fun j ↦ (c j : ℚ)) := by
  change (∑ e, monomial (boxExponent e) (c e : ℚ)) =
    ∑ e, (c e : ℚ) • monomial (boxExponent e) (1 : ℚ)
  simp only [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

/-- A single constant bounds the coefficient radius and the derivative loss. -/
theorem exists_auxiliary_polynomial {n : ℕ} (hn : 0 < n) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (γ : AlgebraicTuple n) (k : ℕ) (M : ℝ),
    1 ≤ k → LinearIndependent ℚ (boxMonomial (k := k) γ) →
    (¬LinearIndependent ℚ (boxMonomial (k := k + 1) γ)) →
    (∀ j : Fin n, coordinate γ (Sum.inr j) ≠ 0) →
    (tupleDegree γ : ℝ) ≤ M → (tupleDegree γ : ℝ) * maxHeight γ ≤ M →
    ∃ (c : BoxExponents n (2 * k) → ℤ) (i : Fin n),
      (integralBox ℂ c).eval (fun j ↦ (γ j : ℂ)) = 0 ∧
      Real.exp (-C * k * M) ≤ ‖(tangent i (integralBox ℂ c)).eval (fun j ↦ (γ j : ℂ))‖ ∧
      ∀ j, |(c j : ℝ)| ≤ Real.exp (C * k * M / Fintype.card (BoxExponents n (2 * k))) := by
  classical
  let m := 2 * n
  let D : ℝ := (2 : ℝ) ^ m
  let B : ℝ := D * (6 * m + 3)
  let C : ℝ := D * (B + 6 * m + 6)
  have hD : 1 ≤ D := one_le_pow₀ (by norm_num)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC₀ : B + 6 * m + 6 ≤ C := by
    dsimp [C]
    exact le_mul_of_one_le_left (by positivity) hD
  have hC : 1 ≤ C := by linarith only [hC₀, hB, Nat.cast_nonneg (α := ℝ) m]
  refine ⟨C, hC, ?_⟩
  intro γ k M hk hsmall hlarge hα hd hM
  let J := BoxExponents n (2 * k)
  let N := Fintype.card J
  let d := tupleDegree γ
  have hd₀ : 0 < d := tupleDegree_pos γ
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd₀
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hM' : 1 ≤ M := (by exact_mod_cast hd₀ : (1 : ℝ) ≤ d).trans hd
  have hMd : (1 : ℝ) ≤ M / d := (le_div_iff₀ hdR).2 (by simpa only [one_mul] using hd)
  have hmax : maxHeight γ ≤ M / d := (le_div_iff₀ hdR).2 (by simpa only [mul_comm] using hM)
  obtain ⟨c, i, hc, hi, hcoeff⟩ := exists_bounded_box_relation γ hk hα hsmall hlarge
  have hNpos : 0 < N := by
    change 0 < Fintype.card (BoxExponents n (2 * k))
    rw [card_boxExponents]
    exact pow_pos (by omega) _
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  have hlogN : Real.log (N : ℝ) ≤ 2 * m * k := by
    change Real.log (Fintype.card (BoxExponents n (2 * k)) : ℝ) ≤ _
    rw [card_boxExponents, Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
    have hl := Real.log_le_sub_one_of_pos (show 0 < 2 * (k : ℝ) by positivity)
    have h' := mul_le_mul_of_nonneg_left hl (show (0 : ℝ) ≤ (2 * n : ℕ) by positivity)
    push_cast at h'
    push_cast
    nlinarith only [h', Nat.cast_nonneg (α := ℝ) n]
  have hlogN' : Real.log (2 * (N : ℝ) + 1) ≤ 2 * m * k + 3 := by
    have h := Real.log_le_log (show 0 < 2 * (N : ℝ) + 1 by positivity)
      (show 2 * (N : ℝ) + 1 ≤ 3 * N by linarith only [hN1])
    rw [Real.log_mul (by norm_num) (by positivity)] at h
    have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith only [h, h3, hlogN]
  have hsum : (∑ j : Vars n, NumberField.absLogHeight₁ (γ j : ℂ)) ≤ (m : ℝ) * (M / d) := by
    calc
      _ ≤ ∑ _j : Vars n, M / d := Finset.sum_le_sum fun j _ ↦ (absLogHeight_le_maxHeight γ
        j).trans hmax
      _ = _ := by simp [m, two_mul, nsmul_eq_mul]
  let W := Real.exp (B * k * (M / d))
  have hW : ∀ j : J, |(c j : ℝ)| ≤ W := by
    intro j
    refine (hcoeff j).trans (Real.exp_le_exp.mpr ?_)
    change D * (Real.log (N : ℝ) + Real.log (2 * (N : ℝ) + 1) +
      (2 * (k : ℝ)) * ∑ j, NumberField.absLogHeight₁ (γ j : ℂ)) ≤ _
    calc
      _ ≤ D * (2 * m * k + (2 * m * k + 3) + 2 * k * ((m : ℝ) * (M / d))) := by
        apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hD)
        exact add_le_add (add_le_add hlogN hlogN') (mul_le_mul_of_nonneg_left hsum (by positivity))
      _ ≤ _ := by
        have h1 := mul_le_mul_of_nonneg_left hMd (show (0 : ℝ) ≤ 4 * m * k by positivity)
        have h2 := mul_le_mul hkR hMd (by norm_num) (by positivity)
        change _ ≤ B * k * (M / d)
        rw [show B * k * (M / d) = D * ((6 * m + 3) * k * (M / d)) by dsimp [B]; ring]
        apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hD)
        nlinarith only [h1, h2]
  let K := tupleField γ
  let ι : K →+* ℂ := (tupleField γ).val.toRingHom
  let P := integralBox ℚ c
  have heval (Q : MvPolynomial (Vars n) ℚ) :
      ι (aeval (coordinate γ) Q) = (MvPolynomial.map (algebraMap ℚ ℂ) Q).eval (fun j ↦ (γ j : ℂ))
        := by
    rw [aeval_def, eval₂_comp_left, eval_map]
    rfl
  have hp0 : aeval (coordinate γ) P = 0 := by simpa only [P, integralBox_rat] using hc
  have hq0 : aeval (coordinate γ) (tangent i P) ≠ 0 := by simpa only [P, integralBox_rat] using hi
  refine ⟨c, i, ?_, ?_, ?_⟩
  · rw [← map_integralBox (algebraMap ℚ ℂ) c, ← heval, hp0, map_zero]
  · let f := tangentMonomialExponent i (boxExponent (n := n) (k := 2 * k))
    let a := tangentMonomialCoefficient i boxExponent c
    have he (e : J) (j : Vars n) : boxExponent e j ≤ 2 * k := by
      rw [boxExponent_apply]
      exact (e j).isLt.le
    obtain ⟨hexp, hf⟩ := tangent_sum_monomial i boxExponent (fun j ↦ (c j : ℚ)) (2 * k) he
    have hcast (e : J ⊕ J) :
        algebraMap ℚ (tupleField γ)
            (tangentMonomialCoefficient i boxExponent (fun j ↦ (c j : ℚ)) e) =
          (a e : tupleField γ) := by
      cases e <;> simp [a, tangentMonomialCoefficient]
    have hval : aeval (coordinate γ) (tangent i P) =
        ∑ e, (a e : K) * ∏ j, coordinate γ j ^ f e j := by
      rw [show P = ∑ e : J, monomial (boxExponent e) (c e : ℚ) from rfl, hexp]
      simp only [map_sum, aeval_monomial, hcast]
      simp_rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), f]
    have hW₁ : 1 ≤ W := by
      rw [show W = Real.exp (B * k * (M / d)) from rfl]
      exact Real.one_le_exp (mul_nonneg (mul_nonneg hB (by positivity)) (zero_le_one.trans hMd))
    let H : ℝ := 4 * k * N * W
    have hH₁ : 1 ≤ H := by
      change 1 ≤ 4 * (k : ℝ) * (N : ℝ) * W
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (by linarith only [hkR]) hN1) hW₁
    have ha' (e : J ⊕ J) : |(a e : ℝ)| ≤ 2 * k * W := by
      cases e with
      | inl e =>
        change |((c e * (e (Sum.inl i) : ℕ) : ℤ) : ℝ)| ≤ _
        push_cast
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (e (Sum.inl i) : ℕ)), mul_comm]
        exact mul_le_mul (by exact_mod_cast (e (Sum.inl i)).isLt.le) (hW e) (abs_nonneg _)
          (by positivity)
      | inr e =>
        change |(((e (Sum.inr i) : ℕ) * c e : ℤ) : ℝ)| ≤ _
        push_cast
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (e (Sum.inr i) : ℕ))]
        exact mul_le_mul (by exact_mod_cast (e (Sum.inr i)).isLt.le) (hW e) (abs_nonneg _)
          (by positivity)
    have ha : ∑ e, |(a e : ℝ)| ≤ H := by
      calc
        _ ≤ ∑ _e : J ⊕ J, 2 * (k : ℝ) * W := Finset.sum_le_sum fun e _ ↦ ha' e
        _ = H := by simp only [H, Finset.sum_const, Finset.card_univ, Fintype.card_sum,
          Nat.cast_add, nsmul_eq_mul, ← show N = Fintype.card J from rfl]; ring
    let : Nonempty J := ⟨fun _ ↦ ⟨0, by omega⟩⟩
    have hh :=
      logHeight_integral_monomial_sum (coordinate γ) (fun e j ↦ f e j) (2 * k) hf a H hH₁ ha
    rw [← hval] at hh
    have hlogH : Real.log H ≤ (B + 2 * m + 4) * k * (M / d) := by
      dsimp only [H, W]
      rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp,
        Real.log_mul (by positivity) (by positivity)]
      have h4k : Real.log (4 * (k : ℝ)) ≤ 4 * k :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have hv := mul_le_mul_of_nonneg_left hMd (show (0 : ℝ) ≤ (2 * m + 4) * k by positivity)
      nlinarith only [h4k, hlogN, hv]
    have hsumK : (∑ j, Height.logHeight₁ (coordinate γ j)) ≤ (m : ℝ) * M := by
      simp only [logHeight_coordinate_eq, ← Finset.mul_sum]
      have hh' := mul_le_mul_of_nonneg_left hsum hdR.le
      have he' : (d : ℝ) * ((m : ℝ) * (M / d)) = (m : ℝ) * M := by field_simp
      change _ ≤ _ at hh'
      rw [he'] at hh'
      exact hh'
    have hbound : Height.logHeight₁ (aeval (coordinate γ) (tangent i P)) ≤ C * k * M := by
      have hh₁ := mul_le_mul_of_nonneg_left hlogH hdR.le
      have he' : (d : ℝ) * ((B + 2 * m + 4) * k * (M / d)) = (B + 2 * m + 4) * k * M :=
        by field_simp
      rw [he'] at hh₁
      change Height.logHeight₁ (aeval (coordinate γ) (tangent i P)) ≤ (d : ℝ) * Real.log H +
        (2 * k : ℕ) * (∑ j, Height.logHeight₁ (coordinate γ j)) at hh
      have hh₂ := mul_le_mul_of_nonneg_left hsumK (show (0 : ℝ) ≤ 2 * k by positivity)
      have hC' : B + 4 * m + 4 ≤ C := by
        linarith only [hC₀, Nat.cast_nonneg (α := ℝ) m]
      have hh₃ := mul_le_mul_of_nonneg_right hC' (show (0 : ℝ) ≤ k * M by positivity)
      push_cast at hh
      nlinarith only [hh, hh₁, hh₂, hh₃]
    rw [← map_integralBox (algebraMap ℚ ℂ) c, ← map_tangent, ← heval]
    exact (Real.exp_le_exp.mpr (by linarith only [hbound])).trans
      (exp_neg_height_le_norm_embedding ι hq0)
  · intro j
    apply (hW j).trans
    apply Real.exp_le_exp.mpr
    have hNt : N ≤ 2 ^ m * d := by
      change Fintype.card (BoxExponents n (2 * k)) ≤ 2 ^ m * d
      rw [card_boxExponents, mul_pow]
      have h := hsmall.fintype_card_le_finrank
      rw [card_boxExponents] at h
      exact Nat.mul_le_mul_left _ h
    have hNR : (N : ℝ) ≤ D * d := by
      change (N : ℝ) ≤ (2 : ℝ) ^ m * d
      exact_mod_cast hNt
    have hpos : (0 : ℝ) < N := by exact_mod_cast hNpos
    change B * k * (M / d) ≤ C * k * M / (N : ℝ)
    apply (le_div_iff₀ hpos).mpr
    have hw : 0 ≤ B * k * (M / d) := mul_nonneg (mul_nonneg hB (by positivity))
      (zero_le_one.trans hMd)
    have hBC : B * D ≤ C := by
      dsimp only [C]
      have hB' : B ≤ B + 6 * m + 6 := by
        linarith only [Nat.cast_nonneg (α := ℝ) m]
      have hb := mul_le_mul_of_nonneg_left hB' (zero_le_one.trans hD)
      linarith only [hb]
    calc
      _ ≤ B * k * (M / d) * (D * d) := mul_le_mul_of_nonneg_left hNR hw
      _ = (B * D) * (k * M) := by field_simp
      _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hBC (show (0 : ℝ) ≤
        k * M by positivity)

end ExponentialGraph
