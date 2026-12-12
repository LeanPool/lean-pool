/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import LeanPool.ExponentialGraph.CubeSections
public import LeanPool.ExponentialGraph.ExponentialBounds
public import LeanPool.ExponentialGraph.MetricAssembly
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
import Aesop.Main
import Mathlib.Tactic.TypeStar
import Mathlib.Tactic.Lemma

/-! # The finite cover and the summable exceptional-set estimate -/

@[expose] public section
namespace ExponentialGraph
open MeasureTheory Set MvPolynomial
open scoped ENNReal

/-- The last independent box side length before the first rational monomial relation. -/
noncomputable def boxClass {n : ℕ} (hn : 0 < n) (γ : AlgebraicTuple n) : ℕ :=
  (exists_first_box_relation hn γ).choose

lemma boxClass_spec {n : ℕ} (hn : 0 < n) (γ : AlgebraicTuple n) :
    let k := boxClass hn γ
    1 ≤ k ∧ LinearIndependent ℚ (boxMonomial (k := k) γ) ∧
      (¬LinearIndependent ℚ (boxMonomial (k := k + 1) γ)) ∧
      k ^ (2 * n) ≤ tupleDegree γ ∧
      Fintype.card (BoxExponents n (2 * k)) = 2 ^ (2 * n) * k ^ (2 * n) :=
  (exists_first_box_relation hn γ).choose_spec

/-- The coefficient bound at scale `M` for the auxiliary polynomial in class `k`. -/
noncomputable def coefficientRadius (n k : ℕ) (C M : ℝ) : ℝ :=
  Real.exp (C * k * M / Fintype.card (BoxExponents n (2 * k)))

/-- The exponent coefficient that absorbs the polynomial and derivative estimates on a cube. -/
def loss (n : ℕ) (C : ℝ) : ℝ := C + 5 * ((2 * n : ℕ) : ℝ) + 8

/-- The exponent coefficient bounding the number of integer coefficient vectors. -/
noncomputable def countLoss (n : ℕ) (C : ℝ) : ℝ := C + (2 : ℝ) ^ (2 * n) * Real.log 3

/-- The exponent coefficient for the graph-distance threshold that yields summable events. -/
noncomputable def distanceLoss (n : ℕ) (C : ℝ) : ℝ := 4 * loss n C + countLoss n C + 2

lemma countLoss_nonneg (n : ℕ) {C : ℝ} (hC : 1 ≤ C) : 0 ≤ countLoss n C :=
  add_nonneg (by linarith) (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num)))

lemma loss_ge (n : ℕ) (C : ℝ) : C ≤ loss n C := by
  unfold loss
  linarith only [Nat.cast_nonneg (α := ℝ) (2 * n)]

lemma distanceLoss_ge (n : ℕ) {C : ℝ} (hC : 1 ≤ C) : 2 * loss n C + 1 ≤ distanceLoss n C := by
  unfold distanceLoss
  linarith only [loss_ge n C, hC, countLoss_nonneg n hC]

lemma coefficient_count_exp {n k M : ℕ} (hk : 1 ≤ k) {C : ℝ} (hC : 1 ≤ C)
    (hN : Fintype.card (BoxExponents n (2 * k)) ≤ 2 ^ (2 * n) * M) :
    ((coefficientBox (BoxExponents n (2 * k)) (coefficientRadius n k C M)).card : ℝ) ≤
      Real.exp (countLoss n C * (k * (M : ℝ))) := by
  let N := Fintype.card (BoxExponents n (2 * k))
  let V := C * k * (M : ℝ) / N
  have hN0 : 0 < N := by
    change 0 < Fintype.card (BoxExponents n (2 * k))
    rw [card_boxExponents]
    exact pow_pos (by omega) _
  have hV : 0 ≤ V := div_nonneg (by positivity) (by positivity)
  calc
    _ ≤ (3 * Real.exp V) ^ N := card_coefficientBox_le (Real.one_le_exp hV)
    _ = Real.exp ((N : ℝ) * (Real.log 3 + V)) := by
      rw [Real.exp_nat_mul, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ)<3)]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hn : (N : ℝ) ≤ (2 : ℝ) ^ (2 * n) * (M : ℝ) := by exact_mod_cast hN
      have hn' := mul_le_mul_of_nonneg_right hn (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3))
      have hmk : (M : ℝ) ≤ k * (M : ℝ) := le_mul_of_one_le_left (by positivity)
        (by exact_mod_cast hk)
      have ht := mul_le_mul_of_nonneg_left hmk
        (show 0 ≤ (2 : ℝ) ^ (2 * n) * Real.log 3 from mul_nonneg (by positivity) (Real.log_nonneg
          (by norm_num)))
      have he : (N : ℝ) * V = C * k * (M : ℝ) := by
        dsimp only [V]
        field_simp
      unfold countLoss
      nlinarith only [hn', ht, he]

lemma uniform_at_radius {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) {C M R : ℝ}
    (hC : 1 ≤ C) (hM : 1 ≤ M) (hR : 0 ≤ R) (hRM : 2 * R + 1 ≤ M)
    (c : BoxExponents n (2 * k) → ℤ) (i : Fin n)
    (hc : c ∈ coefficientBox _ (coefficientRadius n k C M))
    (z w : Vars n → ℂ) (hz : ∀ j, ‖z j‖ ≤ Real.exp (2 * R) + 1)
    (hw : ∀ j, ‖w j‖ ≤ Real.exp (2 * R) + 1)
    (δ : ℝ) (hδ : 0 ≤ δ) (hd : ∀ j, ‖z j - w j‖ ≤ δ) :
    ‖(integralBox ℂ c).eval z - (integralBox ℂ c).eval w‖ ≤ Real.exp (loss n C * (k * M)) * δ ∧
    ‖(tangent i (integralBox ℂ c)).eval z - (tangent i (integralBox ℂ c)).eval w‖ ≤ Real.exp
      (loss n C * (k * M)) * δ ∧
    ‖(tangent i (tangent i (integralBox ℂ c))).eval z‖ ≤ Real.exp (loss n C * (k * M)) := by
  let U := Real.exp (2 * R) + 1
  let T := coefficientRadius n k C M
  have hU : 1 ≤ U := by dsimp [U]; linarith only [Real.exp_pos (2 * R)]
  have hlogU : Real.log U ≤ M := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-(2 * R)) by positivity)
    have hu := Real.exp_le_one_iff.mpr (show -(2 * R) ≤ 0 by linarith)
    have he : U = Real.exp (2 * R) * (1 + Real.exp (-(2 * R))) := by
      dsimp only [U]
      rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [he, Real.log_mul (by positivity) (by positivity), Real.log_exp]
    linarith only [h, hu, hRM]
  obtain ⟨h₁, h₂, h₃⟩ := integralBox_uniform_bounds hn hk c i T U (Real.exp_nonneg _) hU
    (coefficientBox_radius hc) z w hz hw δ hδ hd
  have h := exponential_uniform_scalar hn hk hC hM hU hlogU
  change _ ≤ Real.exp ((loss n C) * k * M) at h
  rw [mul_assoc (loss n C) (k : ℝ) M] at h
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right h hδ), h₂.trans (mul_le_mul_of_nonneg_right h hδ),
    h₃.trans h⟩

lemma near_graph_cover {n k M : ℕ} (hn : 0 < n) (hk : 1 ≤ k) (hM : 1 ≤ M)
    {C R : ℝ} (hC : 1 ≤ C) (hR : 0 ≤ R) (hRM : 2 * R + 1 ≤ M)
    (γ : AlgebraicTuple n) (x : Fin n → ℂ) (hx : inCube R x)
    (hs : LinearIndependent ℚ (boxMonomial (k := k) γ))
    (hl : ¬ LinearIndependent ℚ (boxMonomial (k := k + 1) γ))
    (hd : (tupleDegree γ : ℝ) ≤ M) (hh : (tupleDegree γ : ℝ) * maxHeight γ ≤ M)
    (haux : ∀ (γ : AlgebraicTuple n) (k : ℕ) (M : ℝ),
      1 ≤ k → LinearIndependent ℚ (boxMonomial (k := k) γ) →
      (¬ LinearIndependent ℚ (boxMonomial (k := k + 1) γ)) →
      (∀ j : Fin n, coordinate γ (Sum.inr j) ≠ 0) →
      (tupleDegree γ : ℝ) ≤ M → (tupleDegree γ : ℝ) * maxHeight γ ≤ M →
      ∃ (c : BoxExponents n (2 * k) → ℤ) (i : Fin n),
        (integralBox ℂ c).eval (fun j ↦ (γ j : ℂ)) = 0 ∧
        Real.exp (-C * k * M) ≤ ‖(tangent i (integralBox ℂ c)).eval (fun j ↦ (γ j : ℂ))‖ ∧
        ∀ j, |(c j : ℝ)| ≤ coefficientRadius n k C M)
    (he : graphError x γ < Real.exp (-distanceLoss n C * (k * (M : ℝ)))) :
    ∃ c ∈ coefficientBox (BoxExponents n (2 * k)) (coefficientRadius n k C M), ∃ i : Fin n,
      x ∈ polyEvent (integralBox ℂ c) i R
        (Real.exp (-(distanceLoss n C - loss n C) * (k * (M : ℝ))))
        (Real.exp (-loss n C * (k * (M : ℝ))) / 2) := by
  let B := loss n C
  let A := distanceLoss n C
  let s := (k : ℝ) * M
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hs' : 1 ≤ s := one_le_mul_of_one_le_of_one_le hk' hM'
  have hsM : (M : ℝ) ≤ s := le_mul_of_one_le_left (by positivity) hk'
  have hB : 1 ≤ B := hC.trans (loss_ge n C)
  have hA : 2 * B + 1 ≤ A := distanceLoss_ge n hC
  have hAs : s ≤ A * s := le_mul_of_one_le_left (by positivity) (by linarith)
  have hsmall : graphError x γ < Real.exp (-R) := he.trans_le (Real.exp_le_exp.mpr (by linarith))
  have hsmall' : graphError x γ ≤ 1 := hsmall.le.trans (Real.exp_le_one_iff.mpr (by linarith))
  let z := graph x
  let w : Vars n → ℂ := fun j ↦ γ j
  have hz (j : Vars n) : ‖z j‖ ≤ Real.exp (2 * R) :=
    (norm_le_pi_norm _ j).trans (graph_norm_le_exp hR hx.1 hx.2)
  have hzw (j : Vars n) : ‖z j - w j‖ ≤ graphError x γ := norm_sub_coordinate_le x γ j
  have hw (j : Vars n) : ‖w j‖ ≤ Real.exp (2 * R) + 1 := by
    have h := norm_sub_le_norm_sub_add_norm_sub (w j) (z j) 0
    rw [sub_zero, sub_zero, norm_sub_rev] at h
    exact h.trans (add_le_add ((hzw j).trans hsmall') (hz j)) |>.trans_eq (add_comm ..)
  have hα (i : Fin n) : coordinate γ (Sum.inr i) ≠ 0 := by
    intro h
    have h' := congrArg (fun y : tupleField γ ↦ (y : ℂ)) h
    exact exponential_coordinate_ne_zero (fun j ↦ (abs_le.mp (hx.1 j)).1) hsmall i h'
  obtain ⟨c, i, hp, hq, hc⟩ := haux γ k M hk hs hl hα hd hh
  have hc' := mem_coefficientBox hc
  obtain ⟨h₁, h₂, _⟩ := uniform_at_radius hn hk hC hM' hR hRM c i hc' z w
    (fun j ↦ (hz j).trans (by linarith)) hw _ (norm_nonneg _) hzw
  have hu : Real.exp (B * s) * graphError x γ ≤ Real.exp (-(A - B) * s) := by
    calc
      _ ≤ Real.exp (B * s) * Real.exp (-A * s) := mul_le_mul_of_nonneg_left he.le (by positivity)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hhalf : Real.exp (-(A - B) * s) ≤ Real.exp (-B * s)/2 := by
    have h₁ := mul_le_mul_of_nonneg_right hA (show (0 : ℝ) ≤ s by positivity)
    have h₂ : Real.exp (-s) ≤ 1/2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      apply one_div_le_one_div_of_le (by norm_num)
      linarith only [Real.add_one_le_exp s, hs']
    calc
      _ ≤ Real.exp (-B * s + -s) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ _ := by
        rw [Real.exp_add, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using h₂) (Real.exp_nonneg _)
  refine ⟨c, hc', i, hx,?_ ,?_⟩
  · rw [hp, sub_zero] at h₁
    exact h₁.trans hu
  · let Q := tangent i (integralBox ℂ c)
    have hdQ := norm_sub_le_norm_sub_add_norm_sub (Q.eval w) (Q.eval z) 0
    rw [sub_zero, sub_zero, norm_sub_rev] at hdQ
    have hQ : Real.exp (-B * s) ≤ ‖Q.eval w‖ := by
      apply le_trans _ hq
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_right (loss_ge n C) (show (0 : ℝ) ≤ s by positivity)
      dsimp [s] at h ⊢
      linarith only [h]
    linarith only [hQ, hdQ, h₂.trans (hu.trans hhalf)]

lemma sublevel_factor {R A B s : ℝ} (hBs : 0 ≤ B * s) :
    8 * (1 + 8 * R * Real.exp (B * s)/(Real.exp (-B * s)/2)) * Real.exp (-(A - B) * s) /
      (Real.exp (-B * s)/2) ≤ 16 * (1 + 16 * R) * Real.exp (-(A - 4 * B) * s) := by
  have e (u : ℝ) : Real.exp u / (Real.exp (-B * s)/2) = 2 * Real.exp (u + B * s) := by
    rw [Real.exp_add, show -B * s = -(B * s) by ring, Real.exp_neg]
    field_simp
  have h₁ : 8 * R * Real.exp (B * s)/(Real.exp (-B * s)/2) = 16 * R * Real.exp (2 * (B * s)) := by
    rw [mul_div_assoc, e, two_mul (B * s)]
    ring
  rw [h₁, mul_div_assoc, e]
  have h₂ : 1 + 16 * R * Real.exp (2 * (B * s)) ≤ (1 + 16 * R) * Real.exp (2 * (B * s)) := by
    have h := Real.one_le_exp (show 0 ≤ 2 * (B * s) by linarith)
    linarith
  calc
    _ ≤ 8 * ((1 + 16 * R) * Real.exp (2 * (B * s))) *
        (2 * Real.exp (-(A - B) * s + B * s)) := by gcongr
    _ = _ := by
      have hscale : 8 * ((1 + 16 * R) * Real.exp (2 * (B * s))) *
          (2 * Real.exp (-(A - B) * s + B * s)) =
          16 * (1 + 16 * R) * (Real.exp (2 * (B * s)) * Real.exp (-(A - B) * s + B * s)) := by
        ring
      rw [hscale, ← Real.exp_add]
      congr 2
      ring

lemma measure_finite_cover {X J I : Type*} [MeasurableSpace X] [Fintype I]
    (μ : Measure X) (E : Set X) (F : Finset J) (G : J → I → Set X) (b : ℝ≥0∞)
    (hcover : ∀ x ∈ E, ∃ c ∈ F, ∃ i, x ∈ G c i)
    (hb : ∀ c ∈ F, ∀ i, μ (G c i) ≤ b) :
    μ E ≤ (F.card : ℝ≥0∞) * Fintype.card I * b := by
  classical
  have hsub : E ⊆ ⋃ c ∈ F, ⋃ i, G c i := by
    intro x hx
    obtain ⟨c, hc, i, hi⟩ := hcover x hx
    exact mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨hc, mem_iUnion.mpr ⟨i, hi⟩⟩⟩
  calc
    _ ≤ _ := (measure_mono hsub).trans (measure_biUnion_finset_le F _)
    _ ≤ ∑ c ∈ F, (Fintype.card I : ℝ≥0∞) * b := by
      apply Finset.sum_le_sum
      intro c hc
      refine (measure_iUnion_fintype_le μ (G c)).trans ?_
      calc
        _ ≤ ∑ _ : I, b := Finset.sum_le_sum fun i _ ↦ hb c hc i
        _ = _ := by simp [nsmul_eq_mul]
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

theorem exceptional_bounds {n : ℕ} (hn : 0 < n) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (R : ℝ), 0 ≤ R → ∃ K : ℝ≥0∞, K ≠ ∞ ∧
      ∀ a b : ℕ, 2 * R + 1 ≤ (b : ℝ) + 1 →
      volume (exceptionalSet realEmbed (realCube n R) (distanceLoss n C) (boxClass hn) a b) ≤
        K * ENNReal.ofReal (Real.exp (-2 * (a + 1 : ℝ) * (b + 1 : ℝ))) ∧
      volume (exceptionalSet id {x | inCube R x} (distanceLoss n C) (boxClass hn) a b) ≤
        K * ENNReal.ofReal (Real.exp (-2 * (a + 1 : ℝ) * (b + 1 : ℝ))) := by
  classical
  obtain ⟨C, hC, haux⟩ := exists_auxiliary_polynomial hn
  refine ⟨C, hC,?_⟩
  intro R hR
  obtain ⟨K, hK, hsub⟩ := measure_polyEvent_both hn R hR
  let H : ℝ := 16 * (1 + 16 * R)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨(n : ℝ≥0∞) * ENNReal.ofReal H * K, by finiteness, ?_⟩
  intro a b hRM
  let k := a + 1
  let M := b + 1
  let s := (k : ℝ) * M
  let B := loss n C
  let A := distanceLoss n C
  let F := coefficientBox (BoxExponents n (2 * k)) (coefficientRadius n k C M)
  let G (c : BoxExponents n (2 * k) → ℤ) (i : Fin n) := polyEvent (integralBox ℂ c) i R
    (Real.exp (-(A - B) * s)) (Real.exp (-B * s)/2)
  let d := ENNReal.ofReal (H * Real.exp (-(A - 4 * B) * s)) * K
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hM : 1 ≤ M := by dsimp [M]; omega
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hRM' : 2 * R + 1 ≤ (M : ℝ) := by simpa only [M, Nat.cast_add, Nat.cast_one] using hRM
  have hB : 0 ≤ B := by have := loss_ge n C; linarith
  have he (x : Fin n → ℂ) (hx : inCube R x) (γ : AlgebraicTuple n) (hcl : boxClass hn γ = k)
      (hd : tupleDegree γ ≤ M) (hh : (tupleDegree γ : ℝ) * maxHeight γ ≤ M)
      (he : graphError x γ < Real.exp (-A * s)) : ∃ c ∈ F, ∃ i, x ∈ G c i := by
    have hspec := boxClass_spec hn γ
    rw [hcl] at hspec
    obtain ⟨_, hs, hl, _, _⟩ := hspec
    exact near_graph_cover hn hk hM hC hR hRM' γ x hx hs hl (by exact_mod_cast hd) hh haux he
  have hcount (γ : AlgebraicTuple n) (hcl : boxClass hn γ = k) (hd : tupleDegree γ ≤ M) :
      (F.card : ℝ) ≤ Real.exp (countLoss n C * s) := by
    have hs := boxClass_spec hn γ
    dsimp only at hs
    rw [hcl] at hs
    apply coefficient_count_exp hk hC
    rw [hs.2.2.2.2]
    exact Nat.mul_le_mul_left _ (hs.2.2.2.1.trans hd)
  have hG (c) (hc : c ∈ F) (i) : volume (realEmbed ⁻¹' G c i) ≤ d ∧ volume (G c i) ≤ d := by
    have h₁ (x : Fin n → ℂ) (hx : inCube R x) := graph_norm_le_exp hR hx.1 hx.2
    have h₂ (x : Fin n → ℂ) (hx : inCube R x) j : ‖graph x j‖ ≤ Real.exp (2 * R) + 1 :=
      (norm_le_pi_norm _ j).trans ((h₁ x hx).trans (by linarith))
    have hdd (x : Fin n → ℂ) (hx : inCube R x) :=
      (uniform_at_radius hn hk hC hM' hR hRM' c i hc (graph x) (graph x)
        (h₂ x hx) (h₂ x hx) 0 le_rfl (by simp)).2.2
    obtain ⟨hr, hc'⟩ := hsub (integralBox ℂ c) i (Real.exp (B * s)) (Real.exp (-(A - B) * s))
      (Real.exp (-B * s)/2) (Real.exp_pos _) (Real.exp_nonneg _) (by positivity) hdd
    have hb := mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (sublevel_factor (R := R) (A := A) (B := B) (s := s) (mul_nonneg hB (by positivity)))) K
    exact ⟨hr.trans hb, hc'.trans hb⟩
  have htotal (hct : (F.card : ℝ) ≤ Real.exp (countLoss n C * s)) :
      (F.card : ℝ≥0∞) * Fintype.card (Fin n) * d ≤
        ((n : ℝ≥0∞) * ENNReal.ofReal H * K) * ENNReal.ofReal (Real.exp (-2 * s)) := by
    have hct' : (F.card : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (countLoss n C * s)) := by
      simpa using ENNReal.ofReal_le_ofReal hct
    simp only [Fintype.card_fin]
    refine (mul_le_mul_left (mul_le_mul_left hct' (n : ℝ≥0∞)) d |>.trans_eq ?_)
    change ENNReal.ofReal (Real.exp (countLoss n C * s)) * n * (ENNReal.ofReal (H * Real.exp
      (-(A - 4 * B) * s)) * K) = _
    rw [ENNReal.ofReal_mul hH]
    calc
      _ = (n : ℝ≥0∞) * ENNReal.ofReal H * K *
          (ENNReal.ofReal (Real.exp (countLoss n C * s)) *
            ENNReal.ofReal (Real.exp (-(A - 4 * B) * s))) := by ac_rfl
      _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        congr 3
        dsimp [A, B, distanceLoss]; ring
  constructor
  · let E := exceptionalSet realEmbed (realCube n R) A (boxClass hn) a b
    have hmem (x) (hx : x ∈ E) : ∃ c ∈ F, ∃ i, x ∈ realEmbed ⁻¹' G c i := by
      obtain ⟨hx, γ, hcl, hd, hh, hbad⟩ := hx
      exact he _ ((realEmbed_cube hR x).2 hx) γ hcl hd
        (by simpa only [M, Nat.cast_add, Nat.cast_one] using hh)
        (by simpa only [s, k, M, Nat.cast_add, Nat.cast_one, mul_assoc] using hbad)
    change volume E ≤ _
    by_cases hem : E.Nonempty
    · obtain ⟨x, hx⟩ := hem
      obtain ⟨_, γ, hcl, hd, _, _⟩ := hx
      have ht := (measure_finite_cover volume E F (fun c i ↦ realEmbed ⁻¹' G c i) d hmem
        (fun c hc i ↦ (hG c hc i).1)).trans (htotal (hcount γ hcl hd))
      simpa only [s, k, M, Nat.cast_add, Nat.cast_one, mul_assoc] using ht
    · rw [Set.not_nonempty_iff_eq_empty.mp hem, measure_empty]; exact zero_le
  · let E := exceptionalSet id {x | inCube R x} A (boxClass hn) a b
    have hmem (x) (hx : x ∈ E) : ∃ c ∈ F, ∃ i, x ∈ G c i := by
      obtain ⟨hx, γ, hcl, hd, hh, hbad⟩ := hx
      exact he x hx γ hcl hd (by simpa only [M, Nat.cast_add, Nat.cast_one] using hh)
        (by simpa only [id_eq, s, k, M, Nat.cast_add, Nat.cast_one, mul_assoc] using hbad)
    change volume E ≤ _
    by_cases hem : E.Nonempty
    · obtain ⟨x, hx⟩ := hem
      obtain ⟨_, γ, hcl, hd, _, _⟩ := hx
      have ht := (measure_finite_cover volume E F G d hmem (fun c hc i ↦ (hG c hc i).2)).trans
        (htotal (hcount γ hcl hd))
      simpa only [s, k, M, Nat.cast_add, Nat.cast_one, mul_assoc] using ht
    · rw [Set.not_nonempty_iff_eq_empty.mp hem, measure_empty]; exact zero_le

end ExponentialGraph
