/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Ported from PaperLib, release v4.36.0.
https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Probability/HypoellipticDiffusion/ObservableGrowth.lean
-/

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Coordinate partial derivatives and functions of polynomial growth

This file defines coordinate partial derivatives on `ι → ℝ`, maps of polynomial growth, and the
class of smooth functions that have polynomial growth together with their first two differentials.

## Main declarations

* `ProbabilityTheory.coordPartial`: the partial derivative of a function on `ι → ℝ` in the direction
  `Pi.single i 1`.
* `ProbabilityTheory.coordPartial_eq_deriv_update`, `ProbabilityTheory.contDiff_coordPartial`: its
  expression as a one-variable derivative, and its smoothness.
* `ProbabilityTheory.HasPolynomialGrowth`: the bound `‖F x‖ ≤ C * (1 + ‖x‖ ^ k)` for some `C` and
  `k`. The file proves stability under sums, products, scalar multiples and multiplication by a
  coordinate.
* `ProbabilityTheory.IsAdmissibleObservable`: smooth functions with polynomial growth of the
  function and of its first two differentials.
* `ProbabilityTheory.IsAdmissibleObservable.add`,
  `ProbabilityTheory.IsAdmissibleObservable.const_mul`,
  `ProbabilityTheory.IsAdmissibleObservable.coordPartial_contDiff_and_poly`: stability of this
  class, and regularity and growth of the first and second partial derivatives.
* `ProbabilityTheory.isAdmissibleObservable_const`, `ProbabilityTheory.isAdmissibleObservable_eval`:
  constants and coordinates are admissible.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

namespace ProbabilityTheory

section CoordinateOperatorsAndAdmissibleObservables

/-- Coordinate partial derivative $(\partial_i F)(x)$ on $\iota \to \mathbb{R}$, defined as the line
derivative along the $i$-th standard basis vector `Pi.single i 1`. -/
noncomputable def coordPartial {ι : Type*} [DecidableEq ι] (i : ι)
    (F : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ := lineDeriv ℝ F x (Pi.single i 1)

/-- Pointwise evaluation of `ProbabilityTheory.coordPartial` as a line derivative along
`Pi.single i 1`. -/
@[grind =] lemma coordPartial_apply {ι : Type*} [DecidableEq ι] (i : ι)
    (F : (ι → ℝ) → ℝ) (x : ι → ℝ) : coordPartial i F x = lineDeriv ℝ F x (Pi.single i 1) := rfl

/-- Agreement of `ProbabilityTheory.coordPartial` with the one-dimensional derivative along
coordinate replacement `Function.update`. -/
theorem coordPartial_eq_deriv_update {ι : Type*} [DecidableEq ι] (i : ι)
    (F : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    coordPartial i F x = deriv (fun t : ℝ ↦ F (Function.update x i t)) (x i) := by
  rw [coordPartial_apply, lineDeriv]
  have h1 : (fun t : ℝ ↦ F (x + t • Pi.single i (1 : ℝ))) =
      fun t : ℝ ↦ F (Function.update x i (x i + t)) :=
    funext fun _ ↦ congrArg F <| funext fun j ↦ by by_cases h : j = i <;> simp [h]
  rw [h1, deriv_comp_const_add (fun u ↦ F (Function.update x i u)) (x i) 0, add_zero]

/-- Differentiability of single-coordinate replacement $t \mapsto x[i \mapsto t]$ on $\iota \to
\mathbb{R}$. -/
lemma differentiable_update_coord {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (i : ι) :
    Differentiable ℝ (Function.update x i) :=
  differentiable_pi.mpr fun j ↦ by
    by_cases hj : j = i <;> simp [hj]

/-- Every constant function has vanishing coordinate partial derivative. -/
@[simp] lemma coordPartial_const {ι : Type*} [DecidableEq ι] (i : ι) (c : ℝ) (x : ι → ℝ) :
    coordPartial i (fun _ ↦ c) x = 0 := by simp [coordPartial_apply, lineDeriv]

/-- Coordinate partial derivative of coordinate evaluation $y \mapsto y_j$ is the Kronecker delta
$\delta_{j, i}$. -/
@[simp] lemma coordPartial_eval {ι : Type*} [DecidableEq ι] (i j : ι) (x : ι → ℝ) :
    coordPartial i (fun y ↦ y j) x = if j = i then 1 else 0 := by
  rw [coordPartial_eq_deriv_update]
  by_cases h : j = i <;> simp [h]

/-- Smoothness preservation of `ProbabilityTheory.coordPartial` on $C^\infty$ observables on $\iota
\to \mathbb{R}$. -/
theorem contDiff_coordPartial {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    {ψ : (ι → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (coordPartial i ψ) := by
  have hcp : coordPartial i ψ = fun x ↦ fderiv ℝ ψ x (Pi.single i 1) :=
    funext fun _ ↦ (hψ.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv
  rw [hcp]; exact (hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- Polynomial-growth bound $\|F(x)\| \le C (1 + \|x\|^k)$ for a map $F : E \to F'$ between
seminormed additive commutative groups. -/
def HasPolynomialGrowth {E F' : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F'] (F : E → F') : Prop :=
  ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ x : E, ‖F x‖ ≤ C * (1 + ‖x‖ ^ k)

/-- Definitional characterization of `ProbabilityTheory.HasPolynomialGrowth`. -/
@[grind =] lemma hasPolynomialGrowth_iff {E F' : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F'] (F : E → F') :
    HasPolynomialGrowth F ↔
      ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ x : E, ‖F x‖ ≤ C * (1 + ‖x‖ ^ k) := Iff.rfl

/-- Real-valued characterization $|F(x)| \le C (1 + \|x\|^k)$ of
`ProbabilityTheory.HasPolynomialGrowth`. -/
lemma hasPolynomialGrowth_real_iff {E : Type*} [SeminormedAddCommGroup E] (F : E → ℝ) :
    HasPolynomialGrowth F ↔
      ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ x : E, |F x| ≤ C * (1 + ‖x‖ ^ k) := by
  simp only [hasPolynomialGrowth_iff, Real.norm_eq_abs]

/-- `x ↦ ‖F x‖` has polynomial growth if and only if `F` has polynomial growth. -/
@[simp] lemma hasPolynomialGrowth_norm_iff {E F' : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F'] (F : E → F') :
    HasPolynomialGrowth (fun x ↦ ‖F x‖) ↔ HasPolynomialGrowth F := by
  simp only [hasPolynomialGrowth_iff, norm_norm]

/-- Every constant map $x \mapsto c$ has polynomial growth. -/
@[simp] theorem hasPolynomialGrowth_const {E F' : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F'] (c : F') : HasPolynomialGrowth (fun _ : E ↦ c) :=
  ⟨‖c‖, 0, norm_nonneg c, fun _ ↦ by rw [pow_zero]; linarith [norm_nonneg c]⟩

private lemma one_add_norm_pow_le_max {E : Type*} [SeminormedAddCommGroup E] (x : E) (a b : ℕ) :
    1 + ‖x‖ ^ a ≤ 2 * (1 + ‖x‖ ^ max a b) := by
  by_cases hx : ‖x‖ ≤ 1
  · have ha : ‖x‖ ^ a ≤ 1 := pow_le_one₀ (norm_nonneg x) hx
    have hm : 0 ≤ ‖x‖ ^ max a b := pow_nonneg (norm_nonneg x) _; linarith
  · have hx1 : 1 ≤ ‖x‖ := le_of_not_ge hx
    have ha : ‖x‖ ^ a ≤ ‖x‖ ^ max a b := pow_le_pow_right₀ hx1 (le_max_left a b)
    have hm : 0 ≤ ‖x‖ ^ max a b := pow_nonneg (norm_nonneg x) _; linarith

/-- Pointwise domination closure for `ProbabilityTheory.HasPolynomialGrowth` on $\mathbb{R}$. -/
theorem HasPolynomialGrowth.of_le {E : Type*} [SeminormedAddCommGroup E] {F G : E → ℝ}
    (hG : HasPolynomialGrowth G) (hle : ∀ x, |F x| ≤ G x) : HasPolynomialGrowth F := by
  rw [hasPolynomialGrowth_real_iff] at hG ⊢
  obtain ⟨C, k, hC, hb⟩ := hG
  exact ⟨C, k, hC, fun x ↦ (hle x).trans ((le_abs_self (G x)).trans (hb x))⟩

private lemma HasPolynomialGrowth.mono {E F' G' : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F'] [SeminormedAddCommGroup G'] {F : E → F'} {G : E → G'}
    (hG : HasPolynomialGrowth G) (hle : ∀ x, ‖F x‖ ≤ ‖G x‖) : HasPolynomialGrowth F := by
  obtain ⟨C, k, hC, hb⟩ := hG; exact ⟨C, k, hC, fun x ↦ (hle x).trans (hb x)⟩

/-- Closure of `ProbabilityTheory.HasPolynomialGrowth` under pointwise addition. -/
theorem HasPolynomialGrowth.add {E F' : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F'] {F G : E → F'}
    (hF : HasPolynomialGrowth F) (hG : HasPolynomialGrowth G) :
    HasPolynomialGrowth (fun x ↦ F x + G x) := by
  obtain ⟨C₁, k₁, hC₁, hb₁⟩ := hF
  obtain ⟨C₂, k₂, hC₂, hb₂⟩ := hG
  refine ⟨2 * (C₁ + C₂), max k₁ k₂, by positivity, fun x ↦ ?_⟩
  have h1 := one_add_norm_pow_le_max x k₁ k₂; have h2 := one_add_norm_pow_le_max x k₂ k₁
  rw [max_comm k₂ k₁] at h2
  calc ‖F x + G x‖ ≤ ‖F x‖ + ‖G x‖ := norm_add_le _ _
    _ ≤ C₁ * (1 + ‖x‖ ^ k₁) + C₂ * (1 + ‖x‖ ^ k₂) := add_le_add (hb₁ x) (hb₂ x)
    _ ≤ C₁ * (2 * (1 + ‖x‖ ^ max k₁ k₂)) + C₂ * (2 * (1 + ‖x‖ ^ max k₁ k₂)) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hC₁) (mul_le_mul_of_nonneg_left h2 hC₂)
    _ = 2 * (C₁ + C₂) * (1 + ‖x‖ ^ max k₁ k₂) := by ring

/-- Closure of `ProbabilityTheory.HasPolynomialGrowth` under pointwise negation. -/
theorem HasPolynomialGrowth.neg {E F' : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F'] {F : E → F'} (hF : HasPolynomialGrowth F) :
    HasPolynomialGrowth (fun x ↦ -F x) :=
  hF.mono fun x ↦ (norm_neg (F x)).le

/-- Closure of `ProbabilityTheory.HasPolynomialGrowth` under scalar multiplication on $\mathbb{R}$.
-/
theorem HasPolynomialGrowth.const_mul {E : Type*} [SeminormedAddCommGroup E] {F : E → ℝ}
    (c : ℝ) (hF : HasPolynomialGrowth F) : HasPolynomialGrowth (fun x ↦ c * F x) := by
  rw [hasPolynomialGrowth_real_iff] at hF ⊢
  obtain ⟨C, k, hC, hb⟩ := hF
  refine ⟨|c| * C, k, by positivity, fun x ↦ ?_⟩
  rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg c)

/-- Closure of `ProbabilityTheory.HasPolynomialGrowth` under pointwise subtraction. -/
theorem HasPolynomialGrowth.sub {E F' : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F'] {F G : E → F'}
    (hF : HasPolynomialGrowth F) (hG : HasPolynomialGrowth G) :
    HasPolynomialGrowth (fun x ↦ F x - G x) := by
  simpa only [sub_eq_add_neg] using hF.add hG.neg

/-- Closure of `ProbabilityTheory.HasPolynomialGrowth` under pointwise multiplication on
$\mathbb{R}$. -/
theorem HasPolynomialGrowth.mul {E : Type*} [SeminormedAddCommGroup E] {F G : E → ℝ}
    (hF : HasPolynomialGrowth F) (hG : HasPolynomialGrowth G) :
    HasPolynomialGrowth (fun x ↦ F x * G x) := by
  rw [hasPolynomialGrowth_real_iff] at hF hG ⊢
  obtain ⟨C₁, k₁, hC₁, hb₁⟩ := hF
  obtain ⟨C₂, k₂, hC₂, hb₂⟩ := hG
  refine ⟨4 * (C₁ * C₂), k₁ + k₂, by positivity, fun x ↦ ?_⟩
  have hpow : (1 + ‖x‖ ^ k₁) * (1 + ‖x‖ ^ k₂) ≤ 4 * (1 + ‖x‖ ^ (k₁ + k₂)) := by
    by_cases hx : ‖x‖ ≤ 1
    · have h1 : ‖x‖ ^ k₁ ≤ 1 := pow_le_one₀ (norm_nonneg x) hx
      have h2 : ‖x‖ ^ k₂ ≤ 1 := pow_le_one₀ (norm_nonneg x) hx
      have h3 : 0 ≤ ‖x‖ ^ (k₁ + k₂) := pow_nonneg (norm_nonneg x) _
      have hm : (1 + ‖x‖ ^ k₁) * (1 + ‖x‖ ^ k₂) ≤ 2 * 2 :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
      linarith
    · have hx1 : 1 ≤ ‖x‖ := le_of_not_ge hx
      have h1 : ‖x‖ ^ k₁ ≤ ‖x‖ ^ (k₁ + k₂) := pow_le_pow_right₀ hx1 (Nat.le_add_right k₁ k₂)
      have h2 : ‖x‖ ^ k₂ ≤ ‖x‖ ^ (k₁ + k₂) := pow_le_pow_right₀ hx1 (Nat.le_add_left k₂ k₁)
      have hprod : ‖x‖ ^ k₁ * ‖x‖ ^ k₂ = ‖x‖ ^ (k₁ + k₂) := (pow_add ‖x‖ k₁ k₂).symm
      calc (1 + ‖x‖ ^ k₁) * (1 + ‖x‖ ^ k₂)
          = 1 + ‖x‖ ^ k₁ + ‖x‖ ^ k₂ + ‖x‖ ^ k₁ * ‖x‖ ^ k₂ := by ring
        _ ≤ 1 + ‖x‖ ^ (k₁ + k₂) + ‖x‖ ^ (k₁ + k₂) + ‖x‖ ^ (k₁ + k₂) := by linarith
        _ ≤ 4 * (1 + ‖x‖ ^ (k₁ + k₂)) := by linarith [pow_nonneg (norm_nonneg x) (k₁ + k₂)]
  rw [abs_mul]
  calc |F x| * |G x|
      ≤ (C₁ * (1 + ‖x‖ ^ k₁)) * (C₂ * (1 + ‖x‖ ^ k₂)) :=
        mul_le_mul (hb₁ x) (hb₂ x) (abs_nonneg _) (by positivity)
    _ = (C₁ * C₂) * ((1 + ‖x‖ ^ k₁) * (1 + ‖x‖ ^ k₂)) := by ring
    _ ≤ (C₁ * C₂) * (4 * (1 + ‖x‖ ^ (k₁ + k₂))) :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg hC₁ hC₂)
    _ = 4 * (C₁ * C₂) * (1 + ‖x‖ ^ (k₁ + k₂)) := by ring

/-- Closure of `ProbabilityTheory.HasPolynomialGrowth` under pointwise squaring on $\mathbb{R}$. -/
theorem HasPolynomialGrowth.sq {E : Type*} [SeminormedAddCommGroup E] {G : E → ℝ}
    (hG : HasPolynomialGrowth G) : HasPolynomialGrowth (fun x ↦ (G x) ^ 2) := by
  rw [hasPolynomialGrowth_real_iff] at hG ⊢
  obtain ⟨C, k, _, hb⟩ := hG
  refine ⟨2 * C ^ 2, 2 * k, by positivity, fun x ↦ ?_⟩
  have hsq : |G x| ^ 2 ≤ (C * (1 + ‖x‖ ^ k)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
  have h2 : (1 + ‖x‖ ^ k) ^ 2 ≤ 2 * (1 + ‖x‖ ^ (2 * k)) := by
    have hpow : (‖x‖ ^ k) ^ 2 = ‖x‖ ^ (2 * k) := by rw [← pow_mul, mul_comm]
    have hsub : 0 ≤ (1 - ‖x‖ ^ k) ^ 2 := sq_nonneg _; linarith
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
  calc |G x| ^ 2 ≤ C ^ 2 * (1 + ‖x‖ ^ k) ^ 2 := by linarith
    _ ≤ C ^ 2 * (2 * (1 + ‖x‖ ^ (2 * k))) := mul_le_mul_of_nonneg_left h2 (sq_nonneg C)
    _ = 2 * C ^ 2 * (1 + ‖x‖ ^ (2 * k)) := by ring

/-- Closure of `ProbabilityTheory.HasPolynomialGrowth` under finite sums. -/
theorem HasPolynomialGrowth.finsetSum {E F' ι' : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F'] (s : Finset ι') {F : ι' → E → F'}
    (hF : ∀ i ∈ s, HasPolynomialGrowth (F i)) :
    HasPolynomialGrowth (fun x ↦ ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfn : (fun x ↦ ∑ i ∈ insert a s, F i x) = fun x ↦ F a x + ∑ i ∈ s, F i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfn]; exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- Closure of `ProbabilityTheory.HasPolynomialGrowth` under multiplication by a coordinate
evaluation $x \mapsto x_i$ on $\iota \to \mathbb{R}$. -/
theorem HasPolynomialGrowth.eval_mul {ι : Type*} [Fintype ι] (i : ι)
    {G : (ι → ℝ) → ℝ} (hG : HasPolynomialGrowth G) :
    HasPolynomialGrowth (fun x : ι → ℝ ↦ x i * G x) := by
  rw [hasPolynomialGrowth_real_iff] at hG ⊢
  obtain ⟨C, k, hC, hb⟩ := hG
  refine ⟨2 * C, k + 1, by positivity, fun x ↦ ?_⟩
  rw [abs_mul]
  have hi : |x i| ≤ ‖x‖ := norm_le_pi_norm x i
  have hnorm : ‖x‖ * (1 + ‖x‖ ^ k) ≤ 2 * (1 + ‖x‖ ^ (k + 1)) := by
    by_cases hx : ‖x‖ ≤ 1
    · have hk : ‖x‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg x) hx
      have hk1 : 0 ≤ ‖x‖ ^ (k + 1) := pow_nonneg (norm_nonneg x) _
      have hmul1 : ‖x‖ * (1 + ‖x‖ ^ k) ≤ 1 * (1 + 1) :=
        mul_le_mul hx (by linarith) (by positivity) zero_le_one
      linarith
    · have hx1 : 1 ≤ ‖x‖ := le_of_not_ge hx
      have h1 : ‖x‖ ≤ ‖x‖ ^ (k + 1) := by simpa using pow_le_pow_right₀ hx1 (Nat.succ_pos k)
      have h2 : ‖x‖ * ‖x‖ ^ k = ‖x‖ ^ (k + 1) := by rw [pow_succ']
      linarith
  calc |x i| * |G x| ≤ ‖x‖ * (C * (1 + ‖x‖ ^ k)) :=
        mul_le_mul hi (hb x) (abs_nonneg _) (norm_nonneg x)
    _ = C * (‖x‖ * (1 + ‖x‖ ^ k)) := by ring
    _ ≤ C * (2 * (1 + ‖x‖ ^ (k + 1))) := mul_le_mul_of_nonneg_left hnorm hC
    _ = 2 * C * (1 + ‖x‖ ^ (k + 1)) := by ring

/-- Smooth polynomial-growth observable class $\mathcal{P}^\infty(E)$: $F \in C^\infty(E)$ and $F$,
its differential $x \mapsto \|D F(x)\|$, and its second differential $x \mapsto \|D^2 F(x)\|$ all
have polynomial growth on $E$. -/
def IsAdmissibleObservable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) : Prop :=
  ContDiff ℝ ∞ F ∧ HasPolynomialGrowth F ∧
    HasPolynomialGrowth (fun x ↦ ‖fderiv ℝ F x‖) ∧
    HasPolynomialGrowth (fun x ↦ ‖fderiv ℝ (fderiv ℝ F) x‖)

/-- Definitional characterization of `ProbabilityTheory.IsAdmissibleObservable`. -/
@[simp, grind =]
lemma isAdmissibleObservable_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : E → ℝ) :
    IsAdmissibleObservable F ↔ ContDiff ℝ ∞ F ∧ HasPolynomialGrowth F ∧
      HasPolynomialGrowth (fun x ↦ ‖fderiv ℝ F x‖) ∧
      HasPolynomialGrowth (fun x ↦ ‖fderiv ℝ (fderiv ℝ F) x‖) := Iff.rfl

/-- Characterization of `ProbabilityTheory.IsAdmissibleObservable` via vector-valued
`HasPolynomialGrowth` of `fderiv ℝ F` and `fderiv ℝ (fderiv ℝ F)`. -/
lemma isAdmissibleObservable_iff_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) :
    IsAdmissibleObservable F ↔ ContDiff ℝ ∞ F ∧ HasPolynomialGrowth F ∧
      HasPolynomialGrowth (fderiv ℝ F) ∧ HasPolynomialGrowth (fderiv ℝ (fderiv ℝ F)) := by
  rw [isAdmissibleObservable_iff, hasPolynomialGrowth_norm_iff,
    @hasPolynomialGrowth_norm_iff E (E →L[ℝ] E →L[ℝ] ℝ) _ _ (fderiv ℝ (fderiv ℝ F))]

/-- Smoothness $F \in C^\infty(E)$ of an admissible observable $F$. -/
lemma IsAdmissibleObservable.contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (hF : IsAdmissibleObservable F) : ContDiff ℝ ∞ F := hF.1

/-- Polynomial growth of an admissible observable $F$. -/
lemma IsAdmissibleObservable.hasPolynomialGrowth {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → ℝ} (hF : IsAdmissibleObservable F) : HasPolynomialGrowth F :=
  hF.2.1

/-- Closure of `ProbabilityTheory.IsAdmissibleObservable` under pointwise addition. -/
theorem IsAdmissibleObservable.add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : E → ℝ} (hF : IsAdmissibleObservable F) (hG : IsAdmissibleObservable G) :
    IsAdmissibleObservable (fun x ↦ F x + G x) := by
  rw [isAdmissibleObservable_iff_fderiv] at hF hG ⊢
  rcases hF with ⟨hcF, hpF, hd1F, hd2F⟩
  rcases hG with ⟨hcG, hpG, hd1G, hd2G⟩
  have hdF : Differentiable ℝ F := hcF.differentiable (by simp)
  have hdG : Differentiable ℝ G := hcG.differentiable (by simp)
  have hdfF : Differentiable ℝ (fderiv ℝ F) :=
    (hcF.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  have hdfG : Differentiable ℝ (fderiv ℝ G) :=
    (hcG.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  have hfd1 : fderiv ℝ (fun y ↦ F y + G y) = fun y ↦ fderiv ℝ F y + fderiv ℝ G y :=
    funext fun y ↦ fderiv_add (hdF y) (hdG y)
  have hfd2 : fderiv ℝ (fderiv ℝ (fun y ↦ F y + G y)) =
      fun x ↦ fderiv ℝ (fderiv ℝ F) x + fderiv ℝ (fderiv ℝ G) x :=
    funext fun x ↦ by rw [hfd1]; exact fderiv_add (hdfF x) (hdfG x)
  exact ⟨hcF.add hcG, hpF.add hpG, hfd1 ▸ hd1F.add hd1G, hfd2 ▸ hd2F.add hd2G⟩

/-- Closure of `ProbabilityTheory.IsAdmissibleObservable` under scalar multiplication. -/
theorem IsAdmissibleObservable.const_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) {F : E → ℝ} (hF : IsAdmissibleObservable F) :
    IsAdmissibleObservable (fun x ↦ c * F x) := by
  rcases hF with ⟨hcF, hpF, hd1F, hd2F⟩
  have hdF : Differentiable ℝ F := hcF.differentiable (by simp)
  have hdfF : Differentiable ℝ (fderiv ℝ F) :=
    (hcF.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  have hfun0 : (fun y ↦ c * F y) = c • F := rfl
  have hfd1 : fderiv ℝ (fun y ↦ c * F y) = c • fderiv ℝ F := funext fun y ↦ by
    rw [hfun0]; exact fderiv_const_smul (hdF y) c
  refine ⟨contDiff_const.mul hcF, hpF.const_mul c,
    (hd1F.const_mul c).mono fun x ↦ ?_, (hd2F.const_mul c).mono fun x ↦ ?_⟩
  · refine le_of_eq ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hfd1, Pi.smul_apply,
      norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _)]
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, hfd1, fderiv_const_smul (hdfF x) c,
      abs_of_nonneg (ContinuousLinearMap.opNorm_nonneg _), abs_mul,
      abs_of_nonneg (ContinuousLinearMap.opNorm_nonneg _), ← Real.norm_eq_abs]
    exact ContinuousLinearMap.opNorm_smul_le c (fderiv ℝ (fderiv ℝ F) x)

/-- Smoothness and polynomial growth of the first and second coordinate partial derivatives
$\partial_i F$ and $\partial_i^2 F$ of an admissible observable $F$. -/
theorem IsAdmissibleObservable.coordPartial_contDiff_and_poly {ι : Type*} [Fintype ι]
    [DecidableEq ι] (i : ι) {F : (ι → ℝ) → ℝ} (hF : IsAdmissibleObservable F) :
    ContDiff ℝ ∞ (coordPartial i F) ∧ HasPolynomialGrowth (coordPartial i F) ∧
      ContDiff ℝ ∞ (coordPartial i (coordPartial i F)) ∧
      HasPolynomialGrowth (coordPartial i (coordPartial i F)) := by
  rw [isAdmissibleObservable_iff_fderiv] at hF
  rcases hF with ⟨hcF, _, ⟨C1, k1, hC1, hb1⟩, ⟨C2, k2, hC2, hb2⟩⟩
  have hdF : Differentiable ℝ F := hcF.differentiable (by simp)
  have hdfF : Differentiable ℝ (fderiv ℝ F) :=
    (hcF.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  let v : ι → ℝ := Pi.single i 1
  have hv_norm : ‖v‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro j; by_cases h : j = i <;> simp [v, h]
  have hcp1 : coordPartial i F = fun x ↦ fderiv ℝ F x v :=
    funext fun _ ↦ hdF.differentiableAt.lineDeriv_eq_fderiv
  have hc1 : ContDiff ℝ ∞ (coordPartial i F) := contDiff_coordPartial i hcF
  have hp1 : HasPolynomialGrowth (coordPartial i F) := ⟨C1, k1, hC1, fun x ↦ by
    rw [Real.norm_eq_abs, hcp1]
    exact ((fderiv ℝ F x).le_opNorm v).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hv_norm).trans (hb1 x))⟩
  have hcp2 : coordPartial i (coordPartial i F) = fun x ↦ fderiv ℝ (fderiv ℝ F) x v v := by
    ext x; rw [coordPartial_apply, hcp1]
    have hd1 : HasFDerivAt (fun y ↦ fderiv ℝ F y v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ F) x)) x :=
      ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt).comp x (hdfF x).hasFDerivAt
    rw [hd1.differentiableAt.lineDeriv_eq_fderiv, hd1.fderiv]; rfl
  have hp2 : HasPolynomialGrowth (coordPartial i (coordPartial i F)) := ⟨C2, k2, hC2, fun x ↦ by
    have hv1 : ‖fderiv ℝ (fderiv ℝ F) x v‖ ≤ ‖fderiv ℝ (fderiv ℝ F) x‖ :=
      ((fderiv ℝ (fderiv ℝ F) x).le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv_norm)
    rw [Real.norm_eq_abs, hcp2]
    exact ((fderiv ℝ (fderiv ℝ F) x v).le_opNorm v).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hv_norm).trans (hv1.trans (hb2 x)))⟩
  exact ⟨hc1, hp1, contDiff_coordPartial i hc1, hp2⟩

/-- Every constant function $x \mapsto c$ satisfies `ProbabilityTheory.IsAdmissibleObservable`. -/
theorem isAdmissibleObservable_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) : IsAdmissibleObservable (fun _ : E ↦ c) := by
  rw [isAdmissibleObservable_iff_fderiv]
  have h1 : fderiv ℝ (fun _ : E ↦ c) = fun _ ↦ 0 := funext fun _ ↦ fderiv_const_apply c
  have h2 : fderiv ℝ (fderiv ℝ (fun _ : E ↦ c)) = fun _ ↦ 0 := by
    rw [h1]; exact funext fun _ ↦ fderiv_const_apply 0
  exact ⟨contDiff_const, hasPolynomialGrowth_const c,
    h1 ▸ hasPolynomialGrowth_const 0, h2 ▸ hasPolynomialGrowth_const 0⟩

/-- Coordinate linear evaluation $x \mapsto x_i$ satisfies
`ProbabilityTheory.IsAdmissibleObservable` on $\iota \to \mathbb{R}$. -/
theorem isAdmissibleObservable_eval {ι : Type*} [Fintype ι] (i : ι) :
    IsAdmissibleObservable (fun x : ι → ℝ ↦ x i) := by
  rw [isAdmissibleObservable_iff_fderiv]
  let L : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hfd1 : fderiv ℝ (fun x : ι → ℝ ↦ x i) = fun _ ↦ L := funext fun _ ↦ L.fderiv
  have hfd2 : fderiv ℝ (fderiv ℝ (fun x : ι → ℝ ↦ x i)) = fun _ ↦ 0 := by
    rw [hfd1]; exact funext fun _ ↦ fderiv_const_apply L
  refine ⟨L.contDiff, ⟨1, 1, zero_le_one, fun x ↦ ?_⟩,
    hfd1 ▸ hasPolynomialGrowth_const L, hfd2 ▸ hasPolynomialGrowth_const 0⟩
  rw [pow_one, one_mul]; exact (norm_le_pi_norm x i).trans (by linarith)

end CoordinateOperatorsAndAdmissibleObservables

end ProbabilityTheory
