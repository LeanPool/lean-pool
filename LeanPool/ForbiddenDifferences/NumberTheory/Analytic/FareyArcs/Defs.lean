/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Ported from PaperLib at the initial release.
https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/NumberTheory/Analytic/FareyArcs/Defs.lean
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Nearest-Integer Distance, Standard Additive Character, and Trigonometric Polynomials

This module establishes the foundational periodic and exponential primitives for the Farey
circle-method dissection:

- The nearest-integer distance `Real.distInt` and the guarded reciprocal geometric-sum cap
  `Real.expSumCap`, together with periodicity, subadditivity, continuity, and monotonicity
  (`Real.distInt_add_le`, `Real.distInt_sub_le`, `Real.continuous_distInt`,
  `Real.expSumCap_mono_left`).
- The standard $1$-periodic additive character `CircleMethod.stdExp`, its bridge to Mathlib's
  primitive additive character modulo $q$ (`CircleMethod.stdExp_div_eq_stdAddChar`), its
  derivative and Lipschitz estimates (`CircleMethod.hasDerivAt_stdExp`,
  `CircleMethod.norm_stdExp_sub_stdExp_le`), and finite trigonometric polynomials
  `CircleMethod.trigPoly`.

## Main declarations

- `Real.distInt`, `Real.expSumCap`: distance to the nearest integer and guarded reciprocal cap.
- `Real.distInt_add_le`, `Real.distInt_sub_le`, `Real.continuous_distInt`,
  `Real.expSumCap_mono_left`: triangle inequalities, continuity, and monotonicity of the cap.
- `CircleMethod.stdExp`, `CircleMethod.stdExp_div_eq_stdAddChar`: standard $1$-periodic additive
  character and its identification with `ZMod.stdAddChar` at rational arguments.
- `CircleMethod.hasDerivAt_stdExp`, `CircleMethod.norm_stdExp_sub_stdExp_le`: derivative and
  Lipschitz bound for `CircleMethod.stdExp`.
- `CircleMethod.trigPoly`, `CircleMethod.trigPoly_periodic`, `CircleMethod.continuous_trigPoly`:
  finite trigonometric polynomials, $1$-periodicity, and continuity.
-/

public section

namespace Real

/-! ### Distance to the nearest integer and guarded reciprocal cap -/

/-- Distance $\|\beta\| = |\beta - \mathrm{round}(\beta)|$ from $\beta \in \mathbb{R}$ to the
nearest integer. -/
noncomputable def distInt (β : ℝ) : ℝ := |β - round β|

/-- Definitional equality for `Real.distInt`. -/
theorem distInt_def (β : ℝ) : distInt β = |β - round β| := by rfl

/-- The nearest-integer distance at $0$ vanishes. -/
@[simp, grind =] theorem distInt_zero : distInt 0 = 0 := by simp [distInt]

/-- The nearest-integer distance at $1$ vanishes. -/
@[simp, grind =] theorem distInt_one : distInt 1 = 0 := by simp [distInt]

/-- Every integer has nearest-integer distance $0$. -/
@[simp, grind =] theorem distInt_intCast (m : ℤ) : distInt m = 0 := by simp [distInt]

/-- Every natural number has nearest-integer distance $0$. -/
@[simp, grind =] theorem distInt_natCast (n : ℕ) : distInt n = 0 := by simp [distInt]

/-- The nearest-integer distance is nonnegative. -/
theorem distInt_nonneg (β : ℝ) : 0 ≤ distInt β := abs_nonneg _

/-- Every real number lies within $1/2$ of an integer. -/
theorem distInt_le_half (β : ℝ) : distInt β ≤ 1 / 2 := abs_sub_round β

/-- For every integer $m \in \mathbb{Z}$, $\|\beta\| \le |\beta - m|$. -/
theorem distInt_le_abs_sub_int (β : ℝ) (m : ℤ) : distInt β ≤ |β - m| := round_le β m

/-- For every $\beta \in \mathbb{R}$, some integer $m \in \mathbb{Z}$ attains
$\|\beta\| = |\beta - m|$. -/
theorem exists_int_distInt_eq (β : ℝ) : ∃ m : ℤ, distInt β = |β - m| := ⟨round β, rfl⟩

/-- Evenness $\|-\beta\| = \|\beta\|$ of the nearest-integer distance. -/
@[simp, grind =]
theorem distInt_neg (β : ℝ) : distInt (-β) = distInt β := by
  have hle : ∀ x : ℝ, distInt (-x) ≤ distInt x := fun x ↦ by
    calc distInt (-x) ≤ |-x - (-round x : ℤ)| := distInt_le_abs_sub_int (-x) (-round x)
      _ = |-(x - round x)| := by push_cast; ring_nf
      _ = distInt x := abs_neg _
  exact le_antisymm (hle β) (by simpa using hle (-β))

/-- Integer-translation invariance $\|\beta + m\| = \|\beta\|$ of `Real.distInt`. -/
@[simp, grind =]
theorem distInt_add_intCast (β : ℝ) (m : ℤ) : distInt (β + m) = distInt β := by
  simp [distInt, round_add_intCast, add_sub_add_right_eq_sub]

/-- Integer-subtraction invariance $\|\beta - m\| = \|\beta\|$ of `Real.distInt`. -/
@[simp, grind =]
theorem distInt_sub_intCast (β : ℝ) (m : ℤ) : distInt (β - m) = distInt β := by
  simp [distInt, round_sub_intCast, sub_sub_sub_cancel_right]

/-- Periodicity of `Real.distInt` with period $1$. -/
theorem distInt_add_one (β : ℝ) : distInt (β + 1) = distInt β := by
  simpa using distInt_add_intCast β 1

/-- Unit-shift invariance $\|\beta - 1\| = \|\beta\|$. -/
theorem distInt_sub_one (β : ℝ) : distInt (β - 1) = distInt β := by
  simpa using distInt_sub_intCast β 1

/-- Symmetry $\|\alpha - \beta\| = \|\beta - \alpha\|$. -/
theorem distInt_sub_comm (α β : ℝ) : distInt (α - β) = distInt (β - α) := by
  rw [← distInt_neg, neg_sub]

/-- Subadditivity $\|\alpha + \beta\| \le \|\alpha\| + \|\beta\|$ of the nearest-integer
distance. -/
theorem distInt_add_le (α β : ℝ) : distInt (α + β) ≤ distInt α + distInt β := by
  calc distInt (α + β)
      ≤ |α + β - ((round α + round β : ℤ) : ℝ)| := distInt_le_abs_sub_int (α + β) _
    _ = |(α - round α) + (β - round β)| := by push_cast; ring_nf
    _ ≤ |α - round α| + |β - round β| := abs_add_le _ _
    _ = distInt α + distInt β := rfl

/-- Triangle inequality $\|\alpha - \gamma\| \le \|\alpha - \beta\| + \|\beta - \gamma\|$. -/
theorem distInt_sub_le (α β γ : ℝ) : distInt (α - γ) ≤ distInt (α - β) + distInt (β - γ) := by
  rw [show α - γ = (α - β) + (β - γ) by ring]
  exact distInt_add_le (α - β) (β - γ)

/-- Characterization of vanishing nearest-integer distance: $\|\beta\| = 0$ if and only if
$\beta$ is an integer. -/
theorem distInt_eq_zero_iff {β : ℝ} : distInt β = 0 ↔ ∃ m : ℤ, β = m := by
  refine ⟨fun h ↦ ?_, fun ⟨m, hm⟩ ↦ hm ▸ distInt_intCast m⟩
  rw [distInt_def, abs_eq_zero, sub_eq_zero] at h
  exact ⟨round β, h⟩

/-- The nearest-integer distance is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_distInt : Continuous distInt := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun α β ↦ ?_)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have h1 : distInt α ≤ distInt (α - β) + distInt β := by simpa using distInt_add_le (α - β) β
    have h2 : distInt (α - β) ≤ |α - β| := by simpa using distInt_le_abs_sub_int (α - β) 0
    linarith
  · have h1 : distInt β ≤ distInt (β - α) + distInt α := by simpa using distInt_add_le (β - α) α
    have h2 : distInt (β - α) ≤ |α - β| := by
      rw [abs_sub_comm]
      simpa using distInt_le_abs_sub_int (β - α) 0
    linarith

/-- Guarded reciprocal geometric-sum cap $\kappa(Y, \beta)$, equal to $Y$ when $\|\beta\| = 0$
and $\min(Y, \|\beta\|^{-1})$ when $\|\beta\| > 0$. -/
noncomputable def expSumCap (Y β : ℝ) : ℝ :=
  if distInt β = 0 then Y else min Y (distInt β)⁻¹

/-- Definitional equality for `Real.expSumCap`. -/
theorem expSumCap_def (Y β : ℝ) :
    expSumCap Y β = if distInt β = 0 then Y else min Y (distInt β)⁻¹ := by rfl

/-- Evaluation of `Real.expSumCap` when $\|\beta\| = 0$. -/
@[simp, grind =]
theorem expSumCap_of_distInt_eq_zero {Y β : ℝ} (h : distInt β = 0) : expSumCap Y β = Y := by
  simp [expSumCap, h]

/-- Evaluation of `Real.expSumCap` when $\|\beta\| > 0$. -/
theorem expSumCap_of_distInt_pos {Y β : ℝ} (h : 0 < distInt β) :
    expSumCap Y β = min Y (distInt β)⁻¹ := by
  simp [expSumCap, h.ne']

/-- Nonnegativity of `Real.expSumCap` for $Y \ge 0$. -/
theorem expSumCap_nonneg {Y : ℝ} (hY : 0 ≤ Y) (β : ℝ) : 0 ≤ expSumCap Y β := by
  by_cases h : distInt β = 0
  · simp [h, hY]
  · simp only [expSumCap, h, ↓reduceIte, le_min_iff, inv_nonneg]
    exact ⟨hY, distInt_nonneg β⟩

/-- The guarded cap $\kappa(Y, \beta)$ never exceeds $Y$. -/
theorem expSumCap_le_left (Y β : ℝ) : expSumCap Y β ≤ Y := by
  by_cases h : distInt β = 0 <;> simp [expSumCap, h]

/-- When $\|\beta\| > 0$, the guarded cap $\kappa(Y, \beta)$ is at most $\|\beta\|^{-1}$. -/
theorem expSumCap_le_inv_distInt {Y β : ℝ} (h : 0 < distInt β) :
    expSumCap Y β ≤ (distInt β)⁻¹ := by
  rw [expSumCap_of_distInt_pos h]
  exact min_le_right Y (distInt β)⁻¹

/-- Monotonicity of `Real.expSumCap` in the cap parameter $Y$. -/
theorem expSumCap_mono_left {Y₁ Y₂ : ℝ} (h : Y₁ ≤ Y₂) (β : ℝ) :
    expSumCap Y₁ β ≤ expSumCap Y₂ β := by
  by_cases hβ : distInt β = 0
  · simp [hβ, h]
  · simp only [expSumCap, hβ, ↓reduceIte]
    exact min_le_min_right _ h

/-- Evenness $\kappa(Y, -\beta) = \kappa(Y, \beta)$ in the frequency argument. -/
@[simp, grind =]
theorem expSumCap_neg_right (Y β : ℝ) : expSumCap Y (-β) = expSumCap Y β := by simp [expSumCap]

/-- Integer-translation invariance $\kappa(Y, \beta + m) = \kappa(Y, \beta)$ of `Real.expSumCap`. -/
@[simp, grind =]
theorem expSumCap_add_intCast_right (Y β : ℝ) (m : ℤ) :
    expSumCap Y (β + m) = expSumCap Y β := by simp [expSumCap]

/-- Integer-subtraction invariance $\kappa(Y, \beta - m) = \kappa(Y, \beta)$ of `Real.expSumCap`. -/
@[simp, grind =]
theorem expSumCap_sub_intCast_right (Y β : ℝ) (m : ℤ) :
    expSumCap Y (β - m) = expSumCap Y β := by simp [expSumCap]

end Real

namespace CircleMethod

/-! ### Standard additive character and trigonometric polynomials -/

/-- The standard $1$-periodic additive character $e(\alpha) = \exp(2\pi i \alpha)$ on
$\mathbb{R}$. -/
noncomputable def stdExp (α : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * α)

/-- Definitional equality for `CircleMethod.stdExp`. -/
theorem stdExp_def (α : ℝ) : stdExp α = Complex.exp (2 * Real.pi * Complex.I * α) := by rfl

/-- Evaluation $e(0) = 1$ of `CircleMethod.stdExp`. -/
@[simp, grind =] theorem stdExp_zero : stdExp 0 = 1 := by simp [stdExp]

/-- Additivity $e(\alpha + \beta) = e(\alpha)\,e(\beta)$. -/
theorem stdExp_add (α β : ℝ) : stdExp (α + β) = stdExp α * stdExp β := by
  rw [stdExp_def, stdExp_def, stdExp_def, ← Complex.exp_add]; push_cast; ring_nf

/-- Subtraction law $e(\alpha - \beta) = e(\alpha) / e(\beta)$. -/
theorem stdExp_sub (α β : ℝ) : stdExp (α - β) = stdExp α / stdExp β := by
  rw [stdExp_def, stdExp_def, stdExp_def, ← Complex.exp_sub]; push_cast; ring_nf

/-- Inversion law $e(-\alpha) = e(\alpha)^{-1}$. -/
theorem stdExp_neg (α : ℝ) : stdExp (-α) = (stdExp α)⁻¹ := by
  rw [stdExp_def, stdExp_def, ← Complex.exp_neg]; push_cast; ring_nf

/-- Complex conjugation $\overline{e(\alpha)} = e(-\alpha)$. -/
theorem star_stdExp (α : ℝ) : star (stdExp α) = stdExp (-α) := by
  rw [stdExp_def, stdExp_def, Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring_nf

/-- Unit modulus $|e(\alpha)| = 1$ of the standard additive character. -/
@[simp, grind =]
theorem norm_stdExp (α : ℝ) : ‖stdExp α‖ = 1 := by
  rw [stdExp_def, show (2 * Real.pi * Complex.I * α : ℂ) =
    ((2 * Real.pi * α : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The standard additive character $e(\alpha)$ is everywhere nonzero. -/
@[simp] theorem stdExp_ne_zero (α : ℝ) : stdExp α ≠ 0 := Complex.exp_ne_zero _

/-- At every integer $m \in \mathbb{Z}$, $e(m) = 1$. -/
@[simp, grind =]
theorem stdExp_intCast (m : ℤ) : stdExp m = 1 := by
  rw [stdExp_def, show (2 * Real.pi * Complex.I * (m : ℝ) : ℂ) =
    m * (2 * Real.pi * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I m

/-- At every natural number $n \in \mathbb{N}$, $e(n) = 1$. -/
@[simp, grind =] theorem stdExp_natCast (n : ℕ) : stdExp n = 1 := by exact_mod_cast stdExp_intCast n

/-- Evaluation $e(1) = 1$ of `CircleMethod.stdExp`. -/
@[simp, grind =] theorem stdExp_one : stdExp 1 = 1 := by simpa using stdExp_natCast 1

/-- Integer-translation invariance $e(\alpha + m) = e(\alpha)$ of `CircleMethod.stdExp`. -/
@[simp, grind =]
theorem stdExp_add_intCast (α : ℝ) (m : ℤ) : stdExp (α + m) = stdExp α := by
  rw [stdExp_add, stdExp_intCast, mul_one]

/-- Integer-subtraction invariance $e(\alpha - m) = e(\alpha)$ of `CircleMethod.stdExp`. -/
@[simp, grind =]
theorem stdExp_sub_intCast (α : ℝ) (m : ℤ) : stdExp (α - m) = stdExp α := by
  rw [stdExp_sub, stdExp_intCast, div_one]

/-- Unit-shift invariance $e(\alpha + 1) = e(\alpha)$ of `CircleMethod.stdExp`. -/
@[simp, grind =]
theorem stdExp_add_one (α : ℝ) : stdExp (α + 1) = stdExp α := by
  simpa using stdExp_add_intCast α 1

/-- The standard additive character $e(\alpha)$ is $1$-periodic. -/
theorem stdExp_periodic : Function.Periodic stdExp 1 := stdExp_add_one

/-- Natural-number multiple law $e(n\alpha) = e(\alpha)^n$. -/
theorem stdExp_nat_mul (n : ℕ) (α : ℝ) : stdExp (n * α) = stdExp α ^ n := by
  rw [stdExp_def, stdExp_def, ← Complex.exp_natCast_mul]; push_cast; ring_nf

/-- Integer multiple law $e(m\alpha) = e(\alpha)^m$. -/
theorem stdExp_int_mul (m : ℤ) (α : ℝ) : stdExp (m * α) = stdExp α ^ m := by
  rw [stdExp_def, stdExp_def, ← Complex.exp_intCast_mul]; push_cast; ring_nf

/-- Continuity of `CircleMethod.stdExp`. -/
@[fun_prop]
theorem continuous_stdExp : Continuous stdExp := by
  rw [show stdExp = fun α : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * α) from funext stdExp_def]
  fun_prop

/-- Real derivative $e'(\alpha) = 2\pi i\, e(\alpha)$ of the standard additive character. -/
theorem hasDerivAt_stdExp (α : ℝ) :
    HasDerivAt stdExp (2 * Real.pi * Complex.I * stdExp α) α := by
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * (Real.pi : ℂ) * Complex.I * t)
      (2 * Real.pi * Complex.I * 1) α :=
    (Complex.ofRealCLM.hasDerivAt (x := α)).const_mul (2 * (Real.pi : ℂ) * Complex.I)
  have hcexp := hlin.cexp
  rw [mul_one, mul_comm (Complex.exp _) _] at hcexp
  exact hcexp

/-- Lipschitz estimate $|e(\alpha) - e(\beta)| \le 2\pi |\alpha - \beta|$. -/
theorem norm_stdExp_sub_stdExp_le (α β : ℝ) :
    ‖stdExp α - stdExp β‖ ≤ 2 * Real.pi * |α - β| := by
  have hfac : stdExp α - stdExp β = stdExp β * (stdExp (α - β) - 1) := by
    rw [mul_sub, mul_one, ← stdExp_add, add_comm, sub_add_cancel]
  have hexp : stdExp (α - β) = Complex.exp (Complex.I * ((2 * Real.pi * (α - β) : ℝ) : ℂ)) := by
    rw [stdExp_def]
    push_cast
    ring_nf
  rw [hfac, norm_mul, norm_stdExp, one_mul, hexp, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show (2 * Real.pi * (α - β)) / 2 = Real.pi * (α - β) by ring, Real.norm_eq_abs, abs_mul,
    abs_of_pos (two_pos : (0 : ℝ) < 2)]
  calc 2 * |Real.sin (Real.pi * (α - β))|
      ≤ 2 * |Real.pi * (α - β)| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two
    _ = 2 * Real.pi * |α - β| := by rw [abs_mul, abs_of_pos Real.pi_pos, mul_assoc]

/-- Bridge from rational arguments of `CircleMethod.stdExp` to Mathlib's primitive additive
character `ZMod.stdAddChar` modulo $q$. -/
theorem stdExp_div_eq_stdAddChar {q : ℕ} [NeZero q] (m : ℤ) :
    stdExp ((m : ℝ) / q) = ZMod.stdAddChar (m : ZMod q) := by
  rw [ZMod.stdAddChar_coe, stdExp_def]; push_cast; ring_nf

/-- Finite trigonometric polynomial $S_c(M, N; \alpha) = \sum_{n = M + 1}^{M + N} c_n e(n\alpha)$
associated to coefficients $c : \mathbb{Z} \to \mathbb{C}$. -/
noncomputable def trigPoly (c : ℤ → ℂ) (M : ℤ) (N : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc M (M + N), c n * stdExp (n * α)

/-- Definitional equality for `CircleMethod.trigPoly`. -/
theorem trigPoly_def (c : ℤ → ℂ) (M : ℤ) (N : ℕ) (α : ℝ) :
    trigPoly c M N α = ∑ n ∈ Finset.Ioc M (M + N), c n * stdExp (n * α) := by rfl

/-- The empty trigonometric polynomial ($N = 0$) vanishes identically. -/
@[simp, grind =]
theorem trigPoly_zero (c : ℤ → ℂ) (M : ℤ) (α : ℝ) : trigPoly c M 0 α = 0 := by simp [trigPoly]

/-- Every trigonometric polynomial `CircleMethod.trigPoly c M N` is $1$-periodic. -/
theorem trigPoly_periodic (c : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    Function.Periodic (trigPoly c M N) 1 := by
  intro α
  simp only [trigPoly_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show (n : ℝ) * (α + 1) = n * α + (n : ℝ) by ring, stdExp_add_intCast]

/-- Continuity of finite trigonometric polynomials `CircleMethod.trigPoly`. -/
theorem continuous_trigPoly (c : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    Continuous (trigPoly c M N) := by
  rw [show trigPoly c M N = fun α ↦ ∑ n ∈ Finset.Ioc M (M + N), c n * stdExp (n * α) from
    funext (trigPoly_def c M N)]
  fun_prop

end CircleMethod
