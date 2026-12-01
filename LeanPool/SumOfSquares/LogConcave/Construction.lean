/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.LogConcave.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# A finite discounted resolvent from Gaussian integrals

Let `b` be a **smooth drift** with curvature in `[κ, Λ]`
(`ProbabilityTheory.LogConcave.IsSmoothDrift`): `C³`, `Db` symmetric with `κ I ≤ Db ≤ Λ I`
(`0 ≤ κ ≤ Λ`), `‖D²b‖ ≤ M₃`, and `‖D³b‖ ≤ M₄` (for `b = ∇V` these bound `D³V`, `D⁴V`). For a
step `h > 0` with `2Λh ≤ 1` put `P_h f(x) = E f(x - h b(x) + √(2h) G)`, one integral against the
standard Gaussian `G` on `ℝ^ι` (`ProbabilityTheory.LogConcave.stepOp`), `F_j = P_h^j f`, and, for
a discount `s ≥ 0` with `s + κ > 0` and `ρ = 1/(1 + s h)`, the **discounted sum**
`u = h ρ ∑_{j<n} ρ^j F_j` (`ProbabilityTheory.LogConcave.discountedSum`). The strongly
log-concave case is `s = 0`, `κ > 0`, `f = id`: `u = h ∑_{j<n} F_j`.

* `ProbabilityTheory.LogConcave.HasBoundedDerivs f L₁ L₂ L₃`: `f` is `C³` with `‖D^r f‖ ≤ L_r`.
  Such `f` is `L₁`-Lipschitz and has polynomial growth through order three; the identity has
  the bounds `1, 0, 0` (`hasBoundedDerivs_id`); the bounds add, scale, and compose
  (`HasBoundedDerivs.add`, `HasBoundedDerivs.const_smul`, `HasBoundedDerivs.comp`).
* **Gaussian smoothing** `T_c G(y) = E G(y + c G)`
  (`ProbabilityTheory.LogConcave.gaussianSmooth`): for `G` with bounded continuous derivative,
  `D(T_c G) = T_c (DG)` (`ProbabilityTheory.LogConcave.hasFDerivAt_gaussianSmooth`), so `T_c`
  keeps the bounds of the first three derivatives (`HasBoundedDerivs.gaussianSmooth`); Lipschitz
  functions of `y + c G` are integrable
  (`ProbabilityTheory.LogConcave.integrable_comp_add_smul_stdGaussian`).
* **One step contracts** (`ProbabilityTheory.LogConcave.IsSmoothDrift.norm_step_sub_le`):
  `‖(x - h b(x)) - (y - h b(y))‖ ≤ (1 - κh) ‖x - y‖` for `0 ≤ h`, `2Λh ≤ 1`.
* **Contraction** (`ProbabilityTheory.LogConcave.IsSmoothDrift.norm_iterate_stepOp_sub_le`): if
  `f` is `L`-Lipschitz, then `F_j` is `L (1 - κh)^j`-Lipschitz.
* **Derivative bounds**
  (`ProbabilityTheory.LogConcave.IsSmoothDrift.hasBoundedDerivs_discountedSum`): if
  `‖D^r f‖ ≤ L_r` for `r = 1, 2, 3`, then, uniformly in `h` and `n`, with `c = s + κ`:
  `‖Du‖ ≤ L₁/c`, `‖D²u‖ ≤ L₂/c + L₁ M₃/c²`, and
  `‖D³u‖ ≤ L₃/c + 3 L₂ M₃/c² + L₁ (M₄/c² + 3 M₃²/c³)`. For `f = id`: `1/c`, `M₃/c²`,
  `M₄/c² + 3 M₃²/c³`.
* **Telescoping** (`ProbabilityTheory.LogConcave.IsSmoothDrift.discountedSum_telescope`):
  `s u - (P_h u - u)/h = f - ρ^n F_n` for Lipschitz `f`.

**Proof sketch.** A symmetric `T` with `0 ≤ ⟨Tv, v⟩ ≤ M ‖v‖²` has `‖T‖ ≤ M`
(`ProbabilityTheory.LogConcave.norm_le_of_inner_le`). This applies to `I - h Db`, whose form
lies between `(1 - Λh) ‖v‖² ≥ 0` and `(1 - κh) ‖v‖²`; the mean value theorem gives
the one-step contraction, and integrating `‖f(φ x + c g) - f(φ y + c g)‖ ≤ L ‖φ x - φ y‖` gives
the Lipschitz bound of `P_h f`. Write `P_h G = T_c G ∘ φ` with `T_c G(y) = E G(y + c G)`,
`c = √(2h)`, `φ(x) = x - h b(x)`. Differentiating under the integral, `D^r (T_c G) = T_c (D^r G)`,
so `T_c` keeps the bounds `A, B, C` of `DG, D²G, D³G`. The chain rule and the Leibniz rule for
`D(G ∘ φ) = DG(φ) ∘ Dφ`, with `‖Dφ‖ ≤ σ = 1 - κh`, `‖D²φ‖ ≤ h M₃`, `‖D³φ‖ ≤ h M₄`, give
`A_j = σ^j L₁`, `B_{j+1} = σ² B_j + h M₃ A_j`, `C_{j+1} = σ³ C_j + 3h M₃ σ B_j + h M₄ A_j`.
A nonnegative sequence with `x_{j+1} = a x_j + y_j` has
`(1 - ρa) ∑_{j<n} ρ^j x_j ≤ x_0 + ρ ∑_{j<n} ρ^j y_j`; with `1 - ρσ = (s + κ) h ρ` and
`σ³ ≤ σ² ≤ σ ≤ 1` this bounds `h ρ ∑_{j<n} ρ^j (A_j, B_j, C_j)` as stated. Telescoping: `P_h` is
linear on Lipschitz functions, `ρ ∑_{j<n} ρ^j F_{j+1} = ∑_{j<n} ρ^j F_j + ρ^n F_n - f`, and
`ρ⁻¹ = 1 + s h`.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace ProbabilityTheory.LogConcave

section Defs

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- `f` is `C³` with `‖Df‖ ≤ L₁`, `‖D²f‖ ≤ L₂`, and `‖D³f‖ ≤ L₃` everywhere. -/
structure HasBoundedDerivs (f : E → F) (L₁ L₂ L₃ : ℝ) : Prop where
  /-- `f` is `C³`. -/
  contDiff : ContDiff ℝ 3 f
  /-- `‖Df‖ ≤ L₁`. -/
  norm_fderiv_le : ∀ x, ‖fderiv ℝ f x‖ ≤ L₁
  /-- `‖D²f‖ ≤ L₂`. -/
  norm_iteratedFDeriv_two_le : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ L₂
  /-- `‖D³f‖ ≤ L₃`. -/
  norm_iteratedFDeriv_three_le : ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ L₃

end Defs

variable {ι : Type*} [Fintype ι]

/-- A **smooth drift** with curvature in `[κ, Λ]`: `b` is `C³`, `Db` is symmetric with
`κ I ≤ Db ≤ Λ I`, `0 ≤ κ ≤ Λ`, and `‖D²b‖ ≤ M₃`, `‖D³b‖ ≤ M₄`. -/
structure IsSmoothDrift (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (κ Λ M₃ M₄ : ℝ) :
    Prop where
  /-- `b` is `C³`. -/
  contDiff : ContDiff ℝ 3 b
  /-- `κ ≥ 0`. -/
  curv_nonneg : 0 ≤ κ
  /-- `κ ≤ Λ`. -/
  curv_le : κ ≤ Λ
  /-- `Db` is symmetric. -/
  inner_fderiv_comm : ∀ x v w, ⟪fderiv ℝ b x v, w⟫ = ⟪v, fderiv ℝ b x w⟫
  /-- `κ I ≤ Db`. -/
  lower : ∀ x v, κ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ b x v, v⟫
  /-- `Db ≤ Λ I`. -/
  upper : ∀ x v, ⟪fderiv ℝ b x v, v⟫ ≤ Λ * ‖v‖ ^ 2
  /-- `‖D²b‖ ≤ M₃`. -/
  norm_iteratedFDeriv_two_le : ∀ x, ‖iteratedFDeriv ℝ 2 b x‖ ≤ M₃
  /-- `‖D³b‖ ≤ M₄`. -/
  norm_iteratedFDeriv_three_le : ∀ x, ‖iteratedFDeriv ℝ 3 b x‖ ≤ M₄

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- One step `P_h f(x) = E f(x - h b(x) + √(2h) G)`, for a standard Gaussian `G` on `ℝ^ι`. -/
noncomputable def stepOp (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (h : ℝ)
    (f : EuclideanSpace ℝ ι → F) (x : EuclideanSpace ℝ ι) : F :=
  ∫ g, f (x - h • b x + √(2 * h) • g) ∂stdGaussian (EuclideanSpace ℝ ι)

/-- The **discounted sum** `u = h ρ ∑_{j<n} ρ^j P_h^j f` with `ρ = 1/(1 + s h)`. -/
noncomputable def discountedSum (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s h : ℝ) (n : ℕ)
    (f : EuclideanSpace ℝ ι → F) : EuclideanSpace ℝ ι → F :=
  (h / (1 + s * h)) • ∑ j ∈ Finset.range n, ((1 + s * h)⁻¹ ^ j) • (stepOp b h)^[j] f


section Calculus

variable {E₀ F₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup F₀]
  [NormedSpace ℝ F₀]

/-- The chain rule bound `‖D(H ∘ φ)(x)‖ ≤ ‖DH(φ x)‖ ‖Dφ(x)‖`. -/
private lemma norm_fderiv_comp_le {H : E₀ → F₀} {φ : E₀ → E₀} (hH : Differentiable ℝ H)
    (hφ : Differentiable ℝ φ) (x : E₀) :
    ‖fderiv ℝ (H ∘ φ) x‖ ≤ ‖fderiv ℝ H (φ x)‖ * ‖fderiv ℝ φ x‖ := by
  rw [fderiv_comp x (hH _) (hφ x)]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- The chain rule `D(H ∘ φ) = DH(φ) ∘ Dφ`, as a bilinear composition. -/
private lemma fderiv_comp_eq {H : E₀ → F₀} {φ : E₀ → E₀} (hH : Differentiable ℝ H)
    (hφ : Differentiable ℝ φ) :
    fderiv ℝ (H ∘ φ) =
      fun y ↦ ContinuousLinearMap.compL ℝ E₀ E₀ F₀ (fderiv ℝ H (φ y)) (fderiv ℝ φ y) := by
  funext y
  rw [fderiv_comp y (hH _) (hφ y)]
  rfl

/-- The second-order chain rule bound
`‖D²(H ∘ φ)‖ ≤ ‖D²H(φ)‖ ‖Dφ‖² + ‖DH(φ)‖ ‖D²φ‖`. -/
private lemma norm_iteratedFDeriv_two_comp_le {H : E₀ → F₀} {φ : E₀ → E₀} (hH : ContDiff ℝ 2 H)
    (hφ : ContDiff ℝ 2 φ) (x : E₀) :
    ‖iteratedFDeriv ℝ 2 (H ∘ φ) x‖ ≤ ‖iteratedFDeriv ℝ 2 H (φ x)‖ * ‖fderiv ℝ φ x‖ ^ 2 +
      ‖fderiv ℝ H (φ x)‖ * ‖iteratedFDeriv ℝ 2 φ x‖ := by
  have hDH : ContDiff ℝ 1 (fderiv ℝ H) := hH.fderiv_right (by norm_num)
  have hDφ : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have hf : ContDiff ℝ 1 (fun y ↦ fderiv ℝ H (φ y)) := hDH.comp (hφ.of_le (by norm_num))
  rw [← norm_iteratedFDeriv_fderiv (n := 1),
    fderiv_comp_eq (hH.differentiable (by norm_num)) (hφ.differentiable (by norm_num))]
  refine ((ContinuousLinearMap.compL ℝ E₀ E₀ F₀).norm_iteratedFDeriv_le_of_bilinear_of_le_one
    hf hDφ x (by norm_num) (ContinuousLinearMap.norm_compL_le _ _ _ _)).trans ?_
  have e1 : ‖iteratedFDeriv ℝ 1 (fderiv ℝ φ) x‖ = ‖iteratedFDeriv ℝ 2 φ x‖ :=
    norm_iteratedFDeriv_fderiv
  have e2 : ‖iteratedFDeriv ℝ 1 (fun y ↦ fderiv ℝ H (φ y)) x‖ ≤
      ‖iteratedFDeriv ℝ 2 H (φ x)‖ * ‖fderiv ℝ φ x‖ := by
    rw [norm_iteratedFDeriv_one, norm_iteratedFDeriv_two_eq]
    exact norm_fderiv_comp_le (hDH.differentiable (by norm_num))
      (hφ.differentiable (by norm_num)) x
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
    Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero, Nat.reduceSub]
  simp only [norm_iteratedFDeriv_zero, e1]
  have := mul_le_mul_of_nonneg_right e2 (norm_nonneg (fderiv ℝ φ x))
  nlinarith [norm_nonneg (fderiv ℝ φ x)]

/-- The third-order chain rule bound, from the Leibniz rule for `DH(φ) ∘ Dφ`. -/
private lemma norm_iteratedFDeriv_three_comp_le {H : E₀ → F₀} {φ : E₀ → E₀} (hH : ContDiff ℝ 3 H)
    (hφ : ContDiff ℝ 3 φ) (x : E₀) :
    ‖iteratedFDeriv ℝ 3 (H ∘ φ) x‖ ≤ ‖fderiv ℝ H (φ x)‖ * ‖iteratedFDeriv ℝ 3 φ x‖ +
      2 * (‖iteratedFDeriv ℝ 2 H (φ x)‖ * ‖fderiv ℝ φ x‖) * ‖iteratedFDeriv ℝ 2 φ x‖ +
      (‖iteratedFDeriv ℝ 3 H (φ x)‖ * ‖fderiv ℝ φ x‖ ^ 2 +
        ‖iteratedFDeriv ℝ 2 H (φ x)‖ * ‖iteratedFDeriv ℝ 2 φ x‖) * ‖fderiv ℝ φ x‖ := by
  have hDH : ContDiff ℝ 2 (fderiv ℝ H) := hH.fderiv_right (by norm_num)
  have hDφ : ContDiff ℝ 2 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have hf : ContDiff ℝ 2 (fun y ↦ fderiv ℝ H (φ y)) := hDH.comp (hφ.of_le (by norm_num))
  rw [← norm_iteratedFDeriv_fderiv (n := 2),
    fderiv_comp_eq (hH.differentiable (by norm_num)) (hφ.differentiable (by norm_num))]
  refine ((ContinuousLinearMap.compL ℝ E₀ E₀ F₀).norm_iteratedFDeriv_le_of_bilinear_of_le_one
    hf hDφ x (by norm_num) (ContinuousLinearMap.norm_compL_le _ _ _ _)).trans ?_
  have e1 : ‖iteratedFDeriv ℝ 1 (fderiv ℝ φ) x‖ = ‖iteratedFDeriv ℝ 2 φ x‖ :=
    norm_iteratedFDeriv_fderiv
  have e2 : ‖iteratedFDeriv ℝ 2 (fderiv ℝ φ) x‖ = ‖iteratedFDeriv ℝ 3 φ x‖ :=
    norm_iteratedFDeriv_fderiv
  have e3 : ‖iteratedFDeriv ℝ 1 (fun y ↦ fderiv ℝ H (φ y)) x‖ ≤
      ‖iteratedFDeriv ℝ 2 H (φ x)‖ * ‖fderiv ℝ φ x‖ := by
    rw [norm_iteratedFDeriv_one, norm_iteratedFDeriv_two_eq]
    exact norm_fderiv_comp_le (hDH.differentiable (by norm_num))
      (hφ.differentiable (by norm_num)) x
  have e4 : ‖iteratedFDeriv ℝ 2 (fun y ↦ fderiv ℝ H (φ y)) x‖ ≤
      ‖iteratedFDeriv ℝ 3 H (φ x)‖ * ‖fderiv ℝ φ x‖ ^ 2 +
        ‖iteratedFDeriv ℝ 2 H (φ x)‖ * ‖iteratedFDeriv ℝ 2 φ x‖ := by
    have := norm_iteratedFDeriv_two_comp_le hDH (hφ.of_le (by norm_num)) x
    rwa [norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_two_eq] at this
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
    Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero, Nat.reduceSub,
    show Nat.choose 2 1 = 2 from rfl]
  simp only [norm_iteratedFDeriv_zero, e1, e2]
  have h3 := mul_le_mul_of_nonneg_right e3 (norm_nonneg (iteratedFDeriv ℝ 2 φ x))
  have h4 := mul_le_mul_of_nonneg_right e4 (norm_nonneg (fderiv ℝ φ x))
  push_cast
  nlinarith

end Calculus

section Bounds

variable {E₀ F₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup F₀]
  [NormedSpace ℝ F₀]

/-- Derivative bounds can be weakened. -/
protected theorem HasBoundedDerivs.mono {f : E₀ → F₀} {A B C A' B' C' : ℝ}
    (hf : HasBoundedDerivs f A B C) (hA : A ≤ A') (hB : B ≤ B') (hC : C ≤ C') :
    HasBoundedDerivs f A' B' C' :=
  ⟨hf.contDiff, fun x ↦ (hf.norm_fderiv_le x).trans hA,
    fun x ↦ (hf.norm_iteratedFDeriv_two_le x).trans hB,
    fun x ↦ (hf.norm_iteratedFDeriv_three_le x).trans hC⟩

/-- The zero function has vanishing derivatives. -/
theorem hasBoundedDerivs_zero : HasBoundedDerivs (0 : E₀ → F₀) 0 0 0 := by
  refine ⟨contDiff_const, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · simp
  · simp [show (0 : E₀ → F₀) = fun _ ↦ 0 from rfl, iteratedFDeriv_fun_zero]
  · simp [show (0 : E₀ → F₀) = fun _ ↦ 0 from rfl, iteratedFDeriv_fun_zero]

/-- `D^k (f + g) = D^k f + D^k g` for `k ≤ 3`. -/
private lemma iteratedFDeriv_add_of_le {f g : E₀ → F₀} {A B C A' B' C' : ℝ}
    (hf : HasBoundedDerivs f A B C) (hg : HasBoundedDerivs g A' B' C') {k : ℕ} (hk : k ≤ 3)
    (x : E₀) :
    iteratedFDeriv ℝ k (f + g) x = iteratedFDeriv ℝ k f x + iteratedFDeriv ℝ k g x :=
  iteratedFDeriv_add_apply (hf.contDiff.of_le (by exact_mod_cast hk)).contDiffAt
    (hg.contDiff.of_le (by exact_mod_cast hk)).contDiffAt

/-- Derivative bounds add. -/
protected theorem HasBoundedDerivs.add {f g : E₀ → F₀} {A B C A' B' C' : ℝ}
    (hf : HasBoundedDerivs f A B C) (hg : HasBoundedDerivs g A' B' C') :
    HasBoundedDerivs (f + g) (A + A') (B + B') (C + C') := by
  refine ⟨hf.contDiff.add hg.contDiff, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [← norm_iteratedFDeriv_one, iteratedFDeriv_add_of_le hf hg (by norm_num)]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_iteratedFDeriv_one]; exact hf.norm_fderiv_le x
    · rw [norm_iteratedFDeriv_one]; exact hg.norm_fderiv_le x
  · rw [iteratedFDeriv_add_of_le hf hg (by norm_num)]
    exact (norm_add_le _ _).trans
      (add_le_add (hf.norm_iteratedFDeriv_two_le x) (hg.norm_iteratedFDeriv_two_le x))
  · rw [iteratedFDeriv_add_of_le hf hg le_rfl]
    exact (norm_add_le _ _).trans
      (add_le_add (hf.norm_iteratedFDeriv_three_le x) (hg.norm_iteratedFDeriv_three_le x))

/-- Derivative bounds scale by `c ≥ 0`. -/
protected theorem HasBoundedDerivs.const_smul {f : E₀ → F₀} {A B C : ℝ}
    (hf : HasBoundedDerivs f A B C) {c : ℝ} (hc : 0 ≤ c) :
    HasBoundedDerivs (c • f) (c * A) (c * B) (c * C) := by
  have key : ∀ k : ℕ, k ≤ 3 → ∀ x, ‖iteratedFDeriv ℝ k (c • f) x‖ =
      c * ‖iteratedFDeriv ℝ k f x‖ := fun k hk x ↦ by
    rw [iteratedFDeriv_const_smul_apply (hf.contDiff.of_le (by exact_mod_cast hk)).contDiffAt,
      norm_smul, Real.norm_of_nonneg hc]
  refine ⟨hf.contDiff.const_smul c, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [← norm_iteratedFDeriv_one, key 1 (by norm_num), norm_iteratedFDeriv_one]
    exact mul_le_mul_of_nonneg_left (hf.norm_fderiv_le x) hc
  · rw [key 2 (by norm_num)]; exact mul_le_mul_of_nonneg_left (hf.norm_iteratedFDeriv_two_le x) hc
  · rw [key 3 le_rfl]; exact mul_le_mul_of_nonneg_left (hf.norm_iteratedFDeriv_three_le x) hc

/-- Derivative bounds of a finite sum. -/
theorem hasBoundedDerivs_sum_range {G : ℕ → E₀ → F₀} {A B C : ℕ → ℝ}
    (hG : ∀ j, HasBoundedDerivs (G j) (A j) (B j) (C j)) (n : ℕ) :
    HasBoundedDerivs (∑ j ∈ Finset.range n, G j) (∑ j ∈ Finset.range n, A j)
      (∑ j ∈ Finset.range n, B j) (∑ j ∈ Finset.range n, C j) := by
  induction n with
  | zero => simpa using (hasBoundedDerivs_zero : HasBoundedDerivs (0 : E₀ → F₀) 0 0 0)
  | succ n ih => simpa only [Finset.sum_range_succ] using HasBoundedDerivs.add ih (hG n)

/-- Derivative bounds of `H ∘ φ` from those of `H` and `‖D^r φ‖ ≤ s_r`. -/
protected theorem HasBoundedDerivs.comp {H : E₀ → F₀} {φ : E₀ → E₀} {A B C s₁ s₂ s₃ : ℝ}
    (hH : HasBoundedDerivs H A B C) (hφ : ContDiff ℝ 3 φ) (h₁ : ∀ x, ‖fderiv ℝ φ x‖ ≤ s₁)
    (h₂ : ∀ x, ‖iteratedFDeriv ℝ 2 φ x‖ ≤ s₂) (h₃ : ∀ x, ‖iteratedFDeriv ℝ 3 φ x‖ ≤ s₃) :
    HasBoundedDerivs (H ∘ φ) (s₁ * A) (s₁ ^ 2 * B + s₂ * A)
      (s₁ ^ 3 * C + 3 * s₁ * s₂ * B + s₃ * A) := by
  have hA : 0 ≤ A := (norm_nonneg _).trans (hH.norm_fderiv_le 0)
  have hB : 0 ≤ B := (norm_nonneg _).trans (hH.norm_iteratedFDeriv_two_le 0)
  have hC : 0 ≤ C := (norm_nonneg _).trans (hH.norm_iteratedFDeriv_three_le 0)
  have hs₁ : 0 ≤ s₁ := (norm_nonneg _).trans (h₁ 0)
  have hs₂ : 0 ≤ s₂ := (norm_nonneg _).trans (h₂ 0)
  refine ⟨hH.contDiff.comp hφ, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · refine (norm_fderiv_comp_le (hH.contDiff.differentiable (by norm_num))
      (hφ.differentiable (by norm_num)) x).trans ?_
    rw [mul_comm s₁]
    exact mul_le_mul (hH.norm_fderiv_le _) (h₁ x) (norm_nonneg _) hA
  · refine (norm_iteratedFDeriv_two_comp_le (hH.contDiff.of_le (by norm_num))
      (hφ.of_le (by norm_num)) x).trans ?_
    have e1 := mul_le_mul (hH.norm_iteratedFDeriv_two_le (φ x))
      (pow_le_pow_left₀ (norm_nonneg _) (h₁ x) 2) (by positivity) hB
    have e2 := mul_le_mul (hH.norm_fderiv_le (φ x)) (h₂ x) (norm_nonneg _) hA
    linarith
  · refine (norm_iteratedFDeriv_three_comp_le hH.contDiff hφ x).trans ?_
    have n1 := norm_nonneg (fderiv ℝ φ x)
    have n2 := norm_nonneg (iteratedFDeriv ℝ 2 φ x)
    have n3 := norm_nonneg (iteratedFDeriv ℝ 2 H (φ x))
    have e1 := mul_le_mul (hH.norm_fderiv_le (φ x)) (h₃ x) (norm_nonneg _) hA
    have e2 : ‖iteratedFDeriv ℝ 2 H (φ x)‖ * ‖fderiv ℝ φ x‖ ≤ B * s₁ :=
      mul_le_mul (hH.norm_iteratedFDeriv_two_le _) (h₁ x) n1 hB
    have e3 : ‖iteratedFDeriv ℝ 2 H (φ x)‖ * ‖fderiv ℝ φ x‖ * ‖iteratedFDeriv ℝ 2 φ x‖ ≤
        B * s₁ * s₂ := mul_le_mul e2 (h₂ x) n2 (by positivity)
    have e4 : ‖iteratedFDeriv ℝ 3 H (φ x)‖ * ‖fderiv ℝ φ x‖ ^ 2 ≤ C * s₁ ^ 2 :=
      mul_le_mul (hH.norm_iteratedFDeriv_three_le _) (pow_le_pow_left₀ n1 (h₁ x) 2)
        (by positivity) hC
    have e5 : ‖iteratedFDeriv ℝ 2 H (φ x)‖ * ‖iteratedFDeriv ℝ 2 φ x‖ ≤ B * s₂ :=
      mul_le_mul (hH.norm_iteratedFDeriv_two_le _) (h₂ x) n2 hB
    have e6 : (‖iteratedFDeriv ℝ 3 H (φ x)‖ * ‖fderiv ℝ φ x‖ ^ 2 +
        ‖iteratedFDeriv ℝ 2 H (φ x)‖ * ‖iteratedFDeriv ℝ 2 φ x‖) * ‖fderiv ℝ φ x‖ ≤
        (C * s₁ ^ 2 + B * s₂) * s₁ := mul_le_mul (add_le_add e4 e5) (h₁ x) n1 (by positivity)
    nlinarith

end Bounds

section Gaussian

variable {F₀ : Type*} [NormedAddCommGroup F₀]

/-- A function with `‖G x - G y‖ ≤ L ‖x - y‖` is continuous. -/
theorem continuous_of_norm_sub_le {G : EuclideanSpace ℝ ι → F₀} {L : ℝ}
    (hG : ∀ x y, ‖G x - G y‖ ≤ L * ‖x - y‖) : Continuous G := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨|L|, abs_nonneg L⟩) fun x y ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm]
  exact (hG x y).trans (mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _))

/-- A Lipschitz function of an affine image of a standard Gaussian is integrable. -/
theorem integrable_comp_add_smul_stdGaussian {G : EuclideanSpace ℝ ι → F₀} {L : ℝ}
    (hG : ∀ x y, ‖G x - G y‖ ≤ L * ‖x - y‖) (y : EuclideanSpace ℝ ι) (c : ℝ) :
    Integrable (fun g ↦ G (y + c • g)) (stdGaussian (EuclideanSpace ℝ ι)) := by
  have hc : Continuous fun g : EuclideanSpace ℝ ι ↦ G (y + c • g) :=
    (continuous_of_norm_sub_le hG).comp (by fun_prop)
  refine Integrable.mono' ((integrable_const ‖G y‖).add
    ((by simpa using integrable_norm_pow_stdGaussian (ι := ι) 1 :
      Integrable (fun g : EuclideanSpace ℝ ι ↦ ‖g‖) _).const_mul (|L| * |c|)))
    hc.aestronglyMeasurable
    (ae_of_all _ fun g ↦ ?_)
  have h1 := hG (y + c • g) y
  have h2 : ‖G (y + c • g)‖ ≤ ‖G y‖ + ‖G (y + c • g) - G y‖ := by
    simpa using norm_le_insert' (G (y + c • g)) (G y)
  simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at h1
  simp only [Pi.add_apply]
  have h3 : L * (|c| * ‖g‖) ≤ |L| * |c| * ‖g‖ := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self L) (by positivity)
  linarith

variable [NormedSpace ℝ F₀]

/-- The mean value theorem: a bound on `DG` makes `G` Lipschitz. -/
theorem norm_sub_le_of_norm_fderiv_le {G : EuclideanSpace ℝ ι → F₀} (hG : Differentiable ℝ G)
    {L : ℝ} (hL : ∀ x, ‖fderiv ℝ G x‖ ≤ L) (x y : EuclideanSpace ℝ ι) :
    ‖G x - G y‖ ≤ L * ‖x - y‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hG z) (fun z _ ↦ hL z) trivial trivial

/-- Gaussian smoothing `T_c G(y) = E G(y + c G)`. -/
noncomputable def gaussianSmooth (c : ℝ) (G : EuclideanSpace ℝ ι → F₀) (y : EuclideanSpace ℝ ι) :
    F₀ :=
  ∫ g, G (y + c • g) ∂stdGaussian (EuclideanSpace ℝ ι)

/-- Differentiation under the Gaussian integral: `D (T_c G) = T_c (DG)` for bounded continuous
`DG`. -/
theorem hasFDerivAt_gaussianSmooth {G : EuclideanSpace ℝ ι → F₀} (hG : Differentiable ℝ G) {L : ℝ}
    (hL : ∀ x, ‖fderiv ℝ G x‖ ≤ L) (hDG : Continuous (fderiv ℝ G)) (c : ℝ)
    (y : EuclideanSpace ℝ ι) :
    HasFDerivAt (gaussianSmooth c G) (gaussianSmooth c (fderiv ℝ G) y) y := by
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun x g ↦ fderiv ℝ G (x + c • g)) (bound := fun _ ↦ L) Filter.univ_mem
    (Filter.Eventually.of_forall fun x ↦ (hG.continuous.comp (by fun_prop)).aestronglyMeasurable)
    (integrable_comp_add_smul_stdGaussian (norm_sub_le_of_norm_fderiv_le hG hL) y c)
    ((hDG.comp (by fun_prop)).aestronglyMeasurable) (ae_of_all _ fun g x _ ↦ hL _)
    (integrable_const L) (ae_of_all _ fun g x _ ↦ ?_)
  have := (hG (x + c • g)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const (c • g))
  simpa [Function.comp_def] using this

/-- Gaussian smoothing of a bounded continuous function is continuous. -/
theorem continuous_gaussianSmooth {G : EuclideanSpace ℝ ι → F₀} (hG : Continuous G) {L : ℝ}
    (hL : ∀ x, ‖G x‖ ≤ L) (c : ℝ) : Continuous (gaussianSmooth c G) :=
  continuous_of_dominated (fun x ↦ (hG.comp (by fun_prop)).aestronglyMeasurable)
    (fun x ↦ ae_of_all _ fun g ↦ hL _) (integrable_const L)
    (ae_of_all _ fun g ↦ hG.comp (by fun_prop))

/-- Gaussian smoothing does not increase the supremum norm. -/
theorem norm_gaussianSmooth_le {G : EuclideanSpace ℝ ι → F₀} {L : ℝ} (hL : ∀ x, ‖G x‖ ≤ L) (c : ℝ)
    (y : EuclideanSpace ℝ ι) : ‖gaussianSmooth c G y‖ ≤ L := by
  have := norm_integral_le_of_norm_le_const (μ := stdGaussian (EuclideanSpace ℝ ι))
    (f := fun g ↦ G (y + c • g)) (C := L) (ae_of_all _ fun g ↦ hL _)
  simpa [gaussianSmooth] using this

/-- Gaussian smoothing preserves bounds on the first three derivatives. -/
protected theorem HasBoundedDerivs.gaussianSmooth {G : EuclideanSpace ℝ ι → F₀} {A B C : ℝ}
    (hG : HasBoundedDerivs G A B C) (c : ℝ) : HasBoundedDerivs (gaussianSmooth c G) A B C := by
  have hD : ContDiff ℝ 2 (fderiv ℝ G) := hG.contDiff.fderiv_right (by norm_num)
  have hDD : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ G)) := hD.fderiv_right (by norm_num)
  have hDDD : Continuous (fderiv ℝ (fderiv ℝ (fderiv ℝ G))) :=
    hDD.continuous_fderiv (by norm_num)
  have b2 : ∀ x, ‖fderiv ℝ (fderiv ℝ G) x‖ ≤ B := fun x ↦
    (norm_iteratedFDeriv_two_eq G x) ▸ hG.norm_iteratedFDeriv_two_le x
  have b3 : ∀ x, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ G)) x‖ ≤ C := fun x ↦
    (norm_iteratedFDeriv_three_eq G x) ▸ hG.norm_iteratedFDeriv_three_le x
  have d1 := hasFDerivAt_gaussianSmooth (hG.contDiff.differentiable (by norm_num)) hG.norm_fderiv_le
    hD.continuous c
  have d2 := hasFDerivAt_gaussianSmooth (hD.differentiable (by norm_num)) b2 hDD.continuous c
  have d3 := hasFDerivAt_gaussianSmooth (hDD.differentiable (by norm_num)) b3 hDDD c
  have e1 : fderiv ℝ (gaussianSmooth c G) = gaussianSmooth c (fderiv ℝ G) :=
    funext fun y ↦ (d1 y).fderiv
  have e2 : fderiv ℝ (gaussianSmooth c (fderiv ℝ G)) = gaussianSmooth c (fderiv ℝ (fderiv ℝ G)) :=
    funext fun y ↦ (d2 y).fderiv
  have e3 : fderiv ℝ (gaussianSmooth c (fderiv ℝ (fderiv ℝ G))) =
      gaussianSmooth c (fderiv ℝ (fderiv ℝ (fderiv ℝ G))) := funext fun y ↦ (d3 y).fderiv
  refine ⟨?_, fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_⟩
  · refine contDiff_succ_iff_hasFDerivAt (n := 2).2 ⟨_, ?_, d1⟩
    refine contDiff_succ_iff_hasFDerivAt (n := 1).2 ⟨_, ?_, d2⟩
    refine contDiff_succ_iff_hasFDerivAt (n := 0).2 ⟨_, ?_, d3⟩
    exact contDiff_zero.2 (continuous_gaussianSmooth hDDD b3 c)
  · rw [e1]; exact norm_gaussianSmooth_le hG.norm_fderiv_le c y
  · rw [norm_iteratedFDeriv_two_eq, e1, e2]; exact norm_gaussianSmooth_le b2 c y
  · rw [norm_iteratedFDeriv_three_eq, e1, e2, e3]; exact norm_gaussianSmooth_le b3 c y

end Gaussian

section BoundedDerivs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → F} {L₁ L₂ L₃ : ℝ}

/-- The identity has `‖D id‖ ≤ 1` and vanishing higher derivatives. -/
theorem hasBoundedDerivs_id : HasBoundedDerivs (id : E → E) 1 0 0 := by
  have h1 : fderiv ℝ (id : E → E) = fun _ ↦ ContinuousLinearMap.id ℝ E :=
    funext fun _ ↦ fderiv_id
  have h2 : fderiv ℝ (fderiv ℝ (id : E → E)) = 0 := by rw [h1]; exact fderiv_fun_const _
  refine ⟨contDiff_id, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [h1]; exact ContinuousLinearMap.norm_id_le
  · rw [norm_iteratedFDeriv_two_eq, h2]; simp
  · rw [norm_iteratedFDeriv_three_eq, h2]
    simp [show fderiv ℝ (0 : E → E →L[ℝ] E →L[ℝ] E) = 0 from fderiv_fun_const _]

/-- `f` is `L₁`-Lipschitz. -/
theorem HasBoundedDerivs.norm_sub_le (hf : HasBoundedDerivs f L₁ L₂ L₃) (x y : E) :
    ‖f x - f y‖ ≤ L₁ * ‖x - y‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hf.contDiff.differentiable (by norm_num)) z) (fun z _ ↦ hf.norm_fderiv_le z)
    trivial trivial

/-- A function with bounded first three derivatives grows at most linearly, with them. -/
theorem HasBoundedDerivs.hasPolyGrowth (hf : HasBoundedDerivs f L₁ L₂ L₃) :
    HasPolyGrowth 3 f := by
  have hL₁ : 0 ≤ L₁ := (norm_nonneg _).trans (hf.norm_fderiv_le 0)
  have hL₂ : 0 ≤ L₂ := (norm_nonneg _).trans (hf.norm_iteratedFDeriv_two_le 0)
  have hL₃ : 0 ≤ L₃ := (norm_nonneg _).trans (hf.norm_iteratedFDeriv_three_le 0)
  refine ⟨hf.contDiff, ‖f 0‖ + L₁ + L₂ + L₃, 1, fun j hj x ↦ ?_⟩
  have hx : 0 ≤ ‖x‖ := norm_nonneg x
  have h0 : 0 ≤ ‖f 0‖ := norm_nonneg _
  have hle : ‖f 0‖ + L₁ + L₂ + L₃ ≤ (‖f 0‖ + L₁ + L₂ + L₃) * (1 + ‖x‖) := by nlinarith
  rw [pow_one]
  interval_cases j
  · rw [norm_iteratedFDeriv_zero]
    have h := hf.norm_sub_le x 0
    rw [sub_zero] at h
    have : ‖f x‖ ≤ ‖f 0‖ + ‖f x - f 0‖ := by simpa using norm_le_insert' (f x) (f 0)
    nlinarith
  · rw [norm_iteratedFDeriv_one]; linarith [hf.norm_fderiv_le x]
  · linarith [hf.norm_iteratedFDeriv_two_le x]
  · linarith [hf.norm_iteratedFDeriv_three_le x]

end BoundedDerivs

section Step

variable {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {κ Λ M₃ M₄ : ℝ}

/-- The derivative of the step map `x ↦ x - h b(x)` is `I - h Db`. -/
private lemma hasFDerivAt_step (hb : IsSmoothDrift b κ Λ M₃ M₄) (h : ℝ) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun y ↦ y - h • b y)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) - h • fderiv ℝ b x) x :=
  (hasFDerivAt_id x).fun_sub
    ((hb.contDiff.differentiable (by norm_num) x).hasFDerivAt.fun_const_smul h)

/-- The step map `x ↦ x - h b(x)` is `C³`. -/
private lemma contDiff_step (hb : IsSmoothDrift b κ Λ M₃ M₄) (h : ℝ) :
    ContDiff ℝ 3 (fun y : EuclideanSpace ℝ ι ↦ y - h • b y) :=
  contDiff_fun_id.sub (hb.contDiff.const_smul h)

/-- `‖I - h Db‖ ≤ 1 - κh` for `0 ≤ h`, `2Λh ≤ 1`. -/
private lemma norm_fderiv_step_le (hb : IsSmoothDrift b κ Λ M₃ M₄) {h : ℝ} (hh : 0 ≤ h)
    (hΛh : 2 * Λ * h ≤ 1) (x : EuclideanSpace ℝ ι) :
    ‖fderiv ℝ (fun y ↦ y - h • b y) x‖ ≤ 1 - κ * h := by
  rw [(hasFDerivAt_step hb h x).fderiv]
  have hκh : κ * h ≤ Λ * h := mul_le_mul_of_nonneg_right hb.curv_le hh
  refine norm_le_of_inner_le _ (by linarith) (fun v w ↦ ?_) (fun v ↦ ?_) (fun v ↦ ?_)
  · simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right, hb.inner_fderiv_comm x v w]
  · simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    have := mul_le_mul_of_nonneg_left (hb.upper x v) hh
    nlinarith [sq_nonneg ‖v‖]
  · simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    have := mul_le_mul_of_nonneg_left (hb.lower x v) hh
    nlinarith

/-- Bounds on the second derivatives of the iterates `P_h^j f`. -/
private noncomputable def seqB (σ m₃ L₁ L₂ : ℝ) : ℕ → ℝ
  | 0 => L₂
  | j + 1 => σ ^ 2 * seqB σ m₃ L₁ L₂ j + m₃ * (σ ^ j * L₁)

/-- Bounds on the third derivatives of the iterates `P_h^j f`. -/
private noncomputable def seqC (σ m₃ m₄ L₁ L₂ L₃ : ℝ) : ℕ → ℝ
  | 0 => L₃
  | j + 1 => σ ^ 3 * seqC σ m₃ m₄ L₁ L₂ L₃ j + 3 * σ * m₃ * seqB σ m₃ L₁ L₂ j +
      m₄ * (σ ^ j * L₁)

/-- The second-derivative bounds are nonnegative. -/
private lemma seqB_nonneg {σ m₃ L₁ L₂ : ℝ} (hσ : 0 ≤ σ) (hm₃ : 0 ≤ m₃) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (j : ℕ) : 0 ≤ seqB σ m₃ L₁ L₂ j := by
  induction j with
  | zero => exact hL₂
  | succ j ih => simp only [seqB]; positivity

/-- The third-derivative bounds are nonnegative. -/
private lemma seqC_nonneg {σ m₃ m₄ L₁ L₂ L₃ : ℝ} (hσ : 0 ≤ σ) (hm₃ : 0 ≤ m₃) (hm₄ : 0 ≤ m₄)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hL₃ : 0 ≤ L₃) (j : ℕ) : 0 ≤ seqC σ m₃ m₄ L₁ L₂ L₃ j := by
  induction j with
  | zero => exact hL₃
  | succ j ih =>
    have := seqB_nonneg hσ hm₃ hL₁ hL₂ j
    simp only [seqC]; positivity

/-- A discounted sum of a sequence with `x_{j+1} = a x_j + y_j`:
`(1 - ρ a) ∑_{j<n} ρ^j x_j ≤ x_0 + ρ ∑_{j<n} ρ^j y_j`. -/
private lemma geom_bound {ρ a : ℝ} (hρ : 0 ≤ ρ) {x y : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j)
    (hrec : ∀ j, x (j + 1) = a * x j + y j) (n : ℕ) :
    (1 - ρ * a) * ∑ j ∈ Finset.range n, ρ ^ j * x j ≤
      x 0 + ρ * ∑ j ∈ Finset.range n, ρ ^ j * y j := by
  have h1 : ∑ j ∈ Finset.range (n + 1), ρ ^ j * x j =
      x 0 + ρ * ∑ j ∈ Finset.range n, ρ ^ j * x (j + 1) := by
    rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, one_mul, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ j ∈ Finset.range n, ρ ^ j * x (j + 1) =
      a * ∑ j ∈ Finset.range n, ρ ^ j * x j + ∑ j ∈ Finset.range n, ρ ^ j * y j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hrec]; ring
  have h3 : ∑ j ∈ Finset.range n, ρ ^ j * x j ≤ ∑ j ∈ Finset.range (n + 1), ρ ^ j * x j := by
    rw [Finset.sum_range_succ]
    have := mul_nonneg (pow_nonneg hρ n) (hx n)
    linarith
  rw [h2] at h1
  nlinarith

/-- The discounted bounds: from the recursive inequalities to the closed forms. -/
private lemma final_bounds {c h ρ σ M₃ M₄ L₁ L₂ L₃ SA SB SC : ℝ} (hc : 0 < c) (hρ : 0 ≤ ρ)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hrel : 1 - ρ * σ = c * h * ρ) (hM₃ : 0 ≤ M₃) (hM₄ : 0 ≤ M₄)
    (hh : 0 ≤ h) (hSA : 0 ≤ SA) (hSB : 0 ≤ SB) (hSC : 0 ≤ SC) (iA : (1 - ρ * σ) * SA ≤ L₁)
    (iB : (1 - ρ * σ ^ 2) * SB ≤ L₂ + h * M₃ * (ρ * SA))
    (iC : (1 - ρ * σ ^ 3) * SC ≤ L₃ + (3 * σ * (h * M₃) * (ρ * SB) + h * M₄ * (ρ * SA))) :
    h * ρ * SA ≤ L₁ / c ∧ h * ρ * SB ≤ L₂ / c + L₁ * M₃ / c ^ 2 ∧
      h * ρ * SC ≤ L₃ / c + 3 * L₂ * M₃ / c ^ 2 + L₁ * (M₄ / c ^ 2 + 3 * M₃ ^ 2 / c ^ 3) := by
  have hσ2 : ρ * σ ^ 2 ≤ ρ * σ := mul_le_mul_of_nonneg_left (by nlinarith) hρ
  have hσ3 : ρ * σ ^ 3 ≤ ρ * σ := mul_le_mul_of_nonneg_left (by nlinarith) hρ
  have hX : c * (h * ρ * SA) ≤ L₁ := by nlinarith
  have hY : c * (h * ρ * SB) ≤ L₂ + M₃ * (h * ρ * SA) := by nlinarith
  have hZ : c * (h * ρ * SC) ≤ L₃ + 3 * M₃ * (h * ρ * SB) + M₄ * (h * ρ * SA) := by
    have : σ * (M₃ * (h * ρ * SB)) ≤ M₃ * (h * ρ * SB) :=
      mul_le_of_le_one_left (by positivity) hσ1
    nlinarith
  have hX' : h * ρ * SA ≤ L₁ / c := by rw [le_div_iff₀ hc]; linarith
  have hY' : h * ρ * SB ≤ L₂ / c + L₁ * M₃ / c ^ 2 := by
    have : c * (h * ρ * SB) ≤ L₂ + M₃ * (L₁ / c) :=
      hY.trans (by gcongr)
    rw [show L₂ / c + L₁ * M₃ / c ^ 2 = (L₂ + M₃ * (L₁ / c)) / c by field_simp,
      le_div_iff₀ hc]
    linarith
  refine ⟨hX', hY', ?_⟩
  have : c * (h * ρ * SC) ≤ L₃ + 3 * M₃ * (L₂ / c + L₁ * M₃ / c ^ 2) + M₄ * (L₁ / c) :=
    hZ.trans (by gcongr)
  rw [show L₃ / c + 3 * L₂ * M₃ / c ^ 2 + L₁ * (M₄ / c ^ 2 + 3 * M₃ ^ 2 / c ^ 3) =
      (L₃ + 3 * M₃ * (L₂ / c + L₁ * M₃ / c ^ 2) + M₄ * (L₁ / c)) / c by field_simp; ring,
    le_div_iff₀ hc]
  linarith

end Step

namespace IsSmoothDrift

variable {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {κ Λ M₃ M₄ h : ℝ}

/-- One step contracts: `‖(x - h b(x)) - (y - h b(y))‖ ≤ (1 - κh) ‖x - y‖` for `0 ≤ h`,
`2Λh ≤ 1`. -/
theorem norm_step_sub_le (hb : IsSmoothDrift b κ Λ M₃ M₄) (hh : 0 ≤ h) (hΛh : 2 * Λ * h ≤ 1)
    (x y : EuclideanSpace ℝ ι) : ‖(x - h • b x) - (y - h • b y)‖ ≤ (1 - κ * h) * ‖x - y‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le (f := fun y ↦ y - h • b y)
    (fun z _ ↦ (hasFDerivAt_step hb h z).differentiableAt)
    (fun z _ ↦ norm_fderiv_step_le hb hh hΛh z) trivial trivial

/-- One step preserves Lipschitz bounds up to the factor `1 - κh`. -/
private lemma norm_stepOp_sub_le (hb : IsSmoothDrift b κ Λ M₃ M₄) (hh : 0 < h)
    (hΛh : 2 * Λ * h ≤ 1) {f : EuclideanSpace ℝ ι → F} {L : ℝ}
    (hf : ∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖) (x y : EuclideanSpace ℝ ι) :
    ‖stepOp b h f x - stepOp b h f y‖ ≤ L * (1 - κ * h) * ‖x - y‖ := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hxy' : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hL : 0 ≤ L := by
    by_contra hneg
    push Not at hneg
    have := hf x y
    nlinarith [norm_nonneg (f x - f y)]
  have hint := fun z ↦ integrable_comp_add_smul_stdGaussian hf z (√(2 * h))
  simp only [stepOp]
  rw [← integral_sub (hint _) (hint _)]
  have hb' : ∀ g : EuclideanSpace ℝ ι, ‖f (x - h • b x + √(2 * h) • g) -
      f (y - h • b y + √(2 * h) • g)‖ ≤ L * ((1 - κ * h) * ‖x - y‖) := fun g ↦ by
    refine (hf _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
    rw [add_sub_add_right_eq_sub]
    exact hb.norm_step_sub_le hh.le hΛh x y
  have := norm_integral_le_of_norm_le_const (μ := stdGaussian (EuclideanSpace ℝ ι))
    (ae_of_all _ hb')
  simp only [probReal_univ, mul_one] at this
  linarith

/-- **Contraction**: if `f` is `L`-Lipschitz, then `P_h^j f` is `L (1 - κh)^j`-Lipschitz. -/
theorem norm_iterate_stepOp_sub_le (hb : IsSmoothDrift b κ Λ M₃ M₄) (hh : 0 < h)
    (hΛh : 2 * Λ * h ≤ 1) {f : EuclideanSpace ℝ ι → F} {L : ℝ}
    (hf : ∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖) (j : ℕ) (x y : EuclideanSpace ℝ ι) :
    ‖(stepOp b h)^[j] f x - (stepOp b h)^[j] f y‖ ≤ L * (1 - κ * h) ^ j * ‖x - y‖ := by
  induction j generalizing x y with
  | zero => simpa using hf x y
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ, ← mul_assoc]
    exact norm_stepOp_sub_le hb hh hΛh ih x y

/-- The higher derivatives of the step map `x - h b(x)` are those of `-h b`. -/
private lemma norm_iteratedFDeriv_step (hb : IsSmoothDrift b κ Λ M₃ M₄) (h : ℝ) {k : ℕ}
    (hk : 2 ≤ k) (hk3 : k ≤ 3) (x : EuclideanSpace ℝ ι) :
    ‖iteratedFDeriv ℝ k (fun y ↦ y - h • b y) x‖ = |h| * ‖iteratedFDeriv ℝ k b x‖ := by
  have hid : iteratedFDeriv ℝ k (fun y : EuclideanSpace ℝ ι ↦ y) x = 0 := by
    rw [← norm_le_zero_iff]
    interval_cases k
    · exact (hasBoundedDerivs_id (E := EuclideanSpace ℝ ι)).norm_iteratedFDeriv_two_le x
    · exact (hasBoundedDerivs_id (E := EuclideanSpace ℝ ι)).norm_iteratedFDeriv_three_le x
  rw [fun_iteratedFDeriv_sub_apply contDiffAt_fun_id
    ((hb.contDiff.const_smul h).of_le (by exact_mod_cast hk3)).contDiffAt,
    iteratedFDeriv_const_smul_apply' ((hb.contDiff.of_le (by exact_mod_cast hk3)).contDiffAt),
    hid, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs]

/-- One step `P_h G = (T_{√(2h)} G) ∘ (x ↦ x - h b(x))` and the chain rule. -/
private lemma hasBoundedDerivs_stepOp (hb : IsSmoothDrift b κ Λ M₃ M₄) (hh : 0 < h)
    (hΛh : 2 * Λ * h ≤ 1) {G : EuclideanSpace ℝ ι → F} {A B C : ℝ}
    (hG : HasBoundedDerivs G A B C) :
    HasBoundedDerivs (stepOp b h G) ((1 - κ * h) * A) ((1 - κ * h) ^ 2 * B + h * M₃ * A)
      ((1 - κ * h) ^ 3 * C + 3 * (1 - κ * h) * (h * M₃) * B + h * M₄ * A) :=
  HasBoundedDerivs.comp (HasBoundedDerivs.gaussianSmooth hG (√(2 * h))) (contDiff_step hb h)
    (norm_fderiv_step_le hb hh.le hΛh)
    (fun x ↦ by
      rw [norm_iteratedFDeriv_step hb h le_rfl (by norm_num), abs_of_pos hh]
      exact mul_le_mul_of_nonneg_left (hb.norm_iteratedFDeriv_two_le x) hh.le)
    (fun x ↦ by
      rw [norm_iteratedFDeriv_step hb h (by norm_num) le_rfl, abs_of_pos hh]
      exact mul_le_mul_of_nonneg_left (hb.norm_iteratedFDeriv_three_le x) hh.le)

/-- The iterates `P_h^j f` have derivative bounds `σ^j L₁`, `B_j`, `C_j`. -/
private lemma hasBoundedDerivs_iterate (hb : IsSmoothDrift b κ Λ M₃ M₄) (hh : 0 < h)
    (hΛh : 2 * Λ * h ≤ 1) {f : EuclideanSpace ℝ ι → F} {L₁ L₂ L₃ : ℝ}
    (hf : HasBoundedDerivs f L₁ L₂ L₃) (j : ℕ) :
    HasBoundedDerivs ((stepOp b h)^[j] f) ((1 - κ * h) ^ j * L₁)
      (seqB (1 - κ * h) (h * M₃) L₁ L₂ j) (seqC (1 - κ * h) (h * M₃) (h * M₄) L₁ L₂ L₃ j) := by
  induction j with
  | zero => simpa [seqB, seqC] using hf
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    refine HasBoundedDerivs.mono (hasBoundedDerivs_stepOp hb hh hΛh ih) (le_of_eq ?_)
      (le_of_eq ?_) (le_of_eq ?_)
    · ring
    · simp only [seqB]
    · simp only [seqC]

/-- **Derivative bounds** for the discounted sum, uniform in `h` and `n`: with `c = s + κ`,
`‖Du‖ ≤ L₁/c`, `‖D²u‖ ≤ L₂/c + L₁ M₃/c²`, `‖D³u‖ ≤ L₃/c + 3 L₂ M₃/c² + L₁ (M₄/c² + 3 M₃²/c³)`. -/
theorem hasBoundedDerivs_discountedSum (hb : IsSmoothDrift b κ Λ M₃ M₄) {s : ℝ} (hs : 0 ≤ s)
    (hsκ : 0 < s + κ) (hh : 0 < h) (hΛh : 2 * Λ * h ≤ 1) {f : EuclideanSpace ℝ ι → F}
    {L₁ L₂ L₃ : ℝ} (hf : HasBoundedDerivs f L₁ L₂ L₃) (n : ℕ) :
    HasBoundedDerivs (discountedSum b s h n f) (L₁ / (s + κ))
      (L₂ / (s + κ) + L₁ * M₃ / (s + κ) ^ 2)
      (L₃ / (s + κ) + 3 * L₂ * M₃ / (s + κ) ^ 2 +
        L₁ * (M₄ / (s + κ) ^ 2 + 3 * M₃ ^ 2 / (s + κ) ^ 3)) := by
  have hκh : κ * h ≤ Λ * h := mul_le_mul_of_nonneg_right hb.curv_le hh.le
  have hσ0 : 0 ≤ 1 - κ * h := by linarith
  have hσ1 : 1 - κ * h ≤ 1 := by nlinarith [hb.curv_nonneg]
  have hsh : 0 < 1 + s * h := by positivity
  have hρ : 0 < (1 + s * h)⁻¹ := inv_pos.2 hsh
  have hrel : 1 - (1 + s * h)⁻¹ * (1 - κ * h) = (s + κ) * h * (1 + s * h)⁻¹ := by
    field_simp; ring
  have hL₁ : 0 ≤ L₁ := (norm_nonneg _).trans (hf.norm_fderiv_le 0)
  have hL₂ : 0 ≤ L₂ := (norm_nonneg _).trans (hf.norm_iteratedFDeriv_two_le 0)
  have hL₃ : 0 ≤ L₃ := (norm_nonneg _).trans (hf.norm_iteratedFDeriv_three_le 0)
  have hM₃ : 0 ≤ M₃ := (norm_nonneg _).trans (hb.norm_iteratedFDeriv_two_le 0)
  have hM₄ : 0 ≤ M₄ := (norm_nonneg _).trans (hb.norm_iteratedFDeriv_three_le 0)
  have hm₃ : 0 ≤ h * M₃ := mul_nonneg hh.le hM₃
  have hm₄ : 0 ≤ h * M₄ := mul_nonneg hh.le hM₄
  have hu := HasBoundedDerivs.const_smul (hasBoundedDerivs_sum_range (fun j ↦
    (hasBoundedDerivs_iterate hb hh hΛh hf j).const_smul (pow_nonneg hρ.le j)) n)
    (div_nonneg hh.le hsh.le)
  rw [div_eq_mul_inv] at hu
  have hA : ∀ j, 0 ≤ (1 - κ * h) ^ j * L₁ := fun j ↦ by positivity
  have hB := seqB_nonneg hσ0 hm₃ hL₁ hL₂
  have hC := seqC_nonneg hσ0 hm₃ hm₄ hL₁ hL₂ hL₃
  have iA := geom_bound hρ.le hA (a := 1 - κ * h) (y := fun _ ↦ 0) (fun j ↦ by ring) n
  have iB := geom_bound hρ.le hB (a := (1 - κ * h) ^ 2)
    (y := fun j ↦ h * M₃ * ((1 - κ * h) ^ j * L₁)) (fun j ↦ rfl) n
  have iC := geom_bound hρ.le hC (a := (1 - κ * h) ^ 3)
    (y := fun j ↦ 3 * (1 - κ * h) * (h * M₃) * seqB (1 - κ * h) (h * M₃) L₁ L₂ j +
      h * M₄ * ((1 - κ * h) ^ j * L₁)) (fun j ↦ by simp only [seqC]; ring) n
  simp only [mul_zero, Finset.sum_const_zero, pow_zero, one_mul, seqB, seqC] at iA iB iC
  simp only [mul_left_comm _ (h * M₃), mul_add, Finset.sum_add_distrib, ← Finset.mul_sum,
    mul_left_comm _ (3 * (1 - κ * h) * (h * M₃)), mul_left_comm _ (h * M₄)] at iB iC
  obtain ⟨b1, b2, b3⟩ := final_bounds hsκ hρ.le hσ0 hσ1 hrel hM₃ hM₄ hh.le
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg hρ.le j) (hA j))
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg hρ.le j) (hB j))
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg hρ.le j) (hC j))
    (le_of_le_of_eq iA (add_zero L₁)) iB iC
  exact HasBoundedDerivs.mono hu b1 b2 b3

/-- **Telescoping**: `s u - (P_h u - u)/h = f - ρ^n P_h^n f` for the discounted sum `u` of an
`L`-Lipschitz `f`, `ρ = 1/(1 + s h)`. -/
theorem discountedSum_telescope (hb : IsSmoothDrift b κ Λ M₃ M₄) {s : ℝ} (hs : 0 ≤ s)
    (hh : 0 < h) (hΛh : 2 * Λ * h ≤ 1) {f : EuclideanSpace ℝ ι → F} {L : ℝ}
    (hf : ∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖) (n : ℕ) (x : EuclideanSpace ℝ ι) :
    s • discountedSum b s h n f x -
        h⁻¹ • (stepOp b h (discountedSum b s h n f) x - discountedSum b s h n f x) =
      f x - (1 + s * h)⁻¹ ^ n • (stepOp b h)^[n] f x := by
  have hsh : 1 + s * h ≠ 0 := by positivity
  have hlip := fun j ↦ hb.norm_iterate_stepOp_sub_le hh hΛh hf j
  set ρ := (1 + s * h)⁻¹ with hρ
  have hu : ∀ z, discountedSum b s h n f z =
      (h / (1 + s * h)) • ∑ j ∈ Finset.range n, ρ ^ j • (stepOp b h)^[j] f z := fun z ↦ by
    simp [discountedSum, Finset.sum_apply, ρ]
  have hPu : stepOp b h (discountedSum b s h n f) x =
      (h / (1 + s * h)) • ∑ j ∈ Finset.range n, ρ ^ j • (stepOp b h)^[j + 1] f x := by
    change ∫ g, discountedSum b s h n f (x - h • b x + √(2 * h) • g)
      ∂stdGaussian (EuclideanSpace ℝ ι) = _
    simp_rw [hu]
    rw [integral_smul, integral_finsetSum (f := fun j g ↦
      ρ ^ j • (stepOp b h)^[j] f (x - h • b x + √(2 * h) • g)) _
      (fun j _ ↦ (integrable_comp_add_smul_stdGaussian (hlip j) _ _).smul _)]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_smul, Function.iterate_succ_apply']
    rfl
  rw [hu x, hPu]
  set S₀ := ∑ j ∈ Finset.range n, ρ ^ j • (stepOp b h)^[j] f x
  set S₁ := ∑ j ∈ Finset.range n, ρ ^ j • (stepOp b h)^[j + 1] f x
  have key : ρ • S₁ = S₀ + ρ ^ n • (stepOp b h)^[n] f x - f x := by
    have h1 : ∑ j ∈ Finset.range (n + 1), ρ ^ j • (stepOp b h)^[j] f x =
        ρ • S₁ + f x := by
      rw [Finset.sum_range_succ', Finset.smul_sum]
      simp only [pow_zero, one_smul, Function.iterate_zero, id_eq, smul_smul, pow_succ,
        mul_comm ρ]
    rw [Finset.sum_range_succ] at h1
    rw [eq_sub_iff_add_eq]
    exact h1.symm
  have e1 : h / (1 + s * h) = h * ρ := div_eq_mul_inv _ _
  have e2 : h⁻¹ * (h * ρ) = ρ := by field_simp
  have e3 : s * (h * ρ) = 1 - ρ := by rw [hρ]; field_simp; ring
  rw [e1, smul_sub, smul_smul, smul_smul, smul_smul, e2, e3, key]
  module

end IsSmoothDrift

end ProbabilityTheory.LogConcave
