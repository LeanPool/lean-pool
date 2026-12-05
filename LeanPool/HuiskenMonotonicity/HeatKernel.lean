/-
Copyright (c) 2026 Kashif Rasul. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kashif Rasul
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Analysis.PDE.HeatKernel.Basic

/-!
# The backward heat kernel

The backward heat kernel used in Huisken's monotonicity formula.

For a hypersurface dimension `n`, base time `t₀`, current time `t < t₀`, and ambient point
`x` in an inner product space, define

  ρ(x, t) = (4π(t₀ - t))^(-n/2) · exp(-‖x‖² / (4(t₀ - t))).

Note that the exponent `-n/2` matches the *hypersurface* dimension, not the ambient
dimension; this is what makes ∫ ρ dμ ≡ 1 over an `n`-plane through the origin and is the
normalisation used in Huisken (1990), J. Differential Geom. 31, 285–299.
-/

@[expose] public section

open scoped InnerProductSpace

namespace HuiskenMonotonicity

open Laplacian Real

/-- Backward heat kernel for `n`-dimensional hypersurface flow, centred at `(0, t₀)`,
evaluated at `(x, t)`. For `t < t₀`,

  `backwardHeatKernel n t₀ t x = (4π(t₀-t))^(-n/2) · exp(-‖x‖² / (4(t₀-t)))`.

For `t ≥ t₀` the formula becomes singular; we still write down the same algebraic
expression and only assert non-trivial properties under `t < t₀`. -/
noncomputable def backwardHeatKernel
    {E : Type*} [SeminormedAddCommGroup E] (n : ℕ) (t₀ t : ℝ) (x : E) : ℝ :=
  (4 * π * (t₀ - t)) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * (t₀ - t)))

section Positivity

variable {E : Type*} [SeminormedAddCommGroup E] {n : ℕ} {t₀ t : ℝ}

lemma backwardHeatKernel_pos (hτ : t < t₀) (x : E) :
    0 < backwardHeatKernel n t₀ t x := by
  unfold backwardHeatKernel
  have h : (0 : ℝ) < 4 * π * (t₀ - t) := by
    have : 0 < t₀ - t := sub_pos.mpr hτ
    positivity
  exact mul_pos (Real.rpow_pos_of_pos h _) (Real.exp_pos _)

end Positivity

/-! ## Derivative identities

Huisken's §3 uses the spatial and time derivatives of the Gaussian with the
surface dimension in its normalization. The identities below allow that dimension
to differ from the ambient dimension. At matching dimensions, the auxiliary backward
heat equation is the time reversal of the Euclidean heat equation in Tau Ceti.

The combinatorial identity behind Theorem 3.1 (and, at `τ = 1/2`, Corollary 3.2) is the
algebraic content

  `∂_t ρ + ⟨H, ∇_x ρ⟩ - |H|² ρ
    = -ρ · |H + F^⊥/(2τ)|² + ρ/(2τ) · (n - |F^T|²/(2τ) + ⟨H, F⟩)`,

evaluated along the immersed surface, with `H` the mean curvature vector. The integral of
the second term vanishes by the first variation formula on the closed surface `M_t`, leaving

  `(d/dt) ∫_{M_t} ρ dμ_t = -∫_{M_t} ρ · |H + F^⊥/(2τ)|² dμ_t`.

The geometric step is carried out in the upstream module `MeanCurvatureFlow.lean`. -/

section Derivatives

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (n : ℕ) (t₀ : ℝ)

omit [InnerProductSpace ℝ E] in
/-- Time-derivative of the backward heat kernel at fixed `x`. -/
theorem hasDerivAt_backwardHeatKernel_time {t : ℝ} (hτ : t < t₀) (x : E) :
    HasDerivAt (fun t' ↦ backwardHeatKernel n t₀ t' x)
      (backwardHeatKernel n t₀ t x *
        ((n : ℝ) / (2 * (t₀ - t)) - ‖x‖ ^ 2 / (4 * (t₀ - t) ^ 2))) t := by
  -- Decomposition: ρ(t') = A(t') · B(t') with
  --   A(t') = (4π(t₀-t'))^(-n/2),  B(t') = exp(-‖x‖²/(4(t₀-t'))).
  have hτ_pos : (0 : ℝ) < t₀ - t := sub_pos.mpr hτ
  have hτ_ne : (t₀ - t) ≠ 0 := ne_of_gt hτ_pos
  have hπ_pos : (0 : ℝ) < π := Real.pi_pos
  have hu_pos : (0 : ℝ) < 4 * π * (t₀ - t) := by positivity
  have hu_ne : 4 * π * (t₀ - t) ≠ 0 := ne_of_gt hu_pos
  -- u(t') = 4π(t₀-t'),  u'(t) = -4π.
  have hu : HasDerivAt (fun t' : ℝ ↦ 4 * π * (t₀ - t')) (-(4 * π)) t := by
    have h1 : HasDerivAt (fun t' : ℝ ↦ t₀ - t') (-1 : ℝ) t :=
      (hasDerivAt_id t).const_sub t₀
    simpa using h1.const_mul (4 * π)
  -- A(t') = u(t')^c with c = -n/2; chain rule via `Real.hasDerivAt_rpow_const`.
  set c : ℝ := -(n : ℝ) / 2 with hc_def
  have hA :
      HasDerivAt (fun t' : ℝ ↦ (4 * π * (t₀ - t')) ^ c)
        (c * (4 * π * (t₀ - t)) ^ (c - 1) * -(4 * π)) t := by
    have hrp :
        HasDerivAt (fun y : ℝ ↦ y ^ c)
          (c * (4 * π * (t₀ - t)) ^ (c - 1)) (4 * π * (t₀ - t)) :=
      Real.hasDerivAt_rpow_const (Or.inl hu_ne)
    exact hrp.comp t hu
  -- v(t') = -‖x‖² / (4(t₀-t')),  v'(t) = -‖x‖² / (4(t₀-t)²).
  have hw_ne : (4 : ℝ) * (t₀ - t) ≠ 0 := by positivity
  have hw : HasDerivAt (fun t' : ℝ ↦ 4 * (t₀ - t')) (-(4 : ℝ)) t := by
    have h1 : HasDerivAt (fun t' : ℝ ↦ t₀ - t') (-1 : ℝ) t :=
      (hasDerivAt_id t).const_sub t₀
    simpa using h1.const_mul (4 : ℝ)
  have hv :
      HasDerivAt (fun t' : ℝ ↦ -‖x‖ ^ 2 / (4 * (t₀ - t')))
        (-‖x‖ ^ 2 / (4 * (t₀ - t) ^ 2)) t := by
    have hc' : HasDerivAt (fun _ : ℝ ↦ -‖x‖ ^ 2) (0 : ℝ) t := hasDerivAt_const _ _
    have hd := hc'.div hw hw_ne
    convert hd using 1
    field_simp
    ring
  -- B(t') = exp(v(t')),  B'(t) = exp(v(t)) · v'(t).
  have hB :
      HasDerivAt (fun t' : ℝ ↦ Real.exp (-‖x‖ ^ 2 / (4 * (t₀ - t'))))
        (Real.exp (-‖x‖ ^ 2 / (4 * (t₀ - t))) *
          (-‖x‖ ^ 2 / (4 * (t₀ - t) ^ 2))) t :=
    hv.exp
  -- Product rule.
  have h_prod := hA.mul hB
  -- Match function and derivative to the target.
  have h_fun :
      (fun t' : ℝ ↦ backwardHeatKernel n t₀ t' x) =
        fun t' : ℝ ↦
          (4 * π * (t₀ - t')) ^ c *
            Real.exp (-‖x‖ ^ 2 / (4 * (t₀ - t'))) := by
    funext t'; rfl
  rw [h_fun]
  convert h_prod using 1
  -- Reduce `(4π(t₀-t))^(c-1)` to `(4π(t₀-t))^c / (4π(t₀-t))`.
  have h_pow :
      (4 * π * (t₀ - t)) ^ (c - 1) =
        (4 * π * (t₀ - t)) ^ c / (4 * π * (t₀ - t)) :=
    Real.rpow_sub_one hu_ne c
  unfold backwardHeatKernel
  rw [h_pow, hc_def]
  field_simp
  ring

/-- The spatial derivative along a line, evaluated at any parameter on the line. -/
theorem hasDerivAt_backwardHeatKernel_along {t : ℝ} (hτ : t < t₀) (x v : E) (s : ℝ) :
    HasDerivAt (fun s' : ℝ ↦ backwardHeatKernel n t₀ t (x + s' • v))
      (- (backwardHeatKernel n t₀ t (x + s • v) / (2 * (t₀ - t))) *
        ⟪x + s • v, v⟫_ℝ) s := by
  have hline : HasDerivAt (fun s' : ℝ ↦ x + s' • v) v s := by
    simpa using ((hasDerivAt_id s).smul_const v).const_add x
  have h := (hline.norm_sq.neg.div_const (4 * (t₀ - t))).exp.const_mul
    ((4 * π * (t₀ - t)) ^ (-(n : ℝ) / 2))
  unfold backwardHeatKernel
  refine h.congr_deriv ?_
  simp only [Pi.neg_apply]
  have hgap : t₀ - t ≠ 0 := (sub_pos.mpr hτ).ne'
  field_simp
  ring

/-- The directional derivative at the base point of the line. -/
theorem hasDerivAt_backwardHeatKernel_dir {t : ℝ} (hτ : t < t₀) (x v : E) :
    HasDerivAt (fun s : ℝ ↦ backwardHeatKernel n t₀ t (x + s • v))
      (-(backwardHeatKernel n t₀ t x / (2 * (t₀ - t))) * ⟪x, v⟫_ℝ) 0 := by
  simpa only [zero_smul, add_zero] using hasDerivAt_backwardHeatKernel_along n t₀ hτ x v 0

/-- Second directional derivative of `ρ` at `s = 0` along the line `s' ↦ x + s'•v`.

Differentiating `s' ↦ ρ(x + s'•v)` twice and evaluating at `0` gives

  `ρ(x) · (⟨x, v⟩² / (4τ²) − ‖v‖² / (2τ))`,

whose sum over an orthonormal basis is the spatial Laplacian `Δρ`.
The proof applies the product rule to the first derivative along the line. -/
theorem iteratedDeriv_two_backwardHeatKernel_along {t : ℝ} (hτ : t < t₀) (x v : E) :
    iteratedDeriv 2 (fun s' : ℝ ↦ backwardHeatKernel n t₀ t (x + s' • v)) 0 =
      backwardHeatKernel n t₀ t x *
        ((⟪x, v⟫_ℝ) ^ 2 / (4 * (t₀ - t) ^ 2) -
          ‖v‖ ^ 2 / (2 * (t₀ - t))) := by
  have hτ_pos : (0 : ℝ) < t₀ - t := sub_pos.mpr hτ
  have hτ_ne : (t₀ - t) ≠ 0 := ne_of_gt hτ_pos
  -- Step 1: identify `deriv (fun s' ↦ ρ(x + s'•v))` with the explicit function `G`.
  set G : ℝ → ℝ := fun s ↦
    -(backwardHeatKernel n t₀ t (x + s • v) / (2 * (t₀ - t))) *
      ⟪x + s • v, v⟫_ℝ with hG_def
  have h_first_at : ∀ s : ℝ,
      HasDerivAt (fun s' : ℝ ↦ backwardHeatKernel n t₀ t (x + s' • v)) (G s) s :=
    fun s ↦ hasDerivAt_backwardHeatKernel_along n t₀ hτ x v s
  have h_deriv_eq :
      deriv (fun s' : ℝ ↦ backwardHeatKernel n t₀ t (x + s' • v)) = G :=
    funext (fun s ↦ (h_first_at s).deriv)
  -- Step 2: differentiate `G` at `0`. Combine: derivative of `s ↦ ρ(x + s•v)` (phase 1
  -- at `s = 0`) and derivative of `s ↦ ⟨x + s•v, v⟩` (linear in `s` with slope `‖v‖²`).
  have h_rho0 :
      HasDerivAt (fun s : ℝ ↦ backwardHeatKernel n t₀ t (x + s • v))
        (-(backwardHeatKernel n t₀ t x / (2 * (t₀ - t))) * ⟪x, v⟫_ℝ) 0 :=
    hasDerivAt_backwardHeatKernel_dir n t₀ hτ x v
  have h_inner :
      HasDerivAt (fun s : ℝ ↦ ⟪x + s • v, v⟫_ℝ) (‖v‖ ^ 2) 0 := by
    -- ⟨x + s•v, v⟩ = ⟨x, v⟩ + s · ‖v‖²; derivative of the affine RHS in `s` is `‖v‖²`.
    have h_lin : HasDerivAt (fun s : ℝ ↦ s * ‖v‖ ^ 2) (‖v‖ ^ 2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (‖v‖ ^ 2)
    have h_affine :
        HasDerivAt (fun s : ℝ ↦ ⟪x, v⟫_ℝ + s * ‖v‖ ^ 2) (‖v‖ ^ 2) 0 :=
      h_lin.const_add (⟪x, v⟫_ℝ)
    -- Transport along the pointwise identity.
    have h_eq :
        (fun s : ℝ ↦ ⟪x, v⟫_ℝ + s * ‖v‖ ^ 2) =
          fun s : ℝ ↦ ⟪x + s • v, v⟫_ℝ := by
      funext s
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [h_eq] at h_affine
    exact h_affine
  -- Product rule on `s ↦ ρ(x + s•v) · ⟨x + s•v, v⟩`.
  have h_prod := h_rho0.mul h_inner
  -- Multiply by the constant `-1/(2(t₀ - t))` to get `G`.
  have h_G_zero : HasDerivAt G
      (backwardHeatKernel n t₀ t x *
        ((⟪x, v⟫_ℝ) ^ 2 / (4 * (t₀ - t) ^ 2) -
          ‖v‖ ^ 2 / (2 * (t₀ - t)))) 0 := by
    have h_factor :
        G = fun s : ℝ ↦
          (-1 / (2 * (t₀ - t))) *
            (backwardHeatKernel n t₀ t (x + s • v) * ⟪x + s • v, v⟫_ℝ) := by
      funext s
      rw [hG_def]
      ring
    rw [h_factor]
    have h_scaled := h_prod.const_mul (-1 / (2 * (t₀ - t)))
    convert h_scaled using 1
    -- value at 0: x + 0•v = x.
    simp only [zero_smul, add_zero]
    field_simp
    ring
  -- Step 3: assemble via `iteratedDeriv 2 = deriv ∘ deriv`.
  have h_iter :
      iteratedDeriv 2 (fun s' : ℝ ↦ backwardHeatKernel n t₀ t (x + s' • v)) =
        deriv (deriv (fun s' : ℝ ↦ backwardHeatKernel n t₀ t (x + s' • v))) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [h_iter, h_deriv_eq]
  exact h_G_zero.deriv

end Derivatives

/-! ## Bridge: line second derivative ↔ iterated Fréchet derivative

For a `C²` real-valued function `f` on a real normed space `V`, the second derivative of
the curve `s ↦ f(x + s · v)` at `s = 0` equals the iterated Fréchet derivative
`(D²f)(x)` applied to the pair `(v, v)`. This generic fact is the link between our
line-based computation (`iteratedDeriv_two_backwardHeatKernel_along`) and mathlib's
abstract Laplacian (`InnerProductSpace.laplacian`), which is built on
`iteratedFDeriv ℝ 2 f x ![eᵢ, eᵢ]`. -/

section LaplacianBridge

/-- For a `C²` function `f : V → F`, the second derivative of `s ↦ f(x + s·v)` at
`s = 0` equals `iteratedFDeriv ℝ 2 f x` applied to `(v, v)`. -/
theorem iteratedDeriv_two_along_eq_iteratedFDeriv_two
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : V → F) (hf : ContDiff ℝ 2 f) (x v : V) :
    iteratedDeriv 2 (fun s : ℝ ↦ f (x + s • v)) 0 =
      iteratedFDeriv ℝ 2 f x ![v, v] := by
  -- Line map S : ℝ →L[ℝ] V, s ↦ s • v.
  let S : ℝ →L[ℝ] V := (1 : ℝ →L[ℝ] ℝ).smulRight v
  have hS_apply : ∀ s : ℝ, S s = s • v := fun s ↦ by simp [S]
  have hS_zero : S 0 = 0 := by simp [hS_apply]
  have hS_one : S 1 = v := by simp [hS_apply]
  -- The shifted function g(z) = f(x + z) is `C²` if `f` is.
  have h_shift_contDiff : ContDiff ℝ 2 (fun z : V ↦ f (x + z)) :=
    hf.comp (contDiff_const.add contDiff_id)
  -- Rewrite the curve as `(g) ∘ S`.
  have h_curve_eq : (fun s : ℝ ↦ f (x + s • v)) = (fun z : V ↦ f (x + z)) ∘ S := by
    funext s
    change f (x + s • v) = f (x + S s)
    rw [hS_apply]
  -- Unfold `iteratedDeriv 2 = iteratedFDeriv ℝ 2 ... applied at (1, 1)`.
  rw [h_curve_eq, iteratedDeriv_eq_iteratedFDeriv,
      ContinuousLinearMap.iteratedFDeriv_comp_right S h_shift_contDiff 0 le_rfl,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      iteratedFDeriv_comp_add_left, hS_zero, add_zero]
  -- Goal: `(iteratedFDeriv ℝ 2 f x) (fun i ↦ S 1) = (iteratedFDeriv ℝ 2 f x) ![v, v]`.
  congr 1
  funext i
  fin_cases i <;> simp [hS_one]

end LaplacianBridge

section Comparison

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At fixed time the Gaussian is a smooth function of its spatial variable. -/
theorem contDiff_backwardHeatKernel (n : ℕ) (t₀ t : ℝ) :
    ContDiff ℝ ∞ (backwardHeatKernel n t₀ t : E → ℝ) :=
  contDiff_const.mul (((contDiff_norm_sq ℝ).neg.div_const _).exp)

/-- On the ambient space, the surface-normalized backward Gaussian is a scalar multiple
of the ordinary heat kernel at elapsed time. -/
theorem backwardHeatKernel_eq_smul_heatKernel {n : ℕ} {t₀ t : ℝ} (hτ : t < t₀) :
    (backwardHeatKernel n t₀ t : E → ℝ) =
      (4 * π * (t₀ - t)) ^ (((Module.finrank ℝ E : ℝ) - n) / 2) •
        (TauCeti.heatKernel (t₀ - t) : E → ℝ) := by
  have hgap : 0 < t₀ - t := sub_pos.mpr hτ
  have hbase : 0 < 4 * π * (t₀ - t) := by positivity
  funext x
  rw [backwardHeatKernel, Pi.smul_apply, smul_eq_mul, TauCeti.heatKernel_apply, ← mul_assoc,
    ← Real.rpow_add hbase]
  congr 2
  ring

variable [FiniteDimensional ℝ E]

/-- The spatial Laplacian uses the ambient dimension in the trace term, even when the
normalizing prefactor uses a different dimension. -/
theorem laplacian_backwardHeatKernel_of_dimension {n : ℕ} {t₀ t : ℝ} (hτ : t < t₀) (x : E) :
    Laplacian.laplacian (backwardHeatKernel n t₀ t : E → ℝ) x = backwardHeatKernel n t₀ t x *
      (‖x‖ ^ 2 / (4 * (t₀ - t) ^ 2) - (Module.finrank ℝ E : ℝ) / (2 * (t₀ - t))) := by
  rw [backwardHeatKernel_eq_smul_heatKernel (E := E) (n := n) hτ,
    InnerProductSpace.laplacian_smul _ (TauCeti.contDiff_heatKernel (t₀ - t)).contDiffAt,
    TauCeti.laplacian_heatKernel, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- The Laplacian formula on the standard Euclidean space of the normalizing dimension. -/
theorem laplacian_backwardHeatKernel {n : ℕ} {t₀ t : ℝ} (hτ : t < t₀)
    (x : EuclideanSpace ℝ (Fin n)) :
    Laplacian.laplacian (backwardHeatKernel n t₀ t : EuclideanSpace ℝ (Fin n) → ℝ) x =
      backwardHeatKernel n t₀ t x *
        (‖x‖ ^ 2 / (4 * (t₀ - t) ^ 2) - (n : ℝ) / (2 * (t₀ - t))) := by
  simpa only [finrank_euclideanSpace_fin] using laplacian_backwardHeatKernel_of_dimension hτ x

/-- The mismatch between the surface and ambient dimensions gives the lower-order term
in the backward heat equation for the surface-normalized Gaussian. -/
theorem backwardHeatEquation_dimension_defect {n : ℕ} {t₀ t : ℝ} (hτ : t < t₀) (x : E) :
    deriv (fun t' ↦ backwardHeatKernel n t₀ t' x) t +
        Laplacian.laplacian (backwardHeatKernel n t₀ t : E → ℝ) x =
      backwardHeatKernel n t₀ t x * (((n : ℝ) - Module.finrank ℝ E) / (2 * (t₀ - t))) := by
  rw [(hasDerivAt_backwardHeatKernel_time n t₀ hτ x).deriv,
    laplacian_backwardHeatKernel_of_dimension hτ, sub_div]
  ring

/-- In the matching dimension the lower-order term vanishes. -/
theorem backwardHeatEquation_laplacian {n : ℕ} {t₀ t : ℝ} (hτ : t < t₀)
    (x : EuclideanSpace ℝ (Fin n)) :
    deriv (fun t' ↦ backwardHeatKernel n t₀ t' x) t +
      Laplacian.laplacian (backwardHeatKernel n t₀ t : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 := by
  rw [backwardHeatEquation_dimension_defect hτ, finrank_euclideanSpace_fin, sub_self, zero_div,
    mul_zero]

/-- The matching-dimension equation expressed with the standard coordinate second derivatives. -/
theorem backwardHeatEquation_euclidean {n : ℕ} {t₀ t : ℝ} (hτ : t < t₀)
    (x : EuclideanSpace ℝ (Fin n)) :
    deriv (fun t' ↦ backwardHeatKernel n t₀ t' x) t +
        ∑ i : Fin n, iteratedDeriv 2
          (fun s : ℝ ↦ backwardHeatKernel n t₀ t (x + s • EuclideanSpace.single i (1 : ℝ))) 0 =
      0 := by
  let kernel : EuclideanSpace ℝ (Fin n) → ℝ := backwardHeatKernel n t₀ t
  have hsum : (∑ i : Fin n, iteratedDeriv 2
      (fun s : ℝ ↦ kernel (x + s • EuclideanSpace.single i (1 : ℝ))) 0) =
      Laplacian.laplacian kernel x := by
    rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis kernel
      (EuclideanSpace.basisFun (Fin n) ℝ)) x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hb : EuclideanSpace.basisFun (Fin n) ℝ i = EuclideanSpace.single i (1 : ℝ) := by simp
    rw [hb]
    exact iteratedDeriv_two_along_eq_iteratedFDeriv_two kernel
      ((contDiff_backwardHeatKernel n t₀ t).of_le (by simp)) x _
  change deriv (fun t' ↦ backwardHeatKernel n t₀ t' x) t +
    ∑ i : Fin n, iteratedDeriv 2
      (fun s : ℝ ↦ kernel (x + s • EuclideanSpace.single i (1 : ℝ))) 0 = 0
  rw [hsum]
  exact backwardHeatEquation_laplacian hτ x

open MeasureTheory in
/-- In the matching dimension the kernel inherits mass one from the standard heat kernel. -/
theorem integral_backwardHeatKernel [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (hn : Module.finrank ℝ E = n) {t₀ t : ℝ} (hτ : t < t₀) :
    ∫ x : E, backwardHeatKernel n t₀ t x = 1 := by
  rw [backwardHeatKernel_eq_smul_heatKernel (E := E) (n := n) hτ, hn, sub_self, zero_div,
    Real.rpow_zero, one_smul]
  exact TauCeti.integral_heatKernel (sub_pos.mpr hτ)

end Comparison

section JointSmoothness

/-- **Joint smoothness of the kernel in time and space**, on `{t < t₀}`.

`contDiff_backwardHeatKernel` gives smoothness in the spatial variable at a fixed time.
This is the joint statement, which is what a transport formula needs: its regularity
hypotheses are about the integrand as a function on `ℝ × M`.

The restriction to `{t < t₀}` is essential rather than technical: at `t = t₀` the prefactor
`(4π(t₀-t))^(-n/2)` is singular, so no joint statement holds on a neighbourhood of `t₀`. -/
theorem contDiffOn_backwardHeatKernel_prod
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (n : ℕ) (t₀ : ℝ) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × V ↦ backwardHeatKernel n t₀ p.1 p.2)
      {p : ℝ × V | p.1 < t₀} := by
  intro p hp
  have hτpos : (0 : ℝ) < t₀ - p.1 := sub_pos.mpr hp
  -- the prefactor
  have hbase : ContDiffAt ℝ ⊤ (fun q : ℝ × V ↦ 4 * π * (t₀ - q.1)) p := by
    exact contDiffAt_const.mul ((contDiffAt_const).sub (contDiff_fst.contDiffAt))
  have hbase_ne : (fun q : ℝ × V ↦ 4 * π * (t₀ - q.1)) p ≠ 0 := by
    have : (0 : ℝ) < 4 * π * (t₀ - p.1) := by positivity
    exact ne_of_gt this
  have hpre : ContDiffAt ℝ ⊤
      (fun q : ℝ × V ↦ (4 * π * (t₀ - q.1)) ^ (-(n : ℝ) / 2)) p :=
    hbase.rpow_const_of_ne hbase_ne
  -- the exponent
  have hden : ContDiffAt ℝ ⊤ (fun q : ℝ × V ↦ 4 * (t₀ - q.1)) p :=
    contDiffAt_const.mul ((contDiffAt_const).sub (contDiff_fst.contDiffAt))
  have hden_ne : (fun q : ℝ × V ↦ 4 * (t₀ - q.1)) p ≠ 0 := by
    have : (0 : ℝ) < 4 * (t₀ - p.1) := by positivity
    exact ne_of_gt this
  have hnum : ContDiffAt ℝ ⊤ (fun q : ℝ × V ↦ -‖q.2‖ ^ 2) p :=
    (contDiff_norm_sq (𝕜 := ℝ)).contDiffAt.comp p contDiff_snd.contDiffAt |>.neg
  have hexparg : ContDiffAt ℝ ⊤
      (fun q : ℝ × V ↦ -‖q.2‖ ^ 2 / (4 * (t₀ - q.1))) p := hnum.div hden hden_ne
  have hexp : ContDiffAt ℝ ⊤
      (fun q : ℝ × V ↦ Real.exp (-‖q.2‖ ^ 2 / (4 * (t₀ - q.1)))) p :=
    Real.contDiff_exp.contDiffAt.comp p hexparg
  exact (hpre.mul hexp).contDiffWithinAt

/-- The set on which the kernel is jointly smooth is open. -/
theorem isOpen_lt_fst_backwardHeatKernel
    {V : Type*} [TopologicalSpace V] (t₀ : ℝ) :
    IsOpen {p : ℝ × V | p.1 < t₀} :=
  isOpen_lt continuous_fst continuous_const

end JointSmoothness

/-! ## The spatial gradient, in Fréchet form -/

section Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The spatial differential of the backward heat kernel:

  `dρ_x(v) = -(ρ(x)/(2τ)) ⟪x, v⟫`.

`hasDerivAt_backwardHeatKernel_dir` gives this as a derivative along a line; this is the
same fact as a Fréchet derivative, obtained by composing with that line. -/
theorem fderiv_backwardHeatKernel
    (m : ℕ) (t₀ : ℝ) {t : ℝ} (hτ : t < t₀) (x v : E) :
    fderiv ℝ (fun y : E ↦ backwardHeatKernel m t₀ t y) x v =
      -(backwardHeatKernel m t₀ t x / (2 * (t₀ - t))) * ⟪x, v⟫_ℝ := by
  have hdiff : HasFDerivAt (fun y : E ↦ backwardHeatKernel m t₀ t y)
      (fderiv ℝ (fun y : E ↦ backwardHeatKernel m t₀ t y) x) x :=
    ((contDiff_backwardHeatKernel m t₀ t).differentiable (by norm_num) x).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hbase : x + (0 : ℝ) • v = x := by simp
  have hdiff' : HasFDerivAt (fun y : E ↦ backwardHeatKernel m t₀ t y)
      (fderiv ℝ (fun y : E ↦ backwardHeatKernel m t₀ t y) x) (x + (0 : ℝ) • v) := by
    rw [hbase]; exact hdiff
  have hcomp := hdiff'.comp_hasDerivAt 0 hline
  exact hcomp.unique (hasDerivAt_backwardHeatKernel_dir m t₀ hτ x v)

end Gradient

/-! ## The rescaled kernel

Under Huisken's rescaling `F_rescaled = (2(T - t))^(-1/2) F`, the kernel centred at `(0, T)`
becomes the time-independent Gaussian `ρ_rescaled(x) = exp(-‖x‖²/2)`, up to a constant
(Huisken 1990, before Corollary 3.2). It is the kernel at `τ = 1/2`. -/

section Rescaled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The rescaled kernel `ρ_rescaled(x) = exp(-‖x‖² / 2)`. -/
noncomputable def rescaledHeatKernel (x : E) : ℝ :=
  Real.exp (-‖x‖ ^ 2 / 2)

omit [InnerProductSpace ℝ E] in
lemma rescaledHeatKernel_pos (x : E) : 0 < rescaledHeatKernel x :=
  Real.exp_pos _

omit [InnerProductSpace ℝ E] in
/-- `ρ_rescaled` is the backward heat kernel at `τ = 1/2`, up to the constant `(2π)^(n/2)`. -/
theorem rescaledHeatKernel_eq (n : ℕ) (x : E) :
    rescaledHeatKernel x = (2 * Real.pi) ^ ((n : ℝ) / 2) * backwardHeatKernel n (1 / 2) 0 x := by
  have h4 : (4 * Real.pi * (1 / 2 - 0) : ℝ) = 2 * Real.pi := by ring
  have h2 : (4 * (1 / 2 - 0) : ℝ) = 2 := by norm_num
  rw [rescaledHeatKernel, backwardHeatKernel, h4, h2, ← mul_assoc,
    ← Real.rpow_add (by positivity)]
  rw [show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]

open scoped ContDiff in
theorem contDiff_rescaledHeatKernel : ContDiff ℝ ∞ (rescaledHeatKernel (E := E)) :=
  Real.contDiff_exp.comp ((contDiff_norm_sq ℝ).neg.div_const 2)

/-- **`ρ_rescaled` along a moving point**: `d/ds ρ_rescaled(γ s) = -ρ_rescaled(γ) ⟪γ, γ'⟫`. -/
theorem hasDerivAt_rescaledHeatKernel_curve {γ : ℝ → E} {γ' : E} {t : ℝ}
    (hγ : HasDerivAt γ γ' t) :
    HasDerivAt (fun s ↦ rescaledHeatKernel (γ s))
      (-rescaledHeatKernel (γ t) * ⟪γ t, γ'⟫_ℝ) t := by
  have h := ((hγ.norm_sq).neg.div_const 2).exp
  refine h.congr_deriv ?_
  simp only [Pi.neg_apply, rescaledHeatKernel]
  ring

end Rescaled

end HuiskenMonotonicity
