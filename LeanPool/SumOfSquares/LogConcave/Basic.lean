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

public import LeanPool.SumOfSquares.LogConcave.Calculus
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Smooth log-concave laws

A law `μ` on `ℝ^ι` (`EuclideanSpace ℝ ι`) is **smooth log-concave** with curvature in `[κ, Λ]`
(`ProbabilityTheory.IsSmoothLogConcave`) if `μ` has the density `e^{-V}/∫ e^{-V}` for an
integrable `e^{-V}` and a `C²` potential with `κ I ≤ D²V ≤ Λ I`, `0 ≤ κ ≤ Λ`
(`ProbabilityTheory.LogConcave.IsConvexPotential`; the Hessian is `D(∇V)`). It is **smooth
strongly log-concave** (`ProbabilityTheory.IsSmoothStronglyLogConcave`) if moreover `κ > 0`; then
integrability is automatic. `ProbabilityTheory.IsIsotropic μ`: `E X = 0` and `E X Xᵀ = I`. The
generator `𝓛_V = 𝓛_{∇V}` and polynomial growth (`ProbabilityTheory.LogConcave.HasPolyGrowth`) are in
`SumOfSquares.LogConcave.Calculus`.

* Polynomials have polynomial growth through every order
  (`ProbabilityTheory.LogConcave.hasPolyGrowth_eval`).
* The potential: `‖D²V‖ ≤ Λ`, `‖∇V(x)‖ ≤ ‖∇V(0)‖ + Λ ‖x‖`, so `∇V` has polynomial growth through
  order one and `𝓛_V u` through order `k ≤ 1` when `u` has it through `k + 2`
  (`ProbabilityTheory.LogConcave.IsConvexPotential.hasPolyGrowth_generator`); `V` is
  `κ`-strongly convex, and the **Gaussian envelope**
  `e^{-V(x)} ≤ e^{-V(0) + ‖∇V(0)‖²/κ} e^{-κ ‖x‖²/4}` for `κ > 0`
  (`ProbabilityTheory.LogConcave.IsConvexPotential.exp_neg_le`).
* The law: `μ` is a probability measure, functions of polynomial growth are integrable and square
  integrable (`ProbabilityTheory.IsSmoothLogConcave.integrable_of_hasPolyGrowth`,
  `ProbabilityTheory.IsSmoothLogConcave.memLp_two_of_hasPolyGrowth`), and **integration by
  parts** `∫ f (-𝓛_V g) dμ = ∫ ⟨∇f, ∇g⟩ dμ` for `HasPolyGrowth 1 f`, `HasPolyGrowth 2 g`
  (`ProbabilityTheory.IsSmoothLogConcave.integral_mul_neg_generator`); hence `∫ 𝓛_V g dμ = 0`.
* Isotropic laws (`ProbabilityTheory.IsIsotropic.*`): a finite second moment, `E ⟨a, X⟩ = 0`,
  `E ⟨c, X⟩² = ‖c‖²`, and `E (∑ⱼ wⱼ Xⱼ)² = ∑ⱼ wⱼ²`.
* The standard Gaussian has the density `φ(x) = e^{-‖x‖²/2}/∫ e^{-‖y‖²/2}`
  (`ProbabilityTheory.stdGaussianDensity`, `ProbabilityTheory.stdGaussian_eq_withDensity`), so it
  is strongly log-concave with potential `‖x‖²/2` and curvature one
  (`ProbabilityTheory.isSmoothStronglyLogConcave_stdGaussian`); it is isotropic
  (`ProbabilityTheory.isIsotropic_stdGaussian`) and has all moments.
* Mathlib-general integral inequalities: Cauchy–Schwarz `E F G ≤ (E F²)^{1/2} (E G²)^{1/2}`
  (`ProbabilityTheory.LogConcave.integral_mul_le_sqrt`), Jensen `(E F)² ≤ E F²`
  (`ProbabilityTheory.LogConcave.sq_integral_le_integral_sq`), and Minkowski in `L²`
  (`ProbabilityTheory.LogConcave.integral_sub_sq_le`, `integral_add_sq_le`).

**Proof sketch.**
* Polynomials have temperate growth (closed under sums and products of coordinates); their
  derivative `∑ⱼ ∂ⱼp(x) xⱼ` follows by induction on the polynomial.
* `A = D(∇V)(x)` is symmetric since `V` is `C²` and has `0 ≤ ⟨A v, v⟩ ≤ Λ ‖v‖²`, so `‖A‖ ≤ Λ`
  (`ProbabilityTheory.LogConcave.norm_le_of_inner_le`); the mean value theorem gives the score
  bound.
* On a segment, `t ↦ DV(x + t d) d - κ t ‖d‖²` has derivative `D²V(d, d) - κ ‖d‖² ≥ 0`, so the
  mean value theorem gives `V(y) ≥ V(x) + DV(x)(y - x) + κ ‖y - x‖²/2`. Applied at
  `z = a x + b y` toward `x` and `y`, it gives strong convexity; at `x = 0`, with
  `‖∇V(0)‖ ‖x‖ ≤ ‖∇V(0)‖²/κ + κ ‖x‖²/4`, the envelope.
* Linear growth for `κ ≥ 0`: `L = {V ≤ V(0) + 1}` is convex, contains a ball `B(0, r)`, and has
  finite volume (`e^{-V} ≥ e^{-V(0)-1}` on `L`). A point `y ∈ L` with `‖y‖ ≥ 2 N r` puts the `N`
  disjoint balls `B(k r y/‖y‖, r/2)` in `L`, so `L ⊆ B(0, R)`; convexity on `[0, x]` then gives
  `V(x) ≥ ‖x‖/R - b`. Hence `(1 + ‖x‖)^N e^{-V(x)} ≤ C (1 + ‖x‖)^{-(d+1)}` is integrable; for
  `κ > 0` the envelope gives a linear lower bound directly.
* Integration by parts on `ℝ^ι` along `eᵢ`, for `f e^{-V}` against `∂ᵢg` (all products have
  polynomial growth times `e^{-V}`), gives `∫ (f ∂ᵢV ∂ᵢg - f ∂ᵢ²g) e^{-V} = ∫ ∂ᵢf ∂ᵢg e^{-V}`.
  Summing over `i` (`Δg = ∑ᵢ ∂ᵢ²g`, `Dg(∇V) = ∑ᵢ ∂ᵢV ∂ᵢg`) and dividing by `∫ e^{-V}` gives the
  identity; `f = 1` gives `∫ 𝓛_V g dμ = 0`.
* Isotropy: `E ⟨eᵢ, X⟩² = 1` makes every `Xᵢ²` integrable. The Gaussian density: both sides have
  the characteristic function `e^{-‖t‖²/2}`; its potential has Hessian `I`, and its covariance is
  `I`.
-/

@[expose] public section

open MeasureTheory Laplacian
open scoped RealInnerProductSpace ENNReal

namespace ProbabilityTheory

namespace LogConcave

/-! ### Polynomial bounds -/

section PolyBound

variable {E G H : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- `‖h x‖ ≤ C (1 + ‖x‖)^N` for some `C` and `N`. -/
private def PolyBound (h : E → G) : Prop :=
  ∃ C : ℝ, ∃ N : ℕ, ∀ x, ‖h x‖ ≤ C * (1 + ‖x‖) ^ N

private lemma PolyBound.smul {s : E → ℝ} {w : E → G} (hs : PolyBound s) (hw : PolyBound w) :
    PolyBound fun x ↦ s x • w x := by
  obtain ⟨C₁, N₁, h₁⟩ := hs
  obtain ⟨C₂, N₂, h₂⟩ := hw
  refine ⟨C₁ * C₂, N₁ + N₂, fun x ↦ ?_⟩
  rw [norm_smul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h₁ x) (h₂ x) (norm_nonneg _) ((norm_nonneg _).trans (h₁ x))

private lemma PolyBound.mul {s t : E → ℝ} (hs : PolyBound s) (ht : PolyBound t) :
    PolyBound fun x ↦ s x * t x :=
  hs.smul ht

private lemma PolyBound.apply {h : E → H →L[ℝ] G} (hh : PolyBound h) (v : H) :
    PolyBound fun x ↦ h x v := by
  obtain ⟨C, N, hC⟩ := hh
  refine ⟨C * ‖v‖, N, fun x ↦ ?_⟩
  calc ‖h x v‖ ≤ ‖h x‖ * ‖v‖ := (h x).le_opNorm v
    _ ≤ C * (1 + ‖x‖) ^ N * ‖v‖ := mul_le_mul_of_nonneg_right (hC x) (norm_nonneg v)
    _ = C * ‖v‖ * (1 + ‖x‖) ^ N := by ring

variable [NormedSpace ℝ E] {k : ℕ} {f : E → G}

private lemma HasPolyGrowth.polyBound_iteratedFDeriv (hf : HasPolyGrowth k f) {j : ℕ}
    (hj : j ≤ k) : PolyBound (iteratedFDeriv ℝ j f) := by
  obtain ⟨-, C, N, h⟩ := hf
  exact ⟨C, N, h j hj⟩

private lemma HasPolyGrowth.polyBound (hf : HasPolyGrowth k f) : PolyBound f := by
  obtain ⟨C, N, h⟩ := hf.polyBound_iteratedFDeriv (Nat.zero_le k)
  exact ⟨C, N, fun x ↦ by simpa using h x⟩

private lemma HasPolyGrowth.polyBound_fderiv (hf : HasPolyGrowth k f) (hk : 1 ≤ k) :
    PolyBound (fderiv ℝ f) := by
  obtain ⟨C, N, h⟩ := hf.polyBound_iteratedFDeriv hk
  exact ⟨C, N, fun x ↦ by simpa [norm_iteratedFDeriv_one] using h x⟩

private lemma HasPolyGrowth.polyBound_fderiv_fderiv (hf : HasPolyGrowth k f) (hk : 2 ≤ k) :
    PolyBound (fderiv ℝ (fderiv ℝ f)) := by
  obtain ⟨C, N, h⟩ := hf.polyBound_iteratedFDeriv hk
  refine ⟨C, N, fun x ↦ ?_⟩
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  exact h x

end PolyBound

variable {ι : Type*} [Fintype ι]

/-- A **convex potential** with curvature in `[κ, Λ]`: `V` is `C²` and its Hessian `D(∇V)` has
`κ ‖v‖² ≤ ⟨D(∇V)(x) v, v⟩ ≤ Λ ‖v‖²`, with `0 ≤ κ ≤ Λ`. -/
structure IsConvexPotential (V : EuclideanSpace ℝ ι → ℝ) (κ Λ : ℝ) : Prop where
  /-- `V` is `C²`. -/
  contDiff : ContDiff ℝ 2 V
  /-- `κ ≥ 0`. -/
  curv_nonneg : 0 ≤ κ
  /-- `κ ≤ Λ` (automatic for nonempty `ι`). -/
  curv_le : κ ≤ Λ
  /-- `κ I ≤ D²V(x)`. -/
  hessian_lower : ∀ x v, κ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient V) x v, v⟫
  /-- `D²V(x) ≤ Λ I`. -/
  hessian_upper : ∀ x v, ⟪fderiv ℝ (gradient V) x v, v⟫ ≤ Λ * ‖v‖ ^ 2

/-! ### Polynomials -/

private lemma hasTemperateGrowth_eval (p : MvPolynomial ι ℝ) :
    Function.HasTemperateGrowth fun x : EuclideanSpace ℝ ι ↦ MvPolynomial.eval (⇑x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa using hp.fun_add hq
  | mul_X p i hp => simpa using hp.fun_mul (EuclideanSpace.proj (𝕜 := ℝ) i).hasTemperateGrowth

/-- Polynomials have polynomial growth with all their derivatives. -/
theorem hasPolyGrowth_eval (p : MvPolynomial ι ℝ) (k : ℕ) :
    HasPolyGrowth k fun x : EuclideanSpace ℝ ι ↦ MvPolynomial.eval (⇑x) p :=
  (hasTemperateGrowth_eval p).hasPolyGrowth k

private lemma hasFDerivAt_eval (p : MvPolynomial ι ℝ) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ MvPolynomial.eval (⇑y) p)
      (∑ j, MvPolynomial.eval (⇑x) (MvPolynomial.pderiv j p) • EuclideanSpace.proj (𝕜 := ℝ) j)
      x := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasFDerivAt_const a x
  | add p q hp hq => simpa [Finset.sum_add_distrib, add_smul] using hp.fun_add hq
  | mul_X p i hp =>
    convert hp.fun_mul (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt using 1
    · funext y
      simp
    · ext v
      simp only [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero, map_add, map_mul, MvPolynomial.eval_X, sum_apply, smul_apply,
        PiLp.proj_apply, add_apply, Finset.mul_sum, add_mul, Finset.sum_add_distrib]
      congr 1
      · simp only [apply_ite (MvPolynomial.eval _), map_zero, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      · exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- The gradient of a polynomial is the vector of its partial derivatives. -/
theorem gradient_eval_apply (p : MvPolynomial ι ℝ) (x : EuclideanSpace ℝ ι) (j : ι) :
    gradient (fun y : EuclideanSpace ℝ ι ↦ MvPolynomial.eval (⇑y) p) x j =
      MvPolynomial.eval (⇑x) (MvPolynomial.pderiv j p) := by
  classical
  have h := EuclideanSpace.inner_single_right j (1 : ℝ)
    (gradient (fun y : EuclideanSpace ℝ ι ↦ MvPolynomial.eval (⇑y) p) x)
  simp only [one_mul, conj_trivial] at h
  rw [← h, inner_gradient_left, (hasFDerivAt_eval p x).fderiv]
  simp

namespace IsConvexPotential

variable {V : EuclideanSpace ℝ ι → ℝ} {κ Λ : ℝ}

private lemma differentiable (hV : IsConvexPotential V κ Λ) : Differentiable ℝ V :=
  hV.contDiff.differentiable (by norm_num)

private lemma differentiable_fderiv (hV : IsConvexPotential V κ Λ) :
    Differentiable ℝ (fderiv ℝ V) :=
  (hV.contDiff.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)

private lemma differentiable_gradient (hV : IsConvexPotential V κ Λ) :
    Differentiable ℝ (gradient V) :=
  (contDiff_gradient (n := 1) hV.contDiff).differentiable one_ne_zero

private lemma hessian_lower' (hV : IsConvexPotential V κ Λ) (x v : EuclideanSpace ℝ ι) :
    κ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v := by
  rw [← inner_fderiv_gradient (hV.differentiable_fderiv x), real_inner_comm]
  exact hV.hessian_lower x v

/-- `‖D²V(x)‖ ≤ Λ`. -/
theorem norm_fderiv_gradient_le (hV : IsConvexPotential V κ Λ) (x : EuclideanSpace ℝ ι) :
    ‖fderiv ℝ (gradient V) x‖ ≤ Λ := by
  refine norm_le_of_inner_le _ (hV.curv_nonneg.trans hV.curv_le) (fun v w ↦ ?_)
    (fun v ↦ (mul_nonneg hV.curv_nonneg (sq_nonneg _)).trans (hV.hessian_lower x v))
    (hV.hessian_upper x)
  rw [real_inner_comm, inner_fderiv_gradient_comm hV.contDiff]

/-- The score grows at most linearly: `‖∇V(x)‖ ≤ ‖∇V(0)‖ + Λ ‖x‖`. -/
theorem norm_gradient_le (hV : IsConvexPotential V κ Λ) (x : EuclideanSpace ℝ ι) :
    ‖gradient V x‖ ≤ ‖gradient V 0‖ + Λ * ‖x‖ := by
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (f := gradient V)
    (fun z _ ↦ hV.differentiable_gradient z)
    (fun z _ ↦ hV.norm_fderiv_gradient_le z) convex_univ (Set.mem_univ 0) (Set.mem_univ x)
  rw [sub_zero] at h
  calc ‖gradient V x‖ = ‖gradient V 0 + (gradient V x - gradient V 0)‖ := by
        rw [add_sub_cancel]
    _ ≤ ‖gradient V 0‖ + ‖gradient V x - gradient V 0‖ := norm_add_le _ _
    _ ≤ ‖gradient V 0‖ + Λ * ‖x‖ := by linarith

/-- The score `∇V` has polynomial growth through order one. -/
theorem hasPolyGrowth_gradient (hV : IsConvexPotential V κ Λ) :
    HasPolyGrowth 1 (gradient V) := by
  have hΛ : 0 ≤ Λ := hV.curv_nonneg.trans hV.curv_le
  refine ⟨contDiff_gradient hV.contDiff, ‖gradient V 0‖ + Λ, 1, fun j hj x ↦ ?_⟩
  have hx := norm_nonneg x
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
  · rw [norm_iteratedFDeriv_zero]
    nlinarith [hV.norm_gradient_le x, norm_nonneg (gradient V 0)]
  · rw [norm_iteratedFDeriv_one]
    nlinarith [hV.norm_fderiv_gradient_le x, norm_nonneg (gradient V 0)]

/-- The Hessian `D(∇V)` is continuous and bounded by `Λ`. -/
theorem hasPolyGrowth_hessian (hV : IsConvexPotential V κ Λ) :
    HasPolyGrowth 0 (fderiv ℝ (gradient V)) :=
  hasPolyGrowth_zero_iff.2 ⟨(contDiff_gradient (n := 1) hV.contDiff).continuous_fderiv
    one_ne_zero, Λ, 0, fun x ↦ by simpa using hV.norm_fderiv_gradient_le x⟩

/-- `𝓛_V u` has polynomial growth through order `k ≤ 1` if `u` has it through `k + 2`. -/
theorem hasPolyGrowth_generator {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hV : IsConvexPotential V κ Λ) {k : ℕ} (hk : k ≤ 1) {u : EuclideanSpace ℝ ι → F}
    (hu : HasPolyGrowth (k + 2) u) : HasPolyGrowth k (generator (gradient V) u) :=
  hu.generator (hV.hasPolyGrowth_gradient.mono hk)

/-- The first-order bound `V(y) ≥ V(x) + DV(x)(y - x) + κ ‖y - x‖²/2`. -/
private lemma add_fderiv_le (hV : IsConvexPotential V κ Λ) (x y : EuclideanSpace ℝ ι) :
    V x + fderiv ℝ V x (y - x) + κ / 2 * ‖y - x‖ ^ 2 ≤ V y := by
  set d := y - x with hd
  have hline (t : ℝ) : HasDerivAt (fun t : ℝ ↦ x + t • d) d t :=
    (((hasDerivAt_id' t).smul_const d).const_add x).congr_deriv (one_smul ℝ d)
  have hk (t : ℝ) : HasDerivAt (fun t ↦ fderiv ℝ V (x + t • d) d - κ * ‖d‖ ^ 2 * t)
      (fderiv ℝ (fderiv ℝ V) (x + t • d) d d - κ * ‖d‖ ^ 2) t := by
    have h2 : HasDerivAt (fun t ↦ fderiv ℝ V (x + t • d)) (fderiv ℝ (fderiv ℝ V) (x + t • d) d) t :=
      (hV.differentiable_fderiv (x + t • d)).hasFDerivAt.comp_hasDerivAt t (hline t)
    have h1 : HasDerivAt (fun t ↦ fderiv ℝ V (x + t • d) d)
        (fderiv ℝ (fderiv ℝ V) (x + t • d) d d) t := by
      simpa using h2.clm_apply (hasDerivAt_const t d)
    exact (h1.fun_sub ((hasDerivAt_id' t).const_mul (κ * ‖d‖ ^ 2))).congr_deriv (by ring)
  have hmono : Monotone fun t ↦ fderiv ℝ V (x + t • d) d - κ * ‖d‖ ^ 2 * t :=
    monotone_of_deriv_nonneg (fun t ↦ (hk t).differentiableAt) fun t ↦ by
      rw [(hk t).deriv]; linarith [hV.hessian_lower' (x + t • d) d]
  have hh (t : ℝ) : HasDerivAt
      (fun t : ℝ ↦ V (x + t • d) - fderiv ℝ V x d * t - κ / 2 * ‖d‖ ^ 2 * t ^ 2)
      (fderiv ℝ V (x + t • d) d - κ * ‖d‖ ^ 2 * t - fderiv ℝ V x d) t := by
    have h1 : HasDerivAt (fun t ↦ V (x + t • d)) (fderiv ℝ V (x + t • d) d) t :=
      (hV.differentiable (x + t • d)).hasFDerivAt.comp_hasDerivAt t (hline t)
    exact ((h1.fun_sub ((hasDerivAt_id' t).const_mul (fderiv ℝ V x d))).fun_sub
      ((hasDerivAt_pow 2 t).const_mul (κ / 2 * ‖d‖ ^ 2))).congr_deriv (by norm_num; ring)
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (fun t _ ↦ (hh t).continuousAt.continuousWithinAt) fun t _ ↦ hh t
  have h0 := hmono hc.1.le
  have hy : x + d = y := by rw [hd, add_sub_cancel]
  simp only [zero_smul, add_zero, mul_zero, sub_zero, one_smul, one_pow, mul_one,
    zero_pow two_ne_zero, div_one, hy] at h0 hc'
  linarith

/-- `V` is `κ`-strongly convex. -/
theorem strongConvexOn (hV : IsConvexPotential V κ Λ) : StrongConvexOn Set.univ κ V := by
  unfold StrongConvexOn UniformConvexOn
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  obtain rfl : a = 1 - b := by linarith
  set z := (1 - b) • x + b • y
  have h1 := hV.add_fderiv_le z x
  have h2 := hV.add_fderiv_le z y
  have hx : x - z = b • (x - y) := by simp only [z]; module
  have hy : y - z = (b - 1) • (x - y) := by simp only [z]; module
  rw [hx, map_smul, norm_smul, smul_eq_mul, mul_pow, Real.norm_eq_abs, sq_abs] at h1
  rw [hy, map_smul, norm_smul, smul_eq_mul, mul_pow, Real.norm_eq_abs, sq_abs] at h2
  simp only [smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

/-- `V` is convex. -/
theorem convexOn (hV : IsConvexPotential V κ Λ) : ConvexOn ℝ Set.univ V :=
  UniformConvexOn.convexOn hV.strongConvexOn fun r ↦ by
    change (0 : ℝ) ≤ κ / 2 * r ^ 2
    have := hV.curv_nonneg
    positivity

private lemma neg_mul_le_fderiv (V : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    -(‖gradient V 0‖ * ‖x‖) ≤ fderiv ℝ V 0 x := by
  rw [← inner_gradient_left]
  exact neg_le_of_abs_le (abs_real_inner_le_norm _ _)

/-- The **Gaussian envelope** `e^{-V(x)} ≤ e^{-V(0) + ‖∇V(0)‖²/κ} e^{-κ ‖x‖²/4}` for `κ > 0`. -/
theorem exp_neg_le (hV : IsConvexPotential V κ Λ) (hκ : 0 < κ) (x : EuclideanSpace ℝ ι) :
    Real.exp (-V x) ≤
      Real.exp (-V 0 + ‖gradient V 0‖ ^ 2 / κ) * Real.exp (-(κ / 4) * ‖x‖ ^ 2) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have h := hV.add_fderiv_le 0 x
  rw [sub_zero] at h
  have h2 := neg_mul_le_fderiv V x
  have h3 : ‖gradient V 0‖ * ‖x‖ ≤ ‖gradient V 0‖ ^ 2 / κ + κ / 4 * ‖x‖ ^ 2 := by
    rw [div_add' _ _ _ hκ.ne', le_div_iff₀ hκ]
    nlinarith [sq_nonneg (‖gradient V 0‖ - κ * ‖x‖ / 2)]
  linarith

/-! ### Exponential decay -/

/-- The score is of linear growth. -/
private lemma polyBound_fderiv (hV : IsConvexPotential V κ Λ) : PolyBound (fderiv ℝ V) := by
  refine ⟨‖gradient V 0‖ + Λ, 1, fun x ↦ ?_⟩
  have hΛ : 0 ≤ Λ := hV.curv_nonneg.trans hV.curv_le
  rw [show ‖fderiv ℝ V x‖ = ‖gradient V x‖ from
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.norm_map _).symm, pow_one]
  have h := hV.norm_gradient_le x
  nlinarith [norm_nonneg x, norm_nonneg (gradient V 0)]

end IsConvexPotential

/-- A sublevel set of `V` has finite volume when `e^{-V}` is integrable. -/
private lemma volume_le_ne_top {V : EuclideanSpace ℝ ι → ℝ} (hV : Continuous V)
    (hint : Integrable fun x ↦ Real.exp (-V x)) (c : ℝ) : volume {y | V y ≤ c} ≠ ∞ := by
  have hm : AEMeasurable (fun x ↦ ENNReal.ofReal (Real.exp (-V x))) volume :=
    (by fun_prop : Continuous fun x ↦ Real.exp (-V x)).measurable.ennreal_ofReal.aemeasurable
  have h := mul_meas_ge_le_lintegral₀ hm (ENNReal.ofReal (Real.exp (-c)))
  have hsub : {y | V y ≤ c} ⊆
      {x | ENNReal.ofReal (Real.exp (-c)) ≤ ENNReal.ofReal (Real.exp (-V x))} :=
    fun y hy ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg hy))
  have hε : ENNReal.ofReal (Real.exp (-c)) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  intro htop
  have h2 : volume {x | ENNReal.ofReal (Real.exp (-c)) ≤ ENNReal.ofReal (Real.exp (-V x))} = ∞ :=
    top_unique (htop ▸ measure_mono hsub)
  rw [h2, ENNReal.mul_top hε] at h
  exact absurd h (not_le.2 hint.lintegral_lt_top)

/-- A convex set containing `B(0, r)` contains `B(s y, r/2)` for `y` in it and `s ∈ [0, 1/2]`. -/
private lemma mem_of_mem_ball_smul {L : Set (EuclideanSpace ℝ ι)} (hL : Convex ℝ L) {r : ℝ}
    (hr : 0 < r) (hball : Metric.ball 0 r ⊆ L) {y : EuclideanSpace ℝ ι} (hy : y ∈ L) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2) {z : EuclideanSpace ℝ ι}
    (hz : z ∈ Metric.ball (s • y) (r / 2)) : z ∈ L := by
  have h1s : 0 < 1 - s := by linarith
  set b := (1 - s)⁻¹ • (z - s • y)
  have hb : b ∈ Metric.ball (0 : EuclideanSpace ℝ ι) r := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h1s.le),
      inv_mul_lt_iff₀ h1s]
    rw [Metric.mem_ball, dist_eq_norm] at hz
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - s) hr.le]
  have hz' : z = s • y + (1 - s) • b := by
    simp only [b, smul_smul, mul_inv_cancel₀ h1s.ne', one_smul]
    abel
  rw [hz']
  exact hL hy (hball hb) hs0 h1s.le (by ring)

/-- A convex set containing `B(0, r)` and a point `y` with `‖y‖ ≥ 2 N r` contains `N` disjoint
balls of radius `r/2`. -/
private lemma nat_mul_volume_ball_le {L : Set (EuclideanSpace ℝ ι)} (hL : Convex ℝ L) {r : ℝ}
    (hr : 0 < r) (hball : Metric.ball 0 r ⊆ L) {y : EuclideanSpace ℝ ι} (hy : y ∈ L) {N : ℕ}
    (hN : 2 * N * r ≤ ‖y‖) :
    N * volume (Metric.ball (0 : EuclideanSpace ℝ ι) (r / 2)) ≤ volume L := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hNpos
  have hy0 : 0 < ‖y‖ := lt_of_lt_of_le (by positivity) hN
  set c : ℕ → EuclideanSpace ℝ ι := fun k ↦ (k * r / ‖y‖) • y
  have hsub : ∀ k ∈ Finset.range N, Metric.ball (c k) (r / 2) ⊆ L := by
    intro k hk z hz
    have hkN : (k : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.1 hk
    refine mem_of_mem_ball_smul hL hr hball hy (by positivity) ?_ hz
    rw [div_le_iff₀ hy0]
    nlinarith
  have hdisj : (↑(Finset.range N) : Set ℕ).PairwiseDisjoint fun k ↦ Metric.ball (c k) (r / 2) := by
    intro j _ k _ hjk
    refine Metric.ball_disjoint_ball ?_
    have hc : c j - c k = (((j : ℝ) - k) * r / ‖y‖) • y := by
      simp only [c, ← sub_smul, sub_mul, sub_div]
    rw [dist_eq_norm, hc, norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hr,
      abs_of_pos hy0, div_mul_cancel₀ _ hy0.ne']
    have h1 : (1 : ℝ) ≤ |(j : ℝ) - k| := by
      rcases Nat.lt_or_gt_of_ne hjk with h | h
      · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]
        linarith
    nlinarith
  calc (N : ℝ≥0∞) * volume (Metric.ball (0 : EuclideanSpace ℝ ι) (r / 2))
      = ∑ k ∈ Finset.range N, volume (Metric.ball (c k) (r / 2)) := by
        simp [Measure.addHaar_ball_center]
    _ = volume (⋃ k ∈ Finset.range N, Metric.ball (c k) (r / 2)) :=
        (measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_ball).symm
    _ ≤ volume L := measure_mono (Set.iUnion₂_subset hsub)

namespace IsConvexPotential

variable {V : EuclideanSpace ℝ ι → ℝ} {κ Λ : ℝ}

/-- The sublevel set `{V ≤ V(0) + 1}` is bounded when `e^{-V}` is integrable. -/
private lemma exists_norm_lt (hV : IsConvexPotential V κ Λ)
    (hint : Integrable fun x ↦ Real.exp (-V x)) :
    ∃ R > 0, ∀ y, V y ≤ V 0 + 1 → ‖y‖ < R := by
  have hVc : Continuous V := hV.contDiff.continuous
  set L := {y | V y ≤ V 0 + 1}
  have hL : Convex ℝ L := by
    intro y hy z hz a b ha hb hab
    have h := hV.convexOn.2 (Set.mem_univ y) (Set.mem_univ z) ha hb hab
    obtain rfl : b = 1 - a := by linarith
    simp only [L, Set.mem_ofPred_eq, smul_eq_mul] at hy hz h ⊢
    nlinarith [mul_le_mul_of_nonneg_left hy ha, mul_le_mul_of_nonneg_left hz hb]
  have hLfin : volume L ≠ ∞ := volume_le_ne_top hVc hint _
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_lt hVc continuous_const) 0
    (show V 0 < V 0 + 1 by linarith)
  have hball' : Metric.ball 0 r ⊆ L := fun z hz ↦ le_of_lt (hball hz)
  have hpos : volume (Metric.ball (0 : EuclideanSpace ℝ ι) (r / 2)) ≠ 0 :=
    (Metric.measure_ball_pos volume 0 (by positivity)).ne'
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hpos hLfin
  have hN0 : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h] at hN
    · exact Nat.cast_pos.2 h
  refine ⟨2 * N * r, by positivity, fun y hy ↦ ?_⟩
  by_contra! h
  exact absurd (nat_mul_volume_ball_le hL hr hball' hy h) (not_le.2 hN)

/-- A convex `V` with integrable `e^{-V}` grows at least linearly. -/
private lemma exists_linear_le (hV : IsConvexPotential V κ Λ)
    (hint : Integrable fun x ↦ Real.exp (-V x)) :
    ∃ a > 0, ∃ b, ∀ x, a * ‖x‖ - b ≤ V x := by
  obtain ⟨R, hR, hL⟩ := hV.exists_norm_lt hint
  refine ⟨1 / R, by positivity, ‖gradient V 0‖ * R + 1 - V 0, fun x ↦ ?_⟩
  have hg := mul_nonneg (norm_nonneg (gradient V 0)) hR.le
  rcases lt_or_ge ‖x‖ R with hx | hx
  · have h1 := hV.add_fderiv_le 0 x
    have h2 := neg_mul_le_fderiv V x
    have h3 : 1 / R * ‖x‖ ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_one hR]
      exact hx.le
    have h4 : ‖gradient V 0‖ * ‖x‖ ≤ ‖gradient V 0‖ * R :=
      mul_le_mul_of_nonneg_left hx.le (norm_nonneg _)
    have h5 : 0 ≤ κ / 2 * ‖x‖ ^ 2 := by
      have := hV.curv_nonneg
      positivity
    rw [sub_zero] at h1
    linarith
  · have hx0 : 0 < ‖x‖ := hR.trans_le hx
    set θ := R / ‖x‖
    have hθ0 : 0 ≤ θ := by positivity
    have hθ1 : θ ≤ 1 := (div_le_one hx0).2 hx
    have hz : ‖θ • x‖ = R := by
      rw [norm_smul, Real.norm_of_nonneg hθ0, div_mul_cancel₀ _ hx0.ne']
    have hVz : V 0 + 1 < V (θ • x) := by
      by_contra! h
      exact lt_irrefl R (hz ▸ hL _ h)
    have hconv := hV.convexOn.2 (Set.mem_univ x) (Set.mem_univ 0) hθ0 (sub_nonneg.2 hθ1)
      (add_sub_cancel θ 1)
    simp only [smul_zero, add_zero, smul_eq_mul] at hconv
    have h1 : ‖x‖ < R * (V x - V 0) := by
      have h : 1 < θ * (V x - V 0) := by linarith
      rw [div_mul_eq_mul_div, lt_div_iff₀ hx0, one_mul] at h
      exact h
    have h2 : 1 / R * ‖x‖ ≤ V x - V 0 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hR]
      linarith
    linarith

end IsConvexPotential

/-- `(1 + t)^M e^{-a t} ≤ M! e^a / a^M` for `t ≥ 0`. -/
private lemma one_add_pow_mul_exp_neg_le {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (M : ℕ) :
    (1 + t) ^ M * Real.exp (-(a * t)) ≤ M.factorial * Real.exp a / a ^ M := by
  have h := Real.pow_div_factorial_le_exp (x := a * (1 + t)) (by positivity) M
  rw [div_le_iff₀ (by positivity)] at h
  rw [le_div_iff₀ (by positivity)]
  calc (1 + t) ^ M * Real.exp (-(a * t)) * a ^ M = (a * (1 + t)) ^ M * Real.exp (-(a * t)) := by
        rw [mul_pow]; ring
    _ ≤ Real.exp (a * (1 + t)) * M.factorial * Real.exp (-(a * t)) := by gcongr
    _ = M.factorial * Real.exp (a * (1 + t) + -(a * t)) := by rw [Real.exp_add]; ring
    _ = M.factorial * Real.exp a := by rw [show a * (1 + t) + -(a * t) = a by ring]

/-- `(1 + ‖x‖)^N e^{-V(x)}` is integrable when `V(x) ≥ a ‖x‖ - b` with `a > 0`. -/
private lemma integrable_one_add_norm_pow_mul_exp_neg {V : EuclideanSpace ℝ ι → ℝ}
    (hV : Continuous V) {a b : ℝ} (ha : 0 < a) (hab : ∀ x, a * ‖x‖ - b ≤ V x) (N : ℕ) :
    Integrable fun x : EuclideanSpace ℝ ι ↦ (1 + ‖x‖) ^ N * Real.exp (-V x) := by
  set d := Module.finrank ℝ (EuclideanSpace ℝ ι)
  set K := (N + (d + 1)).factorial * Real.exp a / a ^ (N + (d + 1))
  have hint : Integrable fun x : EuclideanSpace ℝ ι ↦ (1 + ‖x‖) ^ (-((d + 1 : ℕ) : ℝ)) :=
    integrable_one_add_norm (by push_cast; linarith)
  refine (hint.const_mul (Real.exp b * K)).mono'
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ ι ↦
      (1 + ‖x‖) ^ N * Real.exp (-V x)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hx : 0 < 1 + ‖x‖ := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg hx.le, Real.rpow_natCast,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc (1 + ‖x‖) ^ N * Real.exp (-V x) * (1 + ‖x‖) ^ (d + 1)
      = (1 + ‖x‖) ^ (N + (d + 1)) * Real.exp (-V x) := by ring
    _ ≤ (1 + ‖x‖) ^ (N + (d + 1)) * (Real.exp b * Real.exp (-(a * ‖x‖))) := by
        gcongr
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith [hab x])
    _ = Real.exp b * ((1 + ‖x‖) ^ (N + (d + 1)) * Real.exp (-(a * ‖x‖))) := by ring
    _ ≤ Real.exp b * K := by gcongr; exact one_add_pow_mul_exp_neg_le ha (norm_nonneg x) _

namespace IsConvexPotential

variable {V : EuclideanSpace ℝ ι → ℝ} {κ Λ : ℝ} {G : Type*} [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- `(s e^{-V}) • w` is integrable for continuous `s, w` of polynomial growth. -/
private lemma integrable_mul_exp_smul (hV : IsConvexPotential V κ Λ)
    (hint : Integrable fun x ↦ Real.exp (-V x)) {s : EuclideanSpace ℝ ι → ℝ}
    {w : EuclideanSpace ℝ ι → G} (hs : Continuous s) (hsb : PolyBound s) (hw : Continuous w)
    (hwb : PolyBound w) : Integrable fun x ↦ (s x * Real.exp (-V x)) • w x := by
  obtain ⟨C, N, hC⟩ := hsb.smul hwb
  obtain ⟨a, ha, b, hab⟩ := hV.exists_linear_le hint
  have hVc : Continuous V := hV.contDiff.continuous
  refine ((integrable_one_add_norm_pow_mul_exp_neg hVc ha hab N).const_mul C).mono'
    (by fun_prop : Continuous fun x ↦ (s x * Real.exp (-V x)) • w x).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [norm_smul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc ‖s x‖ * Real.exp (-V x) * ‖w x‖ = ‖s x • w x‖ * Real.exp (-V x) := by
        rw [norm_smul]; ring
    _ ≤ C * (1 + ‖x‖) ^ N * Real.exp (-V x) := by gcongr; exact hC x
    _ = C * ((1 + ‖x‖) ^ N * Real.exp (-V x)) := by ring

end IsConvexPotential

/-! ### Cauchy–Schwarz and Minkowski -/

section Integrals

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Cauchy–Schwarz** `E F G ≤ (E F²)^{1/2} (E G²)^{1/2}` (Mathlib-general). -/
theorem integral_mul_le_sqrt {F G : α → ℝ} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    ∫ x, F x * G x ∂μ ≤ √(∫ x, F x ^ 2 ∂μ) * √(∫ x, G x ^ 2 ∂μ) := by
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  have key : ∀ H : α → ℝ, (∫ x, ‖H x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = √(∫ x, H x ^ 2 ∂μ) := by
    intro H
    rw [Real.sqrt_eq_rpow]
    congr 2
    funext x
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hH := integral_mul_norm_le_Lp_mul_Lq (μ := μ) Real.HolderConjugate.two_two
    (by rw [h2]; exact hF) (by rw [h2]; exact hG)
  rw [key F, key G] at hH
  refine le_trans (integral_mono (hF.integrable_mul hG) (hF.norm.integrable_mul hG.norm)
    fun x ↦ ?_) hH
  simp only [Pi.mul_apply, Real.norm_eq_abs, ← abs_mul]
  exact le_abs_self _

/-- `E F ≤ (E F²)^{1/2}` for a probability measure (Mathlib-general). -/
theorem integral_le_sqrt [IsProbabilityMeasure μ] {F : α → ℝ} (hF : MemLp F 2 μ) :
    ∫ x, F x ∂μ ≤ √(∫ x, F x ^ 2 ∂μ) := by
  simpa using integral_mul_le_sqrt hF (memLp_const (1 : ℝ))

/-- **Jensen** for the square: `(E F)² ≤ E F²` for a probability measure (Mathlib-general). -/
theorem sq_integral_le_integral_sq [IsProbabilityMeasure μ] {F : α → ℝ} (hF : MemLp F 2 μ) :
    (∫ x, F x ∂μ) ^ 2 ≤ ∫ x, F x ^ 2 ∂μ := by
  have := variance_nonneg F μ
  rw [variance_eq_sub hF] at this
  simp only [Pi.pow_apply] at this
  linarith

/-- **Minkowski** `E (F - G)² ≤ (a + b)²` from `E F² ≤ a²`, `E G² ≤ b²` (Mathlib-general). -/
theorem integral_sub_sq_le {F G : α → ℝ} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hFa : ∫ x, F x ^ 2 ∂μ ≤ a ^ 2)
    (hGb : ∫ x, G x ^ 2 ∂μ ≤ b ^ 2) : ∫ x, (F x - G x) ^ 2 ∂μ ≤ (a + b) ^ 2 := by
  have hcs := integral_mul_le_sqrt hF.neg hG
  simp only [Pi.neg_apply, neg_mul, integral_neg, neg_sq] at hcs
  have hFG : Integrable (fun x ↦ F x * G x) μ := hF.integrable_mul hG
  have e : ∫ x, (F x - G x) ^ 2 ∂μ =
      ∫ x, F x ^ 2 ∂μ + ∫ x, G x ^ 2 ∂μ - 2 * ∫ x, F x * G x ∂μ := by
    have h1 := integral_add (μ := μ) (f := fun x ↦ F x ^ 2) hF.integrable_sq hG.integrable_sq
    have h2 := integral_sub (μ := μ) (f := fun x ↦ F x ^ 2 + G x ^ 2)
      (hF.integrable_sq.add hG.integrable_sq) (hFG.const_mul 2)
    rw [h1, integral_const_mul] at h2
    rw [← h2]
    congr 1; funext x; ring
  have sa : √(∫ x, F x ^ 2 ∂μ) ≤ a := by
    simpa [Real.sqrt_sq ha] using Real.sqrt_le_sqrt hFa
  have sb : √(∫ x, G x ^ 2 ∂μ) ≤ b := by
    simpa [Real.sqrt_sq hb] using Real.sqrt_le_sqrt hGb
  have hp := mul_le_mul sa sb (Real.sqrt_nonneg _) ha
  rw [e]
  nlinarith

/-- **Minkowski** `E (F + G)² ≤ (a + b)²` from `E F² ≤ a²`, `E G² ≤ b²` (Mathlib-general). -/
theorem integral_add_sq_le {F G : α → ℝ} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hFa : ∫ x, F x ^ 2 ∂μ ≤ a ^ 2)
    (hGb : ∫ x, G x ^ 2 ∂μ ≤ b ^ 2) : ∫ x, (F x + G x) ^ 2 ∂μ ≤ (a + b) ^ 2 := by
  have h := integral_sub_sq_le hF hG.neg ha hb hFa (by simpa using hGb)
  simpa [sub_neg_eq_add] using h

end Integrals

end LogConcave

open LogConcave

variable {ι : Type*} [Fintype ι]

/-- A **smooth log-concave law** with curvature in `[κ, Λ]`: `μ` has the density
`e^{-V}/∫ e^{-V}` for an integrable `e^{-V}` and a convex potential `V` with
`κ I ≤ D²V ≤ Λ I`, `0 ≤ κ ≤ Λ`. -/
structure IsSmoothLogConcave (μ : Measure (EuclideanSpace ℝ ι)) (V : EuclideanSpace ℝ ι → ℝ)
    (κ Λ : ℝ) : Prop extends IsConvexPotential V κ Λ where
  /-- `e^{-V}` is integrable. -/
  integrable_exp : Integrable fun x ↦ Real.exp (-V x)
  /-- `μ` has the density `e^{-V}/∫ e^{-V}`. -/
  eq_withDensity : μ = volume.withDensity fun x ↦
    ENNReal.ofReal (Real.exp (-V x) / ∫ y, Real.exp (-V y))

/-- A **smooth strongly log-concave law**: `μ` has the density `e^{-V}/∫ e^{-V}` for a convex
potential `V` with `κ I ≤ D²V ≤ Λ I`, `0 < κ ≤ Λ`. -/
structure IsSmoothStronglyLogConcave (μ : Measure (EuclideanSpace ℝ ι))
    (V : EuclideanSpace ℝ ι → ℝ) (κ Λ : ℝ) : Prop extends IsConvexPotential V κ Λ where
  /-- `κ > 0`. -/
  curv_pos : 0 < κ
  /-- `μ` has the density `e^{-V}/∫ e^{-V}`. -/
  eq_withDensity : μ = volume.withDensity fun x ↦
    ENNReal.ofReal (Real.exp (-V x) / ∫ y, Real.exp (-V y))

/-- `μ` is **isotropic**: `E X = 0` and `E ⟨a, X⟩ ⟨b, X⟩ = ⟨a, b⟩`. -/
structure IsIsotropic (μ : Measure (EuclideanSpace ℝ ι)) : Prop where
  /-- `E X = 0`. -/
  integral_id : ∫ x, x ∂μ = 0
  /-- `E X Xᵀ = I`. -/
  integral_inner_mul_inner : ∀ a b, ∫ x, ⟪a, x⟫ * ⟪b, x⟫ ∂μ = ⟪a, b⟫

variable {μ : Measure (EuclideanSpace ℝ ι)} {V : EuclideanSpace ℝ ι → ℝ} {κ Λ : ℝ}

namespace IsSmoothStronglyLogConcave

/-- `e^{-V}` is integrable. -/
theorem integrable_exp_neg (hμ : IsSmoothStronglyLogConcave μ V κ Λ) :
    Integrable fun x ↦ Real.exp (-V x) := by
  have hκ := hμ.curv_pos
  set c := -V 0 + ‖gradient V 0‖ ^ 2 / κ
  have hlin : ∀ x, κ / 2 * ‖x‖ - (κ / 4 + c) ≤ V x := by
    intro x
    have h := hμ.toIsConvexPotential.exp_neg_le hκ x
    rw [← Real.exp_add, Real.exp_le_exp] at h
    nlinarith [mul_nonneg hκ.le (sq_nonneg (‖x‖ - 1))]
  simpa using integrable_one_add_norm_pow_mul_exp_neg hμ.contDiff.continuous
    (by positivity : 0 < κ / 2) hlin 0

/-- A smooth strongly log-concave law is smooth log-concave. -/
theorem toIsSmoothLogConcave (hμ : IsSmoothStronglyLogConcave μ V κ Λ) :
    IsSmoothLogConcave μ V κ Λ :=
  ⟨hμ.toIsConvexPotential, hμ.integrable_exp_neg, hμ.eq_withDensity⟩

end IsSmoothStronglyLogConcave

/-! ### Isotropic laws -/

namespace IsIsotropic

/-- An isotropic measure has a finite second moment. -/
theorem integrable_norm_sq (hiso : IsIsotropic μ) :
    Integrable (fun x ↦ ‖x‖ ^ 2) μ := by
  classical
  have h : ∀ i, Integrable (fun x : EuclideanSpace ℝ ι ↦ x i ^ 2) μ := fun i ↦ by
    set e : EuclideanSpace ℝ ι := EuclideanSpace.single i 1
    have he : ∫ x, ⟪e, x⟫ * ⟪e, x⟫ ∂μ ≠ 0 := by
      rw [hiso.integral_inner_mul_inner, real_inner_self_eq_norm_sq]
      simp [e]
    refine (Integrable.of_integral_ne_zero he).congr (ae_of_all _ fun x ↦ ?_)
    simp [e, EuclideanSpace.inner_single_left, sq]
  exact (integrable_finsetSum _ fun i _ ↦ h i).congr
    (ae_of_all _ fun x ↦ (EuclideanSpace.real_norm_sq_eq x).symm)

/-- `X` is integrable under an isotropic probability measure. -/
theorem integrable_id (hiso : IsIsotropic μ) [IsProbabilityMeasure μ] :
    Integrable (fun x ↦ x) μ :=
  ((integrable_const 1).add hiso.integrable_norm_sq).mono' continuous_id.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      change ‖x‖ ≤ 1 + ‖x‖ ^ 2
      nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x])

/-- `⟨a, X⟩` is integrable under an isotropic probability measure. -/
theorem integrable_inner (hiso : IsIsotropic μ) [IsProbabilityMeasure μ]
    (a : EuclideanSpace ℝ ι) : Integrable (fun x ↦ ⟪a, x⟫) μ :=
  (hiso.integrable_id.norm.const_mul ‖a‖).mono' (by fun_prop)
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm a x)

/-- `E ⟨a, X⟩ = 0` under an isotropic probability measure. -/
theorem integral_inner_eq_zero (hiso : IsIsotropic μ) [IsProbabilityMeasure μ]
    (a : EuclideanSpace ℝ ι) : ∫ x, ⟪a, x⟫ ∂μ = 0 := by
  rw [_root_.integral_inner hiso.integrable_id, hiso.integral_id, inner_zero_right]

/-- `⟨a, X⟩ ⟨b, X⟩` is integrable under an isotropic measure. -/
theorem integrable_inner_mul_inner (hiso : IsIsotropic μ) (a b : EuclideanSpace ℝ ι) :
    Integrable (fun x ↦ ⟪a, x⟫ * ⟪b, x⟫) μ :=
  (hiso.integrable_norm_sq.const_mul (‖a‖ * ‖b‖)).mono' (by fun_prop) (ae_of_all _ fun x ↦ by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |⟪a, x⟫| * |⟪b, x⟫| ≤ (‖a‖ * ‖x‖) * (‖b‖ * ‖x‖) :=
          mul_le_mul (abs_real_inner_le_norm a x) (abs_real_inner_le_norm b x) (abs_nonneg _)
            (by positivity)
      _ = ‖a‖ * ‖b‖ * ‖x‖ ^ 2 := by ring)

/-- `E ⟨c, X⟩² = ‖c‖²`. -/
theorem integral_inner_sq (hiso : IsIsotropic μ) (c : EuclideanSpace ℝ ι) :
    ∫ x, ⟪c, x⟫ ^ 2 ∂μ = ‖c‖ ^ 2 := by
  simpa [sq, real_inner_self_eq_norm_sq] using hiso.integral_inner_mul_inner c c

/-- `E (∑ⱼ wⱼ Xⱼ)² = ∑ⱼ wⱼ²`. -/
theorem integral_sum_mul_sq (hiso : IsIsotropic μ) (w : ι → ℝ) :
    ∫ x, (∑ j, w j * x j) ^ 2 ∂μ = ∑ j, w j ^ 2 := by
  have h := hiso.integral_inner_mul_inner (WithLp.toLp 2 w) (WithLp.toLp 2 w)
  simp only [inner_eq_sum] at h
  simpa [sq] using h

end IsIsotropic

/-! ### The standard Gaussian -/

/-- `‖G‖ⁿ` is integrable for a standard Gaussian `G` (Mathlib-general). -/
theorem integrable_norm_pow_stdGaussian (n : ℕ) :
    Integrable (fun g : EuclideanSpace ℝ ι ↦ ‖g‖ ^ n) (stdGaussian (EuclideanSpace ℝ ι)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (IsGaussian.memLp_id _ n (by simp)).integrable_norm_pow hn.ne'

/-- `e^{-b ‖x‖² + ⟨a, x⟩}` is integrable for `b > 0` (Mathlib-general). -/
theorem integrable_exp_neg_mul_sq_norm_add_inner (a : EuclideanSpace ℝ ι) {b : ℝ}
    (hb : 0 < b) : Integrable (fun v : EuclideanSpace ℝ ι ↦ Real.exp (-b * ‖v‖ ^ 2 + ⟪a, v⟫)) := by
  have := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := EuclideanSpace ℝ ι)
    (b := (b : ℂ)) (by simpa using hb) 1 a).norm
  refine this.congr (ae_of_all _ fun v ↦ ?_)
  simp only [Complex.norm_exp]
  rw [show -(b : ℂ) * ((‖v‖ : ℝ) : ℂ) ^ 2 + 1 * ((⟪a, v⟫ : ℝ) : ℂ) =
    ((-b * ‖v‖ ^ 2 + ⟪a, v⟫ : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]

private lemma integrable_exp_neg_norm_sq :
    Integrable fun x : EuclideanSpace ℝ ι ↦ Real.exp (-(‖x‖ ^ 2 / 2)) :=
  (integrable_exp_neg_mul_sq_norm_add_inner 0 (by norm_num : (0 : ℝ) < 1 / 2)).congr
    (ae_of_all _ fun x ↦ by simp only [inner_zero_left, add_zero]; ring_nf)

private lemma ofReal_integral_exp_neg_norm_sq :
    ((∫ x : EuclideanSpace ℝ ι, Real.exp (-(‖x‖ ^ 2 / 2)) : ℝ) : ℂ) =
      ((Real.pi : ℂ) / (1 / 2)) ^ ((Module.finrank ℝ (EuclideanSpace ℝ ι) : ℂ) / 2) := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ ι)
    (b := 1 / 2) (by norm_num)
  have h' : (fun x : EuclideanSpace ℝ ι ↦ Real.exp (-(‖x‖ ^ 2 / 2))) =
      fun x ↦ Real.exp (-(1 / 2) * ‖x‖ ^ 2) := by
    funext x
    ring_nf
  rw [h', h, Complex.ofReal_cpow (by positivity)]
  push_cast
  ring_nf

/-- The standard Gaussian has the density `e^{-‖x‖²/2}/∫ e^{-‖y‖²/2}`, in the form of
`IsSmoothLogConcave` for the potential `‖x‖²/2`. -/
private theorem stdGaussian_eq_withDensity_exp :
    stdGaussian (EuclideanSpace ℝ ι) = volume.withDensity fun x ↦
      ENNReal.ofReal (Real.exp (-(‖x‖ ^ 2 / 2)) /
        ∫ y : EuclideanSpace ℝ ι, Real.exp (-(‖y‖ ^ 2 / 2))) := by
  set Z := ∫ y : EuclideanSpace ℝ ι, Real.exp (-(‖y‖ ^ 2 / 2))
  have hZ : 0 < Z := integral_exp_pos integrable_exp_neg_norm_sq
  have hm : Measurable fun x : EuclideanSpace ℝ ι ↦
      ENNReal.ofReal (Real.exp (-(‖x‖ ^ 2 / 2)) / Z) :=
    (Continuous.measurable (by fun_prop)).ennreal_ofReal
  have : IsFiniteMeasure (volume.withDensity fun x : EuclideanSpace ℝ ι ↦
      ENNReal.ofReal (Real.exp (-(‖x‖ ^ 2 / 2)) / Z)) :=
    isFiniteMeasure_withDensity_ofReal (integrable_exp_neg_norm_sq.div_const Z).hasFiniteIntegral
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_stdGaussian, charFun_apply, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hpt : ∀ x : EuclideanSpace ℝ ι,
      (ENNReal.ofReal (Real.exp (-(‖x‖ ^ 2 / 2)) / Z)).toReal • Complex.exp (⟪x, t⟫ * Complex.I) =
        (Z : ℂ)⁻¹ * Complex.exp (-(1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2 + Complex.I * (⟪t, x⟫ : ℂ)) := by
    intro x
    rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul, real_inner_comm t x,
      show -(1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2 + Complex.I * (⟪t, x⟫ : ℂ) =
        ((-(‖x‖ ^ 2 / 2) : ℝ) : ℂ) + (⟪t, x⟫ : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add]
    push_cast
    ring
  simp_rw [hpt]
  rw [integral_const_mul, GaussianFourier.integral_cexp_neg_mul_sq_norm_add (by norm_num),
    ← ofReal_integral_exp_neg_norm_sq, ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hZ.ne'), one_mul, Complex.I_sq]
  congr 1
  ring

/-- The normalization `(∫ e^{-‖y‖²/2} dy)⁻¹` of the standard Gaussian density on `ℝ^ι`. -/
noncomputable def stdGaussianConst (ι : Type*) [Fintype ι] : ℝ :=
  (∫ y : EuclideanSpace ℝ ι, Real.exp (-(1 / 2) * ‖y‖ ^ 2))⁻¹

/-- `(∫ e^{-‖y‖²/2} dy)⁻¹ > 0`. -/
theorem stdGaussianConst_pos : 0 < stdGaussianConst ι := by
  have h := integrable_exp_neg_mul_sq_norm_add_inner (0 : EuclideanSpace ℝ ι)
    (by norm_num : (0 : ℝ) < 1 / 2)
  simp only [inner_zero_left, add_zero] at h
  exact inv_pos.2 (integral_exp_pos h)

/-- The standard Gaussian density `φ(x) = c e^{-‖x‖²/2}` on `ℝ^ι`, `c = stdGaussianConst ι`. -/
noncomputable def stdGaussianDensity (x : EuclideanSpace ℝ ι) : ℝ :=
  stdGaussianConst ι * Real.exp (-(1 / 2) * ‖x‖ ^ 2)

/-- `φ > 0`. -/
theorem stdGaussianDensity_pos (x : EuclideanSpace ℝ ι) : 0 < stdGaussianDensity x :=
  mul_pos stdGaussianConst_pos (Real.exp_pos _)

/-- `φ` is continuous. -/
theorem continuous_stdGaussianDensity : Continuous (stdGaussianDensity (ι := ι)) := by
  unfold stdGaussianDensity; fun_prop

/-- The standard Gaussian has the density `φ(x) = c e^{-‖x‖²/2}` (`stdGaussianDensity`). -/
theorem stdGaussian_eq_withDensity :
    stdGaussian (EuclideanSpace ℝ ι) =
      volume.withDensity fun x ↦ ENNReal.ofReal (stdGaussianDensity x) := by
  have e : ∀ x : EuclideanSpace ℝ ι, Real.exp (-(‖x‖ ^ 2 / 2)) =
      Real.exp (-(1 / 2) * ‖x‖ ^ 2) := fun x ↦ by ring_nf
  rw [stdGaussian_eq_withDensity_exp]
  simp_rw [e, stdGaussianDensity, stdGaussianConst, div_eq_inv_mul]

private lemma gradient_norm_sq_div_two :
    gradient (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 2 / 2) = id := by
  funext x
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.2 ?_)
  convert (hasStrictFDerivAt_norm_sq x).hasFDerivAt.mul_const (1 / 2 : ℝ) using 1
  · funext y
    ring
  · ext v
    simp

/-- The standard Gaussian is strongly log-concave with potential `‖x‖²/2` and curvature one. -/
theorem isSmoothStronglyLogConcave_stdGaussian :
    IsSmoothStronglyLogConcave (stdGaussian (EuclideanSpace ℝ ι)) (fun x ↦ ‖x‖ ^ 2 / 2) 1 1 := by
  have hH : ∀ x v : EuclideanSpace ℝ ι,
      fderiv ℝ (gradient fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 2 / 2) x v = v := fun x v ↦ by
    rw [gradient_norm_sq_div_two, fderiv_id]
    rfl
  exact { contDiff := (contDiff_norm_sq ℝ).div_const 2
          curv_nonneg := zero_le_one
          curv_le := le_rfl
          hessian_lower := fun x v ↦ by rw [hH, real_inner_self_eq_norm_sq, one_mul]
          hessian_upper := fun x v ↦ by rw [hH, real_inner_self_eq_norm_sq, one_mul]
          curv_pos := one_pos
          eq_withDensity := stdGaussian_eq_withDensity_exp }

/-- The standard Gaussian is isotropic. -/
theorem isIsotropic_stdGaussian : IsIsotropic (stdGaussian (EuclideanSpace ℝ ι)) := by
  refine ⟨integral_id_stdGaussian, fun a b ↦ ?_⟩
  have h := covarianceBilin_apply (μ := stdGaussian (EuclideanSpace ℝ ι))
    IsGaussian.memLp_two_id a b
  rw [covarianceBilin_stdGaussian] at h
  simp only [id_eq, integral_id_stdGaussian, sub_zero] at h
  exact h.symm

namespace IsSmoothLogConcave

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma integral_exp_neg_pos (hμ : IsSmoothLogConcave μ V κ Λ) :
    0 < ∫ y, Real.exp (-V y) :=
  integral_exp_pos hμ.integrable_exp

private lemma measurable_density (hμ : IsSmoothLogConcave μ V κ Λ) :
    Measurable fun x ↦ ENNReal.ofReal (Real.exp (-V x) / ∫ y, Real.exp (-V y)) := by
  have hVc : Continuous V := hμ.contDiff.continuous
  exact (by fun_prop : Continuous fun x ↦
    Real.exp (-V x) / ∫ y, Real.exp (-V y)).measurable.ennreal_ofReal

private lemma toReal_density (hμ : IsSmoothLogConcave μ V κ Λ) (x : EuclideanSpace ℝ ι) :
    (ENNReal.ofReal (Real.exp (-V x) / ∫ y, Real.exp (-V y))).toReal =
      (∫ y, Real.exp (-V y))⁻¹ * Real.exp (-V x) := by
  rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hμ.integral_exp_neg_pos.le),
    div_eq_inv_mul]

/-- `∫ h dμ = (∫ e^{-V})⁻¹ ∫ e^{-V} h`. -/
private lemma integral_eq (hμ : IsSmoothLogConcave μ V κ Λ) (h : EuclideanSpace ℝ ι → F) :
    ∫ x, h x ∂μ = (∫ y, Real.exp (-V y))⁻¹ • ∫ x, Real.exp (-V x) • h x := by
  rw [hμ.eq_withDensity, integral_withDensity_eq_integral_toReal_smul hμ.measurable_density
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [hμ.toReal_density, mul_smul]
  exact integral_smul (∫ y, Real.exp (-V y))⁻¹ _

private lemma integrable_of_exp_smul (hμ : IsSmoothLogConcave μ V κ Λ)
    {h : EuclideanSpace ℝ ι → F} (hh : Integrable fun x ↦ Real.exp (-V x) • h x) :
    Integrable h μ := by
  rw [hμ.eq_withDensity, integrable_withDensity_iff_integrable_smul' hμ.measurable_density
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [hμ.toReal_density, mul_smul]
  exact hh.smul (∫ y, Real.exp (-V y))⁻¹

/-- A smooth log-concave law is a probability measure. -/
theorem isProbabilityMeasure (hμ : IsSmoothLogConcave μ V κ Λ) : IsProbabilityMeasure μ := by
  constructor
  rw [hμ.eq_withDensity, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hμ.integrable_exp.div_const _)
      (ae_of_all _ fun x ↦ div_nonneg (Real.exp_pos _).le hμ.integral_exp_neg_pos.le),
    integral_div, div_self hμ.integral_exp_neg_pos.ne', ENNReal.ofReal_one]

/-- Continuous functions of polynomial growth are integrable. -/
theorem integrable_of_hasPolyGrowth (hμ : IsSmoothLogConcave μ V κ Λ)
    {f : EuclideanSpace ℝ ι → F} (hf : HasPolyGrowth 0 f) : Integrable f μ := by
  refine hμ.integrable_of_exp_smul ?_
  simpa using hμ.toIsConvexPotential.integrable_mul_exp_smul hμ.integrable_exp
    (s := fun _ ↦ (1 : ℝ)) continuous_const ⟨1, 0, fun x ↦ by simp⟩ hf.continuous hf.polyBound

/-- All polynomial moments are finite. -/
theorem integrable_norm_pow (hμ : IsSmoothLogConcave μ V κ Λ) (n : ℕ) :
    Integrable (fun x ↦ ‖x‖ ^ n) μ := by
  refine hμ.integrable_of_hasPolyGrowth ⟨?_, 1, n, fun j hj x ↦ ?_⟩
  · rw [Nat.cast_zero, contDiff_zero]
    fun_prop
  · obtain rfl : j = 0 := by omega
    rw [norm_iteratedFDeriv_zero, one_mul, norm_pow, norm_norm]
    gcongr
    linarith [norm_nonneg x]

/-- Continuous functions of polynomial growth are square integrable. -/
theorem memLp_two_of_hasPolyGrowth (hμ : IsSmoothLogConcave μ V κ Λ)
    {f : EuclideanSpace ℝ ι → F} (hf : HasPolyGrowth 0 f) : MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq_norm hf.continuous.aestronglyMeasurable).2
    (hμ.integrable_of_hasPolyGrowth (hf.norm_pow 2))

/-! ### Integration by parts -/

private lemma fderiv_gradient_eq_sum (g : EuclideanSpace ℝ ι → F) (x : EuclideanSpace ℝ ι) :
    fderiv ℝ g x (gradient V x) = ∑ i, fderiv ℝ V x (EuclideanSpace.basisFun ι ℝ i) •
      fderiv ℝ g x (EuclideanSpace.basisFun ι ℝ i) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr' (gradient V x)]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm, inner_gradient_left]

private lemma inner_gradient_eq_sum (f g : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    ⟪gradient f x, gradient g x⟫ = ∑ i, fderiv ℝ f x (EuclideanSpace.basisFun ι ℝ i) *
      fderiv ℝ g x (EuclideanSpace.basisFun ι ℝ i) := by
  rw [← (EuclideanSpace.basisFun ι ℝ).sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_gradient_left, real_inner_comm, inner_gradient_left]

end IsSmoothLogConcave

namespace LogConcave.IsConvexPotential

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Integration by parts along `v`: `∫ (f ∂ᵥV ∂ᵥg - f ∂ᵥ²g) e^{-V} = ∫ ∂ᵥf ∂ᵥg e^{-V}`. -/
private lemma integral_dir (hV : IsConvexPotential V κ Λ)
    (hint : Integrable fun x ↦ Real.exp (-V x)) {f : EuclideanSpace ℝ ι → ℝ}
    {g : EuclideanSpace ℝ ι → F} (hf : HasPolyGrowth 1 f) (hg : HasPolyGrowth 2 g)
    (v : EuclideanSpace ℝ ι) :
    Integrable (fun x ↦ (f x * fderiv ℝ V x v * Real.exp (-V x)) • fderiv ℝ g x v -
      (f x * Real.exp (-V x)) • fderiv ℝ (fderiv ℝ g) x v v) ∧
    Integrable (fun x ↦ (fderiv ℝ f x v * Real.exp (-V x)) • fderiv ℝ g x v) ∧
    ∫ x, ((f x * fderiv ℝ V x v * Real.exp (-V x)) • fderiv ℝ g x v -
      (f x * Real.exp (-V x)) • fderiv ℝ (fderiv ℝ g) x v v) =
    ∫ x, (fderiv ℝ f x v * Real.exp (-V x)) • fderiv ℝ g x v := by
  have hDV : Continuous fun x ↦ fderiv ℝ V x v :=
    (hV.contDiff.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hDf : Continuous fun x ↦ fderiv ℝ f x v :=
    (hf.continuous_fderiv le_rfl).clm_apply continuous_const
  have hDg : Continuous fun x ↦ fderiv ℝ g x v :=
    (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hD2g : Continuous fun x ↦ fderiv ℝ (fderiv ℝ g) x v v :=
    (((hg.contDiff_fderiv le_rfl).continuous_fderiv (by norm_num)).clm_apply
      continuous_const).clm_apply continuous_const
  have bDg := (hg.polyBound_fderiv (by norm_num)).apply v
  have I1 := hV.integrable_mul_exp_smul hint (s := fun x ↦ f x * fderiv ℝ V x v)
    (hf.continuous.mul hDV)
    (hf.polyBound.mul (hV.polyBound_fderiv.apply v)) hDg bDg
  have I2 := hV.integrable_mul_exp_smul hint hf.continuous hf.polyBound hD2g
    (((hg.polyBound_fderiv_fderiv le_rfl).apply v).apply v)
  have I3 := hV.integrable_mul_exp_smul hint hDf ((hf.polyBound_fderiv le_rfl).apply v) hDg bDg
  have I4 := hV.integrable_mul_exp_smul hint hf.continuous hf.polyBound hDg bDg
  have dF (x : EuclideanSpace ℝ ι) : fderiv ℝ (fun y ↦ f y * Real.exp (-V y)) x v =
      fderiv ℝ f x v * Real.exp (-V x) - f x * fderiv ℝ V x v * Real.exp (-V x) := by
    rw [((hf.differentiable le_rfl x).hasFDerivAt.fun_mul
      (hV.differentiable x).hasFDerivAt.fun_neg.exp).fderiv]
    simp
    ring
  have dG (x : EuclideanSpace ℝ ι) :
      fderiv ℝ (fun y ↦ fderiv ℝ g y v) x v = fderiv ℝ (fderiv ℝ g) x v v := by
    rw [fderiv_clm_apply ((hg.contDiff_fderiv le_rfl).differentiable (by norm_num) x)
      (differentiableAt_const v)]
    simp
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume)
    (f := fun y ↦ f y * Real.exp (-V y)) (g := fun y ↦ fderiv ℝ g y v) (v := v)
    (by simp_rw [dF, sub_smul]; exact I3.sub I1) (by simp_rw [dG]; exact I2) I4
    (fun x _ ↦ (hf.differentiable le_rfl x).mul (hV.differentiable x).neg.exp)
    fun x _ ↦ ((hg.contDiff_fderiv le_rfl).differentiable (by norm_num) x).clm_apply
      (differentiableAt_const v)
  simp_rw [dF, dG, sub_smul] at h
  rw [integral_sub I3 I1] at h
  refine ⟨I1.sub I2, I3, ?_⟩
  rw [integral_sub I1 I2, h]
  abel

/-- `∫ e^{-V} f (-𝓛_V g) = ∫ e^{-V} ∑ᵢ ∂ᵢf ∂ᵢg` (Lebesgue measure). -/
private lemma integral_exp_smul_neg_generator (hV : IsConvexPotential V κ Λ)
    (hint : Integrable fun x ↦ Real.exp (-V x)) {f : EuclideanSpace ℝ ι → ℝ}
    {g : EuclideanSpace ℝ ι → F} (hf : HasPolyGrowth 1 f) (hg : HasPolyGrowth 2 g) :
    ∫ x, Real.exp (-V x) • (f x • -generator (gradient V) g x) =
      ∫ x, Real.exp (-V x) • ∑ i, fderiv ℝ f x (EuclideanSpace.basisFun ι ℝ i) •
        fderiv ℝ g x (EuclideanSpace.basisFun ι ℝ i) := by
  set b := EuclideanSpace.basisFun ι ℝ
  have hl (x : EuclideanSpace ℝ ι) : Real.exp (-V x) • (f x • -generator (gradient V) g x) =
      ∑ i, ((f x * fderiv ℝ V x (b i) * Real.exp (-V x)) • fderiv ℝ g x (b i) -
        (f x * Real.exp (-V x)) • fderiv ℝ (fderiv ℝ g) x (b i) (b i)) := by
    rw [generator, laplacian_eq_sum_fderiv_fderiv b, IsSmoothLogConcave.fderiv_gradient_eq_sum,
      neg_sub, ← Finset.sum_sub_distrib, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    module
  have hr (x : EuclideanSpace ℝ ι) :
      Real.exp (-V x) • ∑ i, fderiv ℝ f x (b i) • fderiv ℝ g x (b i) =
        ∑ i, (fderiv ℝ f x (b i) * Real.exp (-V x)) • fderiv ℝ g x (b i) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    module
  simp_rw [hl, hr]
  rw [integral_finsetSum _ fun i _ ↦ (hV.integral_dir hint hf hg (b i)).1,
    integral_finsetSum _ fun i _ ↦ (hV.integral_dir hint hf hg (b i)).2.1]
  exact Finset.sum_congr rfl fun i _ ↦ (hV.integral_dir hint hf hg (b i)).2.2

end LogConcave.IsConvexPotential

namespace IsSmoothLogConcave

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Integration by parts**: `∫ f (-𝓛_V g) dμ = ∫ ⟨∇f, ∇g⟩ dμ` for `f` of polynomial growth
through order one and `g` through order two. -/
theorem integral_mul_neg_generator (hμ : IsSmoothLogConcave μ V κ Λ)
    {f g : EuclideanSpace ℝ ι → ℝ} (hf : HasPolyGrowth 1 f) (hg : HasPolyGrowth 2 g) :
    ∫ x, f x * -generator (gradient V) g x ∂μ = ∫ x, ⟪gradient f x, gradient g x⟫ ∂μ := by
  rw [hμ.integral_eq, hμ.integral_eq]
  congr 1
  simp_rw [inner_gradient_eq_sum]
  exact hμ.toIsConvexPotential.integral_exp_smul_neg_generator hμ.integrable_exp hf hg

/-- `∫ 𝓛_V g dμ = 0` for `g` of polynomial growth through order two. -/
theorem integral_generator_eq_zero (hμ : IsSmoothLogConcave μ V κ Λ)
    {g : EuclideanSpace ℝ ι → F} (hg : HasPolyGrowth 2 g) :
    ∫ x, generator (gradient V) g x ∂μ = 0 := by
  have h := hμ.toIsConvexPotential.integral_exp_smul_neg_generator hμ.integrable_exp
    (hasPolyGrowth_const (1 : ℝ)) hg
  simp only [one_smul, fderiv_fun_const, smul_neg, integral_neg, zero_apply,
    zero_smul, Finset.sum_const_zero, smul_zero, integral_zero, neg_eq_zero] at h
  rw [hμ.integral_eq, h, smul_zero]

end IsSmoothLogConcave

end ProbabilityTheory
