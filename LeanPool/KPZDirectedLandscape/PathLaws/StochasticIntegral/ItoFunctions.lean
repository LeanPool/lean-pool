/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.ItoDefinitions
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Const

/-! # Differential algebra for the Itô product rules

Products and linear combinations of real and complex C¹,² functions
on a finite time horizon, as used in [BI-3.4a].
-/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

/-- The second spatial derivative of a product is the sum of the two
weighted Hessians and the two gradient tensors; [BI-3.4a]. -/
theorem hessian_mul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : E) :
    fderiv ℝ (fderiv ℝ (fun y => f y * g y)) x =
      (f x • fderiv ℝ (fderiv ℝ g) x + (fderiv ℝ f x).smulRight (fderiv ℝ g x)) +
      (g x • fderiv ℝ (fderiv ℝ f) x + (fderiv ℝ g x).smulRight (fderiv ℝ f x)) := by
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hgd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hff : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hgg : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have he : fderiv ℝ (fun y => f y * g y) =
      fun y => f y • fderiv ℝ g y + g y • fderiv ℝ f y :=
    funext (fun y => fderiv_fun_mul (hfd y) (hgd y))
  rw [he]
  exact (((hfd x).hasFDerivAt.smul (hgg x).hasFDerivAt).add
    ((hgd x).hasFDerivAt.smul (hff x).hasFDerivAt)).fderiv

/-- Multiplication preserves the closed-horizon C12 regularity used in
the source's reduction of the product rule to the real formula; [BI-3.4a]. -/
noncomputable def C12Function.mul
    {ι : Type*} [Fintype ι] {T : ℝ≥0} (F G : C12Function ι T) : C12Function ι T where
  toFun := fun t x => F.toFun t x * G.toFun t x
  timeDeriv := fun t x => F.timeDeriv t x * G.toFun t x + F.toFun t x * G.timeDeriv t x
  spatialC2 := by
    constructor
    · exact fun u => (F.spatialC2.1 u).mul (G.spatialC2.1 u)
    · have he (z : Set.Iic T × EuclideanSpace ℝ ι) :=
        hessian_mul (F.spatialC2.1 z.1) (G.spatialC2.1 z.1) z.2
      simp_rw [he]
      have hfg : Continuous (fun z : Set.Iic T × EuclideanSpace ℝ ι =>
          (fderiv ℝ (F.toFun (z.1.val : ℝ)) z.2).smulRight
            (fderiv ℝ (G.toFun (z.1.val : ℝ)) z.2)) :=
        (isBoundedBilinearMap_smulRight (𝕜 := ℝ)).continuous.comp
          (F.continuous_gradient.prodMk G.continuous_gradient)
      have hgf : Continuous (fun z : Set.Iic T × EuclideanSpace ℝ ι =>
          (fderiv ℝ (G.toFun (z.1.val : ℝ)) z.2).smulRight
            (fderiv ℝ (F.toFun (z.1.val : ℝ)) z.2)) :=
        (isBoundedBilinearMap_smulRight (𝕜 := ℝ)).continuous.comp
          (G.continuous_gradient.prodMk F.continuous_gradient)
      exact ((F.continuous.smul G.spatialC2.2).add hfg).add
        ((G.continuous.smul F.spatialC2.2).add hgf)
  continuous := F.continuous.mul G.continuous
  continuous_gradient := by
    have he (z : Set.Iic T × EuclideanSpace ℝ ι) :=
      fderiv_fun_mul ((F.spatialC2.1 z.1).differentiable (by norm_num) z.2)
        ((G.spatialC2.1 z.1).differentiable (by norm_num) z.2)
    simp_rw [he]
    exact (F.continuous.smul G.continuous_gradient).add
      (G.continuous.smul F.continuous_gradient)
  continuous_timeDeriv := (F.continuous_timeDeriv.mul G.continuous).add
    (F.continuous.mul G.continuous_timeDeriv)
  hasDerivWithinAt := fun u x => (F.hasDerivWithinAt u x).mul (G.hasDerivWithinAt u x)

/-- The spatial derivative of the product is the approved product
differential; [BI-3.4a]. -/
theorem C12Function.mul_gradient
    {ι : Type*} [Fintype ι] {T : ℝ≥0} (F G : C12Function ι T)
    (u : Set.Iic T) (x : EuclideanSpace ℝ ι) :
    (F.mul G).gradient u x = F.productGradient G u x := by
  exact fderiv_fun_mul ((F.spatialC2.1 u).differentiable (by norm_num) x)
    ((G.spatialC2.1 u).differentiable (by norm_num) x)

/-- For a symmetric covariance, the two gradient tensors of a product
have equal contractions. This is the covariance term in [BI-3.4a]. -/
theorem sum_symmetric_gradient_tensor
    {ι : Type*} [Fintype ι] (a : Matrix ι ι ℝ)
    (ha : ∀ i j, a i j = a j i) (f g : ι → ℝ) :
    (∑ i, ∑ j, a i j * g i * f j) = ∑ i, ∑ j, a i j * f i * g j := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [ha j i]
  ring

/-- The generator of a product is the approved product generator,
including its full covariance contraction; [BI-3.4a]. -/
theorem C12Function.mul_generator
    {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℝ≥0} (F G : C12Function ι T)
    (a : Matrix ι ι ℝ) (ha : ∀ i j, a i j = a j i)
    (u : Set.Iic T) (x : EuclideanSpace ℝ ι) :
    (F.mul G).generator a u x = F.productGenerator G a u x := by
  let f := fun i => F.gradient u x (EuclideanSpace.single i 1)
  let g := fun i => G.gradient u x (EuclideanSpace.single i 1)
  let HF := spatialHessian ⟨fun v : Set.Iic T => F.toFun (v.val : ℝ), F.spatialC2⟩ u x
  let HG := spatialHessian ⟨fun v : Set.Iic T => G.toFun (v.val : ℝ), G.spatialC2⟩ u x
  have hc : (∑ i, ∑ j, a i j * spatialHessian
      ⟨fun v : Set.Iic T => (F.mul G).toFun (v.val : ℝ), (F.mul G).spatialC2⟩ u x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
      F.toFun (u.val : ℝ) x * (∑ i, ∑ j, a i j * HG (EuclideanSpace.single i 1)
          (EuclideanSpace.single
        j 1)) +
      (∑ i, ∑ j, a i j * f i * g j) +
      G.toFun (u.val : ℝ) x * (∑ i, ∑ j, a i j * HF (EuclideanSpace.single i 1)
          (EuclideanSpace.single
        j 1)) +
      (∑ i, ∑ j, a i j * g i * f j) := by
    dsimp only [spatialHessian, C12Function.mul]
    rw [hessian_mul (F.spatialC2.1 u) (G.spatialC2.1 u) x]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [f, g, HF, HG, C12Function.gradient, spatialHessian]
    ring
  rw [sum_symmetric_gradient_tensor a ha f g] at hc
  dsimp only [C12Function.generator, C12Function.productGenerator]
  rw [hc]
  change F.timeDeriv (u.val : ℝ) x * G.toFun (u.val : ℝ) x +
    F.toFun (u.val : ℝ) x * G.timeDeriv (u.val : ℝ) x + _ = _
  change _ = F.toFun (u.val : ℝ) x *
    (G.timeDeriv (u.val : ℝ) x + (1 / 2 : ℝ) * ∑ i, ∑ j, a i j * HG (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)) +
    G.toFun (u.val : ℝ) x *
    (F.timeDeriv (u.val : ℝ) x + (1 / 2 : ℝ) * ∑ i, ∑ j, a i j * HF (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)) +
    ∑ i, ∑ j, a i j * f i * g j
  ring

/-- A twice continuously differentiable function of the state alone is
a closed-horizon C12 function with zero time derivative; [BI-3.4a]. -/
def C12Function.ofSpatial
    {ι : Type*} [Fintype ι] (T : ℝ≥0) (f : EuclideanSpace ℝ ι → ℝ)
    (hf : ContDiff ℝ 2 f) : C12Function ι T where
  toFun := fun _ => f
  timeDeriv := fun _ _ => 0
  spatialC2 := ⟨fun _ => hf,
    ((hf.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous.comp
      continuous_snd⟩
  continuous := hf.continuous.comp continuous_snd
  continuous_gradient := (hf.fderiv_right (m := 0) (by norm_num)).continuous.comp continuous_snd
  continuous_timeDeriv := continuous_const
  hasDerivWithinAt := fun u x => (hasDerivAt_const (u.val : ℝ) (f x)).hasDerivWithinAt

/-- The first spatial derivative preserves constant real linear
combinations; [BI-3.4a]. -/
theorem fderiv_linear
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} (x : E) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (c d : ℝ) : fderiv ℝ (fun y => c • f y + d • g y) x =
      c • fderiv ℝ f x + d • fderiv ℝ g x :=
  ((hf.hasFDerivAt.const_smul c).add (hg.hasFDerivAt.const_smul d)).fderiv

/-- The Hessian preserves constant real linear combinations; [BI-3.4a]. -/
theorem hessian_linear
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (c d : ℝ) (x : E) :
    fderiv ℝ (fderiv ℝ (fun y => c • f y + d • g y)) x =
      c • fderiv ℝ (fderiv ℝ f) x + d • fderiv ℝ (fderiv ℝ g) x := by
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hgd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hff : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hgg : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have he : fderiv ℝ (fun y => c • f y + d • g y) =
      fun y => c • fderiv ℝ f y + d • fderiv ℝ g y := funext (fun y =>
        (((hfd y).hasFDerivAt.const_smul c).add ((hgd y).hasFDerivAt.const_smul d)).fderiv)
  rw [he]
  exact (((hff x).hasFDerivAt.const_smul c).add ((hgg x).hasFDerivAt.const_smul d)).fderiv

/-- Constant real linear combinations preserve closed-horizon C12
regularity; used for the real and imaginary products in [BI-3.4a]. -/
noncomputable def C12Function.linear
    {ι : Type*} [Fintype ι] {T : ℝ≥0} (F G : C12Function ι T) (c d : ℝ) : C12Function ι T where
  toFun := fun t => c • F.toFun t + d • G.toFun t
  timeDeriv := fun t => c • F.timeDeriv t + d • G.timeDeriv t
  spatialC2 := by
    refine ⟨fun u => ((F.spatialC2.1 u).const_smul c).add
      ((G.spatialC2.1 u).const_smul d), ?_⟩
    change Continuous (fun z : Set.Iic T × EuclideanSpace ℝ ι =>
      fderiv ℝ (fderiv ℝ (fun y => c • F.toFun (z.1.val : ℝ) y + d • G.toFun (z.1.val : ℝ) y)) z.2)
    simp_rw [hessian_linear (F.spatialC2.1 _) (G.spatialC2.1 _)]
    exact (F.spatialC2.2.const_smul c).add (G.spatialC2.2.const_smul d)
  continuous := (F.continuous.const_smul c).add (G.continuous.const_smul d)
  continuous_gradient := by
    change Continuous (fun z : Set.Iic T × EuclideanSpace ℝ ι =>
      fderiv ℝ (fun y => c • F.toFun (z.1.val : ℝ) y + d • G.toFun (z.1.val : ℝ) y) z.2)
    simp_rw [fderiv_linear _ ((F.spatialC2.1 _).differentiable (by norm_num) _)
      ((G.spatialC2.1 _).differentiable (by norm_num) _) c d]
    exact (F.continuous_gradient.const_smul c).add (G.continuous_gradient.const_smul d)
  continuous_timeDeriv := (F.continuous_timeDeriv.const_smul c).add
    (G.continuous_timeDeriv.const_smul d)
  hasDerivWithinAt := fun u x => ((F.hasDerivWithinAt u x).const_smul c).add
    ((G.hasDerivWithinAt u x).const_smul d)

/-- The spatial derivative preserves constant real linear combinations;
[BI-3.4a]. -/
theorem C12Function.linear_gradient
    {ι : Type*} [Fintype ι] {T : ℝ≥0} (F G : C12Function ι T) (c d : ℝ)
    (u : Set.Iic T) (x : EuclideanSpace ℝ ι) :
    (F.linear G c d).gradient u x = c • F.gradient u x + d • G.gradient u x := by
  change fderiv ℝ (fun y => c • F.toFun (u.val : ℝ) y + d • G.toFun (u.val : ℝ) y) x = _
  exact fderiv_linear x ((F.spatialC2.1 u).differentiable (by norm_num) x)
    ((G.spatialC2.1 u).differentiable (by norm_num) x) c d

/-- The generator preserves constant real linear combinations; [BI-3.4a]. -/
theorem C12Function.linear_generator
    {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℝ≥0} (F G : C12Function ι T) (c d : ℝ)
    (a : Matrix ι ι ℝ) (u : Set.Iic T) (x : EuclideanSpace ℝ ι) :
    (F.linear G c d).generator a u x = c * F.generator a u x + d * G.generator a u x := by
  dsimp only [C12Function.generator, spatialHessian, C12Function.linear]
  have hh := hessian_linear (F.spatialC2.1 u) (G.spatialC2.1 u) c d x
  change fderiv ℝ (fderiv ℝ (c • F.toFun (u.val : ℝ) + d • G.toFun (u.val : ℝ))) x = _ at hh
  rw [hh]
  simp only [add_apply, smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have he (i j) (v w : ℝ) : a i j * (c * v + d * w) = c * (a i j * v) + d * (a i j * w) := by ring
  simp_rw [he]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Complex multiplication of two C12 functions, defined by its usual
real and imaginary products; [BI-3.4a]. -/
noncomputable def ComplexC12Function.mul
    {ι : Type*} [Fintype ι] {T : ℝ≥0} (F G : ComplexC12Function ι T) : ComplexC12Function ι T where
  re := (F.re.mul G.re).linear (F.im.mul G.im) 1 (-1)
  im := (F.re.mul G.im).linear (F.im.mul G.re) 1 1

/-- Evaluation of the constructed product is ordinary complex
multiplication without conjugation; [BI-3.4a]. -/
theorem ComplexC12Function.mul_eval
    {ι : Type*} [Fintype ι] {T : ℝ≥0} (F G : ComplexC12Function ι T)
    (u : Set.Iic T) (x : EuclideanSpace ℝ ι) :
    (F.mul G).eval u x = F.eval u x * G.eval u x := by
  dsimp only [ComplexC12Function.mul, ComplexC12Function.eval, C12Function.linear, C12Function.mul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, neg_one_mul]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- The spatial differential of a complex product is the approved
complex product differential; [BI-3.4a]. -/
theorem ComplexC12Function.mul_gradient
    {ι : Type*} [Fintype ι] {T : ℝ≥0} (F G : ComplexC12Function ι T)
    (u : Set.Iic T) (x : EuclideanSpace ℝ ι) :
    (F.mul G).gradient u x = F.productGradient G u x := by
  dsimp only [ComplexC12Function.gradient, ComplexC12Function.mul,
    ComplexC12Function.productGradient]
  rw [C12Function.linear_gradient, C12Function.linear_gradient,
    C12Function.mul_gradient, C12Function.mul_gradient,
    C12Function.mul_gradient, C12Function.mul_gradient]
  ext v
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
    Complex.ofRealCLM_apply, C12Function.productGradient, ComplexC12Function.eval, smul_eq_mul]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- The complex generator of a product is the approved bilinear
product generator, obtained from the four real products and covariance
symmetry, without conjugation; [BI-3.4a]. -/
theorem ComplexC12Function.mul_generator
    {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℝ≥0} (F G : ComplexC12Function ι T)
    (a : Matrix ι ι ℝ) (ha : ∀ i j, a i j = a j i)
    (u : Set.Iic T) (x : EuclideanSpace ℝ ι) :
    (F.mul G).generator a u x = F.productGenerator G a u x := by
  let S := fun P Q : C12Function ι T => ∑ i, ∑ j,
    a i j * P.gradient u x (EuclideanSpace.single i 1) * Q.gradient u x (EuclideanSpace.single j 1)
  have hquad : (∑ i, ∑ j, (a i j : ℂ) * F.gradient u x (EuclideanSpace.single i 1) *
      G.gradient u x (EuclideanSpace.single j 1)) =
      (S F.re G.re : ℂ) - (S F.im G.im : ℂ) +
        Complex.I * ((S F.re G.im : ℂ) + (S F.im G.re : ℂ)) := by
    have he i j : (a i j : ℂ) * F.gradient u x (EuclideanSpace.single i 1) *
        G.gradient u x (EuclideanSpace.single j 1) =
        ((a i j * F.re.gradient u x (EuclideanSpace.single i 1) *
          G.re.gradient u x (EuclideanSpace.single j 1) : ℝ) : ℂ) -
        ((a i j * F.im.gradient u x (EuclideanSpace.single i 1) *
          G.im.gradient u x (EuclideanSpace.single j 1) : ℝ) : ℂ) +
        Complex.I * (((a i j * F.re.gradient u x (EuclideanSpace.single i 1) *
          G.im.gradient u x (EuclideanSpace.single j 1) : ℝ) : ℂ) +
          ((a i j * F.im.gradient u x (EuclideanSpace.single i 1) *
            G.re.gradient u x (EuclideanSpace.single j 1) : ℝ) : ℂ)) := by
      dsimp only [ComplexC12Function.gradient]
      simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
        Complex.ofRealCLM_apply, smul_eq_mul]
      push_cast
      ring_nf
      simp only [Complex.I_sq]
      ring
    simp_rw [he]
    dsimp only [S]
    push_cast
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  dsimp only [ComplexC12Function.productGenerator]
  rw [hquad]
  dsimp only [ComplexC12Function.mul, ComplexC12Function.generator]
  rw [C12Function.linear_generator, C12Function.linear_generator]
  simp only [one_mul, neg_one_mul]
  rw [C12Function.mul_generator _ _ a ha, C12Function.mul_generator _ _ a ha,
    C12Function.mul_generator _ _ a ha, C12Function.mul_generator _ _ a ha]
  dsimp only [C12Function.productGenerator, ComplexC12Function.eval, S]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- The real part of a complex spatial differential is the spatial
differential of its real C12 component; [BI-3.4a]. -/
theorem ComplexC12Function.gradient_re
    {ι : Type*} [Fintype ι] {T : ℝ≥0} (F : ComplexC12Function ι T)
    (u : Set.Iic T) (x v : EuclideanSpace ℝ ι) :
    (F.gradient u x v).re = F.re.gradient u x v := by
  change (((F.re.gradient u x v : ℝ) : ℂ) +
    Complex.I * ((F.im.gradient u x v : ℝ) : ℂ)).re = _
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero]

/-- The imaginary part of a complex spatial differential is the spatial
differential of its imaginary C12 component; [BI-3.4a]. -/
theorem ComplexC12Function.gradient_im
    {ι : Type*} [Fintype ι] {T : ℝ≥0} (F : ComplexC12Function ι T)
    (u : Set.Iic T) (x v : EuclideanSpace ℝ ι) :
    (F.gradient u x v).im = F.im.gradient u x v := by
  change (((F.re.gradient u x v : ℝ) : ℂ) +
    Complex.I * ((F.im.gradient u x v : ℝ) : ℂ)).im = _
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]

end PathLaws

end
