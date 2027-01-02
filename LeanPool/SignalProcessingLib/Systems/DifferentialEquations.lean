/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Systems.FirstOrder
public import LeanPool.SignalProcessingLib.Systems.CTLTIProperties
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Linear constant-coefficient differential equations

The continuous-time LCCDE predicate `DifferentialEq N M a b x y` requires
`ContDiff ℝ N y` and `ContDiff ℝ M x`. We prove homogeneous/particular
decomposition, shift invariance, characteristic exponential solutions (simple
and repeated roots), first-order uniqueness via integrating factors, the
variation-of-parameters formula and its causal convolution equivalence, and the
complex exponential eigenfunction property.
-/

@[expose] public section

namespace SignalProcessingLib

open MeasureTheory Filter
open scoped Topology

noncomputable section

section Definitions

/-- Linear constant-coefficient differential equation of orders `N` and `M`. -/
def DifferentialEq (N M : ℕ) (a b : ℕ → ℝ) (x y : CTSignal ℝ) : Prop :=
  ContDiff ℝ N y ∧ ContDiff ℝ M x ∧
    ∀ t : ℝ, ∑ k ∈ Finset.range (N + 1), a k * iteratedDeriv k y t =
      ∑ k ∈ Finset.range (M + 1), b k * iteratedDeriv k x t

end Definitions

section Decomposition

private theorem iteratedDeriv_shift (d : ℝ) (x : CTSignal ℝ) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (shift d x) t = iteratedDeriv k x (t - d) := by
  induction k generalizing x t with
  | zero => simp [shift]
  | succ k ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hderiv : deriv (shift d x) = shift d (deriv x) := by
      funext u
      change deriv (fun v => x (v - d)) u = deriv x (u - d)
      simpa only [sub_eq_add_neg] using deriv_comp_add_const x (-d) u
    rw [hderiv, ih (deriv x) t]

theorem DifferentialEq.shifted {N M : ℕ} {a b : ℕ → ℝ} {x y : CTSignal ℝ}
    (h : DifferentialEq N M a b x y) (d : ℝ) :
    DifferentialEq N M a b (shift d x) (shift d y) := by
  refine ⟨h.1.comp (contDiff_id.sub contDiff_const),
    h.2.1.comp (contDiff_id.sub contDiff_const), fun t => ?_⟩
  simp only [iteratedDeriv_shift]
  exact h.2.2 (t - d)

private theorem iteratedDeriv_zero_fun (k : ℕ) (t : ℝ) :
    iteratedDeriv k (0 : CTSignal ℝ) t = 0 := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ']
    simp [show deriv (0 : CTSignal ℝ) = 0 from deriv_const' 0, ih]

theorem DifferentialEq.sub_solves_homogeneous {N M : ℕ} {a b : ℕ → ℝ}
    {x y z : CTSignal ℝ} (hy : DifferentialEq N M a b x y)
    (hz : DifferentialEq N M a b x z) :
    DifferentialEq N M a b 0 (y - z) := by
  refine ⟨hy.1.sub hz.1, contDiff_const, fun t => ?_⟩
  simp only [iteratedDeriv_zero_fun, mul_zero, Finset.sum_const_zero]
  have hy_sub : ∑ k ∈ Finset.range (N + 1), a k * iteratedDeriv k (y - z) t =
      ∑ k ∈ Finset.range (N + 1),
        (a k * iteratedDeriv k y t - a k * iteratedDeriv k z t) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkN : (k : WithTop ℕ∞) ≤ N := by
      have : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact_mod_cast this
    have hcy : ContDiffAt ℝ k y t := (hy.1.of_le hkN).contDiffAt
    have hcz : ContDiffAt ℝ k z t := (hz.1.of_le hkN).contDiffAt
    change a k * iteratedDeriv k (y - z) t = _
    rw [iteratedDeriv_sub hcy hcz, mul_sub]
  rw [hy_sub, Finset.sum_sub_distrib, hy.2.2 t, hz.2.2 t, sub_self]

theorem DifferentialEq.add_homogeneous {N M : ℕ} {a b : ℕ → ℝ}
    {x y z : CTSignal ℝ} (hy : DifferentialEq N M a b x y)
    (hz : DifferentialEq N M a b 0 z) :
    DifferentialEq N M a b x (y + z) := by
  refine ⟨hy.1.add hz.1, hy.2.1, fun t => ?_⟩
  have hz0 := hz.2.2 t
  simp only [iteratedDeriv_zero_fun, mul_zero, Finset.sum_const_zero] at hz0
  have hadd : ∑ k ∈ Finset.range (N + 1), a k * iteratedDeriv k (y + z) t =
      ∑ k ∈ Finset.range (N + 1),
        (a k * iteratedDeriv k y t + a k * iteratedDeriv k z t) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkN : (k : WithTop ℕ∞) ≤ N := by
      have : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact_mod_cast this
    have hcy : ContDiffAt ℝ k y t := (hy.1.of_le hkN).contDiffAt
    have hcz : ContDiffAt ℝ k z t := (hz.1.of_le hkN).contDiffAt
    change a k * iteratedDeriv k (y + z) t = _
    rw [iteratedDeriv_add hcy hcz, mul_add]
  rw [hadd, Finset.sum_add_distrib, hy.2.2 t, hz0, add_zero]

theorem DifferentialEq.homogeneous_zero {N M : ℕ} (a b : ℕ → ℝ) :
    DifferentialEq N M a b 0 0 := by
  refine ⟨contDiff_const, contDiff_const, fun t => ?_⟩
  simp

theorem DifferentialEq.homogeneous_smul {N M : ℕ} {a b : ℕ → ℝ} {y : CTSignal ℝ}
    (c : ℝ) (hy : DifferentialEq N M a b 0 y) :
    DifferentialEq N M a b 0 (c • y) := by
  refine ⟨contDiff_const.smul hy.1, contDiff_const, fun t => ?_⟩
  simp only [iteratedDeriv_zero_fun, mul_zero, Finset.sum_const_zero]
  have hy0 := hy.2.2 t
  simp only [iteratedDeriv_zero_fun, mul_zero, Finset.sum_const_zero] at hy0
  calc
    ∑ k ∈ Finset.range (N + 1), a k * iteratedDeriv k (fun u => c * y u) t
      = ∑ k ∈ Finset.range (N + 1), c * (a k * iteratedDeriv k y t) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [iteratedDeriv_const_mul_field c y]
          ring
    _ = c * ∑ k ∈ Finset.range (N + 1), a k * iteratedDeriv k y t := (Finset.mul_sum _ _ _).symm
    _ = 0 := by rw [hy0, mul_zero]

end Decomposition

section CharacteristicSolutions

private theorem iteratedDeriv_exp_mul (s : ℝ) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun u => Real.exp (s * u)) t = s ^ k * Real.exp (s * t) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hd : deriv (iteratedDeriv k (fun u => Real.exp (s * u))) t =
        deriv (fun u => s ^ k * Real.exp (s * u)) t := by
      congr 1
      funext u
      exact ih u
    rw [hd]
    have hhas : HasDerivAt (fun u => s ^ k * Real.exp (s * u))
        (s ^ k * (Real.exp (s * t) * s)) t := by
      simpa only [mul_one] using (((hasDerivAt_id' t).const_mul s).exp).const_mul (s ^ k)
    rw [hhas.deriv, pow_succ]
    ring

theorem differentialEq_exp_root {N M : ℕ} (a b : ℕ → ℝ) (s : ℝ)
    (hchar : ∑ k ∈ Finset.range (N + 1), a k * s ^ k = 0) :
    DifferentialEq N M a b 0 (fun t => Real.exp (s * t)) := by
  refine ⟨by fun_prop, contDiff_const, fun t => ?_⟩
  simp only [iteratedDeriv_zero_fun, mul_zero, Finset.sum_const_zero, iteratedDeriv_exp_mul]
  calc
    ∑ k ∈ Finset.range (N + 1), a k * (s ^ k * Real.exp (s * t))
      = (∑ k ∈ Finset.range (N + 1), a k * s ^ k) * Real.exp (s * t) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
    _ = 0 := by rw [hchar, zero_mul]

theorem differentialEq_secondOrder_repeated_root {M : ℕ} (a b : ℕ → ℝ) (s : ℝ)
    (hchar : a 0 + a 1 * s + a 2 * s ^ 2 = 0)
    (hderiv : a 1 + 2 * a 2 * s = 0) :
    DifferentialEq 2 M a b 0 (fun t => t * Real.exp (s * t)) := by
  refine ⟨by fun_prop, contDiff_const, fun t => ?_⟩
  have hd1 (u : ℝ) : iteratedDeriv 1 (fun v => v * Real.exp (s * v)) u =
      (1 + s * u) * Real.exp (s * u) := by
    rw [iteratedDeriv_one]
    have hexp : HasDerivAt (fun v => Real.exp (s * v)) (Real.exp (s * u) * s) u := by
      simpa only [mul_one] using ((hasDerivAt_id' u).const_mul s).exp
    have hhas : HasDerivAt (fun v => v * Real.exp (s * v))
        (1 * Real.exp (s * u) + u * (Real.exp (s * u) * s)) u :=
      (hasDerivAt_id' u).mul hexp
    rw [hhas.deriv]
    ring
  have hd2 : iteratedDeriv 2 (fun v => v * Real.exp (s * v)) t =
      (2 * s + s ^ 2 * t) * Real.exp (s * t) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ]
    have hfun : iteratedDeriv 1 (fun v => v * Real.exp (s * v)) =
        fun u => (1 + s * u) * Real.exp (s * u) := funext hd1
    rw [hfun]
    have hlin : HasDerivAt (fun u => 1 + s * u) s t := by
      simpa using ((hasDerivAt_id' t).const_mul s).const_add 1
    have hexp : HasDerivAt (fun u => Real.exp (s * u)) (Real.exp (s * t) * s) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul s).exp
    have hhas : HasDerivAt (fun u => (1 + s * u) * Real.exp (s * u))
        (s * Real.exp (s * t) + (1 + s * t) * (Real.exp (s * t) * s)) t :=
      hlin.mul hexp
    rw [hhas.deriv]
    ring
  simp only [iteratedDeriv_zero_fun, mul_zero, Finset.sum_const_zero, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add, iteratedDeriv_zero, hd1, hd2]
  calc
    a 0 * (t * Real.exp (s * t)) + a 1 * ((1 + s * t) * Real.exp (s * t)) +
        a 2 * ((2 * s + s ^ 2 * t) * Real.exp (s * t))
      = Real.exp (s * t) * (t * (a 0 + a 1 * s + a 2 * s ^ 2) + (a 1 + 2 * a 2 * s)) := by ring
    _ = 0 := by rw [hchar, hderiv, mul_zero, add_zero, mul_zero]

end CharacteristicSolutions

section FirstOrderVariation

/-- Integrating-factor state propagation for first-order linear ODEs. -/
theorem firstOrder_state_difference {a b : ℝ} {x y z : CTSignal ℝ}
    (hy : FirstOrder a b x y) (hz : FirstOrder a b x z) (t₀ t : ℝ) :
    y t - z t = (y t₀ - z t₀) * Real.exp (-a * (t - t₀)) := by
  let φ : ℝ → ℝ := fun u => (y u - z u) * Real.exp (a * u)
  have hφ : ∀ u, HasDerivAt φ 0 u := by
    intro u
    have hd : HasDerivAt (fun u => y u - z u) ((b * x u - a * y u) - (b * x u - a * z u)) u :=
      (hy u).sub (hz u)
    have he : HasDerivAt (fun u => Real.exp (a * u)) (Real.exp (a * u) * a) u := by
      simpa using ((hasDerivAt_id' u).const_mul a).exp
    have hmul : HasDerivAt (fun u => (y u - z u) * Real.exp (a * u)) 0 u := by
      have hzero : ((b * x u - a * y u) - (b * x u - a * z u)) * Real.exp (a * u) +
          (y u - z u) * (Real.exp (a * u) * a) = 0 := by ring
      convert (hd.mul he) using 1
      exact hzero.symm
    exact hmul
  have hconst : φ t = φ t₀ :=
    is_const_of_deriv_eq_zero (fun u => (hφ u).differentiableAt) (fun u => (hφ u).deriv) t t₀
  have heq : (y t - z t) * Real.exp (a * t) = (y t₀ - z t₀) * Real.exp (a * t₀) := hconst
  calc
    y t - z t = ((y t - z t) * Real.exp (a * t)) * Real.exp (-a * t) := by
        rw [mul_assoc, ← Real.exp_add]
        simp
    _ = ((y t₀ - z t₀) * Real.exp (a * t₀)) * Real.exp (-a * t) := by rw [heq]
    _ = (y t₀ - z t₀) * Real.exp (-a * (t - t₀)) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

theorem firstOrder_unique_of_anchor {a b : ℝ} {x y z : CTSignal ℝ}
    (hy : FirstOrder a b x y) (hz : FirstOrder a b x z)
    {t₀ : ℝ} (h₀ : y t₀ = z t₀) : y = z := by
  funext t
  have hd := firstOrder_state_difference hy hz t₀ t
  rw [h₀, sub_self, zero_mul, sub_eq_zero] at hd
  exact hd

/-- Variation-of-parameters solution for `y'(t) + a y(t) = b x(t)` with `y(0) = y₀`. -/
def variationOfParams (a b y₀ : ℝ) (x : CTSignal ℝ) (t : ℝ) : ℝ :=
  y₀ * Real.exp (-a * t) + b * Real.exp (-a * t) * ∫ τ in (0 : ℝ)..t, Real.exp (a * τ) * x τ

@[simp] theorem variationOfParams_zero (a b y₀ : ℝ) (x : CTSignal ℝ) :
    variationOfParams a b y₀ x 0 = y₀ := by
  simp [variationOfParams]

theorem variationOfParams_solves (a b y₀ : ℝ) {x : CTSignal ℝ} (hx : Continuous x) :
    FirstOrder a b x (variationOfParams a b y₀ x) := by
  intro t
  have hcont : Continuous (fun τ => Real.exp (a * τ) * x τ) :=
    (Continuous.comp Real.continuous_exp (continuous_const.mul continuous_id)).mul hx
  have hI : HasDerivAt (fun s => ∫ τ in (0 : ℝ)..s, Real.exp (a * τ) * x τ)
      (Real.exp (a * t) * x t) t :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have h1 : HasDerivAt (fun s => y₀ * Real.exp (-a * s))
      (y₀ * (Real.exp (-a * t) * (-a))) t := by
    simpa using (((hasDerivAt_id' t).const_mul (-a)).exp).const_mul y₀
  have h2 : HasDerivAt (fun s => b * Real.exp (-a * s))
      (b * (Real.exp (-a * t) * (-a))) t := by
    simpa using (((hasDerivAt_id' t).const_mul (-a)).exp).const_mul b
  have hmul := h2.mul hI
  have hsum := h1.add hmul
  have hexp : Real.exp (-a * t) * Real.exp (a * t) = 1 := by
    rw [← Real.exp_add]
    simp
  have hderiv_eq : y₀ * (Real.exp (-a * t) * (-a)) +
      (b * (Real.exp (-a * t) * (-a)) * (∫ τ in (0 : ℝ)..t, Real.exp (a * τ) * x τ) +
        b * Real.exp (-a * t) * (Real.exp (a * t) * x t)) =
      b * x t - a * variationOfParams a b y₀ x t := by
    unfold variationOfParams
    calc
      _ = b * (Real.exp (-a * t) * Real.exp (a * t)) * x t -
          a * (y₀ * Real.exp (-a * t) +
            b * Real.exp (-a * t) * ∫ τ in (0 : ℝ)..t, Real.exp (a * τ) * x τ) := by ring
      _ = b * x t - a * variationOfParams a b y₀ x t := by
          rw [hexp, mul_one, variationOfParams]
  rw [hderiv_eq] at hsum
  exact hsum

/-- A causal continuous input and causal solution of a first-order ODE match the
causal exponential convolution. -/
theorem firstOrder_initialRest_eq_conv {a b : ℝ} {x y : CTSignal ℝ}
    (hy : FirstOrder a b x y) (hx_cont : Continuous x)
    (hx₀ : ∀ t < 0, x t = 0) (hy₀ : ∀ t < 0, y t = 0) :
    HasCTConv x (b • rightExponential a) y := by
  have hy_cont : Continuous y := continuous_iff_continuousAt.mpr fun t => (hy t).continuousAt
  have hy_zero : y 0 = 0 := by
    have ht1 : Tendsto y (𝓝[<] (0 : ℝ)) (𝓝 (y 0)) :=
      hy_cont.continuousAt.continuousWithinAt
    have ht2 : Tendsto y (𝓝[<] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hy₀ t ht).symm
    exact tendsto_nhds_unique ht1 ht2
  have hy_eq : y = variationOfParams a b 0 x :=
    firstOrder_unique_of_anchor hy (variationOfParams_solves a b 0 hx_cont)
      (by rw [hy_zero, variationOfParams_zero])
  intro t
  by_cases ht : 0 ≤ t
  · have hcas := hasCTConvAt_of_causal
      (x := x) (h := b • rightExponential a) hx₀
      (fun τ hτ => by simp [rightExponential, not_le.mpr hτ]) t
    have hval : ∀ τ ∈ Set.Icc 0 t,
        x τ * (b • rightExponential a) (t - τ) =
          b * Real.exp (-a * t) * (Real.exp (a * τ) * x τ) := by
      intro τ hτ
      simp only [Set.mem_Icc] at hτ
      simp only [Pi.smul_apply, smul_eq_mul, rightExponential, sub_nonneg.mpr hτ.2, ↓reduceIte]
      have hexp : Real.exp (-a * (t - τ)) = Real.exp (-a * t) * Real.exp (a * τ) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp]
      ring
    have hi_on : IntegrableOn (fun τ => x τ * (b • rightExponential a) (t - τ))
        (Set.Icc 0 t) := by
      refine (ContinuousOn.integrableOn_Icc (Continuous.continuousOn ?_)).congr_fun
        (fun τ hτ => (hval τ hτ).symm) measurableSet_Icc
      exact (Continuous.mul (Continuous.comp Real.continuous_exp
        (continuous_const.mul continuous_id)) hx_cont).const_mul _
    refine ⟨(hcas.2 ht).1.mp hi_on, ?_⟩
    rw [(hcas.2 ht).2, setIntegral_congr_fun measurableSet_Icc hval,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_const_mul, hy_eq]
    dsimp only [variationOfParams]
    ring
  · have hlt : t < 0 := lt_of_not_ge ht
    rw [hy₀ t hlt]
    exact (hasCTConvAt_of_causal hx₀
      (fun τ hτ => by simp [rightExponential, not_le.mpr hτ]) t).1 hlt

end FirstOrderVariation

section Eigenfunction

/-- Complex exponential `exp (s * t)` is an eigenfunction of continuous-time convolution. -/
theorem hasCTConv_exp_eigenfunction {h : CTSignal ℂ} {s : ℂ}
    (hi : Integrable (fun τ : ℝ => h τ * Complex.exp (-(s * (τ : ℂ))))) :
    HasCTConv (fun t : ℝ => Complex.exp (s * (t : ℂ))) h
      (fun t : ℝ => (∫ τ : ℝ, h τ * Complex.exp (-(s * (τ : ℂ)))) *
        Complex.exp (s * (t : ℂ))) := by
  intro t
  apply HasCTConvAt.comm
  have he : (fun τ : ℝ => h τ * Complex.exp (s * ((t - τ : ℝ) : ℂ))) =
      fun τ : ℝ => (h τ * Complex.exp (-(s * (τ : ℂ)))) * Complex.exp (s * (t : ℂ)) := by
    funext τ
    have hexp : s * ((t - τ : ℝ) : ℂ) = -(s * (τ : ℂ)) + s * (t : ℂ) := by
      push_cast
      ring
    rw [hexp, Complex.exp_add, mul_assoc]
  rw [HasCTConvAt, he]
  exact ⟨hi.mul_const _, integral_mul_const _ _⟩

end Eigenfunction

end

end SignalProcessingLib
