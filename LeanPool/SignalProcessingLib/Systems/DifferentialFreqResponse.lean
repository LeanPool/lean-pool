/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Signals.CTFourierTransformProperties
public import LeanPool.SignalProcessingLib.Systems.DifferentialEquations

/-!
# Frequency Response of LTI Differential Equations (Oppenheim § 4.7)

This module connects linear constant-coefficient differential equations to their
continuous-time Fourier transforms and rational frequency responses `H(jω) =
B(jω) / A(jω)`, verifies the complex-exponential eigenfunction property on
differential equations, and analyzes standard first-order and second-order LTI
systems (RLC / damped harmonic oscillator).
-/

@[expose] public section

open MeasureTheory Filter Topology Real

namespace SignalProcessingLib

/-! ## Complex-Valued Differential Equations and Polynomial Evaluation -/

/-- A linear constant-coefficient differential equation of orders `(N, M)` over
`ℂ`-valued continuous-time signals (generalizing `DifferentialEq` to complex
waveforms and coefficients). -/
def ComplexDifferentialEq (N M : ℕ) (a b : ℕ → ℂ) (x y : CTSignal ℂ) : Prop :=
  ContDiff ℝ N y ∧ ContDiff ℝ M x ∧
    ∀ t : ℝ, ∑ k ∈ Finset.range (N + 1), a k * iteratedDeriv k y t =
      ∑ k ∈ Finset.range (M + 1), b k * iteratedDeriv k x t

/-- Derivative of a real-valued `ℝ → ℝ` function lifted to `ℂ`. -/
lemma deriv_ofReal {f : ℝ → ℝ} {t : ℝ} (hf : DifferentiableAt ℝ f t) :
    deriv (fun u : ℝ => (f u : ℂ)) t = ((deriv f t : ℝ) : ℂ) := by
  have h := (Complex.ofRealCLM.hasFDerivAt (x := f t)).comp_hasDerivAt t hf.hasDerivAt
  simpa [Function.comp_def, Complex.ofRealCLM_apply] using h.deriv

/-- Iterated derivatives commute with coercion `ℝ → ℂ` along `C^k` signals. -/
theorem iteratedDeriv_ofReal {k : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ k f) (t : ℝ) :
    iteratedDeriv k (fun u : ℝ => (f u : ℂ)) t = ((iteratedDeriv k f t : ℝ) : ℂ) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    have hfk : ContDiff ℝ k f := hf.of_le (Nat.cast_le.mpr (Nat.le_succ k))
    have hfun : iteratedDeriv k (fun u : ℝ => (f u : ℂ)) =
        fun u : ℝ => ((iteratedDeriv k f u : ℝ) : ℂ) :=
      funext fun u => ih hfk u
    have hdiff : Differentiable ℝ (iteratedDeriv k f) :=
      hf.differentiable_iteratedDeriv k (Nat.cast_lt.mpr (Nat.lt_succ_self k))
    rw [iteratedDeriv_succ, hfun, iteratedDeriv_succ]
    exact deriv_ofReal (hdiff t)

/-- Lifting a real-coefficient, real-signal `DifferentialEq` to
`ComplexDifferentialEq`. -/
theorem DifferentialEq.toComplex {N M : ℕ} {a b : ℕ → ℝ} {x y : CTSignal ℝ}
    (h : DifferentialEq N M a b x y) :
    ComplexDifferentialEq N M (fun k => (a k : ℂ)) (fun k => (b k : ℂ))
      (fun t => (x t : ℂ)) (fun t => (y t : ℂ)) := by
  refine ⟨?_, ?_, fun t => ?_⟩
  · exact (Complex.ofRealCLM.contDiff.of_le le_top).comp h.1
  · exact (Complex.ofRealCLM.contDiff.of_le le_top).comp h.2.1
  · have hlhs :
        (∑ k ∈ Finset.range (N + 1), (a k : ℂ) * iteratedDeriv k (fun u => (y u : ℂ)) t) =
          ((∑ k ∈ Finset.range (N + 1), a k * iteratedDeriv k y t : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkN : (k : WithTop ℕ∞) ≤ N :=
        Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
      rw [iteratedDeriv_ofReal (h.1.of_le hkN) t]
    have hrhs :
        (∑ k ∈ Finset.range (M + 1), (b k : ℂ) * iteratedDeriv k (fun u => (x u : ℂ)) t) =
          ((∑ k ∈ Finset.range (M + 1), b k * iteratedDeriv k x t : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkM : (k : WithTop ℕ∞) ≤ M :=
        Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
      rw [iteratedDeriv_ofReal (h.2.1.of_le hkM) t]
    rw [hlhs, hrhs]
    exact congrArg Complex.ofReal (h.2.2 t)

/-- Evaluation of a differential operator polynomial `∑_{k=0}^K c_k (jω)^k`. -/
noncomputable def polyEvalJOmega (K : ℕ) (c : ℕ → ℂ) (ω : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (K + 1), c k * ((ω : ℂ) * Complex.I) ^ k

/-- Rational frequency response `H(jω) = B(jω) / A(jω)` of a constant-coefficient
differential equation (Oppenheim eq. 4.76). -/
noncomputable def differentialFreqResponse (N M : ℕ) (a b : ℕ → ℂ) (ω : ℝ) : ℂ :=
  polyEvalJOmega M b ω / polyEvalJOmega N a ω

/-! ## Fourier Transform of Higher Derivatives and Differential Equations -/

/-- Iterated time-differentiation property (Table 4.1):
`ctFourierTransform (iteratedDeriv k x) ω = (jω)^k X(jω)`. -/
theorem ctFourierTransform_iteratedDeriv {k : ℕ} {x : CTSignal ℂ}
    (hx : ContDiff ℝ k x) (hint : ∀ j ≤ k, Integrable (iteratedDeriv j x)) (ω : ℝ) :
    ctFourierTransform (iteratedDeriv k x) ω =
      ((ω : ℂ) * Complex.I) ^ k * ctFourierTransform x ω := by
  rw [ctFourierTransform_eq_fourier]
  have hfi := congrFun
    (Real.fourier_iteratedDeriv (N := (k : ℕ∞)) hx
      (fun j hj => hint j (by exact_mod_cast hj)) le_rfl)
    (ω / (2 * Real.pi))
  rw [hfi, smul_eq_mul, ← ctFourierTransform_eq_fourier]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hbase : 2 * (Real.pi : ℂ) * Complex.I * ((ω / (2 * Real.pi) : ℝ) : ℂ) =
      (ω : ℂ) * Complex.I := by
    push_cast
    field_simp [hpi]
  rw [hbase]

private lemma integrable_sum_of_mem {ι : Type*} (s : Finset ι) (F : ι → CTSignal ℂ)
    (hF : ∀ i ∈ s, Integrable (F i)) : Integrable (fun t => ∑ i ∈ s, F i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have ha : Integrable (F a) := hF a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, Integrable (F i) := fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have hrew : (fun t => ∑ i ∈ insert a s, F i t) = fun t => F a t + ∑ i ∈ s, F i t := by
      ext t
      exact Finset.sum_insert has
    rw [hrew]
    exact ha.add (ih hs)

/-- Linearity of `ctFourierTransform` over a finite sum of integrable signals. -/
theorem ctFourierTransform_finset_sum {ι : Type*} (s : Finset ι) (F : ι → CTSignal ℂ)
    (hF : ∀ i ∈ s, Integrable (F i)) (ω : ℝ) :
    ctFourierTransform (fun t => ∑ i ∈ s, F i t) ω =
      ∑ i ∈ s, ctFourierTransform (F i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [ctFourierTransform]
  | @insert a s has ih =>
    have ha : Integrable (F a) := hF a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, Integrable (F i) := fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have hsum_int : Integrable (fun t => ∑ i ∈ s, F i t) := integrable_sum_of_mem s F hs
    have hrew : (fun t : ℝ => ∑ i ∈ insert a s, F i t) =
        fun t => F a t + ∑ i ∈ s, F i t := by
      ext t
      exact Finset.sum_insert has
    rw [hrew, ctFourierTransform_add ha hsum_int ω, ih hs, Finset.sum_insert has]

private theorem ctFourierTransform_poly_deriv (K : ℕ) (c : ℕ → ℂ) {z : CTSignal ℂ}
    (hz : ContDiff ℝ K z) (hint : ∀ k ≤ K, Integrable (iteratedDeriv k z)) (ω : ℝ) :
    ctFourierTransform (fun t => ∑ k ∈ Finset.range (K + 1), c k * iteratedDeriv k z t) ω =
      polyEvalJOmega K c ω * ctFourierTransform z ω := by
  rw [ctFourierTransform_finset_sum]
  · unfold polyEvalJOmega
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ K := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hzk : ContDiff ℝ k z := hz.of_le (Nat.cast_le.mpr hk_le)
    have hint_k : ∀ j ≤ k, Integrable (iteratedDeriv j z) :=
      fun j hj => hint j (le_trans hj hk_le)
    rw [ctFourierTransform_smul, ctFourierTransform_iteratedDeriv hzk hint_k ω]
    ring
  · intro k hk
    exact (hint k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).const_mul (c k)

/-- Frequency-response theorem for complex constant-coefficient differential
equations (Oppenheim § 4.7, eq. 4.76): `Y(jω) = H(jω) X(jω)` wherever the
characteristic polynomial `A(jω)` is nonzero. -/
theorem ctFourierTransform_differentialEq {N M : ℕ} {a b : ℕ → ℂ} {x y : CTSignal ℂ}
    (hde : ComplexDifferentialEq N M a b x y)
    (hx : ∀ j ≤ M, Integrable (iteratedDeriv j x))
    (hy : ∀ k ≤ N, Integrable (iteratedDeriv k y))
    {ω : ℝ} (hdenom : polyEvalJOmega N a ω ≠ 0) :
    ctFourierTransform y ω =
      differentialFreqResponse N M a b ω * ctFourierTransform x ω := by
  have heq :
      (fun t : ℝ => ∑ k ∈ Finset.range (N + 1), a k * iteratedDeriv k y t) =
        fun t : ℝ => ∑ k ∈ Finset.range (M + 1), b k * iteratedDeriv k x t :=
    funext hde.2.2
  have hft := congrArg (fun z => ctFourierTransform z ω) heq
  rw [ctFourierTransform_poly_deriv N a hde.1 hy ω,
    ctFourierTransform_poly_deriv M b hde.2.1 hx ω] at hft
  unfold differentialFreqResponse
  rw [div_mul_eq_mul_div, eq_div_iff hdenom, mul_comm, hft]

/-- Real-signal corollary of `ctFourierTransform_differentialEq`. -/
theorem ctFourierTransform_differentialEq_real {N M : ℕ} {a b : ℕ → ℝ} {x y : CTSignal ℝ}
    (hde : DifferentialEq N M a b x y)
    (hx : ∀ j ≤ M, Integrable (iteratedDeriv j x))
    (hy : ∀ k ≤ N, Integrable (iteratedDeriv k y))
    {ω : ℝ} (hdenom : polyEvalJOmega N (fun k => (a k : ℂ)) ω ≠ 0) :
    ctFourierTransform (fun t => (y t : ℂ)) ω =
      differentialFreqResponse N M (fun k => (a k : ℂ)) (fun k => (b k : ℂ)) ω *
        ctFourierTransform (fun t => (x t : ℂ)) ω := by
  refine ctFourierTransform_differentialEq hde.toComplex ?_ ?_ hdenom
  · intro j hj
    have hfun : iteratedDeriv j (fun t => (x t : ℂ)) =
        fun t => ((iteratedDeriv j x t : ℝ) : ℂ) :=
      funext fun t => iteratedDeriv_ofReal (hde.2.1.of_le (Nat.cast_le.mpr hj)) t
    rw [hfun]
    exact Complex.ofRealCLM.integrable_comp (hx j hj)
  · intro k hk
    have hfun : iteratedDeriv k (fun t => (y t : ℂ)) =
        fun t => ((iteratedDeriv k y t : ℝ) : ℂ) :=
      funext fun t => iteratedDeriv_ofReal (hde.1.of_le (Nat.cast_le.mpr hk)) t
    rw [hfun]
    exact Complex.ofRealCLM.integrable_comp (hy k hk)

/-! ## Steady-State Eigenfunction Property and 1st/2nd-Order Systems -/

/-- The complex exponential `ctTone ω` is infinitely smooth (`C^∞`). -/
theorem ctTone_contDiff (ω : ℝ) : ContDiff ℝ ⊤ (ctTone ω) := by
  have hlin : ContDiff ℝ ⊤ (fun t : ℝ => (((ω * t : ℝ) : ℂ) * Complex.I)) := by
    have hr : ContDiff ℝ ⊤ (fun t : ℝ => ω * t) := contDiff_const.mul contDiff_id
    exact ((Complex.ofRealCLM.contDiff.of_le le_top).comp hr).mul contDiff_const
  have heq : (Complex.exp ∘ fun t : ℝ => (((ω * t : ℝ) : ℂ) * Complex.I)) = ctTone ω := by
    ext t
    simp only [ctTone, Function.comp_def]
  rw [← heq]
  exact ((Complex.contDiff_exp : ContDiff ℂ ⊤ Complex.exp).restrict_scalars ℝ).comp hlin

/-- First derivative of `ctTone ω`. -/
lemma hasDerivAt_ctTone (ω t : ℝ) :
    HasDerivAt (ctTone ω) (((ω : ℂ) * Complex.I) * ctTone ω t) t := by
  have hlin : HasDerivAt (fun u : ℝ => (((ω * u : ℝ) : ℂ) * Complex.I))
      ((ω : ℂ) * Complex.I) t := by
    have hr : HasDerivAt (fun u : ℝ => ω * u) ω t := by
      simpa using (hasDerivAt_id' t).const_mul ω
    have hc : HasDerivAt (fun u : ℝ => ((ω * u : ℝ) : ℂ)) (ω : ℂ) t := by
      simpa [Function.comp_def, Complex.ofRealCLM_apply] using
        (Complex.ofRealCLM.hasFDerivAt (x := ω * t)).comp_hasDerivAt t hr
    simpa using hc.mul_const Complex.I
  unfold ctTone
  convert hlin.cexp using 1
  ring

/-- `k`-th derivative of `ctTone ω`: `d^k/dt^k (e^{jωt}) = (jω)^k e^{jωt}`. -/
theorem iteratedDeriv_ctTone (k : ℕ) (ω t : ℝ) :
    iteratedDeriv k (ctTone ω) t = ((ω : ℂ) * Complex.I) ^ k * ctTone ω t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    have hfun : iteratedDeriv k (ctTone ω) =
        fun u : ℝ => ((ω : ℂ) * Complex.I) ^ k * ctTone ω u :=
      funext fun u => ih u
    have hderiv : HasDerivAt (fun u : ℝ => ((ω : ℂ) * Complex.I) ^ k * ctTone ω u)
        (((ω : ℂ) * Complex.I) ^ (k + 1) * ctTone ω t) t := by
      have h1 := (hasDerivAt_ctTone ω t).const_mul (((ω : ℂ) * Complex.I) ^ k)
      convert h1 using 1
      ring
    rw [iteratedDeriv_succ, hfun]
    exact hderiv.deriv

/-- Any scalar multiple `c * ctTone ω` solves the differential equation when
`c = H(jω)` and `A(jω) ≠ 0`: steady-state `e^{jωt}` eigenfunction theorem. -/
theorem differentialEq_ctTone_eigenfunction {N M : ℕ} (a b : ℕ → ℂ) {ω : ℝ}
    (hdenom : polyEvalJOmega N a ω ≠ 0) :
    ComplexDifferentialEq N M a b (ctTone ω)
      (fun t => differentialFreqResponse N M a b ω * ctTone ω t) := by
  have hx_smooth : ContDiff ℝ M (ctTone ω) := (ctTone_contDiff ω).of_le le_top
  refine ⟨contDiff_const.mul ((ctTone_contDiff ω).of_le le_top), hx_smooth, fun t => ?_⟩
  have hderiv_y : ∀ k : ℕ,
      iteratedDeriv k (fun u => differentialFreqResponse N M a b ω * ctTone ω u) t =
        differentialFreqResponse N M a b ω * (((ω : ℂ) * Complex.I) ^ k * ctTone ω t) := by
    intro k
    induction k generalizing t with
    | zero => simp
    | succ k ihk =>
      have hfun : iteratedDeriv k (fun u => differentialFreqResponse N M a b ω * ctTone ω u) =
          fun u => differentialFreqResponse N M a b ω *
            (((ω : ℂ) * Complex.I) ^ k * ctTone ω u) :=
        funext fun u => ihk u
      have h1 : HasDerivAt
          (fun u : ℝ => differentialFreqResponse N M a b ω *
            (((ω : ℂ) * Complex.I) ^ k * ctTone ω u))
          (differentialFreqResponse N M a b ω *
            (((ω : ℂ) * Complex.I) ^ (k + 1) * ctTone ω t)) t := by
        have h := ((hasDerivAt_ctTone ω t).const_mul (((ω : ℂ) * Complex.I) ^ k)).const_mul
          (differentialFreqResponse N M a b ω)
        convert h using 1
        ring
      rw [iteratedDeriv_succ, hfun]
      exact h1.deriv
  have hlhs :
      (∑ k ∈ Finset.range (N + 1),
          a k * iteratedDeriv k (fun u => differentialFreqResponse N M a b ω * ctTone ω u) t) =
        differentialFreqResponse N M a b ω * polyEvalJOmega N a ω * ctTone ω t := by
    unfold polyEvalJOmega
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hderiv_y k]
    ring
  have hrhs :
      (∑ k ∈ Finset.range (M + 1), b k * iteratedDeriv k (ctTone ω) t) =
        polyEvalJOmega M b ω * ctTone ω t := by
    unfold polyEvalJOmega
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [iteratedDeriv_ctTone k ω t]
    ring
  rw [hlhs, hrhs]
  unfold differentialFreqResponse
  rw [div_mul_cancel₀ _ hdenom]

/-- First-order LTI differential system `dy/dt + a y = x` (`a > 0`):
nonvanishing denominator and closed-form frequency response `1 / (a + jω)`. -/
def firstOrderCoeffA (a : ℝ) : ℕ → ℂ
  | 0 => (a : ℂ)
  | 1 => 1
  | _ => 0

/-- Numerator coefficients for the first-order differential system. -/
def firstOrderCoeffB : ℕ → ℂ
  | 0 => 1
  | _ => 0

theorem polyEvalJOmega_firstOrder_ne_zero {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    polyEvalJOmega 1 (firstOrderCoeffA a) ω ≠ 0 := by
  have heval : polyEvalJOmega 1 (firstOrderCoeffA a) ω = (a : ℂ) + (ω : ℂ) * Complex.I := by
    simp [polyEvalJOmega, Finset.sum_range_succ, firstOrderCoeffA]
  rw [heval]
  intro h0
  have hre := congrArg Complex.re h0
  simp at hre
  linarith

theorem differentialFreqResponse_firstOrder {a : ℝ} (ω : ℝ) :
    differentialFreqResponse 1 0 (firstOrderCoeffA a) firstOrderCoeffB ω =
      1 / ((a : ℂ) + (ω : ℂ) * Complex.I) := by
  simp [differentialFreqResponse, polyEvalJOmega, Finset.sum_range_succ,
    firstOrderCoeffA, firstOrderCoeffB]

/-- Second-order damped harmonic oscillator / RLC differential equation
`d²y/dt² + 2ζωₙ dy/dt + ωₙ² y = ωₙ² x` (Oppenheim § 4.7, § 6.5):
denominator polynomial coefficients. -/
def secondOrderCoeffA (ζ ωn : ℝ) : ℕ → ℂ
  | 0 => (ωn : ℂ) ^ 2
  | 1 => 2 * (ζ : ℂ) * (ωn : ℂ)
  | 2 => 1
  | _ => 0

/-- Numerator coefficients for the second-order differential system. -/
def secondOrderCoeffB (ωn : ℝ) : ℕ → ℂ
  | 0 => (ωn : ℂ) ^ 2
  | _ => 0

theorem polyEvalJOmega_secondOrder_eq (ζ ωn ω : ℝ) :
    polyEvalJOmega 2 (secondOrderCoeffA ζ ωn) ω =
      ((ωn : ℂ) ^ 2 - (ω : ℂ) ^ 2) + (2 * (ζ : ℂ) * (ωn : ℂ) * (ω : ℂ)) * Complex.I := by
  unfold polyEvalJOmega
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [secondOrderCoeffA, pow_zero, mul_one, pow_one]
  rw [mul_pow, Complex.I_sq]
  ring

theorem polyEvalJOmega_secondOrder_ne_zero {ζ ωn : ℝ} (hζ : 0 < ζ) (hωn : 0 < ωn) (ω : ℝ) :
    polyEvalJOmega 2 (secondOrderCoeffA ζ ωn) ω ≠ 0 := by
  rw [polyEvalJOmega_secondOrder_eq]
  intro h0
  have him : 2 * ζ * ωn * ω = 0 := by
    simpa [pow_two] using congrArg Complex.im h0
  have hω0 : ω = 0 := by
    rcases mul_eq_zero.mp him with h1 | hω
    · rcases mul_eq_zero.mp h1 with h2 | hωn0
      · rcases mul_eq_zero.mp h2 with h20 | hζ0
        · norm_num at h20
        · linarith
      · linarith
    · exact hω
  subst hω0
  have hre : ωn ^ 2 = 0 := by
    simpa [pow_two] using congrArg Complex.re h0
  nlinarith

theorem differentialFreqResponse_secondOrder (ζ ωn ω : ℝ) :
    differentialFreqResponse 2 0 (secondOrderCoeffA ζ ωn) (secondOrderCoeffB ωn) ω =
      (ωn : ℂ) ^ 2 /
        (((ωn : ℂ) ^ 2 - (ω : ℂ) ^ 2) + (2 * (ζ : ℂ) * (ωn : ℂ) * (ω : ℂ)) * Complex.I) := by
  unfold differentialFreqResponse
  rw [polyEvalJOmega_secondOrder_eq]
  simp [polyEvalJOmega, secondOrderCoeffB]

theorem differentialFreqResponse_secondOrder_zero {ωn : ℝ} (hωn : ωn ≠ 0) (ζ : ℝ) :
    differentialFreqResponse 2 0 (secondOrderCoeffA ζ ωn) (secondOrderCoeffB ωn) 0 = 1 := by
  rw [differentialFreqResponse_secondOrder]
  have hωnC : (ωn : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hωn
  have hsq : (ωn : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hωnC
  simp [div_self hsq]

theorem differentialFreqResponse_secondOrder_resonant {ζ ωn : ℝ}
    (hζ : ζ ≠ 0) (hωn : ωn ≠ 0) :
    differentialFreqResponse 2 0 (secondOrderCoeffA ζ ωn) (secondOrderCoeffB ωn) ωn =
      -Complex.I / (2 * (ζ : ℂ)) := by
  rw [differentialFreqResponse_secondOrder]
  have hζC : (ζ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hζ
  have hωnC : (ωn : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hωn
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hζC, hωnC, hI]
  ring_nf
  rw [Complex.I_sq]
  ring

end SignalProcessingLib
