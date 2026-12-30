/-
Copyright (c) 2026 Peter Burton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Burton
-/
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import LeanPool.SetsOfUniqueness.Wiener
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Window functions (PROOF.md, 2.1 to 2.3)

A window function is a `C²` function on the line that vanishes off an interval of length `ℓ`, with
the bounds `B`, `B / ℓ`, `B / ℓ ^ 2` for itself and its first two derivatives. Two integrations by
parts give the decay of its Fourier integral. So a window function with `ℓ ≤ 5`, continued with
period `2π`, is in the Wiener algebra with norm at most `C B`, where `C` is absolute. All cut-offs
of the library are made in this way.
-/

@[expose] public section

namespace Uniq

open Filter Topology MeasureTheory Set

/-- `f` is a window function of height `B` on the interval `[a, a + ℓ]`: it is `C²`, it vanishes off
the interval, and `|f| ≤ B`, `|f'| ≤ B / ℓ`, `|f''| ≤ B / ℓ ^ 2`. -/
structure IsWindow (f : ℝ → ℂ) (a ℓ B : ℝ) : Prop where
  contDiff : ContDiff ℝ 2 f
  eq_zero : ∀ x ∉ Icc a (a + ℓ), f x = 0
  bound₀ : ∀ x, ‖f x‖ ≤ B
  bound₁ : ∀ x, ‖deriv f x‖ ≤ B / ℓ
  bound₂ : ∀ x, ‖deriv (deriv f) x‖ ≤ B / ℓ ^ 2

/-! ### 2.1 The Fourier integral of a window function -/

/-- If `|h| ≤ K`, and `h` vanishes off an interval of length `ℓ`, then `|∫ h| ≤ K ℓ`. -/
theorem norm_integral_le_of_support (h : ℝ → ℂ) (a ℓ K : ℝ) (hℓ : 0 < ℓ)
    (h0 : ∀ x ∉ Icc a (a + ℓ), h x = 0) (hK : ∀ x, ‖h x‖ ≤ K) : ‖∫ x, h x‖ ≤ K * ℓ := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc a (a + ℓ)) (f := h) (C := K)
    (by simp) fun x _ => hK x
  refine this.trans (le_of_eq ?_)
  simp [Measure.real, hℓ.le]

/-- If `f` vanishes off `[a, a + ℓ]`, so does its derivative. -/
theorem deriv_zero_off {f : ℝ → ℂ} {a ℓ : ℝ} (h0 : ∀ x ∉ Icc a (a + ℓ), f x = 0) :
    ∀ x ∉ Icc a (a + ℓ), deriv f x = 0 := by
  intro x hx
  have h1 : f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy using h0 y hy
  rw [h1.deriv_eq]; simp

/-- A continuous function that vanishes off `[a, a + ℓ]` is integrable. -/
theorem integrable_of_support {h : ℝ → ℂ} {a ℓ : ℝ} (hc : Continuous h)
    (h0 : ∀ x ∉ Icc a (a + ℓ), h x = 0) : Integrable h :=
  hc.integrable_of_hasCompactSupport (HasCompactSupport.intro isCompact_Icc h0)

/-- Integration by parts: `i κ ∫ f(x) exp (i κ x) dx = -∫ f'(x) exp (i κ x) dx` if `f` is `C¹` and
vanishes off `[a, a + ℓ]`. -/
theorem parts (f : ℝ → ℂ) (a ℓ κ : ℝ) (hf : ContDiff ℝ 1 f) (h0 : ∀ x ∉ Icc a (a + ℓ), f x = 0) :
    (κ * Complex.I) * ∫ x : ℝ, f x * Complex.exp (κ * x * Complex.I) =
      - ∫ x : ℝ, deriv f x * Complex.exp (κ * x * Complex.I) := by
  have hv : ∀ x : ℝ, HasDerivAt (fun x : ℝ => Complex.exp (κ * x * Complex.I))
      (Complex.exp (κ * x * Complex.I) * (κ * Complex.I)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => (κ : ℂ) * x * Complex.I) (κ * Complex.I) x := by
      have := ((hasDerivAt_id x).ofReal_comp.const_mul (κ : ℂ)).mul_const Complex.I
      simpa using this
    exact h1.cexp
  have hcf : Continuous f := hf.continuous
  have hcf' : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hce : Continuous fun x : ℝ => Complex.exp (κ * x * Complex.I) := by fun_prop
  have := integral_mul_deriv_eq_deriv_mul_of_integrable (u := f) (u' := deriv f)
    (v := fun x : ℝ => Complex.exp (κ * x * Complex.I))
    (v' := fun x : ℝ => Complex.exp (κ * x * Complex.I) * (κ * Complex.I))
    (fun x _ => (hf.differentiable (by simp) x).hasDerivAt) (fun x _ => hv x)
    (integrable_of_support (a := a) (ℓ := ℓ) (by fun_prop) fun x hx => by simp [h0 x hx])
    (integrable_of_support (a := a) (ℓ := ℓ) (by fun_prop)
      fun x hx => by simp [deriv_zero_off h0 x hx])
    (integrable_of_support (a := a) (ℓ := ℓ) (by fun_prop) fun x hx => by simp [h0 x hx])
  rw [← this, ← integral_const_mul]
  congr 1; funext x; ring

/-- (2.1) Decay of the Fourier integral of a window function:
`|∫ f(x) exp (i κ x) dx| ≤ 4 B ℓ / (1 + ℓ |κ|) ^ 2` for every real `κ`. -/
theorem IsWindow.norm_integral_le {f : ℝ → ℂ} {a ℓ B : ℝ} (hℓ : 0 < ℓ) (hf : IsWindow f a ℓ B)
    (κ : ℝ) :
    ‖∫ x : ℝ, f x * Complex.exp (κ * x * Complex.I)‖ ≤ 4 * B * ℓ / (1 + ℓ * |κ|) ^ 2 := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hf.bound₀ 0)
  have hexp : ∀ x : ℝ, ‖Complex.exp (κ * x * Complex.I)‖ = 1 := fun x => by
    rw [← Complex.ofReal_mul]; exact Complex.norm_exp_ofReal_mul_I _
  set I := ∫ x : ℝ, f x * Complex.exp (κ * x * Complex.I) with hI
  have b0 : ‖I‖ ≤ B * ℓ := norm_integral_le_of_support _ a ℓ B hℓ
    (fun x hx => by rw [hf.eq_zero x hx, zero_mul])
    (fun x => by rw [norm_mul, hexp, mul_one]; exact hf.bound₀ x)
  have c1 : ContDiff ℝ 1 f := hf.contDiff.of_le (by norm_num)
  have c2 : ContDiff ℝ 1 (deriv f) := by
    have : ContDiff ℝ (1 + 1) f := by simpa [one_add_one_eq_two] using hf.contDiff
    exact (contDiff_succ_iff_deriv.mp this).2.2
  have p1 := parts f a ℓ κ c1 hf.eq_zero
  have p2 := parts (deriv f) a ℓ κ c2 (deriv_zero_off hf.eq_zero)
  have b2 : ‖∫ x : ℝ, deriv (deriv f) x * Complex.exp (κ * x * Complex.I)‖ ≤ B / ℓ ^ 2 * ℓ :=
    norm_integral_le_of_support _ a ℓ _ hℓ
      (fun x hx => by rw [deriv_zero_off (deriv_zero_off hf.eq_zero) x hx, zero_mul])
      (fun x => by rw [norm_mul, hexp, mul_one]; exact hf.bound₂ x)
  have p3 : (κ * Complex.I) * ((κ * Complex.I) * I) =
      ∫ x : ℝ, deriv (deriv f) x * Complex.exp (κ * x * Complex.I) := by
    rw [hI, p1, mul_neg, p2, neg_neg]
  have p4 : |κ| ^ 2 * ‖I‖ ≤ B / ℓ ^ 2 * ℓ := by
    rw [← p3] at b2
    refine le_trans (le_of_eq ?_) b2
    simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]; ring
  rw [le_div_iff₀ (by positivity)]
  have hk := abs_nonneg κ
  by_cases h : ℓ * |κ| ≤ 1
  · have : (1 + ℓ * |κ|) ^ 2 ≤ 4 := by nlinarith [mul_nonneg hℓ.le hk]
    calc ‖I‖ * (1 + ℓ * |κ|) ^ 2 ≤ (B * ℓ) * 4 :=
          mul_le_mul b0 this (by positivity) (by positivity)
      _ = _ := by ring
  · push Not at h
    have h6 : (1 + ℓ * |κ|) ^ 2 ≤ 4 * (ℓ ^ 2 * |κ| ^ 2) := by nlinarith
    calc ‖I‖ * (1 + ℓ * |κ|) ^ 2 ≤ ‖I‖ * (4 * (ℓ ^ 2 * |κ| ^ 2)) :=
          mul_le_mul_of_nonneg_left h6 (norm_nonneg _)
      _ = 4 * ℓ ^ 2 * (|κ| ^ 2 * ‖I‖) := by ring
      _ ≤ 4 * ℓ ^ 2 * (B / ℓ ^ 2 * ℓ) := mul_le_mul_of_nonneg_left p4 (by positivity)
      _ = 4 * B * ℓ := by field_simp

/-! ### 2.2 Sums of the decay over the integers -/

/-- For `σ ≥ 0` the sum `∑_{n ≥ 0} ℓ / (1 + ℓ (σ + n)) ^ 2` is finite and at most `1 + ℓ`. -/
theorem decay_nat (ℓ σ : ℝ) (hℓ : 0 < ℓ) (hσ : 0 ≤ σ) :
    Summable (fun n : ℕ => ℓ / (1 + ℓ * (σ + n)) ^ 2) ∧
      ∑' n : ℕ, ℓ / (1 + ℓ * (σ + n)) ^ 2 ≤ 1 + ℓ := by
  have key : ∀ n : ℕ, ∑ i ∈ Finset.range n, ℓ / (1 + ℓ * (σ + i)) ^ 2 ≤
      (1 + ℓ) * (1 / (1 + ℓ * σ) - 1 / (1 + ℓ * (σ + n))) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h1 : 0 ≤ σ + n := by positivity
      have step : ℓ / (1 + ℓ * (σ + n)) ^ 2 ≤
          (1 + ℓ) * (1 / (1 + ℓ * (σ + n)) - 1 / (1 + ℓ * (σ + (n + 1 : ℕ)))) := by
        have h2 : (0 : ℝ) < 1 + ℓ * (σ + n) := by positivity
        have h3 : (0 : ℝ) < 1 + ℓ * (σ + (n + 1 : ℕ)) := by positivity
        have h4 : 1 + ℓ * (σ + (n + 1 : ℕ)) ≤ (1 + ℓ) * (1 + ℓ * (σ + n)) := by
          push_cast; nlinarith [mul_nonneg (mul_nonneg hℓ.le hℓ.le) h1]
        have h5 : 1 / (1 + ℓ * (σ + n)) - 1 / (1 + ℓ * (σ + (n + 1 : ℕ))) =
            ℓ / ((1 + ℓ * (σ + n)) * (1 + ℓ * (σ + (n + 1 : ℕ)))) := by
          rw [div_sub_div _ _ h2.ne' h3.ne']; congr 1; push_cast; ring
        rw [h5, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
        calc ℓ * ((1 + ℓ * (σ + n)) * (1 + ℓ * (σ + (n + 1 : ℕ))))
            = (ℓ * (1 + ℓ * (σ + n))) * (1 + ℓ * (σ + (n + 1 : ℕ))) := by ring
          _ ≤ (ℓ * (1 + ℓ * (σ + n))) * ((1 + ℓ) * (1 + ℓ * (σ + n))) :=
              mul_le_mul_of_nonneg_left h4 (by positivity)
          _ = _ := by ring
      calc _ ≤ _ := add_le_add ih step
        _ = _ := by ring
  have b : ∀ n : ℕ, ∑ i ∈ Finset.range n, ℓ / (1 + ℓ * (σ + i)) ^ 2 ≤ 1 + ℓ := by
    intro n
    refine (key n).trans ?_
    have h2 : 1 / (1 + ℓ * σ) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [mul_nonneg hℓ.le hσ]
    have h3 : 0 ≤ 1 / (1 + ℓ * (σ + n)) := by positivity
    calc (1 + ℓ) * (1 / (1 + ℓ * σ) - 1 / (1 + ℓ * (σ + n))) ≤ (1 + ℓ) * 1 := by
          refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 + ℓ := mul_one _
  exact ⟨summable_of_sum_range_le (fun n => by positivity) b,
    Real.tsum_le_of_sum_range_le (fun n => by positivity) b⟩

/-- (2.2) `∑_{n ∈ ℤ} ℓ / (1 + ℓ |n - κ|) ^ 2 ≤ 2 (1 + ℓ)` for every real `κ`. This telescoping bound
replaces every comparison with an integral. -/
theorem tsum_decay_le (ℓ κ : ℝ) (hℓ : 0 < ℓ) :
    Summable (fun n : ℤ => ℓ / (1 + ℓ * |n - κ|) ^ 2) ∧
      ∑' n : ℤ, ℓ / (1 + ℓ * |n - κ|) ^ 2 ≤ 2 * (1 + ℓ) := by
  set c : ℤ := ⌈κ⌉ with hc
  have hc1 : κ ≤ c := Int.le_ceil κ
  have hc2 : (c : ℝ) < κ + 1 := Int.ceil_lt_add_one κ
  let g : ℤ → ℝ := fun n => ℓ / (1 + ℓ * |((n + c : ℤ) : ℝ) - κ|) ^ 2
  obtain ⟨p1, p2⟩ := decay_nat ℓ (c - κ) hℓ (by linarith)
  obtain ⟨q1, q2⟩ := decay_nat ℓ (1 - (c - κ)) hℓ (by linarith)
  have e1 : (fun n : ℕ => g n) = fun n : ℕ => ℓ / (1 + ℓ * ((c - κ) + n)) ^ 2 := by
    funext n
    simp only [g]
    rw [abs_of_nonneg (by push_cast; have : (0 : ℝ) ≤ n := by positivity
                          linarith)]
    push_cast; ring_nf
  have e2 : (fun n : ℕ => g (-(n + 1))) = fun n : ℕ => ℓ / (1 + ℓ * ((1 - (c - κ)) + n)) ^ 2 := by
    funext n
    simp only [g]
    rw [abs_of_nonpos (by push_cast; have : (0 : ℝ) ≤ n := by positivity
                          linarith)]
    push_cast; ring_nf
  have s1 : Summable fun n : ℕ => g n := by rw [e1]; exact p1
  have s2 : Summable fun n : ℕ => g (-(n + 1)) := by rw [e2]; exact q1
  have hg : Summable g := Summable.of_nat_of_neg_add_one s1 s2
  have ht : ∑' n, g n ≤ 2 * (1 + ℓ) := by
    rw [tsum_of_nat_of_neg_add_one s1 s2, e1, e2]; linarith
  have e3 : g = (fun n : ℤ => ℓ / (1 + ℓ * |n - κ|) ^ 2) ∘ (Equiv.addRight c) := by
    funext n; simp [g]
  constructor
  · rw [e3] at hg; exact (Equiv.summable_iff _).mp hg
  · rw [← Equiv.tsum_eq (Equiv.addRight c) (fun n : ℤ => ℓ / (1 + ℓ * |n - κ|) ^ 2)]
    exact (congrArg tsum e3).symm.le.trans ht

/-! ### 2.3 Window functions in the Wiener algebra -/

/-- A continuous function that vanishes off `[a, a + ℓ]` also vanishes at the left end `a`. -/
theorem eq_zero_left {f : ℝ → ℂ} {a ℓ : ℝ} (hc : Continuous f)
    (h0 : ∀ x ∉ Icc a (a + ℓ), f x = 0) : f a = 0 := by
  have h1 : Tendsto f (𝓝[<] a) (𝓝 (f a)) := hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto f (𝓝[<] a) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (h0 x fun h => absurd h.1 (not_le.mpr hx)).symm
  exact tendsto_nhds_unique h1 h2

/-- (2.3) A window function of height `B` and length `ℓ ≤ 5` times `exp (i κ x)`, `κ` real,
continued with period `2π`, is in the Wiener algebra, with norm at most `C B`. The constant `C` is
absolute, and the coefficients are Fourier integrals over the line. -/
theorem exists_wiener_of_isWindow : ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → ℂ) (a ℓ B κ : ℝ), 0 < ℓ → ℓ ≤ 5 →
    IsWindow f a ℓ B → ∃ g : Wiener, wnorm g ≤ C * B ∧
      (∀ x ∈ Ico a (a + 2 * Real.pi), ev g (x : 𝕋) = f x * Complex.exp (κ * x * Complex.I)) ∧
      ∀ n : ℤ, coeff g n =
        (2 * Real.pi)⁻¹ * ∫ x : ℝ, f x * Complex.exp ((κ - n) * x * Complex.I) := by
  refine ⟨(2 * Real.pi)⁻¹ * 48, by positivity, ?_⟩
  intro f a ℓ B κ hℓ hℓ5 hf
  have hB : 0 ≤ B := (norm_nonneg _).trans (hf.bound₀ 0)
  have hpi : (5 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  let h : ℝ → ℂ := fun x => f x * Complex.exp (κ * x * Complex.I)
  have hcf : Continuous f := hf.contDiff.continuous
  have hch : Continuous h := by fun_prop
  have ha : h a = 0 := by simp [h, eq_zero_left hcf hf.eq_zero]
  have hb : h (a + 2 * Real.pi) = 0 := by
    simp only [h]; rw [hf.eq_zero _ (fun hx => by linarith [hx.2]), zero_mul]
  let G : C(𝕋, ℂ) := ⟨AddCircle.liftIco (2 * Real.pi) a h,
    AddCircle.liftIco_continuous (by rw [ha, hb]) hch.continuousOn⟩
  have hG : ∀ n : ℤ, AddCircle.fourierCoeff G n =
      (2 * Real.pi)⁻¹ * ∫ x : ℝ, f x * Complex.exp ((κ - n) * x * Complex.I) := by
    intro n
    have e1 : AddCircle.fourierCoeff G n =
        AddCircle.fourierCoeff (AddCircle.liftIco (2 * Real.pi) a h) n := rfl
    rw [e1, AddCircle.fourierCoeff_liftIco_eq, AddCircle.fourierCoeffOn_eq_integral,
      add_sub_cancel_left]
    have e2 : ∀ x : ℝ, (AddCircle.fourier (-n) (x : AddCircle (2 * Real.pi)) : ℂ) • h x =
        f x * Complex.exp ((κ - n) * x * Complex.I) := by
      intro x
      simp only [h, smul_eq_mul]
      rw [AddCircle.fourier_coe_apply]
      have hpi' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast
      field_simp; ring
    simp only [e2]
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · simp only [Complex.real_smul, one_div]
    · intro x hx
      rw [hf.eq_zero x (fun hx' => hx ⟨hx'.1, by linarith [hx'.2]⟩), zero_mul]
  have hb2 : ∀ n : ℤ, ‖AddCircle.fourierCoeff G n‖ ≤
      ((2 * Real.pi)⁻¹ * (4 * B)) * (ℓ / (1 + ℓ * |n - κ|) ^ 2) := by
    intro n
    rw [hG n, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have := IsWindow.norm_integral_le hℓ hf (κ - n)
    push_cast at this
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (this.trans (le_of_eq ?_)) (by positivity)
    rw [abs_sub_comm]; ring
  obtain ⟨s1, s2⟩ := tsum_decay_le ℓ κ hℓ
  have hs : Summable fun n : ℤ => ‖AddCircle.fourierCoeff G n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb2 (s1.mul_left _)
  refine ⟨⟨G, hs⟩, ?_, ?_, hG⟩
  · calc wnorm ⟨G, hs⟩ = ∑' n : ℤ, ‖AddCircle.fourierCoeff G n‖ := rfl
      _ ≤ ∑' n : ℤ, ((2 * Real.pi)⁻¹ * (4 * B)) * (ℓ / (1 + ℓ * |n - κ|) ^ 2) :=
          hs.tsum_le_tsum hb2 (s1.mul_left _)
      _ = ((2 * Real.pi)⁻¹ * (4 * B)) * ∑' n : ℤ, ℓ / (1 + ℓ * |n - κ|) ^ 2 := tsum_mul_left
      _ ≤ ((2 * Real.pi)⁻¹ * (4 * B)) * (2 * (1 + ℓ)) :=
          mul_le_mul_of_nonneg_left s2 (by positivity)
      _ ≤ ((2 * Real.pi)⁻¹ * (4 * B)) * 12 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  · intro x hx
    change AddCircle.liftIco (2 * Real.pi) a h x = h x
    exact AddCircle.liftIco_coe_apply hx

end Uniq
