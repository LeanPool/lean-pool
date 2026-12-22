/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Compact.Gap
public import LeanPool.LiYau.Compact.Density
public import LeanPool.LiYau.TheoremC

/-!
# Proposition `compact-abstract` (b) with some positive exponent

Combine the compact spectral gap with the existing kernel decay and density arguments.
The rate is uniform in time and in the function. A positive-energy eigenfunction
provides an upper bound on every admissible rate.
-/

@[expose] public section

open MeasureTheory Set

namespace LiYau.CDKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] (G : CDKernel X)
  [CompactSpace X] [BorelSpace X]

/-- Any positive spectral gap gives the same exponent in the gradient estimate. -/
theorem compact_abstract_b_spectral {A Λ δ t0 lam : ℝ} (hA : 0 ≤ A) (hΛ : 0 ≤ Λ)
    (hδ : 0 < δ) (ht0 : 0 < t0)
    (hsmall : ∀ t, 0 < t → t ≤ t0 → ∀ x : X,
      ∀ᵐ y ∂G.μ, G.Γ (G.logp x t) y ≤ δ * G.logp' x t y + Λ + A / t)
    (hlam : 0 < lam) (hgap : G.toGradientKernel.SpectralGap lam) :
    ∃ K, 0 ≤ K ∧ ∀ t > 0, ∀ f : X → ℝ, G.Fd f →
      ∀ᵐ x ∂G.μ, ENNReal.ofReal (Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * f y ∂G.μ) x)) ≤
        ENNReal.ofReal (K * Real.exp (-(lam * t))) *
          ∫⁻ y, ENNReal.ofReal (G.p t x y) * ENNReal.ofReal (Real.sqrt (G.Γ f y)) ∂G.μ := by
  have hFloc := G.toTKernel.logp_floc_of_kernel
  have hmass := G.toGradientKernel.compact_mass
  obtain ⟨A', hA', hLY⟩ := G.toTKernel.compact_abstract_a_spectral hA hΛ hδ.le ht0
    (fun t ht hle x => ⟨hFloc t ht x, hsmall t ht hle x⟩) hFloc hmass hlam hgap
  have hs : 0 < t0 / 4 := by positivity
  obtain ⟨C, hC, hdec⟩ := G.toTKernel.kernel_decay hs hδ.le hlam.le hmass
    (hsmall _ hs (by linarith)) hgap
  rw [show 3 * (t0 / 4) = 3 * t0 / 4 by ring] at hdec
  have hp : 0 < A' + 1 := by linarith
  obtain ⟨hθ, hθ4, hθA⟩ := thetaA_spec hp
  exact G.compact_abstract_b_F hp hδ hθ hθ4 hθA
    (G.toHeatKernelSpace.LY_mono hLY (by linarith) le_rfl) ht0 hlam.le hC hdec

/-- Short-time Li–Yau implies exponential gradient decay on the entire form domain. -/
theorem compact_abstract_b_positive_rate {A Λ δ t0 : ℝ} (hA : 0 ≤ A) (hΛ : 0 ≤ Λ)
    (hδ : 0 < δ) (ht0 : 0 < t0)
    (hsmall : ∀ t, 0 < t → t ≤ t0 → ∀ x : X,
      ∀ᵐ y ∂G.μ, G.Γ (G.logp x t) y ≤ δ * G.logp' x t y + Λ + A / t) :
    ∃ lam > 0, ∃ K, 0 ≤ K ∧ ∀ t > 0, ∀ f : X → ℝ, G.Fd f →
      ∀ᵐ x ∂G.μ, ENNReal.ofReal (Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * f y ∂G.μ) x)) ≤
        ENNReal.ofReal (K * Real.exp (-(lam * t))) *
          ∫⁻ y, ENNReal.ofReal (G.p t x y) * ENNReal.ofReal (Real.sqrt (G.Γ f y)) ∂G.μ := by
  obtain ⟨lam, hlam, hgap⟩ := G.toGradientKernel.exists_spectralGap
  exact ⟨lam, hlam, G.compact_abstract_b_spectral hA hΛ hδ ht0 hsmall hlam hgap⟩


omit [CompactSpace X] [BorelSpace X] in
omit [ProperSpace X] [GeodesicSpace X] in
/-- An eigenfunction with positive energy rules out every faster gradient decay rate.
The eigenfunction identity is pointwise for the chosen representative. -/
theorem gradient_rate_le_eigenvalue {f : X → ℝ} (hf : G.Fd f)
    (hpos : 0 < ∫⁻ y, ENNReal.ofReal (G.Γ f y) ∂G.μ)
    {lam r K : ℝ} (hK : 0 ≤ K)
    (heig : ∀ t > 0, (fun z => ∫ y, G.p t z y * f y ∂G.μ) =
      fun z => Real.exp (-(lam * t)) * f z)
    (hdec : ∀ t > 0, ∀ᵐ x ∂G.μ,
      ENNReal.ofReal (Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * f y ∂G.μ) x)) ≤
        ENNReal.ofReal (K * Real.exp (-(r * t))) *
          ∫⁻ y, ENNReal.ofReal (G.p t x y) * ENNReal.ofReal (Real.sqrt (G.Γ f y)) ∂G.μ) :
    r ≤ lam := by
  let k := fun y => ENNReal.ofReal (Real.sqrt (G.Γ f y))
  have hk : Measurable k := ENNReal.measurable_ofReal.comp (G.Γ_measurable f).sqrt
  have he : (∫⁻ y, k y ^ 2 ∂G.μ) = ∫⁻ y, ENNReal.ofReal (G.Γ f y) ∂G.μ := by
    refine lintegral_congr fun y => ?_
    unfold k
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (G.Γ_nonneg _ _)]
  have bound (t : ℝ) (ht : 0 < t) : Real.exp ((r - lam) * t) ≤ K := by
    let a := Real.exp (-(lam * t))
    let b := K * Real.exp (-(r * t))
    have ha : 0 < a := Real.exp_pos _
    have hb : 0 ≤ b := mul_nonneg hK (Real.exp_pos _).le
    let u := fun x => ∫⁻ y, ENNReal.ofReal (G.p t x y) * k y ∂G.μ
    have hu : Measurable u := G.toDKernel.meas_Pk' ht hk
    have h : ∀ᵐ x ∂G.μ, ENNReal.ofReal a * k x ≤ ENNReal.ofReal b * u x := by
      have hd := hdec t ht
      rw [heig t ht] at hd
      filter_upwards [hd, (G.tk_smul f a (G.Fd_Floc f hf)).2] with x hx hs
      change ENNReal.ofReal (Real.sqrt (G.Γ (fun z => a * f z) x)) ≤ _ at hx
      rw [hs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha.le, ENNReal.ofReal_mul ha.le] at hx
      exact hx
    have hsq : ENNReal.ofReal a ^ 2 * (∫⁻ y, k y ^ 2 ∂G.μ) ≤
        ENNReal.ofReal b ^ 2 * (∫⁻ y, k y ^ 2 ∂G.μ) := by
      refine le_trans ?_ (mul_le_mul_right (G.toDKernel.P_contraction ht hk) _)
      rw [← lintegral_const_mul _ (hk.pow_const 2), ← lintegral_const_mul _ (hu.pow_const 2)]
      refine lintegral_mono_ae ?_
      filter_upwards [h] with x hx
      simpa only [mul_pow] using pow_le_pow_left' hx 2
    rw [he] at hsq
    have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (by finiteness) (G.Fd_energy f hf).ne) hsq
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal ha.le,
      ENNReal.toReal_ofReal hb] at hr
    have hab : a ≤ b := by
      have := le_of_mul_le_mul_right hr (ENNReal.toReal_pos hpos.ne' (G.Fd_energy f hf).ne)
      nlinarith
    rw [show (r - lam) * t = -(lam * t) - -(r * t) by ring, Real.exp_sub]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr hab
  by_contra! h
  have ht : 0 < (K + 1) / (r - lam) := by positivity
  have hd := bound _ ht
  rw [mul_div_cancel₀ _ (sub_pos.mpr h).ne'] at hd
  linarith [Real.add_one_le_exp (K+1)]
end LiYau.CDKernel
