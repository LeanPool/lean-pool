/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Compact.AbstractB

/-!
# Proposition `compact-abstract`(b) for every `f ∈ 𝓕`

* `DKernel.density_ext`: the density argument of `theoremB_F` (Step 3 of Theorem
  `main-semigroup-gradient`) for an arbitrary constant: a bound
  `√Γ(P_th) ≤ K P_t√Γ(h)` for bounded `h ∈ 𝓕` extends to all `f ∈ 𝓕`.
* `CDKernel` adds the finiteness of the energy, `∫Γ(h) < ∞` for `h ∈ 𝓕` (definition of the
  form domain); on a compact space `√Γ(h) ∈ L¹` then follows by Cauchy–Schwarz.
* `CDKernel.compact_abstract_b_F`: Proposition `compact-abstract`(b) for every `f ∈ 𝓕` and `t > 0`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau


/-- `DKernel` with finite energy on `𝓕`. -/
structure CDKernel (X : Type*) [MetricSpace X] [MeasurableSpace X] extends DKernel X where
  /-- Finite energy: `𝓔(h,h) = ∫Γ(h) dμ < ∞` for `h ∈ 𝓕`. -/
  Fd_energy : ∀ h, Fd h → ∫⁻ x, ENNReal.ofReal (Γ h x) ∂μ < ⊤

namespace CDKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] (G : CDKernel X)

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
/-- On a finite measure space, `√Γ(h) ∈ L¹` for `h ∈ 𝓕` (Cauchy–Schwarz). -/
lemma sqrtΓ_integrable [IsFiniteMeasure G.μ] {h : X → ℝ} (hh : G.Fd h) :
    Integrable (fun y => Real.sqrt (G.Γ h y)) G.μ := by
  refine ⟨(G.Γ_measurable h).sqrt.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => Real.sqrt_nonneg _)]
  have hm : Measurable fun y => ENNReal.ofReal (Real.sqrt (G.Γ h y)) :=
    ENNReal.measurable_ofReal.comp (G.Γ_measurable h).sqrt
  have h1 := setLIntegral_le_sqrt (μ := G.μ) hm univ
  rw [Measure.restrict_univ] at h1
  have h2 : ∫⁻ y, ENNReal.ofReal (Real.sqrt (G.Γ h y)) ^ 2 ∂G.μ =
      ∫⁻ y, ENNReal.ofReal (G.Γ h y) ∂G.μ := lintegral_congr fun y => by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (G.Γ_nonneg _ _)]
  rw [h2] at h1
  refine h1.trans_lt (ENNReal.mul_lt_top ?_ ?_)
  · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (G.Fd_energy h hh).ne
  · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ne_top _ _)

variable [CompactSpace X] [BorelSpace X]

/-- **Proposition `compact-abstract`(b)** for every `f ∈ 𝓕` and `t > 0`:
`√Γ(P_tf) ≤ K e^{-λ₁t} P_t√Γ(f)` a.e. -/
theorem compact_abstract_b_F {A δ θ t0 lam C : ℝ} (hA : 0 < A) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθ4 : θ ≤ 1 / 4) (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A 0 δ)
    (ht0 : 0 < t0) (hlam : 0 ≤ lam) (hC : 0 ≤ C)
    (hdec : G.toGradientKernel.KernelDecay (3 * t0 / 4) lam C) :
    ∃ K, 0 ≤ K ∧ ∀ t > 0, ∀ f : X → ℝ, G.Fd f →
      ∀ᵐ x ∂G.μ, ENNReal.ofReal (Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * f y ∂G.μ) x)) ≤
        ENNReal.ofReal (K * Real.exp (-(lam * t))) *
          ∫⁻ y, ENNReal.ofReal (G.p t x y) * ENNReal.ofReal (Real.sqrt (G.Γ f y)) ∂G.μ := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  have : IsFiniteMeasure G.μ := ⟨isCompact_univ.measure_lt_top⟩
  obtain ⟨K, hK, hb⟩ :=
    G.toDKernel.compact_abstract_b_all hA hδ hθ hθ4 hθA hLY ht0 hlam hC hdec
  refine ⟨K, hK, fun t ht f hf => G.toDKernel.density_ext ht _ ENNReal.ofReal_ne_top ?_ hf⟩
  intro h hh hM
  rcases isEmpty_or_nonempty X with hX | hX
  · exact Eventually.of_forall fun z => isEmptyElim z
  have hct : Continuous (fun q : X × X => G.p t q.1 q.2) :=
    G.cont.comp_continuous (by fun_prop : Continuous fun q : X × X => ((t, q.1, q.2) : ℝ × X × X))
      (fun _ => ⟨ht, mem_univ _⟩)
  obtain ⟨q3, -, hq3⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hct.continuousOn
  have hΓh := G.sqrtΓ_integrable hh
  have hpint : ∀ z, Integrable (fun y => G.p t z y * Real.sqrt (G.Γ h y)) G.μ := by
    intro z
    refine (hΓh.const_mul (G.p t q3.1 q3.2)).mono'
      ((G.toGradientKernel.p_cont ht z).aestronglyMeasurable.mul hΓh.aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (G.pos t ht z y).le (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hq3 (mem_univ (z, y))) (Real.sqrt_nonneg _)
  filter_upwards [hb t ht h hh hM hΓh] with x hx
  have e1 : ∫⁻ y, ENNReal.ofReal (G.p t x y) * ENNReal.ofReal (Real.sqrt (G.Γ h y)) ∂G.μ =
      ENNReal.ofReal (∫ y, G.p t x y * Real.sqrt (G.Γ h y) ∂G.μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hpint x)
      (Eventually.of_forall fun y => mul_nonneg (G.pos t ht x y).le (Real.sqrt_nonneg _))]
    exact lintegral_congr fun y => (ENNReal.ofReal_mul (G.pos t ht x y).le).symm
  rw [e1, ← ENNReal.ofReal_mul (mul_nonneg hK (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal hx

end CDKernel

end LiYau
