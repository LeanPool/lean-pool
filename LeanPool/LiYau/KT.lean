/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import LeanPool.LiYau.Moment

/-!
# The kernel `K_T` (paper, Lemma `ana-gradients`, (ana-K) and (ana-K-bounds))

`K_T(x,y) = ∫₀ᵀ H_t(x,y) dt`, defined as an `ℝ≥0∞`-valued integral, so that no integrability
in `t` is needed. We prove that `K_T` is symmetric and
`∫ K_T(x,y) dμ(y) ≤ √Λ T + 2√(AT)` (Tonelli, (3.2) and `∫₀ᵀ √(Λ + A/t) dt ≤ √Λ T + 2√(AT)`).
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric

namespace LiYau

namespace GradientKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  (G : GradientKernel X)

/-- Paper (ana-K): `K_T(x,y) = ∫₀ᵀ H_t(x,y) dt`. -/
noncomputable def KT (A Λ δ T : ℝ) (x y : X) : ENNReal :=
  ∫⁻ t in Ioc 0 T, ENNReal.ofReal (G.Hk A Λ δ t x y)

omit [OpensMeasurableSpace X] in
lemma p'_symm' {t : ℝ} (ht : 0 < t) (x y : X) : G.p' t x y = G.p' t y x := by
  have h1 := G.hasDerivAt t ht x y
  have e : (fun s => G.p s x y) = fun s => G.p s y x := funext fun s => G.symm s x y
  rw [e] at h1
  exact h1.unique (G.hasDerivAt t ht y x)

omit [OpensMeasurableSpace X] in
lemma Hk_symm (A Λ δ : ℝ) {t : ℝ} (ht : 0 < t) (x y : X) :
    G.Hk A Λ δ t x y = G.Hk A Λ δ t y x := by
  change Real.sqrt (G.p t x y * (G.p t x y * (δ * (G.p' t x y / G.p t x y) + Λ + A / t))) =
    Real.sqrt (G.p t y x * (G.p t y x * (δ * (G.p' t y x / G.p t y x) + Λ + A / t)))
  rw [G.p'_symm' ht x y, G.symm t x y]

omit [OpensMeasurableSpace X] in
lemma KT_symm (A Λ δ T : ℝ) (x y : X) : G.KT A Λ δ T x y = G.KT A Λ δ T y x := by
  unfold KT
  refine setLIntegral_congr_fun measurableSet_Ioc ?_
  intro t ht
  simp only [G.Hk_symm A Λ δ ht.1 x y]

omit [OpensMeasurableSpace X] in
/-- `(t, y) ↦ H_t(x,y)` is continuous on `(0,∞) × X`. -/
lemma Hk_contOn (A Λ δ : ℝ) (x : X) :
    ContinuousOn (fun q : ℝ × X => G.Hk A Λ δ q.1 x q.2) (Ioi 0 ×ˢ univ) := by
  have hm : MapsTo (fun q : ℝ × X => ((q.1, x, q.2) : ℝ × X × X)) (Ioi 0 ×ˢ univ)
      (Ioi 0 ×ˢ univ) := fun q hq => ⟨hq.1, mem_univ _⟩
  have hc : Continuous (fun q : ℝ × X => ((q.1, x, q.2) : ℝ × X × X)) := by fun_prop
  have hp : ContinuousOn (fun q : ℝ × X => G.p q.1 x q.2) (Ioi 0 ×ˢ univ) :=
    G.cont.comp hc.continuousOn hm
  have hp' : ContinuousOn (fun q : ℝ × X => G.p' q.1 x q.2) (Ioi 0 ×ˢ univ) :=
    G.cont'.comp hc.continuousOn hm
  have hpos : ∀ q ∈ (Ioi (0:ℝ) ×ˢ (univ : Set X)), G.p q.1 x q.2 ≠ 0 :=
    fun q hq => (G.pos _ hq.1 _ _).ne'
  have htc : ContinuousOn (fun q : ℝ × X => q.1) (Ioi 0 ×ˢ univ) := continuous_fst.continuousOn
  have htne : ∀ q ∈ (Ioi (0:ℝ) ×ˢ (univ : Set X)), q.1 ≠ 0 := fun q hq => ne_of_gt hq.1
  change ContinuousOn (fun q : ℝ × X => Real.sqrt (G.p q.1 x q.2 * (G.p q.1 x q.2 *
    (δ * (G.p' q.1 x q.2 / G.p q.1 x q.2) + Λ + A / q.1)))) _
  exact (hp.mul (hp.mul (((continuousOn_const.mul (hp'.div hp hpos)).add
    continuousOn_const).add (continuousOn_const.div htc htne)))).sqrt

/-- `∫₀ᵀ (√Λ + √A/√t) dt = √Λ T + 2√(AT)`, as a set integral over `(0,T]`. -/
lemma integral_sqrt_bound {A Λ T : ℝ} (hA : 0 < A) (hT : 0 < T) :
    IntegrableOn (fun t => Real.sqrt Λ + Real.sqrt A / Real.sqrt t) (Ioc 0 T) ∧
    ∫ t in Ioc 0 T, (Real.sqrt Λ + Real.sqrt A / Real.sqrt t) =
      Real.sqrt Λ * T + 2 * Real.sqrt (A * T) := by
  set F : ℝ → ℝ := fun t => Real.sqrt Λ * t + 2 * Real.sqrt A * Real.sqrt t with hF
  have hFc : ContinuousOn F (Icc 0 T) := by
    rw [hF]
    exact ((continuous_const.mul continuous_id').add
      (continuous_const.mul Real.continuous_sqrt)).continuousOn
  have hFd : ∀ t ∈ Ioo 0 T, HasDerivAt F (Real.sqrt Λ + Real.sqrt A / Real.sqrt t) t := by
    intro t ht
    have h := ((hasDerivAt_id' t).const_mul (Real.sqrt Λ)).add
      ((Real.hasDerivAt_sqrt (ne_of_gt ht.1)).const_mul (2 * Real.sqrt A))
    refine h.congr_deriv ?_
    rw [mul_one, mul_one_div, mul_div_mul_left _ _ two_ne_zero]
  have hnn : ∀ t ∈ Ioo 0 T, 0 ≤ Real.sqrt Λ + Real.sqrt A / Real.sqrt t := fun t _ => by
    positivity
  have hI : IntegrableOn (fun t => Real.sqrt Λ + Real.sqrt A / Real.sqrt t) (Ioc 0 T) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hFc hFd hnn
  refine ⟨hI, ?_⟩
  rw [← intervalIntegral.integral_of_le hT.le,
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT.le hFc
      (fun t ht => (hFd t ht).hasDerivWithinAt)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hI)]
  simp only [hF, Real.sqrt_zero, mul_zero, add_zero, Real.sqrt_mul hA.le T]
  ring

variable [SecondCountableTopology X]

/-- Paper (ana-K-bounds): `∫ K_T(x,y) dμ(y) ≤ √Λ T + 2√(AT)` (and, by symmetry, the same bound
for the integral in `x`). -/
theorem KT_lintegral {A Λ δ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hLY : G.LY A Λ δ)
    {T : ℝ} (hT : 0 < T) (x : X) :
    ∫⁻ y, G.KT A Λ δ T x y ∂G.μ ≤ ENNReal.ofReal (Real.sqrt Λ * T + 2 * Real.sqrt (A * T)) := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  have hmeas : AEMeasurable (Function.uncurry fun (y : X) (t : ℝ) =>
      ENNReal.ofReal (G.Hk A Λ δ t x y)) (G.μ.prod (volume.restrict (Ioc 0 T))) := by
    have hsw : Continuous (fun q : X × ℝ => ((q.2, q.1) : ℝ × X)) := by fun_prop
    have hc : ContinuousOn ((fun q : ℝ × X => G.Hk A Λ δ q.1 x q.2) ∘
        (fun q : X × ℝ => ((q.2, q.1) : ℝ × X))) (univ ×ˢ Ioc 0 T) :=
      (G.Hk_contOn A Λ δ x).comp hsw.continuousOn (fun q hq => ⟨hq.2.1, mem_univ _⟩)
    have h2 := hc.aemeasurable (μ := G.μ.prod volume) (MeasurableSet.univ.prod measurableSet_Ioc)
    rw [← Measure.prod_restrict, Measure.restrict_univ] at h2
    exact ENNReal.measurable_ofReal.comp_aemeasurable h2
  obtain ⟨hI, hJ⟩ := integral_sqrt_bound (Λ := Λ) hA hT
  calc ∫⁻ y, G.KT A Λ δ T x y ∂G.μ
      = ∫⁻ t in Ioc 0 T, ∫⁻ y, ENNReal.ofReal (G.Hk A Λ δ t x y) ∂G.μ :=
        lintegral_lintegral_swap hmeas
    _ ≤ ∫⁻ t in Ioc 0 T, ENNReal.ofReal (Real.sqrt Λ + Real.sqrt A / Real.sqrt t) := by
        refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
        obtain ⟨hIk, hle⟩ := G.Hk_integral hA hΛ hδ hLY ht.1 x
        rw [← ofReal_integral_eq_lintegral_ofReal hIk
          (Eventually.of_forall fun y => (Real.sqrt_nonneg _ : 0 ≤ G.Hk A Λ δ t x y))]
        apply ENNReal.ofReal_le_ofReal
        calc ∫ y, G.Hk A Λ δ t x y ∂G.μ ≤ Real.sqrt (Λ + A / t) := hle
          _ ≤ Real.sqrt Λ + Real.sqrt (A / t) := sqrt_add_le' hΛ (div_pos hA ht.1).le
          _ = Real.sqrt Λ + Real.sqrt A / Real.sqrt t := by rw [Real.sqrt_div' A ht.1.le]
    _ = ENNReal.ofReal (∫ t in Ioc 0 T, (Real.sqrt Λ + Real.sqrt A / Real.sqrt t)) :=
        (ofReal_integral_eq_lintegral_ofReal hI
          (Eventually.of_forall fun t =>
          show (0:ℝ) ≤ Real.sqrt Λ + Real.sqrt A / Real.sqrt t by positivity)).symm
    _ = _ := by rw [hJ]

end GradientKernel

end LiYau
