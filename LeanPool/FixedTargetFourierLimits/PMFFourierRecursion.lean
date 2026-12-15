/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FixedTargetFourierLimits.EndpointFourierJoin
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Tactic

/-! PMFFourier Recursion for the selected C153 scope. -/

@[expose] public section

noncomputable section
open MeasureTheory
namespace C153.PMFFourierRecursion

private theorem pmf_bind_measure {α β : Type*} [_sourceMeasurable : MeasurableSpace α]
    [MeasurableSpace β] [_targetSingleton : MeasurableSingletonClass β]
    (p : PMF α) (f : α → PMF β) :
    (p.bind f).toMeasure = Measure.sum (fun a => (p a) • (f a).toMeasure) := by
  ext s hs
  simp only [PMF.toMeasure_bind_apply p f s hs, Measure.sum_apply _ hs, smul_apply, smul_eq_mul]

/-- Integrating against a bound PMF gives the weighted sum of component integrals. -/
theorem pmf_bind_integral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] (p : PMF α) (f : α → PMF β) (g : β → ℂ)
    (hg : Integrable g (p.bind f).toMeasure) :
    (∫ b, g b ∂(p.bind f).toMeasure) =
      ∑' a, (p a).toReal * (∫ b, g b ∂(f a).toMeasure) := by
  rw [pmf_bind_measure p f] at hg ⊢
  rw [MeasureTheory.integral_sum_measure hg]
  congr 1
  funext a
  rw [MeasureTheory.integral_smul_measure]
  simp

/-- A countable complex integrand bounded in norm by one is integrable under a PMF. -/
theorem bounded_integrable {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable α] (p : PMF α)
    (g : α → ℂ) (hg : ∀ a, ‖g a‖ ≤ 1) : Integrable g p.toMeasure := by
  apply Integrable.of_bound (measurable_of_countable g).aestronglyMeasurable 1
  exact Filter.Eventually.of_forall hg

/-- An integral under a mapped countable PMF pulls back along its map. -/
theorem pmf_map_integral {α β : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Countable β]
    (p : PMF α) (f : α → β) (g : β → ℂ) :
    (∫ b, g b ∂(p.map f).toMeasure) =
      ∫ a, g (f a) ∂p.toMeasure := by
  rw [← PMF.toMeasure_map (f := f) p (measurable_of_countable f)]
  exact integral_map (measurable_of_countable f).aemeasurable
    (measurable_of_countable g).aestronglyMeasurable

open C153.FiniteSampleCH C153.PhysicalEndpointLaw C153.EndpointFourierJoin

/-- The Fourier contribution of mass at hidden phase `a` in a joint displacement and phase law.
-/
def stateFourier {q : ℕ} (p : PMF (ℤ × Fin q)) (z : ℂ) (a : Fin q) : ℂ :=
  ∫ s, (if s.2 = a then z ^ s.1 else 0) ∂p.toMeasure

private theorem fourier_bound (z : ℂ) (hz : ‖z‖ = 1) (n : ℤ) :
    ‖z ^ n‖ ≤ 1 := by simp [norm_zpow, hz]

private theorem state_fourier_integrable {q : ℕ} (p : PMF (ℤ × Fin q))
    (z : ℂ) (hz : ‖z‖ = 1) (a : Fin q) :
    Integrable (fun s : ℤ × Fin q => if s.2 = a then z ^ s.1 else 0) p.toMeasure := by
  apply bounded_integrable
  intro s
  split_ifs <;> simp [norm_zpow, hz]

private theorem stateFourier_bind {q R : ℕ} (m : Model q R)
    (Ω : ℝ) (hΩ : 0 < Ω) (hΩb : ∀ b, m.exitRate b ≤ Ω)
    (p : PMF (ℤ × Fin q)) (z : ℂ) (hz : ‖z‖ = 1) (a : Fin q) :
    stateFourier (p.bind (uniformizedStep m Ω hΩ hΩb)) z a =
      ∑' s : ℤ × Fin q, (p s).toReal *
        (∫ t, (if t.2 = a then z ^ t.1 else 0) ∂(uniformizedStep m Ω hΩ hΩb s).toMeasure) := by
  unfold stateFourier
  exact pmf_bind_integral p _ _ (state_fourier_integrable _ z hz a)

private theorem step_integral_finite {q R : ℕ} (m : Model q R)
    (Ω : ℝ) (hΩ : 0 < Ω) (hΩb : ∀ b, m.exitRate b ≤ Ω)
    (s : ℤ × Fin q) (z : ℂ) (hz : ‖z‖ = 1) (a : Fin q) :
    (∫ t, (if t.2 = a then z ^ t.1 else 0) ∂(uniformizedStep m Ω hΩ hΩb s).toMeasure) =
      ∑ c : Fin q, ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
        (stepPMF m Ω hΩ hΩb s.2 (c,r)).toReal *
          (if c = a then z ^ (s.1+r) else 0) := by
  let f : (ℤ × Fin q) → ℂ := fun t => if t.2 = a then z ^ t.1 else 0
  let g : (Fin q × ℤ) → ℂ := fun ar => if ar.1 = a then z ^ (s.1 + ar.2) else 0
  change (∫ t, f t ∂((stepPMF m Ω hΩ hΩb s.2).map
    (fun ar => (s.1 + ar.2, ar.1))).toMeasure) = _
  rw [pmf_map_integral]
  change (∫ ar, g ar ∂(stepPMF m Ω hΩ hΩb s.2).toMeasure) = _
  have hg : Integrable g (stepPMF m Ω hΩ hΩb s.2).toMeasure := by
    apply bounded_integrable
    intro ar
    change ‖(if ar.1 = a then z ^ (s.1 + ar.2) else 0)‖ ≤ 1
    split_ifs <;> simp [norm_zpow, hz]
  rw [PMF.integral_eq_tsum _ g hg]
  rw [tsum_eq_sum (s := (Finset.univ : Finset (Fin q)).product
    (Finset.Icc (-(R : ℤ)) (R : ℤ))) (fun ar har => ?_)]
  · change (∑ ar ∈ (Finset.univ : Finset (Fin q)).product (Finset.Icc (-(R : ℤ)) (R : ℤ)),
        (stepPMF m Ω hΩ hΩb s.2 ar).toReal • g ar) = _
    rw [Finset.product_eq_sprod, Finset.sum_product]
    simp only [g]; simp
  · have hr : ar.2 ∉ Finset.Icc (-(R : ℤ)) (R : ℤ) := by
      intro h
      exact har (Finset.mem_product.mpr ⟨Finset.mem_univ _, h⟩)
    rw [stepPMF_outside m Ω hΩ hΩb s.2 ar.1 ar.2 hr]
    simp

private theorem step_integral_matrix {q R : ℕ} (m : Model q R)
    (Ω : ℝ) (hΩ : 0 < Ω) (hΩb : ∀ b, m.exitRate b ≤ Ω)
    (s : ℤ × Fin q) (z : ℂ) (hz : ‖z‖ = 1) (a : Fin q) :
    (∫ t, (if t.2 = a then z ^ t.1 else 0) ∂(uniformizedStep m Ω hΩ hΩb s).toMeasure) =
      z ^ s.1 * (uniformizedMatrix m z Ω) a s.2 := by
  rw [step_integral_finite m Ω hΩ hΩb s z hz a]
  have hz0 : z ≠ 0 := by
    intro h
    simp [h] at hz
  have hsum :
      (∑ c : Fin q, ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
        (stepPMF m Ω hΩ hΩb s.2 (c,r)).toReal *
          (if c = a then z ^ (s.1+r) else 0)) =
      ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
        (stepPMF m Ω hΩ hΩb s.2 (a,r)).toReal * z ^ (s.1+r) := by
    have hsingle := Finset.sum_eq_single (s := Finset.univ) (a := a)
      (f := fun c : Fin q =>
        ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
          (stepPMF m Ω hΩ hΩb s.2 (c,r)).toReal *
            (if c = a then z ^ (s.1+r) else 0))
      (by intro c hc hca; simp [hca]) (by simp)
    simp
  rw [hsum]
  simp_rw [zpow_add₀ hz0]
  calc
    (∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
      (stepPMF m Ω hΩ hΩb s.2 (a,r)).toReal * (z ^ s.1 * z ^ r)) =
      z ^ s.1 * (∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
        ((stepPMF m Ω hΩ hΩb s.2 (a,r)).toReal : ℂ) * z ^ r) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r hr
        ring
    _ = _ := by rw [stepPMF_fourier]; rfl

private theorem state_fourier_step {q R : ℕ} (m : Model q R)
    (Ω : ℝ) (hΩ : 0 < Ω) (hΩb : ∀ b, m.exitRate b ≤ Ω)
    (p : PMF (ℤ × Fin q)) (z : ℂ) (hz : ‖z‖ = 1) (a : Fin q) :
    stateFourier (p.bind (uniformizedStep m Ω hΩ hΩb)) z a =
      ∑ b : Fin q, (uniformizedMatrix m z Ω) a b * stateFourier p z b := by
  let P := uniformizedMatrix m z Ω
  let F : Fin q → (ℤ × Fin q) → ℂ := fun b s =>
    P a b * (if s.2 = b then z ^ s.1 else 0)
  have hF (b : Fin q) : Integrable (F b) p.toMeasure := by
    exact (state_fourier_integrable p z hz b).const_mul (P a b)
  have hpoint (s : ℤ × Fin q) :
      (∑ b : Fin q, F b s) = z ^ s.1 * P a s.2 := by
    simp [F, mul_ite]
    ring
  have hG : Integrable (fun s : ℤ × Fin q => z ^ s.1 * P a s.2) p.toMeasure := by
    convert integrable_finsetSum (Finset.univ : Finset (Fin q))
      (fun b hb => hF b) using 1
    funext s
    exact (hpoint s).symm
  calc
    stateFourier (p.bind (uniformizedStep m Ω hΩ hΩb)) z a =
      ∑' s : ℤ × Fin q, (p s).toReal * (z ^ s.1 * P a s.2) := by
        rw [stateFourier_bind m Ω hΩ hΩb p z hz a]
        congr 1
        funext s
        rw [step_integral_matrix m Ω hΩ hΩb s z hz a]
    _ = ∫ s, z ^ s.1 * P a s.2 ∂p.toMeasure := by
      rw [PMF.integral_eq_tsum p _ hG]
      simp
    _ = ∑ b : Fin q, P a b * stateFourier p z b := by
      have hfunc : (fun s : ℤ × Fin q => z ^ s.1 * P a s.2) =
          (fun s => ∑ b : Fin q, F b s) := funext (fun s => (hpoint s).symm)
      rw [hfunc]
      rw [integral_finsetSum Finset.univ (fun b hb => hF b)]
      apply Finset.sum_congr rfl
      intro b hb
      simp only [F, stateFourier]
      rw [integral_const_mul]

private theorem state_fourier_initial {q R : ℕ} (m : Model q R)
    (z : ℂ) (a : Fin q) :
    stateFourier ((initialPMF m).map (fun b => ((0 : ℤ), b))) z a =
      (m.preparation a : ℂ) := by
  unfold stateFourier
  rw [pmf_map_integral]
  rw [PMF.integral_eq_sum]
  simp [initialPMF_apply, ENNReal.toReal_ofReal (m.preparation_nonneg _)]

theorem tick_state_fourier {q R : ℕ} (m : Model q R)
    (Ω : ℝ) (hΩ : 0 < Ω) (hΩb : ∀ b, m.exitRate b ≤ Ω)
    (z : ℂ) (hz : ‖z‖ = 1) (k : ℕ) :
    (fun a => stateFourier (tickStateLaw m Ω hΩ hΩb k) z a) =
      Matrix.mulVec ((uniformizedMatrix m z Ω) ^ k) (fun b => (m.preparation b : ℂ)) := by
  induction k with
  | zero =>
      funext a
      change stateFourier ((initialPMF m).map (fun b => ((0 : ℤ), b))) z a =
        (Matrix.mulVec ((uniformizedMatrix m z Ω) ^ 0) (fun b => (m.preparation b : ℂ))) a
      rw [state_fourier_initial]
      simp
  | succ k ih =>
      funext a
      change stateFourier ((tickStateLaw m Ω hΩ hΩb k).bind
        (uniformizedStep m Ω hΩ hΩb)) z a = _
      rw [state_fourier_step m Ω hΩ hΩb _ z hz a]
      have ihb (b : Fin q) := congrFun ih b
      simp_rw [ihb]
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec_apply_eq_sum]

/-- The Fourier transform of an integer-valued probability mass function, evaluated at `z`. -/
def pmfFourier (p : PMF ℤ) (z : ℂ) : ℂ :=
  ∫ x, z ^ x ∂p.toMeasure

theorem tick_displacement_fourier {q R : ℕ} (m : Model q R)
    (Ω : ℝ) (hΩ : 0 < Ω) (hΩb : ∀ b, m.exitRate b ≤ Ω)
    (z : ℂ) (hz : ‖z‖ = 1) (k : ℕ) :
    pmfFourier ((tickStateLaw m Ω hΩ hΩb k).map Prod.fst) z =
      visible ((uniformizedMatrix m z Ω) ^ k)
        (fun b => (m.preparation b : ℂ)) := by
  let p := tickStateLaw m Ω hΩ hΩb k
  rw [pmfFourier, pmf_map_integral]
  have hpoint (s : ℤ × Fin q) :
      (∑ a : Fin q, (if s.2 = a then z ^ s.1 else 0)) = z ^ s.1 := by
    simp
  have hfunc : (fun s : ℤ × Fin q => z ^ s.1) =
      (fun s => ∑ a : Fin q, (if s.2 = a then z ^ s.1 else 0)) :=
    funext (fun s => (hpoint s).symm)
  rw [hfunc]
  rw [integral_finsetSum Finset.univ
    (fun a ha => state_fourier_integrable p z hz a)]
  change (∑ a : Fin q, stateFourier p z a) = _
  have htick := tick_state_fourier m Ω hΩ hΩb z hz k
  have hsum : (∑ a : Fin q, stateFourier p z a) =
      ∑ a : Fin q, (Matrix.mulVec ((uniformizedMatrix m z Ω) ^ k)
        (fun b => (m.preparation b : ℂ))) a := by
    apply Finset.sum_congr rfl
    intro a ha
    exact congrFun htick a
  rw [hsum]
  rfl

theorem poissonized_fourier_series {q R : ℕ} (m : Model q R)
    (Ω : ℝ) (hΩ : 0 < Ω) (hΩb : ∀ b, m.exitRate b ≤ Ω)
    (z : ℂ) (hz : ‖z‖ = 1) :
    pmfFourier (poissonizedDisplacementLaw m Ω hΩ hΩb) z =
      Complex.exp (-(Ω : ℂ)) *
        ∑' k : ℕ, ((Ω : ℂ) ^ k / (k.factorial : ℂ)) *
          visible ((uniformizedMatrix m z Ω) ^ k)
            (fun b => (m.preparation b : ℂ)) := by
  let rate : NNReal := ⟨Ω, hΩ.le⟩
  let : IsProbabilityMeasure (ProbabilityTheory.poissonMeasure rate) := inferInstance
  let p : PMF ℕ := (ProbabilityTheory.poissonMeasure rate).toPMF
  let f : ℕ → PMF ℤ := fun k => (tickStateLaw m Ω hΩ hΩb k).map Prod.fst
  have hweight (k : ℕ) : ((p k).toReal : ℂ) =
      Complex.exp (-(Ω : ℂ)) * (Ω : ℂ) ^ k / (k.factorial : ℂ) := by
    change (((ProbabilityTheory.poissonMeasure rate) {k}).toReal : ℂ) = _
    change ((ProbabilityTheory.poissonMeasure rate).real {k} : ℂ) = _
    rw [ProbabilityTheory.poissonMeasure_real_singleton]
    simp only [rate, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_natCast]
    rw [Complex.ofReal_exp]
    have hr : (rate : ℝ) = Ω := rfl
    rw [hr, Complex.ofReal_neg]
  have hint : Integrable (fun x : ℤ => z ^ x) (p.bind f).toMeasure := by
    apply bounded_integrable
    intro x
    simp [norm_zpow, hz]
  calc
    pmfFourier (poissonizedDisplacementLaw m Ω hΩ hΩb) z =
      ∑' k : ℕ, ((p k).toReal : ℂ) * pmfFourier (f k) z := by
        change (∫ x, z ^ x ∂(p.bind f).toMeasure) = _
        rw [pmf_bind_integral p f _ hint]
        rfl
    _ = ∑' k : ℕ, (Complex.exp (-(Ω : ℂ)) *
          ((Ω : ℂ) ^ k / (k.factorial : ℂ))) *
          visible ((uniformizedMatrix m z Ω) ^ k)
            (fun b => (m.preparation b : ℂ)) := by
        apply tsum_congr
        intro k
        rw [hweight k, tick_displacement_fourier m Ω hΩ hΩb z hz k]
        ring
    _ = _ := by
      rw [← tsum_mul_left]
      congr 1
      funext k
      ring

/-- The Fourier transform of the actual Poissonized one-time displacement PMF
is the physical finite-sample matrix-exponential endpoint on the unit circle. -/
theorem poissonized_endpoint_fourier {q R : ℕ} (m : Model q R)
    (Ω : ℝ) (hΩ : 0 < Ω) (hΩb : ∀ b, m.exitRate b ≤ Ω)
    (z : ℂ) (hz : ‖z‖ = 1) :
    pmfFourier (poissonizedDisplacementLaw m Ω hΩ hΩb) z =
      m.endpoint z 1 := by
  rw [poissonized_fourier_series m Ω hΩ hΩb z hz]
  exact (endpoint_poisson_matrix_series m z Ω hΩ).symm

/-- The same identity with the model's automatically valid physical
uniformization rate. This is a one-time PMF statement, not a CTMC path claim. -/
theorem physical_endpoint_fourier {q R : ℕ} (m : Model q R)
    (z : ℂ) (hz : ‖z‖ = 1) :
    pmfFourier (physicalDisplacementLaw m) z = m.endpoint z 1 := by
  exact poissonized_endpoint_fourier m (physicalUniformRate m)
    (physicalUniformRate_pos m) (physicalUniformRate_exit_le m) z hz

/-- Explicit countable Fourier sum of the genuine physical displacement PMF. -/
theorem physical_endpoint_fourier_tsum {q R : ℕ} (m : Model q R)
    (z : ℂ) (hz : ‖z‖ = 1) :
    (∑' x : ℤ, (((physicalDisplacementLaw m x).toReal : ℝ) : ℂ) * z ^ x) =
      m.endpoint z 1 := by
  have hi : Integrable (fun x : ℤ => z ^ x) (physicalDisplacementLaw m).toMeasure := by
    apply bounded_integrable
    intro x
    simp [norm_zpow, hz]
  have h := physical_endpoint_fourier m z hz
  rw [pmfFourier, PMF.integral_eq_tsum _ _ hi] at h
  simpa using h

end C153.PMFFourierRecursion
