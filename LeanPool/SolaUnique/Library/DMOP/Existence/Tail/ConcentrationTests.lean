/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.CapacityCutoffs
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.LipschitzTests
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
public import LeanPool.SolaUnique.Library.Common.Flux
public import LeanPool.SolaUnique.Library.Common.ScalarComposition
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph

/-!
# Tests for concentration

Test the approximating equations at far-tail and intermediate levels to
bound singular mass on the wrong side of a fixed truncation level.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.DMOP

open scoped ContDiff

/-- The product identity of one approximant for a smooth compactly supported `ψ` and a
Lipschitz `h` constant off `[-K, K]` (`DE1_approx_product`, `DE1_mul_mem_zero_of_const`). -/
theorem DE1_smooth_identity {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {Λ : ℝ} {k₀ : (Fin n → ℝ) → ℝ}
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      ∀ z : Fin n → ℝ, len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1)))
    (w : SobolevSpace Ω p) {F : (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hw : ∀ z : SobolevSpace Ω p, z ∈ zeroTraceSubspace Ω p →
      Integrable (fun x => dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (z.grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (z.grad x)) =
        (∫ x in (Ω : Set (Fin n → ℝ)), F x * z.value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (WithLp.ofLp (z.grad x)))
    {K : ℝ} (hK : 0 < K) (V : SobolevSpace Ω p) (hV : V ∈ zeroTraceSubspace Ω p)
    (hVv : V.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc K hK (w.value x)))
    {h : ℝ → ℝ} {Lh : NNReal} (hL : LipschitzWith Lh h) (hhK : ∀ t, K ≤ t → h t = h K)
    (hhk : ∀ t, t ≤ -K → h t = h (-K))
    {ψ : (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ (Ω : Set (Fin n → ℝ))) :
    Integrable (fun x => deriv h (w.value x) * ψ x *
        dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
    Integrable (fun x => h (w.value x) * dot (a x (WithLp.ofLp (w.grad x)))
        (fun i => fderiv ℝ ψ x (Pi.single i 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
    (∫ x in (Ω : Set (Fin n → ℝ)), deriv h (w.value x) * ψ x *
        dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x))) +
      ∫ x in (Ω : Set (Fin n → ℝ)), h (w.value x) * dot (a x (WithLp.ofLp (w.grad x)))
        (fun i => fderiv ℝ ψ x (Pi.single i 1)) =
    (∫ x in (Ω : Set (Fin n → ℝ)), F x * (h (w.value x) * ψ x)) +
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x)
        (h (w.value x) • (fun i => fderiv ℝ ψ x (Pi.single i 1)) +
          ψ x • (deriv h (w.value x) • WithLp.ofLp (w.grad x))) := by
  obtain ⟨hm, hb, z, hz0, hzv, -⟩ := DE1_smooth_mem (p := p) hψ hψc hψs
  have hc : ∃ z ∈ zeroTraceSubspace Ω p,
      z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => h 0 * ψ x) := by
    refine ⟨h 0 • z, Submodule.smul_mem _ _ hz0, ?_⟩
    have e : (h 0 • z).value = h 0 • z.value := rfl
    filter_upwards [e ▸ Lp.coeFn_smul (h 0) z.value, hzv] with x h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  have hz := DE1_mul_mem_zero_of_const hΩ hp hm hb hc hK V hV hVv hL rfl hhK hhk
  exact DE1_approx_product hΩ hp ha w (DE1_memLp_flux hp ha hk₀ hgrow w) hw hL
    (abs_le_of_lipschitz_constOutside hL hK hhK hhk) hm hb hz

/-- Linearity of the integral for `f + g - h`. -/
theorem DE1_integral_add_sub {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g h : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    ∫ x, (f x + g x - h x) ∂μ = (∫ x, f x ∂μ) + (∫ x, g x ∂μ) - ∫ x, h x ∂μ := by
  have e := integral_sub (hf.add hg) hh
  simp only [Pi.add_apply] at e
  rw [e, integral_add hf hg]

/-- Linearity of the integral for `f - g + h`. -/
theorem DE1_integral_sub_add {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g h : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    ∫ x, (f x - g x + h x) ∂μ = (∫ x, f x ∂μ) - (∫ x, g x ∂μ) + ∫ x, h x ∂μ := by
  have e := integral_add (hf.sub hg) hh
  simp only [Pi.sub_apply] at e
  rw [e, integral_sub hf hg]

/-- Linearity of the integral for `f + g + h`. -/
theorem DE1_integral_add_add {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g h : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    ∫ x, (f x + g x + h x) ∂μ = (∫ x, f x ∂μ) + (∫ x, g x ∂μ) + ∫ x, h x ∂μ := by
  have e := integral_add (hf.add hg) hh
  simp only [Pi.add_apply] at e
  rw [e, integral_add hf hg]

/-- Bounded measurable factors keep integrability. -/
theorem DE1_integrable_bdd_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f b : α → ℝ} (hf : Integrable f μ) (hb : AEStronglyMeasurable b μ) {C : ℝ}
    (hC : ∀ᵐ x ∂μ, |b x| ≤ C) : Integrable (fun x => b x * f x) μ :=
  hf.bdd_mul hb (hC.mono fun x hx => by rwa [Real.norm_eq_abs])

/-- The far-tail test (`h = θ_L`, `ψ = χ`): with `Y = a(x, Dw)·Dw - g·Dw + E_g ≥ 0`,
`∫ ρP χ (-θ_L(w)) + ∫ θ_L'(w) χ Y ≤ ∫ fj θ_L(w) χ + ∫ ρM χ + ∫ θ_L(w) (g - a(x, Dw))·Dχ +
∫ m_L(w) E_g`. -/
theorem DE1_tail_le {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {Λ : ℝ} {k₀ : (Fin n → ℝ) → ℝ}
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      ∀ z : Fin n → ℝ, len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1)))
    {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    {Eg : (Fin n → ℝ) → ℝ} (hEg : Integrable Eg (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hEg0 : ∀ x, 0 ≤ Eg x)
    {fj : (Fin n → ℝ) → ℝ} (hfj : Integrable fj (volume.restrict (Ω : Set (Fin n → ℝ))))
    {ρP ρM : (Fin n → ℝ) → NNReal}
    (hρP : Integrable (fun x => (ρP x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hρM : Integrable (fun x => (ρM x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (w : SobolevSpace Ω p)
    (hw : ∀ z : SobolevSpace Ω p, z ∈ zeroTraceSubspace Ω p →
      Integrable (fun x => dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (z.grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (z.grad x)) =
        (∫ x in (Ω : Set (Fin n → ℝ)), (fj x + (ρP x : ℝ) - (ρM x : ℝ)) * z.value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (WithLp.ofLp (z.grad x)))
    (hT : ∀ (k : ℝ) (hk : 0 < k), ∃ v : SobolevSpace Ω p, v ∈ zeroTraceSubspace Ω p ∧
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (w.value x)))
    {χ : (Fin n → ℝ) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ (Ω : Set (Fin n → ℝ))) (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    {L : ℝ} (hL : 0 ≤ L) :
    (∫ x in (Ω : Set (Fin n → ℝ)), (ρP x : ℝ) * (χ x * -max (-1) (min 0 (w.value x + L)))) +
      ∫ x in (Ω : Set (Fin n → ℝ)),
        deriv (fun t : ℝ => max (-1) (min 0 (t + L))) (w.value x) * χ x *
          (dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)) -
            dot (g x) (WithLp.ofLp (w.grad x)) + Eg x) ≤
    (∫ x in (Ω : Set (Fin n → ℝ)), fj x * (max (-1) (min 0 (w.value x + L)) * χ x)) +
      (∫ x in (Ω : Set (Fin n → ℝ)), (ρM x : ℝ) * χ x) +
      (∫ x in (Ω : Set (Fin n → ℝ)), max (-1) (min 0 (w.value x + L)) *
        dot (g x - a x (WithLp.ofLp (w.grad x))) (fun i => fderiv ℝ χ x (Pi.single i 1))) +
      ∫ x in (Ω : Set (Fin n → ℝ)), max 0 (min 1 (1 - L - w.value x)) * Eg x := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  obtain ⟨hθl, -, hθb0, hθ0, hθm1, hθd, hθd0⟩ := DE1_theta L
  obtain ⟨-, hmb, hm1, -⟩ := DE1_mcut L
  set θ : ℝ → ℝ := fun t => max (-1) (min 0 (t + L)) with hθ
  have hθb : ∀ t, -1 ≤ θ t ∧ θ t ≤ 0 := hθb0
  suffices H : (∫ x in (Ω : Set (Fin n → ℝ)), (ρP x : ℝ) * (χ x * -θ (w.value x))) +
      (∫ x in (Ω : Set (Fin n → ℝ)), deriv θ (w.value x) * χ x *
        (dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)) -
          dot (g x) (WithLp.ofLp (w.grad x)) + Eg x)) ≤
      (∫ x in (Ω : Set (Fin n → ℝ)), fj x * (θ (w.value x) * χ x)) +
        (∫ x in (Ω : Set (Fin n → ℝ)), (ρM x : ℝ) * χ x) +
        (∫ x in (Ω : Set (Fin n → ℝ)), θ (w.value x) *
          dot (g x - a x (WithLp.ofLp (w.grad x))) (fun i => fderiv ℝ χ x (Pi.single i 1))) +
        ∫ x in (Ω : Set (Fin n → ℝ)), max 0 (min 1 (1 - L - w.value x)) * Eg x from H
  have hK : (0 : ℝ) < L + 1 := by linarith
  obtain ⟨V, hV, hVv⟩ := hT (L + 1) hK
  have hθK : ∀ t, L + 1 ≤ t → θ t = θ (L + 1) := fun t ht => by
    simp only [hθ]
    rw [hθ0 t (by linarith), hθ0 (L + 1) (by linarith)]
  have hθk : ∀ t, t ≤ -(L + 1) → θ t = θ (-(L + 1)) := fun t ht => by
    simp only [hθ]
    rw [hθm1 t (by linarith), hθm1 _ (by linarith)]
  obtain ⟨hI1, hI2, hE⟩ := DE1_smooth_identity hΩ hp ha hk₀ hgrow w hw hK V hV hVv hθl hθK hθk
    hχ hχc hχs
  obtain ⟨hm, hb, -⟩ := DE1_smooth_mem (p := p) hχ hχc hχs
  -- measurability and bounds
  have hwm : AEStronglyMeasurable (fun x => w.value x) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    Lp.aestronglyMeasurable _
  have hθm : AEStronglyMeasurable (fun x => θ (w.value x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := hθl.continuous.comp_aestronglyMeasurable hwm
  have hdm : AEStronglyMeasurable (fun x => deriv θ (w.value x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    ((measurable_deriv θ).comp_aemeasurable hwm.aemeasurable).aestronglyMeasurable
  have hχm : AEStronglyMeasurable χ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hχ.continuous.aestronglyMeasurable
  have hθχ : ∀ x, |θ (w.value x) * χ x| ≤ 1 := fun x => by
    rw [abs_mul]
    have h1 : |θ (w.value x)| ≤ 1 := abs_le.2 ⟨(hθb _).1, by linarith [(hθb (w.value x)).2]⟩
    have h2 : |χ x| ≤ 1 := abs_le.2 ⟨by linarith [(hχ01 x).1], (hχ01 x).2⟩
    nlinarith [abs_nonneg (θ (w.value x)), abs_nonneg (χ x)]
  have hdχ : ∀ x, |deriv θ (w.value x) * χ x| ≤ 1 := fun x => by
    rw [abs_mul, abs_of_nonneg (hθd _).1, abs_of_nonneg (hχ01 x).1]
    nlinarith [(hθd (w.value x)).1, (hθd (w.value x)).2, (hχ01 x).1, (hχ01 x).2]
  have hgDw : Integrable (fun x => dot (g x) (WithLp.ofLp (w.grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := DE1_integrable_dot hp hg
          (memSobolev_of_sobolevSpace w).2.1
  have hgDχ : Integrable (fun x => dot (g x) (fun i => fderiv ℝ χ x (Pi.single i 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := DE1_integrable_dot hp hg hm.2.1
  -- the integrable pieces
  have i1 : Integrable (fun x => fj x * (θ (w.value x) * χ x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (DE1_integrable_bdd_mul hfj (hθm.mul hχm) (Eventually.of_forall hθχ)).congr
      (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
  have i2 : Integrable (fun x => (ρP x : ℝ) * (θ (w.value x) * χ x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (DE1_integrable_bdd_mul hρP (hθm.mul hχm) (Eventually.of_forall hθχ)).congr
      (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
  have i3 : Integrable (fun x => (ρM x : ℝ) * (θ (w.value x) * χ x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (DE1_integrable_bdd_mul hρM (hθm.mul hχm) (Eventually.of_forall hθχ)).congr
      (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
  have i4 : Integrable (fun x => θ (w.value x) * dot (g x) (fun i => fderiv ℝ χ x (Pi.single i 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    DE1_integrable_bdd_mul hgDχ hθm (Eventually.of_forall fun x =>
      abs_le.2 ⟨(hθb _).1, by linarith [(hθb (w.value x)).2]⟩)
  have i5 : Integrable (fun x => deriv θ (w.value x) * χ x * dot (g x) (WithLp.ofLp (w.grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    DE1_integrable_bdd_mul hgDw (hdm.mul hχm) (Eventually.of_forall hdχ)
  have i6 : Integrable (fun x => deriv θ (w.value x) * χ x * Eg x)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    DE1_integrable_bdd_mul hEg (hdm.mul hχm) (Eventually.of_forall hdχ)
  have i7 : Integrable (fun x => (ρM x : ℝ) * χ x) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (DE1_integrable_bdd_mul hρM hχm (Eventually.of_forall fun x =>
      abs_le.2 ⟨by linarith [(hχ01 x).1], (hχ01 x).2⟩)).congr
      (Eventually.of_forall fun x => by ring)
  have i8 : Integrable (fun x => max 0 (min 1 (1 - L - w.value x)) * Eg x)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    DE1_integrable_bdd_mul hEg ((DE1_mcut L).1.comp_aestronglyMeasurable hwm)
      (Eventually.of_forall fun x => abs_le.2 ⟨by linarith [(hmb (w.value x)).1],
        (hmb (w.value x)).2⟩)
  -- the identity, split
  have eF : ∫ x in (Ω : Set (Fin n → ℝ)), (fj x + (ρP x : ℝ) - (ρM x : ℝ)) *
      (θ (w.value x) * χ x) = (∫ x in (Ω : Set (Fin n → ℝ)), fj x * (θ (w.value x) * χ x)) +
        (∫ x in (Ω : Set (Fin n → ℝ)), (ρP x : ℝ) * (θ (w.value x) * χ x)) -
        ∫ x in (Ω : Set (Fin n → ℝ)), (ρM x : ℝ) * (θ (w.value x) * χ x) := by
    rw [← DE1_integral_add_sub i1 i2 i3]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  have eG : ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x)
      (θ (w.value x) • (fun i => fderiv ℝ χ x (Pi.single i 1)) +
        χ x • (deriv θ (w.value x) • WithLp.ofLp (w.grad x))) =
      (∫ x in (Ω : Set (Fin n → ℝ)), θ (w.value x) *
        dot (g x) (fun i => fderiv ℝ χ x (Pi.single i 1))) +
      ∫ x in (Ω : Set (Fin n → ℝ)), deriv θ (w.value x) * χ x *
        dot (g x) (WithLp.ofLp (w.grad x)) := by
    rw [← integral_add i4 i5]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [dot_add_right, dot_smul, dot_smul, dot_smul]
    ring
  have eY : ∫ x in (Ω : Set (Fin n → ℝ)), deriv θ (w.value x) * χ x *
      (dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)) -
        dot (g x) (WithLp.ofLp (w.grad x)) + Eg x) =
      (∫ x in (Ω : Set (Fin n → ℝ)), deriv θ (w.value x) * χ x *
        dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x))) -
      (∫ x in (Ω : Set (Fin n → ℝ)), deriv θ (w.value x) * χ x *
        dot (g x) (WithLp.ofLp (w.grad x))) +
      ∫ x in (Ω : Set (Fin n → ℝ)), deriv θ (w.value x) * χ x * Eg x := by
    rw [← DE1_integral_sub_add hI1 i5 i6]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  have eP : ∫ x in (Ω : Set (Fin n → ℝ)), (ρP x : ℝ) * (χ x * -θ (w.value x)) =
      -∫ x in (Ω : Set (Fin n → ℝ)), (ρP x : ℝ) * (θ (w.value x) * χ x) := by
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  have eA : ∫ x in (Ω : Set (Fin n → ℝ)), θ (w.value x) *
      dot (g x - a x (WithLp.ofLp (w.grad x))) (fun i => fderiv ℝ χ x (Pi.single i 1)) =
      (∫ x in (Ω : Set (Fin n → ℝ)), θ (w.value x) *
        dot (g x) (fun i => fderiv ℝ χ x (Pi.single i 1))) -
      ∫ x in (Ω : Set (Fin n → ℝ)), θ (w.value x) * dot (a x (WithLp.ofLp (w.grad x)))
        (fun i => fderiv ℝ χ x (Pi.single i 1)) := by
    rw [← integral_sub i4 hI2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [dot_sub_left]
    ring
  -- the two comparisons
  have c1 : -∫ x in (Ω : Set (Fin n → ℝ)), (ρM x : ℝ) * (θ (w.value x) * χ x) ≤
      ∫ x in (Ω : Set (Fin n → ℝ)), (ρM x : ℝ) * χ x := by
    rw [← integral_neg]
    refine integral_mono i3.neg i7 fun x => ?_
    simp only
    have h1 := (hθb (w.value x)).1
    have h2 := (hχ01 x).1
    have h3 : (0 : ℝ) ≤ ρM x := (ρM x).2
    nlinarith [mul_nonneg h3 h2]
  have c2 : ∫ x in (Ω : Set (Fin n → ℝ)), deriv θ (w.value x) * χ x * Eg x ≤
      ∫ x in (Ω : Set (Fin n → ℝ)), max 0 (min 1 (1 - L - w.value x)) * Eg x := by
    refine integral_mono i6 i8 fun x => mul_le_mul_of_nonneg_right ?_ (hEg0 x)
    have h1 := hθd (w.value x)
    have h2 := hχ01 x
    by_cases hx : w.value x ≤ -L
    · rw [hm1 _ hx]
      nlinarith
    · rw [hθd0 _ (not_le.1 hx), zero_mul]
      exact (hmb _).1
  rw [eP, eY, eA]
  have := hE
  rw [eF, eG] at this
  linarith

/-- The energy density `a(x, Dw)·Dw` of a `W^{1,p}(Ω)` element is integrable. -/
theorem DE1_integrable_dot_flux {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (hp : 1 < p) {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (ha : IsCaratheodory Ω a) {Λ : ℝ} {k₀ : (Fin n → ℝ) → ℝ}
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      ∀ z : Fin n → ℝ, len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1)))
    (y : SobolevSpace Ω p) :
    Integrable (fun x => dot (a x (WithLp.ofLp (y.grad x))) (WithLp.ofLp (y.grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  have hpq : (p / (p - 1)).HolderConjugate p := (Real.HolderConjugate.conjExponent hp).symm
  have : (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) :=
    hpq.ennrealOfReal
  have hD : AEStronglyMeasurable (fun x => WithLp.ofLp (y.grad x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
  refine ((DE1_memLp_flux hp ha hk₀ hgrow y).integrable_mul (Lp.memLp y.grad).norm).mono'
    (continuous_dot.comp_aestronglyMeasurable ((aestronglyMeasurable_caratheodory_comp ha
        hD).prodMk hD))
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  have h1 := abs_dot_le (a x (WithLp.ofLp (y.grad x))) (WithLp.ofLp (y.grad x))
  rw [← norm_ofLp_eq_len (y.grad x)] at h1
  exact h1

/-- The middle test (`h = S`, the profile equal to `1` on `[-L-1, M]`, and `ψ ≤ χ`): with
`Y = a(x, Dw)·Dw - g·Dw + E_g ≥ 0`, `∫ ρP ψ S(w) ≤ ∫ θ_{L+1}'(w) χ Y + ∫ ψ E_g +
∫ S(w) (a(x, Dw) - g)·Dψ - ∫ fj S(w) ψ + ∫ ρM ψ`. -/
theorem DE1_mid_le {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {Λ : ℝ} {k₀ : (Fin n → ℝ) → ℝ}
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      ∀ z : Fin n → ℝ, len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1)))
    {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    {Eg : (Fin n → ℝ) → ℝ} (hEg : Integrable Eg (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hEg0 : ∀ x, 0 ≤ Eg x)
    (hY : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ z : Fin n → ℝ,
      0 ≤ dot (a x z) z - dot (g x) z + Eg x)
    {fj : (Fin n → ℝ) → ℝ} (hfj : Integrable fj (volume.restrict (Ω : Set (Fin n → ℝ))))
    {ρP ρM : (Fin n → ℝ) → NNReal}
    (hρP : Integrable (fun x => (ρP x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hρM : Integrable (fun x => (ρM x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (w : SobolevSpace Ω p)
    (hw : ∀ z : SobolevSpace Ω p, z ∈ zeroTraceSubspace Ω p →
      Integrable (fun x => dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (z.grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (z.grad x)) =
        (∫ x in (Ω : Set (Fin n → ℝ)), (fj x + (ρP x : ℝ) - (ρM x : ℝ)) * z.value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (WithLp.ofLp (z.grad x)))
    (hT : ∀ (k : ℝ) (hk : 0 < k), ∃ v : SobolevSpace Ω p, v ∈ zeroTraceSubspace Ω p ∧
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (w.value x)))
    {χ : (Fin n → ℝ) → ℝ} (hχ : Continuous χ) (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    {ψ : (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ (Ω : Set (Fin n → ℝ))) (hψ0 : ∀ x, 0 ≤ ψ x) (hψχ : ∀ x, ψ x ≤ χ x)
    {L M : ℝ} (hL : 0 ≤ L) (hM : 0 < M) :
    ∫ x in (Ω : Set (Fin n → ℝ)), (ρP x : ℝ) *
        (ψ x * max 0 (min (min 1 (w.value x + L + 2)) (M + 1 - w.value x))) ≤
      (∫ x in (Ω : Set (Fin n → ℝ)),
        deriv (fun t : ℝ => max (-1) (min 0 (t + (L + 1)))) (w.value x) * χ x *
          (dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)) -
            dot (g x) (WithLp.ofLp (w.grad x)) + Eg x)) +
      (∫ x in (Ω : Set (Fin n → ℝ)), ψ x * Eg x) +
      (∫ x in (Ω : Set (Fin n → ℝ)),
        max 0 (min (min 1 (w.value x + L + 2)) (M + 1 - w.value x)) *
          dot (a x (WithLp.ofLp (w.grad x)) - g x) (fun i => fderiv ℝ ψ x (Pi.single i 1))) -
      (∫ x in (Ω : Set (Fin n → ℝ)), fj x *
        (max 0 (min (min 1 (w.value x + L + 2)) (M + 1 - w.value x)) * ψ x)) +
      ∫ x in (Ω : Set (Fin n → ℝ)), (ρM x : ℝ) * ψ x := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  obtain ⟨hSl, hSb0, -, hSK0, hSk0, hSd0⟩ := DE1_scut hL hM
  obtain ⟨-, -, -, -, -, hθd0, -⟩ := DE1_theta (L + 1)
  set S : ℝ → ℝ := fun t => max 0 (min (min 1 (t + L + 2)) (M + 1 - t)) with hS
  set θ : ℝ → ℝ := fun t => max (-1) (min 0 (t + (L + 1))) with hθ
  have hSb : ∀ t, 0 ≤ S t ∧ S t ≤ 1 := hSb0
  have hSd : ∀ t, deriv S t ≤ deriv θ t := hSd0
  have hθd : ∀ t, 0 ≤ deriv θ t ∧ deriv θ t ≤ 1 := hθd0
  suffices H : ∫ x in (Ω : Set (Fin n → ℝ)), (ρP x : ℝ) * (ψ x * S (w.value x)) ≤
      (∫ x in (Ω : Set (Fin n → ℝ)), deriv θ (w.value x) * χ x *
          (dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)) -
            dot (g x) (WithLp.ofLp (w.grad x)) + Eg x)) +
      (∫ x in (Ω : Set (Fin n → ℝ)), ψ x * Eg x) +
      (∫ x in (Ω : Set (Fin n → ℝ)), S (w.value x) *
          dot (a x (WithLp.ofLp (w.grad x)) - g x) (fun i => fderiv ℝ ψ x (Pi.single i 1))) -
      (∫ x in (Ω : Set (Fin n → ℝ)), fj x * (S (w.value x) * ψ x)) +
      ∫ x in (Ω : Set (Fin n → ℝ)), (ρM x : ℝ) * ψ x from H
  have hK : (0 : ℝ) < L + M + 2 := by linarith
  obtain ⟨V, hV, hVv⟩ := hT (L + M + 2) hK
  have hSK : ∀ t, L + M + 2 ≤ t → S t = S (L + M + 2) := fun t ht => by
    simp only [hS]
    rw [hSK0 t ht, hSK0 _ le_rfl]
  have hSk : ∀ t, t ≤ -(L + M + 2) → S t = S (-(L + M + 2)) := fun t ht => by
    simp only [hS]
    rw [hSk0 t ht, hSk0 _ le_rfl]
  obtain ⟨hI1, hI2, hE⟩ := DE1_smooth_identity hΩ hp ha hk₀ hgrow w hw hK V hV hVv hSl hSK hSk
    hψ hψc hψs
  obtain ⟨hm, hb, -⟩ := DE1_smooth_mem (p := p) hψ hψc hψs
  obtain ⟨Cψ, hCψ⟩ : ∃ C, ∀ x, |ψ x| ≤ C := by
    obtain ⟨C, hC⟩ := hψ.continuous.bounded_above_of_compact_support hψc
    exact ⟨C, fun x => by rw [← Real.norm_eq_abs]; exact hC x⟩
  -- measurability and bounds
  have hwm : AEStronglyMeasurable (fun x => w.value x) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    Lp.aestronglyMeasurable _
  have hSm : AEStronglyMeasurable (fun x => S (w.value x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := hSl.continuous.comp_aestronglyMeasurable hwm
  have hSdm : AEStronglyMeasurable (fun x => deriv S (w.value x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    ((measurable_deriv S).comp_aemeasurable hwm.aemeasurable).aestronglyMeasurable
  have hθdm : AEStronglyMeasurable (fun x => deriv θ (w.value x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    ((measurable_deriv θ).comp_aemeasurable hwm.aemeasurable).aestronglyMeasurable
  have hψm : AEStronglyMeasurable ψ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hψ.continuous.aestronglyMeasurable
  have hSd1 : ∀ t, |deriv S t| ≤ 1 := fun t => by
    have h := norm_deriv_le_of_lipschitz (x₀ := t) hSl
    rwa [Real.norm_eq_abs, NNReal.coe_one] at h
  have hSψ : ∀ x, |S (w.value x) * ψ x| ≤ Cψ := fun x => by
    rw [abs_mul, abs_of_nonneg (hSb _).1]
    have := hCψ x
    nlinarith [(hSb (w.value x)).1, (hSb (w.value x)).2, abs_nonneg (ψ x)]
  have hSdψ : ∀ x, |deriv S (w.value x) * ψ x| ≤ Cψ := fun x => by
    rw [abs_mul]
    have := hCψ x
    nlinarith [hSd1 (w.value x), abs_nonneg (deriv S (w.value x)), abs_nonneg (ψ x)]
  have hθχ : ∀ x, |deriv θ (w.value x) * χ x| ≤ 1 := fun x => by
    rw [abs_mul, abs_of_nonneg (hθd _).1, abs_of_nonneg (hχ01 x).1]
    nlinarith [(hθd (w.value x)).1, (hθd (w.value x)).2, (hχ01 x).1, (hχ01 x).2]
  have hgDw : Integrable (fun x => dot (g x) (WithLp.ofLp (w.grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := DE1_integrable_dot hp hg
          (memSobolev_of_sobolevSpace w).2.1
  have hgDψ : Integrable (fun x => dot (g x) (fun i => fderiv ℝ ψ x (Pi.single i 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := DE1_integrable_dot hp hg hm.2.1
  have hdot := DE1_integrable_dot_flux hp ha hk₀ hgrow w
  -- the integrable pieces
  have i1 : Integrable (fun x => fj x * (S (w.value x) * ψ x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (DE1_integrable_bdd_mul hfj (hSm.mul hψm) (Eventually.of_forall hSψ)).congr
      (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
  have i2 : Integrable (fun x => (ρP x : ℝ) * (S (w.value x) * ψ x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (DE1_integrable_bdd_mul hρP (hSm.mul hψm) (Eventually.of_forall hSψ)).congr
      (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
  have i3 : Integrable (fun x => (ρM x : ℝ) * (S (w.value x) * ψ x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (DE1_integrable_bdd_mul hρM (hSm.mul hψm) (Eventually.of_forall hSψ)).congr
      (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
  have i4 : Integrable (fun x => S (w.value x) * dot (g x) (fun i => fderiv ℝ ψ x (Pi.single i 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    DE1_integrable_bdd_mul hgDψ hSm (Eventually.of_forall fun x =>
      abs_le.2 ⟨by linarith [(hSb (w.value x)).1], (hSb (w.value x)).2⟩)
  have i5 : Integrable (fun x => deriv S (w.value x) * ψ x * dot (g x) (WithLp.ofLp (w.grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    DE1_integrable_bdd_mul hgDw (hSdm.mul hψm) (Eventually.of_forall hSdψ)
  have i6 : Integrable (fun x => deriv θ (w.value x) * χ x *
      (dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)) -
        dot (g x) (WithLp.ofLp (w.grad x)) + Eg x)) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (DE1_integrable_bdd_mul ((hdot.sub hgDw).add hEg) (hθdm.mul hχ.aestronglyMeasurable)
      (Eventually.of_forall hθχ)).congr
      (Eventually.of_forall fun x => by simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply])
  have i7 : Integrable (fun x => ψ x * Eg x) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    DE1_integrable_bdd_mul hEg hψm (Eventually.of_forall hCψ)
  have i8 : Integrable (fun x => (ρM x : ℝ) * ψ x) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (DE1_integrable_bdd_mul hρM hψm (Eventually.of_forall hCψ)).congr
      (Eventually.of_forall fun x => by ring)
  -- the identity, split
  have eF : ∫ x in (Ω : Set (Fin n → ℝ)), (fj x + (ρP x : ℝ) - (ρM x : ℝ)) *
      (S (w.value x) * ψ x) = (∫ x in (Ω : Set (Fin n → ℝ)), fj x * (S (w.value x) * ψ x)) +
        (∫ x in (Ω : Set (Fin n → ℝ)), (ρP x : ℝ) * (S (w.value x) * ψ x)) -
        ∫ x in (Ω : Set (Fin n → ℝ)), (ρM x : ℝ) * (S (w.value x) * ψ x) := by
    rw [← DE1_integral_add_sub i1 i2 i3]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  have eG : ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x)
      (S (w.value x) • (fun i => fderiv ℝ ψ x (Pi.single i 1)) +
        ψ x • (deriv S (w.value x) • WithLp.ofLp (w.grad x))) =
      (∫ x in (Ω : Set (Fin n → ℝ)), S (w.value x) *
        dot (g x) (fun i => fderiv ℝ ψ x (Pi.single i 1))) +
      ∫ x in (Ω : Set (Fin n → ℝ)), deriv S (w.value x) * ψ x *
        dot (g x) (WithLp.ofLp (w.grad x)) := by
    rw [← integral_add i4 i5]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [dot_add_right, dot_smul, dot_smul, dot_smul]
    ring
  have eA : ∫ x in (Ω : Set (Fin n → ℝ)), S (w.value x) *
      dot (a x (WithLp.ofLp (w.grad x)) - g x) (fun i => fderiv ℝ ψ x (Pi.single i 1)) =
      (∫ x in (Ω : Set (Fin n → ℝ)), S (w.value x) * dot (a x (WithLp.ofLp (w.grad x)))
        (fun i => fderiv ℝ ψ x (Pi.single i 1))) -
      ∫ x in (Ω : Set (Fin n → ℝ)), S (w.value x) *
        dot (g x) (fun i => fderiv ℝ ψ x (Pi.single i 1)) := by
    rw [← integral_sub hI2 i4]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [dot_sub_left]
    ring
  have eP : ∫ x in (Ω : Set (Fin n → ℝ)), (ρP x : ℝ) * (ψ x * S (w.value x)) =
      ∫ x in (Ω : Set (Fin n → ℝ)), (ρP x : ℝ) * (S (w.value x) * ψ x) :=
    integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  -- the two comparisons
  have c1 : (∫ x in (Ω : Set (Fin n → ℝ)), deriv S (w.value x) * ψ x *
        dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x))) -
      (∫ x in (Ω : Set (Fin n → ℝ)), deriv S (w.value x) * ψ x *
        dot (g x) (WithLp.ofLp (w.grad x))) ≤
      (∫ x in (Ω : Set (Fin n → ℝ)), deriv θ (w.value x) * χ x *
          (dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)) -
            dot (g x) (WithLp.ofLp (w.grad x)) + Eg x)) +
      ∫ x in (Ω : Set (Fin n → ℝ)), ψ x * Eg x := by
    rw [← integral_sub hI1 i5, ← integral_add i6 i7]
    refine integral_mono_ae (hI1.sub i5) (i6.add i7) ?_
    filter_upwards [hY] with x hx
    have hYx := hx (WithLp.ofLp (w.grad x))
    set Yx := dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)) -
      dot (g x) (WithLp.ofLp (w.grad x)) + Eg x with hYdef
    have h1 : 0 ≤ (deriv θ (w.value x) - deriv S (w.value x)) * (ψ x * Yx) :=
      mul_nonneg (sub_nonneg.2 (hSd _)) (mul_nonneg (hψ0 x) hYx)
    have h2 : 0 ≤ deriv θ (w.value x) * ((χ x - ψ x) * Yx) :=
      mul_nonneg (hθd _).1 (mul_nonneg (sub_nonneg.2 (hψχ x)) hYx)
    have h3 : 0 ≤ (1 + deriv S (w.value x)) * (ψ x * Eg x) :=
      mul_nonneg (by linarith [(abs_le.1 (hSd1 (w.value x))).1])
        (mul_nonneg (hψ0 x) (hEg0 x))
    have e : deriv S (w.value x) * ψ x *
        dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)) -
        deriv S (w.value x) * ψ x * dot (g x) (WithLp.ofLp (w.grad x)) =
        deriv S (w.value x) * ψ x * Yx - deriv S (w.value x) * ψ x * Eg x := by
      rw [hYdef]
      ring
    rw [e]
    nlinarith [h1, h2, h3]
  have c2 : ∫ x in (Ω : Set (Fin n → ℝ)), (ρM x : ℝ) * (S (w.value x) * ψ x) ≤
      ∫ x in (Ω : Set (Fin n → ℝ)), (ρM x : ℝ) * ψ x := by
    refine integral_mono i3 i8 fun x => ?_
    simp only
    have h1 := (hSb (w.value x)).2
    have h2 := hψ0 x
    have h3 : (0 : ℝ) ≤ ρM x := (ρM x).2
    nlinarith [mul_nonneg h3 h2]
  rw [eP, eA]
  have := hE
  rw [eF, eG] at this
  linarith

/-- The bad mass of one approximant: `∫_{w < M} ρP ≤ ∫ ρP (1 - ψ) + X(L) + X(L+1) + ∫ ψ E_g +
∫ S(w) (a(x, Dw) - g)·Dψ - ∫ fj S(w) ψ + ∫ ρM ψ`, where `X(L)` is the right side of `DE1_tail_le`
(split `1_{w<M} ≤ (1 - ψ) + χ (-θ_L(w)) + ψ S(w)`, then `DE1_tail_le` at `L` and `L + 1` and
`DE1_mid_le`). -/
theorem DE1_bad_le {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {Λ : ℝ} {k₀ : (Fin n → ℝ) → ℝ}
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      ∀ z : Fin n → ℝ, len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1)))
    {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    {Eg : (Fin n → ℝ) → ℝ} (hEg : Integrable Eg (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hEg0 : ∀ x, 0 ≤ Eg x)
    (hY : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ z : Fin n → ℝ,
      0 ≤ dot (a x z) z - dot (g x) z + Eg x)
    {fj : (Fin n → ℝ) → ℝ} (hfj : Integrable fj (volume.restrict (Ω : Set (Fin n → ℝ))))
    {ρP ρM : (Fin n → ℝ) → NNReal}
    (hρP : Integrable (fun x => (ρP x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hρM : Integrable (fun x => (ρM x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (w : SobolevSpace Ω p)
    (hw : ∀ z : SobolevSpace Ω p, z ∈ zeroTraceSubspace Ω p →
      Integrable (fun x => dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (z.grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (z.grad x)) =
        (∫ x in (Ω : Set (Fin n → ℝ)), (fj x + (ρP x : ℝ) - (ρM x : ℝ)) * z.value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (WithLp.ofLp (z.grad x)))
    (hT : ∀ (k : ℝ) (hk : 0 < k), ∃ v : SobolevSpace Ω p, v ∈ zeroTraceSubspace Ω p ∧
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (w.value x)))
    {χ : (Fin n → ℝ) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ (Ω : Set (Fin n → ℝ))) (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    {ψ : (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ (Ω : Set (Fin n → ℝ))) (hψ01 : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1)
    (hψχ : ∀ x, ψ x ≤ χ x) {L M : ℝ} (hL : 0 ≤ L) (hM : 0 < M) :
    ∫ x in (Ω : Set (Fin n → ℝ)), {x | w.value x < M}.indicator (fun x => (ρP x : ℝ)) x ≤
      (∫ x in (Ω : Set (Fin n → ℝ)), (ρP x : ℝ) * (1 - ψ x)) +
      ((∫ x in (Ω : Set (Fin n → ℝ)), fj x * (max (-1) (min 0 (w.value x + L)) * χ x)) +
        (∫ x in (Ω : Set (Fin n → ℝ)), (ρM x : ℝ) * χ x) +
        (∫ x in (Ω : Set (Fin n → ℝ)), max (-1) (min 0 (w.value x + L)) *
          dot (g x - a x (WithLp.ofLp (w.grad x))) (fun i => fderiv ℝ χ x (Pi.single i 1))) +
        ∫ x in (Ω : Set (Fin n → ℝ)), max 0 (min 1 (1 - L - w.value x)) * Eg x) +
      ((∫ x in (Ω : Set (Fin n → ℝ)), fj x * (max (-1) (min 0 (w.value x + (L + 1))) * χ x)) +
        (∫ x in (Ω : Set (Fin n → ℝ)), (ρM x : ℝ) * χ x) +
        (∫ x in (Ω : Set (Fin n → ℝ)), max (-1) (min 0 (w.value x + (L + 1))) *
          dot (g x - a x (WithLp.ofLp (w.grad x))) (fun i => fderiv ℝ χ x (Pi.single i 1))) +
        ∫ x in (Ω : Set (Fin n → ℝ)), max 0 (min 1 (1 - (L + 1) - w.value x)) * Eg x) +
      (∫ x in (Ω : Set (Fin n → ℝ)), ψ x * Eg x) +
      (∫ x in (Ω : Set (Fin n → ℝ)),
        max 0 (min (min 1 (w.value x + L + 2)) (M + 1 - w.value x)) *
          dot (a x (WithLp.ofLp (w.grad x)) - g x) (fun i => fderiv ℝ ψ x (Pi.single i 1))) -
      (∫ x in (Ω : Set (Fin n → ℝ)), fj x *
        (max 0 (min (min 1 (w.value x + L + 2)) (M + 1 - w.value x)) * ψ x)) +
      ∫ x in (Ω : Set (Fin n → ℝ)), (ρM x : ℝ) * ψ x := by
  have hT1 := DE1_tail_le hΩ hp ha hk₀ hgrow hg hEg hEg0 hfj hρP hρM w hw hT hχ hχc hχs hχ01 hL
  have hT2 := DE1_tail_le hΩ hp ha hk₀ hgrow hg hEg hEg0 hfj hρP hρM w hw hT hχ hχc hχs hχ01
    (show (0 : ℝ) ≤ L + 1 by linarith)
  have hM2 := DE1_mid_le hΩ hp ha hk₀ hgrow hg hEg hEg0 hY hfj hρP hρM w hw hT hχ.continuous hχ01
    hψ hψc hψs (fun x => (hψ01 x).1) hψχ hL hM
  obtain ⟨-, -, hθb, -, hθm1, hθd, -⟩ := DE1_theta L
  obtain ⟨-, -, hθb', -, -, hθd', -⟩ := DE1_theta (L + 1)
  obtain ⟨-, hSb, hS1, -, -, -⟩ := DE1_scut hL hM
  -- the two nonnegative energy terms
  have n1 : 0 ≤ ∫ x in (Ω : Set (Fin n → ℝ)),
      deriv (fun t : ℝ => max (-1) (min 0 (t + L))) (w.value x) * χ x *
        (dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)) -
          dot (g x) (WithLp.ofLp (w.grad x)) + Eg x) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hY] with x hx
    exact mul_nonneg (mul_nonneg (hθd _).1 (hχ01 x).1) (hx _)
  have n2 : 0 ≤ ∫ x in (Ω : Set (Fin n → ℝ)), (ρP x : ℝ) *
      (χ x * -max (-1) (min 0 (w.value x + (L + 1)))) := by
    refine integral_nonneg fun x => mul_nonneg (ρP x).2 (mul_nonneg (hχ01 x).1 ?_)
    linarith [(hθb' (w.value x)).2]
  -- the splitting of the bad set
  have hwm : AEStronglyMeasurable (fun x => w.value x) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    Lp.aestronglyMeasurable _
  have hψm : AEStronglyMeasurable ψ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hψ.continuous.aestronglyMeasurable
  have hχm : AEStronglyMeasurable χ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hχ.continuous.aestronglyMeasurable
  have hθc : Continuous (fun t : ℝ => max (-1) (min 0 (t + L))) :=
    continuous_const.max (continuous_const.min (continuous_id.add continuous_const))
  have hSc : Continuous (fun t : ℝ => max 0 (min (min 1 (t + L + 2)) (M + 1 - t))) :=
    continuous_const.max ((continuous_const.min ((continuous_id.add continuous_const).add
      continuous_const)).min (continuous_const.sub continuous_id))
  have j1 : Integrable (fun x => (ρP x : ℝ) * (1 - ψ x)) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (DE1_integrable_bdd_mul hρP ((aestronglyMeasurable_const (b := (1 : ℝ))).sub hψm) (C := 1)
      (Eventually.of_forall fun x => by
        simp only [Pi.sub_apply]
        rw [abs_le]
        constructor <;> linarith [hψ01 x])).congr (Eventually.of_forall fun x => by
          simp only [Pi.sub_apply]; ring)
  have j2 : Integrable (fun x => (ρP x : ℝ) * (χ x * -max (-1) (min 0 (w.value x + L))))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (DE1_integrable_bdd_mul hρP (hχm.mul (hθc.comp_aestronglyMeasurable hwm).neg) (C := 1)
      (Eventually.of_forall fun x => by
        simp only [Pi.mul_apply, Pi.neg_apply]
        rw [abs_mul, abs_neg]
        have h1 : |χ x| ≤ 1 := abs_le.2 ⟨by linarith [hχ01 x], (hχ01 x).2⟩
        have h2 : |max (-1) (min 0 (w.value x + L))| ≤ 1 :=
          abs_le.2 ⟨(hθb _).1, by linarith [(hθb (w.value x)).2]⟩
        nlinarith [abs_nonneg (χ x), abs_nonneg (max (-1) (min 0 (w.value x + L)))])).congr
      (Eventually.of_forall fun x => by
        simp only [Pi.mul_apply, Pi.neg_apply]; ring)
  have j3 : Integrable (fun x => (ρP x : ℝ) *
      (ψ x * max 0 (min (min 1 (w.value x + L + 2)) (M + 1 - w.value x))))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (DE1_integrable_bdd_mul hρP (hψm.mul (hSc.comp_aestronglyMeasurable hwm)) (C := 1)
      (Eventually.of_forall fun x => by
        simp only [Pi.mul_apply]
        rw [abs_mul, abs_of_nonneg (hψ01 x).1, abs_of_nonneg (hSb _).1]
        nlinarith [hψ01 x, hSb (w.value x)])).congr
      (Eventually.of_forall fun x => by
        simp only [Pi.mul_apply]; ring)
  have hind : ∫ x in (Ω : Set (Fin n → ℝ)), {x | w.value x < M}.indicator (fun x => (ρP x : ℝ)) x ≤
      (∫ x in (Ω : Set (Fin n → ℝ)), (ρP x : ℝ) * (1 - ψ x)) +
      (∫ x in (Ω : Set (Fin n → ℝ)), (ρP x : ℝ) * (χ x * -max (-1) (min 0 (w.value x + L)))) +
      ∫ x in (Ω : Set (Fin n → ℝ)), (ρP x : ℝ) *
        (ψ x * max 0 (min (min 1 (w.value x + L + 2)) (M + 1 - w.value x))) := by
    rw [← DE1_integral_add_add j1 j2 j3]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x =>
      Set.indicator_nonneg (fun x _ => (ρP x).2) x) (((j1.add j2).add j3).congr
        (Eventually.of_forall fun x => by simp only [Pi.add_apply]))
      (Eventually.of_forall fun x => ?_)
    have h0 : (0 : ℝ) ≤ ρP x := (ρP x).2
    have hψ1 := hψ01 x
    have hχψ := hψχ x
    beta_reduce
    by_cases hx : w.value x < M
    · rw [Set.indicator_of_mem (show x ∈ {x | w.value x < M} from hx)]
      by_cases hx' : w.value x ≤ -L - 1
      · rw [hθm1 _ hx']
        have := (hSb (w.value x)).1
        nlinarith [mul_nonneg h0 (mul_nonneg hψ1.1 this)]
      · rw [hS1 _ (by linarith) hx.le]
        have := (hθb (w.value x)).2
        nlinarith [mul_nonneg h0 (mul_nonneg (hχ01 x).1 (neg_nonneg.2 this))]
    · rw [Set.indicator_of_notMem (show x ∉ {x | w.value x < M} from hx)]
      have := (hθb (w.value x)).2
      have := (hSb (w.value x)).1
      nlinarith [mul_nonneg h0 (sub_nonneg.2 hψ1.2),
        mul_nonneg h0 (mul_nonneg (hχ01 x).1 (neg_nonneg.2 ‹max (-1) (min 0 (w.value x + L)) ≤ 0›)),
        mul_nonneg h0 (mul_nonneg hψ1.1 this)]
  linarith

end PLaplace.DMOP

end
