/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.ApproximateData
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.AwayCarrierEnergy
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.NearCarrierEnergy
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
public import LeanPool.SolaUnique.Library.Common.Sobolev.Truncation

/-!
# The energy limsup

Combine the estimates near and away from the carriers, then send the
cutoff errors to zero to bound the total truncated energy.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.DMOP

open scoped ContDiff

/-- A continuous `φ` with values in `[0, 1]` vanishing on `K` has `∫ φ dμ ≤ μ(Kᶜ)`. -/
theorem DE1_int_carrier_le {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (μ : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)) {K : Set (Fin n → ℝ)} (hK : IsClosed K)
    {φ : (Fin n → ℝ) → ℝ} (hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (hφK : ∀ x ∈ K, φ x = 0)
    {η : ℝ} (hη : 0 ≤ η)
    (hμ : (μ : Measure ↥(Problem.dirichlet.carrier Ω)) (Subtype.val ⁻¹' K)ᶜ ≤ ENNReal.ofReal η) :
    ∫ x, φ (x : Fin n → ℝ) ∂(μ : Measure ↥(Problem.dirichlet.carrier Ω)) ≤ η := by
  have hs : MeasurableSet (Subtype.val ⁻¹' K : Set ↥(Problem.dirichlet.carrier Ω))ᶜ :=
    (hK.measurableSet.preimage measurable_subtypeVal).compl
  calc ∫ x, φ (x : Fin n → ℝ) ∂(μ : Measure ↥(Problem.dirichlet.carrier Ω))
      ≤ ∫ x, (Subtype.val ⁻¹' K : Set ↥(Problem.dirichlet.carrier Ω))ᶜ.indicator 1 x
          ∂(μ : Measure ↥(Problem.dirichlet.carrier Ω)) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x => (hφ01 _).1)
          ((integrable_const (1 : ℝ)).indicator hs) (Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ (Subtype.val ⁻¹' K : Set ↥(Problem.dirichlet.carrier Ω))ᶜ
        · rw [Set.indicator_of_mem hx]
          exact (hφ01 _).2
        · rw [Set.indicator_of_notMem hx]
          rw [Set.mem_compl_iff, not_not] at hx
          exact (hφK _ hx).le
    _ = ((μ : Measure ↥(Problem.dirichlet.carrier Ω))
          (Subtype.val ⁻¹' K : Set ↥(Problem.dirichlet.carrier Ω))ᶜ).toReal := by
        rw [integral_indicator_one hs, measureReal_def]
    _ ≤ η := ENNReal.toReal_le_of_le_ofReal hη hμ

/-- Weak convergence of the truncated gradients tested with `φ g`: `∫ φ g·Dv_j → ∫ φ g·DV`. -/
theorem DE1_lim_gpair {n : ℕ} (hn : 2 ≤ n) {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    {w : ℕ → SobolevSpace Ω p} {C : ℝ} {u : (Fin n → ℝ) → ℝ}
    (hu : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (w j).value x) atTop (𝓝 (u x)))
    {M : ℝ} (hM0 : 0 < M)
    (v : ℕ → SobolevSpace Ω p) (hv0 : ∀ j, v j ∈ zeroTraceSubspace Ω p)
    (hvv : ∀ j, (v j).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      (fun x => trunc M hM0 ((w j).value x)))
    (hvb : ∀ j, ‖(v j).grad‖ ^ p ≤ C * M)
    (V : SobolevSpace Ω p)
    (hVv : V.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc M hM0 (u x)))
    {φ : (Fin n → ℝ) → ℝ} (hφ : Continuous φ) (hφb : ∀ x, |φ x| ≤ 1) :
    Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)), φ x *
      dot (g x) (WithLp.ofLp ((v j).grad x))) atTop
      (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)), φ x * dot (g x) (WithLp.ofLp (V.grad x)))) := by
  have hp0 : 0 < p := by linarith
  have hgl : MemLp (fun x => len (g x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    have hE' := (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp_memLp' hg
    exact hE'.norm.ae_eq (Eventually.of_forall fun x => by
      simp only
      rw [norm_ofLp_eq_len]
      rfl)
  obtain ⟨K0, hK0, hK⟩ := DE1_norm_le_grad (by omega : 1 ≤ n) Ω hΩ p
  have hgb : ∀ j, ‖(v j).grad‖ ≤ (C * M) ^ (1 / p) := fun j => by
    have hCM : 0 ≤ C * M := (Real.rpow_nonneg (norm_nonneg _) _).trans (hvb j)
    calc ‖(v j).grad‖ = (‖(v j).grad‖ ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
      _ ≤ (C * M) ^ (1 / p) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) (hvb j) (by positivity)
  have hvn : ∀ j, ‖v j‖ ≤ K0 * (C * M) ^ (1 / p) := fun j =>
    (hK ⟨v j, hv0 j⟩).trans (mul_le_mul_of_nonneg_left (hgb j) hK0.le)
  have hvc : ∀ j, ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), |(v j).value x| ≤ M :=
    fun j => (hvv j).mono fun x hx => by
      rw [hx]
      exact (abs_trunc_le_both M hM0 _).2
  have hvl : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (v j).value x) atTop (𝓝 (V.value x)) := by
    filter_upwards [hu, ae_all_iff.2 hvv, hVv] with x h1 h2 h3
    rw [h3]
    simp only [h2]
    exact ((continuous_trunc M hM0).tendsto _).comp h1
  have hAm : AEStronglyMeasurable (fun x => φ x • g x)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hφ.aestronglyMeasurable.smul hg.aestronglyMeasurable
  have hA : MemLp (fun x => len (φ x • g x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hgl.of_le (DE1_continuous_len.comp_aestronglyMeasurable hAm)
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (len_nonneg _), Real.norm_of_nonneg (len_nonneg _),
          DE1_len_smul]
        exact (mul_le_of_le_one_left (len_nonneg _) (hφb x)))
  have h := DE1_tendsto_grad_pairing hΩ hp hAm hA v hv0 V hvn hvc hvl
  simp only [DE1_dot_smul_left] at h
  exact h

/-- One index of the energy limsup: `∫ a(x, Dv)·Dv = ∫ (1 - Ψ) a(x, Dw)·Dv + ∫ Ψ a(x, Dw)·Dv`, the
second part at most `∫ ψa Y_M + ∫ ψb Y_M + ∫ Ψ g·Dv` (`Ψ ≤ ψa + ψb`, `Y ≥ 0`, `E_g ≥ 0`), and the
bounds of the parts give `∫ a(x, Dv)·Dv ≤ ∫ a(x, DV)·DV + ε`. -/
theorem DE1_energy_step {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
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
    (hpos : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ z : Fin n → ℝ, 0 ≤ dot (a x z) z)
    {fj : (Fin n → ℝ) → ℝ} {ρP ρM : (Fin n → ℝ) → NNReal}
    (w : SobolevSpace Ω p) (hw0 : w ∈ zeroTraceSubspace Ω p)
    (hw : ∀ z : SobolevSpace Ω p, z ∈ zeroTraceSubspace Ω p →
      Integrable (fun x => dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (z.grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (z.grad x)) =
        (∫ x in (Ω : Set (Fin n → ℝ)), (fj x + (ρP x : ℝ) - (ρM x : ℝ)) * z.value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (WithLp.ofLp (z.grad x)))
    (v : SobolevSpace Ω p) (hv0 : v ∈ zeroTraceSubspace Ω p) {M : ℝ}
    (hvg : ⇑v.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      (fun x => if |w.value x| < M then w.grad x else 0))
    (V : SobolevSpace Ω p) {Ψ : (Fin n → ℝ) → ℝ} (hΨ : Continuous Ψ)
    (hΨ01 : ∀ x, 0 ≤ Ψ x ∧ Ψ x ≤ 1) {ψa : (Fin n → ℝ) → ℝ} (hψa : Continuous ψa)
    (hψa01 : ∀ x, 0 ≤ ψa x ∧ ψa x ≤ 1) {ψb : (Fin n → ℝ) → ℝ} (hψb : Continuous ψb)
    (hψb01 : ∀ x, 0 ≤ ψb x ∧ ψb x ≤ 1) (hΨle : ∀ x, Ψ x ≤ ψa x + ψb x) (hM0 : 0 < M)
    {η ε : ℝ} (hη : 0 < η) (hηε : η * (40 * M + 10) = ε)
    {μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)}
    (h1 : ∫ x in (Ω : Set (Fin n → ℝ)), (1 - Ψ x) *
        dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (v.grad x)) ≤
      (∫ x in (Ω : Set (Fin n → ℝ)), (1 - Ψ x) *
        dot (a x (WithLp.ofLp (V.grad x))) (WithLp.ofLp (V.grad x))) +
      8 * M * ((∫ x, (1 - Ψ (x : Fin n → ℝ)) ∂(μp : Measure ↥(Problem.dirichlet.carrier Ω))) +
        ∫ x, (1 - Ψ (x : Fin n → ℝ)) ∂(μm : Measure ↥(Problem.dirichlet.carrier Ω))) + η)
    (h2 : ∫ x in (Ω : Set (Fin n → ℝ)), ψa x *
      (if |w.value x| < M then
        dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)) -
          dot (g x) (WithLp.ofLp (w.grad x)) + Eg x else 0) ≤ (6 * M + 2) * η)
    (h3 : ∫ x in (Ω : Set (Fin n → ℝ)), ψb x *
      (if |w.value x| < M then
        dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)) -
          dot (g x) (WithLp.ofLp (w.grad x)) + Eg x else 0) ≤ (6 * M + 2) * η)
    (h4 : ∫ x in (Ω : Set (Fin n → ℝ)), Ψ x * dot (g x) (WithLp.ofLp (v.grad x)) <
      (∫ x in (Ω : Set (Fin n → ℝ)), Ψ x * dot (g x) (WithLp.ofLp (V.grad x))) + η)
    (hgΨ : |∫ x in (Ω : Set (Fin n → ℝ)), Ψ x * dot (g x) (WithLp.ofLp (V.grad x))| < η)
    (hμp1 : ∫ x, (1 - Ψ (x : Fin n → ℝ)) ∂(μp : Measure ↥(Problem.dirichlet.carrier Ω)) ≤ η)
    (hμm1 : ∫ x, (1 - Ψ (x : Fin n → ℝ)) ∂(μm : Measure ↥(Problem.dirichlet.carrier Ω)) ≤ η) :
    ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (v.grad x))) (WithLp.ofLp (v.grad x)) ≤
      (∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (V.grad x)))
        (WithLp.ofLp (V.grad x))) + ε := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hdot0 : ∀ ξ : Fin n → ℝ, dot ξ 0 = 0 := fun ξ => by simp [dot]
  have hΨb : ∀ x, |Ψ x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [(hΨ01 x).1], (hΨ01 x).2⟩
  have hΨb' : ∀ x, |1 - Ψ x| ≤ 1 := fun x =>
    abs_le.2 ⟨by linarith [(hΨ01 x).2], by linarith [(hΨ01 x).1]⟩
  have hDwp : MemLp (fun x => WithLp.ofLp (w.grad x)) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    ((EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp' (Lp.memLp w.grad)).ae_eq
      (Eventually.of_forall fun x => rfl)
  have hDvp : MemLp (fun x => WithLp.ofLp (v.grad x)) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    ((EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp' (Lp.memLp v.grad)).ae_eq
      (Eventually.of_forall fun x => rfl)
  have hvg' : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), WithLp.ofLp (v.grad x) =
      if |w.value x| < M then WithLp.ofLp (w.grad x) else 0 := by
    filter_upwards [hvg] with x hx
    rw [hx]
    split_ifs <;> rfl
  have Iav := (hw v hv0).1
  have I1 : Integrable (fun x => (1 - Ψ x) *
      dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (v.grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    DE1_integrable_bdd_mul Iav (continuous_const.sub hΨ).aestronglyMeasurable
      (Eventually.of_forall hΨb')
  have I2 : Integrable (fun x => Ψ x *
      dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (v.grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    DE1_integrable_bdd_mul Iav hΨ.aestronglyMeasurable (Eventually.of_forall hΨb)
  have he : ∫ x in (Ω : Set (Fin n → ℝ)),
      dot (a x (WithLp.ofLp (v.grad x))) (WithLp.ofLp (v.grad x)) =
      (∫ x in (Ω : Set (Fin n → ℝ)), (1 - Ψ x) *
        dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (v.grad x))) +
      ∫ x in (Ω : Set (Fin n → ℝ)), Ψ x *
        dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (v.grad x)) := by
    rw [← integral_add I1 I2]
    refine integral_congr_ae ?_
    filter_upwards [hvg'] with x hx
    change dot (a x (WithLp.ofLp (v.grad x))) (WithLp.ofLp (v.grad x)) =
      (1 - Ψ x) * dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (v.grad x)) +
        Ψ x * dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (v.grad x))
    rw [hx]
    by_cases h : |w.value x| < M
    · simp only [h, ↓reduceIte]
      ring
    · simp only [h, ↓reduceIte, hdot0]
      ring
  -- the near part
  have hYi : Integrable (fun x => dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)) -
      dot (g x) (WithLp.ofLp (w.grad x)) + Eg x) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    ((hw w hw0).1.sub (DE1_integrable_dot hp hg hDwp)).add hEg
  have hset : MeasurableSet {x | |w.value x| < M} :=
    measurableSet_lt (continuous_abs.measurable.comp (Lp.stronglyMeasurable w.value).measurable)
      measurable_const
  have Iy : Integrable (fun x => if |w.value x| < M then
      dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)) -
        dot (g x) (WithLp.ofLp (w.grad x)) + Eg x else 0)
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    refine (hYi.indicator hset).congr (Eventually.of_forall fun x => ?_)
    by_cases h : |w.value x| < M
    · rw [Set.indicator_of_mem (show x ∈ {x | |w.value x| < M} from h)]
      simp only [h, ↓reduceIte]
    · rw [Set.indicator_of_notMem (show x ∉ {x | |w.value x| < M} from h)]
      simp only [h, ↓reduceIte]
  have Ia : Integrable (fun x => ψa x * (if |w.value x| < M then
      dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)) -
        dot (g x) (WithLp.ofLp (w.grad x)) + Eg x else 0))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    DE1_integrable_bdd_mul Iy hψa.aestronglyMeasurable
      (Eventually.of_forall fun x => abs_le.2 ⟨by linarith [(hψa01 x).1], (hψa01 x).2⟩)
  have Ib : Integrable (fun x => ψb x * (if |w.value x| < M then
      dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)) -
        dot (g x) (WithLp.ofLp (w.grad x)) + Eg x else 0))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    DE1_integrable_bdd_mul Iy hψb.aestronglyMeasurable
      (Eventually.of_forall fun x => abs_le.2 ⟨by linarith [(hψb01 x).1], (hψb01 x).2⟩)
  have Ig : Integrable (fun x => Ψ x * dot (g x) (WithLp.ofLp (v.grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    DE1_integrable_bdd_mul (DE1_integrable_dot hp hg hDvp) hΨ.aestronglyMeasurable
      (Eventually.of_forall hΨb)
  have hnear : ∫ x in (Ω : Set (Fin n → ℝ)), Ψ x *
      dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (v.grad x)) ≤
      (∫ x in (Ω : Set (Fin n → ℝ)), ψa x * (if |w.value x| < M then
        dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)) -
          dot (g x) (WithLp.ofLp (w.grad x)) + Eg x else 0)) +
      (∫ x in (Ω : Set (Fin n → ℝ)), ψb x * (if |w.value x| < M then
        dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)) -
          dot (g x) (WithLp.ofLp (w.grad x)) + Eg x else 0)) +
      ∫ x in (Ω : Set (Fin n → ℝ)), Ψ x * dot (g x) (WithLp.ofLp (v.grad x)) := by
    rw [← DE1_integral_add_add Ia Ib Ig]
    refine integral_mono_ae I2 ((Ia.add Ib).add Ig) ?_
    filter_upwards [hvg', hY] with x hx hYx
    change Ψ x * dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (v.grad x)) ≤
      ψa x * (if |w.value x| < M then
        dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)) -
          dot (g x) (WithLp.ofLp (w.grad x)) + Eg x else 0) +
      ψb x * (if |w.value x| < M then
        dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)) -
          dot (g x) (WithLp.ofLp (w.grad x)) + Eg x else 0) +
      Ψ x * dot (g x) (WithLp.ofLp (v.grad x))
    rw [hx]
    by_cases h : |w.value x| < M
    · simp only [h, ↓reduceIte]
      have e1 := mul_le_mul_of_nonneg_right (hΨle x) (hYx (WithLp.ofLp (w.grad x)))
      have e2 := mul_nonneg (hΨ01 x).1 (hEg0 x)
      nlinarith
    · simp only [h, ↓reduceIte, hdot0, mul_zero, add_zero, le_refl]
  -- the away part against the full energy
  have Ie := DE1_integrable_dot_flux hp ha hk₀ hgrow V
  have Ie' : Integrable (fun x => (1 - Ψ x) *
      dot (a x (WithLp.ofLp (V.grad x))) (WithLp.ofLp (V.grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    DE1_integrable_bdd_mul Ie (continuous_const.sub hΨ).aestronglyMeasurable
      (Eventually.of_forall hΨb')
  have hee : ∫ x in (Ω : Set (Fin n → ℝ)), (1 - Ψ x) *
      dot (a x (WithLp.ofLp (V.grad x))) (WithLp.ofLp (V.grad x)) ≤
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (V.grad x))) (WithLp.ofLp (V.grad x)) :=
    integral_mono_ae Ie' Ie (hpos.mono fun x hx => by
      have := hx (WithLp.ofLp (V.grad x))
      nlinarith [(hΨ01 x).1])
  have hM8 : (0 : ℝ) ≤ 8 * M := by linarith
  have hb := mul_le_mul_of_nonneg_left (add_le_add hμp1 hμm1) hM8
  have hga := le_abs_self (∫ x in (Ω : Set (Fin n → ℝ)),
    Ψ x * dot (g x) (WithLp.ofLp (V.grad x)))
  have hMη : 0 ≤ M * η := mul_nonneg hM0.le hη.le
  rw [he]
  nlinarith

section EnergyLimsup

variable {n : ℕ} (hn : 2 ≤ n) {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (hpn : p ≤ (n : ℝ)) {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) {k₀ : (Fin n → ℝ) → ℝ}
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hcoer : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ z : Fin n → ℝ,
      ν * len z ^ p ≤ dot (a x z) z)
    (hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      ∀ z : Fin n → ℝ, len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1)))
    {f : (Fin n → ℝ) → ℝ} (hf : Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))))
    {fj : ℕ → (Fin n → ℝ) → ℝ}
    (hfjm : ∀ j, AEStronglyMeasurable (fj j) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hfjle : ∀ j x, |fj j x| ≤ |f x|)
    (hfjlim : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => fj j x) atTop (𝓝 (f x)))
    {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    {μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)}
    {ρP ρM : ℕ → (Fin n → ℝ) → NNReal} (hρPm : ∀ j, Measurable (ρP j))
    (hρMm : ∀ j, Measurable (ρM j))
    (hiP : ∀ j, Integrable (fun x => (ρP j x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hiM : ∀ j, Integrable (fun x => (ρM j x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hP : Tendsto (fun j => de1DensityMeasure (ρP j) (hiP j)) atTop (𝓝 μp))
    (hM : Tendsto (fun j => de1DensityMeasure (ρM j) (hiM j)) atTop (𝓝 μm))
    {w : ℕ → SobolevSpace Ω p} (hw0 : ∀ j, w j ∈ zeroTraceSubspace Ω p)
    (hw : ∀ j (z : SobolevSpace Ω p), z ∈ zeroTraceSubspace Ω p →
      Integrable (fun x => dot (a x (WithLp.ofLp ((w j).grad x))) (WithLp.ofLp (z.grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (a x (WithLp.ofLp ((w j).grad x))) (WithLp.ofLp (z.grad x)) =
        (∫ x in (Ω : Set (Fin n → ℝ)), (fj j x + (ρP j x : ℝ) - (ρM j x : ℝ)) * z.value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (WithLp.ofLp (z.grad x)))
    {C : ℝ}
    (hC : ∀ j (k : ℝ) (hk : 0 < k), ∃ v : SobolevSpace Ω p, v ∈ zeroTraceSubspace Ω p ∧
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk ((w j).value x)) ∧
      ⇑v.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => if |(w j).value x| < k then (w j).grad x else 0) ∧
      ‖v.grad‖ ^ p ≤ C * k)
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (w j).value x) atTop (𝓝 (u x)))
    (hG : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => WithLp.ofLp ((w j).grad x)) atTop (𝓝 (G x)))

include hn hΩ hp hpn ha hν hΛ hk₀ hcoer hgrow hf hfjm hfjle hfjlim hg hρPm hρMm hiP hiM hP hM hw0
  hw hC hu hG

/-- The energy limsup of the truncations: `limsup ∫ a(x, Dv_j)·Dv_j ≤ ∫ a(x, DV)·DV`, `v_j = T_M
w_j`,
`V = T_M u`. With cutoffs `ψ⁺, ψ⁻` at compact polar carriers of `μp, μm` and
`Ψ = ψ⁺ + ψ⁻ - ψ⁺ψ⁻`: near the carriers the energy is small (`DE1_near_lim`, `DE1_near_neg`, and
`∫ Ψ g·Dv_j → ∫ Ψ g·DV`, small), and away from them `DE1_away_le`. -/
theorem DE1_energy_limsup
    (hUg : ∀ k : ℝ, 0 < k → ∃ V : SobolevSpace Ω p, (fun x => WithLp.ofLp (V.grad x))
      =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] {x | |u x| < k}.indicator G)
    (hcarP : ∀ η : ℝ, 0 < η → ∃ K : Set (Fin n → ℝ), IsCompact K ∧
      K ⊆ (Ω : Set (Fin n → ℝ)) ∧ IsPolar p K ∧
      (μp : Measure ↥(Problem.dirichlet.carrier Ω)) (Subtype.val ⁻¹' K)ᶜ ≤ ENNReal.ofReal η ∧
      ∃ V : Set (Fin n → ℝ), IsOpen V ∧ K ⊆ V ∧
        (μm : Measure ↥(Problem.dirichlet.carrier Ω)) (Subtype.val ⁻¹' V) ≤ ENNReal.ofReal η)
    (hcarM : ∀ η : ℝ, 0 < η → ∃ K : Set (Fin n → ℝ), IsCompact K ∧
      K ⊆ (Ω : Set (Fin n → ℝ)) ∧ IsPolar p K ∧
      (μm : Measure ↥(Problem.dirichlet.carrier Ω)) (Subtype.val ⁻¹' K)ᶜ ≤ ENNReal.ofReal η ∧
      ∃ V : Set (Fin n → ℝ), IsOpen V ∧ K ⊆ V ∧
        (μp : Measure ↥(Problem.dirichlet.carrier Ω)) (Subtype.val ⁻¹' V) ≤ ENNReal.ofReal η)
    {M : ℝ} (hM0 : 0 < M)
    (v : ℕ → SobolevSpace Ω p) (hv0 : ∀ j, v j ∈ zeroTraceSubspace Ω p)
    (hvv : ∀ j, (v j).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      (fun x => trunc M hM0 ((w j).value x)))
    (hvg : ∀ j, ⇑(v j).grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      (fun x => if |(w j).value x| < M then (w j).grad x else 0))
    (hvb : ∀ j, ‖(v j).grad‖ ^ p ≤ C * M)
    (V : SobolevSpace Ω p) (hV0 : V ∈ zeroTraceSubspace Ω p)
    (hVv : V.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc M hM0 (u x)))
    (hVg : (fun x => WithLp.ofLp (V.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      {x | |u x| < M}.indicator G)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp ((v j).grad x)))
        (WithLp.ofLp ((v j).grad x)) ≤
      (∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (V.grad x)))
        (WithLp.ofLp (V.grad x))) + ε := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hn0 : 0 < n := by omega
  -- the Young correction `E_g = c |g|^{p'}`
  obtain ⟨cY, hcY0, hcY⟩ := DE1_young_eps hp hν
  set Eg : (Fin n → ℝ) → ℝ := fun x => cY * len (g x) ^ (p / (p - 1)) with hEgdef
  have hEg0 : ∀ x, 0 ≤ Eg x := fun x => mul_nonneg hcY0 (Real.rpow_nonneg (len_nonneg _) _)
  have hgl : MemLp (fun x => len (g x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    have hE := (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp_memLp' hg
    exact hE.norm.ae_eq (Eventually.of_forall fun x => by
      simp only
      rw [norm_ofLp_eq_len]
      rfl)
  have hEg : Integrable Eg (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    have h1 := hgl.integrable_norm_rpow (ENNReal.ofReal_pos.2 (by
      have : 0 < p - 1 := by linarith
      positivity)).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (by
      have : 0 < p - 1 := by linarith
      positivity)] at h1
    exact (h1.const_mul cY).congr (Eventually.of_forall fun x => by
      simp only [hEgdef, norm_len])
  have hY : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ z : Fin n → ℝ,
      0 ≤ dot (a x z) z - dot (g x) z + Eg x := by
    filter_upwards [hcoer] with x hx z
    have h1 := hx z
    have h2 := (abs_le.1 (abs_dot_le (g x) z)).2
    have h3 := hcY (len z) (len (g x)) (len_nonneg _) (len_nonneg _)
    simp only [hEgdef]
    nlinarith
  -- the scale `η`
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = ε / (40 * M + 10) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηdef]; positivity
  have hηε : η * (40 * M + 10) = ε := by
    rw [hηdef]
    field_simp
  -- the carriers and the cutoffs
  have hK0 : ∀ K : Set (Fin n → ℝ), IsPolar p K → (volume.restrict (Ω : Set (Fin n → ℝ))) K = 0 :=
    fun K hKp => measure_mono_null_ae (Eventually.of_forall fun _ h => h)
      (Measure.restrict_le_self.absolutelyContinuous (DE1_volume_eq_zero_of_isPolar hKp))
  obtain ⟨K₁, hK₁c, hK₁Ω, hK₁p, hK₁μ, V₁, hV₁o, hK₁V₁, hV₁μ⟩ := hcarP η hη
  obtain ⟨K₂, hK₂c, hK₂Ω, hK₂p, hK₂μ, V₂, hV₂o, hK₂V₂, hV₂μ⟩ := hcarM η hη
  obtain ⟨χ₁, hχ₁, hχ₁c, hχ₁s, hχ₁01, r₁, hr₁, hχ₁1⟩ :=
    DE1_exists_chi hK₁c (hV₁o.inter Ω.isOpen) (Set.subset_inter hK₁V₁ hK₁Ω)
  obtain ⟨χ₂, hχ₂, hχ₂c, hχ₂s, hχ₂01, r₂, hr₂, hχ₂1⟩ :=
    DE1_exists_chi hK₂c (hV₂o.inter Ω.isOpen) (Set.subset_inter hK₂V₂ hK₂Ω)
  have hr₁Ω : Metric.thickening r₁ K₁ ⊆ (Ω : Set (Fin n → ℝ)) := fun x hx =>
    (hχ₁s (subset_tsupport _ (by
      rw [Function.mem_support, hχ₁1 x hx]
      norm_num))).2
  have hr₂Ω : Metric.thickening r₂ K₂ ⊆ (Ω : Set (Fin n → ℝ)) := fun x hx =>
    (hχ₂s (subset_tsupport _ (by
      rw [Function.mem_support, hχ₂1 x hx]
      norm_num))).2
  obtain ⟨ψ₁, hψ₁⟩ := DE1_exists_psi hn0 hp hΩ hK₁c hK₁p hr₁ hr₁Ω
  obtain ⟨ψ₂, hψ₂⟩ := DE1_exists_psi hn0 hp hΩ hK₂c hK₂p hr₂ hr₂Ω
  obtain ⟨m₁, hm₁⟩ := DE1_near_lim hn hΩ hp hpn ha hΛ hk₀ hgrow hf hfjm hfjle hfjlim hg hEg hEg0
    hY hρMm hiP hiM hM hw hC hu hG hUg hM0 hη hK₁c hK₁p hV₁o hV₁μ hχ₁ hχ₁c hχ₁s hχ₁01 hr₁ hχ₁1
    hψ₁
  obtain ⟨m₂, hm₂⟩ := DE1_near_neg hn hΩ hp hpn ha hΛ hk₀ hgrow hf hfjm hfjle hfjlim hg hEg hEg0
    hY hρPm hiP hiM hP hw hC hu hG hUg hM0 hη hK₂c hK₂p hV₂o hV₂μ hχ₂ hχ₂c hχ₂s hχ₂01 hr₂ hχ₂1
    hψ₂
  -- the choice of `m`
  have hDVp : MemLp (fun x => WithLp.ofLp (V.grad x)) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    ((EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp' (Lp.memLp V.grad)).ae_eq
      (Eventually.of_forall fun x => rfl)
  have hgV : Integrable (fun x => |dot (g x) (WithLp.ofLp (V.grad x))|)
      (volume.restrict (Ω : Set (Fin n → ℝ))) := (DE1_integrable_dot hp hg hDVp).abs
  have hl1 := DE1_tendsto_psi_int hK₁c.isClosed (hK0 K₁ hK₁p) hr₁
    (fun m => (hψ₁ m).1.continuous) (fun m => (hψ₁ m).2.2.1) (fun m x => (hψ₁ m).2.2.2.1 x) hgV
  have hl2 := DE1_tendsto_psi_int hK₂c.isClosed (hK0 K₂ hK₂p) hr₂
    (fun m => (hψ₂ m).1.continuous) (fun m => (hψ₂ m).2.2.1) (fun m x => (hψ₂ m).2.2.2.1 x) hgV
  have hl := hl1.add hl2
  rw [add_zero] at hl
  obtain ⟨m, hmm, hml⟩ := ((eventually_ge_atTop (max m₁ m₂)).and
    (hl.eventually (gt_mem_nhds (a := η) hη))).exists
  -- the cutoff `Ψ = ψ₁ + ψ₂ - ψ₁ ψ₂`
  obtain ⟨hψa, hψac, hψas, hψa01, hψa1, -⟩ := hψ₁ m
  obtain ⟨hψb, hψbc, hψbs, hψb01, hψb1, -⟩ := hψ₂ m
  set ψa := ψ₁ m with hψadef
  set ψb := ψ₂ m with hψbdef
  obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : (Fin n → ℝ) → ℝ, Ψ = fun x => ψa x + ψb x - ψa x * ψb x :=
    ⟨_, rfl⟩
  have hΨ : ContDiff ℝ ∞ Ψ := by
    rw [hΨdef]
    exact (hψa.add hψb).sub (hψa.mul hψb)
  have hsupp : Function.support Ψ ⊆ Function.support ψa ∪ Function.support ψb := by
    intro x hx
    by_contra h
    rw [Set.mem_union, not_or, Function.mem_support, Function.mem_support, not_not,
      not_not] at h
    apply hx
    rw [hΨdef]
    change ψa x + ψb x - ψa x * ψb x = 0
    rw [h.1, h.2]
    ring
  have hts : tsupport Ψ ⊆ tsupport ψa ∪ tsupport ψb :=
    (closure_mono hsupp).trans closure_union.le
  have hΨc : HasCompactSupport Ψ :=
    (hψac.isCompact.union hψbc.isCompact).of_isClosed_subset (isClosed_tsupport _) hts
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by
    have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    linarith
  have hΨs : tsupport Ψ ⊆ (Ω : Set (Fin n → ℝ)) :=
    hts.trans (Set.union_subset
      (hψas.trans ((Metric.thickening_mono (div_le_self hr₁.le hm1) K₁).trans hr₁Ω))
      (hψbs.trans ((Metric.thickening_mono (div_le_self hr₂.le hm1) K₂).trans hr₂Ω)))
  have hΨx : ∀ x, Ψ x = ψa x + ψb x - ψa x * ψb x := fun x => by rw [hΨdef]
  have hΨ01 : ∀ x, 0 ≤ Ψ x ∧ Ψ x ≤ 1 := fun x => by
    rw [hΨx]
    have h1 := hψa01 x
    have h2 := hψb01 x
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 h1.2) (sub_nonneg.2 h2.2),
      mul_nonneg h1.1 (sub_nonneg.2 h2.2)]
  have hΨle : ∀ x, Ψ x ≤ ψa x + ψb x := fun x => by
    rw [hΨx]
    nlinarith [mul_nonneg (hψa01 x).1 (hψb01 x).1]
  have hΨb : ∀ x, |Ψ x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [(hΨ01 x).1], (hΨ01 x).2⟩
  have hΨm : AEStronglyMeasurable Ψ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hΨ.continuous.aestronglyMeasurable
  -- the masses of `1 - Ψ`
  have hμp1 : ∫ x, (1 - Ψ (x : Fin n → ℝ)) ∂(μp : Measure ↥(Problem.dirichlet.carrier Ω)) ≤ η :=
    DE1_int_carrier_le μp hK₁c.isClosed (φ := fun x => 1 - Ψ x)
      (fun x => ⟨by linarith [(hΨ01 x).2], by linarith [(hΨ01 x).1]⟩)
      (fun x hx => by
        rw [hΨx, hψa1 x hx]
        ring) hη.le hK₁μ
  have hμm1 : ∫ x, (1 - Ψ (x : Fin n → ℝ)) ∂(μm : Measure ↥(Problem.dirichlet.carrier Ω)) ≤ η :=
    DE1_int_carrier_le μm hK₂c.isClosed (φ := fun x => 1 - Ψ x)
      (fun x => ⟨by linarith [(hΨ01 x).2], by linarith [(hΨ01 x).1]⟩)
      (fun x hx => by
        rw [hΨx, hψb1 x hx]
        ring) hη.le hK₂μ
  -- `|∫ Ψ g·DV| < η`
  have hgΨ : |∫ x in (Ω : Set (Fin n → ℝ)), Ψ x * dot (g x) (WithLp.ofLp (V.grad x))| < η := by
    have i1 : Integrable (fun x => ψa x * |dot (g x) (WithLp.ofLp (V.grad x))|)
        (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      DE1_integrable_bdd_mul hgV hψa.continuous.aestronglyMeasurable
        (Eventually.of_forall fun x => abs_le.2 ⟨by linarith [(hψa01 x).1], (hψa01 x).2⟩)
    have i2 : Integrable (fun x => ψb x * |dot (g x) (WithLp.ofLp (V.grad x))|)
        (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      DE1_integrable_bdd_mul hgV hψb.continuous.aestronglyMeasurable
        (Eventually.of_forall fun x => abs_le.2 ⟨by linarith [(hψb01 x).1], (hψb01 x).2⟩)
    refine lt_of_le_of_lt ?_ hml
    refine (abs_integral_le_integral_abs).trans ?_
    rw [← integral_add i1 i2]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _) (i1.add i2)
      (Eventually.of_forall fun x => ?_)
    change |Ψ x * dot (g x) (WithLp.ofLp (V.grad x))| ≤
      ψa x * |dot (g x) (WithLp.ofLp (V.grad x))| + ψb x * |dot (g x) (WithLp.ofLp (V.grad x))|
    rw [abs_mul, abs_of_nonneg (hΨ01 x).1, ← add_mul]
    exact mul_le_mul_of_nonneg_right (hΨle x) (abs_nonneg _)
  -- the eventual bounds
  have hA := DE1_away_le hn hΩ hp hpn ha hΛ hk₀ hgrow hf hfjm hfjle hfjlim hg hEg hEg0 hY hρPm
    hρMm hiP hiM hP hM hw0 hw hC hu hG hUg hM0 v hv0 hvv hvb V hV0 hVv hVg hΨ hΨc hΨs hΨ01 hη
  have hN1 := hm₁ m (le_of_max_le_left hmm)
  have hN2 := hm₂ m (le_of_max_le_right hmm)
  have hgp := DE1_lim_gpair hn hΩ hp hg hu hM0 v hv0 hvv hvb V hVv hΨ.continuous hΨb
  have hgp' := hgp.eventually (gt_mem_nhds (a := (∫ x in (Ω : Set (Fin n → ℝ)),
    Ψ x * dot (g x) (WithLp.ofLp (V.grad x))) + η) (by linarith))
  have hpos : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ z : Fin n → ℝ,
      0 ≤ dot (a x z) z := hcoer.mono fun x hx z =>
    le_trans (mul_nonneg hν.le (Real.rpow_nonneg (len_nonneg _) _)) (hx z)
  filter_upwards [hA, hN1, hN2, hgp'] with j h1 h2 h3 h4
  exact DE1_energy_step hΩ hp ha hk₀ hgrow hg hEg hEg0 hY hpos (w j) (hw0 j) (hw j) (v j)
    (hv0 j) (hvg j) V hΨ.continuous hΨ01 hψa.continuous hψa01 hψb.continuous hψb01 hΨle hM0 hη
    hηε h1 h2 h3 h4 hgΨ hμp1 hμm1

end EnergyLimsup

end PLaplace.DMOP

end
