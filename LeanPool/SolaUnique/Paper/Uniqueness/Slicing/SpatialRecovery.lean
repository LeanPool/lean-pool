/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Uniqueness.Slicing.HeightDensity
public import Mathlib.MeasureTheory.VectorMeasure.Integral

import LeanPool.SolaUnique.Library.Measure.SignedRadon.SignedRiesz
import LeanPool.SolaUnique.Library.Measure.SignedRadon.Vague
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-! # Slicing: Spatial Recovery -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BoundedContinuousFunction CompactlySupported ZeroAtInfty

namespace PLaplace.Paper.lem_slicing

private theorem recover_positive {X ι : Type*} [MetricSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {l : Filter ι} [l.NeBot] (m : ι → FiniteMeasure X)
    (ψ : ℕ × ℕ → C_c(X, ℝ)) (ζ : ℕ → C_c(X, ℝ))
    (hψ : UniformlyDenseTests ψ) (hζ : CompactCutoffs ζ)
    (Θ : ℝ) (a : ℕ × ℕ → ℝ) (b : ℕ → ℝ)
    (hm : Tendsto (fun h => (m h : Measure X).real univ) l (𝓝 Θ))
    (ha : ∀ i, Tendsto (fun h => ∫ x, ψ i x ∂(m h : Measure X)) l (𝓝 (a i)))
    (hb : ∀ i, Tendsto (fun h => ∫ x, ζ i x ∂(m h : Measure X)) l (𝓝 (b i)))
    (hbΘ : Tendsto b atTop (𝓝 Θ)) :
    ∃ q : FiniteMeasure X, (q : Measure X).real univ = Θ ∧ Tendsto m l (𝓝 q) := by
  classical
  -- Uniform approximation and the mass bound extend convergence to all compact tests.
  have hΘ : 0 ≤ Θ := ge_of_tendsto' hm fun _ => ENNReal.toReal_nonneg
  let M := Θ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hmass : ∀ᶠ h in l, (m h : Measure X).real univ < M :=
    hm.eventually (gt_mem_nhds (lt_add_one Θ))
  have hclose (f g : C_c(X, ℝ)) {δ : ℝ} (hδ : 0 < δ)
      (hfg : ∀ x, |f x - g x| ≤ δ) :
      ∀ᶠ h in l, dist (∫ x, f x ∂(m h : Measure X)) (∫ x, g x ∂(m h : Measure X)) ≤ δ * M := by
    filter_upwards [hmass] with h hh
    rw [Real.dist_eq, ← integral_sub f.integrable g.integrable, ← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (f := fun x => f x - g x) (Eventually.of_forall
        (fun x =>
      by simpa only [Real.norm_eq_abs] using hfg x))).trans
      (mul_le_mul_of_nonneg_left hh.le hδ.le)
  have hcauchy (f : C_c(X, ℝ)) : Cauchy (l.map (fun h => ∫ x, f x ∂(m h : Measure X))) := by
    let f₀ : C₀(X, ℝ) := ⟨f.toContinuousMap, by
      apply tendsto_const_nhds.congr'
      rw [← coclosedCompact_eq_cocompact]
      exact (hasCompactSupport_iff_eventuallyEq.mp f.hasCompactSupport).symm⟩
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    have hδ : 0 < ε / (4 * M) := by positivity
    obtain ⟨i, hi⟩ := hψ f₀ _ hδ
    have happrox := (hclose f (ψ i) hδ hi).and (Metric.tendsto_nhds.mp (ha i) _ (show 0 < ε / 4
        by positivity))
    have hscale : ε / (4 * M) * M = ε / 4 := by field_simp
    simp only [hscale] at happrox
    let s : Set ι := {h | dist (∫ x, f x ∂(m h : Measure X)) (∫ x, ψ i x ∂(m h : Measure X)) ≤ ε
        / 4 ∧
      dist (∫ x, ψ i x ∂(m h : Measure X)) (a i) < ε / 4}
    refine ⟨(fun h => ∫ x, f x ∂(m h : Measure X)) '' s, ?_, ?_⟩
    · exact mem_map.mpr (mem_of_superset happrox (subset_preimage_image _ _))
    · rintro _ ⟨h, hh, rfl⟩ _ ⟨j, hj, rfl⟩
      have bound (z : ι) (hz : z ∈ s) :
          dist (∫ x, f x ∂(m z : Measure X)) (a i) < ε / 2 :=
        (dist_triangle _ (∫ x, ψ i x ∂(m z : Measure X)) _).trans_lt
          (by linarith [hz.1, hz.2])
      have hj' := bound j hj
      rw [dist_comm] at hj'
      exact (dist_triangle _ (a i) _).trans_lt (by linarith [bound h hh])
  choose L hL using fun f => cauchy_map_iff_exists_tendsto.mp (hcauchy f)
  let T : C_c(X, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := L
      map_add' := fun f g => by
        refine tendsto_nhds_unique (hL (f + g)) (((hL f).add (hL g)).congr fun h => ?_)
        rw [← integral_add f.integrable g.integrable]
        rfl
      map_smul' := fun c f => by
        refine tendsto_nhds_unique (hL (c • f)) (((hL f).const_mul c).congr fun h => ?_)
        rw [← integral_const_mul]
        rfl }
  let P : C_c(X, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ T fun f hf =>
    ge_of_tendsto' (hL f) fun _ => integral_nonneg fun x => hf x
  have := Radon.R3_isFiniteMeasure_riesz P Θ (fun f hf =>
    le_of_tendsto_of_tendsto (hL f) hm (Eventually.of_forall fun h => by
      simpa only [integral_const, smul_eq_mul, mul_one] using
        (integral_mono f.integrable (integrable_const 1) (fun x => (hf x).2) :
          (∫ x, f x ∂(m h : Measure X)) ≤ ∫ _ : X, (1 : ℝ) ∂(m h : Measure X))))
  let q : FiniteMeasure X := ⟨RealRMK.rieszMeasure P, inferInstance⟩
  have hvague (f : C_c(X, ℝ)) :
      Tendsto (fun h => ∫ x, f x ∂(m h : Measure X)) l (𝓝 (∫ x, f x ∂(q : Measure X))) := by
    change Tendsto _ _ (𝓝 (∫ x, f x ∂RealRMK.rieszMeasure P))
    rw [Radon.riesz_integral]
    exact hL f
  -- The cutoffs recover the entire mass of the limiting measure.
  have hcut (i : ℕ) : (∫ x, ζ i x ∂(q : Measure X)) = b i :=
    tendsto_nhds_unique (hvague (ζ i)) (hb i)
  have hcutlim : Tendsto (fun i => ∫ x, ζ i x ∂(q : Measure X)) atTop
      (𝓝 (∫ _ : X, (1 : ℝ) ∂(q : Measure X))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun i => (ζ i).continuous.aestronglyMeasurable) (integrable_const 1)
      (fun i => Eventually.of_forall fun x => ?_) (Eventually.of_forall hζ.2.2)
    rw [Real.norm_eq_abs, abs_of_nonneg (hζ.1 i x).1]
    exact (hζ.1 i x).2
  simp only [hcut, integral_const, smul_eq_mul, mul_one] at hcutlim
  have hq := tendsto_nhds_unique hcutlim hbΘ
  refine ⟨q, hq, Radon.narrow_of_vague_mass hvague ?_⟩
  rw [← hq] at hm
  have h := tendsto_real_toNNReal hm
  simpa only [← Radon.R5_mass_real, Real.toNNReal_coe] using h

private noncomputable def stripMeasure {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (v r : X → ℝ) (k : ℝ)
    (hi : ∀ h > 0, IntegrableOn r (v ⁻¹' Ioo k (k + h)) μ) (h : ℝ) : FiniteMeasure X :=
  ⟨(μ.restrict (v ⁻¹' Ioo k (k + h))).withDensity (fun x => ENNReal.ofReal (r x / h)),
    ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      by_cases hh : 0 < h
      · exact (lintegral_ofReal_le_lintegral_eNorm _).trans_lt ((hi h hh).div_const h).2
      · have he : Ioo k (k + h) = ∅ := Ioo_eq_empty (by linarith)
        simp [he]⟩⟩

private theorem stripMeasure_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {v r : X → ℝ} {k h : ℝ}
    (hi : ∀ h > 0, IntegrableOn r (v ⁻¹' Ioo k (k + h)) μ)
    (hr : 0 ≤ᵐ[μ] r) (hh : 0 < h) (f : X → ℝ) :
    (∫ x, f x ∂(stripMeasure μ v r k hi h : Measure X)) =
      stripAverage μ v (fun x => f x * r x) k h := by
  let ν := μ.restrict (v ⁻¹' Ioo k (k + h))
  have hm : AEMeasurable (fun x => ENNReal.ofReal (r x / h)) ν :=
    ((hi h hh).div_const h).aemeasurable.ennreal_ofReal
  have heq : ∀ᵐ x ∂ν, (ENNReal.ofReal (r x / h)).toReal • f x = (f x * r x) / h := by
    filter_upwards [ae_restrict_of_ae hr (s := v ⁻¹' Ioo k (k + h))] with x hx
    rw [ENNReal.toReal_ofReal (div_nonneg hx hh.le), smul_eq_mul, div_mul_eq_mul_div, mul_comm
        (r x)]
  change (∫ x, f x ∂ν.withDensity _) = _
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm (Eventually.of_forall fun _ =>
    ENNReal.ofReal_lt_top), integral_congr_ae heq, integral_div]
  rfl

/-- `lem:slicing#spatial-recovery`.
At a fixed good height the positive strip measures converge narrowly with their full mass.
Apply the positive argument to the two parts of the weight at a common good height.
Their difference gives the signed slice with variation bounded by the sum of the mass densities.
The two parts are indexed by `true` for the positive part and `false` for the negative part. -/
theorem spatial_recovery {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (v ρ : Ω → ℝ) (k : positiveHeights)
    (hρi : ∀ h > 0, IntegrableOn ρ (v ⁻¹' Ioo (k : ℝ) (k + h)) (domainVolume Ω))
    (ψ : Bool → ℕ × ℕ → C_c(Ω, ℝ)) (ζ : Bool → ℕ → C_c(Ω, ℝ))
    (Θ : Bool → ℝ) (a : Bool → ℕ × ℕ → ℝ) (b : Bool → ℕ → ℝ)
    (hψ : ∀ s, UniformlyDenseTests (ψ s)) (hζ : ∀ s, CompactCutoffs (ζ s)) :
    let μ := domainVolume Ω
    let r : Bool → Ω → ℝ := fun s x => max (if s then ρ x else -ρ x) 0
    (∀ s, Tendsto (stripAverage μ v (r s) k) (𝓝[>] 0) (𝓝 (Θ s))) →
    (∀ s i, Tendsto (stripAverage μ v (fun x => ψ s i x * r s x) k) (𝓝[>] 0) (𝓝 (a s i))) →
    (∀ s i, Tendsto (stripAverage μ v (fun x => ζ s i x * r s x) k) (𝓝[>] 0) (𝓝 (b s i))) →
    (∀ s, Tendsto (b s) atTop (𝓝 (Θ s))) →
    ∃ Q : Bool → FiniteMeasure Ω,
      (∀ s, (Q s : Measure Ω).real univ = Θ s ∧
        ∀ φ : Ω →ᵇ ℝ, Tendsto (stripAverage μ v (fun x => φ x * r s x) k) (𝓝[>] 0)
          (𝓝 (∫ x, φ x ∂(Q s : Measure Ω)))) ∧
      let q := (Q true : Measure Ω).toSignedMeasure - (Q false : Measure Ω).toSignedMeasure
      (∀ φ : Ω →ᵇ ℝ, Tendsto (stripAverage μ v (fun x => φ x * ρ x) k) (𝓝[>] 0)
        (𝓝 (∫ᵛ x, φ x ∂<•q))) ∧
      q.totalVariation univ ≤ ENNReal.ofReal (Θ true + Θ false) := by
  classical
  intro μ r hm ha hb hbΘ
  have hi (s : Bool) (h : ℝ) (hh : 0 < h) :
      IntegrableOn (r s) (v ⁻¹' Ioo (k : ℝ) (k + h)) μ := by
    cases s
    · exact (hρi h hh).neg.pos_part
    · exact (hρi h hh).pos_part
  let m (s : Bool) := stripMeasure μ v (r s) k (hi s)
  have heq (s : Bool) (f : Ω → ℝ) :
      (fun h => ∫ x, f x ∂(m s h : Measure Ω)) =ᶠ[𝓝[>] (0 : ℝ)]
        stripAverage μ v (fun x => f x * r s x) k := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact stripMeasure_integral (hi s) (Eventually.of_forall fun _ => le_max_right _ _) hh f
  have hmass (s : Bool) : Tendsto (fun h => (m s h : Measure Ω).real univ) (𝓝[>] 0)
      (𝓝 (Θ s)) := by
    have H := heq s (fun _ => 1)
    simp only [integral_const, smul_eq_mul, mul_one, one_mul] at H
    exact (hm s).congr' H.symm
  obtain ⟨Q, hQ⟩ := Classical.skolem.mp fun s =>
    recover_positive (m s) (ψ s) (ζ s) (hψ s) (hζ s) (Θ s) (a s) (b s) (hmass s)
      (fun i => (ha s i).congr' (heq s (ψ s i)).symm)
      (fun i => (hb s i).congr' (heq s (ζ s i)).symm) (hbΘ s)
  have hQlim (s : Bool) (φ : Ω →ᵇ ℝ) :
      Tendsto (stripAverage μ v (fun x => φ x * r s x) k) (𝓝[>] 0)
        (𝓝 (∫ x, φ x ∂(Q s : Measure Ω))) :=
    ((FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp (hQ s).2) φ).congr' (heq s φ)
  refine ⟨Q, fun s => ⟨(hQ s).1, hQlim s⟩, ?_⟩
  dsimp only
  constructor
  · intro φ
    have hint (s : Bool) : (Q s : Measure Ω).toSignedMeasure.Integrable φ := by
      rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
      exact φ.integrable _
    rw [VectorMeasure.integral_sub_vectorMeasure (hint true) (hint false),
      VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure]
    refine ((hQlim true φ).sub (hQlim false φ)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hφ (s : Bool) : IntegrableOn (fun x => φ x * r s x) (v ⁻¹' Ioo (k : ℝ) (k + h)) μ :=
      (hi s h hh).bdd_mul φ.continuous.aestronglyMeasurable
        (Eventually.of_forall φ.norm_coe_le_norm)
    have hdiff : (fun x => φ x * r true x - φ x * r false x) = fun x => φ x * ρ x := by
      funext x
      rw [← mul_sub]
      congr 1
      change max (ρ x) 0 - max (-ρ x) 0 = ρ x
      rcases le_total 0 (ρ x) with hx | hx
      · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
      · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]
    simp only [stripAverage]
    rw [← sub_div, ← integral_sub (hφ true) (hφ false), hdiff]
  · rw [SignedMeasure.totalVariation_eq_variation]
    refine (VectorMeasure.variation_sub_le univ).trans ?_
    simp only [Measure.variation_toSignedMeasure, add_apply]
    have hmass_eq (s : Bool) : (Q s : Measure Ω) univ = ENNReal.ofReal (Θ s) := by
      rw [← (hQ s).1, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hmass_eq, hmass_eq, ENNReal.ofReal_add]
    all_goals
      rw [← (hQ _).1]
      exact ENNReal.toReal_nonneg

end PLaplace.Paper.lem_slicing

end
