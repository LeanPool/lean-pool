/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.FieldProbability.Chain.EdgeMoment
public import Mathlib.Topology.MetricSpace.Bounded
import LeanPool.KPZDirectedLandscape.FieldProbability.Nets.Dyadic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.Ring

/-! Geometric summation of the moments of dyadic parent edges. -/

public section

namespace KPZDirectedLandscape.FieldProbability

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal

private theorem field_sum_rpow_le_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0)
    {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1) :
    (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [NNReal.zero_rpow hp.ne']
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (NNReal.rpow_add_le_add_rpow (f i) _ hp.le hp₁).trans (add_le_add_right ih _)

/-- A finite geometric sum is bounded by the usual infinite geometric series. -/
private theorem field_sum_geometric_le (N : ℕ) {r : ℝ≥0} (hr : r < 1) :
    ∑ n ∈ Finset.range N, r ^ n ≤ (1 - r)⁻¹ := by
  rw [← NNReal.tsum_geometric hr]
  exact (NNReal.summable_geometric hr).sum_le_tsum _ (fun _ _ => zero_le)

private noncomputable def fieldGeometricFactor (p r : ℝ≥0) : ℝ≥0 :=
  (1 - r)⁻¹ + ((1 - r ^ (1 / (p : ℝ)))⁻¹ : ℝ≥0) ^ (p : ℝ)

private theorem field_eLpNorm_le_geometric {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ≥0∞) (hf : Measurable f) (p : ℝ≥0) (hp : 0 < p)
    (M r : ℝ≥0) (n : ℕ)
    (hM : ∫⁻ ω, f ω ^ (p : ℝ) ∂μ ≤ (↑(M * r ^ n) : ℝ≥0∞)) :
    eLpNorm f (p : ℝ≥0∞) μ ≤
      (↑(M ^ (1 / (p : ℝ)) * (r ^ (1 / (p : ℝ))) ^ n) : ℝ≥0∞) := by
  have ht := (one_div_pos.mpr (NNReal.coe_pos.mpr hp)).le
  rw [eLpNorm_nnreal_eq_lintegral hp.ne' hf.aestronglyMeasurable]
  have hpow := ENNReal.rpow_le_rpow hM ht
  simpa only [enorm_eq_self,
    ← ENNReal.coe_rpow_of_nonneg _ ht, NNReal.mul_rpow, ← NNReal.rpow_natCast_mul,
    mul_comm (n : ℝ), NNReal.rpow_mul_natCast] using hpow

private theorem field_sum_eLpNorm_le_geometric {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (N : ℕ) (f : ℕ → Ω → ℝ≥0∞) (p : ℝ≥0) (hp₁ : 1 ≤ p)
    (L t : ℝ≥0) (ht : t < 1)
    (hf : ∀ n ∈ Finset.range N, eLpNorm (f n) (p : ℝ≥0∞) μ ≤ (↑(L * t ^ n) : ℝ≥0∞)) :
    eLpNorm (∑ n ∈ Finset.range N, f n) (p : ℝ≥0∞) μ ≤ (↑(L * (1 - t)⁻¹) : ℝ≥0∞) := by
  have hpENN : 1 ≤ (p : ℝ≥0∞) := by exact_mod_cast hp₁
  calc
    _ ≤ ∑ n ∈ Finset.range N, eLpNorm (f n) (p : ℝ≥0∞) μ :=
      eLpNorm_sum_le (f := f) (s := Finset.range N) (μ := μ) hpENN
    _ ≤ ∑ n ∈ Finset.range N, (↑(L * t ^ n) : ℝ≥0∞) := Finset.sum_le_sum hf
    _ ≤ _ := by
      rw [← ENNReal.ofNNReal_finsetSum, ← Finset.mul_sum, ENNReal.coe_le_coe]
      exact mul_le_mul_of_nonneg_left (field_sum_geometric_le N ht) zero_le

private theorem field_lintegral_pow_le_of_eLpNorm_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ≥0∞) (hf : Measurable f) (p : ℝ≥0) (hp : 0 < p)
    (M L : ℝ≥0) (h : eLpNorm f (p : ℝ≥0∞) μ ≤ (↑(M ^ (1 / (p : ℝ)) * L) : ℝ≥0∞)) :
    ∫⁻ ω, f ω ^ (p : ℝ) ∂μ ≤ (↑(M * L ^ (p : ℝ)) : ℝ≥0∞) := by
  have hpR : 0 < (p : ℝ) := NNReal.coe_pos.mpr hp
  have hpow := ENNReal.rpow_le_rpow h hpR.le
  rw [eLpNorm_nnreal_pow_eq_lintegral hp.ne' hf.aestronglyMeasurable,
    ← ENNReal.coe_rpow_of_nonneg _ hpR.le, NNReal.mul_rpow, ← NNReal.rpow_mul,
    one_div_mul_cancel hpR.ne', NNReal.rpow_one] at hpow
  simpa only [enorm_eq_self] using hpow

private theorem field_lintegral_sum_pow_le_of_one_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (N : ℕ) (f : ℕ → Ω → ℝ≥0) (hf : ∀ n, Measurable (f n))
    (p : ℝ≥0) (hp : 0 < p) (M r : ℝ≥0) (hr : r < 1) (hp₁ : 1 ≤ p)
    (hM : ∀ n < N, ∫⁻ ω, (↑(f n ω ^ (p : ℝ)) : ℝ≥0∞) ∂μ ≤
      (↑(M * r ^ n) : ℝ≥0∞)) :
    ∫⁻ ω, (↑((∑ n ∈ Finset.range N, f n ω) ^ (p : ℝ)) : ℝ≥0∞) ∂μ ≤
      (↑(M * (((1 - r ^ (1 / (p : ℝ)))⁻¹ : ℝ≥0) ^ (p : ℝ))) : ℝ≥0∞) := by
  let t := r ^ (1 / (p : ℝ))
  have ht : t < 1 := NNReal.rpow_lt_one hr (one_div_pos.mpr (NNReal.coe_pos.mpr hp))
  have hpR : 0 ≤ (p : ℝ) := (NNReal.coe_pos.mpr hp).le
  let g (n : ℕ) (ω : Ω) : ℝ≥0∞ := (f n ω : ℝ≥0∞)
  have hg (n : ℕ) : Measurable (g n) := (hf n).coe_nnreal_ennreal
  have heq : (∑ n ∈ Finset.range N, g n) =
      (fun ω => (↑(∑ n ∈ Finset.range N, f n ω) : ℝ≥0∞)) := by
    funext ω
    rw [Finset.sum_apply, ENNReal.ofNNReal_finsetSum]
  have hsum : Measurable (∑ n ∈ Finset.range N, g n) := by
    simpa only [← Finset.sum_apply] using
      Finset.measurable_sum (Finset.range N) (fun n _ => hg n)
  have hnorm (n : ℕ) (hn : n ∈ Finset.range N) :
      eLpNorm (g n) (p : ℝ≥0∞) μ ≤ (↑(M ^ (1 / (p : ℝ)) * t ^ n) : ℝ≥0∞) := by
    refine field_eLpNorm_le_geometric μ (g n) (hg n) p hp M r n ?_
    simpa only [g, ← ENNReal.coe_rpow_of_nonneg _ hpR] using hM n (Finset.mem_range.mp hn)
  have htotal := field_sum_eLpNorm_le_geometric μ N g p hp₁ (M ^ (1 / (p : ℝ))) t ht hnorm
  have h := field_lintegral_pow_le_of_eLpNorm_le μ _ hsum p hp M ((1 - t)⁻¹) htotal
  simpa only [heq, ← ENNReal.coe_rpow_of_nonneg _ hpR] using h

private theorem field_lintegral_sum_pow_le_of_le_one {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (N : ℕ) (f : ℕ → Ω → ℝ≥0) (hf : ∀ n, Measurable (f n))
    (p : ℝ≥0) (hp : 0 < p) (M r : ℝ≥0) (hr : r < 1) (hp' : (p : ℝ) ≤ 1)
    (hM : ∀ n < N, ∫⁻ ω, (↑(f n ω ^ (p : ℝ)) : ℝ≥0∞) ∂μ ≤
      (↑(M * r ^ n) : ℝ≥0∞)) :
    ∫⁻ ω, (↑((∑ n ∈ Finset.range N, f n ω) ^ (p : ℝ)) : ℝ≥0∞) ∂μ ≤
      (↑(M * (1 - r)⁻¹) : ℝ≥0∞) := by
  have hpR : 0 < (p : ℝ) := NNReal.coe_pos.mpr hp
  calc
    _ ≤ ∫⁻ ω, ∑ n ∈ Finset.range N, (↑(f n ω ^ (p : ℝ)) : ℝ≥0∞) ∂μ := by
      apply lintegral_mono
      intro ω
      dsimp only
      rw [← ENNReal.ofNNReal_finsetSum, ENNReal.coe_le_coe]
      exact field_sum_rpow_le_sum _ _ hpR hp'
    _ = ∑ n ∈ Finset.range N, ∫⁻ ω, (↑(f n ω ^ (p : ℝ)) : ℝ≥0∞) ∂μ :=
      lintegral_finsetSum _ (fun n _ => measurable_fieldMomentPower (hf n) hpR.le)
    _ ≤ ∑ n ∈ Finset.range N, (↑(M * r ^ n) : ℝ≥0∞) :=
      Finset.sum_le_sum (fun n hn => hM n (Finset.mem_range.mp hn))
    _ ≤ _ := by
      rw [← ENNReal.ofNNReal_finsetSum, ← Finset.mul_sum, ENNReal.coe_le_coe]
      exact mul_le_mul_of_nonneg_left (field_sum_geometric_le N hr) zero_le

private theorem field_lintegral_sum_pow_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (N : ℕ) (f : ℕ → Ω → ℝ≥0) (hf : ∀ n, Measurable (f n))
    (p : ℝ≥0) (hp : 0 < p) (M r : ℝ≥0) (hr : r < 1)
    (hM : ∀ n < N, ∫⁻ ω, (↑(f n ω ^ (p : ℝ)) : ℝ≥0∞) ∂μ ≤
      (↑(M * r ^ n) : ℝ≥0∞)) :
    ∫⁻ ω, (↑((∑ n ∈ Finset.range N, f n ω) ^ (p : ℝ)) : ℝ≥0∞) ∂μ ≤
      (↑(M * fieldGeometricFactor p r) : ℝ≥0∞) := by
  by_cases hp₁ : 1 ≤ p
  · refine (field_lintegral_sum_pow_le_of_one_le μ N f hf p hp M r hr hp₁ hM).trans ?_
    exact ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le) zero_le)
  · have hp' : (p : ℝ) ≤ 1 := by exact_mod_cast (le_of_not_ge hp₁)
    refine (field_lintegral_sum_pow_le_of_le_one μ N f hf p hp M r hr hp' hM).trans ?_
    exact ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le)
      zero_le)

/-- The factor in the moment of the fine edges, independent of the starting radius. -/
noncomputable def fieldProjectionFactor (C₀ : ℝ≥0) (Q : ℝ) (p : ℝ≥0)
    (q : ℝ) : ℝ≥0 :=
  C₀ * (1 / 2 : ℝ≥0) ^ (-2 * Q) *
    fieldGeometricFactor p ((1 / 2 : ℝ≥0) ^ (q - Q))

private theorem field_edge_radius_product (δ : ℝ≥0) (hδ : 0 < δ)
    (q Q : ℝ) (n : ℕ) :
    (δ * (1 / 2 : ℝ≥0) ^ (n + 2)) ^ (-Q) * (δ * (1 / 2 : ℝ≥0) ^ n) ^ q =
      (1 / 2 : ℝ≥0) ^ (-2 * Q) * δ ^ (q - Q) *
        ((1 / 2 : ℝ≥0) ^ (q - Q)) ^ n := by
  have hh : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  rw [pow_add, NNReal.mul_rpow, NNReal.mul_rpow, NNReal.mul_rpow]
  rw [← NNReal.rpow_natCast_mul _ 2, ← NNReal.rpow_natCast_mul _ n,
    ← NNReal.rpow_natCast_mul _ n, ← NNReal.rpow_mul_natCast]
  rw [show -2 * Q = (2 : ℝ) * -Q by ring, Nat.cast_ofNat]
  rw [show q - Q = -Q + q by ring, NNReal.rpow_add hδ.ne']
  rw [add_mul, NNReal.rpow_add hh, mul_comm (-Q) (n : ℝ), mul_comm q (n : ℝ)]
  ring

/-- Level-zero projection with a measurable error envelope uniform in the finite set. -/
theorem exists_fieldProjection_moment_le {K Ω : Type*} [MetricSpace K] [MeasurableSpace Ω]
    (s : Finset K) (μ : Measure Ω) (U : s → Ω → ℝ) (hU : ∀ x, Measurable (U x))
    (C₀ δ : ℝ≥0) (Q q : ℝ) (p A : ℝ≥0)
    (hδ : 0 < δ) (hδD : (δ : ℝ) ≤ Metric.diam (univ : Set K))
    (hq : Q < q) (hq₀ : 0 ≤ q) (hp : 0 < p)
    (hcover : ∀ r : ℝ≥0, 0 < r → (r : ℝ) ≤ Metric.diam (univ : Set K) →
      ∃ v : Finset K, (v.card : ℝ) ≤ (C₀ : ℝ) * (r : ℝ) ^ (-Q) ∧
        ∀ x : K, ∃ y ∈ v, dist x y ≤ r)
    (hA : ∀ x y, ∫⁻ ω, (↑(nndist (U x ω) (U y ω) ^ (p : ℝ)) : ℝ≥0∞) ∂μ ≤
      (↑(A * nndist x y ^ q) : ℝ≥0∞)) :
    ∃ (v : Finset s) (π : s → s) (P : Ω → ℝ≥0),
      (v.card : ℝ≥0) ≤ C₀ * (δ / 2) ^ (-Q) ∧
      (∀ x, π x ∈ v ∧ dist x (π x) ≤ 2 * (δ : ℝ)) ∧
      Measurable P ∧ (∀ x ω, nndist (U x ω) (U (π x) ω) ≤ P ω) ∧
      ∫⁻ ω, (↑(P ω ^ (p : ℝ)) : ℝ≥0∞) ∂μ ≤
        (↑(A * (fieldProjectionFactor C₀ Q p q * δ ^ (q - Q))) : ℝ≥0∞) := by
  obtain ⟨N, v, π, E, hv, hπ, hE, hP⟩ :=
    exists_fieldDyadicProjections s C₀ Q δ (NNReal.coe_pos.mpr hδ) hδD hcover
  have hpR : 0 < (p : ℝ) := NNReal.coe_pos.mpr hp
  let f (n : ℕ) := fieldEdgeMax (E n) U
  have hf (n : ℕ) : Measurable (f n) := measurable_fieldEdgeMax (E n) hU
  let P (ω : Ω) : ℝ≥0 := ∑ n ∈ Finset.range N, f n ω
  refine ⟨v, π, P, ?_, hπ, Finset.measurable_sum _ (fun n _ => hf n),
    fun x ω => hP (fun y => U y ω) x, ?_⟩
  · exact NNReal.coe_le_coe.mp (by simpa only [NNReal.coe_natCast, NNReal.coe_mul,
      NNReal.coe_rpow, NNReal.coe_div, NNReal.coe_two] using hv)
  let r := (1 / 2 : ℝ≥0) ^ (q - Q)
  let M := A * (C₀ * (1 / 2 : ℝ≥0) ^ (-2 * Q) * δ ^ (q - Q))
  have hr : r < 1 := NNReal.rpow_lt_one (by norm_num) (sub_pos.mpr hq)
  have he (n : ℕ) (hn : n < N) :
      ∫⁻ ω, (↑(f n ω ^ (p : ℝ)) : ℝ≥0∞) ∂μ ≤ (↑(M * r ^ n) : ℝ≥0∞) := by
    let d := δ * (1 / 2 : ℝ≥0) ^ n
    have hd (e : s × s) (he : e ∈ E n) : nndist e.1 e.2 ≤ d := by
      apply NNReal.coe_le_coe.mp
      simpa only [d, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
        NNReal.coe_two, dist_nndist] using (hE n hn).2 e he
    have hcard : ((E n).card : ℝ≥0) ≤ C₀ * (δ * (1 / 2 : ℝ≥0) ^ (n + 2)) ^ (-Q) := by
      apply NNReal.coe_le_coe.mp
      simpa only [NNReal.coe_natCast, NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_pow,
        NNReal.coe_div, NNReal.coe_one, NNReal.coe_two] using (hE n hn).1
    refine (lintegral_fieldEdgeMax_pow_le μ (E n) U hU hpR hq₀ A d hA hd).trans ?_
    apply ENNReal.coe_le_coe.mpr
    calc
      _ ≤ (C₀ * (δ * (1 / 2 : ℝ≥0) ^ (n + 2)) ^ (-Q)) * (A * d ^ q) :=
        mul_le_mul_of_nonneg_right hcard zero_le
      _ = A * C₀ * ((δ * (1 / 2 : ℝ≥0) ^ (n + 2)) ^ (-Q) * d ^ q) := by ring
      _ = _ := by
        dsimp only [d, M, r]
        rw [field_edge_radius_product δ hδ]
        ring
  have h := field_lintegral_sum_pow_le μ N f hf p hp M r hr he
  simpa only [P, M, r, fieldProjectionFactor, mul_assoc, mul_left_comm, mul_comm] using h

end KPZDirectedLandscape.FieldProbability
