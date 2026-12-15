/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.CoareaImmersion
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.Jacobian

/-! The image of the rank-deficient part of a differentiable parametrization
has zero Hausdorff measure in the dimension of its source. The target may
have higher dimension and the parameter set may be nonmeasurable. -/

@[expose] public section

namespace OpaqueSets

open MeasureTheory Set Filter Metric Function
open scoped ENNReal NNReal Topology BigOperators

private theorem small_area_near_singular_linear {k n : ℕ}
    (A : Space k →L[ℝ] Space n) (ha : ¬Injective A) (ε : ℝ≥0) (he : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ (f : Space k → Space n) (T : Set (Space k)),
      ApproximatesLinearOn f A T δ → hmeasure k (f '' T) ≤ (ε : ℝ≥0∞) * volume T := by
  let E := WithLp 2 (Space n × Space k)
  let D := Module.finrank ℝ E
  let e : E ≃ₗᵢ[ℝ] Space D := (stdOrthonormalBasis ℝ E).repr
  let L : (Space n × Space k) →L[ℝ] Space D := e.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Space n) (Space k)).symm.toContinuousLinearMap
  let G₀ := L.comp (A.prod (0 : Space k →L[ℝ] Space k))
  let G₁ := L.comp ((0 : Space k →L[ℝ] Space n).prod (ContinuousLinearMap.id ℝ (Space k)))
  let G (t : ℝ≥0) := G₀ + (t : ℝ) • G₁
  have hG (t : ℝ≥0) (z : Space k) : G t z = e (WithLp.toLp 2 (A z, (t : ℝ) • z)) := by
    change L (A z, 0) + (t : ℝ) • L (0, z) = L (A z, (t : ℝ) • z)
    rw [← L.map_smul, ← L.map_add]
    simp
  have hsing : ¬Injective (G 0) := by
    intro h
    apply ha
    intro x y hxy
    apply h
    simp only [hG, NNReal.coe_zero, zero_smul, hxy]
  have hz := (((G 0).toLinearMap.normDet_eq_zero_tfae).out 6 1).mp hsing
  have contG : Continuous G := continuous_const.add (NNReal.continuous_coe.smul continuous_const)
  have contJ : Continuous (fun t => (2 : ℝ) ^ k * (G t).toLinearMap.normDet) :=
    continuous_const.mul (continuous_normDet_euclidean.comp contG)
  have hlim : Tendsto (fun t => (2 : ℝ) ^ k * (G t).toLinearMap.normDet) (𝓝[>] (0 : ℝ≥0)) (𝓝 0) :=
    by
    have hlim := (contJ.continuousAt (x := (0 : ℝ≥0))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ≥0)))
    change Tendsto _ (𝓝[>] (0 : ℝ≥0)) (𝓝 ((2 : ℝ) ^ k * (G 0).toLinearMap.normDet)) at hlim
    simpa only [hz, mul_zero] using hlim
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ≥0), 0 < t := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hd⟩ := (hpos.and (hlim.eventually_lt_const (show (0 : ℝ) < ε from he))).exists
  have hcoef : (2 : ℝ≥0∞) ^ k * ENNReal.ofReal (G δ).toLinearMap.normDet ≤ ε := by
    simpa only [ENNReal.ofReal_mul (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _),
      ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hd.le
  refine ⟨δ, hδ,?_⟩
  intro f T hf
  have hbound (z : Space k) :
      ‖A z‖ ≤ ‖G δ z‖ ∧ (δ : ℝ) * ‖z‖ ≤ ‖G δ z‖ := by
    rw [hG, e.norm_map]
    let p : E := WithLp.toLp 2 (A z, (δ : ℝ) • z)
    exact ⟨WithLp.norm_fst_le (Space n) p, by
      simpa only [p, WithLp.toLp_snd, norm_smul, Real.norm_eq_abs, abs_of_nonneg δ.coe_nonneg]
        using WithLp.norm_snd_le (Space n) p⟩
  have hdist (x) (hx : x ∈ T) (y) (hy : y ∈ T) :
      dist (f x) (f y) ≤ (2 : ℝ≥0) * dist (G δ x) (G δ y) := by
    obtain ⟨h1, h2⟩ := hbound (x - y)
    have h3 := hf x hx y hy
    have h4 := norm_le_norm_add_norm_sub' (f x - f y) (A (x - y))
    simp only [dist_eq_norm, ← (G δ).map_sub]
    norm_num only [NNReal.coe_ofNat]
    linarith
  calc
    _ ≤ (2 : ℝ≥0∞) ^ k * hmeasure k (G δ '' T) :=
      hmeasure_image_le_of_dist_le k f (G δ) hdist
    _ = ((2 : ℝ≥0∞) ^ k * ENNReal.ofReal (G δ).toLinearMap.normDet) * volume T := by
      change (2 : ℝ≥0∞) ^ k * hmeasure k ((G δ).toLinearMap '' T) = _
      have hv := (G δ).toLinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume T
      simpa only [hmeasure, finrank_euclideanSpace_fin, mul_assoc] using
        congrArg ((2 : ℝ≥0∞) ^ k * ·) hv
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef bot_le

private theorem critical_image_bounded {k n : ℕ}
    (f : Space k → Space n) (S : Set (Space k)) (A : Space k → Space k →L[ℝ] Space n)
    (hf : ∀ x ∈ S, HasFDerivWithinAt f (A x) S x) (hA : ∀ x ∈ S, ¬Injective (A x))
    (R : ℝ) (hb : S ⊆ closedBall 0 R) (ε : ℝ≥0) (he : 0 < ε) :
    hmeasure k (f '' S) ≤ (ε : ℝ≥0∞) * volume (closedBall (0 : Space k) R) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  have hchoose (L : Space k →L[ℝ] Space n) : ∃ δ : ℝ≥0, 0 < δ ∧
      (¬Injective L → ∀ T, ApproximatesLinearOn f L T δ →
        hmeasure k (f '' T) ≤ (ε : ℝ≥0∞) * volume T) := by
    by_cases h : Injective L
    · exact ⟨1, zero_lt_one, fun hh => (hh h).elim⟩
    · obtain ⟨δ, hd, hh⟩ := small_area_near_singular_linear L h ε he
      exact ⟨δ, hd, fun _ => hh f⟩
  choose δ hδ hh using hchoose
  obtain ⟨T, L, hdis, hmeas, hcov, happ, hder⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt f S A hf δ
      (fun B => (hδ B).ne')
  have hpiece (i) : hmeasure k (f '' (S ∩ T i)) ≤
      (ε : ℝ≥0∞) * volume (closedBall (0 : Space k) R ∩ T i) := by
    obtain ⟨x, hx, hL⟩ := hder hne i
    exact (hh (L i) (by simpa only [hL] using hA x hx) _ (happ i)).trans
      (mul_le_mul_of_nonneg_left (measure_mono (inter_subset_inter_left _ hb)) bot_le)
  calc
    _ ≤ hmeasure k (⋃ i, f '' (S ∩ T i)) := by
      apply measure_mono
      rintro z ⟨x, hx, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx)
      exact mem_iUnion.mpr ⟨i, x, ⟨hx, hi⟩, rfl⟩
    _ ≤ ∑' i, hmeasure k (f '' (S ∩ T i)) := measure_iUnion_le _
    _ ≤ ∑' i, (ε : ℝ≥0∞) * volume (closedBall (0 : Space k) R ∩ T i) := tsum_le_tsum hpiece
    _ = (ε : ℝ≥0∞) * volume (⋃ i, closedBall (0 : Space k) R ∩ T i) := by
      rw [ENNReal.tsum_mul_left, measure_iUnion
        (pairwise_disjoint_mono hdis fun _ => inter_subset_right)
        (fun i => measurableSet_closedBall.inter (hmeas i))]
    _ ≤ _ := mul_le_mul_of_nonneg_left (measure_mono (iUnion_subset fun _ => inter_subset_left))
      bot_le

/-- The higher-codimension critical image is Hausdorff-null in the source
dimension. Neither measurability of the parameter set nor injectivity of the
map is required. -/
theorem critical_image_hmeasure_zero {k n : ℕ}
    (f : Space k → Space n) (S : Set (Space k)) (A : Space k → Space k →L[ℝ] Space n)
    (hf : ∀ x ∈ S, HasFDerivWithinAt f (A x) S x) (hA : ∀ x ∈ S, ¬Injective (A x)) :
    hmeasure k (f '' S) = 0 := by
  have hzero (R : ℝ) : hmeasure k (f '' (S ∩ closedBall 0 R)) = 0 := by
    let V := volume (closedBall (0 : Space k) R)
    have hlim : Tendsto (fun ε : ℝ≥0 => (ε : ℝ≥0∞) * V) (𝓝[>] 0) (𝓝 0) := by
      have h := ENNReal.Tendsto.mul_const (ENNReal.continuous_coe.tendsto (0 : ℝ≥0))
        (b := V) (Or.inr measure_closedBall_lt_top.ne)
      simpa only [ENNReal.coe_zero, zero_mul] using h.mono_left nhdsWithin_le_nhds
    apply le_antisymm _ bot_le
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with ε he
    exact critical_image_bounded f (S ∩ closedBall 0 R) A
      (fun x hx => (hf x hx.1).mono inter_subset_left)
      (fun x hx => hA x hx.1) R inter_subset_right ε he
  conv_lhs => rw [← iUnion_inter_closedBall_nat S 0, image_iUnion]
  exact measure_iUnion_null_iff.mpr (fun i => hzero i)

end OpaqueSets
