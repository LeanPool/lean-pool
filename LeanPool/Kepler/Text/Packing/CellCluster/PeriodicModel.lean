/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: ConicCapVolume, PeriodicModel
module

public import LeanPool.Kepler.Geom.Aff
public import LeanPool.Kepler.Geom.Azim
public import LeanPool.Kepler.Geom.Coplanar
public import LeanPool.Kepler.Geom.WedgeVolume
public import LeanPool.Kepler.Statement
public import LeanPool.Kepler.Text.Fan.Polytope
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Kepler.Text.Packing.ConicCapVolume

Measurability, boundedness, and exact Lebesgue volume formulas for conic caps
(`VOLUME_CONIC_CAP`) and conic-cap wedges (`VOLUME_CONIC_CAP_WEDGE_WEAK`) in
`ℝ³`, plus `AZIM_EQ_0_PI_IMP_COPLANAR`.
-/

@[expose] public section

/-! ### Section: `ConicCapVolume` -/
section
namespace Kepler.Text

open Kepler.Geom Set MeasureTheory

/-! ## Definitions and Translation Helpers -/

/-- HOL `conic_cap` (`flyspeck_multivariate.ml:4832`). -/
noncomputable def ccvConicCap (v0 v1 : V3) (r a : ℝ) : Set V3 :=
  Metric.closedBall v0 r ∩
    {x : V3 | (x - v0) ⬝ᵥ (v1 - v0) > dist x v0 * dist v1 v0 * a}

private lemma ccv_collinear3_zero_sub {x a b : V3} :
    Collinear3 x a b ↔ Collinear3 0 (a - x) (b - x) := by
  rcases eq_or_ne a x with rfl | h
  · simp [collinear3_of_eq rfl]
  · rw [collinear3_iff_smul h, collinear3_iff_smul (sub_ne_zero.mpr h)]; simp

private lemma ccv_azim_sub_self (x a b c : V3) :
    azim x a b c = azim 0 (a - x) (b - x) (c - x) := by
  unfold azim
  rw [ccv_collinear3_zero_sub (x := x), ccv_collinear3_zero_sub (x := x)]
  congr 2; funext θ; apply propext
  simp [AzimSpec, dist_eq_norm, sub_eq_zero]

private lemma ccv_wedge_sub_self (x a b c : V3) :
    Kepler.Geom.wedge x a b c =
      (x + ·) '' Kepler.Geom.wedge 0 (a - x) (b - x) (c - x) := by
  ext y; refine ⟨fun hy => ⟨y - x, ?_, add_sub_cancel x y⟩, fun ⟨u, hu, hy⟩ => ?_⟩
  · exact ⟨fun h => hy.1 (ccv_collinear3_zero_sub.2 h),
      by rw [← ccv_azim_sub_self]; exact hy.2.1,
      by rw [← ccv_azim_sub_self, ← ccv_azim_sub_self]; exact hy.2.2⟩
  · subst hy
    refine ⟨?_, ?_, ?_⟩
    · simpa [ccv_collinear3_zero_sub (x := x)] using hu.1
    · simpa [ccv_azim_sub_self x] using hu.2.1
    · simpa [ccv_azim_sub_self x] using hu.2.2

private lemma ccv_azim_eq_zero_of_collinearY (v0 v1 w y : V3) (h : Collinear3 v0 v1 y) :
    azim v0 v1 w y = 0 := by
  classical
  unfold azim; exact ite_eq_left_iff.2 fun hn => absurd (Or.inr h) hn

private lemma ccv_wedge_simple (v0 v1 w1 w2 : V3) :
    Kepler.Geom.wedge v0 v1 w1 w2 =
      {y | 0 < azim v0 v1 w1 y ∧ azim v0 v1 w1 y < azim v0 v1 w1 w2} := by
  ext y; refine ⟨fun h => ⟨h.2.1, h.2.2⟩, fun ⟨h1, h2⟩ => ⟨fun hc => ?_, h1, h2⟩⟩
  rw [ccv_azim_eq_zero_of_collinearY v0 v1 w1 y hc] at h1; linarith

private lemma ccv_conicCap_add_left (v0 v1 : V3) (r a : ℝ) :
    ccvConicCap v0 v1 r a = (v0 + ·) '' ccvConicCap 0 (v1 - v0) r a := by
  ext x
  refine ⟨fun ⟨hb, hc⟩ => ⟨x - v0, ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hb,
      by simpa [dist_eq_norm] using hc⟩, add_sub_cancel v0 x⟩, ?_⟩
  rintro ⟨y, ⟨hb, hc⟩, rfl⟩
  exact ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hb,
    by simpa [dist_eq_norm] using hc⟩

private lemma ccv_conicCap_empty {v0 : V3} (r a : ℝ) : ccvConicCap v0 v0 r a = ∅ := by
  ext x; simp [ccvConicCap]

private lemma ccv_conicCap_rle0 {v0 v1 : V3} (r a : ℝ) (hr : r ≤ 0) :
    ccvConicCap v0 v1 r a = ∅ := by
  ext x; simp only [ccvConicCap, Set.mem_inter_iff, Metric.mem_closedBall, Set.mem_ofPred_eq,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro hb hc
  have hx : x = v0 := dist_eq_zero.1 (le_antisymm (hb.trans hr) dist_nonneg)
  simp [hx] at hc

private lemma ccv_conicCap_empty_of_ge (v0 v1 : V3) (r a : ℝ) (ha : 1 ≤ a) :
    ccvConicCap v0 v1 r a = ∅ := by
  ext x; simp only [ccvConicCap, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
    iff_false, not_and]
  intro _ hx
  have hcs : (x - v0) ⬝ᵥ (v1 - v0) ≤ ‖x - v0‖ * ‖v1 - v0‖ :=
    (le_abs_self _).trans (by rw [← inner_eq_dot]; exact abs_real_inner_le_norm _ _)
  have hmul : ‖x - v0‖ * ‖v1 - v0‖ ≤ ‖x - v0‖ * ‖v1 - v0‖ * a := by
    nlinarith [mul_nonneg (norm_nonneg (x - v0)) (norm_nonneg (v1 - v0))]
  rw [dist_eq_norm, dist_eq_norm] at hx; linarith

/-! ## Measurability and Boundedness of Conic Caps -/

theorem measurableConicCap (v0 v1 : V3) (r a : ℝ) :
    MeasurableSet (ccvConicCap v0 v1 r a) := by
  refine Metric.isClosed_closedBall.measurableSet.inter ?_
  have hf : Continuous fun x : V3 => (x - v0) ⬝ᵥ (v1 - v0) - dist x v0 * dist v1 v0 * a := by
    fun_prop
  convert hf.measurable (measurableSet_Ioi (a := (0 : ℝ))) using 1
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, sub_pos, gt_iff_lt]

theorem boundedConicCap (v0 v1 : V3) (r a : ℝ) :
    Bornology.IsBounded (ccvConicCap v0 v1 r a) :=
  Metric.isBounded_closedBall.subset Set.inter_subset_left

/-! ## Orthonormal Frame Projection Model -/

private lemma ccv_on3_norm_sq (e1 e2 e3 : V3) (he : Orthonormal3 e1 e2 e3) (x : V3) :
    ‖x‖ ^ 2 = (x ⬝ᵥ e3) ^ 2 + ‖zOf e1 e2 x‖ ^ 2 := by
  have hz : ‖zOf e1 e2 x‖ ^ 2 = (x ⬝ᵥ e1) ^ 2 + (x ⬝ᵥ e2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [zOf]; ring
  have h12 := he.2.2.2.1; have h13 := he.2.2.2.2.1; have h23 := he.2.2.2.2.2.1
  rw [hz, norm_sq_eq_dot, on3_expand he x]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, he.1, he.2.1, he.2.2.1, h12, h13, h23,
    dotProduct_comm e2 e1, dotProduct_comm e3 e1, dotProduct_comm e3 e2]
  ring

private def ccvCapProj (r a : ℝ) : Set (ℝ × ℂ) :=
  {p | p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ r ^ 2 ∧ a * Real.sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2) < p.1}

private lemma ccv_capProj_meas (r a : ℝ) : MeasurableSet (ccvCapProj r a) := by
  have hqc : Continuous fun p : ℝ × ℂ => p.1 ^ 2 + ‖p.2‖ ^ 2 := by fun_prop
  exact (measurableSet_le hqc.measurable measurable_const).inter
    (measurableSet_lt (measurable_const.mul hqc.sqrt.measurable) measurable_fst)

private lemma ccv_mem_capProj_iff {w : V3} (e1 e2 e3 : V3) (he : Orthonormal3 e1 e2 e3)
    {b : ℝ} (hb : 0 < b) (hax : (w : V3) = b • e3) (r a : ℝ) (hr : 0 ≤ r) (x : V3) :
    x ∈ ccvConicCap 0 w r a ↔ (x ⬝ᵥ e3, zOf e1 e2 x) ∈ ccvCapProj r a := by
  have he31 : ‖(e3 : V3)‖ = 1 := by
    have h := norm_sq_eq_dot (x := e3); rw [he.2.2.1] at h; nlinarith [norm_nonneg e3]
  have hwnorm : ‖w‖ = b := by rw [hax, norm_smul, Real.norm_eq_abs, abs_of_pos hb, he31, mul_one]
  have hdot : x ⬝ᵥ w = b * (x ⬝ᵥ e3) := by rw [hax]; simp [dotProduct_smul]
  have hnorm := ccv_on3_norm_sq e1 e2 e3 he x
  have hmem : x ∈ ccvConicCap 0 w r a ↔ ‖x‖ ≤ r ∧ x ⬝ᵥ w > ‖x‖ * ‖w‖ * a := by simp [ccvConicCap]
  rw [hmem, hwnorm, hdot]
  simp only [ccvCapProj, Set.mem_ofPred_eq, ← hnorm, Real.sqrt_sq (norm_nonneg x),
    ← sq_le_sq₀ (norm_nonneg x) hr, gt_iff_lt]
  exact and_congr_right fun _ =>
    ⟨fun h => lt_of_mul_lt_mul_left (by linarith : b * (a * ‖x‖) < b * (x ⬝ᵥ e3)) hb.le,
     fun h => by linarith [mul_lt_mul_of_pos_left h hb]⟩

/-! ## Slice Area (Discs and Sectors) and Radial Integral -/

private lemma ccv_cone_sq_lt_iff {t a ζ2 : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hζ : 0 ≤ ζ2) :
    a * Real.sqrt (t ^ 2 + ζ2) < t ↔ ζ2 < (1 - a ^ 2) / a ^ 2 * t ^ 2 := by
  have hX0 : 0 ≤ t ^ 2 + ζ2 := by positivity
  rw [← sq_lt_sq₀ (by positivity) ht.le, mul_pow, Real.sq_sqrt hX0,
    show (1 - a ^ 2) / a ^ 2 * t ^ 2 = (1 - a ^ 2) * t ^ 2 / a ^ 2 by ring,
    lt_div_iff₀ (by positivity : 0 < a ^ 2)]
  constructor <;> intro h <;> nlinarith

private lemma ccv_ofReal_sq_pi (R : ℝ) (hR : 0 ≤ R) :
    ENNReal.ofReal R ^ 2 * ((NNReal.pi : NNReal) : ENNReal) = ENNReal.ofReal (Real.pi * R ^ 2) := by
  have hpi : ((NNReal.pi : NNReal) : ENNReal) = ENNReal.ofReal Real.pi :=
    ENNReal.coe_nnreal_eq NNReal.pi
  rw [hpi, sq, ← ENNReal.ofReal_mul hR, ← ENNReal.ofReal_mul (mul_nonneg hR hR)]
  congr 1; ring

private lemma ccv_volume_lensDisc (X Y : ℝ) :
    volume {ζ : ℂ | ‖ζ‖ ^ 2 ≤ X ∧ ‖ζ‖ ^ 2 < Y} = ENNReal.ofReal (Real.pi * min X Y) := by
  rcases lt_or_ge X 0 with hXneg | hX0
  · have he : {ζ : ℂ | ‖ζ‖ ^ 2 ≤ X ∧ ‖ζ‖ ^ 2 < Y} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ζ h => by linarith [sq_nonneg ‖ζ‖, h.1]
    rw [he, measure_empty, eq_comm, ENNReal.ofReal_eq_zero]
    exact mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le ((min_le_left X Y).trans hXneg.le)
  rcases lt_or_ge Y 0 with hYneg | hY0
  · have he : {ζ : ℂ | ‖ζ‖ ^ 2 ≤ X ∧ ‖ζ‖ ^ 2 < Y} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ζ h => by linarith [sq_nonneg ‖ζ‖, h.2]
    rw [he, measure_empty, eq_comm, ENNReal.ofReal_eq_zero]
    exact mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le ((min_le_right X Y).trans hYneg.le)
  rcases le_or_gt Y X with hYX | hXY
  · have hset : {ζ : ℂ | ‖ζ‖ ^ 2 ≤ X ∧ ‖ζ‖ ^ 2 < Y} = Metric.ball (0 : ℂ) (Real.sqrt Y) := by
      ext ζ; simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right,
        ← sq_lt_sq₀ (norm_nonneg ζ) (Real.sqrt_nonneg Y), Real.sq_sqrt hY0]
      exact ⟨fun h => h.2, fun h => ⟨h.le.trans hYX, h⟩⟩
    rw [hset, Complex.volume_ball, ccv_ofReal_sq_pi _ (Real.sqrt_nonneg Y), Real.sq_sqrt hY0,
      min_eq_right hYX]
  · have hset : {ζ : ℂ | ‖ζ‖ ^ 2 ≤ X ∧ ‖ζ‖ ^ 2 < Y} = Metric.closedBall (0 : ℂ) (Real.sqrt X) := by
      ext ζ; simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right,
        ← sq_le_sq₀ (norm_nonneg ζ) (Real.sqrt_nonneg X), Real.sq_sqrt hX0]
      exact ⟨fun h => h.1, fun h => ⟨h, h.trans_lt hXY⟩⟩
    rw [hset, Complex.volume_closedBall, ccv_ofReal_sq_pi _ (Real.sqrt_nonneg X), Real.sq_sqrt hX0,
      min_eq_left hXY.le]

private lemma ccv_volume_sectorClosed {u : ℂ} (hu : u ≠ 0) (R θ : ℝ) (hR : 0 ≤ R)
    (hθ0 : 0 ≤ θ) (hθ2π : θ < 2 * Real.pi) :
    volume {ζ : ℂ | ‖ζ‖ ≤ R ∧ 0 < ang (u⁻¹ * ζ) ∧ ang (u⁻¹ * ζ) < θ}
      = ENNReal.ofReal (R ^ 2 * θ / 2) := by
  rcases eq_or_lt_of_le hR with rfl | hpos
  · have he : {ζ : ℂ | ‖ζ‖ ≤ 0 ∧ 0 < ang (u⁻¹ * ζ) ∧ ang (u⁻¹ * ζ) < θ} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ζ ⟨h1, h2, _⟩ => by
        have : ζ = 0 := norm_eq_zero.1 (le_antisymm h1 (norm_nonneg _))
        simp [this, ang, angArg] at h2
    rw [he, measure_empty]; simp
  · have hs0 : volume (Metric.sphere (0 : ℂ) R) = 0 := by
      rw [← frontier_ball (0 : ℂ) hpos.ne']; exact (convex_ball (0 : ℂ) R).addHaar_frontier volume
    have hsub : {ζ : ℂ | ‖ζ‖ ≤ R ∧ 0 < ang (u⁻¹ * ζ) ∧ ang (u⁻¹ * ζ) < θ} ⊆
        {ζ : ℂ | ‖ζ‖ < R ∧ 0 < ang (u⁻¹ * ζ) ∧ ang (u⁻¹ * ζ) < θ} ∪ Metric.sphere (0 : ℂ) R := by
      intro z hz
      rcases lt_or_eq_of_le hz.1 with hlt | heq
      · exact Or.inl ⟨hlt, hz.2⟩
      · exact Or.inr (by simpa [Metric.mem_sphere] using heq)
    rw [← volume_sector_rot hu hR hθ0 hθ2π]
    refine le_antisymm ?_ (measure_mono fun z hz => ⟨hz.1.le, hz.2⟩)
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hs0, add_zero]))

private lemma ccv_lintegral_ofReal_Ioc {g : ℝ → ℝ} {x y : ℝ} (hg : Continuous g)
    (hxy : x ≤ y) (hnn : ∀ t ∈ Set.Ioc x y, 0 ≤ g t) :
    ∫⁻ t in Set.Ioc x y, ENNReal.ofReal (g t) = ENNReal.ofReal (∫ t in x..y, g t) := by
  have hint : IntegrableOn g (Set.Ioc x y) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).1 (hg.intervalIntegrable x y)
  have hae : 0 ≤ᵐ[volume.restrict (Set.Ioc x y)] g := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht using hnn t ht
  rw [← ofReal_integral_eq_lintegral_ofReal hint hae, ← intervalIntegral.integral_of_le hxy]

private lemma ccv_lintegral_core (r a C : ℝ) (hr : 0 < r) (ha : 0 < a) (ha1 : a < 1)
    (hC : 0 ≤ C) :
    ∫⁻ t : ℝ, (if 0 < t then
        ENNReal.ofReal (C * min (r ^ 2 - t ^ 2) ((1 - a ^ 2) / a ^ 2 * t ^ 2)) else 0)
      = ENNReal.ofReal (C * (2 * (1 - a) * r ^ 3 / 3)) := by
  set s := (1 - a ^ 2) / a ^ 2
  have hs : 0 < s := div_pos (by nlinarith) (by positivity)
  have har0 : 0 ≤ a * r := by positivity
  have harr : a * r ≤ r := by nlinarith
  have hmin1 : ∀ t ∈ Set.Ioc 0 (a * r), min (r ^ 2 - t ^ 2) (s * t ^ 2) = s * t ^ 2 := fun t ht =>
    by
    have ht2 : t ^ 2 ≤ a ^ 2 * r ^ 2 := by
      have := (sq_le_sq₀ ht.1.le har0).2 ht.2; rwa [mul_pow] at this
    refine min_eq_right ?_
    have hst : s * t ^ 2 ≤ s * (a ^ 2 * r ^ 2) := mul_le_mul_of_nonneg_left ht2 hs.le
    have hsa : s * (a ^ 2 * r ^ 2) = (1 - a ^ 2) * r ^ 2 := by dsimp only [s]; field_simp
    nlinarith
  have hmin2 : ∀ t ∈ Set.Ioc (a * r) r, min (r ^ 2 - t ^ 2) (s * t ^ 2) = r ^ 2 - t ^ 2 := fun t ht
    => by
    have ht2 : a ^ 2 * r ^ 2 < t ^ 2 := by
      have := (sq_lt_sq₀ har0 (har0.trans_lt ht.1).le).2 ht.1; rwa [mul_pow] at this
    refine min_eq_left ?_
    have hst : (1 - a ^ 2) * r ^ 2 < s * t ^ 2 := by
      have h1 := mul_lt_mul_of_pos_left ht2 hs
      have h2 : s * (a ^ 2 * r ^ 2) = (1 - a ^ 2) * r ^ 2 := by dsimp only [s]; field_simp
      linarith
    nlinarith
  set f : ℝ → ENNReal := fun t =>
    if 0 < t then ENNReal.ofReal (C * min (r ^ 2 - t ^ 2) (s * t ^ 2)) else 0
  have hcompl : ∫⁻ t in (Set.Ioc 0 r)ᶜ, f t = 0 := by
    refine setLIntegral_eq_zero measurableSet_Ioc.compl fun t ht => ?_
    simp only [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
    rcases ht with ht0 | htr
    · exact ite_eq_right_iff.2 fun h => absurd h (not_lt.2 ht0)
    · dsimp only [f, Pi.zero_apply]
      rw [ite_eq_left_iff.2 fun h => absurd (hr.trans htr) h, ENNReal.ofReal_eq_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hC
        ((min_le_left _ _).trans (by nlinarith [(sq_lt_sq₀ hr.le (hr.trans htr).le).2 htr]))
  have hsplit : ∫⁻ t, f t = (∫⁻ t in Set.Ioc 0 (a * r), f t) + ∫⁻ t in Set.Ioc (a * r) r, f t := by
    rw [← lintegral_add_compl f measurableSet_Ioc, hcompl, add_zero,
      ← Set.Ioc_union_Ioc_eq_Ioc har0 harr,
      lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl)]
  have hI1 : ∫⁻ t in Set.Ioc 0 (a * r), f t = ENNReal.ofReal (C * (s * (a * r) ^ 3 / 3)) := by
    have hcongr : ∫⁻ t in Set.Ioc 0 (a * r), f t =
        ∫⁻ t in Set.Ioc 0 (a * r), ENNReal.ofReal (C * (s * t ^ 2)) :=
      setLIntegral_congr_fun measurableSet_Ioc fun t ht => by
        simp only [f, ht.1, ↓reduceIte, hmin1 t ht]
    rw [hcongr, ccv_lintegral_ofReal_Ioc (by fun_prop) har0 fun t _ => by positivity,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow]
    congr 1; ring
  have hI2 : ∫⁻ t in Set.Ioc (a * r) r, f t =
      ENNReal.ofReal (C * (r ^ 2 * (r - a * r) - (r ^ 3 - (a * r) ^ 3) / 3)) := by
    have hcongr : ∫⁻ t in Set.Ioc (a * r) r, f t =
        ∫⁻ t in Set.Ioc (a * r) r, ENNReal.ofReal (C * (r ^ 2 - t ^ 2)) :=
      setLIntegral_congr_fun measurableSet_Ioc fun t ht => by
        simp only [f, har0.trans_lt ht.1, ↓reduceIte, hmin2 t ht]
    rw [hcongr, ccv_lintegral_ofReal_Ioc (by fun_prop) harr fun t ht =>
      mul_nonneg hC (sub_nonneg.2 ((sq_le_sq₀ (har0.trans_lt ht.1).le hr.le).2 ht.2)),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        ((continuous_pow 2).intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_pow]
    congr 1; ring
  have hp1 : 0 ≤ C * (s * (a * r) ^ 3 / 3) := by positivity
  have hp2 : 0 ≤ C * (r ^ 2 * (r - a * r) - (r ^ 3 - (a * r) ^ 3) / 3) := by
    have : r ^ 2 * (r - a * r) - (r ^ 3 - (a * r) ^ 3) / 3 = (1 - a) ^ 2 * (2 + a) * r ^ 3 / 3 := by
      ring
    rw [this]; exact mul_nonneg hC (by positivity)
  rw [hsplit, hI1, hI2, ← ENNReal.ofReal_add hp1 hp2, ← mul_add]
  congr 2; dsimp only [s]; field_simp; ring

/-! ## Origin Conic-Cap Volume and Public Theorems -/

private lemma ccv_volume_conicCap_zero {w : V3} (r a : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hr : 0 < r) (hw : w ≠ 0) :
    volume (ccvConicCap 0 w r a) = ENNReal.ofReal (2 / 3 * Real.pi * (1 - a) * r ^ 3) := by
  obtain ⟨e1, e2, e3, he, halign⟩ := exists_on3_eq_smul w hw
  have hax : w = dist w 0 • e3 := by rwa [dist_zero_right]
  have hbw : 0 < dist w 0 := by rw [dist_zero_right]; exact norm_pos_iff.2 hw
  have hpre : ccvConicCap 0 w r a = (fun x : V3 => (x ⬝ᵥ e3, zOf e1 e2 x)) ⁻¹' ccvCapProj r a :=
    Set.ext (ccv_mem_capProj_iff e1 e2 e3 he hbw hax r a hr.le)
  rw [hpre, (measurePreserving_proj e1 e2 e3 he).measure_preimage (ccv_capProj_meas r
    a).nullMeasurableSet,
    Measure.prod_apply (ccv_capProj_meas r a)]
  have hslice : ∀ t : ℝ, volume (Prod.mk t ⁻¹' ccvCapProj r a) =
      if 0 < t then ENNReal.ofReal (Real.pi * min (r ^ 2 - t ^ 2) ((1 - a ^ 2) / a ^ 2 * t ^ 2))
      else 0 := fun t => by
    by_cases ht : 0 < t
    · rw [ite_eq_left_iff.2 fun h => absurd ht h, ← ccv_volume_lensDisc]
      congr 1; ext ζ
      simp only [Set.mem_preimage, ccvCapProj, Set.mem_ofPred_eq,
        ccv_cone_sq_lt_iff ha ht (sq_nonneg ‖ζ‖)]
      exact and_congr_left fun _ => ⟨fun h => by linarith, fun h => by linarith⟩
    · rw [ite_eq_right_iff.2 fun h => absurd h ht,
        show Prod.mk t ⁻¹' ccvCapProj r a = ∅ from Set.eq_empty_of_forall_notMem fun ζ h => by
          linarith [mul_nonneg ha.le (Real.sqrt_nonneg (t ^ 2 + ‖ζ‖ ^ 2)), h.2],
        measure_empty]
  simp_rw [hslice]
  rw [ccv_lintegral_core r a Real.pi hr ha ha1 Real.pi_pos.le]
  congr 1; ring

theorem volumeConicCap (v0 v1 : V3) (r a : ℝ) (ha : 0 < a) :
    MeasurableSet (ccvConicCap v0 v1 r a) ∧
      volume.real (ccvConicCap v0 v1 r a) =
        if v1 = v0 ∨ 1 ≤ a ∨ r < 0 then 0
        else 2 / 3 * Real.pi * (1 - a) * r ^ 3 := by
  refine ⟨measurableConicCap v0 v1 r a, ?_⟩
  rcases eq_or_ne v1 v0 with rfl | hne
  · simp [ccv_conicCap_empty, Measure.real_def]
  by_cases hage : 1 ≤ a
  · simp [ccv_conicCap_empty_of_ge v0 v1 r a hage, hage, Measure.real_def]
  by_cases hrneg : r < 0
  · simp [ccv_conicCap_rle0 r a hrneg.le, hrneg, Measure.real_def]
  have ha1 : a < 1 := lt_of_not_ge hage
  have hr0 : 0 ≤ r := not_lt.1 hrneg
  have hcase : ¬(v1 = v0 ∨ 1 ≤ a ∨ r < 0) := by
    rintro (h | h | h)
    · exact hne h
    · exact hage h
    · exact hrneg h
  rw [ite_eq_right hcase]
  rcases eq_or_lt_of_le hr0 with rfl | hrpos
  · simp [ccv_conicCap_rle0 0 a le_rfl, Measure.real_def]
  · rw [ccv_conicCap_add_left, volume_real_add_left, Measure.real_def,
      ccv_volume_conicCap_zero r a ha ha1 hrpos (sub_ne_zero.2 hne),
      ENNReal.toReal_ofReal (by positivity)]

theorem volumeConicCapPos {v0 v1 : V3} {r d : ℝ} (hr : 0 < r) (hd : 0 < d) (hd1 : d < 1)
    (hne : v0 ≠ v1) : 0 < volume.real (ccvConicCap v0 v1 r d) := by
  rw [(volumeConicCap v0 v1 r d hd).2, ite_eq_right_iff.2 fun h => False.elim (by
    rcases h with h | h | h <;> [exact hne h.symm; linarith; linarith])]
  positivity

/-! ## Conic-Cap Wedges (`VOLUME_CONIC_CAP_WEDGE_WEAK`) -/

private def ccvWedgeProj (r a θ : ℝ) (u : ℂ) : Set (ℝ × ℂ) :=
  ccvCapProj r a ∩ {p | 0 < ang (u⁻¹ * p.2) ∧ ang (u⁻¹ * p.2) < θ}

private lemma ccv_capWedgeProj_meas (r a θ : ℝ) (u : ℂ) :
    MeasurableSet (ccvWedgeProj r a θ u) :=
  (ccv_capProj_meas r a).inter
    ((measurableSet_lt measurable_const (measurable_ang.comp (measurable_const.mul
      measurable_snd))).inter
     (measurableSet_lt (measurable_ang.comp (measurable_const.mul measurable_snd))
       measurable_const))

private lemma ccv_mem_capWedgeProj_iff {w w1 w2 : V3} (e1 e2 e3 : V3)
    (he : Orthonormal3 e1 e2 e3) {b : ℝ} (hb : 0 < b) (hax : (w : V3) = b • e3)
    (hw : w ≠ 0) (h1 : ¬ Collinear3 0 w w1) (r a : ℝ) (hr : 0 ≤ r) (x : V3) :
    x ∈ ccvConicCap 0 w r a ∩ Kepler.Geom.wedge 0 w w1 w2 ↔
      (x ⬝ᵥ e3, zOf e1 e2 x) ∈ ccvWedgeProj r a (azim 0 w w1 w2) (zOf e1 e2 w1) := by
  have he31 : ‖(e3 : V3)‖ = 1 := by
    have h := norm_sq_eq_dot (x := e3); rw [he.2.2.1] at h; nlinarith [norm_nonneg e3]
  have haxD : w = dist w 0 • e3 := by
    rw [dist_zero_right, hax, norm_smul, Real.norm_eq_abs, abs_of_pos hb, he31, mul_one]
  have hax2 : (w - 0 : V3) = dist w 0 • e3 := by rwa [sub_zero]
  rw [Set.mem_inter_iff, ccv_mem_capProj_iff e1 e2 e3 he hb hax r a hr x, ccv_wedge_simple,
    ccvWedgeProj, Set.mem_inter_iff]
  refine and_congr_right fun _ => ?_
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨ha1, ha2⟩ => ?_, fun ⟨ha1, ha2⟩ => ?_⟩
  · have hxnc : ¬ Collinear3 0 w x := fun hc => by
      rw [ccv_azim_eq_zero_of_collinearY 0 w w1 x hc] at ha1; linarith
    rw [azim_eq_ang_of_frame e1 e2 e3 he haxD hw h1 hxnc] at ha1 ha2
    exact ⟨ha1, ha2⟩
  · have hxnc : ¬ Collinear3 0 w x := fun hc => by
      have hz0 : zOf e1 e2 x = 0 := by_contra fun hne =>
        ((zOf_ne_zero_iff he hax2 hw x).1 (by rwa [sub_zero])) hc
      simp [hz0, ang, angArg] at ha1
    rwa [azim_eq_ang_of_frame e1 e2 e3 he haxD hw h1 hxnc]

private lemma ccv_volume_sliceWedgeMin (r a t θ : ℝ) {u : ℂ} (hu : u ≠ 0)
    (ha : 0 < a) (ha1 : a < 1) (hθ0 : 0 ≤ θ) (hθ2π : θ < 2 * Real.pi) (ht : 0 < t) :
    volume (Prod.mk t ⁻¹' ccvWedgeProj r a θ u)
      = ENNReal.ofReal (min (r ^ 2 - t ^ 2) ((1 - a ^ 2) / a ^ 2 * t ^ 2) * θ / 2) := by
  set X := r ^ 2 - t ^ 2
  set Y := (1 - a ^ 2) / a ^ 2 * t ^ 2
  have hY0 : 0 ≤ Y := mul_nonneg (div_nonneg (by nlinarith) (by positivity)) (sq_nonneg t)
  have hpre : Prod.mk t ⁻¹' ccvWedgeProj r a θ u =
      {ζ : ℂ | ‖ζ‖ ^ 2 ≤ X ∧ ‖ζ‖ ^ 2 < Y ∧ 0 < ang (u⁻¹ * ζ) ∧ ang (u⁻¹ * ζ) < θ} := by
    ext ζ
    simp only [Set.mem_preimage, ccvWedgeProj, ccvCapProj, Set.mem_inter_iff, Set.mem_ofPred_eq,
      ccv_cone_sq_lt_iff ha ht (sq_nonneg ‖ζ‖)]
    exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨by linarith, h2, h3, h4⟩,
      fun ⟨h1, h2, h3, h4⟩ => ⟨⟨by linarith, h2⟩, h3, h4⟩⟩
  rw [hpre]
  rcases lt_or_ge X 0 with hXneg | hX0
  · have he : {ζ : ℂ | ‖ζ‖ ^ 2 ≤ X ∧ ‖ζ‖ ^ 2 < Y ∧ 0 < ang (u⁻¹ * ζ) ∧ ang (u⁻¹ * ζ) < θ} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ζ h => by linarith [sq_nonneg ‖ζ‖, h.1]
    rw [he, measure_empty, eq_comm, ENNReal.ofReal_eq_zero]
    have hmin : min X Y ≤ 0 := (min_le_left X Y).trans hXneg.le
    nlinarith
  rcases le_or_gt Y X with hYX | hXY
  · have hset : {ζ : ℂ | ‖ζ‖ ^ 2 ≤ X ∧ ‖ζ‖ ^ 2 < Y ∧ 0 < ang (u⁻¹ * ζ) ∧ ang (u⁻¹ * ζ) < θ} =
        {ζ : ℂ | ‖ζ‖ < Real.sqrt Y ∧ 0 < ang (u⁻¹ * ζ) ∧ ang (u⁻¹ * ζ) < θ} := by
      ext ζ; simp only [Set.mem_ofPred_eq, ← sq_lt_sq₀ (norm_nonneg ζ) (Real.sqrt_nonneg Y),
        Real.sq_sqrt hY0]
      exact ⟨fun ⟨_, h2, h3, h4⟩ => ⟨h2, h3, h4⟩, fun ⟨h2, h3, h4⟩ => ⟨h2.le.trans hYX, h2, h3, h4⟩⟩
    rw [hset, volume_sector_rot hu (Real.sqrt_nonneg Y) hθ0 hθ2π, Real.sq_sqrt hY0, min_eq_right
      hYX]
  · have hset : {ζ : ℂ | ‖ζ‖ ^ 2 ≤ X ∧ ‖ζ‖ ^ 2 < Y ∧ 0 < ang (u⁻¹ * ζ) ∧ ang (u⁻¹ * ζ) < θ} =
        {ζ : ℂ | ‖ζ‖ ≤ Real.sqrt X ∧ 0 < ang (u⁻¹ * ζ) ∧ ang (u⁻¹ * ζ) < θ} := by
      ext ζ; simp only [Set.mem_ofPred_eq, ← sq_le_sq₀ (norm_nonneg ζ) (Real.sqrt_nonneg X),
        Real.sq_sqrt hX0]
      exact ⟨fun ⟨h1, _, h3, h4⟩ => ⟨h1, h3, h4⟩, fun ⟨h1, h3, h4⟩ => ⟨h1, h1.trans_lt hXY, h3, h4⟩⟩
    rw [hset, ccv_volume_sectorClosed hu _ θ (Real.sqrt_nonneg X) hθ0 hθ2π, Real.sq_sqrt hX0,
      min_eq_left hXY.le]

private lemma ccv_volume_conicCapWedge_zero {w w1 w2 : V3} (r a : ℝ) (ha : 0 < a)
    (ha1 : a < 1) (hr : 0 < r) (h1 : ¬ Collinear3 0 w w1) :
    volume (ccvConicCap 0 w r a ∩ Kepler.Geom.wedge 0 w w1 w2)
      = ENNReal.ofReal (azim 0 w w1 w2 * ((1 - a) * r ^ 3) / 3) := by
  have hw : w ≠ 0 := by rintro rfl; exact h1 (collinear3_of_eq rfl)
  obtain ⟨e1, e2, e3, he, halign⟩ := exists_on3_eq_smul w hw
  have hax : w = dist w 0 • e3 := by rwa [dist_zero_right]
  have hbw : 0 < dist w 0 := by rw [dist_zero_right]; exact norm_pos_iff.2 hw
  have hw1u : zOf e1 e2 w1 ≠ 0 := by
    have hax2 : (w - 0 : V3) = dist w 0 • e3 := by rwa [sub_zero]
    simpa using (zOf_ne_zero_iff he hax2 hw w1).2 h1
  set θ := azim 0 w w1 w2
  have hθ0 : 0 ≤ θ := azim_nonneg 0 w w1 w2
  have hθ2π : θ < 2 * Real.pi := azim_lt_two_pi 0 w w1 w2
  have hpre : ccvConicCap 0 w r a ∩ Kepler.Geom.wedge 0 w w1 w2 =
      (fun x : V3 => (x ⬝ᵥ e3, zOf e1 e2 x)) ⁻¹' ccvWedgeProj r a θ (zOf e1 e2 w1) :=
    Set.ext (ccv_mem_capWedgeProj_iff e1 e2 e3 he hbw hax hw h1 r a hr.le)
  rw [hpre, (measurePreserving_proj e1 e2 e3 he).measure_preimage
      (ccv_capWedgeProj_meas r a θ _).nullMeasurableSet,
    Measure.prod_apply (ccv_capWedgeProj_meas r a θ _)]
  have hslice : ∀ t : ℝ, volume (Prod.mk t ⁻¹' ccvWedgeProj r a θ (zOf e1 e2 w1)) =
      if 0 < t then ENNReal.ofReal ((θ / 2) * min (r ^ 2 - t ^ 2) ((1 - a ^ 2) / a ^ 2 * t ^ 2))
      else 0 := fun t => by
    by_cases ht : 0 < t
    · rw [ite_eq_left_iff.2 fun h => absurd ht h,
        ccv_volume_sliceWedgeMin r a t θ hw1u ha ha1 hθ0 hθ2π ht]
      congr 1; ring
    · rw [ite_eq_right_iff.2 fun h => absurd h ht,
        show Prod.mk t ⁻¹' ccvWedgeProj r a θ (zOf e1 e2 w1) = ∅ from
          Set.eq_empty_of_forall_notMem fun ζ h => by
            linarith [mul_nonneg ha.le (Real.sqrt_nonneg (t ^ 2 + ‖ζ‖ ^ 2)), h.1.2],
        measure_empty]
  simp_rw [hslice]
  rw [ccv_lintegral_core r a (θ / 2) hr ha ha1 (by positivity)]
  congr 1; ring

private lemma ccv_measSet_wedge (v0 v1 w1 w2 : V3) :
    MeasurableSet (Kepler.Geom.wedge v0 v1 w1 w2) := by
  classical
  have hempty : ∀ hc : Collinear3 v0 v1 w1, Kepler.Geom.wedge v0 v1 w1 w2 = ∅ := fun hc =>
    Set.eq_empty_of_forall_notMem fun y ⟨_, ha1, _⟩ => by
      have : azim v0 v1 w1 y = 0 := ite_eq_left_iff.2 fun h => absurd (Or.inl hc) h
      linarith
  by_cases hv : v1 = v0
  · subst hv; rw [hempty (collinear3_of_eq rfl)]; exact MeasurableSet.empty
  by_cases hc1 : Collinear3 v0 v1 w1
  · rw [hempty hc1]; exact MeasurableSet.empty
  obtain ⟨e1, e2, e3, he, halign⟩ := exists_on3_eq_smul (v1 - v0) (sub_ne_zero.2 hv)
  have hax : (v1 - v0 : V3) = dist (v1 - v0) 0 • e3 := by rwa [dist_zero_right]
  have hax2 : (v1 - v0 : V3) = dist v1 v0 • e3 := by rwa [dist_eq_norm]
  have hset : Kepler.Geom.wedge v0 v1 w1 w2 =
      (fun y : V3 => zOf e1 e2 (y - v0)) ⁻¹'
        {ζ : ℂ | ζ ≠ 0 ∧ 0 < ang ((zOf e1 e2 (w1 - v0))⁻¹ * ζ) ∧
          ang ((zOf e1 e2 (w1 - v0))⁻¹ * ζ) < azim v0 v1 w1 w2} := by
    ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Kepler.Geom.wedge]
    refine ⟨fun ⟨hnc, ha1, ha2⟩ => ?_, fun ⟨hne0, ha1, ha2⟩ => ?_⟩
    · have hf := azim_eq_ang_of_frame e1 e2 e3 he hax (sub_ne_zero.2 hv)
        (ccv_collinear3_zero_sub.not.1 hc1) (ccv_collinear3_zero_sub.not.1 hnc)
      rw [ccv_azim_sub_self v0 v1 w1 y, hf] at ha1 ha2
      exact ⟨(zOf_ne_zero_iff he hax2 hv y).2 hnc, ha1, ha2⟩
    · have hnc := (zOf_ne_zero_iff he hax2 hv y).1 hne0
      have hf := azim_eq_ang_of_frame e1 e2 e3 he hax (sub_ne_zero.2 hv)
        (ccv_collinear3_zero_sub.not.1 hc1) (ccv_collinear3_zero_sub.not.1 hnc)
      rw [← hf, ← ccv_azim_sub_self v0 v1 w1 y] at ha1 ha2
      exact ⟨hnc, ha1, ha2⟩
  rw [hset]
  have hcont : Continuous fun y : V3 => zOf e1 e2 (y - v0) := by unfold zOf; fun_prop
  have hm : Measurable fun ζ : ℂ => ang ((zOf e1 e2 (w1 - v0))⁻¹ * ζ) :=
    measurable_ang.comp (measurable_const.mul measurable_id)
  exact hcont.measurable ((measurableSet_singleton 0).compl.inter
    ((measurableSet_lt measurable_const hm).inter (measurableSet_lt hm measurable_const)))

theorem measurableConicCapWedge (v0 v1 w1 w2 : V3) (r a : ℝ) :
    MeasurableSet (ccvConicCap v0 v1 r a ∩ Kepler.Geom.wedge v0 v1 w1 w2) :=
  (measurableConicCap v0 v1 r a).inter (ccv_measSet_wedge v0 v1 w1 w2)

theorem volumeConicCapWedgeFormula (v0 v1 w1 w2 : V3) (r a : ℝ) (ha : 0 < a)
    (h1 : ¬ Collinear3 v0 v1 w1) (h2 : ¬ Collinear3 v0 v1 w2) :
    Bornology.IsBounded (ccvConicCap v0 v1 r a ∩ Kepler.Geom.wedge v0 v1 w1 w2) ∧
      MeasurableSet (ccvConicCap v0 v1 r a ∩ Kepler.Geom.wedge v0 v1 w1 w2) ∧
      volume.real (ccvConicCap v0 v1 r a ∩ Kepler.Geom.wedge v0 v1 w1 w2) =
        if 1 ≤ a ∨ r < 0 then 0
        else azim v0 v1 w1 w2 / 3 * (1 - a) * r ^ 3 := by
  have _ := h2
  refine ⟨(boundedConicCap v0 v1 r a).subset Set.inter_subset_left,
    measurableConicCapWedge v0 v1 w1 w2 r a, ?_⟩
  rcases eq_or_ne v1 v0 with rfl | hne
  · exact absurd (collinear3_of_eq rfl) h1
  by_cases hage : 1 ≤ a
  · simp [ccv_conicCap_empty_of_ge v0 v1 r a hage, hage, Measure.real_def]
  by_cases hrneg : r < 0
  · simp [ccv_conicCap_rle0 r a hrneg.le, hrneg, Measure.real_def]
  have ha1 : a < 1 := lt_of_not_ge hage
  have hr0 : 0 ≤ r := not_lt.1 hrneg
  rw [ite_eq_right (not_or.mpr ⟨hage, hrneg⟩)]
  rcases eq_or_lt_of_le hr0 with rfl | hrpos
  · simp [ccv_conicCap_rle0 0 a le_rfl, Measure.real_def]
  · have hkey : volume.real (ccvConicCap v0 v1 r a ∩ Kepler.Geom.wedge v0 v1 w1 w2) =
        volume.real (ccvConicCap 0 (v1 - v0) r a ∩
          Kepler.Geom.wedge 0 (v1 - v0) (w1 - v0) (w2 - v0)) := by
      rw [ccv_conicCap_add_left, ccv_wedge_sub_self,
        ← Set.image_inter (fun _ _ => add_left_cancel), volume_real_add_left]
    rw [hkey, Measure.real_def,
      ccv_volume_conicCapWedge_zero r a ha ha1 hrpos (ccv_collinear3_zero_sub.not.1 h1),
      ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (azim_nonneg ..) (by positivity)) (by
        norm_num)),
      ← ccv_azim_sub_self]
    ring

theorem volumeConicCapWedge (v0 v1 w1 w2 : V3) (r a : ℝ) (ha : 0 < a)
    (h1 : ¬ Collinear3 v0 v1 w1) (h2 : ¬ Collinear3 v0 v1 w2) :
    volume.real (ccvConicCap v0 v1 r a ∩ Kepler.Geom.wedge v0 v1 w1 w2)
      = volume.real (ccvConicCap v0 v1 r a) * azim v0 v1 w1 w2 / (2 * Real.pi) := by
  rw [(volumeConicCapWedgeFormula v0 v1 w1 w2 r a ha h1 h2).2.2, (volumeConicCap v0 v1 r a ha).2]
  by_cases hc : 1 ≤ a ∨ r < 0
  · rw [ite_eq_left_iff.2 fun h => absurd hc h,
      ite_eq_left_iff.2 fun h => absurd (Or.inr hc) h]; ring
  · have hvne : ¬ (v1 = v0 ∨ 1 ≤ a ∨ r < 0) := by
      rintro (rfl | h)
      · exact h1 (collinear3_of_eq rfl)
      · exact hc h
    rw [ite_eq_right_iff.2 fun h => absurd h hc, ite_eq_right_iff.2 fun h => absurd h hvne,
      eq_div_iff (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
    ring

/-! ## `AZIM_EQ_0_PI_IMP_COPLANAR` -/

private lemma ccv_coplanar_comb {a b c y : V3} {s : Set V3} (hs : s ⊆ {a, b, c, y})
    {u v : ℝ} (hy : y - a = u • (b - a) + v • (c - a)) : Coplanar s := by
  refine ⟨a, b, c, fun p hp => ?_⟩
  have haS : a ∈ affineSpan ℝ ({a, b, c} : Set V3) := mem_affineSpan ℝ (by simp)
  have hbS : b ∈ affineSpan ℝ ({a, b, c} : Set V3) := mem_affineSpan ℝ (by simp)
  have hcS : c ∈ affineSpan ℝ ({a, b, c} : Set V3) := mem_affineSpan ℝ (by simp)
  rcases hs hp with rfl | rfl | rfl | hp'
  · exact haS
  · exact hbS
  · exact hcS
  · have hdir : u • (b - a) + v • (c - a) ∈ (affineSpan ℝ ({a, b, c} : Set V3)).direction :=
      Submodule.add_mem _
        (Submodule.smul_mem _ u (AffineSubspace.vsub_mem_direction hbS haS))
        (Submodule.smul_mem _ v (AffineSubspace.vsub_mem_direction hcS haS))
    have hval : p = (u • (b - a) + v • (c - a)) +ᵥ a := by rw [hp', vadd_eq_add, ← hy]; abel
    rw [hval]; exact AffineSubspace.vadd_mem_of_mem_direction hdir haS

theorem AZIM_EQ_0_PI_IMP_COPLANAR (v0 v1 w1 w2 : V3)
    (h : azim v0 v1 w1 w2 = 0 ∨ azim v0 v1 w1 w2 = Real.pi) :
    Coplanar ({v0, v1, w1, w2} : Set V3) := by
  rcases eq_or_ne v0 v1 with rfl | hv01
  · exact ⟨v0, w1, w2, fun p hp => by
      rcases hp with rfl | rfl | rfl | rfl <;> exact mem_affineSpan ℝ (by simp)⟩
  have hv10 : v1 ≠ v0 := hv01.symm
  by_cases hc1 : Collinear3 v0 v1 w1
  · obtain ⟨c, hc⟩ := (collinear3_iff_smul hv10).1 hc1
    exact ccv_coplanar_comb (a := v0) (b := v1) (c := w2) (y := w1)
      (by intro p hp; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢; tauto)
      (u := c) (v := 0) (by simp [hc])
  by_cases hc2 : Collinear3 v0 v1 w2
  · obtain ⟨c, hc⟩ := (collinear3_iff_smul hv10).1 hc2
    exact ccv_coplanar_comb (a := v0) (b := v1) (c := w1) (y := w2) le_rfl
      (u := c) (v := 0) (by simp [hc])
  rcases h with h0 | hpi
  · obtain ⟨c, -, t, hdec⟩ := (affGt_pair_iff hv01 (fun he => hc1 (collinear3_pair_left he))
      (fun he => hc1 (collinear3_pair_right he))).1 ((azim_eq_zero_iff_alt hc1 hc2).1 h0)
    exact ccv_coplanar_comb (a := v0) (b := w1) (c := v1) (y := w2)
      (by intro p hp; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢; tauto) hdec
  · obtain ⟨e1, e2, e3, he, halign⟩ := exists_on3_eq_smul (v1 - v0) (sub_ne_zero.2 hv10)
    have hax : (v1 - v0 : V3) = dist v1 v0 • e3 := by rwa [dist_eq_norm]
    obtain ⟨ψ, r1, r2, hr1, -, hz1, hz2⟩ := azim_frame_spec hc1 hc2 he hax hv10
    rw [hpi] at hz2
    have href1 := rep_of_zOf he hax hv10 w1 ψ r1 hz1
    have href2 := rep_of_zOf he hax hv10 w2 (ψ + Real.pi) r2 hz2
    set t1 := ((w1 - v0) ⬝ᵥ e3) / dist v1 v0
    set t2 := ((w2 - v0) ⬝ᵥ e3) / dist v1 v0
    have hr10 : r1 ≠ 0 := hr1.ne'
    have hA2 : (r2 * Real.cos (ψ + Real.pi)) • e1 + (r2 * Real.sin (ψ + Real.pi)) • e2 =
        (-(r2 / r1)) • ((r1 * Real.cos ψ) • e1 + (r1 * Real.sin ψ) • e2) := by
      rw [Real.cos_add_pi, Real.sin_add_pi, smul_add, smul_smul, smul_smul]
      congr 2 <;> [field_simp; field_simp]
    exact ccv_coplanar_comb (a := v0) (b := w1) (c := v1) (y := w2)
      (by intro p hp; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢; tauto)
      (u := -(r2 / r1)) (v := (r2 / r1) * t1 + t2) (by
        have hrc : (r1 * Real.cos ψ) • e1 + (r1 * Real.sin ψ) • e2 = (w1 - v0) - t1 • (v1 - v0) :=
          by
          rw [href1]; abel
        rw [href2, hA2, hrc]; module)

end Kepler.Text
end

/-! ### Section: `PeriodicModel` -/
section
/-!
# Periodic Cell-Cluster Model (`TARJJUW`, `OXLZLEZ1`, `OXLZLEZ2`)

Defines the periodic cell-cluster model `CcV11` and `weakly_saturated`, proves the
periodicity toolkit (`periodic_nk`, `periodic_mod`, `MOD_INJ1_ALT`, `periodic_sum`),
and establishes the main estimate `GRHIDFA_concl` (Flyspeck `OXLZLEZ2`).
-/


namespace Kepler.Text

open Kepler.Geom Set
open scoped BigOperators

/-! ## Section 1: Public Definitions (`TARJJUW` / `OXLZLEZ1`) -/

/-- HOL `weakly_saturated` (`TARJJUW.hl:21-25`). -/
def weakly_saturated (V : Set V3) (r r' : ℝ) : Prop :=
  ∀ v : V3, 2 ≤ dist (0 : V3) v → dist (0 : V3) v ≤ r' →
    ∃ u : V3, u ∈ V ∧ u ≠ 0 ∧ dist u v < r

/-- HOL `cc_eps` (`OXLZLEZ1.hl:23`). -/
def cc_eps : ℝ := 0.0057

/-- Flyspeck constant `a_spine5` (`sphere.hl:632`). -/
def a_spine5 : ℝ := 0.0560305

/-- Flyspeck constant `b_spine5` (`sphere.hl:634`). -/
def b_spine5 : ℝ := -0.0445813

/-- HOL type `cc_v11` (`OXLZLEZ1.hl:25-27`). -/
structure CcV11 where
  /-- Periodic real-valued data including angles and cell scores. -/
  ccReals : List (ℕ → ℝ)
  /-- Periodic predicates classifying the cells and their neighboring edges. -/
  ccBools : List (ℕ → Prop)
  /-- Number of cells in one full period. -/
  ccCard : ℕ

/-- The real data, predicate data and period of the cell cluster as a tuple. -/
def pair_of_cc_v11 (cc : CcV11) : List (ℕ → ℝ) × (List (ℕ → Prop) × ℕ) :=
  (cc.ccReals, cc.ccBools, cc.ccCard)

/-- List of real-valued quantities indexed by the cell cycle. -/
def cc_real_v11 (cc : CcV11) : List (ℕ → ℝ) := (pair_of_cc_v11 cc).1
/-- List of predicates indexed by the cell cycle. -/
def cc_bool_v11 (cc : CcV11) : List (ℕ → Prop) := (pair_of_cc_v11 cc).2.1
/-- Length of the cell-cluster cycle. -/
def cc_card_v11 (cc : CcV11) : ℕ := (pair_of_cc_v11 cc).2.2

/-- Azimuth angle at the cycle index. -/
def cc_azim_v11 (cc : CcV11) (i : ℕ) : ℝ := (cc_real_v11 cc).getD 0 (fun _ => 0) i
/-- Score contribution assigned to the cell at the cycle index. -/
def cc_gg_v11 (cc : CcV11) (i : ℕ) : ℝ := (cc_real_v11 cc).getD 1 (fun _ => 0) i
/-- Score contribution used when a three-cell precedes the next cell in the cycle. -/
def cc_gg3a_v11 (cc : CcV11) (i : ℕ) : ℝ := (cc_real_v11 cc).getD 2 (fun _ => 0) i
/-- Score contribution used when a three-cell follows the previous cell in the cycle. -/
def cc_gg3b_v11 (cc : CcV11) (i : ℕ) : ℝ := (cc_real_v11 cc).getD 3 (fun _ => 0) i

/-- Subcritical classification at the given cycle index. -/
def cc_subcrit_v11 (cc : CcV11) (i : ℕ) : Prop := (cc_bool_v11 cc).getD 0 (fun _ => False) i
/-- Critical classification at the given cycle index. -/
def cc_crit_v11 (cc : CcV11) (i : ℕ) : Prop := (cc_bool_v11 cc).getD 1 (fun _ => False) i
/-- Supercritical classification at the given cycle index. -/
def cc_supercrit_v11 (cc : CcV11) (i : ℕ) : Prop := (cc_bool_v11 cc).getD 2 (fun _ => False) i
/-- Small-edge condition at the given cycle index. -/
def cc_small_v11 (cc : CcV11) (i : ℕ) : Prop := (cc_bool_v11 cc).getD 3 (fun _ => False) i
/-- Small circumradius condition strengthening the small-edge condition. -/
def cc_small_eta_v11 (cc : CcV11) (i : ℕ) : Prop := (cc_bool_v11 cc).getD 4 (fun _ => False) i
/-- Predicate indicating that the indexed cell is a four-cell. -/
def cc_4cell_v11 (cc : CcV11) (i : ℕ) : Prop := (cc_bool_v11 cc).getD 5 (fun _ => False) i

/-- Require the small-edge condition at two consecutive indices. -/
def cc_hassmall_v11 (cc : CcV11) (i : ℕ) : Prop :=
  cc_small_v11 cc i ∧ cc_small_v11 cc (i + 1)

/-- Identify a subcritical four-cell with two consecutive small edges. -/
def cc_qu_v11 (cc : CcV11) (i : ℕ) : Prop :=
  cc_hassmall_v11 cc i ∧ cc_4cell_v11 cc i ∧ cc_subcrit_v11 cc i

/-- Identify a four-cell outside the subcritical two-small-edge class. -/
def cc_qx_v11 (cc : CcV11) (i : ℕ) : Prop := cc_4cell_v11 cc i ∧ ¬cc_qu_v11 cc i
/-- Identify a cell outside the four-cell class. -/
def cc_qy_v11 (cc : CcV11) (i : ℕ) : Prop := ¬cc_4cell_v11 cc i

/-- HOL `periodic` (`OXLZLEZ1.hl:59`). -/
def periodic {α : Type*} (f : ℕ → α) (n : ℕ) : Prop := ∀ i, f (i + n) = f i

/-- Periodicity and compatibility of the discrete cell classifications. -/
def cc_bool_model_v11 (cc : CcV11) : Prop :=
  cc_card_v11 cc ≠ 0 ∧
  periodic (cc_subcrit_v11 cc) (cc_card_v11 cc) ∧
  periodic (cc_crit_v11 cc) (cc_card_v11 cc) ∧
  periodic (cc_supercrit_v11 cc) (cc_card_v11 cc) ∧
  periodic (cc_small_v11 cc) (cc_card_v11 cc) ∧
  periodic (cc_small_eta_v11 cc) (cc_card_v11 cc) ∧
  periodic (cc_4cell_v11 cc) (cc_card_v11 cc) ∧
  (∀ i, ¬(cc_crit_v11 cc i ∧ cc_supercrit_v11 cc i)) ∧
  (∀ i, ¬(cc_crit_v11 cc i ∧ cc_subcrit_v11 cc i)) ∧
  (∀ i, ¬(cc_supercrit_v11 cc i ∧ cc_subcrit_v11 cc i)) ∧
  (∀ i, cc_4cell_v11 cc i → cc_crit_v11 cc i ∨ cc_subcrit_v11 cc i ∨ cc_supercrit_v11 cc i) ∧
  (∀ i, cc_small_eta_v11 cc i → cc_small_v11 cc i)

/-- Require every cell outside the four-cell class to be followed by a four-cell. -/
def cc_bool_prep_v11 (cc : CcV11) : Prop := ∀ i, cc_qy_v11 cc i → ¬cc_qy_v11 cc (i + 1)

/-- Periodicity, total angle and local score inequalities for the cell cluster. -/
def cc_real_model_v11 (cc : CcV11) : Prop :=
  periodic (cc_azim_v11 cc) (cc_card_v11 cc) ∧
  periodic (cc_gg_v11 cc) (cc_card_v11 cc) ∧
  periodic (cc_gg3a_v11 cc) (cc_card_v11 cc) ∧
  periodic (cc_gg3b_v11 cc) (cc_card_v11 cc) ∧
  (∀ i, (0.606 : ℝ) ≤ cc_azim_v11 cc i) ∧
  (∀ i, cc_4cell_v11 cc i → cc_azim_v11 cc i < 2.8) ∧
  (∑ i ∈ Finset.Icc 0 (cc_card_v11 cc - 1), cc_azim_v11 cc i = 2 * Real.pi) ∧
  ((cc_card_v11 cc = 4 ∧ ∃ i, cc_4cell_v11 cc i ∧ cc_crit_v11 cc i ∧
      cc_qu_v11 cc (i + 1) ∧ cc_qu_v11 cc (i + 2) ∧ cc_qu_v11 cc (i + 3)) →
    (0 : ℝ) ≤ ∑ i ∈ Finset.Icc 0 (cc_card_v11 cc - 1), cc_gg_v11 cc i) ∧
  (∀ i, cc_qu_v11 cc i → -cc_eps ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qu_v11 cc i ∧ ¬cc_small_eta_v11 cc i → cc_eps ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qu_v11 cc i ∧ ¬cc_small_eta_v11 cc (i + 1) → cc_eps ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qu_v11 cc i ∧ cc_qy_v11 cc (i + 1) →
    (0 : ℝ) ≤ cc_gg_v11 cc i + cc_gg3a_v11 cc (i + 1)) ∧
  (∀ i, cc_qu_v11 cc (i + 1) ∧ cc_qy_v11 cc i →
    (0 : ℝ) ≤ cc_gg3b_v11 cc i + cc_gg_v11 cc (i + 1)) ∧
  (∀ i, cc_4cell_v11 cc i → a_spine5 + b_spine5 * cc_azim_v11 cc i ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qu_v11 cc i → (-0.0659 : ℝ) + 0.042 * cc_azim_v11 cc i ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qu_v11 cc i → (-0.0142852 : ℝ) + 0.00609451 * cc_azim_v11 cc i ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qu_v11 cc i → (0.161517 : ℝ) - 0.119482 * cc_azim_v11 cc i ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qx_v11 cc i → (0 : ℝ) ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qx_v11 cc i ∧ 2.3 < cc_azim_v11 cc i → cc_eps ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qx_v11 cc i ∧ cc_hassmall_v11 cc i ∧ cc_qy_v11 cc (i + 1) →
    cc_eps ≤ cc_gg_v11 cc i + cc_gg3a_v11 cc (i + 1)) ∧
  (∀ i, cc_qx_v11 cc (i + 1) ∧ cc_hassmall_v11 cc (i + 1) ∧ cc_qy_v11 cc i →
    cc_eps ≤ cc_gg3b_v11 cc i + cc_gg_v11 cc (i + 1)) ∧
  (∀ i, cc_qx_v11 cc i ∧ cc_small_v11 cc i ∧ ¬cc_small_v11 cc (i + 1) →
    cc_eps ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qx_v11 cc i ∧ cc_small_v11 cc (i + 1) ∧ ¬cc_small_v11 cc i →
    cc_eps ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qx_v11 cc i ∧ cc_hassmall_v11 cc i →
    (0.213849 : ℝ) - 0.119482 * cc_azim_v11 cc i ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qx_v11 cc i ∧ cc_hassmall_v11 cc i ∧ cc_supercrit_v11 cc i →
    (0.00457511 : ℝ) + 0.00609451 * cc_azim_v11 cc i ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qy_v11 cc i → cc_gg3a_v11 cc i + cc_gg3b_v11 cc i ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qy_v11 cc i → (0 : ℝ) ≤ cc_gg3a_v11 cc i) ∧
  (∀ i, cc_qy_v11 cc i → (0 : ℝ) ≤ cc_gg3b_v11 cc i) ∧
  (∀ i, cc_qy_v11 cc i → (0.008 : ℝ) * cc_azim_v11 cc i ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qy_v11 cc i ∧ cc_small_eta_v11 cc i ∧ ¬cc_small_eta_v11 cc (i + 1) ∧
    cc_azim_v11 cc i < 1.074 → a_spine5 + b_spine5 * cc_azim_v11 cc i ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qy_v11 cc i ∧ ¬cc_small_eta_v11 cc i ∧ cc_small_eta_v11 cc (i + 1) ∧
    cc_azim_v11 cc i < 1.074 → a_spine5 + b_spine5 * cc_azim_v11 cc i ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qy_v11 cc i ∧ cc_small_eta_v11 cc i ∧ cc_small_eta_v11 cc (i + 1) →
    a_spine5 + b_spine5 * cc_azim_v11 cc i ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qy_v11 cc i ∧ cc_small_eta_v11 cc i ∧ cc_small_eta_v11 cc (i + 1) ∧
    (1.946 : ℝ) ≤ cc_azim_v11 cc i ∧ cc_azim_v11 cc i ≤ 2.089 →
    (3 : ℝ) * cc_eps ≤ cc_gg_v11 cc i)

/-! ## Section 2: Periodicity Toolkit -/

theorem periodic_nk {α : Type*} {f : ℕ → α} {n : ℕ} (h : periodic f n) (_hn : 0 < n)
    (i k : ℕ) : f (i + k * n) = f i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc]; exact (h (i + k * n)).trans ih

theorem periodic_mod {α : Type*} {f : ℕ → α} {n : ℕ} (h : periodic f n) (hn : n ≠ 0)
    (m : ℕ) : f m = f (m % n) := by
  have h2 : m % n + m / n * n = m := by rw [Nat.mul_comm]; exact Nat.mod_add_div m n
  calc f m = f (m % n + m / n * n) := by rw [h2]
    _ = f (m % n) := periodic_nk h (Nat.pos_of_ne_zero hn) (m % n) (m / n)

theorem MOD_INJ1_ALT {k n : ℕ} (hn : n ≠ 0) (hk : k < n) (hk0 : k ≠ 0) (x : ℕ) :
    x % n ≠ (x + k) % n := by
  intro h
  have hxm : x % n < n := Nat.mod_lt x (Nat.pos_of_ne_zero hn)
  rw [Nat.add_mod, Nat.mod_eq_of_lt hk] at h
  rcases Nat.lt_or_ge (x % n + k) n with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at h; omega
  · have hsplit : x % n + k = (x % n + k - n) + n := by omega
    rw [hsplit, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : x % n + k - n < n)] at h
    exact hk0 (by omega)

theorem periodic_sum {f : ℕ → ℝ} {n : ℕ} (h : periodic f n) (hn : n ≠ 0) (i : ℕ) :
    ∑ x ∈ Finset.Icc i (n - 1 + i), f x = ∑ x ∈ Finset.range n, f x := by
  induction i with
  | zero => rw [Nat.add_zero, ← Nat.range_eq_Icc_zero_sub_one n hn]
  | succ i ih =>
    have heq : n - 1 + (i + 1) = n + i := by omega
    rw [heq]
    have hIcc : Finset.Icc i (n + i) = insert i (Finset.Icc (i + 1) (n + i)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsplit : ∑ x ∈ Finset.Icc i (n + i), f x =
        f i + ∑ x ∈ Finset.Icc (i + 1) (n + i), f x := by
      rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hA : ∑ x ∈ Finset.Icc i (n + i), f x =
        ∑ x ∈ Finset.Icc i (n - 1 + i), f x + f (n + i) := by
      have heq2 : n - 1 + i + 1 = n + i := by omega
      rw [← heq2]; exact Finset.sum_Icc_succ_top (show i ≤ n - 1 + i + 1 by omega) f
    have hper : f (n + i) = f i := by rw [Nat.add_comm]; exact h i
    linarith

/-! ## Section 3: Direct Proof of `GRHIDFA_concl` (HOL `OXLZLEZ2`) -/

private lemma periodic_sum_shift {f : ℕ → ℝ} {n : ℕ} (h : periodic f n) (hn : n ≠ 0) (k : ℕ) :
    ∑ i ∈ Finset.range n, f (k + i) = ∑ i ∈ Finset.range n, f i := by
  rw [← periodic_sum h hn k]
  refine Finset.sum_bij (fun i _ => k + i)
    (fun i hi => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩)
    (fun _ _ _ _ heq => by omega)
    (fun y hy => ⟨y - k, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hy; omega),
      by have := Finset.mem_Icc.mp hy; omega⟩)
    (fun _ _ => rfl)

private lemma sum_range_3 (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range 3, f i = f 0 + f 1 + f 2 := by simp [Finset.sum_range_succ]

private lemma sum_range_4 (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range 4, f i = f 0 + f 1 + f 2 + f 3 := by simp [Finset.sum_range_succ]

private lemma sum_range_5 (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range 5, f i = f 0 + f 1 + f 2 + f 3 + f 4 := by simp [Finset.sum_range_succ]

private lemma pi_two_bounds : (6.283184 : ℝ) < 2 * Real.pi ∧ 2 * Real.pi < 6.283186 :=
  ⟨by linarith [Real.pi_gt_d6], by linarith [Real.pi_lt_d6]⟩

private lemma periodic_qu {cc : CcV11} (hb : cc_bool_model_v11 cc) :
    periodic (cc_qu_v11 cc) (cc_card_v11 cc) := fun i => by
  obtain ⟨_, hp_sub, _, _, hp_sm, _, hp_c4, _⟩ := hb
  change ((cc_small_v11 cc (i + cc_card_v11 cc) ∧ cc_small_v11 cc (i + cc_card_v11 cc + 1)) ∧
      cc_4cell_v11 cc (i + cc_card_v11 cc) ∧ cc_subcrit_v11 cc (i + cc_card_v11 cc)) =
    ((cc_small_v11 cc i ∧ cc_small_v11 cc (i + 1)) ∧ cc_4cell_v11 cc i ∧ cc_subcrit_v11 cc i)
  rw [Nat.add_right_comm, hp_sm i, hp_sm (i + 1), hp_c4 i, hp_sub i]

private lemma periodic_qx {cc : CcV11} (hb : cc_bool_model_v11 cc) :
    periodic (cc_qx_v11 cc) (cc_card_v11 cc) := fun i => by
  have hp_qu := periodic_qu hb
  change (cc_4cell_v11 cc (i + cc_card_v11 cc) ∧ ¬cc_qu_v11 cc (i + cc_card_v11 cc)) =
    (cc_4cell_v11 cc i ∧ ¬cc_qu_v11 cc i)
  rw [hb.2.2.2.2.2.2.1 i, hp_qu i]

private lemma filter_singleton_off {P : ℕ → Prop} [DecidablePred P] {n : ℕ} (hn0 : n ≠ 0)
    (hpP : periodic P n) {k : ℕ} (hk : k ∈ (Finset.range n).filter P)
    (hcard : ((Finset.range n).filter P).card = 1) {d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n) :
    ¬P (k + d) := by
  have hS_eq : (Finset.range n).filter P = {k} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hk, fun x hx => by
      by_contra hne
      have hle := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hx,
        Finset.singleton_subset_iff.mpr hk⟩)
      rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton] at hle; omega⟩
  intro hPkd
  have hmem : (k + d) % n ∈ (Finset.range n).filter P := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero hn0)),
     by rw [← periodic_mod hpP hn0]; exact hPkd⟩
  rw [hS_eq, Finset.mem_singleton] at hmem
  have hklt : k < n := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
  exact MOD_INJ1_ALT hn0 hdn (by omega) k (by rw [Nat.mod_eq_of_lt hklt]; exact hmem.symm)

private lemma filter_not_empty_all {P : ℕ → Prop} [DecidablePred P] {n : ℕ} (hn0 : n ≠ 0)
    (hpP : periodic (fun i => ¬P i) n)
    (h0 : ((Finset.range n).filter (fun i => ¬P i)).card = 0) (i : ℕ) : P i := by
  by_contra hni
  have hmem : i % n ∈ (Finset.range n).filter (fun i => ¬P i) := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero hn0)),
     by rw [← periodic_mod hpP hn0]; exact hni⟩
  have := Finset.card_pos.mpr ⟨i % n, hmem⟩; omega

private lemma cc_right_eps {cc : CcV11} (hr : cc_real_model_v11 cc) (k : ℕ)
    (hy : cc_qy_v11 cc k) (hc4 : cc_4cell_v11 cc (k + 1)) (hsm2 : cc_small_v11 cc (k + 2))
    (hnsme1 : ¬cc_small_eta_v11 cc (k + 1)) :
    cc_eps ≤ cc_gg3b_v11 cc k + cc_gg_v11 cc (k + 1) := by
  by_cases hqu1 : cc_qu_v11 cc (k + 1)
  · linarith [hr.2.2.2.2.2.2.2.2.2.1 (k + 1) ⟨hqu1, hnsme1⟩,
    hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hy]
  · have hqx1 : cc_qx_v11 cc (k + 1) := ⟨hc4, hqu1⟩
    by_cases hsm1 : cc_small_v11 cc (k + 1)
    · exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k ⟨hqx1, ⟨hsm1, hsm2⟩, hy⟩
    · linarith [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (k + 1) ⟨hqx1, hsm2, hsm1⟩,
        hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hy]

private lemma cc_left_eps {cc : CcV11} (hr : cc_real_model_v11 cc) (j : ℕ)
    (hc4 : cc_4cell_v11 cc j) (hy : cc_qy_v11 cc (j + 1)) (hsm0 : cc_small_v11 cc j)
    (hnsme1 : ¬cc_small_eta_v11 cc (j + 1)) :
    cc_eps ≤ cc_gg_v11 cc j + cc_gg3a_v11 cc (j + 1) := by
  by_cases hqu0 : cc_qu_v11 cc j
  · linarith [hr.2.2.2.2.2.2.2.2.2.2.1 j ⟨hqu0, hnsme1⟩,
      hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (j + 1) hy]
  · have hqx0 : cc_qx_v11 cc j := ⟨hc4, hqu0⟩
    by_cases hsm1 : cc_small_v11 cc (j + 1)
    · exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j ⟨hqx0, ⟨hsm0, hsm1⟩, hy⟩
    · linarith [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j ⟨hqx0, hsm0, hsm1⟩,
        hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (j + 1) hy]

private lemma cc_isolated_qu (cc : CcV11) (hb : cc_bool_model_v11 cc) (hp : cc_bool_prep_v11 cc)
    (hr : cc_real_model_v11 cc) (hsum : ∑ i ∈ Finset.range (cc_card_v11 cc), cc_gg_v11 cc i < 0) :
    ∃ i0, cc_qu_v11 cc i0 ∧ cc_gg_v11 cc i0 < 0 ∧
      cc_4cell_v11 cc (i0 + 1) ∧ cc_4cell_v11 cc (i0 + cc_card_v11 cc - 1) := by
  classical
  set n := cc_card_v11 cc
  have hn0 := hb.1
  have hp_qy : periodic (cc_qy_v11 cc) n := fun i => congrArg Not (hb.2.2.2.2.2.2.1 i)
  have hp_qu := periodic_qu hb
  let chg : ℕ → ℝ := fun i =>
    if cc_qy_v11 cc i then cc_gg_v11 cc i - cc_gg3a_v11 cc i - cc_gg3b_v11 cc i
    else cc_gg_v11 cc i + (if cc_qy_v11 cc (i + 1) then cc_gg3a_v11 cc (i + 1) else 0) +
      (if cc_qy_v11 cc (i + n - 1) then cc_gg3b_v11 cc (i + n - 1) else 0)
  have hchg_sum : ∑ i ∈ Finset.range n, chg i = ∑ i ∈ Finset.range n, cc_gg_v11 cc i := by
    let fA : ℕ → ℝ := fun i => if cc_qy_v11 cc i then cc_gg3a_v11 cc i else 0
    let fB : ℕ → ℝ := fun i => if cc_qy_v11 cc i then cc_gg3b_v11 cc i else 0
    have hp_fA : periodic fA n := fun i => by
      simp only [fA, hp_qy i]
      split_ifs
      · exact hr.2.2.1 i
      · rfl
    have hp_fB : periodic fB n := fun i => by
      simp only [fB, hp_qy i]
      split_ifs
      · exact hr.2.2.2.1 i
      · rfl
    have hterm : ∀ i, chg i = cc_gg_v11 cc i + fA (i + 1) - fA i + fB (i + n - 1) - fB i := by
      intro i
      by_cases hy : cc_qy_v11 cc i
      · have hy1 : ¬cc_qy_v11 cc (i + 1) := hp i hy
        have hyp : ¬cc_qy_v11 cc (i + n - 1) := fun h => hp (i + n - 1) h (by
          have : i + n - 1 + 1 = i + n := by omega
          change cc_qy_v11 cc (i + n - 1 + 1)
          rw [this, hp_qy i]; exact hy)
        simp only [chg, fA, fB, hy, hy1, hyp, ↓reduceIte]; ring
      · simp only [chg, fA, fB, hy, ↓reduceIte]; ring
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hA_eq : ∑ i ∈ Finset.range n, fA (i + 1) = ∑ i ∈ Finset.range n, fA i := by
      simpa only [add_comm _ 1] using periodic_sum_shift hp_fA hn0 1
    have hB_eq : ∑ i ∈ Finset.range n, fB (i + n - 1) = ∑ i ∈ Finset.range n, fB i := by
      have h1 : ∀ i, fB (i + n - 1) = fB ((n - 1) + i) := fun i => by congr 1; omega
      simp only [h1]; exact periodic_sum_shift hp_fB hn0 (n - 1)
    linarith
  have hex_neg : ∃ i0 ∈ Finset.range n, chg i0 < 0 := by
    by_contra hall; push Not at hall
    linarith [Finset.sum_nonneg hall]
  obtain ⟨i0, _, hneg⟩ := hex_neg
  by_cases hy : cc_qy_v11 cc i0
  · simp only [chg, hy, ↓reduceIte] at hneg
    linarith [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i0 hy]
  · simp only [chg, hy, ↓reduceIte] at hneg
    have h4 : cc_4cell_v11 cc i0 := by unfold cc_qy_v11 at hy; push Not at hy; exact hy
    have hqu : cc_qu_v11 cc i0 := by
      by_contra hnq
      have h1 : 0 ≤ (if cc_qy_v11 cc (i0 + 1) then cc_gg3a_v11 cc (i0 + 1) else 0) := by
        split <;> [exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ ‹_›; exact
          le_rfl]
      have h2 : 0 ≤ (if cc_qy_v11 cc (i0 + n - 1) then cc_gg3b_v11 cc (i0 + n - 1) else 0) := by
        split <;> [exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ ‹_›; exact
          le_rfl]
      linarith [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i0 ⟨h4, hnq⟩]
    have hc4_next : cc_4cell_v11 cc (i0 + 1) := by
      by_contra hy1
      have h2 : 0 ≤ (if cc_qy_v11 cc (i0 + n - 1) then cc_gg3b_v11 cc (i0 + n - 1) else 0) := by
        split <;> [exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ ‹_›; exact
          le_rfl]
      have hqy1 : cc_qy_v11 cc (i0 + 1) := hy1
      simp only [hqy1, ↓reduceIte] at hneg
      linarith [hr.2.2.2.2.2.2.2.2.2.2.2.1 i0 ⟨hqu, hqy1⟩]
    have hc4_prev : cc_4cell_v11 cc (i0 + n - 1) := by
      by_contra hyp
      have h1 : 0 ≤ (if cc_qy_v11 cc (i0 + 1) then cc_gg3a_v11 cc (i0 + 1) else 0) := by
        split <;> [exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ ‹_›; exact
          le_rfl]
      have hqyp : cc_qy_v11 cc (i0 + n - 1) := hyp
      simp only [hqyp, ↓reduceIte] at hneg
      have hqu' : cc_qu_v11 cc (i0 + n - 1 + 1) := by
        rw [show i0 + n - 1 + 1 = i0 + n by omega, hp_qu i0]; exact hqu
      have hgg_eq : cc_gg_v11 cc (i0 + n - 1 + 1) = cc_gg_v11 cc i0 := by
        rw [show i0 + n - 1 + 1 = i0 + n by omega, hr.2.1 i0]
      linarith [hr.2.2.2.2.2.2.2.2.2.2.2.2.1 (i0 + n - 1) ⟨hqu', hqyp⟩]
    have hnqy1 : ¬cc_qy_v11 cc (i0 + 1) := not_not.mpr hc4_next
    have hnqyp : ¬cc_qy_v11 cc (i0 + n - 1) := not_not.mpr hc4_prev
    simp only [hnqy1, hnqyp, ↓reduceIte, add_zero] at hneg
    exact ⟨i0, hqu, hneg, hc4_next, hc4_prev⟩

private lemma cc_case_a (cc : CcV11) (hb : cc_bool_model_v11 cc) (hr : cc_real_model_v11 cc)
    (hn : cc_card_v11 cc = 5)
    (hSy : (@Finset.filter ℕ (cc_qy_v11 cc) (fun _ => Classical.propDecidable _)
      (Finset.range (cc_card_v11 cc))).card = 1)
    (hsum : ∑ i ∈ Finset.range (cc_card_v11 cc), cc_gg_v11 cc i < 0)
    (haz_sum : ∑ i ∈ Finset.range (cc_card_v11 cc), cc_azim_v11 cc i = 2 * Real.pi)
    (hspine : ∀ az_qy : ℝ,
      ∑ i ∈ (@Finset.filter ℕ (cc_qy_v11 cc) (fun _ => Classical.propDecidable _)
        (Finset.range (cc_card_v11 cc))),
      cc_azim_v11 cc i = az_qy →
      4 * a_spine5 + b_spine5 * (2 * Real.pi) + (0.008 - b_spine5) * az_qy < 0) : False := by
  classical
  let n := cc_card_v11 cc
  have hn0 := hb.1
  have hp_qy : periodic (cc_qy_v11 cc) n := fun i => congrArg Not (hb.2.2.2.2.2.2.1 i)
  let Sy := (Finset.range n).filter (cc_qy_v11 cc)
  have hSy' : Sy.card = 1 := by convert hSy
  obtain ⟨k, hkSy⟩ := Finset.card_pos.mp (by omega : 0 < Sy.card)
  have hqy_k : cc_qy_v11 cc k := (Finset.mem_filter.mp hkSy).2
  have hc4_off : ∀ d, 1 ≤ d → d ≤ 4 → cc_4cell_v11 cc (k + d) := fun d hd1 hd4 => by
    by_contra hqy'
    exact filter_singleton_off hn0 hp_qy hkSy hSy hd1 (by omega) hqy'
  have h5gg := hsum
  rw [← periodic_sum_shift hr.2.1 hn0 k, hn, sum_range_5] at h5gg
  have h5az := haz_sum
  rw [← periodic_sum_shift hr.1 hn0 k, hn, sum_range_5] at h5az
  have hSy_eq : Sy = {k} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hkSy, fun x hx => by
    by_contra hne
    have hle := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hx,
      Finset.singleton_subset_iff.mpr hkSy⟩)
    rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton] at hle; omega⟩
  have hspine_k := hspine (cc_azim_v11 cc k) (by rw [show (Finset.range (cc_card_v11 cc)).filter
    (cc_qy_v11 cc) = Sy from rfl, hSy_eq, Finset.sum_singleton])
  have hpi := pi_two_bounds
  have haz_lt : cc_azim_v11 cc k < 1.074 := by
    by_contra hge; push Not at hge
    norm_num [a_spine5, b_spine5] at hspine_k
    nlinarith [hpi.2]
  have hno_sp : ¬(a_spine5 + b_spine5 * cc_azim_v11 cc k ≤ cc_gg_v11 cc k) := fun hsp0 => by
    have hsp := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h1' := hsp (k + 1) (hc4_off 1 (by omega) (by omega))
    have h2' := hsp (k + 2) (hc4_off 2 (by omega) (by omega))
    have h3' := hsp (k + 3) (hc4_off 3 (by omega) (by omega))
    have h4' := hsp (k + 4) (hc4_off 4 (by omega) (by omega))
    simp only [add_zero] at h5gg h5az
    norm_num [a_spine5, b_spine5] at hsp0 h1' h2' h3' h4'
    linarith [hpi.2]
  have hnsme0 : ¬cc_small_eta_v11 cc k := fun h0' => hno_sp (by
    by_cases h1' : cc_small_eta_v11 cc (k + 1)
    · exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k ⟨hqy_k, h0', h1'⟩
    · exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k ⟨hqy_k, h0', h1',
      haz_lt⟩)
  have hnsme1 : ¬cc_small_eta_v11 cc (k + 1) := fun h1' => hno_sp
    (hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k ⟨hqy_k, hnsme0, h1',
      haz_lt⟩)
  have hqy_k5 : cc_qy_v11 cc (k + 4 + 1) := by rw [show k + 4 + 1 = k + n by omega, hp_qy k]; exact
    hqy_k
  have hnsme5 : ¬cc_small_eta_v11 cc (k + 4 + 1) := by
    rw [show k + 4 + 1 = k + n by omega, hb.2.2.2.2.2.1 k]; exact hnsme0
  have hg3a5 : cc_gg3a_v11 cc (k + 4 + 1) = cc_gg3a_v11 cc k := by
    rw [show k + 4 + 1 = k + n by omega, hr.2.2.1 k]
  have h3ab := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hqy_k
  have h3a_nn := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hqy_k
  have h3b_nn := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hqy_k
  have hgg1_nn : 0 ≤ cc_gg3b_v11 cc k + cc_gg_v11 cc (k + 1) := by
    by_cases hq : cc_qu_v11 cc (k + 1)
    · exact hr.2.2.2.2.2.2.2.2.2.2.2.2.1 k ⟨hq, hqy_k⟩
    · linarith [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (k + 1) ⟨hc4_off 1 (by omega) (by omega),
      hq⟩]
  have hgg4_nn : 0 ≤ cc_gg_v11 cc (k + 4) + cc_gg3a_v11 cc k := by
    by_cases hq : cc_qu_v11 cc (k + 4)
    · rw [← hg3a5]; exact hr.2.2.2.2.2.2.2.2.2.2.2.1 (k + 4) ⟨hq, hqy_k5⟩
    · linarith [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (k + 4) ⟨hc4_off 4 (by omega) (by omega),
      hq⟩]
  have hqu_lo := hr.2.2.2.2.2.2.2.2.1
  have hqx_nn := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  simp only [add_zero] at h5gg
  by_cases hq2 : cc_qu_v11 cc (k + 2) <;> by_cases hq3 : cc_qu_v11 cc (k + 3)
  · have hR := cc_right_eps hr k hqy_k (hc4_off 1 (by omega) (by omega)) hq2.1.1 hnsme1
    have hL := cc_left_eps hr (k + 4) (hc4_off 4 (by omega) (by omega)) hqy_k5 hq3.1.2 hnsme5
    rw [hg3a5] at hL; linarith [hqu_lo (k + 2) hq2, hqu_lo (k + 3) hq3]
  · have hR := cc_right_eps hr k hqy_k (hc4_off 1 (by omega) (by omega)) hq2.1.1 hnsme1
    linarith [hqu_lo (k + 2) hq2, hqx_nn (k + 3) ⟨hc4_off 3 (by omega) (by omega), hq3⟩]
  · have hL := cc_left_eps hr (k + 4) (hc4_off 4 (by omega) (by omega)) hqy_k5 hq3.1.2 hnsme5
    rw [hg3a5] at hL
    linarith [hqx_nn (k + 2) ⟨hc4_off 2 (by omega) (by omega), hq2⟩, hqu_lo (k + 3) hq3]
  · linarith [hqx_nn (k + 2) ⟨hc4_off 2 (by omega) (by omega), hq2⟩,
      hqx_nn (k + 3) ⟨hc4_off 3 (by omega) (by omega), hq3⟩]

private lemma cc_case_b (cc : CcV11) (hb : cc_bool_model_v11 cc) (hr : cc_real_model_v11 cc)
    (hn : cc_card_v11 cc = 4)
    (hSy : (@Finset.filter ℕ (cc_qy_v11 cc) (fun _ => Classical.propDecidable _)
      (Finset.range (cc_card_v11 cc))).card = 1)
    (hsum : ∑ i ∈ Finset.range (cc_card_v11 cc), cc_gg_v11 cc i < 0)
    (haz_sum : ∑ i ∈ Finset.range (cc_card_v11 cc), cc_azim_v11 cc i = 2 * Real.pi) : False := by
  classical
  let n := cc_card_v11 cc
  have hn0 := hb.1
  have hp_qy : periodic (cc_qy_v11 cc) n := fun i => congrArg Not (hb.2.2.2.2.2.2.1 i)
  let Sy := (Finset.range n).filter (cc_qy_v11 cc)
  have hSy' : Sy.card = 1 := by convert hSy
  obtain ⟨k, hkSy⟩ := Finset.card_pos.mp (by omega : 0 < Sy.card)
  have hqy_k : cc_qy_v11 cc k := (Finset.mem_filter.mp hkSy).2
  have hc4_off : ∀ d, 1 ≤ d → d ≤ 3 → cc_4cell_v11 cc (k + d) := fun d hd1 hd3 => by
    by_contra hqy'
    exact filter_singleton_off hn0 hp_qy hkSy hSy hd1 (by omega) hqy'
  have h4gg := hsum; rw [← periodic_sum_shift hr.2.1 hn0 k, hn, sum_range_4] at h4gg
  have h4az := haz_sum; rw [← periodic_sum_shift hr.1 hn0 k, hn, sum_range_4] at h4az
  simp only [add_zero] at h4gg h4az
  have hqy_k4 : cc_qy_v11 cc (k + 3 + 1) := by rw [show k + 3 + 1 = k + n by omega, hp_qy k]; exact
    hqy_k
  have hg3a4 : cc_gg3a_v11 cc (k + 3 + 1) = cc_gg3a_v11 cc k := by
    rw [show k + 3 + 1 = k + n by omega, hr.2.2.1 k]
  have h3ab := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hqy_k
  have h3a_nn := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hqy_k
  have h3b_nn := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hqy_k
  have hqx_nn := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hqu_lo := hr.2.2.2.2.2.2.2.2.1
  have hgg1_nn : 0 ≤ cc_gg3b_v11 cc k + cc_gg_v11 cc (k + 1) := by
    by_cases hq : cc_qu_v11 cc (k + 1)
    · exact hr.2.2.2.2.2.2.2.2.2.2.2.2.1 k ⟨hq, hqy_k⟩
    · linarith [hqx_nn (k + 1) ⟨hc4_off 1 (by omega) (by omega), hq⟩]
  have hgg3_nn : 0 ≤ cc_gg_v11 cc (k + 3) + cc_gg3a_v11 cc k := by
    by_cases hq : cc_qu_v11 cc (k + 3)
    · rw [← hg3a4]; exact hr.2.2.2.2.2.2.2.2.2.2.2.1 (k + 3) ⟨hq, hqy_k4⟩
    · linarith [hqx_nn (k + 3) ⟨hc4_off 3 (by omega) (by omega), hq⟩]
  have hq2 : cc_qu_v11 cc (k + 2) := by
    by_contra hnq; linarith [hqx_nn (k + 2) ⟨hc4_off 2 (by omega) (by omega), hnq⟩]
  have hsme1 : cc_small_eta_v11 cc (k + 1) := by
    by_contra hnsme1
    have hR := cc_right_eps hr k hqy_k (hc4_off 1 (by omega) (by omega)) hq2.1.1 hnsme1
    linarith [hqu_lo (k + 2) hq2]
  have hsme0 : cc_small_eta_v11 cc k := by
    by_contra hnsme0
    have hnsme4 : ¬cc_small_eta_v11 cc (k + 3 + 1) := by
      rw [show k + 3 + 1 = k + n by omega, hb.2.2.2.2.2.1 k]; exact hnsme0
    have hL := cc_left_eps hr (k + 3) (hc4_off 3 (by omega) (by omega)) hqy_k4 hq2.1.2 hnsme4
    rw [hg3a4] at hL; linarith [hqu_lo (k + 2) hq2]
  have hq1 : cc_qu_v11 cc (k + 1) := by
    by_contra hnq1
    have hR := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k
      ⟨⟨hc4_off 1 (by omega) (by omega), hnq1⟩, ⟨hb.2.2.2.2.2.2.2.2.2.2.2 _ hsme1, hq2.1.1⟩, hqy_k⟩
    linarith [hqu_lo (k + 2) hq2]
  have hq3 : cc_qu_v11 cc (k + 3) := by
    by_contra hnq3
    have hsm4 : cc_small_v11 cc (k + 3 + 1) := by
      rw [show k + 3 + 1 = k + n by omega, hb.2.2.2.2.1 k]; exact hb.2.2.2.2.2.2.2.2.2.2.2 _ hsme0
    have hL := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (k + 3)
      ⟨⟨hc4_off 3 (by omega) (by omega), hnq3⟩, ⟨hq2.1.2, hsm4⟩, hqy_k4⟩
    rw [hg3a4] at hL; linarith [hqu_lo (k + 2) hq2]
  have hpi := pi_two_bounds
  by_cases hlt1 : cc_azim_v11 cc k < 1.946
  · linarith [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hqy_k,
      hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (k + 1) hq1,
      hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (k + 2) hq2,
      hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (k + 3) hq3, hpi.1]
  · by_cases hgt2 : 2.089 < cc_azim_v11 cc k
    · linarith [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hqy_k,
        hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (k + 1) hq1,
        hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (k + 2) hq2,
        hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (k + 3) hq3, hpi.2]
    · push Not at hlt1 hgt2
      linarith [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 k
        ⟨hqy_k, hsme0, hsme1, hlt1, hgt2⟩, hqu_lo (k + 1) hq1, hqu_lo (k + 2) hq2, hqu_lo (k + 3)
          hq3]

private lemma cc_case_c (cc : CcV11) (hb : cc_bool_model_v11 cc) (hr : cc_real_model_v11 cc)
    (hn : cc_card_v11 cc = 4)
    (hSy0 : (@Finset.filter ℕ (cc_qy_v11 cc) (fun _ => Classical.propDecidable _)
      (Finset.range (cc_card_v11 cc))).card = 0)
    (hsum : ∑ i ∈ Finset.range (cc_card_v11 cc), cc_gg_v11 cc i < 0)
    (haz_sum : ∑ i ∈ Finset.range (cc_card_v11 cc), cc_azim_v11 cc i = 2 * Real.pi)
    (hsum_icc : ∑ i ∈ Finset.Icc 0 (cc_card_v11 cc - 1), cc_gg_v11 cc i < 0) : False := by
  classical
  let n := cc_card_v11 cc
  have hn0 := hb.1
  have hp_qy : periodic (cc_qy_v11 cc) n := fun i => congrArg Not (hb.2.2.2.2.2.2.1 i)
  have hall_c4 : ∀ i, cc_4cell_v11 cc i := filter_not_empty_all hn0 hp_qy
    (by rw [show (Finset.range n).filter (fun i => ¬cc_4cell_v11 cc i) =
      (Finset.range (cc_card_v11 cc)).filter (cc_qy_v11 cc) from by ext; simp [cc_qy_v11, n]]; exact
        hSy0)
  have hqx_nn := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hqu_lo := hr.2.2.2.2.2.2.2.2.1
  have hall_sm : ∀ i, cc_small_v11 cc i := by
    intro j; by_contra hnsm
    have h4gg := hsum; rw [← periodic_sum_shift hr.2.1 hn0 j, hn, sum_range_4] at h4gg
    simp only [add_zero] at h4gg
    have hnsm4 : ¬cc_small_v11 cc (j + 4) := by rw [← hn, hb.2.2.2.2.1 j]; exact hnsm
    have hqx0 : cc_qx_v11 cc j := ⟨hall_c4 j, fun h => hnsm h.1.1⟩
    have hqx3 : cc_qx_v11 cc (j + 3) := ⟨hall_c4 (j + 3), fun h => hnsm4 h.1.2⟩
    have hsm1 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hsm0 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    by_cases hq1 : cc_qu_v11 cc (j + 1) <;> by_cases hq2 : cc_qu_v11 cc (j + 2)
    · linarith [hsm1 j ⟨hqx0, hq1.1.1, hnsm⟩, hsm0 (j + 3) ⟨hqx3, hq2.1.2, hnsm4⟩,
        hqu_lo (j + 1) hq1, hqu_lo (j + 2) hq2]
    · linarith [hsm1 j ⟨hqx0, hq1.1.1, hnsm⟩, hqx_nn (j + 3) hqx3,
        hqu_lo (j + 1) hq1, hqx_nn (j + 2) ⟨hall_c4 (j + 2), hq2⟩]
    · linarith [hqx_nn j hqx0, hsm0 (j + 3) ⟨hqx3, hq2.1.2, hnsm4⟩,
        hqx_nn (j + 1) ⟨hall_c4 (j + 1), hq1⟩, hqu_lo (j + 2) hq2]
    · linarith [hqx_nn j hqx0, hqx_nn (j + 3) hqx3,
        hqx_nn (j + 1) ⟨hall_c4 (j + 1), hq1⟩, hqx_nn (j + 2) ⟨hall_c4 (j + 2), hq2⟩]
  let Sx := (Finset.range n).filter (cc_qx_v11 cc)
  have hpi := pi_two_bounds
  by_cases hx0 : Sx.card = 0
  · have hqu_all : ∀ i < 4, cc_qu_v11 cc i := fun i hi => by
      by_contra hnq
      have hmem : i ∈ Sx := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨hall_c4 i,
        hnq⟩⟩
      have := Finset.card_pos.mpr ⟨i, hmem⟩; omega
    have h4gg0 := hsum; rw [hn, sum_range_4] at h4gg0
    have h4az0 := haz_sum; rw [hn, sum_range_4] at h4az0
    have h042 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    linarith [h042 0 (hqu_all 0 (by omega)), h042 1 (hqu_all 1 (by omega)),
      h042 2 (hqu_all 2 (by omega)), h042 3 (hqu_all 3 (by omega)), hpi.1]
  · by_cases hx1 : Sx.card = 1
    · obtain ⟨k, hkSx⟩ := Finset.card_pos.mp (by omega : 0 < Sx.card)
      have hqx_k : cc_qx_v11 cc k := (Finset.mem_filter.mp hkSx).2
      have hqu_off : ∀ d, 1 ≤ d → d ≤ 3 → cc_qu_v11 cc (k + d) := fun d hd1 hd3 => by
        by_contra hnq
        exact filter_singleton_off hn0 (periodic_qx hb) hkSx hx1 hd1 (by omega) ⟨hall_c4 (k + d),
          hnq⟩
      rcases hb.2.2.2.2.2.2.2.2.2.2.1 k (hall_c4 k) with hcr | hsub | hsup
      · have hd := hr.2.2.2.2.2.2.2.1 ⟨hn, k, hall_c4 k, hcr, hqu_off 1 (by omega) (by omega),
          hqu_off 2 (by omega) (by omega), hqu_off 3 (by omega) (by omega)⟩
        linarith [hsum_icc]
      · exact hqx_k.2 ⟨⟨hall_sm k, hall_sm (k + 1)⟩, hall_c4 k, hsub⟩
      · have h4gg := hsum; rw [← periodic_sum_shift hr.2.1 hn0 k, hn, sum_range_4] at h4gg
        have h4az := haz_sum; rw [← periodic_sum_shift hr.1 hn0 k, hn, sum_range_4] at h4az
        simp only [add_zero] at h4gg h4az
        have h006 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        linarith [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k
            ⟨hqx_k, ⟨hall_sm k, hall_sm (k + 1)⟩, hsup⟩,
          h006 (k + 1) (hqu_off 1 (by omega) (by omega)),
          h006 (k + 2) (hqu_off 2 (by omega) (by omega)),
          h006 (k + 3) (hqu_off 3 (by omega) (by omega)), hpi.1]
    · have hge2 : (2 : ℝ) ≤ (Sx.card : ℝ) := by exact_mod_cast (show 2 ≤ Sx.card by omega)
      have hbound : ∑ i ∈ Finset.range n, ((if cc_qx_v11 cc i then (0.213849 : ℝ) else 0.161517) -
          0.119482 * cc_azim_v11 cc i) ≤ ∑ i ∈ Finset.range n, cc_gg_v11 cc i := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hxi : cc_qx_v11 cc i
        · simp only [hxi, ↓reduceIte]
          exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i ⟨hxi, ⟨hall_sm i, hall_sm (i +
            1)⟩⟩
        · simp only [hxi, ↓reduceIte]
          exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i
            (by unfold cc_qx_v11 at hxi; push Not at hxi; exact hxi (hall_c4 i))
      have hconst : ∑ i ∈ Finset.range n, (if cc_qx_v11 cc i then (0.213849 : ℝ) else 0.161517) =
          (0.161517 : ℝ) * (n : ℝ) + (0.213849 - 0.161517) * (Sx.card : ℝ) := by
        have h1 : ∀ i, (if cc_qx_v11 cc i then (0.213849 : ℝ) else 0.161517) =
            0.161517 + (if cc_qx_v11 cc i then (0.213849 - 0.161517 : ℝ) else 0) := fun i => by
          split <;> ring
        simp only [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.sum_filter, Sx]; ring
      have hn4r : (n : ℝ) = 4 := by exact_mod_cast hn
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hconst, haz_sum, hn4r] at hbound
      linarith [hpi.2, hge2]

private lemma cc_case_d (cc : CcV11) (hb : cc_bool_model_v11 cc) (hr : cc_real_model_v11 cc)
    (hn : cc_card_v11 cc = 3)
    (hSy0 : (@Finset.filter ℕ (cc_qy_v11 cc) (fun _ => Classical.propDecidable _)
      (Finset.range (cc_card_v11 cc))).card = 0)
    (hsum : ∑ i ∈ Finset.range (cc_card_v11 cc), cc_gg_v11 cc i < 0)
    (haz_sum : ∑ i ∈ Finset.range (cc_card_v11 cc), cc_azim_v11 cc i = 2 * Real.pi) : False := by
  classical
  let n := cc_card_v11 cc
  have hn0 := hb.1
  have hp_qy : periodic (cc_qy_v11 cc) n := fun i => congrArg Not (hb.2.2.2.2.2.2.1 i)
  have hall_c4 : ∀ i, cc_4cell_v11 cc i := filter_not_empty_all hn0 hp_qy
    (by rw [show (Finset.range n).filter (fun i => ¬cc_4cell_v11 cc i) =
      (Finset.range (cc_card_v11 cc)).filter (cc_qy_v11 cc) from by ext; simp [cc_qy_v11, n]]; exact
        hSy0)
  have hqx_nn := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hqu_lo := hr.2.2.2.2.2.2.2.2.1
  have h042 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h3gg := hsum; rw [hn, sum_range_3] at h3gg
  have h3az := haz_sum; rw [hn, sum_range_3] at h3az
  have hpi := pi_two_bounds
  have h_2qx_1qu : ∀ a b c, cc_qx_v11 cc a → cc_qx_v11 cc b → cc_qu_v11 cc c →
      cc_azim_v11 cc a + cc_azim_v11 cc b + cc_azim_v11 cc c = 2 * Real.pi →
      cc_gg_v11 cc a + cc_gg_v11 cc b + cc_gg_v11 cc c < 0 → False := by
    intro a b c hqa hqb hqc haz3 hgg3
    by_cases ha : 2.3 < cc_azim_v11 cc a
    · linarith [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a ⟨hqa, ha⟩, hqx_nn b hqb, hqu_lo c hqc]
    · by_cases hb' : 2.3 < cc_azim_v11 cc b
      · linarith [hqx_nn a hqa, hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b ⟨hqb, hb'⟩, hqu_lo c hqc]
      · push Not at ha hb'
        linarith [hqx_nn a hqa, hqx_nn b hqb, h042 c hqc, hpi.1]
  have h_1qx_2qu : ∀ a b c, cc_qx_v11 cc a → cc_qu_v11 cc b → cc_qu_v11 cc c →
      cc_azim_v11 cc a + cc_azim_v11 cc b + cc_azim_v11 cc c = 2 * Real.pi →
      cc_gg_v11 cc a + cc_gg_v11 cc b + cc_gg_v11 cc c < 0 → False := fun a b c hqa hqb hqc haz3
        hgg3 =>
    by linarith [hqx_nn a hqa, hr.2.2.2.2.2.1 a hqa.1, h042 b hqb, h042 c hqc, hpi.1]
  by_cases hq0 : cc_qu_v11 cc 0 <;> by_cases hq1 : cc_qu_v11 cc 1 <;> by_cases hq2 : cc_qu_v11 cc 2
  · linarith [h042 0 hq0, h042 1 hq1, h042 2 hq2, hpi.1]
  · exact h_1qx_2qu 2 0 1 ⟨hall_c4 2, hq2⟩ hq0 hq1 (by linarith) (by linarith)
  · exact h_1qx_2qu 1 0 2 ⟨hall_c4 1, hq1⟩ hq0 hq2 (by linarith) (by linarith)
  · exact h_2qx_1qu 1 2 0 ⟨hall_c4 1, hq1⟩ ⟨hall_c4 2, hq2⟩ hq0 (by linarith) (by linarith)
  · exact h_1qx_2qu 0 1 2 ⟨hall_c4 0, hq0⟩ hq1 hq2 (by linarith) (by linarith)
  · exact h_2qx_1qu 0 2 1 ⟨hall_c4 0, hq0⟩ ⟨hall_c4 2, hq2⟩ hq1 (by linarith) (by linarith)
  · exact h_2qx_1qu 0 1 2 ⟨hall_c4 0, hq0⟩ ⟨hall_c4 1, hq1⟩ hq2 (by linarith) (by linarith)
  · linarith [hqx_nn 0 ⟨hall_c4 0, hq0⟩, hqx_nn 1 ⟨hall_c4 1, hq1⟩, hqx_nn 2 ⟨hall_c4 2, hq2⟩]

/-- HOL `GRHIDFA_concl` (`OXLZLEZ1.hl:173-174`): a periodic cell-cluster model
cannot have negative total `cc_gg_v11`. -/
theorem GRHIDFA_concl (cc : CcV11) (hb : cc_bool_model_v11 cc) (hp : cc_bool_prep_v11 cc)
    (hr : cc_real_model_v11 cc)
    (hsum_icc : ∑ i ∈ Finset.Icc 0 (cc_card_v11 cc - 1), cc_gg_v11 cc i < (0 : ℝ)) :
    False := by
  classical
  let n := cc_card_v11 cc
  have hn0 := hb.1
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hIcc_eq : Finset.Icc 0 (n - 1) = Finset.range n := (Nat.range_eq_Icc_zero_sub_one n hn0).symm
  have hsum : ∑ i ∈ Finset.range n, cc_gg_v11 cc i < 0 := by rwa [← hIcc_eq]
  have haz_sum : ∑ i ∈ Finset.range n, cc_azim_v11 cc i = 2 * Real.pi := by
    rw [← hIcc_eq]; exact hr.2.2.2.2.2.2.1
  have hpi := pi_two_bounds
  obtain ⟨i0, hqu0, _, hc4_next0, hc4_prev0⟩ := cc_isolated_qu cc hb hp hr hsum
  have hn3 : 3 ≤ n := by
    by_contra hlt
    have hn12 : n = 1 ∨ n = 2 := by omega
    have h_az_hi := hr.2.2.2.2.2.1
    rcases hn12 with hn1 | hn2
    · dsimp only [n] at hn1
      have h1 := haz_sum; rw [← periodic_sum_shift hr.1 hn0 i0, hn1, Finset.sum_range_one, add_zero]
        at h1
      linarith [h_az_hi i0 hqu0.2.1, hpi.1]
    · dsimp only [n] at hn2
      have h1 := haz_sum
      rw [← periodic_sum_shift hr.1 hn0 i0, hn2, Finset.sum_range_succ, Finset.sum_range_one,
        add_zero] at h1
      linarith [h_az_hi i0 hqu0.2.1, h_az_hi (i0 + 1) hc4_next0, hpi.1]
  let S4 := (Finset.range n).filter (cc_4cell_v11 cc)
  let Sy := (Finset.range n).filter (cc_qy_v11 cc)
  have hSy_not : Sy = (Finset.range n).filter (fun i => ¬cc_4cell_v11 cc i) := by
    ext; simp [Sy, cc_qy_v11]
  have hS4_Sy_card : S4.card + Sy.card = n := by
    rw [hSy_not]
    exact (Finset.card_filter_add_card_filter_not (s := Finset.range n) (p := cc_4cell_v11
      cc)).trans
      (Finset.card_range n)
  have hne01 : i0 % n ≠ (i0 + 1) % n := MOD_INJ1_ALT hn0 (by omega) (by omega) i0
  have hne02 : i0 % n ≠ (i0 + n - 1) % n := by
    rw [show i0 + n - 1 = i0 + (n - 1) by omega]; exact MOD_INJ1_ALT hn0 (by omega) (by omega) i0
  have hne12 : (i0 + 1) % n ≠ (i0 + n - 1) % n := by
    have h := MOD_INJ1_ALT hn0 (show n - 2 < n by omega) (by omega) (i0 + 1)
    rwa [show i0 + 1 + (n - 2) = i0 + n - 1 by omega] at h
  have hsub3 : ({i0 % n, (i0 + 1) % n, (i0 + n - 1) % n} : Finset ℕ) ⊆ S4 := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hn_pos),
        by rw [← periodic_mod hb.2.2.2.2.2.2.1 hn0]; exact hqu0.2.1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hn_pos),
        by rw [← periodic_mod hb.2.2.2.2.2.2.1 hn0]; exact hc4_next0⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hn_pos),
        by rw [← periodic_mod hb.2.2.2.2.2.2.1 hn0]; exact hc4_prev0⟩
  have hS4_ge3 : 3 ≤ S4.card := by
    calc 3 = ({i0 % n, (i0 + 1) % n, (i0 + n - 1) % n} : Finset ℕ).card := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hne12]
          · simp [hne01, hne02]
      _ ≤ S4.card := Finset.card_le_card hsub3
  have hspine_ineq : (S4.card : ℝ) * a_spine5 + b_spine5 * (2 * Real.pi) +
      (0.008 - b_spine5) * (∑ i ∈ Sy, cc_azim_v11 cc i) < 0 := by
    have hsplit_gg : ∑ i ∈ Finset.range n, cc_gg_v11 cc i =
        (∑ i ∈ S4, cc_gg_v11 cc i) + (∑ i ∈ Sy, cc_gg_v11 cc i) := by
      rw [hSy_not]
      exact (Finset.sum_filter_add_sum_filter_not (Finset.range n) (cc_4cell_v11 cc) (cc_gg_v11
        cc)).symm
    have hsplit_az : ∑ i ∈ Finset.range n, cc_azim_v11 cc i =
        (∑ i ∈ S4, cc_azim_v11 cc i) + (∑ i ∈ Sy, cc_azim_v11 cc i) := by
      rw [hSy_not]
      exact (Finset.sum_filter_add_sum_filter_not (Finset.range n) (cc_4cell_v11 cc) (cc_azim_v11
        cc)).symm
    have h4_le : (S4.card : ℝ) * a_spine5 + b_spine5 * (∑ i ∈ S4, cc_azim_v11 cc i) ≤
        ∑ i ∈ S4, cc_gg_v11 cc i := by
      calc (S4.card : ℝ) * a_spine5 + b_spine5 * (∑ i ∈ S4, cc_azim_v11 cc i)
          = ∑ i ∈ S4, (a_spine5 + b_spine5 * cc_azim_v11 cc i) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
        _ ≤ ∑ i ∈ S4, cc_gg_v11 cc i :=
            Finset.sum_le_sum fun i hi => hr.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i (Finset.mem_filter.mp
              hi).2
    have hy_le : (0.008 : ℝ) * (∑ i ∈ Sy, cc_azim_v11 cc i) ≤ ∑ i ∈ Sy, cc_gg_v11 cc i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi =>
        hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i (Finset.mem_filter.mp hi).2
    have hlin : (S4.card : ℝ) * a_spine5 + b_spine5 * (2 * Real.pi) +
        (0.008 - b_spine5) * (∑ i ∈ Sy, cc_azim_v11 cc i) =
        ((S4.card : ℝ) * a_spine5 + b_spine5 * (∑ i ∈ S4, cc_azim_v11 cc i)) +
        0.008 * (∑ i ∈ Sy, cc_azim_v11 cc i) := by
      rw [← haz_sum, hsplit_az]; ring
    linarith
  have hS4_le4 : S4.card ≤ 4 := by
    by_contra hge5
    have h5 : (5 : ℝ) ≤ (S4.card : ℝ) := by exact_mod_cast (show 5 ≤ S4.card by omega)
    have hSy_nn : 0 ≤ ∑ i ∈ Sy, cc_azim_v11 cc i :=
      Finset.sum_nonneg fun i _ => by linarith [hr.2.2.2.2.1 i]
    norm_num [a_spine5, b_spine5] at hspine_ineq
    nlinarith [hpi.2]
  have hSy_le1 : Sy.card ≤ 1 := by
    by_contra hge2
    have h2 : (2 : ℝ) ≤ (Sy.card : ℝ) := by exact_mod_cast (show 2 ≤ Sy.card by omega)
    have hSy_az_ge : (Sy.card : ℝ) * 0.606 ≤ ∑ i ∈ Sy, cc_azim_v11 cc i := by
      calc (Sy.card : ℝ) * 0.606 = ∑ _i ∈ Sy, (0.606 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ Sy, cc_azim_v11 cc i := Finset.sum_le_sum fun i _ => hr.2.2.2.2.1 i
    rcases (show S4.card = 3 ∨ S4.card = 4 by omega) with h3 | h4
    · have hS4_eq : S4 = {i0 % n, (i0 + 1) % n, (i0 + n - 1) % n} := by
        refine (Finset.eq_of_subset_of_card_le hsub3 ?_).symm
        rw [h3, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hne12]
        · simp [hne01, hne02]
      have hqy_of : ∀ k, 2 ≤ k → k ≤ n - 2 → cc_qy_v11 cc (i0 + k) := fun k hk1 hk2 hc => by
        have hmem : (i0 + k) % n ∈ S4 := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.mod_lt _ hn_pos), by
            rwa [← periodic_mod hb.2.2.2.2.2.2.1 hn0]⟩
        rw [hS4_eq] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · exact MOD_INJ1_ALT hn0 (by omega : k < n) (by omega) i0 h.symm
        · have h' := MOD_INJ1_ALT hn0 (show k - 1 < n by omega) (by omega) (i0 + 1)
          rw [show i0 + 1 + (k - 1) = i0 + k by omega] at h'; exact h' h.symm
        · have h' := MOD_INJ1_ALT hn0 (show n - 1 - k < n by omega) (by omega) (i0 + k)
          rw [show i0 + k + (n - 1 - k) = i0 + n - 1 by omega] at h'; exact h' h
      exact hp (i0 + 2) (hqy_of 2 (by omega) (by omega)) (hqy_of 3 (by omega) (by omega))
    · have h4r : (S4.card : ℝ) = 4 := by exact_mod_cast h4
      rw [h4r] at hspine_ineq
      norm_num [a_spine5, b_spine5] at hspine_ineq
      nlinarith [hpi.2, hSy_az_ge]
  rcases (show (S4.card = 4 ∧ Sy.card = 1) ∨ (S4.card = 3 ∧ Sy.card = 1) ∨
      (S4.card = 4 ∧ Sy.card = 0) ∨ (S4.card = 3 ∧ Sy.card = 0) by omega) with
    ⟨h4, h1⟩ | ⟨h3, h1⟩ | ⟨h4, h0⟩ | ⟨h3, h0⟩
  · exact cc_case_a cc hb hr (by omega) h1 hsum haz_sum fun az_qy haz => by
      have h4r : (S4.card : ℝ) = 4 := by exact_mod_cast h4
      rwa [← haz, ← h4r]
  · exact cc_case_b cc hb hr (by omega) h1 hsum haz_sum
  · exact cc_case_c cc hb hr (by omega) h0 hsum haz_sum hsum_icc
  · exact cc_case_d cc hb hr (by omega) h0 hsum haz_sum

end Kepler.Text
end
