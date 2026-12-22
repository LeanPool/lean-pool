/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: VoronoiList3, CellClosure, CellCovering
module

public import LeanPool.Kepler.Text.Packing.MarchalCells.Measurability
public import LeanPool.Kepler.Text.Packing.MarchalCells.RadialAnnotations
public import LeanPool.Kepler.Text.Packing.PackDefs.Defs
public import LeanPool.Kepler.Text.Packing.PackDefs.DuunhorOapvion
public import LeanPool.Kepler.Text.Packing.Rogers.PermutationInvariance
public import LeanPool.Kepler.Text.Packing.Rogers.VoronoiAffDim
public import LeanPool.Kepler.Text.Packing.Voronoi.OmegaList
public import Mathlib.Algebra.Module.Submodule.Bilinear
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-!
# Marchal Cells: Radial Cones and Singleton `voronoiList` of Length 3 (`marchal2.hl`, Part 2)

Port of Flyspeck `packing/marchal2.hl` (lines 609–2444):
* Packing-point intersections and 4-point convex hull radiality (`BARV_IMP_u0_IN_V`,
  `ROGERS_INTER_V_LEMMA`, `CONVEX_HULL_4`, `EVENTUALLY_RADIAL_CONVEX_HULL_4_sub1`,
  `U0_NOT_IN_CONVEX_HULL_FROM_ROGERS`).
* Radial-cone containment inside Voronoi cells (`RCONE_GE_TRANS`,
  `RCONE_GE_INTER_VORONOI_CLOSED_PROJECTION_KY_LEMMA`,
  `RCONEGE_INTER_VORONOI_CLOSED_IMP_RCONEGE`).
* Convex hull splitting, affine independence of `barV`, singleton `voronoiList` for
  4-point lists, and furthest-point distance bounds (`CONVEX_HULL_BREAK_KY_LEMMA`,
  `AFF_INDEPENDENT_SET_OF_LIST_BARV`, `VORONOI_LIST_3_SINGLETON_EXPLICIT`,
  `SIMPLEX_FURTHEST_LT_2`, `DIST_BETWEEN_FURTHEST_LT`).
-/

@[expose] public section

/-! ### Section: `VoronoiList3` -/
section
noncomputable section

namespace Kepler.Text

open Kepler.Geom Set MeasureTheory

/-! ## marchal2.hl:609–669 `BARV_IMP_u0_IN_V`, `ROGERS_INTER_V_LEMMA`, `CONVEX_HULL_4` -/

/-- HOL `BARV_IMP_u0_IN_V` (marchal2.hl:609). -/
theorem BARV_IMP_u0_IN_V (V : Set V3) (ul : List V3) (u0 u1 u2 u3 : V3)
    (_hs : saturated V) (_hp : Packing V) (hb : barV V 3 ul) (hul : ul = [u0, u1, u2, u3]) :
    u0 ∈ V :=
  (hb.2 ul ⟨⟨[], (List.append_nil _).symm⟩, by rw [hul]; exact Nat.succ_pos 3⟩).2.1
    (by rw [hul]; simp)

/-- HOL `ROGERS_INTER_V_LEMMA` (marchal2.hl:626). -/
theorem ROGERS_INTER_V_LEMMA (V : Set V3) (ul : List V3) (v : V3)
    (_hs : saturated V) (_hp : Packing V) (_hb : barV V 3 ul)
    (_hv : v ∈ V) (_hr : v ∈ rogers V ul) : v = hdV ul := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul _hb
  have hu0 := BARV_IMP_u0_IN_V V _ u0 u1 u2 u3 _hs _hp _hb rfl
  have hgl := (GLTVHUM_concl V u0 v ⟨_hp, _hs⟩ hu0).2
    ⟨_, _hb, _hr, (TRUNCATE_SIMPLEX_EXPLICIT_0 u0 u1 u2 u3).2.2.2⟩
  change v = u0
  exact dist_eq_zero.mp (le_antisymm (by simpa using hgl v _hv) dist_nonneg)

/-- HOL `CONVEX_HULL_4` (marchal2.hl:669). -/
theorem CONVEX_HULL_4 (a b c d : V3) :
    convexHull ℝ {a, b, c, d} =
      {z | ∃ t1 t2 t3 t4 : ℝ, 0 ≤ t1 ∧ 0 ≤ t2 ∧ 0 ≤ t3 ∧ 0 ≤ t4 ∧
        t1 + t2 + t3 + t4 = 1 ∧ z = t1 • a + t2 • b + t3 • c + t4 • d} := by
  set S : Set V3 := {z | ∃ t1 t2 t3 t4 : ℝ, 0 ≤ t1 ∧ 0 ≤ t2 ∧ 0 ≤ t3 ∧ 0 ≤ t4 ∧
    t1 + t2 + t3 + t4 = 1 ∧ z = t1 • a + t2 • b + t3 • c + t4 • d}
  have hvsub : ({a, b, c, d} : Set V3) ⊆ S := by
    rintro _ (rfl | rfl | rfl | rfl)
    · exact ⟨1, 0, 0, 0, zero_le_one, le_rfl, le_rfl, le_rfl, by norm_num, by simp⟩
    · exact ⟨0, 1, 0, 0, le_rfl, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩
    · exact ⟨0, 0, 1, 0, le_rfl, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩
    · exact ⟨0, 0, 0, 1, le_rfl, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩
  have hvconv : Convex ℝ S := by
    rintro _ ⟨x1, x2, x3, x4, hx1, hx2, hx3, hx4, hxsum, rfl⟩
      _ ⟨y1, y2, y3, y4, hy1, hy2, hy3, hy4, hysum, rfl⟩ u v hu hv huv
    refine ⟨u * x1 + v * y1, u * x2 + v * y2, u * x3 + v * y3, u * x4 + v * y4,
      by positivity, by positivity, by positivity, by positivity,
      by linear_combination u * hxsum + v * hysum + huv,
      by simp only [add_smul, smul_add, smul_smul]; abel⟩
  have hconv := convex_convexHull (𝕜 := ℝ) (s := ({a, b, c, d} : Set V3))
  have ha : a ∈ convexHull ℝ {a, b, c, d} := subset_convexHull ℝ _ (by simp)
  have hb : b ∈ convexHull ℝ {a, b, c, d} := subset_convexHull ℝ _ (by simp)
  have hc : c ∈ convexHull ℝ {a, b, c, d} := subset_convexHull ℝ _ (by simp)
  have hd : d ∈ convexHull ℝ {a, b, c, d} := subset_convexHull ℝ _ (by simp)
  refine Set.Subset.antisymm (convexHull_min hvsub hvconv) ?_
  rintro _ ⟨t1, t2, t3, t4, ht1, ht2, ht3, ht4, htsum, rfl⟩
  rcases eq_or_ne (t3 + t4) 0 with h0 | h0
  · have h3 : t3 = 0 := by linarith
    have h4 : t4 = 0 := by linarith
    simpa [h3, h4] using hconv ha hb ht1 ht2 (by linarith)
  · have hS : 0 < t3 + t4 := lt_of_le_of_ne (by linarith) (Ne.symm h0)
    have h234 : 0 < t2 + t3 + t4 := by linarith
    have hn := hconv hc hd (div_nonneg ht3 hS.le) (div_nonneg ht4 hS.le) (by field_simp)
    have hm := hconv hb hn (div_nonneg ht2 h234.le) (div_nonneg hS.le h234.le)
      (by field_simp [h234.ne']; ring)
    have hz : t1 • a + t2 • b + t3 • c + t4 • d =
        t1 • a + (t2 + t3 + t4) • ((t2 / (t2 + t3 + t4)) • b +
          ((t3 + t4) / (t2 + t3 + t4)) • ((t3 / (t3 + t4)) • c + (t4 / (t3 + t4)) • d)) := by
      simp only [smul_add, smul_smul]; field_simp [h234.ne', hS.ne']; abel
    rw [hz]
    exact hconv ha hm ht1 h234.le (by linarith)

/-! ## marchal2.hl:681–1284 Radiality & elementary helpers -/

/-- HOL `REAL_LE_DIV_SIMPLIFY_KY_LEMMA` (marchal2.hl:681). -/
theorem REAL_LE_DIV_SIMPLIFY_KY_LEMMA (a b c : ℝ) (ha : 0 < a) (hb : b ≤ c / a) :
    a * b ≤ c := by
  linarith [(le_div_iff₀ ha).mp hb]

/-- HOL `EVENTUALLY_RADIAL_CONVEX_HULL_4_sub1` (marchal2.hl:697). -/
theorem EVENTUALLY_RADIAL_CONVEX_HULL_4_sub1 (a b c d : V3)
    (ha : a ∉ convexHull ℝ {b, c, d}) :
    eventuallyRadial_p12 a (convexHull ℝ {a, b, c, d}) := by
  have hc : IsClosed (convexHull ℝ ({b, c, d} : Set V3)) :=
    ((((Set.finite_singleton d).insert c).insert b).isCompact_convexHull ℝ).isClosed
  obtain ⟨f, u, hseple, hfau⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (s := ({b, c, d} : Set V3))) hc ha
  have hfb : f b < u := hseple b (subset_convexHull ℝ _ (by simp))
  have hfc : f c < u := hseple c (subset_convexHull ℝ _ (by simp))
  have hfd : f d < u := hseple d (subset_convexHull ℝ _ (by simp))
  have hw : 0 < f (a - b) := by rw [map_sub]; linarith
  have hsep : ∀ z ∈ convexHull ℝ ({a, b, c, d} : Set V3), f z ≤ f a := fun z hz => by
    rw [CONVEX_HULL_4] at hz
    obtain ⟨t1, t2, t3, t4, _, m2, m3, m4, msum, rfl⟩ := hz
    simp only [map_add, map_smul, smul_eq_mul]
    have hrew : t1 * f a + t2 * f b + t3 * f c + t4 * f d =
        f a - (t2 * (f a - f b) + t3 * (f a - f c) + t4 * (f a - f d)) := by
      linear_combination f a * msum
    linarith [mul_nonneg m2 (show 0 ≤ f a - f b by linarith),
      mul_nonneg m3 (show 0 ≤ f a - f c by linarith),
      mul_nonneg m4 (show 0 ≤ f a - f d by linarith)]
  have hnorm : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun e =>
    ha (e ▸ subset_convexHull ℝ _ (by simp)))
  refine ⟨0, le_rfl, fun ε hε => ?_⟩
  have hδpos : 0 < min ε 1 / (2 * ‖a - b‖) := by positivity
  refine ⟨a + (min ε 1 / (2 * ‖a - b‖)) • (a - b), dist_nonneg, ?_, fun hin => ?_⟩
  · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hδpos,
      show min ε 1 / (2 * ‖a - b‖) * ‖a - b‖ = min ε 1 / 2 by field_simp [hnorm.ne']]
    linarith [min_le_left ε 1]
  · have hbound := hsep _ hin
    rw [map_add, map_smul, smul_eq_mul] at hbound
    nlinarith [mul_pos hδpos hw]

/-- HOL `U0_NOT_IN_CONVEX_HULL_FROM_ROGERS` (marchal2.hl:1014). -/
theorem U0_NOT_IN_CONVEX_HULL_FROM_ROGERS (V : Set V3) (ul : List V3)
    (_hs : saturated V) (_hp : Packing V) (_hb : barV V 3 ul) :
    hdV ul ∉ convexHull ℝ {omegaListN V ul 1, omegaListN V ul 2,
      omegaListN V ul 3} := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul _hb
  have hu0V := BARV_IMP_u0_IN_V V _ u0 u1 u2 u3 _hs _hp _hb rfl
  have hu01 := p12_barV_head_tail_ne _hp _hb
  have hsub : {omegaListN V [u0, u1, u2, u3] 1, omegaListN V [u0, u1, u2, u3] 2,
      omegaListN V [u0, u1, u2, u3] 3} ⊆ voronoiList V (truncateSimplex 1 [u0, u1, u2, u3]) := by
    rintro _ (rfl | rfl | rfl)
    · exact OMEGA_LIST_N_IN_VORONOI_LIST_GEN V _ 3 1 1 _hp _hs _hb (by omega) (by omega)
    · exact OMEGA_LIST_N_IN_VORONOI_LIST_GEN V _ 3 1 2 _hp _hs _hb (by omega) (by omega)
    · exact OMEGA_LIST_N_IN_VORONOI_LIST_GEN V _ 3 1 3 _hp _hs _hb (by omega) (by omega)
  intro hcon
  have hu0mem := convexHull_min hsub (CONVEX_VORONOI_LIST _ _) hcon
  rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2, voronoiList, voronoiSet,
    Set.mem_sInter] at hu0mem
  have h0 : dist u0 u1 ≤ dist u0 u0 := hu0mem _ ⟨u1, by simp, rfl⟩ u0 hu0V
  exact hu01 (dist_eq_zero.1 (le_antisymm (by simpa using h0) dist_nonneg))

/-- HOL `RADIAL_VS_RADIAL_NORM` (marchal2.hl:1151). -/
theorem RADIAL_VS_RADIAL_NORM (r : ℝ) (x : V3) (C : Set V3) :
    radial_p12 r x C ↔ radialNorm_p12 r x C :=
  ⟨fun ⟨hr0, h⟩ => ⟨hr0, fun ε hε => let ⟨u, h1, h2, h3⟩ := h ε hε; ⟨u, ⟨h1, h2⟩, h3⟩⟩,
   fun ⟨hr0, h⟩ => ⟨hr0, fun ε hε => let ⟨u, h1, h3⟩ := h ε hε; ⟨u, h1.1, h1.2, h3⟩⟩⟩

/-- HOL `EVENTUALLY_RADIAL_INTER` (marchal2.hl:1161). -/
theorem EVENTUALLY_RADIAL_INTER (x : V3) (C C' : Set V3)
    (h : eventuallyRadial_p12 x C) (_h' : eventuallyRadial_p12 x C') :
    eventuallyRadial_p12 x (C ∩ C') :=
  let ⟨r, hr0, hr⟩ := h
  ⟨r, hr0, fun ε hε => let ⟨u, h1, h2, h3⟩ := hr ε hε; ⟨u, h1, h2, fun hm => h3 hm.1⟩⟩

/-- HOL `SET_EQ_LEMMA` (marchal2.hl:1242). -/
theorem SET_EQ_LEMMA (A B : Set V3) :
    A = B ↔ ∀ x, (x ∈ A → x ∈ B) ∧ (x ∈ B → x ∈ A) :=
  ⟨fun h _ => h ▸ ⟨id, id⟩, fun h => Set.ext fun x => ⟨(h x).1, (h x).2⟩⟩

/-- HOL `SET_OF_0_TO_3` (marchal2.hl:1245). -/
theorem SET_OF_0_TO_3 : {j : ℕ | j < 4} = {0, 1, 2, 3} := by
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]; omega

/-- HOL `SET_OF_0_TO_2` (marchal2.hl:1260). -/
theorem SET_OF_0_TO_2 : {j : ℕ | j ≤ 2} = {0, 1, 2} := by
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]; omega

/-- HOL `ZERO_LT_SQRT_2` (marchal2.hl:1273). -/
theorem ZERO_LT_SQRT_2 : (1 : ℝ) < Real.sqrt 2 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

/-- HOL `RCONE_GE_TRANS` (marchal2.hl:1284). -/
theorem RCONE_GE_TRANS (a b : V3) (r : ℝ) (x : V3) (t : ℝ) (h0 : 0 ≤ t)
    (hx : a + x ∈ rconeGe a b r) : a + t • x ∈ rconeGe a b r := by
  have hx' : ‖x‖ * dist b a * r ≤ inner ℝ x (b - a) := by
    have h1 : dist (a + x) a * dist b a * r ≤ inner ℝ (a + x - a) (b - a) := by
      rw [inner_eq_dot]; exact hx
    rwa [dist_eq_norm, add_sub_cancel_left] at h1
  suffices h : dist (a + t • x) a * dist b a * r ≤ inner ℝ (a + t • x - a) (b - a) by
    exact h.trans (inner_eq_dot (a + t • x - a) (b - a)).le
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0,
    real_inner_smul_left]
  nlinarith [mul_le_mul_of_nonneg_left hx' h0]

/-! ## marchal2.hl:1302 & :1440 Radial-cone projection & reciprocity -/

/-- HOL `RCONE_GE_INTER_VORONOI_CLOSED_PROJECTION_KY_LEMMA` (marchal2.hl:1302). -/
theorem RCONE_GE_INTER_VORONOI_CLOSED_PROJECTION_KY_LEMMA (a b : V3) (r : ℝ)
    (x : V3) (V : Set V3) (hr : 0 < r) (hab : a ≠ b) (ha : a ∈ V) (hb : b ∈ V)
    (hx : x ∈ rconeGe a b r ∩ voronoiClosed V a) :
    ∃ s, s ∈ convexHull ℝ {a, b} ∧ (x - s) ⬝ᵥ (a - b) = 0 := by
  let _ := ha
  obtain ⟨hcone0, hcell⟩ := hx
  have hconeI : dist x a * dist b a * r ≤ inner ℝ (x - a) (b - a) := by
    rw [inner_eq_dot]; exact hcone0
  have hDposI : 0 < inner ℝ (b - a) (b - a) := by
    rw [real_inner_self_eq_norm_sq]; exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)) 2
  set t : ℝ := inner ℝ (x - a) (b - a) / inner ℝ (b - a) (b - a)
  have htkeyI : inner ℝ (x - a) (b - a) = t * inner ℝ (b - a) (b - a) := by
    simp only [t]; field_simp [hDposI.ne']
  have ht0 : 0 ≤ t := div_nonneg (le_trans (by positivity) hconeI) hDposI.le
  have horthI : inner ℝ (x - (a + t • (b - a))) (b - a) = 0 := by
    rw [show x - (a + t • (b - a)) = (x - a) - t • (b - a) by abel,
      inner_sub_left, real_inner_smul_left, htkeyI, sub_self]
  by_cases htt : t ≤ 1
  · refine ⟨a + t • (b - a), ?_, ?_⟩
    · rw [p12_hull_pair]; exact ⟨1 - t, t, by linarith, ht0, by ring, by module⟩
    · exact (inner_eq_dot (x - (a + t • (b - a))) (a - b)).symm.trans (by
        rw [show a - b = -(b - a) by abel, inner_neg_right, horthI, neg_zero])
  · exfalso
    have hsmul : ∀ c : ℝ, ‖c • (b - a)‖ ^ 2 = c ^ 2 * inner ℝ (b - a) (b - a) := fun c => by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_self_eq_norm_sq]
    have hle2 : ‖x - a‖ ^ 2 ≤ ‖x - b‖ ^ 2 := by
      have h3 := hcell b hb
      rw [dist_eq_norm, dist_eq_norm] at h3
      exact pow_le_pow_left₀ (norm_nonneg _) h3 2
    have hsqA : ‖x - a‖ ^ 2 = ‖x - (a + t • (b - a))‖ ^ 2 + t ^ 2 * inner ℝ (b - a) (b - a) := by
      rw [show x - a = (x - (a + t • (b - a))) + t • (b - a) by abel, norm_add_sq_real,
        real_inner_smul_right, horthI, hsmul]; ring
    have hsqB : ‖x - b‖ ^ 2 = ‖x - (a + t • (b - a))‖ ^ 2 + (1 - t) ^ 2 * inner ℝ (b - a) (b - a) :=
      by
      rw [show x - b = (x - (a + t • (b - a))) + (t - 1) • (b - a) by module, norm_add_sq_real,
        real_inner_smul_right, horthI, hsmul]; ring
    nlinarith only [hle2, hsqA, hsqB, mul_pos hDposI (show (0 : ℝ) < 2 * t - 1 by linarith only
      [htt])]

/-- HOL `RCONEGE_INTER_VORONOI_CLOSED_IMP_RCONEGE` (marchal2.hl:1440). -/
theorem RCONEGE_INTER_VORONOI_CLOSED_IMP_RCONEGE (V : Set V3) (a b : V3) (r : ℝ)
    (x : V3) (hp : Packing V) (hs : saturated V) (ha : a ∈ V) (hb : b ∈ V)
    (hab : a ≠ b) (hr : 0 < r) (hrle : r ≤ 1)
    (hx1 : x ∈ rconeGe a b r) (hx2 : x ∈ voronoiClosed V a) :
    x ∈ rconeGe b a r := by
  let _ := hp; let _ := hs
  obtain ⟨s, hs_seg, hs_orth0⟩ := RCONE_GE_INTER_VORONOI_CLOSED_PROJECTION_KY_LEMMA
    a b r x V hr hab ha hb ⟨hx1, hx2⟩
  rw [p12_hull_pair] at hs_seg
  obtain ⟨u, t, hu, ht0, huw, hs_vec⟩ := hs_seg
  have hsI : inner ℝ (x - s) (b - a) = 0 := by
    have h0 : inner ℝ (x - s) (a - b) = 0 := (inner_eq_dot (x - s) (a - b)).trans hs_orth0
    rw [show b - a = -(a - b) by abel, inner_neg_right, h0, neg_zero]
  have hconeI : dist x a * dist b a * r ≤ inner ℝ (x - a) (b - a) := by
    rw [inner_eq_dot]; exact hx1
  have hDposI : 0 < inner ℝ (b - a) (b - a) := by
    rw [real_inner_self_eq_norm_sq]; exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)) 2
  have hsmul : ∀ c : ℝ, ‖c • (b - a)‖ ^ 2 = c ^ 2 * inner ℝ (b - a) (b - a) := fun c => by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_self_eq_norm_sq]
  have hsa : s - a = t • (b - a) := by rw [← hs_vec, show u = 1 - t by linarith]; module
  have hsb : s - b = -(u • (b - a)) := by rw [← hs_vec, show u = 1 - t by linarith]; module
  have hF1I : inner ℝ (x - a) (b - a) = t * inner ℝ (b - a) (b - a) := by
    rw [show x - a = (x - s) + (s - a) by abel, inner_add_left, hsI, hsa,
      real_inner_smul_left, zero_add]
  have hpytA : ‖x - a‖ ^ 2 = ‖x - s‖ ^ 2 + t ^ 2 * inner ℝ (b - a) (b - a) := by
    rw [show x - a = (x - s) + t • (b - a) by rw [← hsa]; abel, norm_add_sq_real,
      real_inner_smul_right, hsI, hsmul]; ring
  have hpytB : ‖x - b‖ ^ 2 = ‖x - s‖ ^ 2 + u ^ 2 * inner ℝ (b - a) (b - a) := by
    rw [show x - b = (x - s) + -(u • (b - a)) by rw [← hsb]; abel, norm_add_sq_real,
      inner_neg_right, real_inner_smul_right, hsI, norm_neg, hsmul]; ring
  have htu : t ≤ u := by
    have h3 := hx2 b hb
    rw [dist_eq_norm, dist_eq_norm] at h3
    have h6 : ‖x - a‖ ^ 2 ≤ ‖x - b‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    rw [hpytA, hpytB] at h6
    by_contra hcon
    have hlt : 0 < (t - u) * inner ℝ (b - a) (b - a) := mul_pos (by linarith only [hcon]) hDposI
    have hsq : t ^ 2 - u ^ 2 = t - u := by linear_combination (t - u) * huw
    have hsub : (t ^ 2 - u ^ 2) * inner ℝ (b - a) (b - a) = (t - u) * inner ℝ (b - a) (b - a) := by
      rw [hsq]
    linarith only [h6, hlt, hsub]
  suffices h : dist x b * dist a b * r ≤ inner ℝ (x - b) (a - b) by
    exact h.trans (inner_eq_dot (x - b) (a - b)).le
  rcases eq_or_lt_of_le ht0 with rfl | htp
  · have hxa : x = a := dist_eq_zero.mp (by
      by_contra hc
      have hpos : 0 < dist x a * dist b a * r :=
        mul_pos (mul_pos (lt_of_le_of_ne dist_nonneg (Ne.symm hc)) (dist_pos.mpr hab.symm)) hr
      linarith only [hpos, hconeI, hF1I])
    rw [hxa, dist_eq_norm, real_inner_self_eq_norm_sq]
    nlinarith only [hrle, sq_nonneg ‖a - b‖]
  · have hsq2 : (t * ‖x - b‖) ^ 2 ≤ (u * ‖x - a‖) ^ 2 := by
      rw [mul_pow, mul_pow, hpytB, hpytA]
      nlinarith only [sq_nonneg ‖x - s‖, mul_nonneg (sub_nonneg.mpr htu) (add_nonneg hu ht0)]
    have hkey2 : t * ‖x - b‖ ≤ u * ‖x - a‖ :=
      le_of_sq_le_sq hsq2 (mul_nonneg hu (norm_nonneg _))
    have h8I : ‖x - a‖ * ‖b - a‖ * r ≤ t * inner ℝ (b - a) (b - a) := by
      rw [dist_eq_norm, dist_eq_norm] at hconeI; linarith only [hconeI, hF1I]
    have hstep3 : t * ‖x - b‖ * (‖b - a‖ * r) ≤ u * (t * inner ℝ (b - a) (b - a)) :=
      (mul_le_mul_of_nonneg_right hkey2 (mul_nonneg (norm_nonneg _) hr.le)).trans
        (by linear_combination mul_le_mul_of_nonneg_left h8I hu)
    have hgoalI : ‖x - b‖ * (‖b - a‖ * r) ≤ u * inner ℝ (b - a) (b - a) :=
      le_of_mul_le_mul_left (by linarith only [hstep3]) htp
    have h1 : inner ℝ (x - b) (a - b) = u * inner ℝ (b - a) (b - a) := by
      rw [show x - b = (x - s) + -(u • (b - a)) by rw [← hsb]; abel,
        show a - b = -(b - a) by abel, inner_add_left, inner_neg_right, hsI,
        inner_neg_left, inner_neg_right, neg_neg, real_inner_smul_left]; ring
    rw [h1, dist_eq_norm, dist_eq_norm, norm_sub_rev a b, mul_assoc]
    exact hgoalI

/-! ## marchal2.hl:1693–2424 Hull splitting, affine independence, singleton Voronoi, furthest points
-/

/-- HOL `OMEGA_LIST_1_EXPLICIT_NEW` (marchal2.hl:1693). -/
theorem OMEGA_LIST_1_EXPLICIT_NEW (a b c d : V3) (V : Set V3) (ul : List V3)
    (_hs : saturated V) (_hp : Packing V) (hb : barV V 3 ul)
    (hul : ul = [a, b, c, d]) (hh : hl [a, b] < Real.sqrt 2) :
    omegaListN V ul 1 = circumcenter {a, b} := by
  subst hul
  have hb1 : barV V 1 [a, b] :=
    (TRUNCATE_SIMPLEX_EXPLICIT_1 a b c d).2.2 ▸ TRUNCATE_SIMPLEX_BARV V 1 3 _ hb (by omega)
  rw [OMEGA_LIST_TRUNCATE_1, XNHPWAB1 V [a, b] 1 _hp hb1 hh]
  simp

/-- HOL `IN_SET_IMP_IN_CONVEX_HULL_SET` (marchal2.hl:1724). -/
theorem IN_SET_IMP_IN_CONVEX_HULL_SET (a : V3) (S : Set V3) (ha : a ∈ S) :
    a ∈ convexHull ℝ S := subset_convexHull ℝ S ha

/-- HOL `CONVEX_HULL_BREAK_KY_LEMMA` (marchal2.hl:1737). -/
theorem CONVEX_HULL_BREAK_KY_LEMMA (a b c d x : V3) (hx : x ∈ segment ℝ a b) :
    convexHull ℝ {a, b, c, d} =
      convexHull ℝ {a, x, c, d} ∪ convexHull ℝ {x, b, c, d} := by
  obtain ⟨q, k, hq, hk, hqk, hxL⟩ := hx
  have hseg : x ∈ convexHull ℝ ({a, b} : Set V3) := by
    rw [p12_hull_pair]; exact ⟨q, k, hq, hk, hqk, hxL⟩
  have hxh : x ∈ convexHull ℝ ({a, b, c, d} : Set V3) :=
    convexHull_mono (by intro y hy; simp at hy ⊢; tauto) hseg
  have hmono1 : convexHull ℝ {a, x, c, d} ⊆ convexHull ℝ {a, b, c, d} :=
    convexHull_min (by rintro _ (rfl | rfl | rfl | rfl) <;> [exact subset_convexHull ℝ _ (by simp);
      exact hxh; exact subset_convexHull ℝ _ (by simp); exact subset_convexHull ℝ _ (by simp)])
      (convex_convexHull ℝ _)
  have hmono2 : convexHull ℝ {x, b, c, d} ⊆ convexHull ℝ {a, b, c, d} :=
    convexHull_min (by rintro _ (rfl | rfl | rfl | rfl) <;> [exact hxh;
      exact subset_convexHull ℝ _ (by simp); exact subset_convexHull ℝ _ (by simp);
      exact subset_convexHull ℝ _ (by simp)]) (convex_convexHull ℝ _)
  refine Set.Subset.antisymm ?_ (Set.union_subset hmono1 hmono2)
  intro z hz
  rw [CONVEX_HULL_4] at hz
  obtain ⟨t1, t2, t3, t4, ht1, ht2, ht3, ht4, htsum, rfl⟩ := hz
  rcases eq_or_lt_of_le hk with rfl | hkpos
  · have hxa : x = a := by rw [← hxL, show q = 1 by linarith]; simp
    exact Or.inr (by rw [CONVEX_HULL_4]; exact ⟨t1, t2, t3, t4, ht1, ht2, ht3, ht4, htsum, by rw
      [hxa]⟩)
  rcases eq_or_lt_of_le hq with rfl | hqpos
  · have hxb : x = b := by rw [← hxL, show k = 1 by linarith]; simp
    exact Or.inl (by rw [CONVEX_HULL_4]; exact ⟨t1, t2, t3, t4, ht1, ht2, ht3, ht4, htsum, by rw
      [hxb]⟩)
  rcases le_or_gt t2 ((t1 + t2) * k) with hle | hgt
  · refine Or.inl ?_
    rw [CONVEX_HULL_4]
    refine ⟨t1 + t2 - t2 / k, t2 / k, t3, t4,
      sub_nonneg.mpr ((div_le_iff₀ hkpos).mpr hle), div_nonneg ht2 hkpos.le, ht3, ht4, by linarith,
        ?_⟩
    rw [← hxL, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul,
      div_mul_cancel₀ _ hkpos.ne']
    have : t1 + t2 - t2 / k + t2 / k * q = t1 := by
      have := mul_add (t2 / k) q k; rw [hqk, mul_one, div_mul_cancel₀ _ hkpos.ne'] at this; linarith
    rw [this]
  · refine Or.inr ?_
    rw [CONVEX_HULL_4]
    refine ⟨t1 / q, t1 + t2 - t1 / q, t3, t4,
      div_nonneg ht1 hqpos.le, ?_, ht3, ht4, by linarith, ?_⟩
    · rw [sub_nonneg, div_le_iff₀ hqpos]
      linarith only [hgt, show (t1 + t2) * q + (t1 + t2) * k = t1 + t2 by linear_combination (t1 +
        t2) * hqk]
    · rw [← hxL, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hqpos.ne',
        add_assoc (t1 • a) ((t1 / q * k) • b), ← add_smul]
      have : t1 / q * k + (t1 + t2 - t1 / q) = t2 := by
        have := mul_add (t1 / q) q k; rw [hqk, mul_one, div_mul_cancel₀ _ hqpos.ne'] at this;
          linarith
      rw [this]

/-- HOL `CONVEX_HULL_4_SUBSET_AFF_GE_2_2` (marchal2.hl:2002). -/
theorem CONVEX_HULL_4_SUBSET_AFF_GE_2_2 (a b c d : V3) :
    convexHull ℝ {a, b, c, d} ⊆ affGe {a, b} {c, d} := by
  have hfin : (({a, b} : Set V3) ∪ {c, d}).Finite := by simp
  refine convexHull_min ?_ (p12_convex_affGe hfin)
  rintro _ (rfl | rfl | rfl | rfl)
  · exact p12_mem_affGe_vertex hfin (by simp)
  · exact p12_mem_affGe_vertex hfin (by simp)
  · exact p12_mem_affGe_vertex_t hfin (by simp)
  · exact p12_mem_affGe_vertex_t hfin (by simp)

/-- HOL `AFF_INDEPENDENT_SET_OF_LIST_BARV` (marchal2.hl:2117). -/
theorem AFF_INDEPENDENT_SET_OF_LIST_BARV (V : Set V3) (ul : List V3)
    (_hp : Packing V) (_hs : saturated V) (_hb : barV V 3 ul) :
    ¬affineDependent (ul.toFinset : Set V3) := by
  have hcard : Nat.card (ul.toFinset : Set V3) ≤ 4 := by
    rw [Nat.card_coe_set_eq, ncard_coe_finset]
    exact (List.toFinset_card_le ul).trans _hb.1.le
  have hdim := MHFTTZN1 V ul 3 _hp _hb
  exact p6_affdep_of_dim (ul.toFinset : Set V3) ul.toFinset.finite_toSet (by omega)

/-- HOL `VORONOI_LIST_3_SINGLETON_EXPLICIT` (marchal2.hl:2231). -/
theorem VORONOI_LIST_3_SINGLETON_EXPLICIT (V : Set V3) (ul : List V3)
    (_hp : Packing V) (_hs : saturated V) (_hb : barV V 3 ul) :
    ∃ a, voronoiList V ul = {a} ∧ a = circumcenter (ul.toFinset : Set V3) ∧
      hl ul = dist (hdV ul) a := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul _hb
  have hvn := _hb.2 [u0, u1, u2, u3] ⟨⟨[], (List.append_nil _).symm⟩, by simp⟩
  have hdim0 : affDim (voronoiList V [u0, u1, u2, u3]) = 0 := by
    have := hvn.2.2
    simp at this
    omega
  obtain ⟨a, ha⟩ := affDim_eq_zero_iff.1 hdim0
  have hamem : a ∈ voronoiList V [u0, u1, u2, u3] := ha ▸ rfl
  have hcell : ∀ u ∈ ([u0, u1, u2, u3].toFinset : Set V3), ∀ w ∈ V, dist a u ≤ dist a w := fun u hu
    w hw =>
    Set.mem_sInter.1 hamem _ ⟨u, hu, rfl⟩ w hw
  have hu0 : u0 ∈ ([u0, u1, u2, u3].toFinset : Set V3) := by simp
  have hcell' : ∀ u ∈ ([u0, u1, u2, u3].toFinset : Set V3), dist a u = dist a u0 := fun u hu =>
    le_antisymm (hcell u hu u0 (hvn.2.1 hu0)) (hcell u0 hu0 u (hvn.2.1 hu))
  have hdep := AFF_INDEPENDENT_SET_OF_LIST_BARV V [u0, u1, u2, u3] _hp _hs _hb
  have hne : ([u0, u1, u2, u3].toFinset : Set V3) ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨u0, hu0⟩
  have hdir : vectorSpan ℝ ([u0, u1, u2, u3].toFinset : Set V3) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      have hdim3 := MHFTTZN1 V [u0, u1, u2, u3] 3 _hp _hb
      rw [affDim_ne_empty hne] at hdim3
      rw [finrank_euclideanSpace_fin]; omega)
  have hspanmem : a ∈ (affineSpan ℝ ([u0, u1, u2, u3].toFinset : Set V3) : Set V3) := by
    have hdir2 : a - u0 ∈ (affineSpan ℝ ([u0, u1, u2, u3].toFinset : Set V3)).direction := by
      rw [direction_affineSpan, hdir]; trivial
    simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction hdir2 (subset_affineSpan ℝ _
      hu0)
  have hac := OAPVION3 ([u0, u1, u2, u3].toFinset : Set V3) hdep a hspanmem ⟨dist a u0, hcell'⟩
  refine ⟨a, ha, hac, ?_⟩
  have hO2 := OAPVION2 ([u0, u1, u2, u3].toFinset : Set V3) hdep u0 hu0
  change radV ([u0, u1, u2, u3].toFinset : Set V3) = dist u0 a
  rw [hO2, ← hac, dist_comm]

/-- HOL `SIMPLEX_FURTHEST_LT_2` (marchal2.hl:2393). -/
theorem SIMPLEX_FURTHEST_LT_2 {x : V3} (a : V3) (s : Set V3) (hs : s.Finite)
    (hx : x ∈ convexHull ℝ s) (hxs : x ∉ s) :
    ∃ y, y ∈ s ∧ ‖x - a‖ < ‖y - a‖ := by
  classical
  let T := hs.toFinset
  have hxT : x ∈ convexHull ℝ (T : Set V3) := by simpa [T, hs.coe_toFinset] using hx
  rw [Finset.convexHull_eq] at hxT
  obtain ⟨w, hw0, hw1, hcm⟩ := hxT
  have hxsum : (∑ y ∈ T, w y • y) = x := (Finset.centerMass_eq_of_sum_1 T id hw1).symm.trans hcm
  obtain ⟨q, hqT, hqw⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hw1]; norm_num : (∑ y ∈ T, w
    y) ≠ 0)
  have h2pts : ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧ w i ≠ 0 ∧ w j ≠ 0 := by
    by_contra hc
    have hzall : ∀ y ∈ T, y ≠ q → w y = 0 := fun y hyT hyq => by
      by_contra hwy; exact hc ⟨y, hyT, q, hqT, hyq, hwy, hqw⟩
    have hwq1 : w q = 1 := by
      rw [← hw1, Finset.sum_eq_single q (fun y hyT hyq => hzall y hyT hyq) (fun h => absurd hqT h)]
    have hxeq : x = q := by
      rw [← hxsum, Finset.sum_eq_single q (fun y hyT hyq => by rw [hzall y hyT hyq, zero_smul])
        (fun h => absurd hqT h), hwq1, one_smul]
    exact hxs (hxeq ▸ hs.mem_toFinset.mp hqT)
  obtain ⟨i, hiT, j, hjT, hij, hwi, hwj⟩ := h2pts
  have hIm : (T.image fun y => dist y a).Nonempty := Finset.image_nonempty.2 ⟨i, hiT⟩
  let r : ℝ := (T.image fun y => dist y a).max' hIm
  obtain ⟨ystar, hyt, hrdist⟩ := Finset.mem_image.mp (Finset.max'_mem _ hIm)
  have hzlt : (∑ y ∈ T, w y • (y - a)) = x - a := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hxsum, hw1, one_smul]
  have hmain := norm_sum_lt_of_strictConvexSpace (t := T) (w := w) (r := r) (z := fun y => y - a)
    hw0 hw1 hiT hjT (fun h => hij (sub_left_inj.mp h)) hwi hwj
    (fun y hy => dist_eq_norm y a ▸ Finset.le_max' (T.image fun z => dist z a) (dist y a)
      (Finset.mem_image_of_mem (fun z => dist z a) hy))
  have hlt : ‖x - a‖ < ‖ystar - a‖ := by simpa [r, hzlt, ← hrdist, dist_eq_norm] using hmain
  exact ⟨ystar, hs.mem_toFinset.mp hyt, hlt⟩

/-- HOL `DIST_BETWEEN_FURTHEST_LT` (marchal2.hl:2424). -/
theorem DIST_BETWEEN_FURTHEST_LT (x a b s : V3) (hs : s ∈ segment ℝ a b)
    (hsa : s ≠ a) (hsb : s ≠ b) (hab : a ≠ b)
    (hd : dist x b ≤ dist x a) : dist x s < dist x a := by
  obtain ⟨u, t, hu, ht0, hut, hse⟩ := hs
  have hu' : u = 1 - t := by linarith
  subst hu'
  have htpos : 0 < t := lt_of_le_of_ne ht0 fun h => hsa (by rw [← hse, ← h]; simp)
  have hupos : 0 < 1 - t := lt_of_le_of_ne hu fun h => hsb (by
    rw [← hse, show t = 1 by linarith]
    simp)
  have hids : x - s = (1 - t) • (x - a) + t • (x - b) := by rw [← hse]; module
  have hsq : ‖x - s‖ ^ 2 = (1 - t) * ‖x - a‖ ^ 2 + t * ‖x - b‖ ^ 2 - t * (1 - t) * ‖b - a‖ ^ 2 := by
    have hnorm : ∀ w : V3, ‖w‖ ^ 2 = inner ℝ w w := fun w => (real_inner_self_eq_norm_sq w).symm
    rw [hids, show b - a = (x - a) - (x - b) by abel]
    simp only [hnorm, inner_sub_right, inner_sub_left, inner_add_left, inner_add_right,
      real_inner_smul_right, real_inner_comm]
    ring
  have hdb : ‖x - b‖ ^ 2 ≤ ‖x - a‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by simpa [dist_eq_norm]
    using hd) 2
  have hpos : 0 < t * (1 - t) * ‖b - a‖ ^ 2 :=
    mul_pos (mul_pos htpos hupos) (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)) 2)
  have hlt2 : ‖x - s‖ ^ 2 < ‖x - a‖ ^ 2 := by
    linarith only [hsq, hpos, mul_le_mul_of_nonneg_left hdb ht0]
  rw [dist_eq_norm, dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hlt2

end Kepler.Text
end
end

/-! ### Section: `CellClosure` -/
section
/-!
# Marchal Cells: `MXI_EXPLICIT`, `CLOSED_MCELL`, Projections, and `leftActionList` (`marchal2.hl`,
Part 3)

Port of Flyspeck `packing/marchal2.hl` (lines 2445–6594):
* Explicit Rogers simplex and `mxi` characterizations (`ROGERS_EXPLICIT`,
  `CLOSEST_POINT_SING`, `MXI_EXPLICIT`, `CONVEX_HULL_4_IMP_2_2`, `MXI_EXPLICIT_OLD`).
* Closedness of every Marchal cell `mcell k V ul` (`CLOSED_MCELL`).
* Orthogonal projection `proj_point`, affine-hull lemmas (`PARALLEL_PROJECTION`,
  `TRANSLATE_AFFINE_KY_LEMMA1`, `IN_AFFINE_HULL_KY_LEMMA3*`), and `S₃` permutation
  preservation (`LEFT_ACTION_LIST_PROPERTIES_p12`).
-/

noncomputable section

namespace Kepler.Text

open Kepler.Geom Set MeasureTheory

/-! ## `ROGERS_EXPLICIT`, `CLOSEST_POINT_SING`, `MXI_EXPLICIT`, `CONVEX_HULL_4_IMP_2_2` -/

theorem ROGERS_EXPLICIT (V : Set V3) (ul : List V3)
    (_hs : saturated V) (_hp : Packing V) (hb : barV V 3 ul) :
    rogers V ul = convexHull ℝ {hdV ul, omegaListN V ul 1, omegaListN V ul 2,
      omegaListN V ul 3} := by
  have h4 : ul.length = 4 := hb.1
  refine congrArg (convexHull ℝ) (Set.ext fun y => ?_)
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨j, hj, hy⟩ => ?_, fun h => ?_⟩
  · rw [h4] at hj; subst hy; interval_cases j <;> simp [hdV, omegaListN]
  · rcases h with rfl | rfl | rfl | rfl
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨2, by omega, rfl⟩
    · exact ⟨3, by omega, rfl⟩

theorem CLOSEST_POINT_SING (a b : V3) : closestPoint {a} b = a :=
  Set.mem_singleton_iff.mp
    (Classical.epsilon_spec (p := fun y : V3 => y ∈ ({a} : Set V3) ∧
        ∀ z ∈ ({a} : Set V3), dist b y ≤ dist b z)
      ⟨a, Set.mem_singleton a, fun _ hz => (Set.mem_singleton_iff.mp hz) ▸ le_rfl⟩).1

theorem MXI_EXPLICIT (V : Set V3) (ul : List V3) (u0 u1 u2 u3 : V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul)
    (hul : ul = [u0, u1, u2, u3]) (h2 : hl (truncateSimplex 2 ul) < Real.sqrt 2)
    (h3 : Real.sqrt 2 ≤ hl ul) :
    ∃ s : V3, s ∈ segment ℝ (omegaListN V ul 2) (omegaListN V ul 3) ∧
      dist (hdV ul) s = Real.sqrt 2 ∧ s = mxi V ul := by
  subst hul
  have hTR2 : truncateSimplex 2 [u0, u1, u2, u3] = [u0, u1, u2] :=
    (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2
  have hbar2 : barV V 2 [u0, u1, u2] := by
    simpa [hTR2] using TRUNCATE_SIMPLEX_BARV V 2 3 [u0, u1, u2, u3] hb (by omega)
  have hl2' : hl [u0, u1, u2] < Real.sqrt 2 := hTR2 ▸ h2
  have hlt2 : dist u0 (omegaListN V [u0, u1, u2, u3] 2) < Real.sqrt 2 := by
    rw [OMEGA_LIST_TRUNCATE_2 V u0 u1 u2 u3, XNHPWAB1 V [u0, u1, u2] 2 hp hbar2 hl2', dist_comm]
    change dist (circumcenter ([u0, u1, u2].toFinset : Set V3)) (hdV [u0, u1, u2]) < Real.sqrt 2
    rw [← HL_EQ_DIST0 V 2 [u0, u1, u2] hp hbar2]
    exact hl2'
  obtain ⟨a, ha1, -, ha3⟩ := VORONOI_LIST_3_SINGLETON_EXPLICIT V [u0, u1, u2, u3] hp hs hb
  have hw3e : omegaListN V [u0, u1, u2, u3] 3 = a := by
    change closestPoint (voronoiList V (truncateSimplex 3 [u0, u1, u2, u3]))
      (omegaListN V [u0, u1, u2, u3] 2) = a
    rw [TRUNCATE_SIMPLEX_EXPLICIT_3 u0 u1 u2 u3, ha1]
    exact CLOSEST_POINT_SING a _
  have hge3 : Real.sqrt 2 ≤ dist u0 (omegaListN V [u0, u1, u2, u3] 3) := by
    rw [hw3e]; exact ha3 ▸ h3
  obtain ⟨c, hcseg, hcdist⟩ := SEGMENT_INTER_CBALL_LEMMA u0 (Real.sqrt 2)
    (omegaListN V [u0, u1, u2, u3] 2) (omegaListN V [u0, u1, u2, u3] 3) hlt2.le hge3
  have hmxiP : mxi V [u0, u1, u2, u3] ∈ convexHull ℝ
        {omegaListN V [u0, u1, u2, u3] 2, omegaListN V [u0, u1, u2, u3] 3} ∧
      dist (mxi V [u0, u1, u2, u3]) (hdV [u0, u1, u2, u3]) = Real.sqrt 2 := by
    unfold mxi
    simp only [not_le.mpr h2, ↓reduceIte]
    exact Classical.epsilon_spec (show ∃ y : V3,
        y ∈ convexHull ℝ {omegaListN V [u0, u1, u2, u3] 2, omegaListN V [u0, u1, u2, u3] 3} ∧
        dist y (hdV [u0, u1, u2, u3]) = Real.sqrt 2 from
      ⟨c, by rw [p12_hull_pair]; exact hcseg, by rw [dist_comm]; exact hcdist⟩)
  exact ⟨mxi V [u0, u1, u2, u3], by rw [← p12_hull_pair]; exact hmxiP.1,
    (dist_comm _ _).trans hmxiP.2, rfl⟩

theorem CONVEX_HULL_4_IMP_2_2 (a b c d p : V3) (hp : p ∈ convexHull ℝ {a, b, c, d}) :
    ∃ m n : V3, p ∈ segment ℝ m n ∧ m ∈ segment ℝ a b ∧ n ∈ segment ℝ c d := by
  rw [CONVEX_HULL_4 a b c d] at hp
  obtain ⟨t1, t2, t3, t4, ht1, ht2, ht3, ht4, htsum, rfl⟩ := hp
  rcases eq_or_ne (t3 + t4) 0 with h0 | h0
  · have h3 : t3 = 0 := by linarith
    have h4 : t4 = 0 := by linarith
    simp only [h3, h4, zero_smul, add_zero]
    exact ⟨t1 • a + t2 • b, d, left_mem_segment ℝ _ _,
      ⟨t1, t2, ht1, ht2, by linarith, rfl⟩, right_mem_segment ℝ c d⟩
  · rcases eq_or_ne (t1 + t2) 0 with h0' | h0'
    · have h1 : t1 = 0 := by linarith
      have h2 : t2 = 0 := by linarith
      simp only [h1, h2, zero_smul, zero_add]
      exact ⟨a, t3 • c + t4 • d, right_mem_segment ℝ _ _,
        left_mem_segment ℝ a b, ⟨t3, t4, ht3, ht4, by linarith, rfl⟩⟩
    · have hM : 0 < t1 + t2 := lt_of_le_of_ne (by linarith) (Ne.symm h0')
      have hN : 0 < t3 + t4 := lt_of_le_of_ne (by linarith) (Ne.symm h0)
      refine ⟨(t1 / (t1 + t2)) • a + (t2 / (t1 + t2)) • b,
        (t3 / (t3 + t4)) • c + (t4 / (t3 + t4)) • d,
        ⟨t1 + t2, t3 + t4, hM.le, hN.le, by linarith, ?_⟩,
        ⟨t1 / (t1 + t2), t2 / (t1 + t2), div_nonneg ht1 hM.le, div_nonneg ht2 hM.le,
          by field_simp [hM.ne'], rfl⟩,
        ⟨t3 / (t3 + t4), t4 / (t3 + t4), div_nonneg ht3 hN.le, div_nonneg ht4 hN.le,
          by field_simp [hN.ne'], rfl⟩⟩
      simp only [smul_add, smul_smul]
      field_simp [hM.ne', hN.ne']
      abel

theorem MXI_EXPLICIT_OLD (V : Set V3) (ul : List V3) (u0 u1 u2 u3 : V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul)
    (hul : ul = [u0, u1, u2, u3]) (h2 : hl (truncateSimplex 2 ul) < Real.sqrt 2)
    (h3 : Real.sqrt 2 ≤ hl ul) :
    ∃ s : V3, s ∈ segment ℝ (omegaListN V ul 2) (omegaListN V ul 3) ∧
      dist u0 s = Real.sqrt 2 ∧ s = mxi V ul := by
  subst hul; exact MXI_EXPLICIT V _ u0 u1 u2 u3 hs hp hb rfl h2 h3

/-! ## `CLOSED_MCELL` -/

private theorem p12_mcell2_affGe_disjoint (V : Set V3) (ul : List V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul)
    (h3 : Real.sqrt 2 ≤ hl ul) :
    Disjoint ({hdV ul, hdV ul.tail} : Set V3) ({mxi V ul, omegaListN V ul 3} : Set V3) := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hb
  have hu0V : u0 ∈ V := BARV_IMP_u0_IN_V V [u0, u1, u2, u3] u0 u1 u2 u3 hs hp hb rfl
  have hu1V : u1 ∈ V :=
    (hb.2 [u0, u1] ⟨⟨[u2, u3], rfl⟩, by norm_num⟩).2.1 (by simp)
  have hu01 : u0 ≠ u1 := p12_barV_head_tail_ne hp hb
  have hω_vor : ∀ {i : ℕ} {v : V3}, i = 2 ∨ i = 3 → v ∈ ({u0, u1} : Set V3) →
      omegaListN V [u0, u1, u2, u3] i ∈ voronoiClosed V v := by
    intro i v hi hv
    have hmem := OMEGA_LIST_N_IN_VORONOI_LIST V [u0, u1, u2, u3] 3 i hb (by omega)
    refine Set.mem_sInter.mp hmem _ ⟨v, ?_, rfl⟩
    rcases hi with rfl | rfl
    · rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2]
      rcases hv with rfl | rfl <;> simp
    · rw [TRUNCATE_SIMPLEX_EXPLICIT_3 u0 u1 u2 u3]
      rcases hv with rfl | rfl <;> simp
  rw [Set.disjoint_left]
  intro a ha ha'
  simp only [hdV, Set.mem_insert_iff, Set.mem_singleton_iff, List.tail_cons,
    List.headD_cons] at ha ha'
  have h_not_ω : ∀ {i : ℕ}, i = 2 ∨ i = 3 → a = omegaListN V [u0, u1, u2, u3] i → False := by
    intro i hi heq
    rcases ha with ha0 | ha1
    · rw [ha0] at heq
      have h0 := hω_vor hi (Or.inr rfl) u0 hu0V
      rw [← heq, dist_self] at h0; exact hu01 (dist_eq_zero.mp (le_antisymm h0 dist_nonneg))
    · rw [ha1] at heq
      have h0 := hω_vor hi (Or.inl rfl) u1 hu1V
      rw [← heq, dist_self] at h0; exact hu01 (dist_eq_zero.mp (le_antisymm h0 dist_nonneg)).symm
  rcases ha' with hm | hw3
  · by_cases hc : Real.sqrt 2 ≤ hl (truncateSimplex 2 [u0, u1, u2, u3])
    · exact h_not_ω (Or.inl rfl) (hm.trans (by simp [mxi, hc]))
    · obtain ⟨_, _, hs2, hs3⟩ :=
        MXI_EXPLICIT V [u0, u1, u2, u3] u0 u1 u2 u3 hs hp hb rfl (lt_of_not_ge hc) h3
      rw [hs3, ← hm] at hs2
      rcases ha with ha0 | ha1
      · subst ha0; simp only [hdV, List.headD_cons, dist_self] at hs2
        linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
      · subst ha1; simp only [hdV, List.headD_cons] at hs2
        linarith [hp.dist_ge_two hu0V hu1V hu01, p12_sqrt2_lt_two]
  · exact h_not_ω (Or.inr rfl) hw3

theorem CLOSED_MCELL (V : Set V3) (ul : List V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul) :
    ∀ k : ℕ, IsClosed (mcell k V ul) := by
  intro k
  rcases Nat.lt_or_ge k 4 with hk | hk
  · interval_cases k
    · exact (CLOSED_ROGERS V ul hs hp hb).inter Metric.isOpen_ball.isClosed_compl
    · change IsClosed (mcell1 V ul); rw [mcell1]
      split_ifs with hle
      · have hopen : IsOpen (rconeGt (hdV ul) (hdV ul.tail)
            (hl (truncateSimplex 1 ul) / Real.sqrt 2)) := by
          have hF : Continuous fun x : V3 =>
              (x - hdV ul) ⬝ᵥ (hdV ul.tail - hdV ul)
              - dist x (hdV ul) * dist (hdV ul.tail) (hdV ul)
                * (hl (truncateSimplex 1 ul) / Real.sqrt 2) := by fun_prop
          convert hF.isOpen_preimage (Set.Ioi 0) isOpen_Ioi using 1
          ext x; simp [rconeGt, sub_pos]
        exact ((CLOSED_ROGERS V ul hs hp hb).inter Metric.isClosed_closedBall).inter
          hopen.isClosed_compl
      · exact isClosed_empty
    · change IsClosed (mcell2 V ul); rw [mcell2]
      split_ifs with hcond
      · have ha : 0 < hl (truncateSimplex 1 ul) / Real.sqrt 2 :=
          div_pos (BARV_IMP_HL_1_POS_LT V ul hs hp hb) (Real.sqrt_pos.mpr (by norm_num))
        exact ((CLOSED_RCONE_GE (hdV ul) (hdV ul.tail) _ ha).inter
          (CLOSED_RCONE_GE (hdV ul.tail) (hdV ul) _ ha)).inter
          (p12_isClosed_affGe_pair_pair (p12_mcell2_affGe_disjoint V ul hs hp hb hcond.2))
      · exact isClosed_empty
    · change IsClosed (mcell3 V ul); rw [mcell3]
      split_ifs with hcond
      · exact (Set.Finite.isCompact_convexHull ℝ
          (((truncateSimplex 2 ul).toFinset.finite_toSet).union (Set.finite_singleton _))).isClosed
      · exact isClosed_empty
  · rw [mcell]; simp only [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega,
      show k ≠ 3 by omega, ↓reduceIte, mcell4]
    split_ifs
    · exact (Set.Finite.isCompact_convexHull ℝ ul.toFinset.finite_toSet).isClosed
    · exact isClosed_empty

/-! ## `proj_point`, Projections, and Affine-Hull Lemmas -/

/-- Orthogonal projection of a point onto the line spanned by the direction vector. -/
def proj_point (e x : V3) : V3 := x - projHL e x

theorem PRO_EXP (e x : V3) : proj_point e x = ((x ⬝ᵥ e) / (e ⬝ᵥ e)) • e := by
  rw [proj_point, projHL, projection, sub_sub_cancel]

theorem projection_proj_point (e x : V3) : projHL e x = x - proj_point e x := by
  rw [proj_point, sub_sub_cancel]

private theorem p12_proj_point_add (e u v : V3) :
    proj_point e (u + v) = proj_point e u + proj_point e v := by
  rw [PRO_EXP, PRO_EXP, PRO_EXP, WithLp.ofLp_add, add_dotProduct, add_div, add_smul]

private theorem p12_proj_point_smul (e : V3) (c : ℝ) (v : V3) :
    proj_point e (c • v) = c • proj_point e v := by
  rw [PRO_EXP, PRO_EXP, WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul, smul_smul, mul_div_assoc']

theorem BETWEEN_PROJ_POINT (a b x e : V3) (hx : x ∈ segment ℝ a b) :
    proj_point e x ∈ segment ℝ (proj_point e a) (proj_point e b) := by
  rw [← p12_hull_pair] at hx ⊢
  have h2 : proj_point e x ∈ convexHull ℝ ((proj_point e) '' ({a, b} : Set V3)) := by
    rw [← IsLinearMap.image_convexHull ⟨p12_proj_point_add e, p12_proj_point_smul e⟩]
    exact Set.mem_image_of_mem _ hx
  simpa [Set.image_pair] using h2

theorem PARALLEL_PROJECTION (x y a b : V3) (hx : x ∈ segment ℝ a y) (hab : a ≠ b) :
    ∃ k : ℝ, k ≤ 1 ∧ 0 ≤ k ∧
      projHL (b - a) (x - a) = k • projHL (b - a) (y - a) := by
  have _ := hab
  obtain ⟨α, β, hα, hβ, hsum, hxe⟩ := mem_segment_iff_div.mp hx
  refine ⟨β / (α + β), (div_le_one hsum).mpr (by linarith), div_nonneg hβ hsum.le, ?_⟩
  have hsub : x - a = (β / (α + β)) • (y - a) := by
    have h1 : α / (α + β) = 1 - β / (α + β) := by
      have : α / (α + β) + β / (α + β) = 1 := by rw [← add_div, div_self hsum.ne']
      linarith
    rw [← hxe, h1, sub_smul, one_smul, smul_sub]; abel
  rw [hsub, projection_proj_point, projection_proj_point, p12_proj_point_smul, ← smul_sub]

theorem OMEGA_LIST_TRUNCATE_1_NEW1 (V : Set V3) (u0 u1 u2 : V3) :
    omegaListN V [u0, u1, u2] 1 = omegaList V [u0, u1] := by
  change closestPoint (voronoiList V (truncateSimplex 1 [u0, u1, u2])) (omegaListN V [u0, u1, u2] 0)
    = closestPoint (voronoiList V (truncateSimplex 1 [u0, u1])) (omegaListN V [u0, u1] 0)
  rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u2).2.1, (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u0).1]
  rfl

theorem TRANSLATE_AFFINE_KY_LEMMA1 (a b c x y z : V3) (k : ℝ)
    (ha : a ∈ affineSpan ℝ ({x, y, z} : Set V3))
    (hb : b ∈ affineSpan ℝ ({x, y, z} : Set V3))
    (hc : c ∈ affineSpan ℝ ({x, y, z} : Set V3)) :
    a + k • (b - c) ∈ affineSpan ℝ ({x, y, z} : Set V3) := by
  have hdir : k • (b - c) ∈ (affineSpan ℝ ({x, y, z} : Set V3)).direction :=
    Submodule.smul_mem _ k (by simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hb hc)
  simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction hdir ha

theorem IN_AFFINE_HULL_KY_LEMMA3 (x y z p a : V3) (r : ℝ)
    (h1 : p + a ∈ affineSpan ℝ ({x, y, z} : Set V3))
    (h2 : p + r • a ∈ affineSpan ℝ ({x, y, z} : Set V3))
    (hr : r ≠ 1) : p ∈ affineSpan ℝ ({x, y, z} : Set V3) := by
  have hv' : (r - 1) • a ∈ (affineSpan ℝ ({x, y, z} : Set V3)).direction := by
    have hv := AffineSubspace.vsub_mem_direction h2 h1
    rw [sub_smul, one_smul]; rwa [vsub_eq_sub, add_sub_add_left_eq_sub] at hv
  have hneg : (-a : V3) ∈ (affineSpan ℝ ({x, y, z} : Set V3)).direction := by
    have h := Submodule.smul_mem (affineSpan ℝ ({x, y, z} : Set V3)).direction (r - 1)⁻¹ hv'
    rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hr), one_smul] at h
    exact Submodule.neg_mem _ h
  simpa [vadd_eq_add] using (AffineSubspace.vadd_mem_iff_mem_direction (-a) h1).mpr hneg

theorem IN_AFFINE_HULL_KY_LEMMA3_alt (x y z p a : V3) (r : ℝ)
    (h1 : p - a ∈ affineSpan ℝ ({x, y, z} : Set V3))
    (h2 : p - r • a ∈ affineSpan ℝ ({x, y, z} : Set V3))
    (hr : r ≠ 1) : p ∈ affineSpan ℝ ({x, y, z} : Set V3) := by
  simpa [sub_eq_add_neg, smul_neg] using
    IN_AFFINE_HULL_KY_LEMMA3 x y z p (-a) r
      (by simpa [sub_eq_add_neg] using h1)
      (by simpa [sub_eq_add_neg, smul_neg] using h2) hr

theorem IN_AFFINE_HULL_3_KY_LEMMA2 (X Y Z a b c : V3)
    (hX : X ∈ affineSpan ℝ ({a, b, c} : Set V3))
    (hY : Y ∈ affineSpan ℝ ({a, b, c} : Set V3))
    (hZ : Z ∈ segment ℝ X Y) : Z ∈ affineSpan ℝ ({a, b, c} : Set V3) :=
  (affineSpan_le.mpr (Set.pair_subset hX hY))
    (convexHull_subset_affineSpan ({X, Y} : Set V3) (by rwa [p12_hull_pair]))

/-! ## `LEFT_ACTION_LIST_PROPERTIES_p12` (delegates to `Symmetry.LEFT_ACTION_LIST_PROPERTIES`) -/

theorem LEFT_ACTION_LIST_PROPERTIES_p12 {V : Set V3} {ul xl : List V3} {p : Equiv.Perm ℕ}
    (hpack : Packing V) (hsat : saturated V) (hbar : barV V 3 ul)
    (h1 : hl (truncateSimplex 2 ul) < Real.sqrt 2)
    (h2 : Real.sqrt 2 ≤ hl ul)
    (hperm : permutes p (Set.Icc 0 2))
    (hfix : ∀ j : ℕ, 3 ≤ j → p j = j)
    (hxl : xl = leftActionList p ul) :
    barV V 3 xl ∧
      omegaListN V xl 2 = omegaListN V ul 2 ∧
      omegaListN V xl 3 = omegaListN V ul 3 ∧
      mxi V xl = mxi V ul :=
  LEFT_ACTION_LIST_PROPERTIES hpack hsat hbar h1 h2 hperm hfix hxl

end Kepler.Text
end
end

/-! ### Section: `CellCovering` -/
section
/-!
# Marchal Cells: Rogers Covering `SLTSTLO1` and Null-Boundary Setup (`SLTSTLO.hl`, Part 1)

Port of Flyspeck `packing/SLTSTLO.hl` (Part 1) and `packing/DDZUPHJ.hl` (helper):
* `NULLSET_SPHERE` and `RCONE_GT_EQ_EMPTY_LEMMA`.
* `SLTSTLO1`: every Rogers simplex `rogers V ul` is covered by the five Marchal
  cells `⋃ i ≤ 4, mcell i V ul`.
* Cone boundary null sets (`rconeEq`, `nullset_rcone_eq`), the canonical null set
  `sltZ`, and pairwise disjointness of `mcell 0`, `mcell 1`, and `mcell 2`.
-/

namespace Kepler.Text

open Kepler.Geom Set MeasureTheory
open scoped Pointwise

/-! ## SLTSTLO.hl & DDZUPHJ.hl -/

/-- HOL `NULLSET_SPHERE` (SLTSTLO.hl:31-38). -/
theorem NULLSET_SPHERE (P : Set V3)
    (h : ∃ v : V3, ∃ r : ℝ, 0 < r ∧ P = {w : V3 | ‖w - v‖ = r}) :
    nullSet P := by
  obtain ⟨v, r, -, rfl⟩ := h
  simpa [nullSet, Metric.sphere, dist_eq_norm] using
    MeasureTheory.Measure.addHaar_sphere (μ := volume) v r

/-- HOL `RCONE_GT_EQ_EMPTY_LEMMA` (DDZUPHJ.hl:38-52). -/
theorem RCONE_GT_EQ_EMPTY_LEMMA (a b : V3) (r : ℝ) (hr : 1 ≤ r) :
    rconeGt a b r = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
  have hcs : (x - a) ⬝ᵥ (b - a) ≤ ‖x - a‖ * ‖b - a‖ :=
    (le_abs_self _).trans (inner_eq_dot (x - a) (b - a) ▸ abs_real_inner_le_norm (x - a) (b - a))
  have h1 : ‖x - a‖ * ‖b - a‖ ≤ ‖x - a‖ * ‖b - a‖ * r := by
    nlinarith only [hr, mul_nonneg (norm_nonneg (x - a)) (norm_nonneg (b - a))]
  exact not_lt.mpr (hcs.trans h1) hx

/-! ## SLTSTLO.hl: `SLTSTLO1` -/

private theorem p13_barV_hd_ne (V : Set V3) (u0 u1 u2 u3 : V3)
    (hb : barV V 3 [u0, u1, u2, u3]) : u0 ≠ u1 := by
  rintro rfl
  have h1 := (hb.2 [u0, u0] ⟨⟨[u2, u3], rfl⟩, by simp⟩).2.2
  have h0 := (hb.2 [u0] ⟨⟨[u0, u2, u3], rfl⟩, by simp⟩).2.2
  simp only [voronoiList, List.length_cons, List.length_nil,
    show ([u0, u0].toFinset : Set V3) = ([u0].toFinset : Set V3) by simp] at h1 h0
  omega

private theorem p13_hull_break4 (a b c d x : V3) (hx : x ∈ segment ℝ a b) :
    convexHull ℝ {a, b, c, d} =
      convexHull ℝ {a, x, c, d} ∪ convexHull ℝ {x, b, c, d} := by
  obtain ⟨q, k, hq, hk, hqk, hxL⟩ := hx
  have hxh : x ∈ convexHull ℝ ({a, b, c, d} : Set V3) := by
    rw [← hxL]
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) hq hk hqk
  refine Set.Subset.antisymm (fun z hz => ?_) (Set.union_subset ?_ ?_)
  · rw [CONVEX_HULL_4] at hz
    obtain ⟨t1, t2, t3, t4, ht1, ht2, ht3, ht4, htsum, rfl⟩ := hz
    by_cases hk0 : k = 0
    · right; rw [CONVEX_HULL_4]
      have hxa : x = a := by rw [← hxL, hk0, zero_smul, add_zero, show q = 1 by linarith, one_smul]
      exact ⟨t1, t2, t3, t4, ht1, ht2, ht3, ht4, htsum, by rw [hxa]⟩
    by_cases hq0 : q = 0
    · left; rw [CONVEX_HULL_4]
      have hxb : x = b := by rw [← hxL, hq0, zero_smul, zero_add, show k = 1 by linarith, one_smul]
      exact ⟨t1, t2, t3, t4, ht1, ht2, ht3, ht4, htsum, by rw [hxb]⟩
    have hqpos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
    have hkpos : 0 < k := lt_of_le_of_ne hk (Ne.symm hk0)
    set S := t1 + t2
    rcases le_or_gt t2 (S * k) with hle | hgt
    · left; rw [CONVEX_HULL_4]
      refine ⟨S - t2 / k, t2 / k, t3, t4, sub_nonneg.mpr ((div_le_iff₀ hkpos).mpr hle),
        div_nonneg ht2 hkpos.le, ht3, ht4, by linarith, ?_⟩
      rw [← hxL, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul,
        div_mul_cancel₀ _ hk0, show S - t2 / k + t2 / k * q = t1 by
          have : t2 / k * (q + k) = t2 / k * q + t2 := by rw [mul_add, div_mul_cancel₀ _ hk0]
          rw [hqk, mul_one] at this; linarith]
    · right; rw [CONVEX_HULL_4]
      have hν2 : 0 ≤ S - t1 / q := sub_nonneg.mpr ((div_le_iff₀ hqpos).mpr (by
        linarith only [hgt, show S * q + S * k = t1 + t2 by simp only [S]; linear_combination (t1 +
          t2) * hqk]))
      refine ⟨t1 / q, S - t1 / q, t3, t4, div_nonneg ht1 hqpos.le, hν2, ht3, ht4, by linarith, ?_⟩
      rw [← hxL, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hq0,
        add_assoc (t1 • a) ((t1 / q * k) • b) ((S - t1 / q) • b), ← add_smul,
        show t1 / q * k + (S - t1 / q) = t2 by
          have : t1 / q * (q + k) = t1 + t1 / q * k := by rw [mul_add, div_mul_cancel₀ _ hq0]
          rw [hqk, mul_one] at this; linarith]
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro z (rfl | rfl | rfl | rfl) <;> first | exact hxh | exact subset_convexHull ℝ _ (by simp)
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro z (rfl | rfl | rfl | rfl) <;> first | exact hxh | exact subset_convexHull ℝ _ (by simp)

/-- GIANT — HOL `SLTSTLO1` (SLTSTLO.hl:43-580): the Rogers simplex is covered
by the Marchal cells `mcell 0..4`. -/
theorem SLTSTLO1 (V : Set V3) (ul : List V3) (p : V3) (hs : saturated V)
    (hp : Packing V) (hb : barV V 3 ul) (hpr : p ∈ rogers V ul) :
    ∃ i : ℕ, i ≤ 4 ∧ p ∈ mcell i V ul := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hb
  set L := [u0, u1, u2, u3]
  have hVsub := BARV_SUBSET V 3 L hb
  have hu0V : u0 ∈ V := hVsub (by simp [L])
  have hu1V : u1 ∈ V := hVsub (by simp [L])
  have hu01 : u0 ≠ u1 := p13_barV_hd_ne V u0 u1 u2 u3 hb
  have hTR1 : truncateSimplex 1 L = [u0, u1] := (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2
  have hTR2 : truncateSimplex 2 L = [u0, u1, u2] := (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hRog2 : p ∈ convexHull ℝ {u0, omegaListN V L 1, omegaListN V L 2, omegaListN V L 3} := by
    rwa [ROGERS_EXPLICIT V L hs hp hb] at hpr
  rcases lt_or_ge (hl L) (Real.sqrt 2) with hH | hH
  · refine ⟨4, by omega, ?_⟩
    rw [(MCELL_EXPLICIT 4 V L).2.2.2.2 le_rfl, mcell4, ite_eq_left hH]
    refine convexHull_min ?_ (convex_convexHull ℝ _) hRog2
    rintro z (rfl | rfl | rfl | rfl)
    · exact subset_convexHull ℝ _ (by simp [L])
    · exact OMEGA_LIST_N_IN_CONVEX_HULL V L 3 1 hp hb (by omega) hH
    · exact OMEGA_LIST_N_IN_CONVEX_HULL V L 3 2 hp hb (by omega) hH
    · exact OMEGA_LIST_N_IN_CONVEX_HULL V L 3 3 hp hb (by omega) hH
  · rcases le_or_gt (Real.sqrt 2) (dist p u0) with hfar | hnear
    · refine ⟨0, by omega, ?_⟩
      rw [(MCELL_EXPLICIT 0 V L).1, mcell0]
      exact ⟨hpr, by simpa [Metric.mem_ball, L, hdV] using not_lt.mpr hfar⟩
    · by_cases hpcone : p ∈ rconeGt (hdV L) (hdV L.tail) (hl (truncateSimplex 1 L) / Real.sqrt 2)
      · have hpc : p ∈ rconeGt u0 u1 (hl (truncateSimplex 1 L) / Real.sqrt 2) := hpcone
        have hA1 : hl (truncateSimplex 1 L) < Real.sqrt 2 := by
          by_contra hcon
          have hempty := RCONE_GT_EQ_EMPTY_LEMMA u0 u1 (hl (truncateSimplex 1 L) / Real.sqrt 2)
            ((le_div_iff₀ h2pos).mpr (by linarith [not_lt.mp hcon]))
          rw [hempty] at hpc; exact hpc
        have hA2 : 0 < hl (truncateSimplex 1 L) / Real.sqrt 2 :=
          div_pos (BARV_IMP_HL_1_POS_LT V L hs hp hb) h2pos
        have hA3 : hl (truncateSimplex 1 L) / Real.sqrt 2 ≤ 1 :=
          (div_le_iff₀ h2pos).mpr (by linarith)
        by_cases hpaff : p ∈ affGe {u0, u1} {mxi V L, omegaListN V L 3}
        · refine ⟨2, by omega, ?_⟩
          rw [(MCELL_EXPLICIT 2 V L).2.2.1, mcell2, ite_eq_left ⟨hA1, hH⟩]
          have hvoro : p ∈ voronoiClosed V u0 :=
            (GLTVHUM_concl V u0 p ⟨hp, hs⟩ hu0V).mpr
              ⟨L, hb, hpr, (TRUNCATE_SIMPLEX_EXPLICIT_0 u0 u1 u2 u3).2.2.2⟩
          exact ⟨⟨RCONE_GT_SUBSET_RCONE_GE u0 u1 _ hpc,
            RCONEGE_INTER_VORONOI_CLOSED_IMP_RCONEGE V u0 u1 _ p hp hs hu0V hu1V
              hu01 hA2 hA3 (RCONE_GT_SUBSET_RCONE_GE u0 u1 _ hpc) hvoro⟩, hpaff⟩
        · have hw1 : omegaListN V L 1 = midpoint ℝ u0 u1 := by
            rw [OMEGA_LIST_1_EXPLICIT_NEW u0 u1 u2 u3 V L hs hp hb rfl (hTR1 ▸ hA1), CIRCUMCENTER_2]
          have hR3 : p ∈ convexHull ℝ {u0, u1, omegaListN V L 2, omegaListN V L 3} := by
            rw [hw1] at hRog2
            refine convexHull_min ?_ (convex_convexHull ℝ _) hRog2
            rintro z (rfl | rfl | rfl | rfl)
            · exact subset_convexHull ℝ _ (by simp)
            · exact (convex_convexHull ℝ _).midpoint_mem
                (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
            · exact subset_convexHull ℝ _ (by simp)
            · exact subset_convexHull ℝ _ (by simp)
          rcases le_or_gt (Real.sqrt 2) (hl (truncateSimplex 2 L)) with hGE2 | hLT2
          · exfalso; apply hpaff
            rw [mxi, ite_eq_left hGE2]
            exact CONVEX_HULL_4_SUBSET_AFF_GE_2_2 u0 u1 _ _ hR3
          · refine ⟨3, by omega, ?_⟩
            rw [(MCELL_EXPLICIT 3 V L).2.2.2.1, mcell3, ite_eq_left ⟨hLT2, hH⟩, hTR2]
            obtain ⟨s, hsSeg, -, hsEq⟩ :=
              MXI_EXPLICIT_OLD V L u0 u1 u2 u3 hs hp hb rfl hLT2 hH
            rw [← hsEq]
            have hbar2 : barV V 2 [u0, u1, u2] :=
              hTR2 ▸ TRUNCATE_SIMPLEX_BARV V 2 3 L hb (by omega)
            have hw2 : omegaListN V L 2 ∈ convexHull ℝ ([u0, u1, u2].toFinset : Set V3) := by
              rw [OMEGA_LIST_TRUNCATE_2 V u0 u1 u2 u3]
              exact XNHPWAB2 V [u0, u1, u2] 2 hp hbar2 (hTR2 ▸ hLT2)
            have hEqSet : ({u0, u1, omegaListN V L 2, omegaListN V L 3} : Set V3) =
                {omegaListN V L 2, omegaListN V L 3, u0, u1} := by ext z; simp; tauto
            rw [hEqSet, p13_hull_break4 _ _ u0 u1 s hsSeg] at hR3
            rcases hR3 with hR3 | hR3
            · refine convexHull_min ?_ (convex_convexHull ℝ _) hR3
              rintro z (rfl | rfl | rfl | rfl)
              · exact convexHull_mono Set.subset_union_left hw2
              · exact subset_convexHull ℝ _ (by simp)
              · exact subset_convexHull ℝ _ (by simp)
              · exact subset_convexHull ℝ _ (by simp)
            · exfalso; apply hpaff
              have hEq2 : ({s, omegaListN V L 3, u0, u1} : Set V3) =
                  {u0, u1, mxi V L, omegaListN V L 3} := by rw [← hsEq]; ext z; simp; tauto
              exact CONVEX_HULL_4_SUBSET_AFF_GE_2_2 u0 u1 _ _ (hEq2 ▸ hR3)
      · refine ⟨1, by omega, ?_⟩
        rw [(MCELL_EXPLICIT 1 V L).2.1, mcell1, ite_eq_left hH]
        exact ⟨⟨hpr, by simpa [Metric.mem_closedBall, L, hdV] using le_of_lt hnear⟩, hpcone⟩

/-- HOL `rcone_eq z w h` (flyspeck_multivariate.ml:4580). -/
def rconeEq (v w : V3) (h : ℝ) : Set V3 :=
  {x | inner ℝ (x - v) (w - v) = dist x v * dist w v * h}

private theorem p13_coplanar_null {s t : Set V3} (hcop : Coplanar s) (hsub : t ⊆ s) :
    volume t = 0 := by
  obtain ⟨u, v, w, hsp⟩ := hcop
  have hne : (affineSpan ℝ ({u, v, w} : Set V3) : AffineSubspace ℝ V3) ≠ ⊤ := by
    intro htop
    have hvs : vectorSpan ℝ ({u, v, w} : Set V3) = Submodule.span ℝ ({v - u, w - u} : Set V3) := by
      rw [vectorSpan_eq_span_vsub_set_right ℝ (by simp : u ∈ ({u, v, w} : Set V3))]
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ ⟨q, rfl | rfl | rfl, rfl⟩
        · simp
        · exact Submodule.subset_span (by simp)
        · exact Submodule.subset_span (by simp)
      · rintro _ (rfl | rfl)
        · exact Submodule.subset_span ⟨v, by simp, rfl⟩
        · exact Submodule.subset_span ⟨w, by simp, rfl⟩
    have hfr := finrank_span_finset_le_card (R := ℝ) ({v - u, w - u} : Finset V3)
    unfold Set.finrank at hfr
    rw [show (({v - u, w - u} : Finset V3) : Set V3) = {v - u, w - u} by simp] at hfr
    have hle : Module.finrank ℝ (affineSpan ℝ ({u, v, w} : Set V3)).direction ≤ 2 := by
      rw [direction_affineSpan, hvs]
      exact hfr.trans ((Finset.card_insert_le _ _).trans (by simp))
    rw [htop, AffineSubspace.direction_top, finrank_top] at hle
    norm_num at hle
  exact measure_mono_null (hsub.trans hsp) (Measure.addHaar_affineSubspace volume _ hne)

private theorem p13_rconeGe_convex (v w : V3) (c : ℝ) (hc0 : 0 ≤ c) :
    Convex ℝ (rconeGe v w c) := by
  intro x hx y hy α β hα hβ hαβ
  have hv : α • x + β • y - v = α • (x - v) + β • (y - v) := by
    rw [show α • x + β • y - v = α • (x - v) + β • (y - v) + (α + β - 1) • v by module,
      hαβ, sub_self, zero_smul, add_zero]
  have hdist : dist (α • x + β • y) v ≤ α * dist x v + β * dist y v := by
    rw [dist_eq_norm, hv]
    calc ‖α • (x - v) + β • (y - v)‖ ≤ ‖α • (x - v)‖ + ‖β • (y - v)‖ := norm_add_le _ _
      _ = α * dist x v + β * dist y v := by
        simp [norm_smul, abs_of_nonneg hα, abs_of_nonneg hβ, dist_eq_norm]
  change (α • x + β • y - v) ⬝ᵥ (w - v) ≥ dist (α • x + β • y) v * dist w v * c
  rw [hv]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, smul_dotProduct, smul_eq_mul]
  have e1 := mul_le_mul_of_nonneg_left hx hα
  have e2 := mul_le_mul_of_nonneg_left hy hβ
  have e3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdist (dist_nonneg (x := w) (y
    := v))) hc0
  linarith

private theorem p13_rconeEq_subset_frontier {v w : V3} {h : ℝ}
    (hw : w ≠ v) (h0 : 0 ≤ h) (h1 : h < 1) :
    rconeEq v w h ⊆ frontier (rconeGe v w h) := by
  intro x hx
  have hcpos : 0 < ‖w - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
  have hx' : inner ℝ (x - v) (w - v) = dist x v * dist w v * h := hx
  have hxge : x ∈ rconeGe v w h := le_of_eq (inner_eq_dot (x - v) (w - v) ▸ hx').symm
  refine ⟨subset_closure hxge, fun hint => ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hint
  set t := ε / (2 * ‖w - v‖)
  have htpos : 0 < t := by positivity
  set y := x - t • (w - v)
  have hyball : y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm, show y - x = -(t • (w - v)) by module,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos htpos,
      show t * ‖w - v‖ = ε / 2 by simp only [t]; field_simp]
    linarith
  have hyge : dist y v * ‖w - v‖ * h ≤ inner ℝ (y - v) (w - v) := by
    have hh : (y - v) ⬝ᵥ (w - v) ≥ dist y v * dist w v * h := interior_subset (hball hyball)
    rwa [← inner_eq_dot, dist_eq_norm (w)] at hh
  have hydot : inner ℝ (y - v) (w - v) = ‖x - v‖ * ‖w - v‖ * h - t * ‖w - v‖ ^ 2 := by
    rw [show y - v = (x - v) - t • (w - v) by module, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, show inner ℝ (x - v) (w - v) = ‖x - v‖ * ‖w - v‖ * h by
        simpa only [rconeEq, Set.mem_ofPred_eq, dist_eq_norm] using hx]
  have hydist : ‖x - v‖ - t * ‖w - v‖ ≤ dist y v := by
    rw [dist_eq_norm, show y - v = (x - v) - t • (w - v) by module]
    simpa [norm_smul, abs_of_pos htpos] using norm_sub_norm_le (x - v) (t • (w - v))
  nlinarith [mul_nonneg hcpos.le h0, mul_pos htpos (sq_pos_of_pos hcpos)]

private theorem p13_rconeEq_subset_line {v w : V3} (hw : w ≠ v) {h : ℝ}
    (hh : h = 1 ∨ h = -1) :
    rconeEq v w h ⊆ (affineSpan ℝ {v, w} : Set V3) := by
  intro x hx
  have hC : ‖w - v‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw)
  have hxeq : inner ℝ (x - v) (w - v) = ‖x - v‖ * ‖w - v‖ * h := by
    simpa only [rconeEq, Set.mem_ofPred_eq, dist_eq_norm] using hx
  have hpar : ‖w - v‖ • (x - v) = (h * ‖x - v‖) • (w - v) := by
    rcases hh with rfl | rfl
    · rw [one_mul]
      exact inner_eq_norm_mul_iff_real.mp (by linarith)
    · have hin : inner ℝ (x - v) (v - w) = ‖x - v‖ * ‖v - w‖ := by
        rw [show v - w = -(w - v) by module, inner_neg_right, norm_neg, hxeq]; ring
      have hp := inner_eq_norm_mul_iff_real.mp hin
      rw [show v - w = -(w - v) by module, norm_neg, smul_neg] at hp
      rw [hp]; module
  have hxexpr : x - v = (‖w - v‖⁻¹ * (h * ‖x - v‖)) • (w - v) := by
    have h1 := congrArg (‖w - v‖⁻¹ • ·) hpar
    rwa [inv_smul_smul₀ hC, smul_smul] at h1
  rw [show x = (x - v) +ᵥ v by simp, hxexpr]
  exact smul_vsub_vadd_mem_affineSpan_pair _ v w

private theorem p13_rconeEq_null_of_nonneg {v w : V3} (hw : w ≠ v) {h : ℝ}
    (h0 : 0 ≤ h) (h1 : h < 1) : nullSet (rconeEq v w h) :=
  measure_mono_null (p13_rconeEq_subset_frontier hw h0 h1)
    (Convex.addHaar_frontier volume (p13_rconeGe_convex v w h h0))

private theorem p13_rconeEq_null_of_abs_one {v w : V3} (hw : w ≠ v) {h : ℝ}
    (hh : h = 1 ∨ h = -1) : nullSet (rconeEq v w h) :=
  p13_coplanar_null ⟨v, v, w, by simp [show ({v, v, w} : Set V3) = {v, w} by ext q; simp]⟩
    (p13_rconeEq_subset_line hw hh)

private theorem p13_rconeEq_null_of_abs_gt_one {v w : V3} (hw : w ≠ v) {h : ℝ}
    (hh : h < -1 ∨ 1 < h) : nullSet (rconeEq v w h) := by
  refine measure_mono_null (t := {v}) (fun x hx => ?_) (by simp)
  by_contra hxv
  have hcs := abs_le.mp (abs_real_inner_le_norm (x - v) (w - v))
  have hxeq : inner ℝ (x - v) (w - v) = ‖x - v‖ * ‖w - v‖ * h := by
    simpa only [rconeEq, Set.mem_ofPred_eq, dist_eq_norm] using hx
  have hp : 0 < ‖x - v‖ * ‖w - v‖ :=
    mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxv)) (norm_pos_iff.mpr (sub_ne_zero.mpr hw))
  rcases hh with hlt | hgt <;> nlinarith

/-- HOL `NEGLIGIBLE_RCONE_EQ` (flyspeck_multivariate.ml:5196). -/
theorem nullset_rcone_eq (v w : V3) (h : ℝ) (hw : w ≠ v) :
    nullSet (rconeEq v w h) := by
  rcases lt_trichotomy h (-1) with hlt | rfl | hgt
  · exact p13_rconeEq_null_of_abs_gt_one hw (Or.inl hlt)
  · exact p13_rconeEq_null_of_abs_one hw (Or.inr rfl)
  · rcases lt_or_ge h 0 with hneg | hnonneg
    · have hsub : rconeEq v w h = rconeEq v (2 • v - w) (-h) := by
        ext x
        have hd : dist (2 • v - w) v = dist w v := by
          rw [dist_eq_norm, dist_eq_norm, show 2 • v - w - v = -(w - v) by module, norm_neg]
        have hdot : inner ℝ (x - v) (2 • v - w - v) = -inner ℝ (x - v) (w - v) := by
          rw [show 2 • v - w - v = -(w - v) by module, inner_neg_right]
        simp only [rconeEq, Set.mem_ofPred_eq, hdot, hd, mul_neg, neg_inj]
      have hw' : 2 • v - w ≠ v := fun he => hw (by
        have := congrArg (· - v) he
        rw [show 2 • v - w - v = v - w by module, sub_self] at this
        exact (sub_eq_zero.mp this).symm)
      rw [hsub]
      exact p13_rconeEq_null_of_nonneg hw' (by linarith) (by linarith)
    · rcases lt_trichotomy h 1 with hlt1 | rfl | hgt1
      · exact p13_rconeEq_null_of_nonneg hw hnonneg hlt1
      · exact p13_rconeEq_null_of_abs_one hw (Or.inl rfl)
      · exact p13_rconeEq_null_of_abs_gt_one hw (Or.inr hgt1)

/-! ## SLTSTLO.hl: the `SLTSTLO2` null set `Z` and cell disjointness -/

/-- The seven boundary surfaces of `ul`'s data (HOL `SLTSTLO2`'s `B1 .. B7`). -/
noncomputable def sltZ (V : Set V3) (ul : List V3) : Set V3 :=
  ((((((frontier (rogers V ul)
        ∪ {w : V3 | ‖w - hdV ul‖ = Real.sqrt 2})
       ∪ rconeEq (hdV ul) (hdV (ul.tail))
           (hl (truncateSimplex 1 ul) / Real.sqrt 2))
      ∪ (affineSpan ℝ ({hdV ul, (hdV (ul.tail)), mxi V ul} : Set V3) : Set V3))
     ∪ convexHull ℝ ({omegaListN V ul 2, omegaListN V ul 3} : Set V3))
    ∪ (affineSpan ℝ ({hdV ul, (hdV (ul.tail)), (hdV (ul.tail.tail))} : Set V3) : Set V3))
   ∪ (affineSpan ℝ ({omegaListN V ul 1, omegaListN V ul 2,
        omegaListN V ul 3} : Set V3) : Set V3))

private theorem p13_barV_hd_ne_tail (V : Set V3) (ul : List V3)
    (hb : barV V 3 ul) : hdV ul ≠ hdV ul.tail := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hb
  exact p13_barV_hd_ne V u0 u1 u2 u3 hb

/-- B8a: the `SLTSTLO2` null set is null. -/
theorem p13_sltZ_null (V : Set V3) (ul : List V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul) :
    nullSet (sltZ V ul) := by
  have hTri : ∀ a b c : V3, nullSet (affineSpan ℝ ({a, b, c} : Set V3)) :=
    fun a b c => p13_coplanar_null ⟨a, b, c, subset_rfl⟩ subset_rfl
  unfold sltZ
  refine measure_union_null (measure_union_null (measure_union_null
    (measure_union_null (measure_union_null (measure_union_null ?_ ?_) ?_) ?_)
    ?_) ?_) ?_
  · rw [ROGERS_EXPLICIT V ul hs hp hb]
    exact Convex.addHaar_frontier volume (convex_convexHull ℝ _)
  · exact NULLSET_SPHERE _ ⟨hdV ul, Real.sqrt 2, Real.sqrt_pos.2 (by norm_num), rfl⟩
  · exact nullset_rcone_eq (hdV ul) (hdV ul.tail)
      (hl (truncateSimplex 1 ul) / Real.sqrt 2) (Ne.symm (p13_barV_hd_ne_tail V ul hb))
  · exact hTri _ _ _
  · refine p13_coplanar_null ⟨_, _, _, subset_rfl⟩
      ((convexHull_subset_affineSpan _).trans (by
        rw [show ({omegaListN V ul 2, omegaListN V ul 3, omegaListN V ul 3} : Set V3) =
          {omegaListN V ul 2, omegaListN V ul 3} by ext q; simp]))
  · exact hTri _ _ _
  · exact hTri _ _ _

/-- B8a: existence of a covering cell index off `Z`. -/
theorem p13_sltstlo2_exists (V : Set V3) (ul : List V3) (p : V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul)
    (hpZ : p ∈ rogers V ul \ sltZ V ul) :
    ∃ i : ℕ, i ≤ 4 ∧ p ∈ mcell i V ul :=
  SLTSTLO1 V ul p hs hp hb hpZ.1

/-- Off `Z`, `mcell0` and `mcell1` are disjoint: the only interface is the
sphere `B2`. -/
theorem p13_disjoint_mcell0_mcell1 (V : Set V3) (ul : List V3) (p : V3)
    (hpZ : p ∈ rogers V ul \ sltZ V ul)
    (h0 : p ∈ mcell 0 V ul) (h1 : p ∈ mcell 1 V ul) : False := by
  rw [(MCELL_EXPLICIT 0 V ul).1, mcell0] at h0
  rw [(MCELL_EXPLICIT 1 V ul).2.1, mcell1] at h1
  split at h1
  · have hd : dist p (hdV ul) = Real.sqrt 2 :=
      le_antisymm (Metric.mem_closedBall.mp h1.1.2) (not_lt.mp (Metric.mem_ball.not.mp h0.2))
    have hB2 : p ∈ {w : V3 | ‖w - hdV ul‖ = Real.sqrt 2} := by simpa [dist_eq_norm] using hd
    exact hpZ.2 (by simp only [sltZ, Set.mem_union]; tauto)
  · exact h1

/-- Off `Z`, `mcell1` and `mcell2` are disjoint: the only interface is the
equality cone `B3`. -/
theorem p13_disjoint_mcell1_mcell2 (V : Set V3) (ul : List V3) (p : V3)
    (hpZ : p ∈ rogers V ul \ sltZ V ul)
    (h1 : p ∈ mcell 1 V ul) (h2 : p ∈ mcell 2 V ul) : False := by
  rw [(MCELL_EXPLICIT 1 V ul).2.1, mcell1] at h1
  rw [(MCELL_EXPLICIT 2 V ul).2.2.1, mcell2] at h2
  split at h1
  · split at h2
    · have hinner : p ∈ rconeEq (hdV ul) (hdV ul.tail)
          (hl (truncateSimplex 1 ul) / Real.sqrt 2) := by
        change inner ℝ (p - hdV ul) (hdV ul.tail - hdV ul) = _
        rw [inner_eq_dot]
        exact le_antisymm (le_of_not_gt h1.2) h2.1.1
      exact hpZ.2 (by simp only [sltZ, Set.mem_union]; tauto)
    · exact h2
  · exact h1

theorem p13_hl_pair (u v : V3) : hl [u, v] = dist u v / 2 := by
  have hset : ([u, v].toFinset : Set V3) = ({u, v} : Set V3) := by simp
  have hcc := CIRCUMCENTER_2 u v
  have hexi : ∃ c : ℝ, ∀ w ∈ ({u, v} : Set V3), c = dist (circumcenter ({u, v} : Set V3)) w :=
    ⟨dist (midpoint ℝ u v) u, fun w hw => by rcases hw with rfl | rfl <;> simp [hcc]⟩
  have key : radV ({u, v} : Set V3) = dist (circumcenter ({u, v} : Set V3)) u :=
    Classical.epsilon_spec hexi u (by simp)
  change radV ([u, v].toFinset : Set V3) = dist u v / 2
  rw [hset, key, hcc]; simp; ring

/-- Off `Z`, `mcell0` and `mcell2` are disjoint. -/
theorem p13_disjoint_mcell0_mcell2 (V : Set V3) (ul : List V3) (p : V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul)
    (hpZ : p ∈ rogers V ul \ sltZ V ul)
    (h0 : p ∈ mcell 0 V ul) (h2 : p ∈ mcell 2 V ul) : False := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hb
  set L := [u0, u1, u2, u3]
  rw [(MCELL_EXPLICIT 0 V L).1, mcell0] at h0
  rw [(MCELL_EXPLICIT 2 V L).2.2.1, mcell2] at h2
  split at h2
  · have hfar : Real.sqrt 2 ≤ dist p u0 := not_lt.mp (Metric.mem_ball.not.mp h0.2)
    have hVsub := BARV_SUBSET V 3 L hb
    have hle : dist p u0 ≤ dist p u1 :=
      ((GLTVHUM_concl V u0 p ⟨hp, hs⟩ (hVsub (by simp [L]))).mpr
        ⟨L, hb, hpZ.1, (TRUNCATE_SIMPLEX_EXPLICIT_0 u0 u1 u2 u3).2.2.2⟩)
        u1 (hVsub (by simp [L]))
    set a := hl (truncateSimplex 1 L) / Real.sqrt 2
    set e := dist u0 u1
    have hc1 : dist p u0 * e * a ≤ inner ℝ (p - u0) (u1 - u0) := by
      rw [inner_eq_dot, show e = dist u1 u0 from dist_comm u0 u1]; exact h2.1.1
    have hc2 : dist p u1 * e * a ≤ inner ℝ (p - u1) (u0 - u1) := by
      rw [inner_eq_dot]; exact h2.1.2
    have hdot : inner ℝ (p - u0) (u1 - u0) + inner ℝ (p - u1) (u0 - u1) = e ^ 2 := by
      rw [show p - u1 = (p - u0) - (u1 - u0) by module, show u0 - u1 = -(u1 - u0) by module,
        inner_neg_right, inner_sub_left (p - u0), real_inner_self_eq_norm_sq,
        show e = ‖u1 - u0‖ by simp only [e, dist_eq_norm, norm_sub_rev]]
      ring
    have hepos : 0 < e := dist_pos.mpr (p13_barV_hd_ne V u0 u1 u2 u3 hb)
    have hhl1 : hl (truncateSimplex 1 L) = e / 2 := by
      rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2, p13_hl_pair]
    have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have haeq : a = e / (2 * Real.sqrt 2) := by
      simp only [a, hhl1]; field_simp
    have hxy : dist p u0 + dist p u1 ≤ 2 * Real.sqrt 2 := by
      have h1 : a * e * (dist p u0 + dist p u1) ≤ e ^ 2 := by linarith
      rw [haeq] at h1
      have h2' : e ^ 2 * (dist p u0 + dist p u1) ≤ e ^ 2 * (2 * Real.sqrt 2) := by
        have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2)
        have h3 : e / (2 * Real.sqrt 2) * e * (dist p u0 + dist p u1) * (2 * Real.sqrt 2) =
            e ^ 2 * (dist p u0 + dist p u1) := by field_simp
        linarith
      nlinarith [sq_pos_of_pos hepos]
    have hB2 : p ∈ {w : V3 | ‖w - hdV L‖ = Real.sqrt 2} := by
      change ‖p - u0‖ = Real.sqrt 2
      rw [← dist_eq_norm]; linarith
    exact hpZ.2 (by simp only [sltZ, Set.mem_union]; tauto)
  · exact h2

end Kepler.Text
end
