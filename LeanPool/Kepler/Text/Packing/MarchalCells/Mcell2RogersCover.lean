/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: EventuallyRadial, QzksykgPerm, Mcell2RogersCover
module

public import LeanPool.Kepler.Text.Fan.Polytope
public import LeanPool.Kepler.Text.Packing.MarchalCells.CellCovering
public import LeanPool.Kepler.Text.Packing.MarchalCells.Measurability
public import LeanPool.Kepler.Text.Packing.PackDefs.Defs
public import LeanPool.Kepler.Text.Packing.Rogers.PermutationInvariance
public import LeanPool.Kepler.Text.Packing.Rogers.VoronoiAffDim
public import LeanPool.Kepler.Text.Packing.Voronoi.OmegaList

/-!
# Marchal Cells: Eventually Radial Property `URRPHBZ2` (`URRPHBZ2.hl`)

Port of Flyspeck `packing/URRPHBZ2.hl`:
* Radial-cone and affine-wedge eventually-radial lemmas (`EVENTUALLY_RADIAL_RCONE_GE_ABC_A`,
  `OPEN_RCONE_GT`, `EVENTUALLY_RADIAL_RCONE_GE_ABC_B`, `EVENTUALLY_RADIAL_AFF_GE`,
  `FUN_AFFINE_KLEMMA`).
* `URRPHBZ2`: every Marchal cell `mcell k V ul` is `EventuallyRadial` at every
  packing point `v ∈ V`.
-/

@[expose] public section

/-! ### Section: `EventuallyRadial` -/
section
namespace Kepler.Text

open Kepler.Geom Set MeasureTheory
open scoped Pointwise

/-! ## URRPHBZ2.hl: the eventually-radial kit -/

/-- HOL `EVENTUALLY_RADIAL_RCONE_GE_ABC_A` (URRPHBZ2.hl:30). -/
theorem EVENTUALLY_RADIAL_RCONE_GE_ABC_A (a : ℝ) (u0 u1 : V3) :
    EventuallyRadial u0 (rconeGe u0 u1 a) := by
  refine ⟨1, one_pos, Set.inter_subset_right, fun u hu t ht htn => ?_⟩
  have hd : ‖u‖ * dist u1 u0 * a ≤ u ⬝ᵥ (u1 - u0) := by
    simpa only [rconeGe, Set.mem_ofPred_eq, add_sub_cancel_left, dist_eq_norm] using hu.1
  refine ⟨?_, by simpa [Metric.mem_ball, dist_eq_norm, norm_smul, abs_of_pos ht] using htn⟩
  change dist (u0 + t • u) u0 * dist u1 u0 * a ≤ (u0 + t • u - u0) ⬝ᵥ (u1 - u0)
  rw [add_sub_cancel_left, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos ht, ← inner_eq_dot, real_inner_smul_left, inner_eq_dot]
  calc t * ‖u‖ * dist u1 u0 * a = t * (‖u‖ * dist u1 u0 * a) := by ring
    _ ≤ t * (u ⬝ᵥ (u1 - u0)) := mul_le_mul_of_nonneg_left hd ht.le

/-- HOL `OPEN_RCONE_GT` (URRPHBZ2.hl:54). -/
theorem OPEN_RCONE_GT (v0 v1 : V3) (a : ℝ) : IsOpen (rconeGt v0 v1 a) := by
  have hcont : Continuous fun x : V3 =>
      inner ℝ (x - v0) (v1 - v0) - dist x v0 * dist v1 v0 * a :=
    ((continuous_id.sub continuous_const).inner continuous_const).sub (by fun_prop)
  have hset : rconeGt v0 v1 a =
      (fun x : V3 => inner ℝ (x - v0) (v1 - v0) - dist x v0 * dist v1 v0 * a) ⁻¹' Set.Ioi 0 := by
    ext x; simp [rconeGt, inner_eq_dot, sub_pos]
  rw [hset]
  exact isOpen_Ioi.preimage hcont

/-- HOL `EVENTUALLY_RADIAL_RCONE_GE_ABC_B` (URRPHBZ2.hl:71). -/
theorem EVENTUALLY_RADIAL_RCONE_GE_ABC_B (a : ℝ) (u0 u1 : V3) (hu01 : u0 ≠ u1)
    (_ha1 : 0 < a) (ha2 : a < 1) : EventuallyRadial u1 (rconeGe u0 u1 a) := by
  have hmem : u1 ∈ rconeGt u0 u1 a := by
    simp only [rconeGt, Set.mem_ofPred_eq, dist_eq_norm]
    have h1 : (u1 - u0).ofLp ⬝ᵥ (u1.ofLp - u0.ofLp) = ‖u1 - u0‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq (u1 - u0), inner_eq_dot]; rfl
    rw [h1]
    nlinarith [sq_pos_of_pos (norm_sub_pos_iff.mpr hu01.symm)]
  obtain ⟨e, he0, hball⟩ := Metric.isOpen_iff.mp (OPEN_RCONE_GT u0 u1 a) u1 hmem
  refine ⟨e, he0, Set.inter_subset_right, fun u _ t ht htn => ?_⟩
  have hin : u1 + t • u ∈ Metric.ball u1 e := by
    simpa [Metric.mem_ball, dist_eq_norm, norm_smul, abs_of_pos ht] using htn
  exact ⟨RCONE_GT_SUBSET_RCONE_GE u0 u1 a (hball hin), hin⟩

/-- HOL `EVENTUALLY_RADIAL_AFF_GE` (URRPHBZ2.hl:114). -/
theorem EVENTUALLY_RADIAL_AFF_GE (a b c d : V3)
    (hdis : Disjoint ({a, b} : Set V3) ({c, d} : Set V3)) :
    EventuallyRadial a (affGe {a, b} {c, d}) := by
  refine ⟨1, one_pos, Set.inter_subset_right, fun u hu t ht htn => ?_⟩
  obtain ⟨f, hfin, hsum, hge, hone⟩ := hu.1
  have hSa : a ∈ hfin.toFinset := by simp
  have hne : ∀ w ∈ ({c, d} : Set V3), w ≠ a := fun w hw h =>
    Set.disjoint_left.mp hdis (by simp) (h ▸ hw)
  refine ⟨⟨fun w => (if w = a then 1 - t else 0) + t * f w, hfin, ?_, ?_, ?_⟩,
    by simpa [Metric.mem_ball, dist_eq_norm, norm_smul, abs_of_pos ht] using htn⟩
  · have h1 : (∑ w ∈ hfin.toFinset, ((if w = a then 1 - t else 0) + t * f w) • w : V3) =
        (1 - t) • a + t • (a + u) := by
      simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', hSa,
        ↓reduceIte, ← smul_smul, ← Finset.smul_sum, hsum]
    rw [h1]; module
  · intro w hw
    simp only [hne w hw, ↓reduceIte, zero_add]
    exact mul_nonneg ht.le (hge w hw)
  · rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left hSa, ← Finset.mul_sum, hone]
    ring

/-! ## `affDim` bound & `FUN_AFFINE_KLEMMA` -/

/-- HOL `FUN_AFFINE_KLEMMA` (URRPHBZ2.hl:146-206). -/
theorem FUN_AFFINE_KLEMMA (a b c d : V3) (h1 : affDim {a, b, c} = 2)
    (h2 : d ∉ (affineSpan ℝ {a, b, c} : Set V3)) :
    a ∉ convexHull ℝ {b, c, d} := by
  intro ha
  have hle : affineSpan ℝ {a, b, c} ≤ affineSpan ℝ {b, c, d} := affineSpan_le.mpr <| by
    rintro x (rfl | rfl | rfl)
    · exact convexHull_subset_affineSpan _ ha
    · exact subset_affineSpan ℝ _ (by simp)
    · exact subset_affineSpan ℝ _ (by simp)
  have hdirle : vectorSpan ℝ {a, b, c} ≤ vectorSpan ℝ {b, c, d} := by
    simpa only [direction_affineSpan] using AffineSubspace.direction_le hle
  have hrk1 : Module.finrank ℝ (vectorSpan ℝ {a, b, c}) = 2 := by
    rw [affDim_of_nonempty ⟨a, by simp⟩] at h1; omega
  have hrk2 : Module.finrank ℝ (vectorSpan ℝ {b, c, d}) ≤ 2 := by
    have h := affDim_triple_le b c d
    rw [affDim_of_nonempty ⟨b, by simp⟩] at h; omega
  have hdir : (affineSpan ℝ {a, b, c}).direction = (affineSpan ℝ {b, c, d}).direction := by
    simp only [direction_affineSpan]
    exact Submodule.eq_of_le_of_finrank_le hdirle (by omega)
  have heq := AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdir
    ⟨b, subset_affineSpan ℝ _ (by simp)⟩ hle
  exact h2 (heq ▸ subset_affineSpan ℝ _ (by simp))

/-! ## URRPHBZ2 support kit -/

private theorem p13u_erNotInClosed (v : V3) {S : Set V3} (hS : v ∉ S)
    (hc : IsClosed S) : EventuallyRadial v S := by
  obtain ⟨e, he, hsub⟩ := Metric.isOpen_iff.1 hc.isOpen_compl v hS
  exact ⟨e, he, Set.inter_subset_right, fun _ hu => absurd hu.1 (hsub hu.2)⟩

private theorem p13u_erInter (x : V3) {C C' : Set V3}
    (h : EventuallyRadial x C) (h' : EventuallyRadial x C') :
    EventuallyRadial x (C ∩ C') := by
  obtain ⟨r, hr, -, hrad⟩ := h
  obtain ⟨r', hr', -, hrad'⟩ := h'
  refine ⟨min r r', lt_min hr hr', Set.inter_subset_right, fun u hu t ht htn => ?_⟩
  have hub : ‖u‖ < min r r' := by
    simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left] using hu.2
  have h1 := hrad u ⟨hu.1.1, by
    simpa [Metric.mem_ball, dist_eq_norm] using lt_of_lt_of_le hub (min_le_left r r')⟩
    t ht (lt_of_lt_of_le htn (min_le_left r r'))
  have h2 := hrad' u ⟨hu.1.2, by
    simpa [Metric.mem_ball, dist_eq_norm] using lt_of_lt_of_le hub (min_le_right r r')⟩
    t ht (lt_of_lt_of_le htn (min_le_right r r'))
  exact ⟨⟨h1.1, h2.1⟩, by simpa [Metric.mem_ball, dist_eq_norm, norm_smul, abs_of_pos ht] using htn⟩

private theorem p13u_erHull4 (a b c d : V3)
    (ha : a ∉ convexHull ℝ ({b, c, d} : Set V3)) :
    EventuallyRadial a (convexHull ℝ ({a, b, c, d} : Set V3)) := by
  have hfin : ({b, c, d} : Set V3).Finite := by simp
  obtain ⟨x, hxs, hxmin⟩ := (hfin.isCompact_convexHull ℝ).exists_isMinOn
    ⟨b, subset_convexHull ℝ _ (by simp)⟩ (continuous_const.dist continuous_id).continuousOn
  have hxpos : 0 < dist a x := dist_pos.mpr fun h => ha (h ▸ hxs)
  refine ⟨dist a x, hxpos, Set.inter_subset_right, fun u hu t ht htn => ?_⟩
  rcases eq_or_ne u 0 with rfl | hu0
  · exact ⟨by simpa using subset_convexHull ℝ _ (by simp), by simpa [Metric.mem_ball] using hxpos⟩
  · have hmem := hu.1
    rw [CONVEX_HULL_4] at hmem
    obtain ⟨u', v, w, z, -, hwp, hzp, hzq, hsum, hdeq⟩ := hmem
    have h1mp : 0 < 1 - u' := by
      by_contra hle
      have hv0 : v = 0 := by linarith
      have hw0 : w = 0 := by linarith
      have hz0 : z = 0 := by linarith
      have hu1 : u' = 1 := by linarith
      rw [hv0, hw0, hz0, hu1] at hdeq
      exact hu0 (by simpa using hdeq)
    set y := (1 - u')⁻¹ • (v • b + w • c + z • d)
    have hy : y ∈ convexHull ℝ ({b, c, d} : Set V3) := by
      have hset4 : ({b, c, d} : Set V3) = {b, c, d, d} := by ext q; simp
      rw [hset4, CONVEX_HULL_4]
      refine ⟨(1 - u')⁻¹ * v, (1 - u')⁻¹ * w, (1 - u')⁻¹ * z, 0,
        mul_nonneg (inv_nonneg.2 h1mp.le) hwp, mul_nonneg (inv_nonneg.2 h1mp.le) hzp,
        mul_nonneg (inv_nonneg.2 h1mp.le) hzq, le_rfl, ?_, ?_⟩
      · have : (1 - u')⁻¹ * (v + w + z) = 1 := by rw [show v + w + z = 1 - u' by linarith,
        inv_mul_cancel₀ h1mp.ne']
        linarith
      · simp only [y, smul_add, smul_smul, zero_smul, add_zero]
    have hrel : a + u = u' • a + (1 - u') • y := by
      rw [smul_smul, mul_inv_cancel₀ h1mp.ne', one_smul]
      simpa only [add_assoc] using hdeq
    have hu_y : u = (1 - u') • (y - a) := by
      have : u = (a + u) - a := by abel
      rw [this, hrel]; module
    have hunorm : ‖u‖ = (1 - u') * dist a y := by
      rw [hu_y, norm_smul, Real.norm_eq_abs, abs_of_pos h1mp, dist_eq_norm, norm_sub_rev]
    have hdist_y : dist a x ≤ dist a y := hxmin hy
    have hdpos : 0 < dist a y := lt_of_lt_of_le hxpos hdist_y
    have husk : t * (1 - u') < 1 := by
      have : t * (1 - u') * dist a y < 1 * dist a y := by
        rw [one_mul, show t * (1 - u') * dist a y = t * ‖u‖ by rw [hunorm]; ring]
        exact lt_of_lt_of_le htn hdist_y
      exact lt_of_mul_lt_mul_right this hdpos.le
    refine ⟨?_, by simpa [Metric.mem_ball, dist_eq_norm, norm_smul, abs_of_pos ht] using htn⟩
    have hseg : a + t • u ∈ segment ℝ a y := by
      rw [segment_eq_image_lineMap]
      refine ⟨t * (1 - u'), ⟨(mul_pos ht h1mp).le, husk.le⟩, ?_⟩
      change (t * (1 - u')) • (y - a) + a = a + t • u
      rw [← smul_smul, ← hu_y, add_comm]
    exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp))
      (convexHull_mono (by
        intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
        tauto) hy) hseg

private theorem p13u_voronoiList_mem_closed {V : Set V3} {ul : List V3} {x y : V3}
    (hx : x ∈ voronoiList V ul) (hy : y ∈ (ul.toFinset : Set V3)) :
    x ∈ voronoiClosed V y :=
  Set.mem_sInter.mp hx (voronoiClosed V y) ⟨y, hy, rfl⟩

private theorem p13u_erHull4_vertex (a b c d : V3)
    (h3 : affDim {a, b, c, d} = 3) :
    EventuallyRadial a (convexHull ℝ {a, b, c, d}) := by
  refine p13u_erHull4 a b c d fun hmem => ?_
  have hle : affineSpan ℝ {a, b, c, d} ≤ affineSpan ℝ {b, c, d} := affineSpan_le.mpr <| by
    rintro x (rfl | rfl | rfl | rfl)
    · exact convexHull_subset_affineSpan _ hmem
    · exact subset_affineSpan ℝ _ (by simp)
    · exact subset_affineSpan ℝ _ (by simp)
    · exact subset_affineSpan ℝ _ (by simp)
  have hdirle : vectorSpan ℝ {a, b, c, d} ≤ vectorSpan ℝ {b, c, d} := by
    simpa only [direction_affineSpan] using AffineSubspace.direction_le hle
  have h2 := affDim_triple_le b c d
  rw [affDim_of_nonempty ⟨b, by simp⟩] at h2
  rw [affDim_of_nonempty ⟨a, by simp⟩] at h3
  have := Submodule.finrank_mono hdirle
  omega

private theorem p13u_k1Case (V : Set V3) (u0 u1 u2 u3 v : V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 [u0, u1, u2, u3])
    (hv : v ∈ V) (hvin : v ∈ mcell 1 V [u0, u1, u2, u3]) :
    EventuallyRadial v (mcell 1 V [u0, u1, u2, u3]) := by
  set L := [u0, u1, u2, u3]
  have hme := (MCELL_EXPLICIT 1 V L).2.1
  rw [hme, mcell1] at hvin ⊢
  split at hvin
  · rename_i h1
    rw [ite_eq_left h1]
    have hveq : v = u0 := ROGERS_INTER_V_LEMMA V L v hs hp hb hv hvin.1.1
    rw [hveq]
    rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2]
    have hset : (rogers V L ∩ Metric.closedBall (hdV L) (Real.sqrt 2)) \
          rconeGt (hdV L) (hdV L.tail) (hl [u0, u1] / Real.sqrt 2) =
        rogers V L ∩ (Metric.closedBall u0 (Real.sqrt 2) ∩
          {x : V3 | (x - u0) ⬝ᵥ (u1 - u0) ≤ dist x u0 * dist u1 u0 * (hl [u0, u1] / Real.sqrt 2)})
            := by
      ext x; simp [L, hdV, rconeGt, and_assoc]
    rw [hset, ROGERS_EXPLICIT V L hs hp hb]
    have hcball : EventuallyRadial u0 (Metric.closedBall u0 (Real.sqrt 2)) := by
      have hlt : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
      refine ⟨1, one_pos, Set.inter_subset_right, fun u _ t ht htn => ?_⟩
      have hnorm : dist (u0 + t • u) u0 = t * ‖u‖ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      exact ⟨by rw [Metric.mem_closedBall, hnorm]; linarith, by rw [Metric.mem_ball, hnorm]; exact
        htn⟩
    have hle : EventuallyRadial u0
        {z : V3 | (z - u0) ⬝ᵥ (u1 - u0) ≤ dist z u0 * dist u1 u0 * (hl [u0, u1] / Real.sqrt 2)} :=
          by
      refine ⟨1, one_pos, Set.inter_subset_right, fun u hu t ht htn => ?_⟩
      refine ⟨?_, by simpa [Metric.mem_ball, dist_eq_norm, norm_smul, abs_of_pos ht] using htn⟩
      change (u0 + t • u - u0) ⬝ᵥ (u1 - u0) ≤ dist (u0 + t • u) u0 * dist u1 u0 * (hl [u0, u1] /
        Real.sqrt 2)
      have h1 : (u0 + t • u - u0) ⬝ᵥ (u1 - u0) = t * ((u0 + u - u0) ⬝ᵥ (u1 - u0)) := by
        rw [add_sub_cancel_left, add_sub_cancel_left, ← inner_eq_dot, real_inner_smul_left,
          inner_eq_dot]
      have h2 : dist (u0 + t • u) u0 = t * dist (u0 + u) u0 := by
        rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_pos ht]
      rw [h1, h2]
      have h4 := mul_le_mul_of_nonneg_left hu.1 ht.le
      linarith
    exact p13u_erInter u0
      (p13u_erHull4 u0 _ _ _ (U0_NOT_IN_CONVEX_HULL_FROM_ROGERS V L hs hp hb))
      (p13u_erInter u0 hcball hle)
  · exact absurd hvin (Set.notMem_empty v)

private theorem p13u_k4Case (V : Set V3) (u0 u1 u2 u3 v : V3) (k : ℕ)
    (hp : Packing V) (hb : barV V 3 [u0, u1, u2, u3])
    (hv : v ∈ V) (hk : 4 ≤ k) (hvin : v ∈ mcell k V [u0, u1, u2, u3]) :
    EventuallyRadial v (mcell k V [u0, u1, u2, u3]) := by
  set L := [u0, u1, u2, u3]
  rw [(MCELL_EXPLICIT k V L).2.2.2.2 hk, mcell4] at hvin ⊢
  split at hvin
  · rename_i hlt
    rw [ite_eq_left hlt]
    have hS : (L.toFinset : Set V3) = ({u0, u1, u2, u3} : Set V3) := by simp [L]
    rw [hS] at hvin ⊢
    have h3 : affDim ({u0, u1, u2, u3} : Set V3) = 3 := hS ▸ MHFTTZN1 V L 3 hp hb
    have hvS : v ∈ ({u0, u1, u2, u3} : Set V3) := by
      by_contra hvS
      obtain ⟨y, hyS, hylt⟩ := SIMPLEX_FURTHEST_LT_2 (omegaList V L) _ (by simp) hvin hvS
      have hle := p13u_voronoiList_mem_closed (OMEGA_LIST_IN_VORONOI_LIST V L 3 hb)
        (hS ▸ hyS) v hv
      rw [dist_eq_norm, dist_eq_norm, norm_sub_rev (omegaList V L) y,
        norm_sub_rev (omegaList V L) v] at hle
      exact not_lt_of_ge hle hylt
    rcases hvS with hv0 | hv1 | hv2 | hv3
    · rw [hv0]; exact p13u_erHull4_vertex u0 u1 u2 u3 h3
    · have hs : ({u0, u1, u2, u3} : Set V3) = {u1, u0, u2, u3} := by ext x; simp; tauto
      rw [hv1, hs]; exact p13u_erHull4_vertex u1 u0 u2 u3 (hs ▸ h3)
    · have hs : ({u0, u1, u2, u3} : Set V3) = {u2, u0, u1, u3} := by ext x; simp; tauto
      rw [hv2, hs]; exact p13u_erHull4_vertex u2 u0 u1 u3 (hs ▸ h3)
    · have hs : ({u0, u1, u2, u3} : Set V3) = {u3, u0, u1, u2} := by ext x; simp; tauto
      rw [hv3, hs]; exact p13u_erHull4_vertex u3 u0 u1 u2 (hs ▸ h3)
  · exact absurd hvin (Set.notMem_empty v)

private theorem p13u_mxi_in_voronoi {V : Set V3} {u0 u1 u2 u3 : V3} {k : ℕ}
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 [u0, u1, u2, u3])
    (hk1 : k ≤ 2) (hH : Real.sqrt 2 ≤ hl [u0, u1, u2, u3]) :
    mxi V [u0, u1, u2, u3] ∈ voronoiList V (truncateSimplex k [u0, u1, u2, u3]) := by
  set L := [u0, u1, u2, u3]
  have hs2 := OMEGA_LIST_N_IN_VORONOI_LIST_GEN V L 3 k 2 hp hs hb (by omega) (by omega)
  have hs3 := OMEGA_LIST_N_IN_VORONOI_LIST_GEN V L 3 k 3 hp hs hb (by omega) (by omega)
  by_cases h2lt : hl (truncateSimplex 2 L) < Real.sqrt 2
  · obtain ⟨s, hseg, -, hmeq⟩ := MXI_EXPLICIT V L u0 u1 u2 u3 hs hp hb rfl h2lt hH
    rw [← hmeq]
    exact (CONVEX_VORONOI_LIST V _).segment_subset hs2 hs3 hseg
  · rw [mxi, ite_eq_left (not_lt.mp h2lt)]; exact hs2

private theorem p13u_k3Case (V : Set V3) (u0 u1 u2 u3 v : V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 [u0, u1, u2, u3])
    (hv : v ∈ V) (hvin : v ∈ mcell 3 V [u0, u1, u2, u3]) :
    EventuallyRadial v (mcell 3 V [u0, u1, u2, u3]) := by
  set L := [u0, u1, u2, u3]
  have ht2 : truncateSimplex 2 L = [u0, u1, u2] := (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2
  have hset3 : ([u0, u1, u2].toFinset : Set V3) = ({u0, u1, u2} : Set V3) := by simp
  have hcap3 := LEPJBDJ V L 3 hs hp hb (by omega) (by omega) (Set.ne_empty_iff_nonempty.mpr ⟨v,
    hvin⟩)
  rw [show (3 : ℕ) - 1 = 2 from rfl, ht2] at hcap3
  have hv3 : v ∈ ({u0, u1, u2} : Set V3) := hset3 ▸ hcap3 ▸ ⟨hv, hvin⟩
  have hbar2 : barV V 2 [u0, u1, u2] := ht2 ▸ TRUNCATE_SIMPLEX_BARV V 2 3 L hb (by omega)
  have h2dim : affDim ({u0, u1, u2} : Set V3) = 2 := hset3 ▸ MHFTTZN1 V [u0, u1, u2] 2 hp hbar2
  rw [(MCELL_EXPLICIT 3 V L).2.2.2.1, mcell3] at hvin ⊢
  split at hvin
  · rename_i hcond
    rw [ite_eq_left hcond, ht2]
    have hunion : ([u0, u1, u2].toFinset : Set V3) ∪ {mxi V L} = ({u0, u1, u2, mxi V L} : Set V3) :=
      by
      ext x; simp; tauto
    rw [hunion]
    have h2lt : hl [u0, u1, u2] < Real.sqrt 2 := ht2 ▸ hcond.1
    obtain ⟨s, -, hdist, hmeq⟩ := MXI_EXPLICIT V L u0 u1 u2 u3 hs hp hb rfl hcond.1 hcond.2
    have hmV : mxi V L ∈ voronoiList V [u0, u1, u2] :=
      ht2 ▸ p13u_mxi_in_voronoi hs hp hb le_rfl hcond.2
    have hmnot : mxi V L ∉ (affineSpan ℝ ({u0, u1, u2} : Set V3) : Set V3) := by
      intro hmem
      have hperp := MHFTTZN4 V [u0, u1, u2] 2 (mxi V L) (mxi V L) hp hbar2
        (subset_affineSpan ℝ _ hmV) (hset3.symm ▸ hmem)
      have hmcc : mxi V L = circumcenter ([u0, u1, u2].toFinset : Set V3) :=
        sub_eq_zero.mp (inner_self_eq_zero.mp (inner_eq_dot .. ▸ hperp))
      have hd1 : dist u0 (mxi V L) = hl [u0, u1, u2] := by
        rw [hmcc, dist_comm]; exact (HL_EQ_DIST0 V 2 [u0, u1, u2] hp hbar2).symm
      rw [hmeq] at hdist
      change dist u0 (mxi V L) = Real.sqrt 2 at hdist
      linarith
    rcases hv3 with hv0 | hv1 | hv2
    · rw [hv0]; exact p13u_erHull4 u0 u1 u2 (mxi V L) (FUN_AFFINE_KLEMMA u0 u1 u2 (mxi V L) h2dim
      hmnot)
    · have hs1 : ({u0, u1, u2, mxi V L} : Set V3) = {u1, u0, u2, mxi V L} := by ext x; simp; tauto
      have e1 : ({u1, u0, u2} : Set V3) = {u0, u1, u2} := by ext x; simp; tauto
      rw [hv1, hs1]; exact p13u_erHull4 u1 u0 u2 (mxi V L) (FUN_AFFINE_KLEMMA u1 u0 u2 _ (e1 ▸
        h2dim) (e1 ▸ hmnot))
    · have hs2 : ({u0, u1, u2, mxi V L} : Set V3) = {u2, u0, u1, mxi V L} := by ext x; simp; tauto
      have e2 : ({u2, u0, u1} : Set V3) = {u0, u1, u2} := by ext x; simp; tauto
      rw [hv2, hs2]; exact p13u_erHull4 u2 u0 u1 (mxi V L) (FUN_AFFINE_KLEMMA u2 u0 u1 _ (e2 ▸
        h2dim) (e2 ▸ hmnot))
  · exact absurd hvin (Set.notMem_empty v)

private theorem p13u_k2Case (V : Set V3) (u0 u1 u2 u3 v : V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 [u0, u1, u2, u3])
    (hv : v ∈ V) (hvin : v ∈ mcell 2 V [u0, u1, u2, u3]) :
    EventuallyRadial v (mcell 2 V [u0, u1, u2, u3]) := by
  set L := [u0, u1, u2, u3]
  have ht1 : truncateSimplex 1 L = [u0, u1] := (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2
  have hset2 : ([u0, u1].toFinset : Set V3) = ({u0, u1} : Set V3) := by simp
  have hcap2 := LEPJBDJ V L 2 hs hp hb (by omega) (by omega) (Set.ne_empty_iff_nonempty.mpr ⟨v,
    hvin⟩)
  rw [show (2 : ℕ) - 1 = 1 from rfl, ht1] at hcap2
  have hv2 : v ∈ ({u0, u1} : Set V3) := hset2 ▸ hcap2 ▸ ⟨hv, hvin⟩
  rw [(MCELL_EXPLICIT 2 V L).2.2.1, mcell2] at hvin ⊢
  split at hvin
  · rename_i hcond
    have hu01 : u0 ≠ u1 := by
      intro he
      have h3 := MHFTTZN1 V L 3 hp hb
      have heq : (L.toFinset : Set V3) = ({u0, u2, u3} : Set V3) := by
        ext x; simp [L, he]
      rw [heq] at h3
      have := affDim_triple_le u0 u2 u3
      omega
    have ha0 : 0 < hl [u0, u1] / Real.sqrt 2 :=
      div_pos (ht1 ▸ BARV_IMP_HL_1_POS_LT V L hs hp hb) (Real.sqrt_pos.mpr two_pos)
    have ha1 : hl [u0, u1] / Real.sqrt 2 < 1 :=
      (div_lt_one (Real.sqrt_pos.mpr two_pos)).2 (ht1 ▸ hcond.1)
    have hs3vor1 : omegaListN V L 3 ∈ voronoiList V [u0, u1] :=
      ht1 ▸ OMEGA_LIST_N_IN_VORONOI_LIST_GEN V L 3 1 3 hp hs hb (by omega) (by omega)
    have hmV : mxi V L ∈ voronoiList V [u0, u1] :=
      ht1 ▸ p13u_mxi_in_voronoi hs hp hb (by omega) hcond.2
    have hu0V : u0 ∈ V := BARV_SUBSET V 3 L hb (by simp [L])
    have hu1V : u1 ∈ V := BARV_SUBSET V 3 L hb (by simp [L])
    have notInPair : ∀ {q : V3}, q ∈ voronoiList V [u0, u1] → q ∉ ({u0, u1} : Set V3) := by
      rintro q hq (hq0 | hq1)
      · have h1 := p13u_voronoiList_mem_closed hq
          (show u1 ∈ ([u0, u1].toFinset : Set V3) by simp) u0 hu0V
        rw [hq0, dist_self] at h1; linarith [dist_pos.mpr hu01]
      · have h1 := p13u_voronoiList_mem_closed hq
          (show u0 ∈ ([u0, u1].toFinset : Set V3) by simp) u1 hu1V
        rw [hq1, dist_self] at h1; linarith [dist_pos.mpr hu01.symm]
    have hdis : Disjoint ({u0, u1} : Set V3) ({mxi V L, omegaListN V L 3} : Set V3) :=
      Set.disjoint_right.mpr <| by
        rintro q (rfl | rfl)
        · exact notInPair hmV
        · exact notInPair hs3vor1
    rw [ite_eq_left hcond, ht1]
    change EventuallyRadial v
      ((rconeGe u0 u1 (hl [u0, u1] / Real.sqrt 2) ∩ rconeGe u1 u0 (hl [u0, u1] / Real.sqrt 2)) ∩
        affGe {u0, u1} {mxi V L, omegaListN V L 3})
    rcases hv2 with hv0 | hv1
    · rw [hv0]
      exact p13u_erInter u0
        (p13u_erInter u0
          (EVENTUALLY_RADIAL_RCONE_GE_ABC_A _ u0 u1)
          (EVENTUALLY_RADIAL_RCONE_GE_ABC_B _ u1 u0 hu01.symm ha0 ha1))
        (EVENTUALLY_RADIAL_AFF_GE u0 u1 _ _ hdis)
    · have h01 : ({u0, u1} : Set V3) = {u1, u0} := Set.pair_comm u0 u1
      rw [hv1, h01]
      exact p13u_erInter u1
        (p13u_erInter u1
          (EVENTUALLY_RADIAL_RCONE_GE_ABC_B _ u0 u1 hu01 ha0 ha1)
          (EVENTUALLY_RADIAL_RCONE_GE_ABC_A _ u1 u0))
        (EVENTUALLY_RADIAL_AFF_GE u1 u0 _ _ (h01 ▸ hdis))
  · exact absurd hvin (Set.notMem_empty v)

/-- HOL `URRPHBZ2` (URRPHBZ2.hl:215–972): every Marchal cell `mcell k V ul` is
eventually radial at every packing point `v ∈ V`. -/
theorem URRPHBZ2 (V : Set V3) (ul : List V3) (k : ℕ) (v : V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul) (hv : v ∈ V) :
    EventuallyRadial v (mcell k V ul) := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hb
  by_cases hout : v ∈ mcell k V [u0, u1, u2, u3]
  swap
  · exact p13u_erNotInClosed v hout (CLOSED_MCELL V [u0, u1, u2, u3] hs hp hb k)
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with
    rfl | rfl | rfl | rfl | hk4
  · rw [(MCELL_EXPLICIT 0 V _).1, mcell0] at hout
    have hveq : v = u0 := ROGERS_INTER_V_LEMMA V [u0, u1, u2, u3] v hs hp hb hv hout.1
    exact absurd (by simp [hveq, Metric.mem_ball, hdV]) hout.2
  · exact p13u_k1Case V u0 u1 u2 u3 v hs hp hb hv hout
  · exact p13u_k2Case V u0 u1 u2 u3 v hs hp hb hv hout
  · exact p13u_k3Case V u0 u1 u2 u3 v hs hp hb hv hout
  · exact p13u_k4Case V u0 u1 u2 u3 v k hp hb hv hk4 hout

end Kepler.Text
end

/-! ### Section: `QzksykgPerm` -/
section
/-!
# Rogers-Cell Permutations and `mcell 2` Swap Invariance (`QZKSYKG.hl`, Part 1)

Port of Flyspeck `packing/QZKSYKG.hl` supporting kit:
* Convex-hull decomposition (`convexHull4Imp31`) and closest-point membership.
* `{0, 1}`-swap and tail-fixed permutation invariance (`LEFT_ACTION_LIST_1_PROPERTIES_ALT`,
  `MCELL2_PERMUTE_01`, `RVFXZBU_p14`, `ynhyjit_p14`, `ynhyjit_i3_p14`).
-/

namespace Kepler.Text

open Kepler.Geom Set

/-! ## Convex hull 4 -> (3, 1) split -/

/-- HOL `CONVEX_HULL_4_IMP_3_1` (QZKSYKG.hl:26-75). -/
theorem convexHull4Imp31 {a b c d x : V3}
    (hx : x ∈ convexHull ℝ ({a, b, c, d} : Set V3)) :
    ∃ x1 : V3, ∃ t1 t2 : ℝ, x1 ∈ convexHull ℝ ({a, b, c} : Set V3) ∧
      0 ≤ t1 ∧ 0 ≤ t2 ∧ t1 + t2 = 1 ∧ x = t1 • x1 + t2 • d := by
  by_cases hd : d ∈ ({a, b, c} : Set V3)
  · refine ⟨x, 1, 0, convexHull_mono ?_ hx, by norm_num, by norm_num, by norm_num, by simp⟩
    rintro y (rfl | rfl | rfl | rfl) <;> first | exact hd | simp
  · have h4 : x ∈ convexHull ℝ ((insert d ({a, b, c} : Finset V3) : Finset V3) : Set V3) :=
      convexHull_mono (by rintro y (rfl | rfl | rfl | rfl) <;> simp) hx
    rw [Finset.convexHull_eq] at h4
    obtain ⟨w, hwpos, hwsum, hwx⟩ := h4
    rw [Finset.centerMass_eq_of_sum_1 _ id hwsum] at hwx
    simp only [id_eq] at hwx
    have hnd : d ∉ ({a, b, c} : Finset V3) := by simpa using hd
    rw [Finset.sum_insert hnd] at hwx hwsum
    have hwd0 : 0 ≤ w d := hwpos d (Finset.mem_insert_self _ _)
    have h3 : ∑ y ∈ ({a, b, c} : Finset V3), w y = 1 - w d := by linarith
    by_cases hpos1 : 0 < 1 - w d
    · have hw' : ∀ y ∈ ({a, b, c} : Finset V3), 0 ≤ (1 - w d)⁻¹ * w y := fun y hy =>
        mul_nonneg (inv_nonneg.2 hpos1.le) (hwpos y (Finset.mem_insert_of_mem hy))
      have hsum1 : ∑ y ∈ ({a, b, c} : Finset V3), (1 - w d)⁻¹ * w y = 1 := by
        rw [← Finset.mul_sum, h3, inv_mul_cancel₀ hpos1.ne']
      have hx1 : (1 - w d)⁻¹ • ∑ y ∈ ({a, b, c} : Finset V3), w y • y ∈
          convexHull ℝ ({a, b, c} : Set V3) := by
        rw [show ({a, b, c} : Set V3) = (({a, b, c} : Finset V3) : Set V3) by simp,
          Finset.convexHull_eq]
        refine ⟨fun y => (1 - w d)⁻¹ * w y, hw', hsum1, ?_⟩
        rw [Finset.centerMass_eq_of_sum_1 _ id hsum1, Finset.smul_sum]
        simp only [id_eq, smul_smul]
      refine ⟨_, 1 - w d, w d, hx1, hpos1.le, hwd0, by linarith, ?_⟩
      rw [smul_smul, mul_inv_cancel₀ hpos1.ne', one_smul, ← hwx]; abel
    · have hpos : ∀ y ∈ ({a, b, c} : Finset V3), 0 ≤ w y := fun y hy =>
        hwpos y (Finset.mem_insert_of_mem hy)
      have hwd1 : w d = 1 := by linarith [Finset.sum_nonneg hpos]
      have hwz := (Finset.sum_eq_zero_iff_of_nonneg hpos).mp (by linarith)
      have hsum0 : ∑ y ∈ ({a, b, c} : Finset V3), w y • y = 0 :=
        Finset.sum_eq_zero fun y hy => by rw [hwz y hy, zero_smul]
      rw [hwd1, hsum0, one_smul, add_zero] at hwx
      exact ⟨a, 0, 1, subset_convexHull ℝ _ (by simp), by norm_num, by norm_num, by norm_num,
        by simp [hwx]⟩

/-! ## Closest-point, Voronoi, and `{0,1}`-swap kit -/

/-- The selected closest point of a nonempty closed set belongs to it. -/
theorem p14_closestPoint_mem {K : Set V3} {x : V3} (hne : K.Nonempty)
    (hc : IsClosed K) : closestPoint K x ∈ K := by
  obtain ⟨k0, hk0⟩ := hne
  have hcomp : IsCompact (K ∩ Metric.closedBall x (dist k0 x)) :=
    (isCompact_closedBall x (dist k0 x)).inter_left hc
  obtain ⟨y, hy, hmin⟩ := hcomp.exists_isMinOn ⟨k0, hk0, Metric.mem_closedBall.2 le_rfl⟩
    (continuous_const.dist continuous_id).continuousOn
  have hmin' : ∀ z ∈ K, dist x y ≤ dist x z := fun z hz => by
    by_cases hz' : z ∈ Metric.closedBall x (dist k0 x)
    · exact hmin ⟨hz, hz'⟩
    · have h2 : dist x y ≤ dist k0 x := by
        rw [dist_comm k0 x]; exact hmin ⟨hk0, Metric.mem_closedBall.2 le_rfl⟩
      have hgt : dist k0 x < dist x z := by
        rw [Metric.mem_closedBall, dist_comm] at hz'; exact lt_of_not_ge hz'
      exact h2.trans hgt.le
  exact (Classical.epsilon_spec (p := fun w : V3 => w ∈ K ∧ ∀ z ∈ K, dist x w ≤ dist x z)
    ⟨y, hy.1, hmin'⟩).1

/-- The squared norm is the self dot product. -/
theorem p14_norm_sq_dot (v : V3) :
    ‖v‖ ^ 2 = (v : Fin 3 → ℝ) ⬝ᵥ (v : Fin 3 → ℝ) := by
  rw [← real_inner_self_eq_norm_sq v, EuclideanSpace.inner_eq_star_dotProduct]; simp

/-- Left action of a permutation swapping `0` and `1` and fixing the tail. -/
theorem p14_leftActionList_swap01 (u0 u1 u2 u3 : V3) (p : Equiv.Perm ℕ)
    (h0 : p 0 = 1) (h1 : p 1 = 0) (hfix : ∀ j : ℕ, 2 ≤ j → p j = j) :
    leftActionList p [u0, u1, u2, u3] = [u1, u0, u2, u3] := by
  have e0 : p.symm 0 = 1 := (Equiv.symm_apply_eq p).2 h1.symm
  have e1 : p.symm 1 = 0 := (Equiv.symm_apply_eq p).2 h0.symm
  have e2 : p.symm 2 = 2 := (Equiv.symm_apply_eq p).2 (hfix 2 le_rfl).symm
  have e3 : p.symm 3 = 3 := (Equiv.symm_apply_eq p).2 (hfix 3 (by omega)).symm
  simp [leftActionList, List.range_succ, e0, e1, e2, e3]

private theorem p14_leftActionList_refl01 (u0 u1 u2 u3 : V3) (p : Equiv.Perm ℕ)
    (h0 : p 0 = 0) (h1 : p 1 = 1) (hfix : ∀ j : ℕ, 2 ≤ j → p j = j) :
    leftActionList p [u0, u1, u2, u3] = [u0, u1, u2, u3] := by
  have e0 : p.symm 0 = 0 := (Equiv.symm_apply_eq p).2 h0.symm
  have e1 : p.symm 1 = 1 := (Equiv.symm_apply_eq p).2 h1.symm
  have e2 : p.symm 2 = 2 := (Equiv.symm_apply_eq p).2 (hfix 2 le_rfl).symm
  have e3 : p.symm 3 = 3 := (Equiv.symm_apply_eq p).2 (hfix 3 (by omega)).symm
  simp [leftActionList, List.range_succ, e0, e1, e2, e3]

private theorem p14_seg_dist_eq {a b x y : V3} (h1 : dist a x = dist a y)
    (h2 : dist b x = dist b y) {p : V3} (hp : p ∈ segment ℝ a b) : dist p x = dist p y := by
  obtain ⟨α, β, -, -, hαβ, rfl⟩ := hp
  have key : ∀ z : V3, dist z x ^ 2 - dist z y ^ 2 =
      2 * inner ℝ z (y - x) + (‖x‖ ^ 2 - ‖y‖ ^ 2) := fun z => by
    rw [dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real, inner_sub_right]; ring
  have hsq : dist (α • a + β • b) x ^ 2 = dist (α • a + β • b) y ^ 2 := by
    have φa : 2 * inner ℝ a (y - x) + (‖x‖ ^ 2 - ‖y‖ ^ 2) = 0 := by rw [← key a, h1, sub_self]
    have φb : 2 * inner ℝ b (y - x) + (‖x‖ ^ 2 - ‖y‖ ^ 2) = 0 := by rw [← key b, h2, sub_self]
    have hdiff := key (α • a + β • b)
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at hdiff
    linear_combination hdiff + α * φa + β * φb - (‖x‖ ^ 2 - ‖y‖ ^ 2) * hαβ
  rw [sq_eq_sq_iff_abs_eq_abs, abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at hsq
  exact hsq

/-- The packing points of a `barV V 3` list lie in `V`. -/
theorem p14_mem_V_of_barV {V : Set V3} {u0 u1 u2 u3 : V3}
    (hb : barV V 3 [u0, u1, u2, u3]) :
    u0 ∈ V ∧ u1 ∈ V ∧ u2 ∈ V ∧ u3 ∈ V := by
  have hsub := BARV_SUBSET V 3 [u0, u1, u2, u3] hb
  exact ⟨hsub (by simp), hsub (by simp),
         hsub (by simp), hsub (by simp)⟩

private theorem p14_barV_swap01 {V : Set V3} {u0 u1 u2 u3 : V3} (hp : Packing V)
    (hb : barV V 3 [u0, u1, u2, u3]) : barV V 3 [u1, u0, u2, u3] := by
  have hV := p14_mem_V_of_barV hb
  refine ⟨rfl, fun w ⟨⟨yl, hy⟩, hwne⟩ => ?_⟩
  have hcongr : ∀ {a b : List V3}, (a.toFinset : Set V3) = (b.toFinset : Set V3) → a.length =
    b.length →
      voronoiNondg V b → voronoiNondg V a := fun hs hl h => by
    simpa only [voronoiNondg, voronoiList, hs, hl] using h
  match w with
  | [] => simp at hwne
  | [x] =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hy
    rcases hy with ⟨rfl, -⟩
    refine ⟨by norm_num, ?_, ?_⟩
    · intro q hq
      have he : q = u1 := by simpa using hq
      exact he.symm ▸ hV.2.1
    · have hv : voronoiList V [u1] = voronoiClosed V u1 := VORONOI_LIST_SING V u1
      rw [hv, AFF_DIM_VORONOI_CLOSED V u1 hp]
      norm_num
  | [x, y] =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hy
    rcases hy with ⟨rfl, rfl, -⟩
    exact hcongr (a := [u1, u0]) (b := [u0, u1]) (by ext z; simp; tauto) rfl
      (hb.2 [u0, u1] ⟨INITIAL_SUBLIST_APPEND [u0, u1] [u2, u3], by simp⟩)
  | [x, y, z] =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hy
    rcases hy with ⟨rfl, rfl, rfl, -⟩
    exact hcongr (a := [u1, u0, u2]) (b := [u0, u1, u2]) (by ext q; simp; tauto) rfl
      (hb.2 [u0, u1, u2] ⟨INITIAL_SUBLIST_APPEND [u0, u1, u2] [u3], by simp⟩)
  | [x, y, z, w'] =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hy
    rcases hy with ⟨rfl, rfl, rfl, rfl, -⟩
    exact hcongr (a := [u1, u0, u2, u3]) (b := [u0, u1, u2, u3]) (by ext q; simp; tauto) rfl
      (hb.2 [u0, u1, u2, u3] ⟨⟨[], by simp⟩, by simp⟩)
  | _ :: _ :: _ :: _ :: _ :: _ =>
    have := congrArg List.length hy; simp at this

private theorem p14_mxi_swap {V : Set V3} {u0 u1 u2 u3 : V3}
    (hb : barV V 3 [u0, u1, u2, u3])
    (hω2 : omegaListN V [u1, u0, u2, u3] 2 = omegaListN V [u0, u1, u2, u3] 2)
    (hω3 : omegaListN V [u1, u0, u2, u3] 3 = omegaListN V [u0, u1, u2, u3] 3) :
    mxi V [u1, u0, u2, u3] = mxi V [u0, u1, u2, u3] := by
  have hV := p14_mem_V_of_barV hb
  have hT1 := (TRUNCATE_SIMPLEX_EXPLICIT_2 u1 u0 u2 u3).2
  have hT2 := (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2
  have hhl : hl (truncateSimplex 2 [u1, u0, u2, u3]) = hl (truncateSimplex 2 [u0, u1, u2, u3]) := by
    rw [hl, hl, hT1, hT2]; congr 1; ext x; simp; tauto
  unfold mxi
  rw [hhl, hω2, hω3]
  by_cases hc : Real.sqrt 2 ≤ hl (truncateSimplex 2 [u0, u1, u2, u3])
  · simp [hc]
  · simp only [hc, ↓reduceIte]
    have hωDist : ∀ j ∈ ({2, 3} : Set ℕ),
        dist (omegaListN V [u0, u1, u2, u3] j) u0 = dist (omegaListN V [u0, u1, u2, u3] j) u1 := by
      rintro j (rfl | rfl)
      · have hmem := OMEGA_LIST_N_IN_VORONOI_LIST V [u0, u1, u2, u3] 3 2 hb (by omega)
        rw [hT2, voronoiList, voronoiSet, Set.mem_sInter] at hmem
        exact le_antisymm
          ((hmem _ ⟨u0, by simp, rfl⟩) u1 hV.2.1)
          ((hmem _ ⟨u1, by simp, rfl⟩) u0 hV.1)
      · have hmem := OMEGA_LIST_N_IN_VORONOI_LIST V [u0, u1, u2, u3] 3 3 hb le_rfl
        rw [TRUNCATE_SIMPLEX_EXPLICIT_3, voronoiList, voronoiSet, Set.mem_sInter] at hmem
        exact le_antisymm
          ((hmem _ ⟨u0, by simp, rfl⟩) u1 hV.2.1)
          ((hmem _ ⟨u1, by simp, rfl⟩) u0 hV.1)
    have hseg : ∀ q ∈ convexHull ℝ
        {omegaListN V [u0, u1, u2, u3] 2, omegaListN V [u0, u1, u2, u3] 3},
        dist q u0 = dist q u1 := fun q hq =>
      p14_seg_dist_eq (hωDist 2 (by simp)) (hωDist 3 (by simp))
        (convexHull_pair (𝕜 := ℝ) (omegaListN V [u0, u1, u2, u3] 2) (omegaListN V [u0, u1, u2, u3]
          3) ▸ hq)
    apply congrArg Classical.epsilon
    funext q
    apply propext
    constructor
    · rintro ⟨hm, hd⟩
      refine ⟨hm, ?_⟩
      change dist q u1 = Real.sqrt 2 at hd
      change dist q u0 = Real.sqrt 2
      rwa [hseg q hm]
    · rintro ⟨hm, hd⟩
      refine ⟨hm, ?_⟩
      change dist q u0 = Real.sqrt 2 at hd
      change dist q u1 = Real.sqrt 2
      rwa [← hseg q hm]

/-- The full `{0,1}`-swap invariance pack (`barV`, `omega 1..3`, `mxi`). -/
theorem p14_swap_pack {V : Set V3} {u0 u1 u2 u3 : V3}
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 [u0, u1, u2, u3])
    (hhl : hl [u0, u1] < Real.sqrt 2) (_hsq : Real.sqrt 2 ≤ hl [u0, u1, u2, u3]) :
    barV V 3 [u1, u0, u2, u3] ∧
      omegaListN V [u1, u0, u2, u3] 1 = omegaListN V [u0, u1, u2, u3] 1 ∧
      omegaListN V [u1, u0, u2, u3] 2 = omegaListN V [u0, u1, u2, u3] 2 ∧
      omegaListN V [u1, u0, u2, u3] 3 = omegaListN V [u0, u1, u2, u3] 3 ∧
      mxi V [u1, u0, u2, u3] = mxi V [u0, u1, u2, u3] := by
  have hbV := p14_barV_swap01 hp hb
  have hhl1 : hl [u1, u0] = hl [u0, u1] := by rw [hl, hl]; congr 1; ext x; simp; tauto
  have hw1 : omegaListN V [u1, u0, u2, u3] 1 = omegaListN V [u0, u1, u2, u3] 1 := by
    rw [OMEGA_LIST_1_EXPLICIT_NEW u1 u0 u2 u3 V _ hs hp hbV rfl (hhl1 ▸ hhl),
        OMEGA_LIST_1_EXPLICIT_NEW u0 u1 u2 u3 V _ hs hp hb rfl hhl]
    exact congrArg circumcenter (Set.pair_comm u1 u0)
  have hw2 : omegaListN V [u1, u0, u2, u3] 2 = omegaListN V [u0, u1, u2, u3] 2 := by
    change closestPoint (voronoiList V (truncateSimplex 2 [u1, u0, u2, u3])) (omegaListN V _ 1) =
         closestPoint (voronoiList V (truncateSimplex 2 [u0, u1, u2, u3])) (omegaListN V _ 1)
    rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 u1 u0 u2 u3).2, (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2,
      voronoiList, voronoiList, show ([u1, u0, u2].toFinset : Set V3) = ([u0, u1, u2].toFinset : Set
        V3) by
        ext x; simp; tauto, hw1]
  have hw3 : omegaListN V [u1, u0, u2, u3] 3 = omegaListN V [u0, u1, u2, u3] 3 := by
    change closestPoint (voronoiList V (truncateSimplex 3 [u1, u0, u2, u3])) (omegaListN V _ 2) =
         closestPoint (voronoiList V (truncateSimplex 3 [u0, u1, u2, u3])) (omegaListN V _ 2)
    rw [TRUNCATE_SIMPLEX_EXPLICIT_3, TRUNCATE_SIMPLEX_EXPLICIT_3, voronoiList, voronoiList,
      show ([u1, u0, u2, u3].toFinset : Set V3) = ([u0, u1, u2, u3].toFinset : Set V3) by
        ext x; simp; tauto, hw2]
  exact ⟨hbV, hw1, hw2, hw3, p14_mxi_swap hb hw2 hw3⟩

/-! ## Permutation kit & invariance theorems -/

/-- A typed permutation fixing `0` and every `j ≥ 1` is the identity. -/
theorem p14_eqRefl_of_fix {p : Equiv.Perm ℕ}
    (h0 : p 0 = 0) (hfix : ∀ j, 1 ≤ j → p j = j) : p = Equiv.refl ℕ :=
  Equiv.ext fun j => by cases j with | zero => exact h0 | succ k => exact hfix _ (Nat.succ_pos k)

/-- The identity permutation acts trivially. -/
theorem p14_leftActionList_refl {α : Type*} [Inhabited α] (ul : List α) :
    leftActionList (Equiv.refl ℕ) ul = ul := by
  refine List.ext_get (by simp [leftActionList]) fun n _ h2 => ?_
  simp [leftActionList, Equiv.refl_symm, h2]

/-- Explicit shape of the left action on a four-element list. -/
theorem p14_leftActionList_four_explicit (p : Equiv.Perm ℕ) (u0 u1 u2 u3 : V3) :
    leftActionList p [u0, u1, u2, u3]
      = [[u0, u1, u2, u3].getD (p.symm 0) default, [u0, u1, u2, u3].getD (p.symm 1) default,
         [u0, u1, u2, u3].getD (p.symm 2) default, [u0, u1, u2, u3].getD (p.symm 3) default] := by
  simp only [leftActionList]; norm_num [List.range_succ, List.range_zero]

private theorem p14_perm01_dichotomy {p : Equiv.Perm ℕ}
    (hperm : permutes p ({0, 1} : Set ℕ)) :
    (p 0 = 0 ∧ p 1 = 1) ∨ (p 0 = 1 ∧ p 1 = 0) := by
  have h0 : p 0 = 0 ∨ p 0 = 1 := by simpa using (hperm 0).1 (by simp)
  have h1 : p 1 = 0 ∨ p 1 = 1 := by simpa using (hperm 1).1 (by simp)
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact absurd (p.injective (h0.trans h1.symm)) (by decide)
  · exact Or.inl ⟨h0, h1⟩
  · exact Or.inr ⟨h0, h1⟩
  · exact absurd (p.injective (h0.trans h1.symm)) (by decide)

private theorem p14_Icc01_eq_pair : (Set.Icc 0 1 : Set ℕ) = {0, 1} := by
  ext n; simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]; omega

private theorem p14_mcell2_swap {V : Set V3} {u0 u1 u2 u3 : V3}
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 [u0, u1, u2, u3]) :
    mcell 2 V [u1, u0, u2, u3] = mcell 2 V [u0, u1, u2, u3] := by
  rw [(MCELL_EXPLICIT 2 V _).2.2.1, (MCELL_EXPLICIT 2 V _).2.2.1]
  have hhl1 : hl (truncateSimplex 1 [u1, u0, u2, u3]) = hl (truncateSimplex 1 [u0, u1, u2, u3]) :=
    by
    rw [hl, hl, (TRUNCATE_SIMPLEX_EXPLICIT_1 u1 u0 u2 u3).2.2,
      (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2]
    congr 1; ext x; simp; tauto
  have hhlfull : hl [u1, u0, u2, u3] = hl [u0, u1, u2, u3] := by
    rw [hl, hl]; congr 1; ext x; simp; tauto
  unfold mcell2
  rw [hhl1, hhlfull]
  by_cases hcond : hl (truncateSimplex 1 [u0, u1, u2, u3]) < Real.sqrt 2 ∧
      Real.sqrt 2 ≤ hl [u0, u1, u2, u3]
  · have hhl : hl [u0, u1] < Real.sqrt 2 := (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2 ▸ hcond.1
    obtain ⟨-, -, -, hw3, hmxi⟩ := p14_swap_pack hs hp hb hhl hcond.2
    rw [ite_eq_left hcond, ite_eq_left hcond, hmxi, hw3]
    change (rconeGe u1 u0 _ ∩ rconeGe u0 u1 _) ∩ affGe {u1, u0} _ =
           (rconeGe u0 u1 _ ∩ rconeGe u1 u0 _) ∩ affGe {u0, u1} _
    rw [Set.inter_comm (rconeGe u1 u0 _), Set.pair_comm u1 u0]
  · simp [hcond]

/-- HOL `YNHYJIT` (YNHYJIT.hl:33-103), PA14 copy. -/
theorem ynhyjit_p14 {V : Set V3} {ul vl : List V3} {i : ℕ} {p : Equiv.Perm ℕ}
    (hsat : saturated V) (hpack : Packing V) (hbar : barV V 3 ul)
    (hi : i ∈ ({2, 3, 4} : Set ℕ))
    (h1 : hl (truncateSimplex (i - 1) ul) < Real.sqrt 2)
    (h2 : Real.sqrt 2 ≤ hl ul)
    (hperm : permutes p (Set.Icc 0 (i - 1)))
    (hfix : ∀ j : ℕ, i ≤ j → p j = j)
    (hvl : vl = leftActionList p ul) :
    barV V 3 vl ∧
      ∀ j : ℕ, i - 1 ≤ j → j ≤ 3 → omegaListN V vl j = omegaListN V ul j := by
  subst hvl
  rcases hi with rfl | rfl | rfl
  · obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hbar
    rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2] at h1
    rcases p14_perm01_dichotomy (p14_Icc01_eq_pair ▸ hperm) with ⟨h0, hp1⟩ | ⟨h0, hp1⟩
    · rw [p14_leftActionList_refl01 u0 u1 u2 u3 p h0 hp1 hfix]
      exact ⟨hbar, fun _ _ _ => rfl⟩
    · rw [p14_leftActionList_swap01 u0 u1 u2 u3 p h0 hp1 hfix]
      obtain ⟨hbarV, hw1, hw2, hw3, -⟩ := p14_swap_pack hsat hpack hbar h1 h2
      exact ⟨hbarV, fun j hj1 hj2 => by interval_cases j <;> assumption⟩
  · obtain ⟨hbarV, hω2, hω3, -⟩ :=
      LEFT_ACTION_LIST_PROPERTIES hpack hsat hbar h1 h2 hperm hfix rfl
    exact ⟨hbarV, fun j hj1 hj2 => by interval_cases j <;> assumption⟩
  · exfalso
    obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hbar
    rw [TRUNCATE_SIMPLEX_EXPLICIT_3] at h1; linarith

/-- HOL `LEFT_ACTION_LIST_1_PROPERTIES_ALT` (TSKAJXY3.hl:1694). -/
theorem LEFT_ACTION_LIST_1_PROPERTIES_ALT (V : Set V3) (ul : List V3) (xl : List V3)
    (p : Equiv.Perm ℕ) (hp : Packing V) (hs : saturated V) (hb : barV V 3 ul)
    (hperm : permutes p {0, 1}) (hfix : ∀ j : ℕ, 2 ≤ j → p j = j)
    (hhl : hl (truncateSimplex 1 ul) < Real.sqrt 2)
    (hsq : Real.sqrt 2 ≤ hl ul) (hxl : xl = leftActionList p ul) :
    barV V 3 xl ∧
      omegaListN V xl 1 = omegaListN V ul 1 ∧
      omegaListN V xl 2 = omegaListN V ul 2 ∧
      omegaListN V xl 3 = omegaListN V ul 3 ∧
      mxi V xl = mxi V ul := by
  subst hxl
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hb
  rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2] at hhl
  rcases p14_perm01_dichotomy hperm with ⟨h0, hp1⟩ | ⟨h0, hp1⟩
  · rw [p14_leftActionList_refl01 u0 u1 u2 u3 p h0 hp1 hfix]
    exact ⟨hb, rfl, rfl, rfl, rfl⟩
  · rw [p14_leftActionList_swap01 u0 u1 u2 u3 p h0 hp1 hfix]
    exact p14_swap_pack hs hp hb hhl hsq

/-- HOL `MCELL2_PERMUTE_01` (TSKAJXY3.hl:1714). -/
theorem MCELL2_PERMUTE_01 (V : Set V3) (ul : List V3) (hs : saturated V)
    (hp : Packing V) (hb : barV V 3 ul) (hn : ¬nullSet (mcell2 V ul)) :
    ∃ vl : List V3, elV ul 0 = elV vl 1 ∧ elV ul 1 = elV vl 0 ∧
      mxi V ul = mxi V vl ∧ omegaListN V ul 3 = omegaListN V vl 3 ∧
      hl (truncateSimplex 1 ul) = hl (truncateSimplex 1 vl) ∧
      mcell2 V ul = mcell2 V vl ∧ barV V 3 vl := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hb
  have hcond : hl (truncateSimplex 1 [u0, u1, u2, u3]) < Real.sqrt 2 ∧
      Real.sqrt 2 ≤ hl [u0, u1, u2, u3] := by
    by_contra hc; rw [mcell2, ite_eq_right hc] at hn; exact hn (by simp [nullSet])
  have hhl' : hl [u0, u1] < Real.sqrt 2 := (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2 ▸ hcond.1
  obtain ⟨hbV, -, -, hw3, hmxi⟩ := p14_swap_pack hs hp hb hhl' hcond.2
  have hhlv : hl (truncateSimplex 1 [u0, u1, u2, u3]) = hl (truncateSimplex 1 [u1, u0, u2, u3]) :=
    by
    rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2,
      (TRUNCATE_SIMPLEX_EXPLICIT_1 u1 u0 u2 u3).2.2, hl, hl]
    congr 1; ext x; simp; tauto
  have hm2 : mcell2 V [u0, u1, u2, u3] = mcell2 V [u1, u0, u2, u3] := by
    rw [← (MCELL_EXPLICIT 2 V _).2.2.1, ← (MCELL_EXPLICIT 2 V _).2.2.1]
    exact (p14_mcell2_swap hs hp hb).symm
  exact ⟨[u1, u0, u2, u3], rfl, rfl, hmxi.symm, hw3.symm, hhlv, hm2, hbV⟩

/-- HOL `RVFXZBU_concl` (RVFXZBU.hl:32-36), PA14 copy. -/
theorem RVFXZBU_p14 {V : Set V3} {ul : List V3} {i : ℕ} {p : Equiv.Perm ℕ}
    (hi : i ∈ ({0, 1, 2, 3, 4} : Set ℕ))
    (hsat : saturated V) (hpack : Packing V) (hbar : barV V 3 ul)
    (hperm : permutes p (Set.Icc 0 (i - 1)))
    (hfix : ∀ j, i ≤ j → p j = j) :
    mcell i V (leftActionList p ul) = mcell i V ul := by
  have hpermLt : ∀ {k : ℕ}, permutes p (Set.Icc 0 (k - 1)) → (∀ j, k ≤ j → p j = j) →
      permutes p {j : ℕ | j < k} := fun {k} hp hf m => by
    constructor
    · intro hm
      change m < k at hm
      have h1 := (hp m).mp ⟨Nat.zero_le _, by omega⟩
      simp only [Set.mem_Icc] at h1
      change p m < k; omega
    · intro hpm
      change p m < k at hpm
      change m < k
      by_contra hlt
      rw [hf m (Nat.le_of_not_lt hlt)] at hpm; exact hlt hpm
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · rw [p14_eqRefl_of_fix (hfix 0 (Nat.zero_le 0)) (fun j _ => hfix j (Nat.zero_le j)),
      p14_leftActionList_refl]
  · have h0 : p 0 = 0 := by have := (hperm 0).mp (by simp); simp only [Set.mem_Icc] at this; omega
    rw [p14_eqRefl_of_fix h0 hfix, p14_leftActionList_refl]
  · obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hbar
    rcases p14_perm01_dichotomy (p14_Icc01_eq_pair ▸ hperm) with ⟨h0, hp1⟩ | ⟨h0, hp1⟩
    · rw [p14_leftActionList_refl01 u0 u1 u2 u3 p h0 hp1 hfix]
    · rw [p14_leftActionList_swap01 u0 u1 u2 u3 p h0 hp1 hfix]
      exact p14_mcell2_swap hsat hpack hbar
  · obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hbar
    have hperm4 : permutes p {j : ℕ | j < 4} := fun x => by
      constructor
      · intro hx; change x < 4 at hx; change p x < 4
        by_cases hx3 : x < 3
        · have := (hperm x).1 ⟨Nat.zero_le _, by omega⟩; simp only [Set.mem_Icc] at this; omega
        · rw [show x = 3 by omega, hfix 3 le_rfl]; omega
      · intro hpx; change p x < 4 at hpx; change x < 4
        by_contra hx; rw [hfix x (by omega)] at hpx; exact hx hpx
    have hsetFull : ((leftActionList p [u0, u1, u2, u3]).toFinset : Set V3) = ([u0, u1, u2,
      u3].toFinset : Set V3) :=
      SET_OF_LIST_LEFT_ACTION_LIST [u0, u1, u2, u3] p hperm4
    have hsetTr2 : ((truncateSimplex 2 (leftActionList p [u0, u1, u2, u3])).toFinset : Set V3) =
        ((truncateSimplex 2 [u0, u1, u2, u3]).toFinset : Set V3) := by
      rw [p14_leftActionList_four_explicit, (TRUNCATE_SIMPLEX_EXPLICIT_2 ..).2,
        (TRUNCATE_SIMPLEX_EXPLICIT_2 ..).2]
      have hsymm : ∀ j < 3, p.symm j < 3 := fun j hj => by
        by_contra h; have := hfix (p.symm j) (Nat.le_of_not_lt h)
        rw [Equiv.apply_symm_apply] at this; omega
      ext x
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (rfl | rfl | rfl)
        · have := hsymm 0 (by omega); interval_cases p.symm 0 <;> simp
        · have := hsymm 1 (by omega); interval_cases p.symm 1 <;> simp
        · have := hsymm 2 (by omega); interval_cases p.symm 2 <;> simp
      · have hback : ∀ t < 3, [u0, u1, u2, u3].getD t default =
            [u0, u1, u2, u3].getD (p.symm 0) default ∨
            [u0, u1, u2, u3].getD t default = [u0, u1, u2, u3].getD (p.symm 1) default ∨
            [u0, u1, u2, u3].getD t default = [u0, u1, u2, u3].getD (p.symm 2) default :=
          fun t ht => by
            have hpt : p t < 3 := (hpermLt hperm hfix t).1 ht
            have e : [u0, u1, u2, u3].getD (p.symm (p t)) default = [u0, u1, u2, u3].getD t default
              := by
              rw [Equiv.symm_apply_apply]
            interval_cases h : p t <;> simp only [e.symm, true_or, or_true]
        rintro (rfl | rfl | rfl)
        · exact hback 0 (by omega)
        · exact hback 1 (by omega)
        · exact hback 2 (by omega)
    have hhl2 : hl (truncateSimplex 2 (leftActionList p [u0, u1, u2, u3])) =
        hl (truncateSimplex 2 [u0, u1, u2, u3]) := by rw [hl, hl, hsetTr2]
    have hhlfull : hl (leftActionList p [u0, u1, u2, u3]) = hl [u0, u1, u2, u3] := by
      rw [hl, hl, hsetFull]
    rw [(MCELL_EXPLICIT 3 V _).2.2.2.1, (MCELL_EXPLICIT 3 V _).2.2.2.1]
    unfold mcell3
    rw [hhl2, hhlfull]
    by_cases hcond : hl (truncateSimplex 2 [u0, u1, u2, u3]) < Real.sqrt 2 ∧
        Real.sqrt 2 ≤ hl [u0, u1, u2, u3]
    · obtain ⟨-, -, -, hmxi⟩ :=
        LEFT_ACTION_LIST_PROPERTIES hpack hsat hbar hcond.1 hcond.2 hperm hfix rfl
      rw [ite_eq_left hcond, ite_eq_left hcond, hsetTr2, hmxi]
    · simp [hcond]
  · have hset : ((leftActionList p ul).toFinset : Set V3) = (ul.toFinset : Set V3) :=
      SET_OF_LIST_LEFT_ACTION_LIST ul p (hbar.1 ▸ hpermLt hperm hfix)
    rw [(MCELL_EXPLICIT 4 V _).2.2.2.2 le_rfl, (MCELL_EXPLICIT 4 V _).2.2.2.2 le_rfl,
      mcell4, mcell4, show hl (leftActionList p ul) = hl ul by rw [hl, hl, hset], hset]

/-- HOL `YNHYJIT_concl` (YNHYJIT.hl:33-40), `i = 3` specialization. -/
theorem ynhyjit_i3_p14 {V : Set V3} {ul vl : List V3} {p : Equiv.Perm ℕ}
    (hsat : saturated V) (hpack : Packing V) (hbar : barV V 3 ul)
    (h1 : hl (truncateSimplex 2 ul) < Real.sqrt 2)
    (h2 : Real.sqrt 2 ≤ hl ul)
    (hperm : permutes p (Set.Icc 0 2))
    (hfix : ∀ j : ℕ, 3 ≤ j → p j = j)
    (hvl : vl = leftActionList p ul) :
    barV V 3 vl ∧
      ∀ j : ℕ, 2 ≤ j → j ≤ 3 → omegaListN V vl j = omegaListN V ul j :=
  ynhyjit_p14 (i := 3) hsat hpack hbar (by simp) h1 h2 hperm hfix hvl

end Kepler.Text
end

/-! ### Section: `Mcell2RogersCover` -/
section
/-!
# Two-Rogers Cover of `mcell 2` and `QZKSYKG1` (`QZKSYKG.hl`, Part 2)
-/

namespace Kepler.Text

open Kepler.Geom Set

private theorem dist_eq_of_voronoiList {V : Set V3} {wl : List V3} {p u0 u1 : V3}
    (hp : p ∈ voronoiList V wl) (h0 : u0 ∈ (wl.toFinset : Set V3)) (h1 : u1 ∈ (wl.toFinset : Set
      V3))
    (hu0V : u0 ∈ V) (hu1V : u1 ∈ V) : dist p u0 = dist p u1 := by
  have h0' : p ∈ voronoiClosed V u0 := Set.mem_sInter.1 hp _ ⟨u0, h0, rfl⟩
  have h1' : p ∈ voronoiClosed V u1 := Set.mem_sInter.1 hp _ ⟨u1, h1, rfl⟩
  exact le_antisymm (h0' u1 hu1V) (h1' u0 hu0V)

private theorem closestPoint_inner_le {K : Set V3} {x : V3} (hconv : Convex ℝ K)
    (hne : K.Nonempty) (hc : IsClosed K) :
    ∀ z ∈ K, (x - closestPoint K x) ⬝ᵥ (z - closestPoint K x) ≤ 0 := by
  have hne0 := hne
  obtain ⟨k0, hk0⟩ := hne0
  have hcomp : IsCompact (K ∩ Metric.closedBall x (dist k0 x)) :=
    (isCompact_closedBall x (dist k0 x)).inter_left hc
  obtain ⟨y, hy, hmin⟩ := hcomp.exists_isMinOn ⟨k0, hk0, Metric.mem_closedBall.2 le_rfl⟩
    (continuous_const.dist continuous_id).continuousOn
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal] at hmin
  have hmin' : ∀ z ∈ K, dist x y ≤ dist x z := fun z hz => by
    by_cases hz' : z ∈ Metric.closedBall x (dist k0 x)
    · exact hmin z ⟨hz, hz'⟩
    · have hgt : dist k0 x < dist x z := lt_of_not_ge fun h =>
        hz' (Metric.mem_closedBall.2 (by rwa [dist_comm]))
      have h2 : dist x y ≤ dist k0 x := by
        have h' : dist x y ≤ dist x k0 := hmin k0 ⟨hk0, Metric.mem_closedBall.2 le_rfl⟩
        rwa [dist_comm x k0] at h'
      exact h2.trans hgt.le
  have hmem : closestPoint K x ∈ K := p14_closestPoint_mem hne hc
  have hle : ∀ z ∈ K, dist x (closestPoint K x) ≤ dist x z :=
    (Classical.epsilon_spec (p := fun w : V3 => w ∈ K ∧ ∀ z ∈ K, dist x w ≤ dist x z) ⟨y, hy.1,
      hmin'⟩).2
  set p := closestPoint K x
  intro z hz
  rw [← inner_eq_dot]
  by_contra hpos; push Not at hpos
  have hpos' : 0 < inner ℝ (x - p) (z - p) := by simpa using hpos
  set t : ℝ := min 1 (inner ℝ (x - p) (z - p) / (‖z - p‖ ^ 2 + 1))
  have ht0 : 0 < t := lt_min one_pos (div_pos hpos' (by positivity))
  have ht1 : t ≤ 1 := min_le_left _ _
  have htmul : t * (‖z - p‖ ^ 2 + 1) ≤ inner ℝ (x - p) (z - p) := by
    have h1 : t ≤ inner ℝ (x - p) (z - p) / (‖z - p‖ ^ 2 + 1) := min_le_right _ _
    exact (le_div_iff₀ (by positivity)).1 h1
  have hwt : (1 - t) • p + t • z ∈ K := hconv hmem hz (by linarith) ht0.le (by ring)
  have hdist : ‖x - p‖ ≤ ‖x - ((1 - t) • p + t • z)‖ := by
    simpa only [dist_eq_norm] using hle _ hwt
  have hsq : ‖x - p‖ ^ 2 ≤ ‖(x - p) - t • (z - p)‖ ^ 2 := by
    rw [show (x - p) - t • (z - p) = x - ((1 - t) • p + t • z) by module]
    exact pow_le_pow_left₀ (norm_nonneg _) hdist 2
  rw [norm_sub_sq_real (x - p), real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    at hsq
  nlinarith only [hsq, ht0, htmul, sq_nonneg ‖z - p‖]

private theorem median_ge {u0 u1 m s1 : V3} {h : ℝ} (hs1 : s1 = midpoint ℝ u0 u1)
    (h0 : Real.sqrt 2 ≤ dist m u0) (h1 : Real.sqrt 2 ≤ dist m u1) (hd : dist u0 u1 = 2 * h) :
    2 - h ^ 2 ≤ ‖m - s1‖ ^ 2 := by
  have hpar := parallelogram_law_with_norm ℝ (m - u0) (m - u1)
  have ha : (m - u0) + (m - u1) = (2 : ℝ) • (m - s1) := by
    rw [hs1, midpoint_eq_smul_add]
    norm_num
    module
  have hb : (m - u0) - (m - u1) = u1 - u0 := by abel
  have hdu : ‖u1 - u0‖ = 2 * h := by rw [← dist_eq_norm, dist_comm]; exact hd
  rw [ha, hb, hdu, norm_smul, Real.norm_ofNat] at hpar
  have h0' : 2 ≤ ‖m - u0‖ ^ 2 := by
    have := mul_self_le_mul_self (Real.sqrt_nonneg 2) (dist_eq_norm m u0 ▸ h0)
    nlinarith only [this, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h1' : 2 ≤ ‖m - u1‖ ^ 2 := by
    have := mul_self_le_mul_self (Real.sqrt_nonneg 2) (dist_eq_norm m u1 ▸ h1)
    nlinarith only [this, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith only [hpar, h0', h1']

private theorem norm_mono_segment {x s2 s3 : V3}
    (hvar : (x - s2) ⬝ᵥ (s3 - s2) ≤ 0) {μ ν : ℝ} (hμ0 : 0 ≤ μ) (hμν : μ ≤ ν) :
    ‖x - (s2 + μ • (s3 - s2))‖ ≤ ‖x - (s2 + ν • (s3 - s2))‖ := by
  have hsq : ‖(x - s2) - μ • (s3 - s2)‖ ^ 2 ≤ ‖(x - s2) - ν • (s3 - s2)‖ ^ 2 := by
    rw [norm_sub_sq_real (x - s2), norm_sub_sq_real (x - s2), real_inner_smul_right,
      real_inner_smul_right,
        inner_eq_dot, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
    simp only [WithLp.ofLp_sub] at hvar ⊢
    nlinarith only [hμ0, hμν, hvar, sq_nonneg ‖s3 - s2‖,
      mul_nonneg (sub_nonneg.2 hμν) (show 0 ≤ -2 * ((x.ofLp - s2.ofLp) ⬝ᵥ (s3.ofLp - s2.ofLp)) by
        linarith only [hvar]),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hμν) (show 0 ≤ ν + μ by linarith only [hμ0, hμν]))
        (sq_nonneg ‖s3 - s2‖)]
  rw [show x - (s2 + μ • (s3 - s2)) = (x - s2) - μ • (s3 - s2) by abel,
      show x - (s2 + ν • (s3 - s2)) = (x - s2) - ν • (s3 - s2) by abel]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem rcone_coeff {u0 u1 s1 z x : V3} {t1 t2 t5 h : ℝ}
    (hs1 : s1 = midpoint ℝ u0 u1) (hh : h = ‖s1 - u0‖) (hhpos : 0 < h) (hhlt : h ^ 2 < 2)
    (horth : (z - s1) ⬝ᵥ (u1 - u0) = 0) (hsum : t1 + t2 + t5 = 1) (_ht5 : 0 ≤ t5)
    (hx : x = t1 • u0 + t2 • u1 + t5 • z)
    (hcone : (x - u0) ⬝ᵥ (u1 - u0) ≥ ‖x - u0‖ * ‖u1 - u0‖ * (h / Real.sqrt 2))
    (hw : 2 - h ^ 2 ≤ ‖z - s1‖ ^ 2) : 0 ≤ t2 := by
  have hmid : s1 = (1 / 2 : ℝ) • (u0 + u1) := by rw [hs1, midpoint_eq_smul_add]; norm_num
  have hen : ‖u1 - u0‖ = 2 * h := by
    rw [show u1 - u0 = (2 : ℝ) • (s1 - u0) by rw [hmid]; module, norm_smul, hh, Real.norm_ofNat]
  set B : ℝ := 2 * t2 + t5
  have hxde : x - u0 = (B / 2) • (u1 - u0) + t5 • (z - s1) := by
    rw [hx, show t1 = 1 - t2 - t5 by linarith, hmid]; simp only [B]; module
  have hdot : (x - u0) ⬝ᵥ (u1 - u0) = (B / 2) * ‖u1 - u0‖ ^ 2 := by
    rw [hxde]; simp only [WithLp.ofLp_add, WithLp.ofLp_smul]
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, horth]
    simp only [smul_eq_mul, mul_zero, add_zero, p14_norm_sq_dot, WithLp.ofLp_sub]
  rw [hdot, hen] at hcone
  have hsqrt2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hB0 : 0 ≤ B := by
    have hnn : 0 ≤ ‖x - u0‖ * (2 * h) * (h / Real.sqrt 2) := by positivity
    nlinarith only [hcone, hnn, sq_pos_of_pos hhpos]
  have hxub : ‖x - u0‖ ≤ Real.sqrt 2 * B := by
    have hmul : ‖x - u0‖ * (2 * h ^ 2) ≤ (Real.sqrt 2 * B) * (2 * h ^ 2) := by
      have hm := mul_le_mul_of_nonneg_right hcone hsqrt2pos.le
      have heq : ‖x - u0‖ * (2 * h) * (h / Real.sqrt 2) * Real.sqrt 2 = ‖x - u0‖ * (2 * h ^ 2) := by
        field_simp
      linarith only [hm, heq]
    exact le_of_mul_le_mul_right hmul (by positivity)
  have hzero : inner ℝ ((B / 2) • (u1 - u0)) (t5 • (z - s1)) = 0 := by
    rw [inner_eq_dot]; simp only [WithLp.ofLp_smul, WithLp.ofLp_sub]
    rw [smul_dotProduct, dotProduct_smul, dotProduct_comm]
    simp only [WithLp.ofLp_sub] at horth; rw [horth]; simp
  have hnsq : ‖x - u0‖ ^ 2 = B ^ 2 * h ^ 2 + t5 ^ 2 * ‖z - s1‖ ^ 2 := by
    rw [hxde, norm_add_sq_real, hzero, norm_smul, norm_smul, hen,
        mul_pow, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; ring
  have hupper : ‖x - u0‖ ^ 2 ≤ 2 * B ^ 2 := by
    have hms := mul_self_le_mul_self (norm_nonneg _) hxub
    nlinarith only [hms, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hkey : t5 ^ 2 * (2 - h ^ 2) ≤ B ^ 2 * (2 - h ^ 2) := by
    linarith only [hnsq, hupper, mul_le_mul_of_nonneg_left hw (sq_nonneg t5)]
  have hsq : t5 ^ 2 ≤ B ^ 2 := le_of_mul_le_mul_right hkey (by linarith only [hhlt])
  have ht5B : t5 ≤ B := (sq_le_sq₀ _ht5 hB0).mp hsq
  linarith only [ht5B]

private theorem orth_of_voronoi {V : Set V3} {u0 u1 z s1 : V3}
    (hs1 : s1 = midpoint ℝ u0 u1) (hb1 : barV V 1 [u0, u1]) (hp : Packing V)
    (hz : z ∈ voronoiList V [u0, u1]) : (z - s1) ⬝ᵥ (u1 - u0) = 0 := by
  have hcc := MHFTTZN4 V [u0, u1] 1 z u0 hp hb1 (subset_affineSpan ℝ _ hz)
    (subset_affineSpan ℝ _ (by simp))
  have hsetpair : ([u0, u1].toFinset : Set V3) = ({u0, u1} : Set V3) := by ext; simp
  rw [hsetpair, CIRCUMCENTER_2, ← hs1] at hcc
  have hmid : (u0 - s1 : V3) = (1 / 2 : ℝ) • (u0 - u1) := by
    rw [hs1, midpoint_eq_smul_add]
    norm_num
    module
  have hmidc : (u0 : Fin 3 → ℝ) - s1.ofLp = (1 / 2 : ℝ) • ((u0 : Fin 3 → ℝ) - u1.ofLp) := by
    simpa only [WithLp.ofLp_sub, WithLp.ofLp_smul] using congrArg (fun v : V3 => (v : Fin 3 → ℝ))
      hmid
  rw [hmidc, dotProduct_smul] at hcc
  have h3 : (z - s1).ofLp ⬝ᵥ ((u0 : Fin 3 → ℝ) - u1.ofLp) = 0 :=
    (smul_eq_zero.mp hcc).resolve_left (by norm_num)
  rw [show (u1 : Fin 3 → ℝ) - u0.ofLp = -((u0 : Fin 3 → ℝ) - u1.ofLp) by abel, dotProduct_neg, h3,
    neg_zero]

theorem mcell2_subset_rogers_pair {V : Set V3}
    {u0 u1 u2 u3 s1 s2 s3 m : V3}
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 [u0, u1, u2, u3])
    (hcond : hl (truncateSimplex 1 [u0, u1, u2, u3]) < Real.sqrt 2 ∧
      Real.sqrt 2 ≤ hl [u0, u1, u2, u3])
    (hs1eq : s1 = omegaListN V [u0, u1, u2, u3] 1)
    (hs2eq : s2 = omegaListN V [u0, u1, u2, u3] 2)
    (hs3eq : s3 = omegaListN V [u0, u1, u2, u3] 3)
    (hmeq : m = mxi V [u0, u1, u2, u3]) :
    mcell2 V [u0, u1, u2, u3] ⊆
      rogers V [u0, u1, u2, u3] ∪ rogers V [u1, u0, u2, u3] := by
  intro x hx
  have htr1 : truncateSimplex 1 [u0, u1, u2, u3] = [u0, u1] := (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2
    u3).2.2
  have htr2 : truncateSimplex 2 [u0, u1, u2, u3] = [u0, u1, u2] := (TRUNCATE_SIMPLEX_EXPLICIT_2 u0
    u1 u2 u3).2
  have hhl : hl [u0, u1] < Real.sqrt 2 := htr1 ▸ hcond.1
  have hsq : Real.sqrt 2 ≤ hl [u0, u1, u2, u3] := hcond.2
  obtain ⟨hu0V, hu1V, _, _⟩ := p14_mem_V_of_barV hb
  have hb1 : barV V 1 [u0, u1] := htr1 ▸ TRUNCATE_SIMPLEX_BARV V 1 3 [u0, u1, u2, u3] hb (by omega)
  have hb2 : barV V 2 [u0, u1, u2] := htr2 ▸ TRUNCATE_SIMPLEX_BARV V 2 3 [u0, u1, u2, u3] hb (by
    omega)
  have hhpos : 0 < hl [u0, u1] := htr1 ▸ BARV_IMP_HL_1_POS_LT V [u0, u1, u2, u3] hs hp hb
  have hhlt : (hl [u0, u1]) ^ 2 < 2 := by
    nlinarith only [hhl, hhpos, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_pos.2 (by
      norm_num : (0 : ℝ) < 2)]
  have hs1m : s1 = midpoint ℝ u0 u1 := by
    rw [hs1eq, OMEGA_LIST_1_EXPLICIT_NEW u0 u1 u2 u3 V [u0, u1, u2, u3] hs hp hb rfl hhl,
      CIRCUMCENTER_2]
  have hh : hl [u0, u1] = ‖s1 - u0‖ := by
    have hd := HL_EQ_DIST0 V 1 [u0, u1] hp hb1
    rw [show ([u0, u1].toFinset : Set V3) = ({u0, u1} : Set V3) by ext; simp, CIRCUMCENTER_2, ←
      hs1m] at hd
    simpa [hdV, dist_eq_norm] using hd
  have hd2 : dist u0 u1 = 2 * hl [u0, u1] := by
    have h := dist_midpoint_left (𝕜 := ℝ) u0 u1
    rw [← hs1m, Real.norm_ofNat, dist_eq_norm, ← hh] at h; norm_num at h; linarith
  have hs2K : s2 ∈ voronoiList V [u0, u1, u2] :=
    hs2eq ▸ htr2 ▸ OMEGA_LIST_N_IN_VORONOI_LIST_GEN V [u0, u1, u2, u3] 3 2 2 hp hs hb le_rfl (by
      norm_num)
  have hs3K : s3 ∈ voronoiList V [u0, u1, u2] :=
    hs3eq ▸ htr2 ▸ OMEGA_LIST_N_IN_VORONOI_LIST_GEN V [u0, u1, u2, u3] 3 2 3 hp hs hb (by norm_num)
      (by norm_num)
  have hs2K1 : s2 ∈ voronoiList V [u0, u1] :=
    hs2eq ▸ htr1 ▸ OMEGA_LIST_N_IN_VORONOI_LIST_GEN V [u0, u1, u2, u3] 3 1 2 hp hs hb (by norm_num)
      (by norm_num)
  have hs3K1 : s3 ∈ voronoiList V [u0, u1] :=
    hs3eq ▸ htr1 ▸ OMEGA_LIST_N_IN_VORONOI_LIST_GEN V [u0, u1, u2, u3] 3 1 3 hp hs hb (by norm_num)
      (by norm_num)
  have hmsegS23 : m ∈ segment ℝ s2 s3 := by
    by_cases h2 : hl (truncateSimplex 2 [u0, u1, u2, u3]) < Real.sqrt 2
    · obtain ⟨s, hseg, _, hms⟩ := MXI_EXPLICIT V [u0, u1, u2, u3] u0 u1 u2 u3 hs hp hb rfl h2 hsq
      rw [hmeq, ← hms]; simpa only [← hs2eq, ← hs3eq] using hseg
    · rw [hmeq, mxi, ite_eq_left (not_lt.mp h2), ← hs2eq]; exact left_mem_segment ℝ s2 s3
  have hmK1 : m ∈ voronoiList V [u0, u1] := (CONVEX_VORONOI_LIST V [u0, u1]).segment_subset hs2K1
    hs3K1 hmsegS23
  have heqdist : ∀ w ∈ voronoiList V [u0, u1], dist w u1 = dist w u0 := fun w hw =>
    (dist_eq_of_voronoiList hw (by simp) (by simp) hu0V hu1V).symm
  have hw_m : 2 - (hl [u0, u1]) ^ 2 ≤ ‖m - s1‖ ^ 2 := by
    by_cases h2 : hl (truncateSimplex 2 [u0, u1, u2, u3]) < Real.sqrt 2
    · obtain ⟨s, _, hdist, hms⟩ := MXI_EXPLICIT V [u0, u1, u2, u3] u0 u1 u2 u3 hs hp hb rfl h2 hsq
      have hmd : dist m u0 = Real.sqrt 2 := by rw [hmeq, ← hms, dist_comm]; exact hdist
      exact median_ge hs1m hmd.ge ((heqdist m hmK1).trans hmd).ge hd2
    · have hge : Real.sqrt 2 ≤ hl (truncateSimplex 2 [u0, u1, u2, u3]) := not_lt.mp h2
      have hm : m = s2 := by rw [hmeq, mxi, ite_eq_left hge, ← hs2eq]
      have hw1 := WAUFCHE1 V [u0, u1, u2] 2 hp hb2
      rw [← OMEGA_LIST_TRUNCATE_2 V u0 u1 u2 u3, ← hs2eq] at hw1
      have hdu0 : Real.sqrt 2 ≤ dist s2 u0 := (htr2 ▸ hge).trans hw1
      exact hm ▸ median_ge hs1m hdu0 (heqdist s2 hs2K1 ▸ hdu0) hd2
  have hs2cp : s2 = closestPoint (voronoiList V [u0, u1, u2]) s1 := by
    rw [hs2eq, hs1eq]; change closestPoint (voronoiList V (truncateSimplex 2 _)) _ = _; rw [htr2]
  have hvar : (s1 - s2) ⬝ᵥ (s3 - s2) ≤ 0 :=
    hs2cp ▸ closestPoint_inner_le (CONVEX_VORONOI_LIST V _) ⟨s2, hs2K⟩ (CLOSED_VORONOI_LIST V _) s3
      hs3K
  rw [mcell2, ite_eq_left hcond] at hx
  obtain ⟨⟨hxr0, hxr1⟩, hxaff⟩ := hx
  have hne_u : ∀ w ∈ voronoiList V [u0, u1], w ≠ u0 ∧ w ≠ u1 := fun w hw => by
    have h := heqdist w hw
    exact ⟨fun e => by rw [e, dist_self] at h; linarith,
           fun e => by rw [e, dist_self, dist_comm] at h; linarith⟩
  have hdis : Disjoint ({u0, u1} : Set V3) ({m, s3} : Set V3) := Set.disjoint_left.2 fun a ha hb' =>
    by
    rcases ha with rfl | rfl <;> rcases hb' with h | h
    · exact (hne_u m hmK1).1 h.symm
    · exact (hne_u s3 hs3K1).1 h.symm
    · exact (hne_u m hmK1).2 h.symm
    · exact (hne_u s3 hs3K1).2 h.symm
  have hxaff' : x ∈ affGe ({u0, u1} : Set V3) ({m, s3} : Set V3) := by
    simpa [hdV, ← hmeq, ← hs3eq] using hxaff
  rw [AFF_GE_2_2 u0 u1 m s3 hdis] at hxaff'
  obtain ⟨t1, t2, t3, t4, ht3, ht4, hsum, hxrep⟩ := hxaff'
  have hsum5 : t1 + t2 + (t3 + t4) = 1 := by linarith
  have ht5nn : 0 ≤ t3 + t4 := add_nonneg ht3 ht4
  obtain ⟨z, hxrep_z, hzsegS23, hw_z⟩ : ∃ z : V3,
      x = t1 • u0 + t2 • u1 + (t3 + t4) • z ∧ z ∈ segment ℝ s2 s3 ∧ 2 - (hl [u0, u1]) ^ 2 ≤ ‖z - s1‖
        ^ 2 := by
    by_cases ht5z : t3 + t4 = 0
    · refine ⟨m, ?_, hmsegS23, hw_m⟩
      rw [hxrep, show t3 = 0 by linarith, show t4 = 0 by linarith]; simp
    · have ht5pos : 0 < t3 + t4 := lt_of_le_of_ne ht5nn (Ne.symm ht5z)
      set a := t3 / (t3 + t4); set b := t4 / (t3 + t4)
      have ha : 0 ≤ a := div_nonneg ht3 ht5pos.le
      have hb' : 0 ≤ b := div_nonneg ht4 ht5pos.le
      have hab : a + b = 1 := by simp only [a, b]; field_simp
      obtain ⟨c, d, hc, hd, hcd, hmexp⟩ := hmsegS23
      set z := a • m + b • s3
      have hmv : m = s2 + d • (s3 - s2) := by rw [← hmexp, show c = 1 - d by linarith]; module
      have hzv : z = s2 + (a * d + b) • (s3 - s2) := by
        simp only [z]; rw [hmv, show a = 1 - b by linarith]; module
      have hzseg : z ∈ segment ℝ s2 s3 := ⟨a * c, a * d + b, mul_nonneg ha hc,
        add_nonneg (mul_nonneg ha hd) hb', by linear_combination a * hcd + hab, by
          simp only [z]; rw [← hmexp]; module⟩
      have hmono := norm_mono_segment hvar hd (by nlinarith only [hab, hb', hc, hcd] : d ≤ a * d +
        b)
      rw [← hmv, ← hzv, norm_sub_rev s1 m, norm_sub_rev s1 z] at hmono
      have hwz : 2 - (hl [u0, u1]) ^ 2 ≤ ‖z - s1‖ ^ 2 :=
        hw_m.trans (pow_le_pow_left₀ (norm_nonneg (m - s1)) hmono 2)
      refine ⟨z, ?_, hzseg, hwz⟩
      rw [hxrep]; simp only [z, a, b, smul_add, smul_smul]; field_simp; module
  have horth_z : (z - s1) ⬝ᵥ (u1 - u0) = 0 :=
    orth_of_voronoi hs1m hb1 hp ((CONVEX_VORONOI_LIST V [u0, u1]).segment_subset hs2K1 hs3K1
      hzsegS23)
  have hcone0 : (x - u0) ⬝ᵥ (u1 - u0) ≥ ‖x - u0‖ * ‖u1 - u0‖ * (hl [u0, u1] / Real.sqrt 2) := by
    simpa [rconeGe, hdV, htr1, dist_eq_norm] using hxr0
  have hcone1 : (x - u1) ⬝ᵥ (u0 - u1) ≥ ‖x - u1‖ * ‖u0 - u1‖ * (hl [u0, u1] / Real.sqrt 2) := by
    simpa [rconeGe, hdV, htr1, dist_eq_norm] using hxr1
  have ht2 : 0 ≤ t2 := rcone_coeff hs1m hh hhpos hhlt horth_z hsum5 ht5nn hxrep_z hcone0 hw_z
  have horth_z1 : (z - s1) ⬝ᵥ (u0 - u1) = 0 := by
    rw [show (u0 : Fin 3 → ℝ) - u1.ofLp = -((u1 : Fin 3 → ℝ) - u0.ofLp) by abel, dotProduct_neg,
      horth_z, neg_zero]
  have hh1 : hl [u0, u1] = ‖s1 - u1‖ := by
    rw [hh, show s1 - u1 = -(s1 - u0) by rw [hs1m, midpoint_eq_smul_add]; norm_num; module,
      norm_neg]
  have ht1 : 0 ≤ t1 := rcone_coeff (t1 := t2) (t2 := t1) (hs1m.trans (midpoint_comm _ _)) hh1 hhpos
    hhlt horth_z1
    (by linarith) ht5nn (by rw [hxrep_z]; module) hcone1 hw_z
  have hrog : rogers V [u0, u1, u2, u3] = convexHull ℝ ({u0, s1, s2, s3} : Set V3) := by
    rw [ROGERS_EXPLICIT V [u0, u1, u2, u3] hs hp hb]; simp [hdV, hs1eq, hs2eq, hs3eq]
  obtain ⟨hbswap, hsw1, hsw2, hsw3, -⟩ := p14_swap_pack hs hp hb hhl hsq
  have hrogswap : rogers V [u1, u0, u2, u3] = convexHull ℝ ({u1, s1, s2, s3} : Set V3) := by
    rw [ROGERS_EXPLICIT V [u1, u0, u2, u3] hs hp hbswap]; simp [hdV, hsw1, hsw2, hsw3, hs1eq, hs2eq,
      hs3eq]
  have hzconv : z ∈ convexHull ℝ ({s2, s3} : Set V3) := segment_subset_convexHull (by simp) (by
    simp) hzsegS23
  have hcvx : ∀ (u : V3) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b + (t3 + t4) = 1 →
      x = a • u + b • s1 + (t3 + t4) • z → x ∈ convexHull ℝ ({u, s1, s2, s3} : Set V3) :=
    fun u a b ha hb' hab hxeq => by
      rw [hxeq]
      simpa [Fin.sum_univ_three] using (convex_convexHull (𝕜 := ℝ) ({u, s1, s2, s3} : Set
        V3)).sum_mem
        (t := Finset.univ) (w := fun i : Fin 3 => ![a, b, t3 + t4] i) (z := fun i : Fin 3 => ![u,
          s1, z] i)
        (fun i _ => by fin_cases i <;> simpa) (by simp [Fin.sum_univ_three]; linarith)
        (fun i _ => by
          fin_cases i
          · exact subset_convexHull ℝ _ (by simp)
          · exact subset_convexHull ℝ _ (by simp)
          · exact convexHull_mono (fun _ hy => by simp at hy ⊢; tauto) hzconv)
  rcases le_total t2 t1 with hle | hle
  · left; rw [hrog]
    exact hcvx u0 (t1 - t2) (2 * t2) (by linarith) (by linarith) (by linarith)
      (by rw [hxrep_z, hs1m, midpoint_eq_smul_add]; norm_num; module)
  · right; rw [hrogswap]
    exact hcvx u1 (t2 - t1) (2 * t1) (by linarith) (by linarith) (by linarith)
      (by rw [hxrep_z, hs1m, midpoint_eq_smul_add]; norm_num; module)

theorem QZKSYKG1 {V : Set V3} {ul vl : List V3} {k : ℕ} {p : Equiv.Perm ℕ}
    (hsat : saturated V) (hpack : Packing V) (hbar : barV V 3 ul)
    (hk : k ∈ ({0, 1, 2, 3, 4} : Set ℕ)) (hne : mcell k V ul ≠ ∅)
    (hperm : permutes p (Set.Icc 0 (k - 1)))
    (hfix : ∀ j : ℕ, k ≤ j → p j = j) (hvl : vl = leftActionList p ul) :
    barV V 3 vl := by
  subst hvl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · have : p = Equiv.refl ℕ := Equiv.ext fun j => hfix j (Nat.zero_le j)
    subst this; rwa [p14_leftActionList_refl]
  · have h0 : p 0 = 0 := by simpa [Set.mem_Icc] using (hperm 0).mp ⟨Nat.zero_le _, le_rfl⟩
    have : p = Equiv.refl ℕ := p14_eqRefl_of_fix h0 fun j hj => hfix j (by omega)
    subst this; rwa [p14_leftActionList_refl]
  · rw [(MCELL_EXPLICIT 2 V ul).2.2.1, mcell2] at hne
    have hcond : hl (truncateSimplex 1 ul) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl ul := by
      by_contra hc; rw [ite_eq_right hc] at hne; exact hne rfl
    have hperm' : permutes p ({0, 1} : Set ℕ) := fun x => by
      have := hperm x; simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff] at this ⊢;
        omega
    exact (LEFT_ACTION_LIST_1_PROPERTIES_ALT V ul (leftActionList p ul) p hpack hsat
      hbar hperm' hfix hcond.1 hcond.2 rfl).1
  · rw [(MCELL_EXPLICIT 3 V ul).2.2.2.1, mcell3] at hne
    have hcond : hl (truncateSimplex 2 ul) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl ul := by
      by_contra hc; rw [ite_eq_right hc] at hne; exact hne rfl
    exact (LEFT_ACTION_LIST_PROPERTIES hpack hsat hbar hcond.1 hcond.2 (by simpa using hperm) hfix
      rfl).1
  · rw [(MCELL_EXPLICIT 4 V ul).2.2.2.2 (by norm_num), mcell4] at hne
    have hhl : hl ul < Real.sqrt 2 := by by_contra hc; rw [ite_eq_right hc] at hne; exact hne rfl
    exact YIFVQDV_1 V ul 3 p hpack hbar hhl (by simpa using hperm)

end Kepler.Text
end
