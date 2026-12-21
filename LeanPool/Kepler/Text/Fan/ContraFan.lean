/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: FourPoints, ContraFan
module

public import LeanPool.Kepler.Nli.Kernels.TextBridges.IneqClosureDefs
public import LeanPool.Kepler.Text.Fan.ContraFanCore
public import LeanPool.Kepler.Text.Fan.Fan

/-!
# Kepler.Text.Fan.ContraFan.FourPoints

Four-point rotation chains, `etaY` box bound, circumcenter identity, and the
terminal contradiction proving `cf4_LEMMA_4_POINTS_FINAL`.

HOL provenance: `tame/CKQOWSA_4.hl:2870-4096`, `tame/Inequalities.hl:356-372`.
-/

@[expose] public section

/-! ### Section: `FourPoints` -/
section
open Kepler.Geom Kepler.Text Kepler.Text.ContraFan Set Metric

namespace Kepler.Text.ContraFanDeep

/-! ## Helpers & Rotation Chain I -/

private theorem cf4_ballAnnulus_mk {z : V3} (h1 : ‖z‖ ≤ 2 * h0) (h2 : 2 ≤ ‖z‖) :
    z ∈ ballAnnulus := by
  simp only [ballAnnulus, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right]
  exact ⟨h1, not_lt.2 h2⟩

private theorem cf4_dot_of_dist2 {v w : V3} (hv : ‖v‖ = 2) (hd : dist v w = 2) :
    inner ℝ v w = ‖w‖ ^ 2 / 2 := by
  have h2 : dist v w ^ 2 = ‖v - w‖ ^ 2 := by rw [dist_eq_norm]
  rw [hd, norm_sub_sq_real, hv] at h2; linarith

private theorem cf4_same_sign_no_cross {a b v2 v4 n : V3}
    (hv20 : v2 ≠ 0) (hv40 : v4 ≠ 0) (hv24 : v2 ≠ v4)
    (h2n : inner ℝ v2 n = 0) (h4n : inner ℝ v4 n = 0)
    (hcross : (segment ℝ a b ∩ affGe {0} ({v2, v4} : Set V3)).Nonempty)
    (hsame : (inner ℝ a n < 0 ∧ inner ℝ b n < 0) ∨ (0 < inner ℝ a n ∧ 0 < inner ℝ b n)) :
    False := by
  obtain ⟨x, ⟨u, u', hu, hu', huu, hxueq⟩, hxcone⟩ := hcross
  obtain ⟨t1, t2, -, -, hxceq⟩ := (affGe_0_2_char hv20 hv40 hv24 x).1 hxcone
  have kcone : inner ℝ x n = 0 := by
    rw [hxceq, inner_add_left, real_inner_smul_left, real_inner_smul_left, h2n, h4n]; ring
  have kseg : inner ℝ x n = u * inner ℝ a n + u' * inner ℝ b n := by
    rw [← hxueq, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rcases hsame with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> (rcases hu.eq_or_lt with rfl | hup <;> nlinarith)

private theorem cf4_l3pf_elim {p v2 v3 v4 : V3}
    (hbp : p ∈ ballAnnulus) (hb2 : v2 ∈ ballAnnulus) (hb3 : v3 ∈ ballAnnulus)
    (hb4 : v4 ∈ ballAnnulus) (hd24l : dist v2 v4 ≤ 2 * h0) (hdp3 : dist p v3 ≤ 2 * h0)
    (hdp2 : 2 ≤ dist p v2) (hdp4 : 2 ≤ dist p v4) (hd23 : 2 ≤ dist v2 v3) (hd34 : 2 ≤ dist v3 v4)
    (hdisj : p ∈ affGe {0} ({v2, v4} : Set V3) ∨ v2 ∈ affGe {0} ({p, v3} : Set V3) ∨
      v4 ∈ affGe {0} ({p, v3} : Set V3)) : False := by
  rcases hdisj with hd1 | hd2 | hd3
  · exact LEMMA_3_POINTS_FINAL hd1 hb2 hb4 hbp hd24l (by rwa [dist_comm]) (by rwa [dist_comm])
  · exact LEMMA_3_POINTS_FINAL hd2 hbp hb3 hb2 hdp3 hdp2 (by rwa [dist_comm])
  · exact LEMMA_3_POINTS_FINAL hd3 hbp hb3 hb4 hdp3 hdp4 hd34

private theorem cf4_separation_plane_4_points {v1 v2 v3 v4 : V3}
    (hb1 : v1 ∈ ballAnnulus) (hb2 : v2 ∈ ballAnnulus) (hb3 : v3 ∈ ballAnnulus)
    (hb4 : v4 ∈ ballAnnulus)
    (hd13l : dist v1 v3 ≤ 2 * h0) (hd24l : dist v2 v4 ≤ 2 * h0)
    (hd24 : 2 ≤ dist v2 v4) (hd12 : 2 ≤ dist v1 v2) (hd14 : 2 ≤ dist v1 v4)
    (hd23 : 2 ≤ dist v2 v3) (hd34 : 2 ≤ dist v3 v4)
    (hcross : (segment ℝ v1 v3 ∩ affGe {0} ({v2, v4} : Set V3)).Nonempty) :
    ∃ n : V3, n ≠ 0 ∧ inner ℝ v2 n = 0 ∧ inner ℝ v4 n = 0 ∧
      inner ℝ v1 n < 0 ∧ 0 < inner ℝ v3 n := by
  have hcol : ¬ Collinear ℝ (insert (0 : V3) ({v2, v4} : Set V3)) :=
    estd_non_collinear_lemma hb2 hb4 hd24 hd24l
  obtain ⟨hv20, hv40, hv24ne⟩ := cf4_not_collinear_smul hcol
  have hv24 : v2 ≠ v4 := fun he => hv24ne 1 (by rw [he, one_smul])
  have hnb : (0 : V3) ∉ segment ℝ v1 v3 := cf4_not_between_estd hb1 hb3 hd13l
  obtain ⟨n, hn0, h2n, h4n, h1n0⟩ :
      ∃ n : V3, n ≠ 0 ∧ inner ℝ v2 n = 0 ∧ inner ℝ v4 n = 0 ∧ inner ℝ v1 n ≤ 0 := by
    rcases le_or_gt (inner ℝ v1 (cf4Cross v2 v4)) 0 with hle | hgt
    · exact ⟨cf4Cross v2 v4, cf4Cross_ne_zero hcol, cf4Cross_dot_left v2 v4,
        cf4Cross_dot_right v2 v4, hle⟩
    · exact ⟨-cf4Cross v2 v4, neg_ne_zero.2 (cf4Cross_ne_zero hcol),
        by simp [cf4Cross_dot_left], by simp [cf4Cross_dot_right],
        by rw [inner_neg_right]; linarith⟩
  have hv1nc : v1 ∉ affGe {0} ({v2, v4} : Set V3) := fun hm =>
    LEMMA_3_POINTS_FINAL hm hb2 hb4 hb1 hd24l (by rwa [dist_comm]) (by rwa [dist_comm])
  have hv3nc : v3 ∉ affGe {0} ({v2, v4} : Set V3) := fun hm =>
    LEMMA_3_POINTS_FINAL hm hb2 hb4 hb3 hd24l hd23 (by rwa [dist_comm])
  rcases eq_or_ne (inner ℝ v1 n) 0 with hz | hv1nne
  · exfalso
    have hindep := cf4_linearIndependent_pair hcol
    have hv1s := cf4_mem_affSpan3_of_inner_eq hindep hn0 h2n h4n hz
    rcases eq_or_ne (inner ℝ v3 n) 0 with hz3 | hne3
    · exact cf4_l3pf_elim hb1 hb2 hb3 hb4 hd24l hd13l hd12 hd14 hd23 hd34
        (cf4_segment_intersects_aff_ge hcol hnb hv1s
          (cf4_mem_affSpan3_of_inner_eq hindep hn0 h2n h4n hz3) hcross)
    · exact hv1nc (cf4_segment_inter_aff_ge_ends hv20 hv40 hv24 h2n h4n hz hne3 hcross)
  have hv1nlt : inner ℝ v1 n < 0 := lt_of_le_of_ne h1n0 hv1nne
  refine ⟨n, hn0, h2n, h4n, hv1nlt, ?_⟩
  rcases lt_trichotomy (inner ℝ v3 n) 0 with h3l | h3e | h3g
  · exact (cf4_same_sign_no_cross hv20 hv40 hv24 h2n h4n hcross (Or.inl ⟨hv1nlt, h3l⟩)).elim
  · exact (hv3nc (cf4_segment_inter_aff_ge_ends hv20 hv40 hv24 h2n h4n h3e hv1nne
      (by rwa [segment_symm]))).elim
  · exact h3g

private theorem cf4_rotation_1 {v1 v2 v3 v4 : V3}
    (hb1 : v1 ∈ ballAnnulus) (hb2 : v2 ∈ ballAnnulus) (hb3 : v3 ∈ ballAnnulus)
    (hb4 : v4 ∈ ballAnnulus)
    (hd13l : dist v1 v3 ≤ 2 * h0) (hd24l : dist v2 v4 ≤ 2 * h0)
    (hd12 : 2 ≤ dist v1 v2) (hd14 : 2 ≤ dist v1 v4)
    (hd23 : 2 ≤ dist v2 v3) (hd34 : 2 ≤ dist v3 v4) (hd24 : 2 ≤ dist v2 v4)
    (hcross : (segment ℝ v1 v3 ∩ affGe {0} ({v2, v4} : Set V3)).Nonempty) :
    ∃ v1' : V3, v1' ∈ ballAnnulus ∧ ‖v1'‖ = ‖v1‖ ∧ dist v1' v3 ≤ 2 * h0 ∧
      dist v1' v2 = dist v1 v2 ∧ dist v1' v4 = 2 ∧
      (segment ℝ v1' v3 ∩ affGe {0} ({v2, v4} : Set V3)).Nonempty := by
  have hcol := estd_non_collinear_lemma hb2 hb4 hd24 hd24l
  obtain ⟨hv20, hv40, hv24ne⟩ := cf4_not_collinear_smul hcol
  have hv24 : v2 ≠ v4 := fun he => hv24ne 1 (by rw [he, one_smul])
  obtain ⟨n, -, h2n, h4n, h1n, h3n⟩ :=
    cf4_separation_plane_4_points hb1 hb2 hb3 hb4 hd13l hd24l hd24 hd12 hd14 hd23 hd34 hcross
  have hne_proj : ∀ {y : V3}, inner ℝ y n ≠ 0 → y - (inner ℝ y v2 / ‖v2‖ ^ 2) • v2 ≠ 0 := by
    intro y hyn hz
    have h0 : inner ℝ (y - (inner ℝ y v2 / ‖v2‖ ^ 2) • v2) n = 0 := by rw [hz, inner_zero_left]
    rw [inner_sub_left, real_inner_smul_left, h2n, mul_zero, sub_zero] at h0; exact hyn h0
  obtain ⟨f, a, b, hap, hfcont, hf0, hf1, hfdist, hfdec⟩ :=
    cf4_rotation_about_axis hv20 (hne_proj h1n.ne) (hne_proj h3n.ne')
  have hnormft : ∀ t, ‖f t‖ = ‖v1‖ := fun t => by
    simpa [dist_zero_right] using hfdist t 0
  have hdist2 : ∀ t, dist (f t) v2 = dist v1 v2 := fun t => by
    simpa [one_smul] using hfdist t 1
  have hba : ∀ t, f t ∈ ballAnnulus := fun t =>
    cf4_ballAnnulus_mk (by rw [hnormft]; exact (inBallAnnulus hb1).2)
      (by rw [hnormft]; exact (inBallAnnulus hb1).1)
  have hfub : ∀ t ∈ Icc 0 1, dist (f t) v3 ≤ 2 * h0 := fun t ht => (hfdec t ht).trans hd13l
  rcases cf4_continuous_lemma_aff_ge f 1 zero_le_one hfcont.continuousOn (by rwa [hf0])
      (fun t ht => cf4_not_between_estd (hba t) hb3 (hfub t ht)) hcol with
    hall | ⟨x, hx0, hx1, hallx, hdisj⟩
  · have kf1 : 0 < inner ℝ (f 1) n := by
      rw [hf1, inner_add_left, real_inner_smul_left, real_inner_smul_left, h2n, mul_zero, add_zero]
      exact mul_pos hap h3n
    exact (cf4_same_sign_no_cross hv20 hv40 hv24 h2n h4n (hall 1 ⟨zero_le_one, le_rfl⟩)
      (Or.inr ⟨kf1, h3n⟩)).elim
  · have hfx2 : dist (f x) v4 < 2 := by
      by_contra hge
      exact cf4_l3pf_elim (hba x) hb2 hb3 hb4 hd24l (hfub x ⟨hx0, hx1⟩)
        (by rw [hdist2]; exact hd12) (not_lt.1 hge) hd23 hd34 hdisj
    obtain ⟨s, hs0, hsx, hsd, -⟩ :=
      cf4_ivt_first_dec (fun t => dist (f t) v4) 2 x hx0 (hfcont.dist continuous_const).continuousOn
        (show 2 ≤ dist (f 0) v4 by rwa [hf0]) hfx2.le
    exact ⟨f s, hba s, hnormft s, hfub s ⟨hs0, hsx.trans hx1⟩, hdist2 s, hsd, hallx s ⟨hs0, hsx⟩⟩

private theorem cf4_rotation_1_full {v1 v2 v3 v4 : V3}
    (hb1 : v1 ∈ ballAnnulus) (hb2 : v2 ∈ ballAnnulus) (hb3 : v3 ∈ ballAnnulus)
    (hb4 : v4 ∈ ballAnnulus)
    (hd13l : dist v1 v3 ≤ 2 * h0) (hd24l : dist v2 v4 ≤ 2 * h0)
    (hd12 : 2 ≤ dist v1 v2) (hd14 : 2 ≤ dist v1 v4)
    (hd23 : 2 ≤ dist v2 v3) (hd34 : 2 ≤ dist v3 v4) (hd24 : 2 ≤ dist v2 v4)
    (hcross : (segment ℝ v1 v3 ∩ affGe {0} ({v2, v4} : Set V3)).Nonempty) :
    ∃ v1' v3' : V3, v1' ∈ ballAnnulus ∧ v3' ∈ ballAnnulus ∧
      ‖v1'‖ = ‖v1‖ ∧ ‖v3'‖ = ‖v3‖ ∧ dist v1' v3' ≤ 2 * h0 ∧
      dist v1' v2 = 2 ∧ dist v1' v4 = 2 ∧ dist v2 v3' = 2 ∧ dist v3' v4 = 2 ∧
      (segment ℝ v1' v3' ∩ affGe {0} ({v2, v4} : Set V3)).Nonempty := by
  obtain ⟨w1, hw1b, hw1n, hw1d13, hw1d2, hw1d4, hw1cr⟩ :=
    cf4_rotation_1 hb1 hb2 hb3 hb4 hd13l hd24l hd12 hd14 hd23 hd34 hd24 hcross
  obtain ⟨w2, hw2b, hw2n, hw2d13, hw2d4, hw2d2, hw2cr⟩ :=
    cf4_rotation_1 hw1b hb4 hb3 hb2 hw1d13 (by rwa [dist_comm]) (by linarith) (by linarith)
      (by rwa [dist_comm]) (by rwa [dist_comm]) (by rwa [dist_comm]) (by rwa [Set.pair_comm])
  obtain ⟨w3, hw3b, hw3n, hw3d13, hw3d2, hw3d4, hw3cr⟩ :=
    cf4_rotation_1 hb3 hb2 hw2b hb4 (by rwa [dist_comm]) hd24l (by rwa [dist_comm]) hd34
      (by rw [dist_comm]; linarith) (by linarith) hd24 (by rwa [segment_symm, Set.pair_comm])
  obtain ⟨w4, hw4b, hw4n, hw4d13, hw4d4, hw4d2, hw4cr⟩ :=
    cf4_rotation_1 hw3b hb4 hw2b hb2 hw3d13 (by rwa [dist_comm]) (by linarith)
      (by rw [hw3d2, dist_comm]; exact hd23) (by rw [dist_comm]; linarith) (by linarith)
      (by rwa [dist_comm]) (by rwa [Set.pair_comm])
  exact ⟨w2, w4, hw2b, hw4b, hw2n.trans hw1n, hw4n.trans hw3n, by rwa [dist_comm],
    hw2d2, by linarith, by rw [dist_comm]; exact hw4d2, by linarith,
    by rwa [segment_symm, Set.pair_comm]⟩

/-! ## Projection, `segment_inter_conv`, and Rotation Chain II -/

private noncomputable def cf4Proj (d y : V3) : V3 := y - (inner ℝ y d / ‖d‖ ^ 2) • d

private theorem cf4Proj_orth {d y : V3} : inner ℝ (cf4Proj d y) d = 0 := by
  rcases eq_or_ne d 0 with rfl | hne
  · simp [cf4Proj]
  · have : (0:ℝ) < ‖d‖ ^ 2 := pow_pos (norm_pos_iff.2 hne) 2
    rw [cf4Proj, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp; ring

private theorem cf4Proj_self {d : V3} (hd : d ≠ 0) : cf4Proj d d = 0 := by
  have : (0:ℝ) < ‖d‖ ^ 2 := pow_pos (norm_pos_iff.2 hd) 2
  rw [cf4Proj, real_inner_self_eq_norm_sq, div_self this.ne', one_smul, sub_self]

private theorem cf4Proj_add {d y z : V3} : cf4Proj d (y + z) = cf4Proj d y + cf4Proj d z := by
  rw [cf4Proj, cf4Proj, cf4Proj, inner_add_left]; module

private theorem cf4Proj_smul {d y : V3} (c : ℝ) : cf4Proj d (c • y) = c • cf4Proj d y := by
  rw [cf4Proj, cf4Proj, real_inner_smul_left]; module

private theorem cf4Proj_dot_n {d n y : V3} (h : inner ℝ d n = 0) :
    inner ℝ (cf4Proj d y) n = inner ℝ y n := by
  rw [cf4Proj, inner_sub_left, real_inner_smul_left, h, mul_zero, sub_zero]

private theorem cf4_pyth_axis {d y : V3} (a : ℝ) (hyd : inner ℝ y d = 0) :
    ‖y + a • d‖ ^ 2 = ‖y‖ ^ 2 + a ^ 2 * ‖d‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, hyd, mul_zero, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]; ring

private theorem cf4_projection_dist_le {d x v w : V3} (hxd : inner ℝ x d = 0)
    (hle : dist x (cf4Proj d w) ≤ dist (cf4Proj d v) (cf4Proj d w)) :
    dist (x + (inner ℝ v d / ‖d‖ ^ 2) • d) w ≤ dist v w := by
  set lam := inner ℝ v d / ‖d‖ ^ 2
  set mu := inner ℝ w d / ‖d‖ ^ 2
  have hqv : cf4Proj d v + lam • d = v := by simp only [cf4Proj, lam]; module
  have hqw : cf4Proj d w + mu • d = w := by simp only [cf4Proj, mu]; module
  have h1 : x + lam • d - w = (x - cf4Proj d w) + (lam - mu) • d := by
    nth_rw 1 [← hqw]; module
  have h2 : v - w = (cf4Proj d v - cf4Proj d w) + (lam - mu) • d := by
    nth_rw 1 [← hqv, ← hqw]; module
  have ho1 : inner ℝ (x - cf4Proj d w) d = 0 := by rw [inner_sub_left, hxd, cf4Proj_orth, sub_self]
  have ho2 : inner ℝ (cf4Proj d v - cf4Proj d w) d = 0 := by
    rw [inner_sub_left, cf4Proj_orth, cf4Proj_orth, sub_self]
  refine (sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [dist_eq_norm, dist_eq_norm, h1, h2, cf4_pyth_axis _ ho1, cf4_pyth_axis _ ho2]
  have hsq : ‖x - cf4Proj d w‖ ^ 2 ≤ ‖cf4Proj d v - cf4Proj d w‖ ^ 2 := by
    simpa [dist_eq_norm] using pow_le_pow_left₀ dist_nonneg hle 2
  linarith

private theorem cf4_mem_convexHull3 {v2 v4 z : V3} (hv2 : v2 ≠ 0) (hv4 : v4 ≠ 0) (h24 : v2 ≠ v4)
    (hz : z ∈ convexHull ℝ (insert (0 : V3) ({v2, v4} : Set V3))) :
    ∃ t2 t4 : ℝ, 0 ≤ t2 ∧ 0 ≤ t4 ∧ t2 + t4 ≤ 1 ∧ z = t2 • v2 + t4 • v4 := by
  classical
  rw [show (insert (0 : V3) ({v2, v4} : Set V3)) = (({0, v2, v4} : Finset V3) : Set V3) by
    ext; simp, Finset.mem_convexHull'] at hz
  obtain ⟨w, hw0, hw1, hwx⟩ := hz
  rw [fin_sum_three (g := w) hv2.symm hv4.symm h24] at hw1
  rw [fin_sum_three (g := fun y => w y • y) hv2.symm hv4.symm h24, smul_zero, zero_add] at hwx
  exact ⟨w v2, w v4, hw0 v2 (by simp), hw0 v4 (by simp),
    by linarith [hw0 0 (by simp)], hwx.symm⟩

private theorem cf4_collinear_mk_smul {a b : V3} (c : ℝ) (h : b = c • a) :
    Collinear ℝ (insert (0 : V3) ({a, b} : Set V3)) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨0, a, fun z hz => ?_⟩
  rcases hz with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨c, by simp [h]⟩

private theorem cf4_proj_decomp {v1 v2 v3 v4 x : V3} {u u' t2 t4 : ℝ}
    (hd : v4 - v2 ≠ 0) (huu : u + u' = 1) (hxueq : u • v1 + u' • v3 = x)
    (hxeq : x = t2 • v2 + t4 • v4) :
    u • cf4Proj (v4 - v2) (v1 - v2) + u' • cf4Proj (v4 - v2) (v3 - v2) =
      (1 - t2 - t4) • cf4Proj (v4 - v2) (-v2) := by
  have iA : u • (v1 - v2) + u' • (v3 - v2) = t4 • (v4 - v2) + (1 - t2 - t4) • (-v2) := by
    have : u • (v1 - v2) + u' • (v3 - v2) = (u • v1 + u' • v3) - (u + u') • v2 := by module
    rw [this, huu, hxueq, hxeq]; module
  have h := congrArg (cf4Proj (v4 - v2)) iA
  simpa only [cf4Proj_add, cf4Proj_smul, cf4Proj_self hd, smul_zero, zero_add] using h

private theorem cf4_rotation_2_family {d qv qw pu : V3}
    (hqv : qv ≠ 0) (hqw : qw ≠ 0) (hpu : pu ≠ 0)
    (hqvd : inner ℝ qv d = 0) (hpud : inner ℝ pu d = 0)
    (hcol : ¬ Collinear ℝ (insert (0 : V3) ({qv, pu} : Set V3)))
    (hcr : ∃ σ τ : ℝ, 0 ≤ σ ∧ σ ≤ 1 ∧ 0 ≤ τ ∧ (1 - σ) • qv + σ • qw = τ • pu) :
    ∃ g : ℝ → V3, Continuous g ∧ g 0 = qv ∧ g 1 = (‖qv‖ / ‖pu‖) • pu ∧
      (∀ t, ‖g t‖ = ‖qv‖ ∧ inner ℝ (g t) d = 0) ∧
      (∀ t ∈ Icc 0 1, dist (g t) pu ≤ dist qv pu) ∧
      (∀ t ∈ Icc 0 1, dist (g t) qw ≤ dist qv qw) ∧
      (∀ t ∈ Icc 0 1, (segment ℝ (g t) qw ∩ affGe {0} ({pu} : Set V3)).Nonempty) := by
  obtain ⟨g, hgcont, hg0, hg1, hgprop, hgdist, hgcone⟩ :=
    cf4_rotation_family_special hqv hpu hqvd hpud
  obtain ⟨σ, τ, hσ0, hσ1, hτ0, hcr⟩ := hcr
  have hqvp : qv ≠ pu := fun he => hcol (he ▸ cf4_collinear_mk_smul 1 (one_smul ℝ _).symm)
  have hcrossray : (segment ℝ qv qw ∩ affGe {0} ({pu} : Set V3)).Nonempty :=
    ⟨(1 - σ) • qv + σ • qw, ⟨1 - σ, σ, by linarith, hσ0, by ring, rfl⟩,
      (affGe_0_1_char pu _).2 ⟨τ, hτ0, hcr⟩⟩
  refine ⟨g, hgcont, hg0, hg1, hgprop, hgdist, fun t ht => ?_,
    fun t ht => cf4_aff_ge_inter_segments hcol (hgcone hcol t ht) hcrossray⟩
  rcases eq_or_lt_of_le hτ0 with rfl | hτp
  · rw [zero_smul] at hcr
    have hσpos : 0 < σ := lt_of_le_of_ne hσ0 fun h => hqv (by simpa [← h] using hcr)
    have hσlt : σ < 1 := lt_of_le_of_ne hσ1 fun h => hqw (by simpa [h] using hcr)
    set κ := (σ - 1) / σ
    have hκ : qw = κ • qv := by
      have h2 : σ • qw = (σ - 1) • qv := by linear_combination (norm := module) hcr
      have h3 := congrArg (σ⁻¹ • ·) h2
      rw [inv_smul_smul₀ hσpos.ne', smul_smul, inv_mul_eq_div] at h3; exact h3
    have hκle : κ ≤ 0 := (div_le_iff₀ hσpos).2 (by linarith)
    have hcs : inner ℝ (g t) qv ≤ ‖qv‖ ^ 2 := by
      have := abs_real_inner_le_norm (g t) qv
      rw [(hgprop t).1, ← pow_two] at this; exact (le_abs_self _).trans this
    refine (sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_
    rw [hκ, dist_eq_norm, dist_eq_norm, show qv - κ • qv = (1 - κ) • qv by module,
      cf4_norm_sq_sub, real_inner_smul_right, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, (hgprop t).1]
    nlinarith
  · have hqvw : qv ≠ qw := fun he => by
      have h2 : qv = τ • pu := by simpa [he, ← add_smul] using hcr
      exact hcol (cf4_collinear_mk_smul τ⁻¹ (by
        have h3 := congrArg (τ⁻¹ • ·) h2; rw [inv_smul_smul₀ hτp.ne'] at h3; exact h3.symm))
    have hpuexp : pu = ((1 - σ) / τ) • qv + (σ / τ) • qw := by
      have h2 := congrArg (τ⁻¹ • ·) hcr
      rw [inv_smul_smul₀ hτp.ne', smul_add, smul_smul, smul_smul, inv_mul_eq_div,
        inv_mul_eq_div] at h2
      exact h2.symm
    obtain ⟨a, b, ha, hb2, hgp⟩ := (affGe_0_2_char hqv hpu hqvp (g t)).1 (hgcone hcol t ht)
    exact cf4_rotation_dist_decrease hqv hqw ((affGe_0_2_char hqv hqw hqvw (g t)).2
      ⟨a + b * ((1 - σ) / τ), b * (σ / τ),
        add_nonneg ha (mul_nonneg hb2 (div_nonneg (by linarith) hτp.le)),
        mul_nonneg hb2 (div_nonneg hσ0 hτp.le), by rw [hgp, hpuexp]; module⟩) (hgprop t).1

private theorem cf4_segment_inter_conv {v1 v2 v3 v4 n : V3}
    (hv2 : v2 ≠ 0) (hv4 : v4 ≠ 0) (h24 : v2 ≠ v4)
    (hpu : cf4Proj (v4 - v2) (-v2) ≠ 0)
    (hcross : (segment ℝ v1 v3 ∩ affGe {0} ({v2, v4} : Set V3)).Nonempty)
    (h1n : inner ℝ v1 n < 0) (h3n : 0 < inner ℝ v3 n)
    (h2n : inner ℝ v2 n = 0) (h4n : inner ℝ v4 n = 0)
    (hproj : (segment ℝ (cf4Proj (v4 - v2) (v1 - v2)) (cf4Proj (v4 - v2) (v3 - v2)) ∩
        affGe {0} ({cf4Proj (v4 - v2) (-v2)} : Set V3)).Nonempty) :
    (segment ℝ v1 v3 ∩ convexHull ℝ (insert (0 : V3) ({v2, v4} : Set V3))).Nonempty := by
  have hd : v4 - v2 ≠ 0 := sub_ne_zero.2 h24.symm
  have hdnn : inner ℝ (v4 - v2) n = 0 := by rw [inner_sub_left, h4n, h2n, sub_zero]
  have e1n : inner ℝ (v1 - v2) n = inner ℝ v1 n := by rw [inner_sub_left, h2n, sub_zero]
  have e3n : inner ℝ (v3 - v2) n = inner ℝ v3 n := by rw [inner_sub_left, h2n, sub_zero]
  have eun : inner ℝ (-v2) n = 0 := by rw [inner_neg_left, h2n, neg_zero]
  obtain ⟨x, ⟨u, u', hu, hu', huu, hxueq⟩, hxcone⟩ := hcross
  obtain ⟨t2, t4, ht2, ht4, hxeq⟩ := (affGe_0_2_char hv2 hv4 h24 x).1 hxcone
  have iProj := cf4_proj_decomp hd huu hxueq hxeq
  have keyA : u * inner ℝ v1 n + u' * inner ℝ v3 n = 0 := by
    have h := congrArg (inner ℝ · n) iProj
    simp only [inner_add_left, real_inner_smul_left, cf4Proj_dot_n hdnn, e1n, e3n, eun,
      mul_zero] at h
    exact h
  obtain ⟨px, ⟨up, up', -, -, hupu, hpxueq⟩, hpxray⟩ := hproj
  obtain ⟨tp, htp, hpxeq⟩ := (affGe_0_1_char _ _).1 hpxray
  have keyB : up * inner ℝ v1 n + up' * inner ℝ v3 n = 0 := by
    have h := congrArg (inner ℝ · n) hpxueq
    simp only [inner_add_left, real_inner_smul_left, cf4Proj_dot_n hdnn, e1n, e3n, hpxeq,
      eun, mul_zero] at h
    exact h
  have hu_eq : u = up := by
    have h3 : (u - up) * (inner ℝ v1 n - inner ℝ v3 n) = 0 := by
      linear_combination keyA - keyB + inner ℝ v3 n * (hupu - huu)
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right (by linarith))
  have htp_eq : tp = 1 - t2 - t4 := by
    have h6 : (1 - t2 - t4) • cf4Proj (v4 - v2) (-v2) = tp • cf4Proj (v4 - v2) (-v2) := by
      rw [← hpxeq, ← hpxueq, show up' = u' by linarith, ← hu_eq, iProj]
    have h7 : (1 - t2 - t4 - tp) • cf4Proj (v4 - v2) (-v2) = 0 := by
      rw [sub_smul, h6, sub_self]
    linarith [(smul_eq_zero.1 h7).resolve_right hpu]
  exact ⟨x, ⟨u, u', hu, hu', huu, hxueq⟩,
    cf4_smul_mem_convexHull3 ht2 ht4 (by linarith) hxeq.symm⟩

private theorem cf4_rotation_2 {v1 v2 v3 v4 : V3}
    (hb1 : v1 ∈ ballAnnulus) (hb2 : v2 ∈ ballAnnulus) (hb3 : v3 ∈ ballAnnulus)
    (hb4 : v4 ∈ ballAnnulus)
    (hd13l : dist v1 v3 ≤ 2 * h0) (hd24l : dist v2 v4 ≤ 2 * h0)
    (hd12 : 2 ≤ dist v1 v2) (hd14 : 2 ≤ dist v1 v4)
    (hd23 : 2 ≤ dist v2 v3) (hd34 : 2 ≤ dist v3 v4) (hd24 : 2 ≤ dist v2 v4)
    (hcross : (segment ℝ v1 v3 ∩ convexHull ℝ (insert (0 : V3) ({v2, v4} : Set V3))).Nonempty) :
    ∃ v1' : V3, v1' ∈ ballAnnulus ∧ ‖v1'‖ = 2 ∧ dist v1' v3 ≤ 2 * h0 ∧
      dist v1' v2 = dist v1 v2 ∧ dist v1' v4 = dist v1 v4 ∧
      (segment ℝ v1' v3 ∩ convexHull ℝ (insert (0 : V3) ({v2, v4} : Set V3))).Nonempty := by
  have hcol := estd_non_collinear_lemma hb2 hb4 hd24 hd24l
  obtain ⟨hv20, hv40, hv24ne⟩ := cf4_not_collinear_smul hcol
  have hv24 : v2 ≠ v4 := fun he => hv24ne 1 (by rw [he, one_smul])
  have hd : v4 - v2 ≠ 0 := sub_ne_zero.2 hv24.symm
  obtain ⟨x, hxseg, hxhull⟩ := hcross
  obtain ⟨u, u', hu, hu', huu, hxueq⟩ := id hxseg
  obtain ⟨t2, t4, ht2, ht4, hsum, hxeq⟩ := cf4_mem_convexHull3 hv20 hv40 hv24 hxhull
  have hxcone : x ∈ affGe {0} ({v2, v4} : Set V3) :=
    (affGe_0_2_char hv20 hv40 hv24 x).2 ⟨t2, t4, ht2, ht4, hxeq⟩
  obtain ⟨n, -, h2n, h4n, h1n, h3n⟩ :=
    cf4_separation_plane_4_points hb1 hb2 hb3 hb4 hd13l hd24l hd24 hd12 hd14 hd23 hd34
      ⟨x, hxseg, hxcone⟩
  have hdnn : inner ℝ (v4 - v2) n = 0 := by rw [inner_sub_left, h4n, h2n, sub_zero]
  have e1n : inner ℝ (v1 - v2) n = inner ℝ v1 n := by rw [inner_sub_left, h2n, sub_zero]
  have e3n : inner ℝ (v3 - v2) n = inner ℝ v3 n := by rw [inner_sub_left, h2n, sub_zero]
  have eun : inner ℝ (-v2) n = 0 := by rw [inner_neg_left, h2n, neg_zero]
  have hqv0 : cf4Proj (v4 - v2) (v1 - v2) ≠ 0 := fun h0 => by
    have := congrArg (inner ℝ · n) h0; rw [cf4Proj_dot_n hdnn, e1n, inner_zero_left] at this
    linarith
  have hqw0 : cf4Proj (v4 - v2) (v3 - v2) ≠ 0 := fun h0 => by
    have := congrArg (inner ℝ · n) h0; rw [cf4Proj_dot_n hdnn, e3n, inner_zero_left] at this
    linarith
  have hpu0 : cf4Proj (v4 - v2) (-v2) ≠ 0 := fun h0 => by
    have hk : v2 = (-(inner ℝ (-v2) (v4 - v2) / ‖v4 - v2‖ ^ 2)) • (v4 - v2) := by
      have := eq_of_sub_eq_zero h0; rw [neg_smul, ← this, neg_neg]
    set k := -(inner ℝ (-v2) (v4 - v2) / ‖v4 - v2‖ ^ 2)
    rcases eq_or_ne k 0 with hk0 | hk0
    · exact hv20 (by simpa [hk0] using hk)
    · refine hv24ne (k⁻¹ + 1) ?_
      have h6 : k⁻¹ • v2 = v4 - v2 := by
        have := congrArg (k⁻¹ • ·) hk; rwa [inv_smul_smul₀ hk0] at this
      rw [add_smul, one_smul, h6]; module
  have hcolqp : ¬ Collinear ℝ (insert (0 : V3)
      ({cf4Proj (v4 - v2) (v1 - v2), cf4Proj (v4 - v2) (-v2)} : Set V3)) := fun hcoll => by
    obtain ⟨c, hc⟩ := cf4_collinear_smul hqv0 hcoll
    have h1 := congrArg (inner ℝ · n) hc
    rw [real_inner_smul_left, cf4Proj_dot_n hdnn, cf4Proj_dot_n hdnn, eun, e1n] at h1
    rcases mul_eq_zero.1 h1.symm with rfl | h3
    · exact hpu0 (by simpa using hc)
    · linarith
  have iProj := cf4_proj_decomp hd huu hxueq hxeq
  obtain ⟨g, hgcont, hg0, hg1, hgprop, hgdistp, hgdistq, hgcross⟩ :=
    cf4_rotation_2_family hqv0 hqw0 hpu0 cf4Proj_orth cf4Proj_orth hcolqp
      ⟨u', 1 - t2 - t4, hu', by linarith, by linarith,
        by rwa [show (1:ℝ) - u' = u by linarith]⟩
  set lam := inner ℝ (v1 - v2) (v4 - v2) / ‖v4 - v2‖ ^ 2
  set F : ℝ → V3 := fun t => g t + lam • (v4 - v2) + v2
  have hlamv : lam • (v4 - v2) + cf4Proj (v4 - v2) (v1 - v2) = v1 - v2 := by
    simp only [cf4Proj, lam]; module
  have hfcont : Continuous F := by fun_prop
  have hf0 : F 0 = v1 := by simp only [F, hg0]; rw [add_comm _ (lam • _), hlamv]; module
  have hf1n : inner ℝ (F 1) n = 0 := by
    simp only [F, hg1, inner_add_left, real_inner_smul_left, cf4Proj_dot_n hdnn, eun, hdnn, h2n]
    ring
  have hdist2 : ∀ t, dist (F t) v2 = dist v1 v2 := fun t => (sq_eq_sq₀ dist_nonneg dist_nonneg).1 <|
    by
    have e1 : F t - v2 = g t + lam • (v4 - v2) := by simp only [F]; module
    have e2 : v1 - v2 = cf4Proj (v4 - v2) (v1 - v2) + lam • (v4 - v2) := by
      nth_rw 1 [← hlamv]; module
    rw [dist_eq_norm, dist_eq_norm, e1, e2, cf4_pyth_axis lam (hgprop t).2,
      cf4_pyth_axis lam cf4Proj_orth, (hgprop t).1]
  have hdist4 : ∀ t, dist (F t) v4 = dist v1 v4 := fun t => (sq_eq_sq₀ dist_nonneg dist_nonneg).1 <|
    by
    have e1 : F t - v4 = g t + (lam - 1) • (v4 - v2) := by simp only [F]; module
    have e2 : v1 - v4 = cf4Proj (v4 - v2) (v1 - v2) + (lam - 1) • (v4 - v2) := by
      have hsub : v1 - v4 = (v1 - v2) - (v4 - v2) := by module
      rw [hsub]; nth_rw 1 [← hlamv]; module
    rw [dist_eq_norm, dist_eq_norm, e1, e2, cf4_pyth_axis _ (hgprop t).2,
      cf4_pyth_axis _ cf4Proj_orth, (hgprop t).1]
  have hnormub : ∀ t ∈ Icc 0 1, ‖F t‖ ≤ ‖v1‖ := fun t ht => by
    have h3 := cf4_projection_dist_le (hgprop t).2 (hgdistp t ht)
    have h4 : ‖F t‖ = dist (g t + lam • (v4 - v2)) (-v2) := by
      rw [dist_eq_norm]; congr 1; simp only [F]; module
    have h5 : dist (v1 - v2) (-v2) = ‖v1‖ := by rw [dist_eq_norm]; congr 1; module
    exact h4 ▸ h5 ▸ h3
  have hdist3 : ∀ t ∈ Icc 0 1, dist (F t) v3 ≤ 2 * h0 := fun t ht => by
    have h3 := cf4_projection_dist_le (hgprop t).2 (hgdistq t ht)
    have h4 : dist (F t) v3 = dist (g t + lam • (v4 - v2)) (v3 - v2) := by
      rw [dist_eq_norm, dist_eq_norm]; congr 1; simp only [F]; module
    have h5 : dist (v1 - v2) (v3 - v2) = dist v1 v3 := by
      rw [dist_eq_norm, dist_eq_norm]; congr 1; module
    exact (h4 ▸ h3).trans (h5 ▸ hd13l)
  have hba : ∀ t ∈ Icc 0 1, 2 ≤ ‖F t‖ → F t ∈ ballAnnulus := fun t ht h2 =>
    cf4_ballAnnulus_mk ((hnormub t ht).trans (inBallAnnulus hb1).2) h2
  have hnb : ∀ t ∈ Icc 0 1, 2 ≤ ‖F t‖ → (0 : V3) ∉ segment ℝ (F t) v3 := fun t ht h2 =>
    cf4_not_between_estd (hba t ht h2) hb3 (hdist3 t ht)
  have hstart : (segment ℝ (F 0) v3 ∩ affGe {0} ({v2, v4} : Set V3)).Nonempty :=
    hf0 ▸ ⟨x, hxseg, hxcone⟩
  have h_no_all2 : ¬ ∀ t ∈ Icc 0 1, 2 ≤ ‖F t‖ := fun hall2 => by
    rcases cf4_continuous_lemma_aff_ge F 1 zero_le_one hfcont.continuousOn hstart
        (fun t ht => hnb t ht (hall2 t ht)) hcol with
      hall | ⟨x0, hx00, hx01, -, hdisj⟩
    · exact LEMMA_3_POINTS_FINAL
        (cf4_segment_inter_aff_ge_ends hv20 hv40 hv24 h2n h4n hf1n h3n.ne'
          (hall 1 ⟨zero_le_one, le_rfl⟩))
        hb2 hb4 (hba 1 ⟨zero_le_one, le_rfl⟩ (hall2 1 ⟨zero_le_one, le_rfl⟩)) hd24l
        (by rw [dist_comm, hdist2]; exact hd12) (by rw [dist_comm, hdist4]; exact hd14)
    · exact cf4_l3pf_elim (hba x0 ⟨hx00, hx01⟩ (hall2 x0 ⟨hx00, hx01⟩)) hb2 hb3 hb4 hd24l
        (hdist3 x0 ⟨hx00, hx01⟩) (by rw [hdist2]; exact hd12) (by rw [hdist4]; exact hd14)
        hd23 hd34 hdisj
  push Not at h_no_all2
  obtain ⟨h, hhI, hhl⟩ := h_no_all2
  obtain ⟨s, hs0, hsh, hsn, hsl⟩ :=
    cf4_ivt_first_dec (fun t => ‖F t‖) 2 h hhI.1 hfcont.norm.continuousOn
      (show 2 ≤ ‖F 0‖ by rw [hf0]; exact (inBallAnnulus hb1).1) hhl.le
  have hs1 : s ≤ 1 := hsh.trans hhI.2
  have hge2 : ∀ t ∈ Icc 0 s, 2 ≤ ‖F t‖ := fun t ht =>
    (eq_or_lt_of_le ht.2).elim (fun he => he ▸ hsn.symm.le) (fun hlt => (hsl t ⟨ht.1, hlt⟩).le)
  have hbas : ∀ t ∈ Icc 0 s, F t ∈ ballAnnulus := fun t ht =>
    hba t ⟨ht.1, ht.2.trans hs1⟩ (hge2 t ht)
  rcases cf4_continuous_lemma_aff_ge F s hs0
      (hfcont.continuousOn.mono fun z hz => Set.mem_Icc.2 ⟨hz.1, hz.2.trans hs1⟩) hstart
      (fun t ht => hnb t ⟨ht.1, ht.2.trans hs1⟩ (hge2 t ht)) hcol with
    hall | ⟨x0, hx00, hx01, -, hdisj⟩
  · have hcr_s := hall s ⟨hs0, le_rfl⟩
    obtain ⟨n', -, h2n', h4n', hfsn, h3n'⟩ :=
      cf4_separation_plane_4_points (hbas s ⟨hs0, le_rfl⟩) hb2 hb3 hb4 (hdist3 s ⟨hs0, hs1⟩)
        hd24l hd24 (by rw [hdist2]; exact hd12) (by rw [hdist4]; exact hd14) hd23 hd34 hcr_s
    have hproj_Fs : cf4Proj (v4 - v2) (F s - v2) = g s := by
      have : F s - v2 = g s + lam • (v4 - v2) := by simp only [F]; module
      rw [this, cf4Proj_add, cf4Proj_smul, cf4Proj_self hd, smul_zero, add_zero, cf4Proj,
        (hgprop s).2, zero_div, zero_smul, sub_zero]
    exact ⟨F s, hbas s ⟨hs0, le_rfl⟩, hsn, hdist3 s ⟨hs0, hs1⟩, hdist2 s, hdist4 s,
      cf4_segment_inter_conv hv20 hv40 hv24 hpu0 hcr_s hfsn h3n' h2n' h4n'
        (hproj_Fs ▸ hgcross s ⟨hs0, hs1⟩)⟩
  · exact (cf4_l3pf_elim (hbas x0 ⟨hx00, hx01⟩) hb2 hb3 hb4 hd24l
      (hdist3 x0 ⟨hx00, hx01.trans hs1⟩) (by rw [hdist2]; exact hd12) (by rw [hdist4]; exact hd14)
      hd23 hd34 hdisj).elim

private theorem cf4_rotation_2_full {v1 v2 v3 v4 : V3}
    (hb1 : v1 ∈ ballAnnulus) (hb2 : v2 ∈ ballAnnulus) (hb3 : v3 ∈ ballAnnulus)
    (hb4 : v4 ∈ ballAnnulus)
    (hd13l : dist v1 v3 ≤ 2 * h0) (hd24l : dist v2 v4 ≤ 2 * h0)
    (hd12 : 2 ≤ dist v1 v2) (hd14 : 2 ≤ dist v1 v4)
    (hd23 : 2 ≤ dist v2 v3) (hd34 : 2 ≤ dist v3 v4) (hd24 : 2 ≤ dist v2 v4)
    (hcross : (segment ℝ v1 v3 ∩ convexHull ℝ (insert (0 : V3) ({v2, v4} : Set V3))).Nonempty) :
    ∃ v1' v3' : V3, v1' ∈ ballAnnulus ∧ v3' ∈ ballAnnulus ∧ ‖v1'‖ = 2 ∧ ‖v3'‖ = 2 ∧
      dist v1' v3' ≤ 2 * h0 ∧
      dist v1' v2 = dist v1 v2 ∧ dist v1' v4 = dist v1 v4 ∧
      dist v2 v3' = dist v2 v3 ∧ dist v3' v4 = dist v3 v4 ∧
      (segment ℝ v1' v3' ∩ affGe {0} ({v2, v4} : Set V3)).Nonempty := by
  have hcol := estd_non_collinear_lemma hb2 hb4 hd24 hd24l
  obtain ⟨hv20, hv40, hv24ne⟩ := cf4_not_collinear_smul hcol
  have hv24 : v2 ≠ v4 := fun he => hv24ne 1 (by rw [he, one_smul])
  obtain ⟨w1, hw1b, hw1n2, hw1d13, hw1d2, hw1d4, hw1cr⟩ :=
    cf4_rotation_2 hb1 hb2 hb3 hb4 hd13l hd24l hd12 hd14 hd23 hd34 hd24 hcross
  obtain ⟨w3, hw3b, hw3n2, hw3d13, hw3d2, hw3d4, ⟨y, hyseg, hyhull⟩⟩ :=
    cf4_rotation_2 hb3 hb2 hw1b hb4 (by rwa [dist_comm]) hd24l (by rwa [dist_comm]) hd34
      (by rw [dist_comm, hw1d2]; exact hd12) (hw1d4 ▸ hd14) hd24 (by rwa [segment_symm])
  obtain ⟨s2, s4, hs2, hs4, -, hyeq⟩ := cf4_mem_convexHull3 hv20 hv40 hv24 hyhull
  exact ⟨w1, w3, hw1b, hw3b, hw1n2, hw3n2, by rwa [dist_comm], hw1d2, hw1d4,
    by rw [dist_comm, hw3d2, dist_comm], hw3d4,
    ⟨y, by rwa [segment_symm], (affGe_0_2_char hv20 hv40 hv24 y).2 ⟨s2, s4, hs2, hs4, hyeq⟩⟩⟩

/-! ## `etaY` Box Bound, Circumcenter Identity, and Contradiction -/

private theorem cf4_etaP_1d {b c x : ℝ} (hx : x ∈ Icc (4 : ℝ) 6.3504)
    (h4 : 0 ≤ (11 / 5) * upsX 4 b c - 4 * b * c)
    (h6 : 0 ≤ (11 / 5) * upsX 6.3504 b c - 6.3504 * b * c) :
    0 ≤ (11 / 5) * upsX x b c - x * b * c := by
  have key : (6.3504 - 4) * ((11 / 5) * upsX x b c - x * b * c) =
      (6.3504 - x) * ((11 / 5) * upsX 4 b c - 4 * b * c) +
      (x - 4) * ((11 / 5) * upsX 6.3504 b c - 6.3504 * b * c) +
      (11 / 5) * (6.3504 - 4) * (x - 4) * (6.3504 - x) := by simp only [upsX]; ring
  nlinarith [hx.1, hx.2]

private theorem cf4_etaP_rot {a b c : ℝ} :
    (11 / 5) * upsX a b c - a * b * c = (11 / 5) * upsX b c a - b * c * a := by
  simp only [upsX]; ring

private theorem cf4_etaP_box (a b c : ℝ) (ha : a ∈ Icc (4 : ℝ) 6.3504)
    (hb : b ∈ Icc (4 : ℝ) 6.3504) (hc : c ∈ Icc (4 : ℝ) 6.3504) :
    0 ≤ (11 / 5) * upsX a b c - a * b * c := by
  have h_corners : ∀ {x y z : ℝ}, (x = 4 ∨ x = 6.3504) → (y = 4 ∨ y = 6.3504) →
      (z = 4 ∨ z = 6.3504) → 0 ≤ (11 / 5) * upsX x y z - x * y * z := by
    rintro x y z (rfl | rfl) (rfl | rfl) (rfl | rfl) <;> norm_num [upsX]
  have h2 : ∀ {x y : ℝ}, (x = 4 ∨ x = 6.3504) → (y = 4 ∨ y = 6.3504) →
      0 ≤ (11 / 5) * upsX x y c - x * y * c := fun hx hy => by
    rw [cf4_etaP_rot, cf4_etaP_rot]
    exact cf4_etaP_1d hc (by rw [← cf4_etaP_rot, ← cf4_etaP_rot]; exact h_corners hx hy (Or.inl
      rfl))
      (by rw [← cf4_etaP_rot, ← cf4_etaP_rot]; exact h_corners hx hy (Or.inr rfl))
  have h1 : ∀ {x : ℝ}, (x = 4 ∨ x = 6.3504) → 0 ≤ (11 / 5) * upsX x b c - x * b * c := fun hx => by
    rw [cf4_etaP_rot]
    exact cf4_etaP_1d hb (by rw [← cf4_etaP_rot]; exact h2 hx (Or.inl rfl))
      (by rw [← cf4_etaP_rot]; exact h2 hx (Or.inr rfl))
  exact cf4_etaP_1d ha (h1 (Or.inl rfl)) (h1 (Or.inr rfl))

private theorem cf4_etaY_box (y1 y2 y3 : ℝ) (hy1 : y1 ∈ Icc (2 : ℝ) (2 * h0))
    (hy2 : y2 ∈ Icc (2 : ℝ) (2 * h0)) (hy3 : y3 ∈ Icc (2 : ℝ) (2 * h0)) :
    etaY y1 y2 y3 ^ 2 ≤ 11 / 5 := by
  have sq_mem : ∀ {y : ℝ}, y ∈ Icc (2 : ℝ) (2 * h0) → y * y ∈ Icc (4 : ℝ) 6.3504 := fun hy => by
    rw [two_h0] at hy; exact ⟨by nlinarith [hy.1], by nlinarith [hy.1, hy.2]⟩
  have h1 : 0 < y1 := by linarith [hy1.1]
  have h2 : 0 < y2 := by linarith [hy2.1]
  have h3 : 0 < y3 := by linarith [hy3.1]
  have hPpos : 0 < y1 * y1 * (y2 * y2) * (y3 * y3) := by positivity
  have hbox := cf4_etaP_box _ _ _ (sq_mem hy1) (sq_mem hy2) (sq_mem hy3)
  have hQpos : 0 < upsX (y1 * y1) (y2 * y2) (y3 * y3) := by linarith
  simp only [etaY, etaX]
  rw [Real.sq_sqrt (div_nonneg hPpos.le hQpos.le), div_le_iff₀ hQpos]; linarith

private theorem cf4_4pts_circumcenter {v1 v2 v3 v4 : V3}
    (hcol : ¬ Collinear ℝ (insert (0 : V3) ({v2, v4} : Set V3)))
    (hseg : (segment ℝ v1 v3 ∩ affGe {0} ({v2, v4} : Set V3)).Nonempty)
    (hn1 : ‖v1‖ = 2) (hn3 : ‖v3‖ = 2)
    (hd12 : dist v1 v2 = 2) (hd14 : dist v1 v4 = 2)
    (hd32 : dist v3 v2 = 2) (hd34 : dist v3 v4 = 2) :
    ‖v1 + v3‖ = 2 * etaY ‖v2‖ ‖v4‖ (dist v2 v4) := by
  obtain ⟨hv20, hv40, hpar⟩ := cf4_not_collinear_smul hcol
  have hv24 : v2 ≠ v4 := fun he => hpar 1 (by rw [he, one_smul])
  have d12 := cf4_dot_of_dist2 hn1 hd12
  have d14 := cf4_dot_of_dist2 hn1 hd14
  have d32 := cf4_dot_of_dist2 hn3 hd32
  have d34 := cf4_dot_of_dist2 hn3 hd34
  set m : V3 := ((1:ℝ) / 2) • (v1 + v3)
  have hA2 : inner ℝ m v2 = ‖v2‖ ^ 2 / 2 := by
    simp only [m, real_inner_smul_left, inner_add_left, d12, d32]; ring
  have hA4 : inner ℝ m v4 = ‖v4‖ ^ 2 / 2 := by
    simp only [m, real_inner_smul_left, inner_add_left, d14, d34]; ring
  obtain ⟨x, ⟨u, u', -, -, huu, hxeq⟩, hxcone⟩ := hseg
  obtain ⟨t2, t4, ht2, ht4, hxc⟩ := (affGe_0_2_char hv20 hv40 hv24 x).1 hxcone
  have hXX : inner ℝ x v1 = inner ℝ x v3 := by
    simp only [hxc, inner_add_left, real_inner_smul_left, real_inner_comm v1 v2, d12,
      real_inner_comm v1 v4, d14, real_inner_comm v3 v2, d32, real_inner_comm v3 v4, d34]
  have hkey : (4 - inner ℝ v1 v3) * (u - u') = 0 := by
    have e1 : inner ℝ x v1 = u * 4 + u' * inner ℝ v1 v3 := by
      rw [← hxeq, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hn1, real_inner_comm v3 v1]; ring
    have e3 : inner ℝ x v3 = u * inner ℝ v1 v3 + u' * 4 := by
      rw [← hxeq, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hn3]; ring
    linear_combination -(e1 - e3) + hXX
  have hmx : m = x := by
    rcases mul_eq_zero.1 hkey with hca | hcb
    · have hv13 : v1 = v3 := by
        have h0 : ‖v1 - v3‖ ^ 2 = 0 := by rw [cf4_norm_sq_sub, hn1, hn3]; linarith
        exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 h0))
      rw [← hxeq, hv13, ← add_smul, huu, one_smul]
      simp only [m, hv13]; module
    · have : u = 1 / 2 := by linarith
      have : u' = 1 / 2 := by linarith
      rw [← hxeq]; simp only [m, *]; module
  obtain ⟨s2, s4, -, -, hme⟩ := (affGe_0_2_char hv20 hv40 hv24 m).1 (hmx ▸ hxcone)
  set a := ‖v2‖ ^ 2
  set b := ‖v4‖ ^ 2
  set cv := inner ℝ v2 v4
  set x3 := dist v2 v4 ^ 2
  have hap : 0 < a := sq_pos_of_pos (norm_pos_iff.2 hv20)
  have hx3 : x3 = a + b - 2 * cv := by
    simp only [x3, a, b, cv, dist_eq_norm, cf4_norm_sq_sub]; ring
  have hcomp3 : ‖a • v4 - cv • v2‖ ^ 2 = a * (a * b - cv * cv) := by
    rw [cf4_norm_sq_sub, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm v2 v4]
    simp only [a, b, cv]; ring
  have hgg : 0 < a * b - cv * cv := by
    have hge : 0 ≤ a * b - cv * cv := by nlinarith [sq_nonneg ‖a • v4 - cv • v2‖]
    refine lt_of_le_of_ne hge fun h0 => hap.ne' ?_
    have h6 : a • v4 = cv • v2 := sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (by
      rw [hcomp3, ← h0, mul_zero])))
    exact (cf4_repr_unique (cf4_linearIndependent_pair hcol)
      (show (0:ℝ) • v2 + a • v4 = cv • v2 by simp [h6])
      (show cv • v2 + (0:ℝ) • v4 = cv • v2 by simp)).2
  have eq2 : s2 * a + s4 * cv = a / 2 := by
    have h1 := congrArg (inner ℝ · v2) hme
    rw [hA2, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm v2 v4] at h1
    linarith
  have eq4 : s2 * cv + s4 * b = b / 2 := by
    have h1 := congrArg (inner ℝ · v4) hme
    rw [hA4, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at h1
    linarith
  have eqm : ‖m‖ ^ 2 = s2 * (a / 2) + s4 * (b / 2) := by
    rw [← real_inner_self_eq_norm_sq]; nth_rw 2 [hme]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hA2, hA4]
  have key1 : s2 * (2 * (a * b - cv * cv)) = b * (a - cv) := by
    linear_combination (2 * b) * eq2 - (2 * cv) * eq4
  have key2 : s4 * (2 * (a * b - cv * cv)) = a * (b - cv) := by
    linear_combination (2 * a) * eq4 - (2 * cv) * eq2
  have key3 : ‖m‖ ^ 2 * (4 * (a * b - cv * cv)) = a * b * x3 := by
    rw [eqm, hx3]; linear_combination a * key1 + b * key2
  have hups : upsX a b x3 = 4 * (a * b - cv * cv) := by rw [hx3]; simp only [upsX]; ring
  have hetasq : etaY ‖v2‖ ‖v4‖ (dist v2 v4) = ‖m‖ := by
    simp only [etaY, etaX, ← pow_two]
    change √(a * b * x3 / upsX a b x3) = ‖m‖
    have hdiv : a * b * x3 / upsX a b x3 = ‖m‖ ^ 2 :=
      (div_eq_iff (hups ▸ mul_pos (by norm_num) hgg |>.ne')).2 (by rw [hups, key3])
    rw [hdiv, Real.sqrt_sq (norm_nonneg m)]
  rw [show v1 + v3 = (2 : ℝ) • m by simp only [m]; module, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 2), hetasq]

/-- HOL `lemma_4_points_contradiction` (CKQOWSA_4.hl:4035-4092). -/
theorem cf4_4_points_contradiction {v1 v2 v3 v4 : V3}
    (hb2 : v2 ∈ ballAnnulus) (hb4 : v4 ∈ ballAnnulus)
    (hd24l : dist v2 v4 ≤ 2 * h0) (hd24 : 2 ≤ dist v2 v4)
    (hseg : (segment ℝ v1 v3 ∩ affGe {0} ({v2, v4} : Set V3)).Nonempty)
    (hn1 : ‖v1‖ = 2) (hn3 : ‖v3‖ = 2)
    (hd12 : dist v1 v2 = 2) (hd14 : dist v1 v4 = 2)
    (hd32 : dist v3 v2 = 2) (hd34 : dist v3 v4 = 2)
    (hd13l : dist v1 v3 ≤ 2 * h0) : False := by
  have hcc := cf4_4pts_circumcenter (estd_non_collinear_lemma hb2 hb4 hd24 hd24l)
    hseg hn1 hn3 hd12 hd14 hd32 hd34
  have hbox := cf4_etaY_box ‖v2‖ ‖v4‖ (dist v2 v4) (inBallAnnulus hb2) (inBallAnnulus hb4)
    ⟨hd24, hd24l⟩
  have h1 : ‖v1 + v3‖ ^ 2 ≤ 4 * (11 / 5) := by rw [hcc, mul_pow]; linarith
  have h2 : ‖v1 - v3‖ ^ 2 ≤ 6.3504 := by
    rw [dist_eq_norm, two_h0] at hd13l; nlinarith [norm_nonneg (v1 - v3)]
  have hpara : ‖v1 + v3‖ ^ 2 + ‖v1 - v3‖ ^ 2 = 16 := by
    rw [norm_add_sq_real, norm_sub_sq_real, hn1, hn3]; ring
  linarith

/-- HOL `LEMMA_4_POINTS_FINAL` (CKQOWSA_4.hl:4093-4096). -/
theorem cf4_LEMMA_4_POINTS_FINAL {v1 v2 v3 v4 : V3}
    (hb1 : v1 ∈ ballAnnulus) (hb2 : v2 ∈ ballAnnulus)
    (hb3 : v3 ∈ ballAnnulus) (hb4 : v4 ∈ ballAnnulus)
    (hd13l : dist v1 v3 ≤ 2 * h0) (hd24l : dist v2 v4 ≤ 2 * h0)
    (hd12 : 2 ≤ dist v1 v2) (hd14 : 2 ≤ dist v1 v4)
    (hd23 : 2 ≤ dist v2 v3) (hd34 : 2 ≤ dist v3 v4)
    (hd13 : 2 ≤ dist v1 v3) (hd24 : 2 ≤ dist v2 v4) :
    affGe {0} ({v1, v3} : Set V3) ∩ affGe {0} ({v2, v4} : Set V3) = {(0 : V3)} := by
  have hne0 : ∀ {z : V3}, z ∈ ballAnnulus → z ≠ 0 := fun hb h => by
    have := (inBallAnnulus hb).1; rw [h, norm_zero] at this; linarith
  have h13 : v1 ≠ v3 := fun h => by rw [h, dist_self] at hd13; linarith
  have h24 : v2 ≠ v4 := fun h => by rw [h, dist_self] at hd24; linarith
  ext p; constructor
  · rintro ⟨hp1, hp2⟩
    by_contra hpn
    obtain ⟨w1, w2, w3, w4, hw1b, hw2b, hw3b, hw4b, hw13l, hw24l, hw12, hw14, hw23,
      hw34, hw24, hcross⟩ :=
      cf4_cone_inter_imp_segment_conv hb1 hb2 hb3 hb4 h13 h24 hd13l hd24l hd12 hd14
        hd23 hd34 hd13 hd24 ⟨p, hpn, hp1, hp2⟩
    obtain ⟨a1, a3, ha1b, ha3b, ha1n2, ha3n2, ha13l, ha12, ha14, ha23, ha34, hacross⟩ :=
      cf4_rotation_2_full hw1b hw2b hw3b hw4b hw13l hw24l hw12 hw14 hw23 hw34 hw24 hcross
    obtain ⟨b1, b3, -, -, hb1n, hb3n, hb13l2, hb12, hb14, hb23, hb34, hbcross⟩ :=
      cf4_rotation_1_full ha1b hw2b ha3b hw4b ha13l hw24l
        (ha12 ▸ hw12) (ha14 ▸ hw14) (ha23 ▸ hw23) (ha34 ▸ hw34) hw24 hacross
    exact cf4_4_points_contradiction hw2b hw4b hw24l hw24 hbcross
      (hb1n.trans ha1n2) (hb3n.trans ha3n2) hb12 hb14 (by rwa [dist_comm]) hb34 hb13l2
  · rintro rfl
    exact ⟨(affGe_0_2_char (hne0 hb1) (hne0 hb3) h13 0).2 ⟨0, 0, le_rfl, le_rfl, by simp⟩,
      (affGe_0_2_char (hne0 hb2) (hne0 hb4) h24 0).2 ⟨0, 0, le_rfl, le_rfl, by simp⟩⟩

end Kepler.Text.ContraFanDeep
end

/-! ### Section: `ContraFan` -/
section
/-!
# Kepler.Text.Fan.ContraFan

Proves `CKQOWSA`: for a packing `V ⊆ ballAnnulus`, `(0, V, ESTD V)` is a fan
(`FAN 0 V (ESTD V)`). Re-exports `ContraFan.Basic` and consumes the four-point
geometric core from `ContraFan.FourPoints`.

HOL provenance: `tame/CKQOWSA.hl`, `tame/CKQOWSA_3.hl`, `tame/CKQOWSA_4.hl`.
-/


open Kepler.Geom
open Kepler.Text.Fan
open Kepler.Text
open Kepler
open Set Metric

namespace Kepler.Text.ContraFan

/--
HOL `LEMMA_4_POINTS_FINAL` (CKQOWSA_4.hl:4093-4096): four points in annulus,
Two pairs of diagonals, 2h0 and 6pm, 2pm, and two cones at their original point.
Flyspeck references: `lemma_4_points_contradiction`.
(: 4035, via `PARALLELOGRAM_LAW`: 4028 + `ETA_Y_4_POINTS_INEQ` +
`lemma_4_points_circumcenter` :3866)← `lemma_4_points_rotation2(_full)`
(:3379/:3814)!`separation_plane_4_points`(:2870)!`aff_ge_inter_segments`
(: 1238), `rotation_lemma_segments` (: 1395), etc., approximately 3800 lines.
-/
theorem LEMMA_4_POINTS_FINAL {v1 v2 v3 v4 : V3}
    (hb1 : v1 ∈ ballAnnulus) (hb2 : v2 ∈ ballAnnulus)
    (hb3 : v3 ∈ ballAnnulus) (hb4 : v4 ∈ ballAnnulus)
    (hd13l : dist v1 v3 ≤ 2 * h0) (hd24l : dist v2 v4 ≤ 2 * h0)
    (hd12 : 2 ≤ dist v1 v2) (hd14 : 2 ≤ dist v1 v4)
    (hd23 : 2 ≤ dist v2 v3) (hd34 : 2 ≤ dist v3 v4)
    (hd13 : 2 ≤ dist v1 v3) (hd24 : 2 ≤ dist v2 v4) :
    affGe {0} ({v1, v3} : Set V3) ∩ affGe {0} ({v2, v4} : Set V3) = {(0 : V3)} := by
  exact Kepler.Text.ContraFanDeep.cf4_LEMMA_4_POINTS_FINAL hb1 hb2 hb3 hb4 hd13l hd24l
    hd12 hd14 hd23 hd34 hd13 hd24

/-! ## Two- and Three-Point Cases of `fan7` (`CKQOWSA.hl:95/178`) -/

/--
HOL `fan7_2` (CKQOWSA.hl:95-173): Aff_ge in two cases.
-/
theorem fan7_2 (V : Set V3) (hann : V ⊆ ballAnnulus) (hpack : Packing V)
    (v w : V3) (hv : v ∈ V) (hw : w ∈ V) :
    affGe {0} ({v} : Set V3) ∩ affGe {0} ({w} : Set V3)
      = affGe {0} (({v} : Set V3) ∩ {w}) := by
  obtain ⟨hv2, hvup⟩ := inBallAnnulus (hann hv)
  obtain ⟨hw2, hwup⟩ := inBallAnnulus (hann hw)
  by_cases hvw : v = w
  · subst hvw
    simp only [Set.inter_self]
  · have hd : 2 ≤ dist v w := hpack.dist_ge_two hv hw hvw
    have hempty : ({v} : Set V3) ∩ {w} = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false]
      exact ⟨fun h => hvw (h.1.symm.trans h.2), fun hf => hf.elim⟩
    rw [hempty, affGe_0_empty]
    ext y
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hy1, hy2⟩
      by_contra hy0
      obtain ⟨a, ha0, hay⟩ := (affGe_0_1_char v y).1 hy1
      obtain ⟨b, hb0, hby⟩ := (affGe_0_1_char w y).1 hy2
      have ha : a ≠ 0 := by
        intro he
        rw [he, zero_smul] at hay
        exact hy0 hay
      have h1 : a • v = b • w := by rw [← hay, ← hby]
      have hvc : v = (b / a) • w := by
        have h2 : v = a⁻¹ • (a • v) := by rw [inv_smul_smul₀ ha]
        rw [h2, h1, smul_smul]
        have hba : a⁻¹ * b = b / a := by field_simp
        rw [hba]
      exact annulus_ray_absurd hv2 hw2 hd hvup hwup (div_nonneg hb0 ha0) hvc
    · rintro rfl
      exact ⟨(affGe_0_1_char v 0).2 ⟨0, le_refl 0, by simp⟩,
        (affGe_0_1_char w 0).2 ⟨0, le_refl 0, by simp⟩⟩

/--
HOL `fan7_3` (CKQOWSA.hl:178-276): aff_ge distribution rule for three points (side x single point).
Moe `LEMMA_3_POINTS_FINAL` is authentic, corresponding to the HOL structure line by line: u <unk> e
The cone of the `SUBSET_INTER_ABSORPTION` branch (: 190-216) + u <unk> e (: 227-270) +
Three points (: 271-276).
-/
theorem fan7_3 (V : Set V3) (hann : V ⊆ ballAnnulus) (hpack : Packing V)
    (u : V3) (hu : u ∈ V) (e : Set V3) (he : e ∈ ESTD V) :
    affGe {0} ({u} : Set V3) ∩ affGe {0} e = affGe {0} (({u} : Set V3) ∩ e) := by
  obtain ⟨v, w, rfl, hv, hw, hvw, hd⟩ := mem_ESTD.1 he
  obtain ⟨hvb, -⟩ := inBallAnnulus (hann hv)
  obtain ⟨hwb, -⟩ := inBallAnnulus (hann hw)
  have hvne : v ≠ 0 := by
    intro h
    rw [h, norm_zero] at hvb
    norm_num at hvb
  have hwne : w ≠ 0 := by
    intro h
    rw [h, norm_zero] at hwb
    norm_num at hwb
  rcases Classical.em (u ∈ ({v, w} : Set V3)) with hue | hue
  · have hint : ({u} : Set V3) ∩ {v, w} = {u} := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
      constructor
      · rintro ⟨h1, -⟩
        exact h1
      · intro h
        rw [h]
        simpa using hue
    rw [hint]
    have hfinE : (({0} : Set V3) ∪ {v, w} : Set V3).Finite := Set.toFinite _
    have h0t : (0 : V3) ∉ ({v, w} : Set V3) := by
      intro h0
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0
      rcases h0 with h | h
      · exact hvne h.symm
      · exact hwne h.symm
    refine Set.inter_eq_left.mpr (affGe_0_subset (Set.singleton_subset_iff.mpr hue)
      h0t hfinE)
  · have hint : ({u} : Set V3) ∩ {v, w} = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_insert_iff,
        Set.mem_empty_iff_false]
      constructor
      · rintro ⟨h1, h2⟩
        subst h1
        exact hue h2
      · rintro hz
        exact hz.elim
    rw [hint, affGe_0_empty]
    ext y
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hy1, hy2⟩
      by_contra hy0
      obtain ⟨t, ht0, hyt⟩ := (affGe_0_1_char u y).1 hy1
      have ht : 0 < t := by
        rcases lt_or_eq_of_le ht0 with h | h
        · exact h
        · rw [← h, zero_smul] at hyt
          exact absurd hyt hy0
      obtain ⟨t1, t2, ht1, ht2, hyt2⟩ := (affGe_0_2_char hvne hwne hvw y).1 hy2
      have hEq : t • u = t1 • v + t2 • w := by rw [← hyt2, ← hyt]
      have hcone : u ∈ affGe {0} ({v, w} : Set V3) := by
        refine (affGe_0_2_char hvne hwne hvw u).2 ⟨t1 / t, t2 / t,
          div_nonneg ht1 ht0, div_nonneg ht2 ht0, ?_⟩
        have hEq2 : u = t⁻¹ • (t1 • v + t2 • w) := by
          rw [← hEq, inv_smul_smul₀ ht.ne']
        rw [hEq2, smul_add, smul_smul, smul_smul]
        have hc1 : t⁻¹ * t1 = t1 / t := by field_simp
        have hc2 : t⁻¹ * t2 = t2 / t := by field_simp
        rw [hc1, hc2]
      exact LEMMA_3_POINTS_FINAL hcone (hann hv) (hann hw) (hann hu) hd
        (hpack.dist_ge_two hv hu fun h => hue (by rw [← h]; simp))
        (hpack.dist_ge_two hw hu fun h => hue (by rw [← h]; simp))
    · rintro rfl
      exact ⟨(affGe_0_1_char u 0).2 ⟨0, le_refl 0, by simp⟩,
        (affGe_0_2_char hvne hwne hvw 0).2 ⟨0, 0, le_refl 0, le_refl 0, by simp⟩⟩

/-! ## `ESTD_fan0`, `ESTD_fan1`, `ESTD_fan2`, and `ESTD_fan6` (`CKQOWSA.hl:29-79`) -/

/--
Flyspeck references: `ESTD_fan0`, CKQOWSA.hl:29-42, `⋃₀ (ESTD V) ⊆ V`, `ESTD V`.
Two points each.
-/
theorem ESTD_fan0 (V : Set V3) : (⋃₀ ESTD V) ⊆ V ∧ Graph (ESTD V) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨e, he, hxe⟩ := hx
    obtain ⟨v, w, rfl, hv, hw, -, -⟩ := mem_ESTD.1 he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxe
    rcases hxe with rfl | rfl
    · exact hv
    · exact hw
  · intro e he
    obtain ⟨v, w, rfl, -, -, hvw, -⟩ := mem_ESTD.1 he
    have hfin : ({v, w} : Set V3).Finite := Set.toFinite _
    refine ⟨hfin, ?_⟩
    have hE : hfin.toFinset = ({v, w} : Finset V3) := by
      ext z
      simp
    rw [hE]
    simp [hvw]

/--
Flyspeck references: `ESTD_fan1`, CKQOWSA.hl:47-62, `fan1`.
HOL by `Pack2.KIUMVTC` (pacing with ball); reuse here
`Kepler.Packing.finite_inter_ball` (Statement.lean: 46-47, volume count of the same facts)
proof;backingAuto1 and PackingAuto2 for `Pack2.KIUMVTC` twin
`Kepler.Text.saturated` declared that it was in conflict and could not be closed.
-/
theorem ESTD_fan1 (V : Set V3) (hann : V ⊆ ballAnnulus) (hpack : Packing V)
    (hne : V ≠ ∅) : fan1 0 V (ESTD V) := by
  have hsub : V ⊆ Metric.ball (0 : V3) 4 := by
    intro v hv
    obtain ⟨-, hup⟩ := inBallAnnulus (hann hv)
    rw [Metric.mem_ball, dist_zero_right]
    have h252 := two_h0
    linarith
  have hfin0 : (V ∩ Metric.ball (0 : V3) 4).Finite := hpack.finite_inter_ball 4
  have hveq : V ∩ Metric.ball (0 : V3) 4 = V := by
    ext z
    exact ⟨fun h => h.1, fun h => ⟨h, hsub h⟩⟩
  have hfin : V.Finite := by rw [← hveq]; exact hfin0
  exact ⟨hfin, hne⟩

/--
HOL `ESTD_fan2` (CKQOWSA.hl:68-74): `0 ∉ V` (annulus lower bound).
-/
theorem ESTD_fan2 (V : Set V3) (hann : V ⊆ ballAnnulus) : fan2 0 V (ESTD V) := by
  intro h0
  obtain ⟨h2, -⟩ := inBallAnnulus (hann h0)
  norm_num at h2

/--
HOL `ESTD_fan6` (CKQOWSA.hl:79-88): FAN6 for each ESD border and origin.
`estd_non_collinear_lemma` (§ 2, CKQOWSA_4.hl:45).
-/
theorem ESTD_fan6 (V : Set V3) (hann : V ⊆ ballAnnulus) (hpack : Packing V) :
    fan6 0 V (ESTD V) := by
  intro e he
  obtain ⟨v, w, rfl, hv, hw, hvw, hd⟩ := mem_ESTD.1 he
  exact estd_non_collinear_lemma (hann hv) (hann hw) (hpack.dist_ge_two hv hw hvw) hd

/-! ## Four-Point Case of `fan7` (`CKQOWSA.hl:282-506`) -/

/--
HOL `fan7_4_1_cases` (CKQOWSA.hl:404-434): a pure grouping classification at a point.
-/
theorem fan7_4_1_cases {v w v' w' : V3} (hvw : v ≠ w) (hv'w' : v' ≠ w')
    (hp : ∃ p, ({v, w} : Set V3) ∩ {v', w'} = {p}) :
    (v = v' ∧ w ≠ w') ∨ (v = w' ∧ w ≠ v') ∨ (w = v' ∧ v ≠ w') ∨ (w = w' ∧ v ≠ v') := by
  obtain ⟨p, hp⟩ := hp
  have key : ∀ z : V3, z ∈ ({v, w} : Set V3) → z ∈ ({v', w'} : Set V3) → z = p := by
    intro z hz1 hz2
    have hz : z ∈ ({v, w} : Set V3) ∩ {v', w'} := ⟨hz1, hz2⟩
    rw [hp] at hz
    simpa using hz
  have hpv : p = v ∨ p = w := by
    have h : p ∈ ({v, w} : Set V3) ∩ {v', w'} := by rw [hp]; simp
    simpa using h.1
  have hpv' : p = v' ∨ p = w' := by
    have h : p ∈ ({v, w} : Set V3) ∩ {v', w'} := by rw [hp]; simp
    simpa using h.2
  rcases hpv with rfl | rfl <;> rcases hpv' with rfl | rfl
  · exact Or.inl ⟨rfl, fun hww => hvw (key w (by simp) (by simp [hww])).symm⟩
  · exact Or.inr (Or.inl ⟨rfl, fun hwv' => hvw (key w (by simp) (by simp [hwv'])).symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, fun hvw' => hvw (key v (by simp) (by simp [hvw']))⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, fun hvv' => hvw (key v (by simp) (by simp [hvv']))⟩))

/--
HOL `fan7_4_1_one_case` (CKQOWSA.hl:297-400): both points (`v1 = v2`)
Distribution law, assuming it corresponds to HOL article by article (`~(v1 = v3)`, `~(v2 = v4)`,
`~(v3 = v4)`)
Flyspeck references: `LEMMA_3_POINTS_FINAL`.
t2' = 0 Degradation (: 332-338: 367-372) + coefficients are more broadly grouped into three cores (:
340-363: 375-396).
-/
theorem fan7_4_1_one_case (V : Set V3) (hann : V ⊆ ballAnnulus) (hpack : Packing V)
    {v1 v2 v3 v4 : V3} (hv1 : v1 ∈ V) (hv2 : v2 ∈ V) (hv3 : v3 ∈ V) (hv4 : v4 ∈ V)
    (h13 : v1 ≠ v3) (h24 : v2 ≠ v4) (h12 : v1 = v2) (h34 : v3 ≠ v4)
    (hd13 : dist v1 v3 ≤ 2 * h0) (hd24 : dist v2 v4 ≤ 2 * h0) :
    affGe {0} ({v1, v3} : Set V3) ∩ affGe {0} ({v2, v4} : Set V3)
      = affGe {0} (({v1, v3} : Set V3) ∩ {v2, v4}) := by
  rcases h12 with rfl
  obtain ⟨ha1, -⟩ := inBallAnnulus (hann hv1)
  obtain ⟨ha3, -⟩ := inBallAnnulus (hann hv3)
  obtain ⟨ha4, -⟩ := inBallAnnulus (hann hv4)
  have hv1n : v1 ≠ 0 := by
    intro h
    rw [h, norm_zero] at ha1
    norm_num at ha1
  have hv3n : v3 ≠ 0 := by
    intro h
    rw [h, norm_zero] at ha3
    norm_num at ha3
  have hv4n : v4 ≠ 0 := by
    intro h
    rw [h, norm_zero] at ha4
    norm_num at ha4
  have hint : ({v1, v3} : Set V3) ∩ {v1, v4} = {v1} := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨(h1 | h1), (h2 | h2)⟩
      · exact h1
      · exact h1
      · exact h2
      · exact absurd (h1.symm.trans h2) h34
    · intro hz
      rw [hz]
      exact ⟨Or.inl rfl, Or.inl rfl⟩
  rw [hint]
  ext y
  simp only [Set.mem_inter_iff]
  constructor
  · rintro ⟨hy1, hy2⟩
    obtain ⟨t1, t2, ht1, ht2, hyt1⟩ := (affGe_0_2_char hv1n hv3n h13 y).1 hy1
    obtain ⟨t1', t2', ht1', ht2', hyt2⟩ := (affGe_0_2_char hv1n hv4n h24 y).1 hy2
    have hEq : t1 • v1 + t2 • v3 = t1' • v1 + t2' • v4 := by rw [← hyt1, ← hyt2]
    by_cases ht20 : t2 = 0
    · exact (affGe_0_1_char v1 y).2 ⟨t1, ht1, by rw [hyt1, ht20]; simp⟩
    · rcases le_or_gt t1 t1' with hle | hlt
      · exfalso
        have ht2p : (0:ℝ) < t2 := lt_of_le_of_ne ht2 (Ne.symm ht20)
        have h3cone : v3 ∈ affGe {0} ({v1, v4} : Set V3) := by
          refine (affGe_0_2_char hv1n hv4n h24 v3).2 ⟨t2⁻¹ * (t1' - t1), t2⁻¹ * t2',
            mul_nonneg (le_of_lt (inv_pos.2 ht2p)) (by linarith),
            mul_nonneg (le_of_lt (inv_pos.2 ht2p)) ht2', ?_⟩
          have h5 : t2 • v3 = (t1' - t1) • v1 + t2' • v4 := by
            calc t2 • v3 = -(t1 • v1) + (t1' • v1 + t2' • v4) := by rw [← hEq]; abel
              _ = (t1' • v1 - t1 • v1) + t2' • v4 := by abel
              _ = (t1' - t1) • v1 + t2' • v4 := by rw [sub_smul]
          have hEq2 : v3 = t2⁻¹ • ((t1' - t1) • v1 + t2' • v4) := by
            rw [← h5, inv_smul_smul₀ ht20]
          rw [hEq2, smul_add, smul_smul, smul_smul]
        exact LEMMA_3_POINTS_FINAL h3cone (hann hv1) (hann hv4) (hann hv3) hd24
          (hpack.dist_ge_two hv1 hv3 h13)
          (hpack.dist_ge_two hv4 hv3 (fun h => h34 h.symm))
      · by_cases ht20' : t2' = 0
        · exact (affGe_0_1_char v1 y).2 ⟨t1', ht1', by rw [hyt2, ht20']; simp⟩
        · exfalso
          have ht2p' : (0:ℝ) < t2' := lt_of_le_of_ne ht2' (Ne.symm ht20')
          have h4cone : v4 ∈ affGe {0} ({v1, v3} : Set V3) := by
            refine (affGe_0_2_char hv1n hv3n h13 v4).2 ⟨t2'⁻¹ * (t1 - t1'), t2'⁻¹ * t2,
              mul_nonneg (le_of_lt (inv_pos.2 ht2p')) (by linarith),
              mul_nonneg (le_of_lt (inv_pos.2 ht2p')) ht2, ?_⟩
            have h5 : t2' • v4 = (t1 - t1') • v1 + t2 • v3 := by
              calc t2' • v4 = -(t1' • v1) + (t1 • v1 + t2 • v3) := by rw [hEq]; abel
                _ = (t1 • v1 - t1' • v1) + t2 • v3 := by abel
                _ = (t1 - t1') • v1 + t2 • v3 := by rw [sub_smul]
            have hEq2 : v4 = t2'⁻¹ • ((t1 - t1') • v1 + t2 • v3) := by
              rw [← h5, inv_smul_smul₀ ht20']
            rw [hEq2, smul_add, smul_smul, smul_smul]
          exact LEMMA_3_POINTS_FINAL h4cone (hann hv1) (hann hv3) (hann hv4) hd13
            (hpack.dist_ge_two hv1 hv4 h24)
            (hpack.dist_ge_two hv3 hv4 h34)
  · intro hy
    obtain ⟨t, ht, hyt⟩ := (affGe_0_1_char v1 y).1 hy
    exact ⟨(affGe_0_2_char hv1n hv3n h13 y).2 ⟨t, 0, ht, le_refl 0, by rw [hyt]; simp⟩,
      (affGe_0_2_char hv1n hv4n h24 y).2 ⟨t, 0, ht, le_refl 0, by rw [hyt]; simp⟩⟩

/--
HOL `fan7_4_1` (CKQOWSA.hl:439-473): On both sides of a point. Press.
`fan7_4_1_cases`'s four-way classification application for `fan7_4_1_one_case` (`PER_SET2`
conversion)
`Set.pair_comm`.
-/
theorem fan7_4_1 (V : Set V3) (hann : V ⊆ ballAnnulus) (hpack : Packing V)
    {e1 e2 : Set V3} (he1 : e1 ∈ ESTD V) (he2 : e2 ∈ ESTD V)
    (hp : ∃ p, e1 ∩ e2 = {p}) :
    affGe {0} e1 ∩ affGe {0} e2 = affGe {0} (e1 ∩ e2) := by
  obtain ⟨v, w, rfl, hv, hw, hvw, hd⟩ := mem_ESTD.1 he1
  obtain ⟨v', w', rfl, hv', hw', hv'w', hd'⟩ := mem_ESTD.1 he2
  obtain ⟨p, hp⟩ := hp
  rcases fan7_4_1_cases hvw hv'w' ⟨p, hp⟩ with
    (⟨hvv', hww'⟩ | ⟨hvw', hwv'⟩ | ⟨hwv', hvw'⟩ | ⟨hww', hvv'⟩)
  · exact fan7_4_1_one_case V hann hpack (v1 := v) (v2 := v') (v3 := w) (v4 := w')
      hv hv' hw hw' hvw hv'w' hvv' hww' hd hd'
  · have h := fan7_4_1_one_case V hann hpack (v1 := v) (v2 := w') (v3 := w) (v4 := v')
      hv hw' hw hv' hvw hv'w'.symm hvw' hwv' hd
      (by rw [dist_comm w' v']; exact hd')
    rw [Set.pair_comm v' w']
    exact h
  · have h := fan7_4_1_one_case V hann hpack (v1 := w) (v2 := v') (v3 := v) (v4 := w')
      hw hv' hv hw' hvw.symm hv'w' hwv' hvw'
      (by rw [dist_comm w v]; exact hd) hd'
    rw [Set.pair_comm v w]
    exact h
  · have h := fan7_4_1_one_case V hann hpack (v1 := w) (v2 := w') (v3 := v) (v4 := v')
      hw hw' hv hv' hvw.symm hv'w'.symm hww' hvv'
      (by rw [dist_comm w v]; exact hd) (by rw [dist_comm w' v']; exact hd')
    rw [Set.pair_comm v w, Set.pair_comm v' w']
    exact h

/--
HOL `fan7_4_0` (CKQOWSA.hl:282-293): The division of rules (converted as <unk>) that do not
intersect.
Directly applies `LEMMA_4_POINTS_FINAL` (HOL :289 same).
-/
theorem fan7_4_0 (V : Set V3) (hann : V ⊆ ballAnnulus) (hpack : Packing V)
    {e1 e2 : Set V3} (he1 : e1 ∈ ESTD V) (he2 : e2 ∈ ESTD V) (hdisj : e1 ∩ e2 = ∅) :
    affGe {0} e1 ∩ affGe {0} e2 = affGe {0} (e1 ∩ e2) := by
  rw [hdisj, affGe_0_empty]
  obtain ⟨v1, v3, rfl, hv1, hv3, h13, hd13l⟩ := mem_ESTD.1 he1
  obtain ⟨v2, v4, rfl, hv2, hv4, h24, hd24l⟩ := mem_ESTD.1 he2
  have hmem : ∀ z : V3, z ∈ ({v1, v3} : Set V3) → z ∈ ({v2, v4} : Set V3) → False := by
    intro z hz1 hz2
    have hz : z ∈ ({v1, v3} : Set V3) ∩ {v2, v4} := ⟨hz1, hz2⟩
    rw [hdisj] at hz
    exact hz
  exact LEMMA_4_POINTS_FINAL (hann hv1) (hann hv2) (hann hv3) (hann hv4) hd13l hd24l
    (hpack.dist_ge_two hv1 hv2 fun h => hmem v1 (by simp) (by simp [h]))
    (hpack.dist_ge_two hv1 hv4 fun h => hmem v1 (by simp) (by simp [h]))
    (hpack.dist_ge_two hv2 hv3 fun h => hmem v3 (by simp) (by simp [h.symm]))
    (hpack.dist_ge_two hv3 hv4 fun h => hmem v3 (by simp) (by simp [h]))
    (hpack.dist_ge_two hv1 hv3 h13)
    (hpack.dist_ge_two hv2 hv4 h24)

/-! ## Assembly: `ESTD_fan7` and `CKQOWSA` (`CKQOWSA.hl:511-577`) -/

/--
HOL `ESTD_fan7` (CKQOWSA.hl:511-569): `fan7 (vec 0, V, ESTD V)`. Side x side
The situation is divided according to the empty/single point/similar three branches (HOL with
`HAS_SIZE n, n ≤ 2`).
-/
theorem ESTD_fan7 (V : Set V3) (hann : V ⊆ ballAnnulus) (hpack : Packing V) :
    fan7 0 V (ESTD V) := by
  intro e1 he1 e2 he2
  rcases (Set.mem_union _ _ _).1 he1 with he1 | ⟨u, hu, rfl⟩
  · rcases (Set.mem_union _ _ _).1 he2 with he2 | ⟨u', hu', rfl⟩
    · -- Side x side
      obtain ⟨v, w, rfl, hv, hw, hvw, hd⟩ := mem_ESTD.1 he1
      obtain ⟨v', w', rfl, hv', hw', hv'w', hd'⟩ := mem_ESTD.1 he2
      have hvin : v ∈ ({v', w'} : Set V3) ∨ v ∉ ({v', w'} : Set V3) := Classical.em _
      have hwin : w ∈ ({v', w'} : Set V3) ∨ w ∉ ({v', w'} : Set V3) := Classical.em _
      rcases hvin with hvin | hvin
      · rcases hwin with hwin | hwin
        · -- v, w are all e2 e1 = e2
          have hv2e : v = v' ∨ v = w' := by simpa using hvin
          have hw2e : w = v' ∨ w = w' := by simpa using hwin
          have hsub : ({v, w} : Set V3) ⊆ {v', w'} := by
            intro z hz
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
            rcases hz with h | h
            · rw [h]; exact hv2e
            · rw [h]; exact hw2e
          have hc1 : ({v, w} : Set V3).ncard = 2 := Set.ncard_pair hvw
          have hc2 : ({v', w'} : Set V3).ncard = 2 := Set.ncard_pair hv'w'
          have heq : ({v, w} : Set V3) = {v', w'} :=
            Set.eq_of_subset_of_ncard_le hsub (hc2.trans hc1.symm).le
              (Set.toFinite ({v', w'} : Set V3))
          rw [heq]
          simp only [Set.inter_self]
        · -- =v}
          have hw2n : ¬ (w = v' ∨ w = w') := fun h => hwin (by simpa using h)
          have hint : ({v, w} : Set V3) ∩ {v', w'} = {v} := by
            ext z
            simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor
            · rintro ⟨(h1 | h1), (h2 | h2)⟩
              · exact h1
              · exact h1
              · exact absurd (Or.inl (h1.symm.trans h2)) hw2n
              · exact absurd (Or.inr (h1.symm.trans h2)) hw2n
            · rintro hz
              have hzv : z = v := hz
              rw [hzv]
              exact ⟨Or.inl rfl, by simpa using hvin⟩
          exact fan7_4_1 V hann hpack he1 he2 ⟨v, hint⟩
      · rcases hwin with hwin | hwin
        · -- =w}
          have hv2n : ¬ (v = v' ∨ v = w') := fun h => hvin (by simpa using h)
          have hw2e : w = v' ∨ w = w' := by simpa using hwin
          have hint : ({v, w} : Set V3) ∩ {v', w'} = {w} := by
            ext z
            simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor
            · rintro ⟨(h1 | h1), (h2 | h2)⟩
              · exact absurd (Or.inl (h1.symm.trans h2)) hv2n
              · exact absurd (Or.inr (h1.symm.trans h2)) hv2n
              · exact h1
              · exact h1
            · rintro hz
              have hzw : z = w := hz
              rw [hzw]
              exact ⟨Or.inr rfl, hw2e⟩
          exact fan7_4_1 V hann hpack he1 he2 ⟨w, hint⟩
        · -- Submitted = <unk>
          have hv2n : ¬ (v = v' ∨ v = w') := fun h => hvin (by simpa using h)
          have hw2n : ¬ (w = v' ∨ w = w') := fun h => hwin (by simpa using h)
          have hint : ({v, w} : Set V3) ∩ {v', w'} = ∅ := by
            ext z
            simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
              Set.mem_empty_iff_false]
            constructor
            · rintro ⟨(h1 | h1), (h2 | h2)⟩
              · exact absurd (Or.inl (h1.symm.trans h2)) hv2n
              · exact absurd (Or.inr (h1.symm.trans h2)) hv2n
              · exact absurd (Or.inl (h1.symm.trans h2)) hw2n
              · exact absurd (Or.inr (h1.symm.trans h2)) hw2n
            · rintro hz
              exact hz.elim
          exact fan7_4_0 V hann hpack he1 he2 hint
    · -- side x single dot: fan7_3 transposition (HOL: INTER_ACI)
      have h := fan7_3 V hann hpack u' hu' e1 he1
      rw [Set.inter_comm (affGe {0} e1) (affGe {0} ({u'} : Set V3)),
        Set.inter_comm e1 ({u'} : Set V3)]
      exact h
  · rcases (Set.mem_union _ _ _).1 he2 with he2 | ⟨u', hu', rfl⟩
    · -- Single point x Edge: fan7_3 (HOL : 562-564)
      exact fan7_3 V hann hpack u hu e2 he2
    · -- Single point x Single point: fan7_2 (HOL : 566-568)
      exact fan7_2 V hann hpack u u' hu hu'

/--
Flyspeck references: `CKQOWSA`, CKQOWSA.hl:574-577, `(V, ESTD V)`.
-/
theorem CKQOWSA (V : Set V3) (hann : V ⊆ ballAnnulus) (hpack : Packing V)
    (hne : V ≠ ∅) : FAN 0 V (ESTD V) :=
  ⟨(ESTD_fan0 V).1, (ESTD_fan0 V).2, ESTD_fan1 V hann hpack hne, ESTD_fan2 V hann,
    ESTD_fan6 V hann hpack, ESTD_fan7 V hann hpack⟩

/--
PHL`CONTRAVENING_FAN`'s RAN kernel (= `Kepler.Text.TameLp)
.contravening_fanTl` debt carrying point, CKQOWSA contravening interface).
Flyspeck references: `Contravening V`, `hpack = hc.1`.
`hann = hc.2.1`;`hne` by `V.ncard = 13 ∨ V.ncard = 14 ∨ V.ncard = 15`
(join item 5; ncard 13 > 0 excludes empty set) or `scriptL V > 12` gets it.
-/
theorem contraveningFanTl (V : Set V3) (hpack : Packing V) (hann : V ⊆ ballAnnulus)
    (hne : V ≠ ∅) : FAN 0 V (ESTD V) :=
  CKQOWSA V hann hpack hne


end Kepler.Text.ContraFan
end
