/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Strip.Defs
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.MetricSpace.Bounded
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Labels.Geometry
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.Linarith

/-! # Exterior extensions of strip paths for the planar obstruction -/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric
open IsotropicVariance.Paper.Proofs.Labels

namespace FPPFluctuations.Strip

private theorem top_abs_lon_le (x y : Pt 1) : |Pt.lon x - Pt.lon y| ≤ dist x y := by
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) dist_nonneg two_ne_zero).mp
  rw [sq_abs, dist_sq_eq_lon_tr]
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem top_mk_eta (x : Pt 1) : Pt.mk (Pt.lon x) (Pt.tr x) = x := rfl

private theorem top_distance_mk_le (p x : Pt 1) (t : ℝ)
    (ht : |t - Pt.lon p| ≤ |Pt.lon x - Pt.lon p|) :
    dist (Pt.mk t (Pt.tr x)) p ≤ dist x p := by
  apply (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).mp
  rw [dist_sq_eq_lon_tr, dist_sq_eq_lon_tr]
  change (t - Pt.lon p) ^ 2 + ‖Pt.tr x - Pt.tr p‖ ^ 2 ≤
    (Pt.lon x - Pt.lon p) ^ 2 + ‖Pt.tr x - Pt.tr p‖ ^ 2
  rw [← sq_abs (t - Pt.lon p), ← sq_abs (Pt.lon x - Pt.lon p)]
  exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) ht 2) le_rfl

private def topHorizontal (J : Set ℝ) (y : EuclideanSpace ℝ (Fin 1)) : Set (Pt 1) :=
  (fun t => Pt.mk t y) '' J

private theorem top_horizontal_pathConnected {J : Set ℝ} (hJ : IsPathConnected J)
    (y : EuclideanSpace ℝ (Fin 1)) : IsPathConnected (topHorizontal J y) := by
  apply hJ.image'
  exact ((WithLp.prod_continuous_toLp 2 ℝ (EuclideanSpace ℝ (Fin 1))).comp
    (continuous_id.prodMk continuous_const)).continuousOn

private theorem top_horizontal_left_unbounded (L : ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    ¬ Bornology.IsBounded (topHorizontal (Iic L) y) := by
  intro h
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_ball (Pt.mk L y)).mp h
  let t := L - (|R| + 1)
  have ht : t ≤ L := by dsimp [t]; linarith only [abs_nonneg R]
  have hd := (top_abs_lon_le (Pt.mk t y) (Pt.mk L y)).trans_lt
    (mem_ball.mp (hR ⟨t, ht, rfl⟩))
  change |t - L| < R at hd
  have hh := neg_le_abs (t - L)
  dsimp [t] at hh
  linarith only [hh, hd, le_abs_self R]

private def topVertical (L : ℝ) : Set (Pt 1) := range (Pt.mk L)

private theorem top_vertical_pathConnected (L : ℝ) : IsPathConnected (topVertical L) :=
  isPathConnected_range ((WithLp.prod_continuous_toLp 2 ℝ (EuclideanSpace ℝ (Fin 1))).comp
    (continuous_const.prodMk continuous_id))

private theorem top_vertical_unbounded (L : ℝ) : ¬ Bornology.IsBounded (topVertical L) := by
  intro h
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_ball (pt L 0)).mp h
  have hd := (abs_tr_sub_le_dist (pt L (|R| + 1)) (pt L 0) 0).trans_lt
    (mem_ball.mp (hR ⟨EuclideanSpace.single 0 (|R| + 1), rfl⟩))
  have he (r : ℝ) : Pt.tr (pt L r) 0 = r := by simp [Pt.tr, pt, Pt.mk]
  rw [he, he, sub_zero, abs_of_nonneg (by positivity)] at hd
  linarith only [hd, le_abs_self R]

/-- Extend two paths from the same left source by a horizontal ray. -/
theorem top_extend_left {n R a : ℝ} {p q : Pt 1} {P Q : Set (Pt 1)}
    (hp : p ∈ strip n) (hq : q ∈ strip n) (hP : IsPathConnected P) (hQ : IsPathConnected Q)
    (haP : pt 0 a ∈ P) (haQ : pt 0 a ∈ Q)
    (hPq : Disjoint P (closedBall q R)) (hQp : Disjoint Q (closedBall p R)) :
    ∃ B S T : Set (Pt 1), IsPathConnected B ∧ ¬ Bornology.IsBounded B ∧
      B ⊆ S ∧ B ⊆ T ∧ IsPathConnected S ∧ IsPathConnected T ∧
      Disjoint S (closedBall q R) ∧ Disjoint T (closedBall p R) ∧
      P ⊆ S ∧ Q ⊆ T ∧
      (∀ x ∈ S, x ∈ P ∨ Pt.lon x < 0 ∧ Pt.tr x = Pt.tr (pt 0 a)) ∧
      (∀ x ∈ T, x ∈ Q ∨ Pt.lon x < 0 ∧ Pt.tr x = Pt.tr (pt 0 a)) := by
  let y := Pt.tr (pt 0 a)
  let H := topHorizontal (Iic 0) y
  let B := topHorizontal (Iic (-1)) y
  have hBH : B ⊆ H := image_mono (Iic_subset_Iic.mpr (by norm_num))
  have haH : pt 0 a ∈ H := ⟨0, le_rfl, top_mk_eta (pt 0 a)⟩
  have hH := top_horizontal_pathConnected ((convex_Iic (0 : ℝ)).isPathConnected ⟨0, le_rfl⟩) y
  have hB := top_horizontal_pathConnected
    ((convex_Iic (-1 : ℝ)).isPathConnected ⟨-1, le_rfl⟩) y
  have havoid (z : Pt 1) (hz : z ∈ strip n) (ha : pt 0 a ∉ closedBall z R) :
      Disjoint H (closedBall z R) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨t, ht, rfl⟩ htz
    apply ha
    have hz₀ : 0 ≤ Pt.lon z := hz.1
    have ht₀ : t ≤ 0 := ht
    have hd := top_distance_mk_le z (Pt.mk t y) 0 (by
      change |0 - Pt.lon z| ≤ |t - Pt.lon z|
      rw [abs_of_nonpos (by linarith : 0 - Pt.lon z ≤ 0),
        abs_of_nonpos (by linarith : t - Pt.lon z ≤ 0)]
      linarith only [ht₀])
    exact mem_closedBall.mpr (hd.trans (mem_closedBall.mp htz))
  have hside {U : Set (Pt 1)} (haU : pt 0 a ∈ U) (x : Pt 1) (hx : x ∈ U ∪ H) :
      x ∈ U ∨ Pt.lon x < 0 ∧ Pt.tr x = Pt.tr (pt 0 a) := by
    rcases hx with hx | ⟨t, ht, rfl⟩
    · exact Or.inl hx
    · rcases (show t ≤ 0 from ht).lt_or_eq with ht' | rfl
      · exact Or.inr ⟨ht', rfl⟩
      · exact Or.inl haU
  refine ⟨B, P ∪ H, Q ∪ H, hB, top_horizontal_left_unbounded _ _, hBH.trans subset_union_right,
    hBH.trans subset_union_right, hP.union hH ⟨_, haP, haH⟩, hQ.union hH ⟨_, haQ, haH⟩,
    ?_, ?_, subset_union_left, subset_union_left, hside haP, hside haQ⟩
  · exact disjoint_union_left.mpr ⟨hPq, havoid q hq (Set.disjoint_left.mp hPq haP)⟩
  · exact disjoint_union_left.mpr ⟨hQp, havoid p hp (Set.disjoint_left.mp hQp haQ)⟩

/-- Extend two paths from the terminal line by horizontal rays and join them on a far vertical line.
-/
theorem top_extend_right {n R : ℝ} {p q u v : Pt 1} {P Q : Set (Pt 1)}
    (hp : p ∈ strip n) (hq : q ∈ strip n) (hP : IsPathConnected P) (hQ : IsPathConnected Q)
    (hu : Pt.lon u = n) (hv : Pt.lon v = n) (huP : u ∈ P) (hvQ : v ∈ Q)
    (hPq : Disjoint P (closedBall q R)) (hQp : Disjoint Q (closedBall p R)) :
    ∃ B S T : Set (Pt 1), IsPathConnected B ∧ ¬ Bornology.IsBounded B ∧
      B ⊆ S ∧ B ⊆ T ∧ IsPathConnected S ∧ IsPathConnected T ∧
      Disjoint S (closedBall q R) ∧ Disjoint T (closedBall p R) ∧
      P ⊆ S ∧ Q ⊆ T ∧
      (∀ x ∈ S, x ∈ P ∨ n < Pt.lon x) ∧ (∀ x ∈ T, x ∈ Q ∨ n < Pt.lon x) := by
  let L := n + |R| + 1
  let B := topVertical L
  have hnL : n < L := by dsimp [L]; linarith only [abs_nonneg R]
  have hB := top_vertical_pathConnected L
  have extend (U : Set (Pt 1)) (w z : Pt 1) (hU : IsPathConnected U) (hw : Pt.lon w = n)
      (hwU : w ∈ U) (hz : z ∈ strip n) (hUz : Disjoint U (closedBall z R)) :
      ∃ V : Set (Pt 1), B ⊆ V ∧ IsPathConnected V ∧ Disjoint V (closedBall z R) ∧
        U ⊆ V ∧ (∀ x ∈ V, x ∈ U ∨ n < Pt.lon x) := by
    let H := topHorizontal (Ici n) (Pt.tr w)
    have hwH : w ∈ H := ⟨n, le_rfl, by rw [← hw]; exact top_mk_eta w⟩
    have hH := top_horizontal_pathConnected ((convex_Ici n).isPathConnected ⟨n, le_rfl⟩)
      (Pt.tr w)
    have hzₙ : Pt.lon z ≤ n := hz.2
    have hHz : Disjoint H (closedBall z R) := by
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨t, ht, rfl⟩ htz
      apply Set.disjoint_left.mp hUz hwU
      have htₙ : n ≤ t := ht
      have hd := top_distance_mk_le z (Pt.mk t (Pt.tr w)) n (by
        change |n - Pt.lon z| ≤ |t - Pt.lon z|
        rw [abs_of_nonneg (by linarith : 0 ≤ n - Pt.lon z),
          abs_of_nonneg (by linarith : 0 ≤ t - Pt.lon z)]
        linarith only [htₙ])
      change dist (Pt.mk n (Pt.tr w)) z ≤ _ at hd
      rw [← hw, top_mk_eta] at hd
      exact mem_closedBall.mpr (hd.trans (mem_closedBall.mp htz))
    have hBz : Disjoint B (closedBall z R) := by
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨y, rfl⟩ hx
      have hd := le_trans (le_abs_self _) (top_abs_lon_le (Pt.mk L y) z)
      change L - Pt.lon z ≤ dist (Pt.mk L y) z at hd
      have hR := mem_closedBall.mp hx
      dsimp [L] at hd
      linarith only [hd, hR, hzₙ, le_abs_self R]
    refine ⟨U ∪ H ∪ B, subset_union_right, ?_,
      disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hUz, hHz⟩, hBz⟩,
      subset_union_left.trans subset_union_left, ?_⟩
    · exact (hU.union hH ⟨w, hwU, hwH⟩).union hB
        ⟨Pt.mk L (Pt.tr w), Or.inr ⟨L, hnL.le, rfl⟩, mem_range_self _⟩
    · rintro x ((hx | ⟨t, ht, rfl⟩) | ⟨y, rfl⟩)
      · exact Or.inl hx
      · rcases (show n ≤ t from ht).lt_or_eq with ht' | ht'
        · exact Or.inr ht'
        · exact Or.inl (show Pt.mk t (Pt.tr w) ∈ U by rw [← ht', ← hw, top_mk_eta]; exact hwU)
      · exact Or.inr hnL
  obtain ⟨S, hBS, hS, hSq, hPS, hsideS⟩ := extend P u q hP hu huP hq hPq
  obtain ⟨T, hBT, hT, hTp, hQT, hsideT⟩ := extend Q v p hQ hv hvQ hp hQp
  exact ⟨B, S, T, hB, top_vertical_unbounded L, hBS, hBT, hS, hT, hSq, hTp, hPS, hQT,
    hsideS, hsideT⟩

end FPPFluctuations.Strip
