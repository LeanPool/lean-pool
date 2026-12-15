/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.PlanarSeed

/-! A quantitative loss in projection coverage for the part of a finite
planar barrier lying away from a normalized convex body. The missing angles
are obtained from the nearest-point variational inequality. -/

@[expose] public section

namespace OpaqueSets

open PlanarOpaqueSets MeasureTheory Set
open scoped ENNReal BigOperators InnerProductSpace

/-- Every point at least 4ζ from a convex body of diameter at most 4
misses its projections on an open interval of normal angles of length ζ. -/
theorem missing_arc_of_distance {K : Set (Space 2)} (hK : IsCompact K) (hn : K.Nonempty)
    (hc : Convex ℝ K) (hdiam : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 4)
    {ζ : ℝ} (hz : 0 < ζ) (hz1 : ζ ≤ 1) (p : Space 2) (hfar : ∀ x ∈ K, 4 * ζ ≤ dist p x) :
    ∃ α₀ : ℝ, ∀ α ∈ Ioo (α₀ - ζ / 2) (α₀ + ζ / 2), proj α p ∉ proj α '' K := by
  obtain ⟨y, hy, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hn hK.isComplete hc p
  have hnormal := (norm_eq_iInf_iff_real_inner_le_zero hc hy).mp hmin
  let s : Seg := ⟨y, p⟩
  let d := dist p y
  have hd : 4 * ζ ≤ d := hfar y hy
  have hpos : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hv : p - y = d • dirVec s.angle := by
    have hlen : s.len = d := dist_comm _ _
    have h0 := s.diff_zero_eq_len_mul_cos
    have h1 := s.diff_one_eq_len_mul_sin
    rw [hlen] at h0 h1
    ext i
    fin_cases i
    · exact h0
    · exact h1
  have hpy : proj s.angle (p - y) = d := by
    rw [hv, proj_smul, proj_eq_inner, real_inner_self_eq_norm_sq, norm_dirVec]
    ring
  refine ⟨s.angle,?_⟩
  intro α hα
  rintro ⟨q, hq, he⟩
  have hs := hnormal q hq
  rw [hv, real_inner_smul_left, real_inner_comm (q - y) (dirVec s.angle)] at hs
  have hs' : proj s.angle (q - y) ≤ 0 := by
    rw [proj_eq_inner]
    exact nonpos_of_mul_nonpos_right hs hpos
  have hgap : d ≤ proj s.angle (p - q) := by
    rw [proj_sub] at hpy hs' ⊢
    linarith
  have hchange := (abs_le.mp (abs_proj_sub_le α s.angle (p - q))).1
  have hzero : proj α (p - q) = 0 := by rw [proj_sub, he, sub_self]
  rw [hzero, zero_sub] at hchange
  have hangle : |α - s.angle| < ζ / 2 := (abs_lt.mpr ⟨by linarith [hα.1], by linarith [hα.2]⟩)
  have hnorm : ‖p - q‖ ≤ d + 4 := by
    rw [← dist_eq_norm]
    exact (dist_triangle p y q).trans (add_le_add_right (hdiam y hy q hq) d)
  have hlt : ‖p - q‖ * |α - s.angle| < (d + 4) * (ζ / 2) :=
    (mul_le_mul_of_nonneg_right hnorm (abs_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left hangle (by linarith))
  have hsmall := mul_le_mul_of_nonneg_left hz1 hpos.le
  nlinarith

/-- Exterior segments lose a fixed fraction of the full Crofton projection
integral. Only distances to the body are required of their interior points. -/
theorem exterior_projection_loss {K : Set (Space 2)} (hK : IsCompact K) (hn : K.Nonempty)
    (hc : Convex ℝ K) (hdiam : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 4)
    {ζ : ℝ} (hz : 0 < ζ) (hz1 : ζ ≤ 1) (F : List Seg)
    (hfar : ∀ s ∈ F, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ x ∈ K, 4 * ζ ≤ dist (s.pt u) x) :
    (∫⁻ α in Icc (0 : ℝ) Real.pi, volume (unionProj F α ∩ proj α '' K)) ≤
       ENNReal.ofReal (2 * Real.cos (ζ / 2) * totalLen F) := by
  apply lintegral_unionProj_inter_compact_le hK hz.le (by linarith [Real.pi_gt_three]) F
  exact fun s hs u hu => missing_arc_of_distance hK hn hc hdiam hz hz1 (s.pt u) (hfar s hs u hu)

/-- The all-line condition supplies every projected offset of a finite barrier. -/
theorem BlocksLines.listAlmostOpaque {K : Set (Space 2)} {F : List Seg}
    (hop : BlocksLines K (⋃ s ∈ F, s.toSet)) : AlmostOpaque K F 0 := by
  intro α
  have hcov : proj α '' K ⊆ unionProj F α := by
    rintro t ⟨p, hp, hpt⟩
    obtain ⟨q, hq, hqt⟩ := hop.tanakaOpaque α t ⟨p, hp, hpt⟩
    obtain ⟨s, hs, hqs⟩ := mem_iUnion₂.mp hq
    exact mem_iUnion₂.mpr ⟨s, hs, (s.proj_image_toSet α).le ⟨q, hqs, hqt⟩⟩
  simp [Set.sdiff_eq_empty.mpr hcov]

/-- Outside-waste bound in terms of the exact angular target width.
The two lists are actual pieces of the opaque barrier. -/
theorem exterior_list_waste {K : Set (Space 2)} (hK : IsCompact K) (hn : K.Nonempty)
    (hc : Convex ℝ K) (hdiam : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 4)
    {ζ : ℝ} (hz : 0 < ζ) (hz1 : ζ ≤ 1) (I O : List Seg)
    (hop : BlocksLines K (⋃ s ∈ I ++ O, s.toSet))
    (hfar : ∀ s ∈ O, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ x ∈ K, 4 * ζ ≤ dist (s.pt u) x) :
    (∫⁻ α in Icc (0 : ℝ) Real.pi, volume (proj α '' K)).toReal / 2 +
      (1 - Real.cos (ζ / 2)) * totalLen O ≤ totalLen (I ++ O) := by
  have hop' := hop.listAlmostOpaque
  have hpk := ENNReal.ofReal_toReal_le (a := ∫⁻ α in Icc (0 : ℝ) Real.pi, volume (proj α '' K))
  have h := crofton_disjoint_intervals_waste hop' (le_refl _)
    (Real.cos_nonneg_of_mem_Icc (x := ζ / 2) ⟨by linarith [Real.pi_pos], by linarith
      [Real.pi_gt_three]⟩)
    (fun α => (unionProj_append I O α).le) (totalLen_append I O).symm hpk
    (exterior_projection_loss hK hn hc hdiam hz hz1 O hfar) []
    (by simp) (by simp) (by simp) (by simp) (by simp)
  simp only [mul_zero, sub_zero, List.map_nil, List.sum_nil, add_zero] at h
  linarith

end OpaqueSets
