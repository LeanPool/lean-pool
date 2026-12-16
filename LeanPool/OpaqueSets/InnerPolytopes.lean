/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.Geometry

/-! Inner polytopes retaining a prescribed homothetic copy of a convex body. -/

@[expose] public section

namespace OpaqueSets

open Set Metric
open scoped InnerProductSpace Pointwise

/-- Take a finite net in the compact body. Every point with a full net-radius
ball around it in the body belongs to the convex hull of the net. -/
theorem inner_polytope_sandwich {d : ℕ} {K : Set (Space d)} (hK : IsCompact K)
    (hc : Convex ℝ K) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hin : closedBall (0 : Space d) r ⊆ K) :
    ∃ V : Finset (Space d), (1 - δ) • K ⊆ convexHull ℝ (V : Set (Space d)) ∧
      convexHull ℝ (V : Set (Space d)) ⊆ K := by
  classical
  let e := δ * r
  have he : 0 < e := mul_pos hδ hr
  obtain ⟨T, hTK, hT, hnet⟩ := hK.finite_cover_balls he
  let P := convexHull ℝ T
  have hpc : IsCompact P := hT.isCompact_convexHull ℝ
  have hpconv : Convex ℝ P := convex_convexHull _ _
  have net (z : Space d) (hz : z ∈ K) : ∃ v ∈ T, dist z v < e := by
    obtain ⟨v, hv, hdist⟩ := (show ∃ v, ∃ _ : v ∈ T, dist z v < e by
      simpa only [Set.mem_iUnion, Metric.mem_ball] using hnet hz)
    exact ⟨v, hv, hdist⟩
  obtain ⟨v₀, hv₀, _⟩ := net 0 (hin (mem_closedBall_self hr.le))
  have hn : P.Nonempty := ⟨v₀, subset_convexHull ℝ T hv₀⟩
  refine ⟨hT.toFinset, ?_, ?_⟩
  · rw [hT.coe_toFinset]
    rintro _ ⟨y, hy, rfl⟩
    let x := (1 - δ) • y
    change x ∈ P
    by_contra hnmem
    obtain ⟨p, hp, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hn hpc.isComplete hpconv x
    let w := x - p
    have hw0 : w ≠ 0 := by
      intro h
      have hxp : x = p := sub_eq_zero.mp h
      exact hnmem (hxp.symm ▸ hp)
    have hw : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let u := ‖w‖⁻¹ • w
    have hu : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw), inv_mul_cancel₀ hw.ne']
    have hwu : ⟪w, u⟫_ℝ = ‖w‖ := by
      dsimp only [u]; rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
        ← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul]
    have hru : r • u ∈ closedBall (0 : Space d) r := by
      simp [Metric.mem_closedBall, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hu]
    let z := x + e • u
    have hz : z ∈ K := by
      simpa only [z, x, e, smul_smul] using
        hc hy (hin hru) (sub_nonneg.mpr hδ1) hδ.le (show 1 - δ + δ = 1 by ring)
    obtain ⟨v, hv, hnear⟩ := net z hz
    have hvP : v ∈ P := subset_convexHull ℝ T hv
    have hsep : ⟪w, v - p⟫_ℝ ≤ 0 :=
      ((norm_eq_iInf_iff_real_inner_le_zero hpconv hp).mp hmin) v hvP
    have hsmall : ⟪w, z - v⟫_ℝ < ‖w‖ * e :=
      (real_inner_le_norm _ _).trans_lt (mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using
        hnear) hw)
    have heq : z - v = w + e • u - (v - p) := by dsimp [z, w]; abel
    rw [heq, inner_sub_right, inner_add_right, real_inner_self_eq_norm_sq, real_inner_smul_right,
      hwu]
      at hsmall
    nlinarith [sq_nonneg ‖w‖]
  · rw [hT.coe_toFinset]
    exact convexHull_min hTK hc

end OpaqueSets
