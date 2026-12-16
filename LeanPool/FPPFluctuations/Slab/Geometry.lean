/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Slab.Defs
import LeanPool.FPPFluctuations.Tube.Geometry
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.Measurability.MinimizerMeasurable

/-! # Rectangle geometry and longitudinal cuts -/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric
open FPPFluctuations.Strip FPPFluctuations.Tube
open scoped ENNReal

namespace FPPFluctuations.Slab

private theorem slab_rectE1_eq_preimage (s b : ℝ) :
    rectE1 s b = Pt.lon ⁻¹' Icc 0 s ∩ trv ⁻¹' Icc (-b) b := by
  ext x
  change (0 ≤ Pt.lon x ∧ Pt.lon x ≤ s ∧ |trv x| ≤ b) ↔
    (0 ≤ Pt.lon x ∧ Pt.lon x ≤ s) ∧ (-b ≤ trv x ∧ trv x ≤ b)
  rw [abs_le, and_assoc]

theorem slab_isClosed_rectE1 (s b : ℝ) : IsClosed (rectE1 s b) := by
  rw [slab_rectE1_eq_preimage]
  exact (isClosed_Icc.preimage Pt.continuous_lon).inter
    (isClosed_Icc.preimage (Infra.Slab.continuous_tr_apply 0))

theorem slab_convex_rectE1 (s b : ℝ) : Convex ℝ (rectE1 s b) := by
  let lon : Pt 1 →ₗ[ℝ] ℝ := WithLp.fstₗ 2 ℝ ℝ (EuclideanSpace ℝ (Fin 1))
  let transverse : Pt 1 →ₗ[ℝ] ℝ :=
    { toFun := trv
      map_add' := fun x y => Pt.tr_add_apply x y 0
      map_smul' := fun c x => Pt.tr_smul_apply c x 0 }
  rw [slab_rectE1_eq_preimage]
  exact ((convex_Icc 0 s).linear_preimage lon).inter
    ((convex_Icc (-b) b).linear_preimage transverse)

theorem slab_rectE1_endpoints {s b : ℝ} (hs : 0 ≤ s) (hb : 0 ≤ b) :
    (0 : Pt 1) ∈ rectE1 s b ∧ (s • e₁ : Pt 1) ∈ rectE1 s b := by
  simp [rectE1, trv, hs, hb]

private theorem slab_mem_interior_rectE1 {s b : ℝ} {x : Pt 1}
    (h₀ : 0 < Pt.lon x) (h₁ : Pt.lon x < s) (h₂ : |trv x| < b) :
    x ∈ interior (rectE1 s b) := by
  let U : Set (Pt 1) := Pt.lon ⁻¹' Ioo 0 s ∩ trv ⁻¹' Ioo (-b) b
  have hopen : IsOpen U := (isOpen_Ioo.preimage Pt.continuous_lon).inter
    (isOpen_Ioo.preimage (Infra.Slab.continuous_tr_apply 0))
  have hsub : U ⊆ rectE1 s b := by
    rw [slab_rectE1_eq_preimage]
    exact inter_subset_inter (preimage_mono Ioo_subset_Icc_self)
      (preimage_mono Ioo_subset_Icc_self)
  exact interior_maximal hsub hopen ⟨⟨h₀, h₁⟩, abs_lt.mp h₂⟩

/-- Coordinate margins of at least two avoid the inner unit boundary layer. -/
theorem slab_not_mem_boundary_layer {s b : ℝ} {x : Pt 1}
    (h₀ : 2 ≤ Pt.lon x) (h₁ : Pt.lon x ≤ s - 2) (h₂ : |trv x| ≤ b - 2) :
    x ∉ cthickening 1 (frontier (rectE1 s b)) := by
  rw [mem_cthickening_iff]
  have hdist : ENNReal.ofReal (3 / 2) ≤ infEDist x (frontier (rectE1 s b)) := by
    refine le_infEDist.mpr fun y hy => ?_
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (by positivity)]
    by_contra! h
    obtain ⟨hl, ht, _⟩ := tube_dist_bounds x y
    have hl' := abs_le.mp hl
    have ht' := (abs_sub_abs_le_abs_sub (trv y) (trv x)).trans
      ((abs_sub_comm _ _).le.trans ht)
    exact hy.2 (slab_mem_interior_rectE1 (by linarith) (by linarith) (by linarith))
  exact fun h => (by norm_num : ¬ ENNReal.ofReal (3 / 2) ≤ ENNReal.ofReal 1) (hdist.trans h)

/-- Cut a continuous path at the last hit of the lower level and the first subsequent
hit of the upper level. Its values on the retained interval stay between the levels. -/
theorem slab_exists_longitudinal_cuts {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    {a b : ℝ} (ha : f 0 < a) (hab : a < b) (hb : b < f 1) :
    ∃ u v : ℝ, 0 ≤ u ∧ u ≤ v ∧ v ≤ 1 ∧ f u = a ∧ f v = b ∧
      ∀ t ∈ Icc u v, f t ∈ Icc a b := by
  let A := Icc (0 : ℝ) 1 ∩ f ⁻¹' {a}
  have hA : IsCompact A := isCompact_Icc.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hAne : A.Nonempty := by
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one hf
      ⟨ha.le, (hab.trans hb).le⟩
    exact ⟨t, ht, he⟩
  obtain ⟨u, hu, humax⟩ := hA.exists_isMaxOn hAne continuous_id.continuousOn
  have hua : f u = a := hu.2
  have hu01 : u ∈ Icc (0 : ℝ) 1 := hu.1
  have hfu : ContinuousOn f (Icc u 1) := hf.mono (Icc_subset_Icc_left hu01.1)
  let B := Icc u 1 ∩ f ⁻¹' {b}
  have hB : IsCompact B := isCompact_Icc.of_isClosed_subset
    (hfu.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hBne : B.Nonempty := by
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc hu01.2 hfu
      ⟨hua ▸ hab.le, hb.le⟩
    exact ⟨t, ht, he⟩
  obtain ⟨v, hv, hvmin⟩ := hB.exists_isMinOn hBne continuous_id.continuousOn
  have hvb : f v = b := hv.2
  have huv1 : v ∈ Icc u 1 := hv.1
  refine ⟨u, v, hu01.1, huv1.1, huv1.2, hua, hvb, fun t ht => ⟨?_, ?_⟩⟩
  · by_contra! h
    have hut : u < t := lt_of_le_of_ne ht.1 (fun he => by rw [← he, hua] at h; exact lt_irrefl _ h)
    have ht1 := ht.2.trans huv1.2
    obtain ⟨z, hz, hza⟩ := intermediate_value_Icc ht1
      (hfu.mono (Icc_subset_Icc_left ht.1)) ⟨h.le, (hab.trans hb).le⟩
    exact (not_le_of_gt (hut.trans_le hz.1))
      (humax (show z ∈ A from ⟨⟨hu01.1.trans (ht.1.trans hz.1), hz.2⟩, hza⟩))
  · by_contra! h
    have htv : t < v := lt_of_le_of_ne ht.2 (fun he => by rw [he, hvb] at h; exact lt_irrefl _ h)
    obtain ⟨z, hz, hzb⟩ := intermediate_value_Icc ht.1
      (hfu.mono (Icc_subset_Icc_right (ht.2.trans huv1.2))) ⟨hua ▸ hab.le, h.le⟩
    exact (not_le_of_gt (hz.2.trans_lt htv))
      (hvmin (show z ∈ B from ⟨⟨hz.1, hz.2.trans (ht.2.trans huv1.2)⟩, hzb⟩))

end FPPFluctuations.Slab
