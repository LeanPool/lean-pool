/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.PlanarFacing
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Crossing losses on arbitrary angular windows, including those crossing
the endpoint of a standard half-turn of normal angles. -/

@[expose] public section

namespace OpaqueSets

open PlanarOpaqueSets MeasureTheory Set
open scoped ENNReal BigOperators

private theorem halfturn_integral {f : ℝ → ℝ≥0∞} (h : Function.Periodic f Real.pi) (a : ℝ) :
    (∫⁻ θ in Icc a (a + Real.pi), f θ) = ∫⁻ θ in Icc (0 : ℝ) Real.pi, f θ := by
  let : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  have h₁ := AddCircle.lintegral_preimage Real.pi a h.lift
  have h₂ := AddCircle.lintegral_preimage Real.pi 0 h.lift
  calc
    _ = ∫⁻ θ in Ioc a (a + Real.pi), f θ := setLIntegral_congr Ioc_ae_eq_Icc.symm
    _ = ∫⁻ θ in Ioc (0 : ℝ) Real.pi, f θ := by simpa using h₁.trans h₂.symm
    _ = _ := setLIntegral_congr Ioc_ae_eq_Icc

/-- The reflected projection has precisely the same volume. -/
theorem angular_width_periodic (K : Set (Space 2)) :
    Function.Periodic (fun α => volume (proj α '' K)) Real.pi := by
  intro α
  have hpr (x : Space 2) : proj (α + Real.pi) x = -(proj α x) := by
    simp [proj, Real.cos_add_pi, Real.sin_add_pi]; ring
  have him : proj (α + Real.pi) '' K = ((-1 : ℝ)*·) ⁻¹' (proj α '' K) := by
    ext b
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, by rw [hpr]; ring⟩
    · rintro ⟨x, hx, he⟩
      exact ⟨x, hx, by rw [hpr, he]; ring⟩
  change volume (proj (α + Real.pi) '' K) = volume (proj α '' K)
  rw [him, Real.volume_preimage_mul_left (by norm_num : (-1 : ℝ) ≠ 0)]
  norm_num

private theorem integrated_piece_budget (F : List Seg) {J T : Set ℝ} (hsub : J ⊆ T)
    (hm : MeasurableSet J) :
    (F.map (fun s => ∫⁻ θ in T \ J, ENNReal.ofReal (s.projLen θ))).sum +
    (F.map (fun s => ∫⁻ θ in J, ENNReal.ofReal (s.projLen θ))).sum =
    (F.map (fun s => ∫⁻ θ in T, ENNReal.ofReal (s.projLen θ))).sum := by
  induction F with
  | nil => simp
  | cons s l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [add_add_add_comm, ih, ← lintegral_union hm disjoint_sdiff_self_left, sdiff_union_of_subset
      hsub]

/-- An angular crossing loss for a complete list costs length even when
its entire window has to be taken in a translated half-turn. -/
theorem arbitrary_window_gap {K : Set (Space 2)} (F : List Seg) (hop : AlmostOpaque K F 0)
    {J : Set ℝ} {l κ : ℝ} (hκ : 0 ≤ κ) (hm : MeasurableSet J)
    (hsub : J ⊆ Icc l (l + Real.pi))
    (hsave : (∫⁻ θ in J, volume (unionProj F θ)) + ENNReal.ofReal κ ≤
      (F.map (fun s => ∫⁻ θ in J, ENNReal.ofReal (s.projLen θ))).sum) :
    (∫⁻ θ in Icc (0 : ℝ) Real.pi, volume (proj θ '' K)).toReal / 2 + κ / 2 ≤ totalLen F := by
  let T := Icc l (l + Real.pi)
  have hcov (θ : ℝ) : volume (proj θ '' K) ≤ volume (unionProj F θ) := by
    have hz := hop θ
    rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hz
    calc
      _ ≤ volume (unionProj F θ ∪ ((proj θ '' K) \ unionProj F θ)) := by
        apply measure_mono
        intro b hb
        by_cases h : b ∈ unionProj F θ
        · exact Or.inl h
        · exact Or.inr ⟨hb, h⟩
      _ ≤ _ := (measure_union_le _ _).trans (by rw [hz, add_zero])
  have heq : (F.map (fun s => ∫⁻ θ in T, ENNReal.ofReal (s.projLen θ))).sum =
      ENNReal.ofReal (2 * totalLen F) := by
    rw [← sum_lintegral_seg_projLen_Icc F]
    congr 1
    apply List.map_congr_left
    intro s _
    apply halfturn_integral
    intro θ
    simp [Seg.projLen_eq, show θ + Real.pi - s.angle = (θ - s.angle) + Real.pi by ring,
      Real.cos_add_pi]
  have hfull : (∫⁻ θ in Icc (0 : ℝ) Real.pi, volume (proj θ '' K)) + ENNReal.ofReal κ ≤
      ENNReal.ofReal (2 * totalLen F) := by
    rw [← halfturn_integral (angular_width_periodic K) l, ← heq, ← integrated_piece_budget F hsub
      hm]
    have hwhole : T = (T \ J) ∪ J := (sdiff_union_of_subset hsub).symm
    change (∫⁻ θ in T, volume (proj θ '' K)) + _ ≤ _
    conv_lhs => rw [hwhole, lintegral_union hm disjoint_sdiff_self_left]
    rw [add_assoc]
    apply add_le_add
    · exact (lintegral_mono fun θ => hcov θ).trans (lintegral_unionProj_le _ F)
    · exact (add_le_add_left (lintegral_mono fun θ => hcov θ) _).trans hsave
  let P := ∫⁻ θ in Icc (0 : ℝ) Real.pi, volume (proj θ '' K)
  have H : ENNReal.ofReal (P.toReal + κ) ≤ ENNReal.ofReal (2 * totalLen F) := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hκ]
    exact (add_le_add_left (ENNReal.ofReal_toReal_le (a := P)) _).trans hfull
  have hr := (ENNReal.ofReal_le_ofReal_iff (by linarith [totalLen_nonneg F])).mp H
  change P.toReal / 2 + κ / 2 ≤ _
  linarith

/-- The loss for two separated disks, in any orientation, for the complete
barrier and an arbitrary remainder of its segments. -/
theorem oriented_facing_list_gap {K : Set (Space 2)} (A B R : List Seg) (c : Space 2) (φ : ℝ)
    {r d δ η : ℝ} (hr : 0 ≤ r) (hd : 0 < d) (hδ : 0 < δ) (hδπ : 2 * δ ≤ Real.pi) (hη : 0 < η)
    (hop : AlmostOpaque K (R ++ (A ++ B)) 0)
    (hencA : ∀ s ∈ A, s.toSet ⊆ Metric.closedBall c r)
    (hencB : ∀ s ∈ B, s.toSet ⊆ Metric.closedBall (c + d • dirVec φ) r)
    (hangA : ∀ s ∈ A, 2 * δ * s.len ≤ s.projLen (φ + Real.pi / 2))
    (hangB : ∀ s ∈ B, 2 * δ * s.len ≤ s.projLen (φ + Real.pi / 2))
    (hlenA : η ≤ totalLen A) (hlenB : η ≤ totalLen B)
    (hsep : δ * η ≤ d * Real.sin δ - 2 * r) :
    (∫⁻ θ in Icc (0 : ℝ) Real.pi, volume (proj θ '' K)).toReal / 2 +
      ((δ * η) ^ 2 / (d + 2 * r)) / 2 ≤ totalLen (R ++ (A ++ B)) := by
  let F := R ++ (A ++ B)
  let J := Icc (φ + Real.pi / 2 - δ) (φ + Real.pi / 2 + δ)
  let κ := (δ * η) ^ 2 / (d + 2 * r)
  have hκ : 0 ≤ κ := div_nonneg (sq_nonneg _) (by linarith)
  have hpair := oriented_facing_disks_saving A B c φ hr hd hδ hη hencA hencB hangA hangB
    hlenA hlenB hsep
  have hmatch := matching_interval_waste (I := J) (F_in := F) (F_rem := R)
    [(A, B)] (fun _ => κ) (by simp [hκ])
    (by intro α; simp [F, unionProj_append]) (by simp [F, List.map_append, List.sum_append])
    (by simpa only [List.mem_singleton, forall_eq] using hpair)
  apply arbitrary_window_gap F hop hκ (J := J) measurableSet_Icc (l := φ + Real.pi / 2 - δ)
  · exact fun θ hθ => ⟨hθ.1, by linarith [hθ.2]⟩
  · simpa using hmatch

end OpaqueSets
