/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.Cone

/-! A closed prism remains opaque after deleting the relative interior of
its bottom face. Horizontal lines in that face are included. -/

@[expose] public section

namespace OpaqueSets

open Set
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The top face together with the closed lateral surface. -/
def prismBarrier (K : Set E) (a b : ℝ) : Set (E × ℝ) :=
  (K ×ˢ {b}) ∪ (frontier K ×ˢ Icc a b)

omit [NormedSpace ℝ E] in
/-- For a compact base and a positive height, this is exactly the frontier
with the open part of the bottom face removed. -/
theorem prismBarrier_eq_frontier_sdiff {K : Set E} (hK : IsCompact K)
    {a b : ℝ} (hab : a < b) :
    prismBarrier K a b = frontier (K ×ˢ Icc a b) \ (interior K ×ˢ {a}) := by
  rw [frontier_prod_eq, hK.isClosed.closure_eq, isClosed_Icc.closure_eq, frontier_Icc hab.le]
  ext ⟨x, t⟩
  simp only [prismBarrier, Set.mem_union, Set.mem_prod, Set.mem_sdiff, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_Icc, frontier, hK.isClosed.closure_eq]
  have hsub : x ∈ interior K → x ∈ K := fun hx => interior_subset hx
  grind

private theorem upward_ray_hits_prism {K : Set E} (hK : IsCompact K)
    {a b : ℝ} {p v : E × ℝ} (hp : p ∈ K ×ˢ Icc a b)
    (hv : v ≠ 0) (hvz : 0 ≤ v.2) : ∃ t : ℝ, p + t • v ∈ prismBarrier K a b := by
  let ray : ℝ≥0 → E × ℝ := fun t => p + (t : ℝ) • v
  let A : Set (E × ℝ) := K ×ˢ Iic b
  have hc : Continuous ray := by dsimp [ray]; fun_prop
  have hne : (ray ⁻¹' A).Nonempty := by
    refine ⟨0, ?_⟩
    simpa [ray, A] using (show p ∈ K ×ˢ Iic b from ⟨hp.1, hp.2.2⟩)
  have hproper : ray ⁻¹' A ≠ univ := by
    intro he
    have hall (t : ℝ≥0) : ray t ∈ A := (Set.eq_univ_iff_forall.mp he) t
    by_cases hflat : v.2 = 0
    · have hx : v.1 ≠ 0 := fun h => hv (Prod.ext h hflat)
      have hn := norm_pos_iff.mpr hx
      obtain ⟨R, hR, hball⟩ := hK.isBounded.subset_closedBall_lt 0 p.1
      let t : ℝ≥0 := ⟨(R + 1) / ‖v.1‖, by positivity⟩
      have hdist := Metric.mem_closedBall.mp (hball (hall t).1)
      change dist (p.1 + (t : ℝ) • v.1) p.1 ≤ R at hdist
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hdist
      have ht : 0 ≤ (t : ℝ) := t.val_nonneg
      rw [abs_of_nonneg ht] at hdist
      have heq : (t : ℝ) * ‖v.1‖ = R + 1 := div_mul_cancel₀ _ hn.ne'
      linarith
    · have hpos := lt_of_le_of_ne hvz (Ne.symm hflat)
      let t : ℝ≥0 := ⟨(b - p.2 + 1) / v.2, div_nonneg (by linarith [hp.2.2]) hpos.le⟩
      have hz := (hall t).2
      change p.2 + (t : ℝ) * v.2 ≤ b at hz
      have heq : (t : ℝ) * v.2 = b - p.2 + 1 := div_mul_cancel₀ _ hflat
      linarith
  obtain ⟨t, ht⟩ := nonempty_frontier_iff.mpr ⟨hne, hproper⟩
  have hhit := hc.frontier_preimage_subset A ht
  change ray t ∈ frontier (K ×ˢ Iic b) at hhit
  rw [frontier_prod_eq, hK.isClosed.closure_eq, frontier_Iic, isClosed_Iic.closure_eq] at hhit
  refine ⟨t,?_⟩
  change ray t ∈ prismBarrier K a b
  rcases hhit with htop | hside
  · exact Or.inl htop
  · apply Or.inr
    refine ⟨hside.1,?_, hside.2⟩
    change a ≤ p.2 + (t : ℝ) * v.2
    exact hp.2.1.trans (le_add_of_nonneg_right (mul_nonneg t.val_nonneg hvz))

/-- Every line hitting a closed prism hits the top face or lateral surface.
The base need only be compact, and the result applies at zero height as well.
In particular it applies to every closed rectangular box. -/
theorem prismBarrier_blocksLines {K : Set E} (hK : IsCompact K) (a b : ℝ) :
    BlocksLines (K ×ˢ Icc a b) (prismBarrier K a b) := by
  intro p hp v hv
  by_cases hz : 0 ≤ v.2
  · exact upward_ray_hits_prism hK hp hv hz
  · have hneg : 0 ≤ (-v).2 := by change 0 ≤ -v.2; linarith
    obtain ⟨t, ht⟩ := upward_ray_hits_prism hK hp (neg_ne_zero.mpr hv) hneg
    exact ⟨-t, by simpa only [neg_smul, smul_neg] using ht⟩

/-- Translated and tilted copies have the same all-line incidence property. -/
theorem affinePrismBarrier_blocksLines {W : Type*} [AddCommGroup W] [Module ℝ W]
    {K : Set E} (hK : IsCompact K) (a b : ℝ) (T : (E × ℝ) ≃ₗ[ℝ] W) (o : W) :
    BlocksLines ((fun x => o + T x) '' (K ×ˢ Icc a b))
      ((fun x => o + T x) '' prismBarrier K a b) :=
  (prismBarrier_blocksLines hK a b).affineImage T o

end OpaqueSets
