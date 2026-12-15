/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.Defs

/-! Lines meeting the solid cone, including lines in the plane of its base. -/

@[expose] public section

namespace OpaqueSets

/-- A change of linear coordinates followed by a translation preserves opacity. -/
theorem BlocksLines.affineImage {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {K B : Set V} (hb : BlocksLines K B)
    (e : V ≃ₗ[ℝ] W) (c : W) :
    BlocksLines ((fun x => c + e x) '' K) ((fun x => c + e x) '' B) := by
  rintro _ ⟨p, hp, rfl⟩ v hv
  have hne : e.symm v ≠ 0 := by
    intro h
    apply hv
    simpa using congrArg e h
  obtain ⟨t, ht⟩ := hb p hp (e.symm v) hne
  exact ⟨t, p + t • e.symm v, ht, by simp [add_assoc]⟩

section Cone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Follow a ray in the nondecreasing-height direction. If it stays at the
same height, the reverse triangle inequality gives a point beyond the rim. -/
private theorem upward_ray_hits_lateral {p v : E × ℝ} (hp : p ∈ unitSolidCone E)
    (hv : v ≠ 0) (hz : 0 ≤ v.2) : ∃ t : ℝ, p + t • v ∈ unitConeLateral E := by
  obtain ⟨hpz, hpCone⟩ := hp
  let f : ℝ → ℝ := fun t => ‖p.1 + t • v.1‖ + (p.2 + t * v.2)
  have hcont : Continuous f := by dsimp [f]; fun_prop
  have hzero : f 0 ≤ 1 := by simpa [f] using hpCone
  have hcross : ∃ T : ℝ, 0 ≤ T ∧ 1 ≤ f T := by
    by_cases hflat : v.2 = 0
    · have hx : v.1 ≠ 0 := fun h => hv (Prod.ext h hflat)
      have hn : 0 < ‖v.1‖ := norm_pos_iff.mpr hx
      let T : ℝ := (1 + ‖p.1‖) / ‖v.1‖
      have hT : 0 ≤ T := by dsimp [T]; positivity
      have hlen : T * ‖v.1‖ = 1 + ‖p.1‖ := by
        dsimp [T]; exact div_mul_cancel₀ _ hn.ne'
      have htri := norm_sub_le (p.1 + T • v.1) p.1
      have heq : (p.1 + T • v.1) - p.1 = T • v.1 := by abel
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hT, hlen] at htri
      refine ⟨T, hT, ?_⟩
      dsimp [f]; rw [hflat, mul_zero, add_zero]; linarith
    · have hpos := lt_of_le_of_ne hz (Ne.symm hflat)
      refine ⟨1 / v.2, by positivity, ?_⟩
      dsimp [f]; rw [div_mul_cancel₀ _ hflat]
      linarith [norm_nonneg (p.1 + (1 / v.2) • v.1)]
  obtain ⟨T, hT, hhigh⟩ := hcross
  obtain ⟨t, ht, heq⟩ := intermediate_value_Icc hT hcont.continuousOn
    (show (1 : ℝ) ∈ Set.Icc (f 0) (f T) from ⟨hzero, hhigh⟩)
  refine ⟨t, ?_⟩
  change 0 ≤ p.2 + t * v.2 ∧ f t = 1
  exact ⟨add_nonneg hpz (mul_nonneg ht.1 hz), heq⟩

/-- The entire lateral surface is an all-line barrier. -/
theorem coneLateral_blocksLines (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    BlocksLines (unitSolidCone E) (unitConeLateral E) := by
  intro p hp v hv
  by_cases hz : 0 ≤ v.2
  · exact upward_ray_hits_lateral hp hv hz
  · have hneg : 0 ≤ (-v).2 := by change 0 ≤ -v.2; linarith
    obtain ⟨t, ht⟩ := upward_ray_hits_lateral hp (neg_ne_zero.mpr hv) hneg
    exact ⟨-t, by simpa only [neg_smul, smul_neg] using ht⟩

/-- The same barrier works on every affinely stretched cone. -/
theorem affineConeLateral_blocksLines {W : Type*} [AddCommGroup W] [Module ℝ W]
    (e : (E × ℝ) ≃ₗ[ℝ] W) (c : W) :
    BlocksLines ((fun x => c + e x) '' unitSolidCone E)
      ((fun x => c + e x) '' unitConeLateral E) :=
  (coneLateral_blocksLines E).affineImage e c

end Cone

end OpaqueSets
