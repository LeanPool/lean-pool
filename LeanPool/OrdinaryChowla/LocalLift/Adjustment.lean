/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LocalLift.Orbit
import Mathlib.Tactic.Group

/-! # Adjusting the projected factors

The middle factor is moved by elements of the subgroup on its two sides.
The lifts of the residual pair do not have to be homomorphic in the pair.
-/

@[expose] public section
noncomputable section

namespace Chowla.LocalLift
open Transport (Bound rem)

variable {G J K : Type*} [Group G] [Group J] [Group K]
  {π : J →* G} {ι : K →* J} {loc new : Bound J} {res : Bound G}

/-- Left and right discrepancies have lifts with the requisite bounds
on the corrected outer pair. -/
def Adjusts (π : J →* G) (ι : K →* J) (loc : Bound J) (res : Bound G)
    (new : Bound J) : Prop :=
  ∀ a r, loc a r → ∀ x ∈ (π.comp ι).range, ∀ y ∈ (π.comp ι).range,
    res x y → ∃ u v, π (ι u) = x ∧ π (ι v) = y ∧
      new (a * ι u) ((ι v)⁻¹ * r)

lemma adjusts_of_lift (bound : Bound K)
    (lift : ∀ x ∈ (π.comp ι).range, ∀ y ∈ (π.comp ι).range, res x y →
      ∃ u v, π (ι u) = x ∧ π (ι v) = y ∧ bound u v)
    (combine : ∀ a r, loc a r → ∀ u v, bound u v → new (a * ι u) ((ι v)⁻¹ * r)) :
    Adjusts π ι loc res new := by
  intro a r h x hx y hy hb
  obtain ⟨u, v, hu, hv, hb⟩ := lift x hx y hy hb
  exact ⟨u, v, hu, hv, combine _ _ h _ _ hb⟩

theorem remainder_mem (π : J →* G) (ι : K →* J)
    {a r : J} {k : K} {z : G} (h : π (a * ι k * r) = z) :
    rem z (π a, π r) ∈ (π.comp ι).range := by
  refine ⟨k, ?_⟩
  rw [← h]
  simp [rem, mul_assoc]

theorem Adjusts.matching (adj : Adjusts π ι loc res new)
    {a r : J} {k : K} {g : G} {l : G →* G} {z : G × G}
    (h : π (a * ι k * r) = l g) (ha : loc a r)
    (hx : (π a)⁻¹ * l z.1 ∈ (π.comp ι).range)
    (hy : π r * (l z.2)⁻¹ ∈ (π.comp ι).range)
    (hr : res ((π a)⁻¹ * l z.1) (π r * (l z.2)⁻¹)) :
    ∃ (a' : J) (k' : K) (r' : J), new a' r' ∧
      π a' = l z.1 ∧ π (ι k') = l (rem g z) ∧ π r' = l z.2 ∧
      a' * ι k' * r' = a * ι k * r := by
  obtain ⟨u, v, hu, hv, hnew⟩ := adj a r ha _ hx _ hy hr
  refine ⟨a * ι u, u⁻¹ * k * v, (ι v)⁻¹ * r, hnew, ?_, ?_, ?_, ?_⟩
  · rw [map_mul, hu]; group
  · simp only [rem, map_mul, map_inv, hu, hv]
    rw [← h, map_mul, map_mul]
    group
  · rw [map_mul, map_inv, hv]; group
  · rw [map_mul, map_mul, map_inv]
    group

end Chowla.LocalLift
