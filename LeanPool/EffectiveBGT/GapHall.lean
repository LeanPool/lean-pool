/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.GapLeibniz

/-! A form of Philip Hall's nilpotence theorem. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Subgroup

variable {G : Type} [Group G] {N E : Subgroup G} {m : ℕ}

theorem lower_drop [N.Normal] (step : down ⊤ N m ≤ ⁅N, N⁆) (i : ℕ) :
    ∃ k, down ⊤ (down N N i) k ≤ down N N (i + 1) := by
  induction i with
  | zero => exact ⟨m, step⟩
  | succ i ih =>
    obtain ⟨j, hj⟩ := ih
    let A := down N N i
    have : A.Normal := down_normal N N i
    have right : ⁅A, down ⊤ N m⁆ ≤ ⁅⁅A, N⁆, N⁆ := by
      apply (commutator_mono le_rfl step).trans
      rw [commutator_comm A]
      apply three
      · rw [commutator_comm N A]
      exact le_rfl
    have left : ⁅down ⊤ A j, N⁆ ≤ ⁅⁅A, N⁆, N⁆ := commutator_mono hj le_rfl
    exact ⟨_, down_bracket left right⟩

theorem reach_lower [N.Normal] (step : down ⊤ N m ≤ ⁅N, N⁆) (i : ℕ) :
    ∃ k, down ⊤ N k ≤ down N N i := by
  induction i with
  | zero => exact ⟨0, le_rfl⟩
  | succ i ih =>
    obtain ⟨j, hj⟩ := ih
    obtain ⟨k, hk⟩ := lower_drop step i
    exact ⟨j + k, by rw [down_add]; exact (down_mono le_rfl hj _).trans hk⟩

theorem hall_top [N.Normal] (nil : Group.IsNilpotent N)
    (step : down ⊤ N m ≤ ⁅N, N⁆) (der : commutator G ≤ N) : Group.IsNilpotent G := by
  obtain ⟨i, hi⟩ := (nil_iff N).mp nil
  obtain ⟨k, hk⟩ := reach_lower step i
  rw [hi] at hk
  apply Subgroup.nilpotent_iff_lowerCentralSeries.mpr
  refine ⟨k + 1,?_⟩
  rw [← down_top, down_first]
  exact le_bot_iff.mp ((down_mono le_rfl der k).trans hk)

theorem lift_map_le {G' : Type} [Group G'] {f : G →* G'}
    (inj : Function.Injective f) {A B : Subgroup G} (h : A.map f ≤ B.map f) : A ≤ B := by
  intro x hx
  obtain ⟨y, hy, e⟩ := h (show f x ∈ A.map f from ⟨x, hx, rfl⟩)
  rwa [← inj e]

/-- A nilpotent N normal in E with cyclic quotient E/N. If repeated
commutation with E takes N into its own derived subgroup then E is nilpotent. -/
theorem hall (sub : N ≤ E) (norm : E ≤ Subgroup.normalizer N) (nil : Group.IsNilpotent N)
    (step : down E N m ≤ ⁅N, N⁆) (der : ⁅E, E⁆ ≤ N) : Group.IsNilpotent E := by
  let A := N.subgroupOf E
  have : A.Normal := (normal_subgroupOf_iff_le_normalizer sub).mpr norm
  have a : Group.IsNilpotent A := (Group.isNilpotent_congr (subgroupOfEquivOfLe sub)).mpr nil
  have eq : A.map E.subtype = N := map_subgroupOf_eq_of_le sub
  apply hall_top (m := m) a
  · apply lift_map_le E.subtype_injective
    rwa [down_map, map_commutator, eq, ← MonoidHom.range_eq_map, range_subtype]
  apply lift_map_le E.subtype_injective
  rwa [map_subtype_commutator, eq]

end BGT.Gap
