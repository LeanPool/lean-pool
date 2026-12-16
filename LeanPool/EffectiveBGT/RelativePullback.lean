/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RelativeImage

/-! Lifting short generating sets and a whole series through a
surjection with a short-generated finite-by-nilpotent kernel. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks
open scoped Pointwise

variable {G F : Type} [Group G] [Group F] [DecidableEq G] [DecidableEq F] {B T : Finset G}
variable {X Y S : Finset F} {H K : Subgroup F} {i : ℕ} (q : G →* F)

open Classical in
omit [DecidableEq G] [DecidableEq F] in
theorem Covers.preimage (sur : Function.Surjective q) (fi : Covers H K) :
    Covers (H.comap q) (K.comap q) := by
  obtain ⟨X, h⟩ := fi
  choose v hv using sur
  refine ⟨X.image v, fun x hx => ?_⟩
  obtain ⟨y, hy, e⟩ := h _ hx
  refine ⟨v y, mem_image_of_mem v hy,?_⟩
  change q ((v y)⁻¹ * x) ∈ H
  rwa [map_mul, map_inv, hv]

open Classical in
omit [DecidableEq G] in
theorem preimage_gen (ker : gen T = q.ker) (sub : T ⊆ B)
    (xs : X ⊆ B.image q) : ∃ U ⊆ B, gen U = (gen X).comap q := by
  let V := B.filter (fun x => q x ∈ X)
  have incl : V ⊆ B := filter_subset _ _
  have im : V.image q = X := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hy).2
    intro hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp (xs hx)
    exact mem_image_of_mem q (mem_filter.mpr ⟨hy, hx⟩)
  refine ⟨V ∪ T, union_subset incl sub,?_⟩
  rw [← im, gen_image, Subgroup.comap_map_eq, ← ker]
  exact le_antisymm (gen_le.mpr (fun x e => (mem_union.mp e).elim
    (fun h => (le_sup_left : gen V ≤ gen V ⊔ gen T) (letter h))
    (fun h => (le_sup_right : gen T ≤ gen V ⊔ gen T) (letter h))))
    (sup_le (gen_mono subset_union_left) (gen_mono subset_union_right))

open Classical in
omit [DecidableEq G] [DecidableEq F] in
theorem Series.preimage' (sur : Function.Surjective q)
    (ker : ShortSeries B 0 q.ker) (lift_gen : ∀ X ⊆ S, ∃ U ⊆ B, gen U = (gen X).comap q)
    (a : Series S i H) : ShortSeries B i (H.comap q) := by
  induction a with
  | @start H fin =>
    have : Fintype H := Fintype.ofFinite H
    have fi : Covers ⊥ H := by
      refine ⟨univ.image (fun h : H => h.val), fun x hx => ?_⟩
      exact ⟨x, mem_image.mpr ⟨⟨x, hx⟩, mem_univ _, rfl⟩, by simp⟩
    have le : q.ker ≤ H.comap q := by
      intro x hx
      change q x ∈ H
      rw [show q x = 1 from hx]
      exact H.one_mem
    exact ker.extend le (fi.preimage q sur)
  | extend _ sub fi ih =>
    exact ih.extend (Subgroup.comap_mono sub) (fi.preimage q sur)
  | @abelian n X Y _ x y eq ih =>
    obtain ⟨V, v, ev⟩ := lift_gen Y y
    obtain ⟨U, u, eu⟩ := lift_gen X x
    rw [← ev] at ih
    rw [← eu]
    refine ih.abelian u v ?_ ?_
    · rw [ev, eu, eq]
      exact Subgroup.comap_mono (down_le (gen X).le_normalizer 1)
    rw [ev, eu, eq]
    apply Subgroup.map_le_iff_le_comap.mp
    rw [Subgroup.map_commutator]
    exact Subgroup.commutator_mono (Subgroup.map_le_iff_le_comap.mpr le_rfl)
      (Subgroup.map_le_iff_le_comap.mpr le_rfl)

open Classical in
omit [DecidableEq G] in
theorem Series.preimage (sur : Function.Surjective q) (ker : gen T = q.ker)
    (sub : T ⊆ B) (down : FiniteDown (gen T)) (subS : S ⊆ B.image q)
    (a : Series S i H) : ShortSeries B i (H.comap q) := by
  apply a.preimage' q sur
  · rw [← ker]
    exact ShortSeries.start sub down
  exact fun _ h => preimage_gen q ker sub (h.trans subS)

end BGT.Gap
