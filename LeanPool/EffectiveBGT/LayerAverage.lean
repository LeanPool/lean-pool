/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.LayerWeights

/-! Products of unequal fibres. For each intermediate product label
only the largest available lower bound is charged. -/

@[expose] public noncomputable section
namespace BGT.Layers
open Finset
open scoped Pointwise

variable {Q : Type} [CommGroup Q] [DecidableEq Q] {A B D Z : Finset Q} {c d : ℕ}

theorem weighted (na : A.Nonempty) (nb : B.Nonempty) (nd : D.Nonempty)
    (h : Clear (A * D * B)) (size : d ≤ 2) (step : 2 ≤ d → D.Nontrivial)
    (f g w : Q → ℕ) (fp : ∀ a ∈ A, 0 < f a) (gp : ∀ b ∈ B, 0 < g b)
    (cp : 0 < c)
    (bound : ∀ a ∈ A, ∀ e ∈ D, ∀ b ∈ B, a * e * b ∈ Z ∧ c * f a * g b ≤ (w (a * e * b)) ^ 2) :
    d ^ 2 * c * (∑ a ∈ A, f a) * (∑ b ∈ B, g b) ≤ (∑ z ∈ Z, w z) ^ 2 := by
  obtain ⟨u, hu, ma⟩ := exists_max_image A f na
  obtain ⟨v, hv, mb⟩ := exists_max_image B g nb
  apply average A B Z f g w (fp _ hu) (gp _ hv) ma mb
  intro i hi
  let X := cut A (fun x => f x * g v) i
  let Y := cut B (fun y => f u * g y) i
  let V := cut Z (fun z => scaled (f u * g v) c (w z)) i
  have x : X.Nonempty := ⟨u, mem_filter.mpr ⟨hu, hi⟩⟩
  have y : Y.Nonempty := ⟨v, mem_filter.mpr ⟨hv, hi⟩⟩
  have m : X * D * Y ⊆ A * D * B :=
    mul_subset_mul (mul_subset_mul (filter_subset _ _) (Subset.refl _)) (filter_subset _ _)
  have s : X * D * Y ⊆ V := by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hz
    obtain ⟨t, ht, e, he, rfl⟩ := mem_mul.mp ha
    obtain ⟨at', lt⟩ := mem_filter.mp ht
    obtain ⟨ab, lb⟩ := mem_filter.mp hb
    have q := bound _ at' _ he _ ab
    exact mem_filter.mpr ⟨q.1, lt_scaled cp hi lt lb q.2⟩
  exact (layer_bound x y nd (h.mono m) size step).trans (Nat.mul_le_mul_left 2 (card_le_card s))

end BGT.Layers
