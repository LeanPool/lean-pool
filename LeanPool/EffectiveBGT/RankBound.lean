/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RankTorsion

/-! The cyclic factor count is paid by the upper bound on the same
product in the original approximation. This controls every
torsion-free nilpotent image of the small-ball subgroup. -/

@[expose] public noncomputable section
namespace BGT.Layers
open Finset Subgroup
open scoped Pointwise

variable {G H : Type} [Group G] [Group H] [DecidableEq G]
    {A X T : Finset G} {u k : ℕ}

open Classical in
theorem image_rank (one : 1 ∈ A) (sym : ∀ a ∈ A, a⁻¹ ∈ A)
    (cov : A ^ 2 ⊆ X * A) (card : X.card ≤ k) (lim : k ≤ 2 ^ u)
    (unit : 1 ∈ T) (st : Stable T T) (room : ∀ i ≤ 7 * u + 1, T ^ i ⊆ A ^ 4)
    (f : span T →* H) (onto : Function.Surjective f) (tf : Aperiodic H)
    (nil : Group.IsNilpotent H) :
    ∃ r : ℕ, 2 ^ r ≤ k ^ 7 ∧ upperCentralSeries H r = ⊤ ∧ RankLE (⊤ : Subgroup H) r := by
  let B := (sect (span T) T).image f
  let E := (sect (span T) (A ^ 2)).image f
  have gen : span B = ⊤ := by rw [span_image, sect_span, map_top_of_surjective f onto]
  have alpha : Alphabet B (Group.nilpotencyClass H) :=
    ⟨mem_image.mpr ⟨1, mem_sect.mpr unit, map_one f⟩, gen,
      (sect_stable st _).image f, upperCentralSeries_nilpotencyClass⟩
  obtain ⟨r, rk, cls, add⟩ := alpha.count alpha.stable (Subset.refl _) alpha.unit tf
  rw [gen] at rk cls
  have p : 0 < E.card := card_pos.mpr
    ⟨_, mem_image_of_mem f (mem_sect.mpr (one_mem_pow one) : (1 : span T) ∈ sect (span T) (A ^ 2))⟩
  let i := min r (7 * u + 1)
  have bound : 2 ^ i ≤ k ^ 7 := Nat.le_of_mul_le_mul_right
    ((add i (min_le_left _ _) E).trans
      (image_sandwich f sym cov card (room i (min_le_right _ _)))) p
  have l : i ≤ 7 * u := by
    have d := bound.trans (Nat.pow_le_pow_left lim 7)
    rw [← pow_mul, Nat.mul_comm u] at d
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp d
  have e : r = i := by unfold i at *; omega
  exact ⟨r, by rwa [e], top_unique cls, rk⟩

end BGT.Layers
