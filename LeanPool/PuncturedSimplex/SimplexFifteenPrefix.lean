/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.PuncturedSimplex.SimplexCosetSpectrum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The complete threshold including uniqueness strictly below r−1 deletions. -/

@[expose] public section

namespace ThreeWeight.General.IntegralWalsh.Fifteen
open Finset
noncomputable section

open Farthest
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
variable {I : Type*} [Fintype I] {g : I → V}
variable {r : ℕ} {T : Finset V}

private theorem half_room (hr : 15 ≤ r) : 2 * r ≤ 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    omega

/-- Below the threshold the complete farthest set is the all-one coset. -/
theorem earlier (pg : projective g)
    (rank : Module.finrank (ZMod 2) V = r) (hr : 15 ≤ r)
    (few : (missing g).card + 1 < r) :
    let q := 2 ^ r / 2 - ((missing g).card + 1)
    covering (code g) q ∧
      farCosets (code g) q = {translate (code g) (fun _ => 1)} ∧
      (farWords (code g) q).card = 2 ^ r := by
  classical
  let _ := allForms (V := V)
  let q := 2 ^ r / 2 - ((missing g).card + 1)
  have size : Fintype.card V = 2 ^ r := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, rank]
  have len : 2 * q + (missing g).card + 1 = Fintype.card I := by
    have c := missing_count pg
    have e : (2 : ℕ) ^ r = 2 ^ (r - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have room := half_room hr
    unfold q
    omega
  obtain ⟨rad, rule⟩ := linear_radius pg (by omega) (by omega) len
  have all : farWords (code g) q = univ.image (encode g ∅) := by
    rw [farWords_code]
    ext y
    rw [words, mem_filter, and_iff_right (mem_univ _), rule]
    constructor
    · rintro ⟨a, h⟩
      exact mem_image.mpr ⟨a, mem_univ _, encode_eq fun i =>
        iff_of_false (h i) (notMem_empty _)⟩
    · intro h
      obtain ⟨a, _, rfl⟩ := mem_image.mp h
      exact ⟨a, fun i e => notMem_empty _ ((encode_iff g ∅ a i).mp e)⟩
  have inj : Function.Injective (encode g ∅) := by
    intro a b e
    apply encodes.mp pg.1.1
    funext i
    have h := congrFun e i
    change a (g i) = b (g i)
    simpa [encode] using h
  have one : (fun _ : I => (1 : ZMod 2)) = encode g ∅ 0 := by funext i; simp [encode]
  refine ⟨radius_cover.mp rad, ?_, ?_⟩
  · rw [farCosets, all, translate_code, one, encoded_coset]
    ext S
    simp only [mem_image, mem_singleton]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨a, _, rfl⟩ := hy
      exact encoded_coset _ _ _
    · rintro rfl
      exact ⟨encode g ∅ 0, ⟨0, mem_univ _, rfl⟩, encoded_coset _ _ _⟩
  · rw [all, card_image_of_injective _ inj, card_univ, card_forms, size]

/-- Uniform radius and exact counts up to and including the deletion
threshold, with no spanning or independence hypotheses on the holes. -/
theorem all_deletions (rank : Module.finrank (ZMod 2) V = r)
    (hr : 15 ≤ r) (valid : 0 ∉ T) (few : T.card + 1 ≤ r) :
    let C := code (puncture T)
    let N := 2 ^ r
    let k := T.card + 1
    let q := N / 2 - k
    let m := if T.card = r - 1 then formula T r N else 1
    Fintype.card (retained T) = N - k ∧
    Module.finrank (ZMod 2) C = r ∧
    covering C q ∧ (farCosets C q).card = m ∧ (farWords C q).card = N * m := by
  dsimp only
  by_cases h : T.card = r - 1
  · rw [ite_eq_left h, show T.card + 1 = r by omega]
    exact punctured_counts rank hr valid h
  · rw [ite_eq_right h, mul_one]
    have size : Fintype.card V = 2 ^ r := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, rank]
    have pg := projective_puncture valid
      (show 2 * T.card < Fintype.card V by have := half_room hr; omega)
    have short := congrArg Finset.card (missing_puncture valid)
    have length := missing_count pg
    obtain ⟨cover, eq, w⟩ := earlier pg rank hr (by omega)
    rw [short] at cover eq w
    exact ⟨by omega, (code_rank pg.1.1).trans rank, cover,
      by rw [eq, card_singleton], w⟩

end
end ThreeWeight.General.IntegralWalsh.Fifteen
