/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.ShortBinaryCodes.Restrict
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Choosing the field and the coefficient subspace

A basis coordinate on the field of order 2ᵘ supplies the binary functional.
The image of a linear injection specifies the permitted values of c.
-/

@[expose] public section

namespace LeanPool.ShortBinaryCodes.General.Pairs

theorem family (u t n : ℕ) (hu : 3 ≤ u) (ht : t = 2 ^ u) (hn : n = t * (t - 1))
    (k : ℕ) (kl : 2 * u < k) (ku : k ≤ 3 * u) :
    ∃ C : Space n, Module.finrank (ZMod 2) C = k ∧ profile t n C ∧
      distinct C ∧ allThree t n C := by
  classical
  let F := GaloisField 2 u
  let : Fintype F := Fintype.ofFinite F
  have dim : Module.finrank (ZMod 2) F = u := GaloisField.finrank 2 (by omega)
  have card : Fintype.card F = t := by
    rw [← Nat.card_eq_fintype_card, ht]
    exact GaloisField.card 2 u (by omega)
  obtain ⟨lo, _, ev, en⟩ := data u t n hu ht hn
  have size : Fintype.card F < n := by
    rw [card, hn]
    have h := Nat.mul_lt_mul_of_pos_left (by omega : 1 < t - 1) (by omega : 0 < t)
    simpa using h
  have count : Fintype.card (Site F) = n := by
    have cnt : Fintype.card {x : F // x ≠ 0} = t - 1 := by
      simp [card, ne_eq]
    unfold Site
    rw [Fintype.card_prod, cnt, card, mul_comm, hn]
  let e := (Fintype.equivFinOfCardEq count).symm
  let B := Module.finBasis (ZMod 2) F
  let j : Fin (Module.finrank (ZMod 2) F) := ⟨0, by omega⟩
  let L := B.coord j
  have nz : ∃ z : F, L z = 1 := ⟨B j, by simp [L, Module.Basis.coord_apply]⟩
  let r := k - 2 * u
  have emb : Module.finrank (ZMod 2) (Fin r → ZMod 2) ≤ Module.finrank (ZMod 2) F := by
    rw [Module.finrank_pi, Fintype.card_fin, dim]
    unfold r
    omega
  obtain ⟨g, inj⟩ := finrank_le_iff_exists_linearMap.mp emb
  obtain ⟨dk, ok, rich⟩ := all_weights L e g nz size inj u t card.symm
    (by unfold r; omega) ev en dim
  exact ⟨_, dk.trans (by unfold r; omega), ok, no_repeats L e g nz, rich⟩

end LeanPool.ShortBinaryCodes.General.Pairs
