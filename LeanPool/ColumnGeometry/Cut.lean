/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.ColumnGeometry.Energy
import all LeanPool.ColumnGeometry.Energy
import all LeanPool.ColumnGeometry.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A first improvement of the collision bound

Divisibility of the character sums rules out the largest remaining pair counts.
-/

@[expose] public section

namespace LeanPool.ColumnGeometry.PairEnergy
open Finset

noncomputable section

variable (C : Code)

open scoped Classical in
/-- A set containing zero with all character sums divisible by the specified integer. -/
private def good (S : Finset C) (d : ℤ) :=
  (0 : C) ∈ S ∧ ∀ l : Label C, d ∣ ∑ x ∈ S, sign (l x)

open scoped Classical in
private theorem reduce (S : Finset C) (d : ℤ) (h : good C S (2 * d))
    (n : ℕ) (bound : (S.filter fun x => weight x.val = 24).card ≤ 2 * n + 2) :
    ∃ T : Finset C, good C T d ∧ (T.filter fun x => weight x.val = 24).card ≤ n := by
  let A := S.filter fun x => weight x.val = 24
  let : Fintype C := Fintype.ofFinite C
  let : Fintype (Label C) := Fintype.ofInjective (fun l : Label C => (l : C → ZMod 2))
    DFunLike.coe_injective
  have avg : ∑ l : Label C, ∑ x ∈ A, sign (l x) = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro x hx
    have nx : x ≠ 0 := by
      have e := (mem_filter.mp hx).2
      rintro rfl
      simp [weight] at e
    let f : Label C →+ ZMod 2 := ⟨⟨fun l => l x, rfl⟩, fun _ _ => rfl⟩
    have q : ¬∀ l, f l = 0 := fun r => nx (Subtype.ext (funext fun i => r (col C i)))
    exact (orthogonal f).trans (ite_eq_right q)
  have choose : ∃ l : Label C, (∑ x ∈ A, sign (l x)) < 0 ∨ A = ∅ := by
    by_cases ha : A = ∅
    · exact ⟨0, Or.inr ha⟩
    by_contra! q
    have pos : 0 < ∑ x ∈ A, sign ((0 : Label C) x) := by
      simp [sign, card_pos, ne_empty_iff_nonempty.symm, ha]
    have e := sum_pos' (fun l (_ : l ∈ (univ : Finset (Label C))) => (q l).1)
      ⟨0, mem_univ _, pos⟩
    omega
  obtain ⟨l, hl⟩ := choose
  let T := S.filter fun x => l x = 0
  refine ⟨T, ⟨by simp [T, h.1], ?_⟩, ?_⟩
  · intro k
    have e : 2 * (∑ x ∈ T, sign (k x)) =
        (∑ x ∈ S, sign (k x)) + ∑ x ∈ S, sign ((k + l) x) := by
      unfold T
      rw [sum_filter, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      simp only [AddMonoidHom.add_apply, sign_add]
      by_cases a : l x = 0 <;> by_cases b : k x = 0 <;> simp [sign, a, b]
    obtain ⟨u, hu⟩ := h.2 k
    obtain ⟨v, hv⟩ := h.2 (k + l)
    exact ⟨u + v, by rw [hu, hv] at e; linarith⟩
  · have e : (2 : ℤ) * (A.filter (fun x => l x = 0)).card =
        A.card + ∑ x ∈ A, sign (l x) := by
      have t (x : C) : sign (l x) = (if l x = 0 then 2 else 0 : ℤ) - 1 := by
        unfold sign; split <;> decide
      simp [t, sum_sub_distrib, sum_ite]
      ring
    have same : T.filter (fun x => weight x.val = 24) = A.filter (fun x => l x = 0) := by
      ext; simp [A, T, and_assoc, and_comm]
    rw [same]
    rcases hl with hl | hl
    · change A.card ≤ 2 * n + 2 at bound
      omega
    · simp [hl]

open scoped Classical in
private theorem last (S : Finset C) (h : good C S 16) (hw : AllowedWeights C) :
    0 < (S.filter fun x => weight x.val = 24).card := by
  by_contra! none
  have q : (16 : ℤ) ∣ S.card := by simpa [sign] using h.2 0
  have r : (16 : ℤ) ∣ ∑ x ∈ S, signedWeight x.val := by
    unfold signedWeight
    rw [sum_comm]
    exact dvd_sum (fun i _ => h.2 (col C i))
  have p : (16 : ℤ) ∣ ∑ x ∈ S, (signedWeight x.val - 8 + if x = 0 then 8 else 0) := by
    apply dvd_sum
    intro x hx
    rw [signed_eq]
    by_cases a : x = 0
    · subst x; simp [weight]
    rw [ite_eq_right a]
    have ne : weight x.val ≠ 24 := by
      intro e
      have t := card_pos.mpr (show (S.filter fun y => weight y.val = 24).Nonempty from
        ⟨x, mem_filter.mpr ⟨hx, e⟩⟩)
      omega
    rcases hw x a with w | w | w <;> omega
  rw [sum_add_distrib, sum_sub_distrib] at p
  simp [h.1] at p
  omega

open scoped Classical in
theorem equal_pairs_le_eight (dim : Module.finrank (ZMod 2) C = 8)
    (hw : AllowedWeights C) : count C 0 ≤ 8 := by
  let : Fintype C := Fintype.ofFinite C
  let : Fintype (Label C) := Fintype.ofInjective (fun l : Label C => (l : C → ZMod 2))
    DFunLike.coe_injective
  have size : Fintype.card C = 256 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), dim, ZMod.card]
    decide
  have start : good C univ 256 := by
    refine ⟨mem_univ _, fun l => ?_⟩
    rw [char, size]
    split <;> simp
  by_contra! bad
  have e := central C size hw
  obtain ⟨S, h, s⟩ := reduce C univ 128 start 13 (by omega)
  obtain ⟨T, g, t⟩ := reduce C S 64 h 6 (by omega)
  obtain ⟨U, f, u⟩ := reduce C T 32 g 2 (by omega)
  obtain ⟨W, w, z⟩ := reduce C U 16 f 0 (by omega)
  have m := last C W w hw
  omega

end

end LeanPool.ColumnGeometry.PairEnergy
