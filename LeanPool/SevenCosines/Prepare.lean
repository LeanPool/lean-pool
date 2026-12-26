/-
Copyright (c) 2026 Florent Tariolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florent Tariolle
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.SevenCosines.BaseAxis

/-! # Preparing the reduction of cyclotomic coordinates -/

@[expose] public section

namespace Sept
noncomputable section
open Finset
variable {K E ι : Type} [Field K] [CharZero K] [Field E] [CharP E 2]
variable {m : ℕ} {f : Ints K →+* E} {σ : K ≃ₐ[ℚ] K}
variable {x y : ι → K} {u v : ι → E} {e d : Bool} {a b : K}

/-- Cyclotomic coordinates on an affine line with both prescribed axis types and residue data. -/
structure Input (f : Ints K →+* E) (σ : K ≃ₐ[ℚ] K) (m : ℕ)
    (x y : ι → K) (a b : K) (u v : ι → E) (e d : Bool) : Prop extends Line x y a b where
  odd : Odd m
  sq : Squares σ m
  left : ∀ i, Entry f m e (x i) (u i)
  right : ∀ i, Entry f m d (y i) (v i)

omit [CharP E 2] in
theorem Input.swap (h : Input f σ m x y a b u v e d) :
    Input f σ m y x (-a / b) (1 / b) v u d e :=
  ⟨h.toLine.swap, h.odd, h.sq, h.right, h.left⟩

omit [CharZero K] [CharP E 2] in
theorem Entry.axis (h : Entry f m e a b') (ha : a ≠ 0) : Axis f m e a b' :=
  h.resolve_right fun he ↦ ha he.2.1

omit [CharZero K] [CharP E 2] in
theorem Entry.sine (h : Entry f m true a b') : Axis f m true a b' :=
  h.resolve_right fun he ↦ nomatch he.1

variable [Fintype ι]

omit [CharZero K] in
theorem separated (h : 3 < Fintype.card ι) (hm : Odd m)
    (hx : Function.Injective x) (hu : ∀ i, Entry f m e (x i) (u i)) :
    ∃ i j, u i ≠ u j := by
  classical
  by_contra! H
  have he : ∃ i, x i ≠ 0 := by
    by_contra! hn
    have hh : (univ : Finset ι).card ≤ 1 :=
      card_le_one.mpr fun i _ j _ ↦ hx ((hn i).trans (hn j).symm)
    rw [card_univ] at hh
    omega
  obtain ⟨j, hj⟩ := he
  let t : Finset K := {0, x j, -x j}
  have ht : t.card ≤ 3 := by
    unfold t
    exact (card_insert_le _ _).trans (Nat.add_le_add_right (card_le_two ..) 1)
  have hc : (univ : Finset ι).card ≤ t.card := by
    apply card_le_card_of_injOn x _ hx.injOn
    intro i _
    by_cases hi : x i = 0
    · simp [t, hi]
    have h1 := (hu i).axis hi
    rw [H i j] at h1
    simp only [t, mem_coe, mem_insert, mem_singleton]
    exact Or.inr (h1.same hm ((hu j).axis hj))
  rw [card_univ] at hc
  omega

/-- The reduced affine configuration with residue-field intercept, invertible slope and jets. -/
structure Prepared (f : Ints K →+* E) (σ : K ≃ₐ[ℚ] K) (m : ℕ)
    (x y : ι → K) (a b : K) (u v : ι → E) (e d : Bool) (A B : E)
    : Prop extends Input f σ m x y a b u v e d where
  slopeJ : ∃ l q, Jet f σ b B l q
  origJ : ∃ k p, Jet f σ a A k p
  unitB : B ≠ 0
  rel : ∀ i, v i = A + B * u i

theorem Input.prepare (h : Input f σ m x y a b u v e d) (hc : 3 < Fintype.card ι) :
    ∃ A B, Prepared f σ m x y a b u v e d A B := by
  obtain ⟨i, j, hij⟩ := separated hc h.odd h.inj h.left
  obtain ⟨_, _, hi⟩ := (h.left i).jet h.sq
  obtain ⟨_, _, hj⟩ := (h.left j).jet h.sq
  obtain ⟨_, _, gi⟩ := (h.right i).jet h.sq
  obtain ⟨_, _, gj⟩ := (h.right j).jet h.sq
  have he : u i + u j ≠ 0 := by grind only
  obtain ⟨_, _, hinv⟩ := (hi.add hj.neg).inv he
  have H := (gi.add gj.neg).mul hinv
  have hne := sub_ne_zero.mpr (h.inj.ne (show i ≠ j from fun hh ↦ hij (congrArg u hh)))
  have hb : (y i + -y j) * (x i + -x j)⁻¹ = b := by
    rw [← div_eq_mul_inv, ← sub_eq_add_neg, ← sub_eq_add_neg, div_eq_iff hne, h.eq, h.eq]
    ring
  rw [hb] at H
  have G := gi.add (H.mul hi).neg
  rw [show y i + -(b * x i) = a by rw [h.eq]; ring] at G
  let B := (v i + v j) * (u i + u j)⁻¹
  let A := v i + B * u i
  have hr (k) : v k = A + B * u k := by
    have hv := (h.right k).red
    rw [h.eq] at hv
    exact hv.unique (G.val.add (H.val.mul (h.left k).red))
  refine ⟨A, B, h, ⟨_, _, H⟩, ⟨_, _, G⟩, ?_, hr⟩
  intro hB
  obtain ⟨k, l, hkl⟩ := separated hc h.odd h.toLine.injY h.right
  exact hkl (by rw [hr, hr, hB, zero_mul, zero_mul])

variable {A B : E}
omit [Fintype ι] in
theorem Prepared.injOn (h : Prepared f σ m x y a b u v e d A B) {i j : ι}
    (hi : Axis f m e (x i) (u i)) (hj : Axis f m e (x j) (u j))
    (gi : Axis f m d (y i) (v i)) (gj : Axis f m d (y j) (v j))
    (he : u i = u j) : i = j := by
  have hh : v i = v j := by rw [h.rel, h.rel, he]
  rw [he] at hi
  rw [hh] at gi
  rcases hi.same h.odd hj with h1|h1
  · exact h.inj h1
  rcases gi.same h.odd gj with h2|h2
  · exact h.toLine.injY h2
  rw [h.eq, h.eq] at h2
  exact (h.nz (by linear_combination (h2 - b * h1) / 2)).elim
end
end Sept
