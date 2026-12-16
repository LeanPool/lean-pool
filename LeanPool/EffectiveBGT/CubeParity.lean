/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.CubeFaces

/-! A cubical intermediate value principle. Each coordinate has a
separate label. Some unit cube sees a change in all the labels. -/

@[expose] public noncomputable section
namespace BGT.Cube
open Finset

variable {ι : Type} [DecidableEq ι] [Fintype ι] {i j : ι} {J I : Finset ι}
    {x y : Grid ι} {n : ℕ}

/-- The condition that a binary label is constant on every vertex of a unit face. -/
def Flat (b : Grid ι → ZMod 2) (J : Finset ι) (x : Grid ι) :=
  ∃ c, ∀ y ∈ offsets J 2, b (x + y) = c

theorem subface {b : Grid ι → ZMod 2} (flat : Flat b J x) (ij : i ∈ J) {r : ℕ} (hr : r < 2) :
    Flat b (J.erase i) (x + shift i r) := by
  obtain ⟨c, h⟩ := flat
  refine ⟨c, fun y hy => ?_⟩
  rw [add_assoc]
  apply h
  apply offset_mem.mpr
  intro j
  by_cases e : j = i
  · subst j
    rw [ite_eq_left ij, Pi.add_apply, shift_same, face_zero hy, add_zero]
    exact hr
  simpa [shift_diff e, mem_erase, e] using offset_mem.mp hy j

theorem zero_offset (J : Finset ι) : (0 : Grid ι) ∈ offsets J 2 :=
  offset_mem.mpr fun _ => by split <;> simp

theorem weighted_closed (A : Form ι) (h : d A = 0)
    {b : Grid ι → ZMod 2} (flat : Flat b J x) :
    d (fun I y => b y * A I y) J x = 0 := by
  obtain ⟨c, u⟩ := flat
  have v : b x = c := by simpa using u 0 (zero_offset J)
  calc
    _ = c * d A J x := by
      unfold d
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have g : b (x + shift i 1) = c := by
        apply u
        apply offset_mem.mpr
        intro j
        by_cases e : j = i
        · simp [e, hi]
        simp [shift_diff e]
      simp only [v, g, mul_add]
    _ = _ := by simp [h]

/-- A closed cochain that vanishes on flat faces in the selected directions and has total one on
each selected coordinate face. -/
def Certificate (b : ι → Grid ι → ZMod 2) (n : ℕ) (I : Finset ι) (A : Form ι) :=
  d A = 0 ∧
  (∀ J x, ∀ i ∈ I, Flat (b i) J x → A J x = 0) ∧
  (∀ x, (∀ i ∈ I, x i = 0) → total n A I x = 1)

variable {b : ι → Grid ι → ZMod 2}
    (low : ∀ i x, x i = 0 → b i x = 0) (high : ∀ i x, x i = n → b i x = 1)

include low high in
theorem certificate (I : Finset ι) : ∃ A, Certificate b n I A := by
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ => 1,?_, by simp, by simp [total]⟩
    funext J x
    simp [d, cancel]
  | @insert i I out ih =>
    obtain ⟨A, h, flat, count⟩ := ih
    let B : Form ι := fun J x => b i x * A J x
    refine ⟨d B, closed _,?_,?_⟩
    · intro J x j hj f
      rcases mem_insert.mp hj with rfl|e
      · exact weighted_closed A h f
      apply sum_eq_zero
      intro k hk
      have lo : Flat (b j) (J.erase k) x := by simpa using subface f hk (by decide : 0 < 2)
      have hi := subface f hk (by decide : 1 < 2)
      simp [B, flat _ _ j e lo, flat _ _ j e hi]
    intro x hx
    have xi := hx i (mem_insert_self _ _)
    rw [stokes, sum_eq_single_of_mem i (mem_insert_self _ _), erase_insert out]
    · have off {y : Grid ι} (hy : y ∈ offsets I n) : y i = 0 := by
        simpa [out] using offset_mem.mp hy i
      have lo : total n B I x = 0 := by
        apply sum_eq_zero
        intro y hy
        have a := low i (x + y) (by rw [Pi.add_apply, xi, off hy, zero_add])
        simp [B, a]
      rw [lo, zero_add, ← count (x + shift i n) (by
        intro j hj
        have ne : j ≠ i := fun e => out (e ▸ hj)
        rw [Pi.add_apply, hx _ (mem_insert_of_mem hj), shift_diff ne, add_zero])]
      apply sum_congr rfl
      intro y hy
      have a := high i (x + shift i n + y) (by
        rw [Pi.add_apply, Pi.add_apply, xi, shift_same, off hy, zero_add, add_zero])
      simp [B, a]
    intro j hj ne
    have aj := mem_of_mem_insert_of_ne hj ne
    let J := (insert i I).erase j
    have side (y : Grid ι) (hy : y j = 0 ∨ y j = n) : total n B J y = 0 := by
      apply sum_eq_zero
      intro z hz
      have const : Flat (b j) J (y + z) := by
        rcases hy with eq|eq
        · refine ⟨0, fun w hw => low j _ ?_⟩
          rw [Pi.add_apply, Pi.add_apply, eq, face_zero hz, face_zero hw, zero_add, zero_add]
        refine ⟨1, fun w hw => high j _ ?_⟩
        rw [Pi.add_apply, Pi.add_apply, eq, face_zero hz, face_zero hw, add_zero, add_zero]
      simp [B, flat _ _ j aj const]
    exact (congrArg₂ (·+·) (side x (Or.inl (hx _ hj)))
      (side (x + shift j n) (Or.inr (by rw [Pi.add_apply, hx _ hj, shift_same, zero_add])))).trans
        (add_zero _)

include low high in
theorem changing_cube :
    ∃ x ∈ offsets (univ : Finset ι) n, ∀ i, ∃ y ∈ offsets univ 2, b i (x + y) ≠ b i x := by
  obtain ⟨A, _, flat, vol⟩ := certificate low high univ
  have nonzero : total n A univ 0 ≠ 0 := by rw [vol 0 (by simp)]; exact one_ne_zero
  obtain ⟨x, hx, t⟩ := exists_ne_zero_of_sum_ne_zero nonzero
  refine ⟨x, hx, fun i => ?_⟩
  by_contra! h
  exact t (flat _ _ _ (mem_univ i) ⟨b i x, fun y hy => by rw [zero_add]; exact h y hy⟩)

end BGT.Cube
