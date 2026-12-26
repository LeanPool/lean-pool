/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.ColumnGeometry.FlagFacts
public import LeanPool.ColumnGeometry.FlagChain
import Mathlib.Tactic.IntervalCases

/-!
# Sharp support bounds at the remaining ranks

At rank six, seven blank positions would supply three doubled labels. Their sum
would give an additional annihilating functional outside the counted labels.
-/

@[expose] public section

namespace Flag48
open LeanPool.ColumnGeometry LeanPool.ColumnGeometry.Sharp Finset Module

noncomputable section

open scoped Classical in
lemma split {U V : Code} (sub : C ≤ V) :
    (blank U).card ≤ 2 * (labels V U).card ∧
    (blank U).card ≤ (labels V U).card + ((blank U).filter (· ∈ copies)).card := by
  have q (P : Position → Prop) [DecidablePred P]
      (t : ∀ i j, P i → P j → (i ∈ copies ↔ j ∈ copies)) :
      ((blank U).filter P).card ≤ (labels V U).card := by
    apply card_le_card_of_injOn (col V)
    · exact fun i hi => mem_image_of_mem _ (mem_filter.mp hi).1
    · intro i hi j hj e
      exact separation i j (t i j (mem_filter.mp hi).2 (mem_filter.mp hj).2)
        (fun r => DFunLike.congr_fun e ⟨rows r, sub (row_mem r)⟩)
  have a := q (· ∈ copies) (fun _ _ h k => iff_of_true h k)
  have b := q (· ∉ copies) (fun _ _ h k => iff_of_false h k)
  have c := card_filter_add_card_filter_not (s := blank U) (· ∈ copies)
  omega

open scoped Classical in
lemma highC {U : Code} (sub : U ≤ C) (r : ℕ) (hr : 7 ≤ r) (le : r ≤ 8)
    (e : finrank (ZMod 2) U = r) :
    required false r ≤ support U := by
  have nz : 0 ∉ labels C U := by
    intro h
    obtain ⟨j, _, f⟩ := mem_image.mp h
    obtain ⟨x, n⟩ := spec.2.1 j
    exact n (DFunLike.congr_fun f x)
  have a := cap sub (insert 0 (labels C U)) (by
    intro l hl x hx
    rcases mem_insert.mp hl with rfl | t
    · rfl
    exact annihilate t x hx)
  rw [card_insert_of_notMem nz, e, show finrank (ZMod 2) C = 8 from spec.1] at a
  have b := (split (U := U) (le_refl C)).1
  unfold support
  interval_cases r
  · change (labels C U).card + 1 ≤ 2 at a
    change 46 ≤ _
    omega
  · change (labels C U).card + 1 ≤ 1 at a
    change 48 ≤ _
    omega

open scoped Classical in
lemma six {U : Code} (sub : U ≤ D) (e : finrank (ZMod 2) U = 6)
    (bound : (labels D U).card ≤ 4) : (blank U).card ≤ 6 := by
  obtain ⟨h, t⟩ := split (U := U) leCD
  by_contra! bad
  obtain ⟨a, b, c, ha, hb, hc, ab, ac, bc⟩ := two_lt_card_iff.mp
    (show 2 < ((blank U).filter (· ∈ copies)).card by omega)
  obtain ⟨za, ca⟩ := mem_filter.mp ha
  obtain ⟨zb, cb⟩ := mem_filter.mp hb
  obtain ⟨zc, cc⟩ := mem_filter.mp hc
  let f := col D a + col D b + col D c
  have miss : f ∉ labels D U := by
    intro g
    obtain ⟨j, _, eq⟩ := mem_image.mp g
    obtain ⟨i, ne⟩ := missing a ca b cb c cc ab ac bc j
    exact ne (DFunLike.congr_fun eq.symm ⟨_, leCD (row_mem i)⟩)
  have v := capD sub (insert f (labels D U)) (by
    intro l hl x hx
    rcases mem_insert.mp hl with rfl | g
    · change x.val a + x.val b + x.val c = 0
      rw [show x.val a = 0 from (mem_filter.mp za).2 ⟨_, hx⟩,
          show x.val b = 0 from (mem_filter.mp zb).2 ⟨_, hx⟩,
          show x.val c = 0 from (mem_filter.mp zc).2 ⟨_, hx⟩, add_zero, add_zero]
    exact annihilate g x hx) (by
    intro l hl
    rcases mem_insert.mp hl with rfl | g
    · exact (by decide : (1 : K) + 1 + 1 = 1)
    exact one_eval g)
  rw [card_insert_of_notMem miss, e] at v
  norm_num at v
  omega

open scoped Classical in
lemma highD {U : Code} (sub : U ≤ D) (r : ℕ) (hr : 6 ≤ r) (le : r ≤ 9)
    (e : finrank (ZMod 2) U = r) :
    required true r ≤ support U := by
  have v := capD sub (labels D U) (fun _ h => annihilate h) (fun _ h => one_eval h)
  rw [e] at v
  have b := (split (U := U) leCD).1
  unfold support
  by_cases p : r = 6
  · rw [p] at v e ⊢
    change 2 * (labels D U).card ≤ 8 at v
    have s := six sub e (by omega)
    change 42 ≤ _
    omega
  have u : 7 ≤ r := by omega
  interval_cases r <;> norm_num [required] at v ⊢ <;> omega

end

end Flag48
