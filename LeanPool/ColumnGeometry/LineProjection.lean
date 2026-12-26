/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.ColumnGeometry.Sharp43
public import LeanPool.ColumnGeometry.Plane
import all LeanPool.ColumnGeometry.Spectrum
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.VecNotation

/-!
# Projecting away a line of five positions

The plane bound forces the remaining positions to be distinct and nonzero
after restriction to the equality kernel and translation by the anchor.
-/

@[expose] public section

namespace LeanPool.ColumnGeometry.Obstruction
open Finset Module

noncomputable section

variable (C : Code) (dim : finrank (ZMod 2) C = 8) (hw : AllowedWeights C)

variable (a b : Position)

open scoped Classical in
/-- Every word agreeing at the anchors has the same value at this position. -/
def common (j : Position) := ∀ x : C, x.val b = x.val a → x.val j = x.val a

include dim hw

open scoped Classical in
lemma add_position (S : Finset Position) (h : ∀ j ∈ S, common C a b j)
    (d : Position) : (insert d S).card ≤ 6 := by
  apply PairEnergy.Six.spanTwo C dim hw a ![b, d]
  intro x hx j hj
  rcases mem_insert.mp hj with rfl | i
  · exact hx 1
  exact h _ i x (hx 0)

open scoped Classical in
lemma line_large (S : Finset Position) (h : ∀ j ∈ S, common C a b j)
    (big : 5 ≤ S.card) :
    S.card = 5 ∧
      (∀ i ∉ S, ¬common C a b i) ∧
      ∀ i ∉ S, ∀ j ∉ S, i ≠ j →
        ∃ x : C, x.val b = x.val a ∧ x.val i ≠ x.val j := by
  have sm := (card_le_card (subset_insert a S)).trans (add_position C dim hw a b S h a)
  have outside : ∃ d, d ∉ S := by
    by_contra! hx
    have c := card_le_card (show (univ : Finset Position) ⊆ S from fun i _ => hx i)
    simp [Position] at c
    omega
  obtain ⟨d, hd⟩ := outside
  have v := add_position C dim hw a b S h d
  rw [card_insert_of_notMem hd] at v
  have u (i) (hi : i ∉ S) (j) (hj : j ∉ S) (ne : i ≠ j)
      (cover : ∀ x : C, x.val b = x.val a → x.val i = x.val a → x.val j = x.val a) : False := by
    have low : (insert j (insert i S)).card ≤ 6 := by
      apply PairEnergy.Six.spanTwo C dim hw a ![b, i]
      intro x hx k hk
      simp only [mem_insert] at hk
      rcases hk with rfl | rfl | m
      · exact cover _ (hx 0) (hx 1)
      · exact hx 1
      exact h _ m x (hx 0)
    rw [card_insert_of_notMem (by simp [Ne.symm ne, hj]), card_insert_of_notMem hi] at low
    omega
  refine ⟨by omega, ?_, ?_⟩
  · intro i hi ci
    have out : ∃ j, j ∉ insert i S := by
      by_contra! hn
      have c := card_le_card (show (univ : Finset Position) ⊆ insert i S from fun j _ => hn j)
      rw [card_insert_of_notMem hi] at c
      simp [Position] at c
      omega
    obtain ⟨j, hj⟩ := out
    simp only [mem_insert, not_or] at hj
    exact u j hj.2 i hi hj.1 (fun x l _ => ci x l)
  · intro i hi j hj ne
    by_contra! hn
    exact u i hi j hj ne (fun x l r => (hn x l).symm.trans r)

open scoped Classical in
lemma selected (S : Finset Position) (h : ∀ j ∈ S, common C a b j)
    (ne : ∃ x : C, x.val b ≠ x.val a) : S.card ≤ 4 := by
  by_contra! big
  obtain ⟨sc, nz, sep⟩ := line_large C dim hw a b S h big
  let L : C →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => x.val b - x.val a
      map_add' := by intro x y; simp; abel
      map_smul' := by intro t x; simp [mul_sub] }
  have onto : Function.Surjective L := by
    obtain ⟨u, w⟩ := ne
    have z : L u ≠ 0 := sub_ne_zero.mpr w
    intro t
    exact ⟨(t / L u) • u, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ z]⟩
  let G := LinearMap.ker L
  let : Fintype G := Fintype.ofFinite G
  have n : Fintype.card G = 128 := by
    have t := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto] at t
    simp [dim] at t
    have rank : finrank (ZMod 2) G = 7 := by
      change finrank (ZMod 2) (LinearMap.ker L) = 7
      omega
    rw [Module.card_eq_pow_finrank (K := ZMod 2), rank, ZMod.card]
    decide
  have e (x : G) : x + x = 0 := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact (by decide : ∀ y : ZMod 2, y + y = 0) (x.val.val i)
  have size : Fintype.card ↥(Sᶜ) = 43 := by simp [Position, sc]
  let r : Fin 43 ≃ ↥(Sᶜ) := (Fintype.equivFinOfCardEq size).symm
  have miss (i) : (r i).val ∉ S := mem_compl.mp (r i).property
  let g (i : Position) : G →+ ZMod 2 :=
    ⟨⟨fun x => x.val.val i + x.val.val a, by simp⟩, by intro x y; simp; abel⟩
  let c := fun i => g (r i).val
  refine spectrum_impossible e n c ⟨?_, ?_, ?_⟩
  · intro i z
    apply nz _ (miss i)
    intro x y
    let v : G := ⟨x, show L x = 0 from sub_eq_zero.mpr y⟩
    exact (by decide : ∀ p q : ZMod 2, p + q = 0 → p = q) _ _ (DFunLike.congr_fun z v)
  · intro i j eq
    by_contra ij
    obtain ⟨x, u, t⟩ := sep _ (miss i) _ (miss j) (fun l => ij (r.injective (Subtype.ext l)))
    let v : G := ⟨x, show L x = 0 from sub_eq_zero.mpr u⟩
    exact t (add_right_cancel (b := x.val a) (DFunLike.congr_fun eq v))
  · intro x ux
    let z := x.val
    have u : z ≠ 0 := fun t => ux (Subtype.ext t)
    have t : z.val b = z.val a := sub_eq_zero.mp (show L z = 0 from x.property)
    have s : spec c x = ∑ i ∈ Sᶜ, sign (g i x) := by
      unfold spec
      conv_rhs => rw [← sum_attach]
      exact Equiv.sum_comp r (fun i => sign (g i.val x))
    have f : ∑ i ∈ S, sign (g i x) = 5 := by
      have v (i) (hi : i ∈ S) : sign (g i x) = 1 := by
        change sign (z.val i + z.val a) = 1
        rw [h i hi z t]
        exact (by decide : ∀ y : ZMod 2, sign (y + y) = 1) _
      rw [sum_congr rfl v]
      simp [sc]
    have all : ∑ i, sign (g i x) = (48 - 2 * (weight z.val : ℤ)) * sign (z.val a) := by
      have row (i : Position) : sign (g i x) =
          (1 - 2 * (if z.val i ≠ 0 then (1 : ℤ) else 0)) * sign (z.val a) := by
        change sign (z.val i + z.val a) = _
        rw [sign_add]
        by_cases i0 : z.val i = 0 <;> simp [sign, i0]
      simp only [row, ← sum_mul, sum_sub_distrib, ← mul_sum, sum_boole]
      simp [weight, Position]
    have m := sum_add_sum_compl S (fun i => sign (g i x))
    rw [f, ←s, all] at m
    rcases hw z u with y | y | y <;> rw [y] at m <;> unfold sign at m <;>
      split at m <;> norm_num at m <;> omega

end

end LeanPool.ColumnGeometry.Obstruction
