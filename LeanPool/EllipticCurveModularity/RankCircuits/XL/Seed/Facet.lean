/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Seed.Trio
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Gal.GRep

import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-! # A small calculation in GL₂(𝔽₃) -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed

namespace Facet
open Gal
open scoped Matrix
open scoped Classical in
/-- The field with three elements. -/
abbrev k := ZMod trio
open scoped Classical in
/-- The group `GL₂(F_3)`. -/
abbrev G := (Mat k)ˣ

open scoped Classical in
/-- The order-three matrix `[[0,-1],[1,-1]]`. -/
def u : G := ⟨!![0,-1; 1,-1], !![-1,1; -1,0], by decide, by decide⟩
open scoped Classical in
/-- The diagonal matrix `diag(-1, 1)`. -/
def j : G := ⟨!![-1,0; 0,1], !![-1,0; 0,1], by decide, by decide⟩
open scoped Classical in
/-- The central element `-1`. -/
def z : G := -1
open scoped Classical in
/-- The product `u * j`. -/
def t := u * j
open scoped Classical in
/-- The product `j * t * u * t`. -/
def b := j * t * u * t

open scoped Classical in
lemma u_cube : u ^ 3 = 1 := by decide
open scoped Classical in
lemma j_sq : j ^ 2 = 1 := by decide
open scoped Classical in
lemma t_four : t ^ 4 = z := by decide

open scoped Classical in
lemma bu : b * u * b⁻¹ = u ^ 2 := by decide
open scoped Classical in
lemma bt : b * t * b⁻¹ = t ^ 3 := by decide

open scoped Classical in
private def combine (a b : List G) := a.flatMap (fun x ↦ b.map (x * ·))
open scoped Classical in
private def A := [1,u,u^2]
open scoped Classical in
private def B := [1,t,t^2,t^3]
open scoped Classical in
private def H := [1,b]
open scoped Classical in
private def U := combine B H
open scoped Classical in
private def T := combine A H
open scoped Classical in
private def J := combine (combine A B) [u^2]

open scoped Classical in
private def row (x : G) (l : List G) := l.map (fun h ↦ h * x * h⁻¹)

open scoped Classical in
private def table := 1 :: z :: (row u U ++ row (z*u) U ++
    row t T ++ row (z*t) T ++ row (t^2) T ++ row j J)

open scoped Classical in
private def tag (g : G) : ℕ :=
  let M := g.val
  ((M 0 0).val * 3 + (M 0 1).val) * 9 + ((M 1 0).val * 3 + (M 1 1).val)

open scoped Classical in
private lemma nodup : (table.map tag).Nodup := by decide +kernel

open scoped Classical in
private lemma table_nodup : table.Nodup := List.Nodup.of_map tag nodup

open scoped Classical in
lemma card : Fintype.card G = 48 := by
  rw [← Nat.card_eq_fintype_card]
  refine (Matrix.card_GL_field (𝔽 := k) 2).trans ?_
  rw [show Fintype.card k = 3 from ZMod.card _, Fin.prod_univ_two]
  decide

open scoped Classical in
private lemma table_univ : table.toFinset = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [List.toFinset_card_of_nodup table_nodup,card]
  rfl

open scoped Classical in
lemma tally (f : G → ℂ) (cf : ∀ h g, f (h * g * h⁻¹) = f g) :
    ∑ g, f g = f 1 + f z + 8*f u + 8*f (z*u) + 6*f t + 6*f (z*t) + 6*f (t^2) + 12*f j := by
  have e (x l) : ((row x l).map f).sum = l.length * f x := by
    rw [row,List.map_map,Function.comp_def,
      List.map_congr_left (g := Function.const G (f x)) (fun h _ ↦ cf h x),
      List.map_const,List.sum_replicate,nsmul_eq_mul]
  rw [← table_univ,List.sum_toFinset _ table_nodup,table]
  simp only [List.map_cons,List.map_append,List.sum_cons,List.sum_append,e]
  rw [show U.length = 8 from rfl, show T.length = 6 from rfl,show J.length = 12 from rfl]
  push_cast; ring

open scoped Classical in
private def Good (D : Subgroup G) (l : List G) : Prop := ∀ g ∈ l, g ∈ D

open scoped Classical in
private lemma via_univ {α : Type} [DecidableEq α] [Fintype α] (l : List α)
    (h : l.toFinset = Finset.univ) (a : α) : a ∈ l := by
  rw [← List.mem_toFinset, h]; exact Finset.mem_univ a

open scoped Classical in
lemma generated (D : Subgroup G) (hu : u ∈ D) (hj : j ∈ D) (g : G) : g ∈ D := by
  have one := D.one_mem
  have ht : t ∈ D := D.mul_mem hu hj
  have hz : z ∈ D := t_four ▸ D.pow_mem ht _
  have hb : b ∈ D := D.mul_mem (D.mul_mem (D.mul_mem hj ht) hu) ht
  have com {l m} (hl : Good D l) (hm : Good D m) : Good D (combine l m) := by
    simp only [Good,combine,List.mem_flatMap,List.mem_map]
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact D.mul_mem (hl x hx) (hm y hy)
  have ha : Good D A := by simp [Good,A,hu,D.pow_mem hu]
  have hc : Good D B := by simp [Good,B,ht,D.pow_mem ht]
  have hh : Good D H := by simp [Good,H,hb]
  have row' {x l} (hx : x ∈ D) (hl : Good D l) : Good D (row x l) := by
    simp only [Good,row,List.mem_map]
    rintro _ ⟨a,h,rfl⟩
    exact D.mul_mem (D.mul_mem (hl a h) hx) (D.inv_mem (hl a h))
  have hg : g ∈ table := via_univ table table_univ g
  simp only [table,List.mem_cons,List.mem_append,or_assoc] at hg
  rcases hg with rfl|rfl|e|e|e|e|e|e
  · exact one
  · exact hz
  · exact row' hu (com hc hh) g e
  · exact row' (D.mul_mem hz hu) (com hc hh) g e
  · exact row' ht (com ha hh) g e
  · exact row' (D.mul_mem hz ht) (com ha hh) g e
  · exact row' (D.pow_mem ht 2) (com ha hh) g e
  · exact row' hj (com (com ha hc) (show Good D [u^2] by simp [Good,D.pow_mem hu])) g e

open scoped Classical in
/-- Every power of `a` that squares to `1` has determinant `1`. -/
def Frost (a : G) : Prop := ∀ i : ℕ, i < orderOf a →
  (a^i)^2 = 1 → (a^i).val.det = 1

open scoped Classical in
/-- The product `-u`. -/
def v := z*u

open scoped Classical in
lemma order_z : orderOf z = 2 := (orderOf_eq_iff (by decide : 0 < 2)).mpr (by decide)
open scoped Classical in
lemma frost_z : Frost z := by
  simp only [Frost,order_z,Matrix.det_fin_two]
  decide

open scoped Classical in
lemma order_u : orderOf u = 3 := (orderOf_eq_iff (by decide : 0 < 3)).mpr (by decide)
open scoped Classical in
lemma frost_u : Frost u := by
  simp only [Frost,order_u,Matrix.det_fin_two]
  decide

open scoped Classical in
lemma order_t : orderOf t = 8 := (orderOf_eq_iff (by decide : 0 < 8)).mpr (by decide)
open scoped Classical in
lemma frost_t : Frost t := by
  simp only [Frost,order_t,Matrix.det_fin_two]
  decide

open scoped Classical in
lemma order_v : orderOf v = 6 := (orderOf_eq_iff (by decide : 0 < 6)).mpr (by decide)
open scoped Classical in
lemma frost_v : Frost v := by
  simp only [Frost,order_v,Matrix.det_fin_two]
  decide

open scoped Classical in
lemma frost_one : Frost 1 := by simp [Frost]

open scoped Classical in
lemma v_sq : v ^ 2 = u ^ 2 := by decide
open scoped Classical in
lemma v_cube : v ^ 3 = z := by decide
open scoped Classical in
lemma v_four : v ^ 4 = u := by decide
open scoped Classical in
lemma bv : b * v * b⁻¹ = v ^ 5 := by decide
open scoped Classical in
lemma t_five : t ^ 5 = z * t := by decide
open scoped Classical in
lemma bt_two : b * t^2 * b⁻¹ = t ^ 6 := by decide
open scoped Classical in
lemma bt_five : b * t^5 * b⁻¹ = t ^ 7 := by decide

end Facet
end OAI.NumberTheory.RankCircuits.XL.Seed
