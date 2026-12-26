/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/

/-
Original source notice

MIT License

Copyright (c) 2026 Ranbaixin

Permission is hereby granted, free of charge, to any person obtaining a copy of this software
and associated documentation files (the "Software"), to deal in the Software without
restriction, including without limitation the rights to use, copy, modify, merge, publish,
distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the
Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING
BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/
module

public import LeanPool.Distance42.FourBound
public import LeanPool.Distance42.FourSharp
public import LeanPool.Distance42.SixSharp
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finiteness

/-!
# Dimensions in the equality case of the length-42 bound

The binary code is given by 42 linear functionals on a finite message space.
Zeros and repetitions among the functionals are allowed. No divisibility
assumption is needed. A word of weight 32 leaves ten residual positions.
-/

@[expose] public section
namespace Residual42
open Finset FlatMoments FlatGap.HighSupport
noncomputable section

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
  (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2))

open scoped Classical in
private theorem bit_one : ∀ b : ZMod 2, b ≠ 0 → b = 1 := by decide
private theorem bit_double : ∀ b : ZMod 2, b + b = 0 := by decide

open scoped Classical in
/-- Positions where the message evaluates to zero. -/
private def residual (u : V) : Finset (Fin 42) :=
  univ.filter fun j => i j u = 0

open scoped Classical in
private theorem ten (u : V) (hu : weight i u = 32) :
    (residual i u).card = 10 := by
  have total := card_filter_add_card_filter_not (s := univ) (fun j => i j u = 0)
  rw [card_univ, Fintype.card_fin] at total
  change (residual i u).card + weight i u = 42 at total
  omega

open scoped Classical in
private theorem support (u : V) (hu : weight i u = 32) : ∃ j, i j u = 1 := by
  have hp : 0 < (univ.filter fun j => i j u ≠ 0).card := by
    change 0 < weight i u
    omega
  obtain ⟨j,hj⟩ := card_pos.mp hp
  exact ⟨j,bit_one _ (mem_filter.mp hj).2⟩

open scoped Classical in
/-- Away from the two kernel messages, the residual weight is at least four. -/
private theorem six_zeros (hw : ∀ x, x ≠ 0 → 20 ≤ weight i x)
    (u : V) (hu : weight i u = 32) (x : V) (h : x ≠ 0) (h' : x ≠ u) :
    (zeros i u x).card ≤ 6 := by
  have hx := hw x h
  have hxu := hw (x+u) fun e => h' (eq_of_add_zero e)
  have d := double i u x
  omega

variable [Fintype V]

open scoped Classical in
/-- Pack the radius-one balls after puncturing a residual coordinate.
At the puncture store one bit distinguishing messages that differ by u. -/
theorem packing (hw : ∀ x, x ≠ 0 → 20 ≤ weight i x)
    (u : V) (hu : weight i u = 32) : Fintype.card V * 10 ≤ 2 ^ 10 := by
  let T := residual i u
  have hT : T.card = 10 := ten i u hu
  obtain ⟨s,hs⟩ := support i u hu
  obtain ⟨a',ha'⟩ := card_pos.mp (show 0 < T.card by omega)
  let a : ↥T := ⟨a',ha'⟩
  let pack (p : V × ↥T) (t : ↥T) : ZMod 2 :=
    if t = a then i s p.1 else i t.val p.1 + (if t = p.2 then 1 else 0)
  have inj : Function.Injective pack := by
    rintro ⟨v,j⟩ ⟨w,k⟩ e
    have tag : i s v = i s w := by simpa [pack] using congrFun e a
    have same : v = w := by
      by_contra ne
      have h : v+w ≠ 0 := fun h => ne (eq_of_add_zero h)
      have h' : v+w ≠ u := by
        intro f
        have g := congrArg (i s) f
        rw [map_add,tag,bit_double,hs] at g
        exact zero_ne_one g
      let Z := zeros i u (v+w)
      have small : Z.card ≤ 6 := six_zeros i hw u hu _ h h'
      have sub : T ⊆ insert a.val (insert j.val (insert k.val Z)) := by
        intro r hr
        let t : ↥T := ⟨r,hr⟩
        simp only [mem_insert]
        by_cases ha : t = a
        · exact Or.inl (congrArg Subtype.val ha)
        by_cases hj : t = j
        · exact Or.inr (Or.inl (congrArg Subtype.val hj))
        by_cases hk : t = k
        · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val hk)))
        have er : i r v = i r w := by
          simpa [pack,ha,hj,hk] using congrFun e t
        refine Or.inr (Or.inr (Or.inr (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hr).2, ?_⟩)))
        rw [map_add,er,bit_double]
      have h0 := card_le_card sub
      have h1 := card_insert_le a.val (insert j.val (insert k.val Z))
      have h2 := card_insert_le j.val (insert k.val Z)
      have h3 := card_insert_le k.val Z
      omega
    subst w
    have marker : j = k := by
      by_contra ne
      by_cases hj : j = a
      · have hk : k ≠ a := fun h => ne (hj.trans h.symm)
        exact ne (show k = j by simpa [pack,hk] using congrFun e k).symm
      simpa [pack,hj,ne] using congrFun e j
    rw [marker]
  have bound := Fintype.card_le_of_injective pack inj
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, ZMod.card, hT] at bound
  exact bound

open scoped Classical in
/-- The four weight-28 words, together with the high word, give 32 distinct
linear combinations. The two uncovered residual positions have bit 1 on all
four words. Adding one of these positions to a position in the zero pair of
a single word extracts its coefficient. -/
theorem lower (hw : ∀ x, x ≠ 0 → 20 ≤ weight i x)
    (u : V) (hu : 32 ≤ weight i u) (he : count i 28 = 4) :
    weight i u = 32 ∧ 32 ≤ Fintype.card V := by
  let B := univ.filter fun y => weight i y = 28
  have hB : B.card = 4 := he
  have row (y : V) (hy : y ∈ B) : weight i y = 28 := (mem_filter.mp hy).2
  have each (y : V) (hy : y ∈ B) :
      weight i u = 32 ∧ (zeros i u y).card = 2 := by
    obtain ⟨z,hz,hne⟩ := exists_mem_ne (show 1 < B.card by omega) y
    obtain ⟨h,h',_⟩ := pair i hw u hu y z (row y hy) (row z hz) hne.symm
    exact ⟨h,h'⟩
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < B.card by omega)
  have h32 := (each b hb).1
  refine ⟨h32,?_⟩
  have disj : (B : Set V).PairwiseDisjoint (zeros i u) := by
    intro y hy z hz hne
    exact (pair i hw u hu y z (row y hy) (row z hz) hne).2.2
  have small : (B.biUnion (zeros i u)).card < (residual i u).card := by
    rw [card_biUnion disj, sum_const_nat (fun y hy => (each y hy).2), hB, ten i u h32]
    decide
  obtain ⟨r,hr,out⟩ := exists_mem_notMem_of_card_lt_card small
  have ru : i r u = 0 := (mem_filter.mp hr).2
  have common (z : ↥B) : i r z.val = 1 := by
    apply bit_one
    intro h
    exact out (mem_biUnion.mpr ⟨z.val,z.property,mem_filter.mpr ⟨mem_univ _,ru,h⟩⟩)
  let combine (p : (↥B → ZMod 2) × ZMod 2) : V :=
    (∑ z : ↥B, p.1 z • z.val) + p.2 • u
  have inj : Function.Injective combine := by
    rintro ⟨f,c⟩ ⟨g,d⟩ e
    have fg : f = g := by
      funext y
      obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (zeros i u y.val).card by
        rw [(each _ y.property).2]
        decide)
      obtain ⟨ju,jy⟩ := (mem_filter.mp hj).2
      let L := i r + i j
      have Lu : L u = 0 := by simp [L,ru,ju]
      have Lz (z : ↥B) : L z.val = if z = y then 1 else 0 := by
        by_cases h : z = y
        · subst z
          simp [L,common,jy]
        have jz : i j z.val = 1 := by
          apply bit_one
          intro h'
          have ne : z.val ≠ y.val := fun q => h (Subtype.ext q)
          have sep := disj z.property y.property ne
          exact disjoint_left.mp sep (mem_filter.mpr ⟨mem_univ _,ju,h'⟩) hj
        rw [ite_eq_right h, show L = i r + i j from rfl, LinearMap.add_apply,
          common, jz, bit_double]
      have recover (p : (↥B → ZMod 2) × ZMod 2) : L (combine p) = p.1 y := by
        simp only [combine, map_add, map_sum, map_smul, Lu, Lz]
        simp [smul_eq_mul,mul_ite]
      have eq := congrArg L e
      rw [recover,recover] at eq
      exact eq
    subst g
    obtain ⟨s,hs⟩ := support i u h32
    have eq : c • u = d • u := add_left_cancel e
    have cd : c = d := by simpa [map_smul,hs,smul_eq_mul] using congrArg (i s) eq
    rw [cd]
  have bound := Fintype.card_le_of_injective combine inj
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,ZMod.card,hB] at bound
  exact bound

open scoped Classical in
/-- With a word of weight at least 32 present, four words of weight 28
force the message dimension to be five or six. -/
theorem equality_finrank (hw : ∀ x, x ≠ 0 → 20 ≤ weight i x)
    (u : V) (hu : 32 ≤ weight i u) (he : count i 28 = 4) :
    Module.finrank (ZMod 2) V = 5 ∨ Module.finrank (ZMod 2) V = 6 := by
  obtain ⟨h32,lo⟩ := lower i hw u hu he
  have hi := packing i hw u h32
  rw [Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card] at lo hi
  have ge : 5 ≤ Module.finrank (ZMod 2) V := by
    by_contra! h
    have := Nat.pow_le_pow_right (show 0 < 2 by decide)
      (show Module.finrank (ZMod 2) V ≤ 4 by omega)
    omega
  have le : Module.finrank (ZMod 2) V ≤ 6 := by
    by_contra! h
    have := Nat.pow_le_pow_right (show 0 < 2 by decide)
      (show 7 ≤ Module.finrank (ZMod 2) V by omega)
    omega
  omega

open scoped Classical in
/-- Off the two equality dimensions the four-word bound drops by at least one. -/
theorem strict_away (hw : ∀ x, x ≠ 0 → 20 ≤ weight i x)
    (u : V) (hu : 32 ≤ weight i u)
    (h5 : Module.finrank (ZMod 2) V ≠ 5) (h6 : Module.finrank (ZMod 2) V ≠ 6) :
    count i 28 ≤ 3 := by
  have le := FlatGap.high_weight_four i hw u hu
  by_contra! bad
  exact (equality_finrank i hw u hu (by omega)).elim h5 h6

open scoped Classical in
/-- Exact dimensions for attaining the bound. Both directions use the same
minimum-distance and high-weight inequalities. -/
theorem equality_dimensions (k : ℕ) :
    (∃ i : Fin 42 → ((Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2),
      (∀ x, x ≠ 0 → 20 ≤ weight i x) ∧ (∃ u, 32 ≤ weight i u) ∧ count i 28 = 4) ↔
    k = 5 ∨ k = 6 := by
  constructor
  · rintro ⟨i,hw,⟨u,hu⟩,he⟩
    simpa only [Module.finrank_pi,Fintype.card_fin] using equality_finrank i hw u hu he
  rintro (rfl|rfl)
  · obtain ⟨i,hw,⟨u,hu⟩,he⟩ := FlatGap.four_attained
    exact ⟨i,hw,⟨u,hu.ge⟩,he⟩
  obtain ⟨i,hw,⟨u,hu⟩,he⟩ := FlatGap.four_attained_six
  exact ⟨i,hw,⟨u,hu.ge⟩,he⟩

end
end Residual42
