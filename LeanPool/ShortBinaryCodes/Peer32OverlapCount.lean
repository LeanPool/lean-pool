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

public import LeanPool.ShortBinaryCodes.Peer32OverlapData
public import LeanPool.ShortBinaryCodes.Peer32Shell

/-! Separating the two kinds of vertices at distance two. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32.Layer
open Sep32 Metric
noncomputable section

variable {i j : ℕ} {E : Space 32}

theorem row_unique (hi : i < 5) (hj : j < 5)
    (g : E ∈ pairRow i) (t : E ∈ pairRow j) : i = j := by
  obtain ⟨_,_,a⟩ := member.mp g
  obtain ⟨_,_,b⟩ := member.mp t
  have h := label_invariant (area2_0_5.1 i (Nat.zero_le _) hi).1
    (area2_0_5.1 j (Nat.zero_le _) hj).1 (a.trans b.symm)
  have z : ∀ x y : Fin 5, key (cell stage2 x.val) = key (cell stage2 y.val) → x.val=y.val := by
    decide +kernel
  exact z ⟨i,hi⟩ ⟨j,hj⟩ h

theorem row_centre : E ∈ pairRow 4 ↔ Walk 0 D3 E := by
  have w := (area2_0_5.1 4 (by decide) (by decide)).1
  have z := w.trivial (by decide +kernel)
  rw [pairRow,member]
  simp only [point,z,one_mul,fixed_h]
  constructor
  · rintro ⟨_,_,e⟩
    rw [← e]
    exact Walk.nil _
  · exact fun p => ⟨0,0,p.zero⟩

theorem pair_shell :
    Shell 2 D3 E ↔ (E ∈ pairRow 1 ∨ E ∈ pairRow 3) ∨
      (E ∈ pairRow 0 ∨ E ∈ pairRow 2) := by
  have q : Exact 2 stage2 5 := one_step.succ area1_0_1 area2_0_5 done1_0_1
  rw [show 2 = 0+2 from rfl,refine_shell,q,← row_centre]
  constructor
  · rintro ⟨⟨n,_,h,v⟩,t⟩
    have small : n < 4 := by
      by_contra! w
      have e : n = 4 := by omega
      exact t (e ▸ v)
    interval_cases n
    · exact .inr (.inl v)
    · exact .inl (.inl v)
    · exact .inr (.inr v)
    · exact .inl (.inr v)
  · have get {n : ℕ} (h : n<4) (v : E ∈ pairRow n) :
        Covered 2 stage2 5 E ∧ ¬ E ∈ pairRow 4 :=
      ⟨⟨n,Nat.zero_le n,by omega,v⟩,fun t =>
        h.ne (row_unique (by omega) (by decide) v t)⟩
    rintro ((v|v)|(v|v)) <;> exact get (by decide) v

theorem one_of_pair (h : E ∈ pairRow 1 ∨ E ∈ pairRow 3) : overlap D3 E = 1 :=
  h.elim overlap_1 overlap_3

theorem two_of_pair (h : E ∈ pairRow 0 ∨ E ∈ pairRow 2) : overlap D3 E = 2 :=
  h.elim overlap_0 overlap_2

open scoped Classical in
theorem pair_count (hi : i < 4) (hj : j < 4) (ne : i ≠ j) :
    Nat.card {E : Space 32 // E ∈ pairRow i ∨ E ∈ pairRow j} = 310 := by
  have dis : Disjoint (pairRow i) (pairRow j) :=
    Finset.disjoint_left.mpr fun _ u v => ne (row_unique (by omega) (by omega) u v)
  have qty (x : ℕ) (h : x < 4) : (pairRow x).card = 155 := by
    have z : ∀ y : Fin 4, weight (cell stage2 y.val) = 155 := by decide +kernel
    exact (mass (area2_0_5.1 x (Nat.zero_le _) (by omega)).1).trans (z ⟨x,h⟩)
  have eq : Nat.card {E : Space 32 // E ∈ pairRow i ∨ E ∈ pairRow j} =
      Nat.card ↥(pairRow i ∪ pairRow j : Finset (Space 32)) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun _ => Finset.mem_union.symm)
  rw [eq,Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_union_of_disjoint dis,
    qty i hi,qty j hj]

open scoped Classical in
theorem first_half :
    Nat.card {E : Space 32 // Shell 2 D3 E ∧ overlap D3 E = 1} = 310 := by
  refine Eq.trans ?_ (pair_count (i:=1) (j:=3) (by decide) (by decide) (by decide))
  refine Nat.card_congr (Equiv.subtypeEquivRight fun E => ?_)
  rw [pair_shell]
  constructor
  · rintro ⟨h|h,l⟩
    · exact h
    · have := two_of_pair h; omega
  exact fun h => ⟨.inl h,one_of_pair h⟩

open scoped Classical in
theorem second_half :
    Nat.card {E : Space 32 // Shell 2 D3 E ∧ overlap D3 E = 2} = 310 := by
  refine Eq.trans ?_ (pair_count (i:=0) (j:=2) (by decide) (by decide) (by decide))
  refine Nat.card_congr (Equiv.subtypeEquivRight fun E => ?_)
  rw [pair_shell]
  constructor
  · rintro ⟨h|h,l⟩
    · have := one_of_pair h; omega
    · exact h
  exact fun h => ⟨.inr h,two_of_pair h⟩

end
end LeanPool.ShortBinaryCodes.General.Peer32.Layer
