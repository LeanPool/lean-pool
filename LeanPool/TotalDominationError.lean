/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.TotalDominationError.WOW281Parameters
public import LeanPool.TotalDominationError.WOW281Twin
public import LeanPool.TotalDominationError.WOW281Attain

/-!
# The largest error in Written on the Wall II, Problem 281

Source: url:https://github.com/Ranbaixin/total-domination-error/tree/eebfe0958d0327cb1fd6578a4e377f99f54c1d25
Authors: Ran Baixin
Status: verified
Main declarations: `TotalDominationError.WOW281.wellDefined`,
  `TotalDominationError.WOW281.maximumError`, `TotalDominationError.WOW281.violationOrders`
Tags: total-domination, graph-matching, extremal-graph-theory
MSC: 05C69, 05C70, 05C35
-/

/-
Original source notice

MIT License

Copyright (c) 2026 Ran Baixin

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

/-!
# Maximum signed error in Written on the Wall II, Problem 281

All graph parameters are attained extrema. The maximum is taken over
all connected finite simple graphs of each order n ≥ 3.
-/
@[expose] public section
namespace TotalDominationError.WOW281

variable {V : Type}

/-- L lists every vertex of the connected simple graph with adjacency A exactly once. -/
def graph (L : List V) (A : V → V → Prop) : Prop :=
  L.Nodup ∧ (∀ v, v ∈ L) ∧ (∀ x y, A x y → A y x) ∧
    (∀ x, ¬ A x x) ∧ connected A

/-- Total domination and matching have values g and m, and local minimum e has frequency f. -/
def parameters (L : List V) (A : V → V → Prop) (g m e f : Nat) : Prop :=
  hasTotalDomination L A g ∧ hasMatchingNumber A m ∧ hasMinFrequency L A e f

/-- Some connected simple graph of order n has signed error d. -/
def errorAt (n : Nat) (d : Int) : Prop :=
  ∃ (W : Type) (L : List W) (A : W → W → Prop) (g m e f : Nat),
    L.length = n ∧ graph L A ∧ parameters L A g m e f ∧
      (g : Int) - (m : Int) - (f : Int) = d

/-- The nonnegative part of the floor of the quotient of n minus ten by three. -/
def target (n : Nat) : Int := max 0 (((n : Int) - 10) / 3)

theorem wellDefined (L : List V) (A : V → V → Prop) (G : graph L A)
    (hn : 3 ≤ L.length) :
    ∃ g m e f, parameters L A g m e f ∧
      ∀ g' m' e' f', parameters L A g' m' e' f' →
        g = g' ∧ m = m' ∧ e = e' ∧ f = f' := by
  obtain ⟨a,b,c,d,h⟩ := G
  obtain ⟨g,m,e,f,H⟩ := dataExists L A a b c d h (by omega)
  refine ⟨g,m,e,f,⟨H.total,H.matchNum,H.localFreq⟩,?_⟩
  rintro g' m' e' f' ⟨hg,hm,he⟩
  exact dataUnique H ⟨a,b,c,d,hg,hm,he⟩

theorem maximumError (n : Nat) (hn : 3 ≤ n) :
    errorAt n (target n) ∧ ∀ d : Int, errorAt n d → d ≤ target n := by
  have eq : target n = (Arithmetic.cap n : Int) := by
    unfold target Arithmetic.cap
    omega
  rw [eq]
  constructor
  · obtain ⟨W,L,A,g,m,e,f,hl,hc,H,he⟩ := Attain.allOrders n hn
    exact ⟨W,L,A,g,m,e,f,hl,⟨H.nodup,H.cover,H.symm,H.irreflexive,hc⟩,
      ⟨H.total,H.matchNum,H.localFreq⟩,he⟩
  · rintro d ⟨W,L,A,g,m,e,f,rfl,⟨a,b,c,i,cn⟩,⟨hg,hm,he⟩,rfl⟩
    have G : Small.GraphData L A g m e f := ⟨a,b,c,i,hg,hm,he⟩
    have upper := Reduction.upper G cn
    omega

theorem violationOrders (n : Nat) (hn : 3 ≤ n) :
    (∃ d : Int, errorAt n d ∧ 0 < d) ↔ 13 ≤ n := by
  obtain ⟨h,hu⟩ := maximumError n hn
  constructor
  · rintro ⟨d,hg,hd⟩
    have e := hu d hg
    unfold target at e
    omega
  · intro h13
    exact ⟨_, h, by unfold target; omega⟩

end TotalDominationError.WOW281
