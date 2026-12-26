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

public import LeanPool.BinaryThreeWeight.FilterLayer
import Mathlib.Tactic.FinCases

/-! A certificate is consumed in the order of the complete Cartesian product.
An absent row is checked by lookup. A nonempty prefix gets a residue tree.
The proof explicitly recovers the test for any real assignment. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Joint.Check
open Finset Anchor Grid

/-- A request to check an empty row table or verify a residue tree. -/
inductive Test where
  | cut (z : Ix)
  | close (t : Tree)

/-- The Boolean check of a single certificate against a packet and sign. -/
def test (s : ℤ) (x : Packet) : Test → Bool
  | .cut z => (x.table s z).isEmpty
  | .close t => check 10 (x.table s) t

theorem test_sound {s : ℤ} {P : Prefix} {D : Generator} {x : Packet} {t : Test}
    (mem : ∀ z, pinned s P z (rows D 0 z)) (rep : x.rep P)
    (ok : test s x t = true) : False := by
  have f := Packet.fits mem rep
  cases t with
  | cut z =>
    have m := f z
    rw [List.isEmpty_iff.mp ok] at m
    exact List.not_mem_nil m
  | close t => exact check_sound 10 f ok

/-- A list of alternative lists of encoded low columns. -/
abbrev Pool := List (List ℕ)
/-- All packets with first layer `A` and remaining layers drawn from three pools. -/
def combine (A : List ℕ) (B C D : Pool) : List Packet :=
  B.flatMap fun b => C.flatMap fun c => D.map fun d => ⟨A,b,c,d⟩

/-- Check equal lengths and verify each packet with its corresponding test. -/
def sweep (s : ℤ) (ps : List Packet) (ts : List Test) : Bool :=
  decide (ps.length = ts.length) && (ps.zip ts).all fun e => test s e.1 e.2

open scoped Classical in
/-- No packet in this product encodes a prefix with all generator rows pinned. -/
def Safe (s : ℤ) (A : List ℕ) (B C F : Pool) :=
  ∀ x ∈ combine A B C F, ∀ P D, (∀ z, pinned s P z (rows D 0 z)) → x.rep P → False

theorem sweep_sound {s : ℤ} {A : List ℕ} {B C F : Pool} {ts : List Test}
    (h : sweep s (combine A B C F) ts = true) : Safe s A B C F := by
  intro x hx P D mem rep
  obtain ⟨len,all⟩ := Bool.and_eq_true_iff.mp h
  have le : (combine A B C F).length ≤ ts.length := le_of_eq (of_decide_eq_true len)
  rw [← List.map_fst_zip le] at hx
  obtain ⟨⟨a,t⟩,ha,e⟩ := List.mem_map.mp hx
  subst x
  exact test_sound mem rep (List.all_eq_true.mp all _ ha)

theorem safe_append {s : ℤ} {A : List ℕ} {B E C F : Pool}
    (h : Safe s A B C F) (k : Safe s A E C F) : Safe s A (B ++ E) C F := by
  intro x hx
  rw [combine,List.flatMap_append,List.mem_append] at hx
  exact hx.elim (h x) (k x)

/-- Check that all three lists in the chart are nonempty and pass the cell size test. -/
def Prepared (l : Chart) := smallCells l.1 && smallCells l.2.1 && smallCells l.2.2 &&
  !l.1.isEmpty && !l.2.1.isEmpty && !l.2.2.isEmpty

open scoped Classical in
/-- Rule out a pinned candidate with the given origin layer and chart. -/
def chartScope (s : ℤ) (a : List ℕ) (l : Chart) : Prop :=
  ∀ P D, Candidate s P → (∀ z, pinned s P z (rows D 0 z)) →
    (P 0).image value = a.toFinset → Represents P l → False

open scoped Classical in
private theorem picker {L : List ℕ} (i : Block) {P : Prefix}
    (valid : smallCells L = true) (pos : L.isEmpty = false)
    (eq : Grid.table i (P (label i)) = counted L) :
    ∃ vs : List Point, ∃ x, vs.Perm (P (label i)).toList ∧
      vs.map (cellNo i) = L ∧ vs.head? = some x := by
  obtain ⟨vs,p,e⟩ := ordered valid eq
  cases vs with
  | nil => subst L; contradiction
  | cons v vs => exact ⟨_,v,p,e,rfl⟩

open scoped Classical in
theorem to_pool {s : ℤ} {P : Prefix} {a : Block → Point} {vs : List Point}
    (i : Block) {L : List ℕ} (c : Candidate s ((turn a).act 0 P))
    (p : vs.Perm (P (label i)).toList) (e : vs.map (cellNo i) = L) (z : vs.head? = some (a i)) :
    ∃ xs ∈ pool i L, Presents ((turn a).act 0 P (label i)) xs := by
  have h := by_perm (turnList a P i vs p)
  exact ⟨_,List.mem_filter.mpr ⟨centred i a e z,keep c (small_lab i) h⟩,h⟩

open scoped Classical in
theorem pack_chart {s : ℤ} {a : List ℕ} {l : Chart} (nd : a.Nodup)
    (ok : Prepared l = true) {P : Prefix} {D : Generator}
    (c : Candidate s P) (mem : ∀ z, pinned s P z (rows D 0 z))
    (im : (P 0).image value = a.toFinset) (r : Represents P l) :
    ∃ Q U, Candidate s Q ∧ (∀ z, pinned s Q z (rows U 0 z)) ∧ Presents (Q 0) a ∧
      (∃ b ∈ pool 0 l.1, Presents (Q p) b) ∧
      (∃ d ∈ pool 1 l.2.1, Presents (Q q) d) ∧
      (∃ e ∈ pool 2 l.2.2, Presents (Q u) e) := by
  simp only [Prepared,Bool.and_eq_true_iff,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,g0⟩,g1⟩,g2⟩ := ok
  obtain ⟨v0,x0,h0,e0,t0⟩ := picker 0 h0 g0 r.1
  obtain ⟨v1,x1,h1,e1,t1⟩ := picker 1 h1 g1 r.2.1
  obtain ⟨v2,x2,h2,e2,t2⟩ := picker 2 h2 g2 r.2.2
  let w : Block → Point := ![x0,x1,x2]
  have c' := (turn w).preserve 0 c mem c.origin
  refine ⟨_,_,c',(turn w).transport 0 mem,⟨nd,?_⟩,to_pool 0 c' h0 e0 t0,
    to_pool 1 c' h1 e1 t1,to_pool 2 c' h2 e2 t2⟩
  rw [turnZero,im]

theorem safe_chart {s : ℤ} {a : List ℕ} {l : Chart} (nd : a.Nodup)
    (ok : Prepared l = true) (safe : Safe s a (pool 0 l.1) (pool 1 l.2.1) (pool 2 l.2.2)) :
    chartScope s a l := by
  intro P D c mem im r
  obtain ⟨Q,U,_,m,ha,⟨b,hb,pb⟩,⟨d,hd,pd⟩,e,he,pe⟩ := pack_chart nd ok c mem im r
  exact safe ⟨a,b,d,e⟩ (List.mem_flatMap.mpr ⟨_,hb,List.mem_flatMap.mpr
    ⟨_,hd,List.mem_map.mpr ⟨_,he,rfl⟩⟩⟩) Q U m ⟨ha.encode,pb.encode,pd.encode,pe.encode⟩

end LeanPool.BinaryThreeWeight.Unrestricted.Joint.Check
