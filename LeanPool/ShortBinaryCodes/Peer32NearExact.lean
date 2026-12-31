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

public import LeanPool.ShortBinaryCodes.Peer32NearStep

/-! From a table of edge witnesses to an exact-length reachability statement. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32.Layer
open Metric
open Sep32 Sharp32 Hyper32
open Group32 (I)
open scoped Fin.CommRing
noncomputable section

variable {n s t l m i j k u v a b c d : ℕ}

/-- Transition rows covering the indicated half-open interval. -/
def Done (n s t m i j : ℕ) :=
  ∀ x, i ≤ x → x < j → ∃ line, ClosedRow n (cell s x) t m line

theorem Done.join (h : Done n s t m i j) (g : Done n s t m j k) : Done n s t m i k := by
  intro x r p
  rcases Nat.lt_or_ge x j with z|z
  · exact h _ r z
  · exact g _ z p

theorem Done.single (n s t m x y : ℕ) (e : ClosedRow n (cell s x) t m y) :
    Done n s t m x (x+1) := by
  intro j xj jx
  have eq : j=x := by omega
  subst j
  exact ⟨y,e⟩

/-- Equality of the table's vertex set with the endpoints of walks of this length. -/
def Exact (n s l : ℕ) := ∀ E, Walk n D3 E ↔ Covered n s l E

theorem witness {E : Space 32} (e : Covered n s l E) : Walk n D3 E := by
  obtain ⟨k,_,_,w⟩ := e
  obtain ⟨a,i,rfl⟩ := member.mp w
  exact arrive n (cell s k) a i

theorem begin_at (s : ℕ) (v : Valid 0 (cell s 0)) (z : source (cell s 0) = true) :
    Exact 0 s 1 := by
  intro E
  refine ⟨fun p => ?_,witness⟩
  rw [← p.zero]
  refine ⟨0,le_rfl,by decide,member.mpr ⟨0,0,?_⟩⟩
  rw [point,v.trivial z,h_one,one_mul,visit,acted_id]
  rfl

theorem Exact.succ (g : Exact n s l) (src : Area n s 0 l a b u)
    (dst : Area (n + 1) t 0 m c d v) (e : Done n s t m 0 l) : Exact (n+1) t m := by
  intro E
  refine ⟨fun p => ?_,witness⟩
  obtain ⟨D,w,k⟩ := p.split
  obtain ⟨x,o,z,r⟩ := (g D).mp w
  obtain ⟨line,q⟩ := e x o z
  exact full_step (n:=n) (k:=cell s x) (line:=line) (src.1 x o z).1 dst q r k

theorem Exact.total (g : Exact n s l) (src : Area n s 0 l a b u) :
    Nat.card {E : Space 32 // Walk n D3 E} = u :=
  (Nat.card_congr (Equiv.subtypeEquivRight g)).trans src.count

end
end LeanPool.ShortBinaryCodes.General.Peer32.Layer
