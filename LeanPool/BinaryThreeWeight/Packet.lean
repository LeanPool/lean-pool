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

public import LeanPool.BinaryThreeWeight.Residues
public import LeanPool.BinaryThreeWeight.RowBank
import Mathlib.Tactic.FinCases

/-! Prefix rows encoded as four ordinary lists of low column numbers. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Joint.Check
open Finset

open scoped Classical in
/-- The sign obtained by looking up the parity of the common bits of `x` and `z`. -/
def chi (x : ℕ) (z : Ix) : ℤ := if (7608434000728254870 : ℕ).testBit (x &&& z.val) then -1 else 1

/-- The sum of character signs over a list of encoded columns. -/
def fourier (xs : List ℕ) (z : Ix) : ℤ := (xs.map (fun x => chi x z)).sum

open scoped Classical in
/-- The list and the point set give equal character sums at all 64 low vectors. -/
def Encodes (S : Finset Point) (xs : List ℕ) : Prop :=
  ∀ z : Ix, fourier xs z = ∑ v ∈ S, bitSign (v (vec z))

open scoped Classical in
/-- Four lists encoding the layers with tags `0`, `p`, `q` and `u`. -/
structure Packet where
  /-- Low column numbers encoding the layer with tag `0`. -/
  a : List ℕ
  /-- Low column numbers encoding the layer with tag `p`. -/
  b : List ℕ
  /-- Low column numbers encoding the layer with tag `q`. -/
  c : List ℕ
  /-- Low column numbers encoding the layer with tag `u`. -/
  d : List ℕ
  deriving Repr, DecidableEq

/-- Read the four character sums of a packet at one row index. -/
def Packet.read (x : Packet) (z : Ix) : Q :=
  ⟨fourier x.a z,fourier x.b z,fourier x.c z,fourier x.d z⟩

/-- The four lists of the packet encode the corresponding four layers of the prefix. -/
def Packet.rep (x : Packet) (P : Prefix) :=
  Encodes (P 0) x.a ∧ Encodes (P p) x.b ∧ Encodes (P q) x.c ∧ Encodes (P u) x.d

open scoped Classical in
/-- Row tails prescribed at zero or obtained by lookup for a nonzero index. -/
def Packet.table (x : Packet) (s : ℤ) (z : Ix) : List Q :=
  if z.val = 0 then [⟨7+s,7+s,7+s,9-s⟩] else bank.find (key (mask z) (x.read z))

open scoped Classical in
theorem Packet.fits {x : Packet} {P : Prefix} {s : ℤ} {D : Generator}
    (mem : ∀ z, pinned s P z (rows D 0 z)) (hx : x.rep P) : Fits D (x.table s) := by
  intro z
  obtain ⟨adm,hr⟩ := mem (vec z)
  unfold Packet.table
  split
  · rename_i he
    have vz : vec z = 0 := by rw [show z = 0 from Fin.ext he]; funext i; simp [vec]
    rw [admissible,ite_eq_left vz] at adm
    rw [List.mem_singleton,rest,adm,adm,adm,adm]
    change Q.mk (6-(-1)-(-1)-1+s*1) (6-(-1)-1-(-1)+s*1)
      (6-1-(-1)-(-1)+s*1) (6-(-1)-(-1)-(-1)+s*(-1)) = _
    congr 1 <;> omega
  · rename_i he
    have k : x.read z = head (rows D 0 (vec z)) := by
      rw [Packet.read,head,hr 0 (.inl rfl),hr p (.inr (.inl rfl)),
        hr q (.inr (.inr (.inl rfl))),hr u (.inr (.inr (.inr rfl))),
        hx.1 z,hx.2.1 z,hx.2.2.1 z,hx.2.2.2 z]
      rfl
    rw [k]
    exact lookup bank_ok (fun e => he (congrArg Fin.val e)) adm

/-- A packet paired with a proposed residue tree. -/
structure Entry where
  /-- Encoded prefix from which the table of possible row tails is built. -/
  packet : Packet
  /-- Residue tree to check against the table for this packet. -/
  cert : Tree

/-- Check the residue tree against the packet table with a recursion budget of ten. -/
def verify (s : ℤ) (e : Entry) := check 10 (e.packet.table s) e.cert

theorem verify_sound {D : Generator} {P : Prefix} {s : ℤ} {e : Entry}
    (mem : ∀ z, pinned s P z (rows D 0 z)) (rep : e.packet.rep P)
    (ok : verify s e = true) : False :=
  check_sound 10 (Packet.fits mem rep) ok

open scoped Classical in
/-- Every pinned candidate has a prefix encoded by some entry in the list. -/
def CoveredBy (s : ℤ) (es : List Entry) :=
  ∀ P D, Candidate s P → (∀ z, pinned s P z (rows D 0 z)) →
    ∃ f ∈ es, f.packet.rep P

theorem noColumns_of_tables {a b : List Entry}
    (aa : a.all (verify (-1)) = true) (bb : b.all (verify 1) = true)
    (ha : CoveredBy (-1) a) (hb : CoveredBy 1 b) : NoColumns := by
  rintro ⟨A,h⟩
  obtain ⟨s,P,D,hs,c,mem⟩ := get_prefix h
  rcases hs with rfl|rfl
  · obtain ⟨f,hf,r⟩ := hb _ _ c mem
    exact verify_sound mem r (List.all_eq_true.mp bb _ hf)
  · obtain ⟨f,hf,r⟩ := ha _ _ c mem
    exact verify_sound mem r (List.all_eq_true.mp aa _ hf)

end LeanPool.BinaryThreeWeight.Unrestricted.Joint.Check
