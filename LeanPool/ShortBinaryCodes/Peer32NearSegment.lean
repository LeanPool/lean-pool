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

public import LeanPool.ShortBinaryCodes.Peer32NearCard

/-! Finite catalogue intervals with a strict key order and an exact count. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32.Layer
open Metric
open Sep32 Sharp32 Hyper32
open Group32 (I)
open scoped Fin.CommRing
noncomputable section

/-- Extract a 57-bit orbit row from the packed table. -/
def cell (table i : ℕ) := (table >>> (57*i)) &&& 0x1ffffffffffffff

/-- Vertices represented by the half-open interval of row indices. -/
def Region (n table fromIdx untilIdx : ℕ) (E : Space 32) :=
  ∃ i, fromIdx ≤ i ∧ i < untilIdx ∧ E ∈ image n (cell table i)

/-- Validity, bounds and counting conditions for a slice of a table. -/
def Area (n table fromIdx untilIdx low high amount : ℕ) : Prop :=
  (∀ i, fromIdx ≤ i → i < untilIdx →
    Valid n (cell table i) ∧ low ≤ key (cell table i) ∧ key (cell table i) < high) ∧
  ∃ S : Finset (Space 32), S.card = amount ∧ ∀ E, E ∈ S ↔ Region n table fromIdx untilIdx E

variable {n t i j k a b c m w : ℕ}

open scoped Classical in
theorem Area.join (x : Area n t i j a b m) (y : Area n t j k b c w)
    (ij : i ≤ j) (jk : j ≤ k) (ab : a ≤ b) (bc : b ≤ c) :
    Area n t i k a c (m+w) := by
  obtain ⟨hx,S,sm,hS⟩ := x
  obtain ⟨hy,T,tw,hT⟩ := y
  have separate : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro E se te
    obtain ⟨u,iu,uj,mu⟩ := (hS E).mp se
    obtain ⟨v,jv,vk,mv⟩ := (hT E).mp te
    obtain ⟨_,_,l⟩ := member.mp mu
    obtain ⟨_,_,r⟩ := member.mp mv
    have eq := label_invariant (hx u iu uj).1 (hy v jv vk).1 (l.trans r.symm)
    exact (not_le_of_gt (hx u iu uj).2.2) ((hy v jv vk).2.1.trans eq.ge)
  constructor
  · intro z iz zk
    rcases Nat.lt_or_ge z j with zj|jz
    · obtain ⟨v,u,l⟩ := hx z iz zj
      exact ⟨v,u,l.trans_le bc⟩
    · obtain ⟨v,u,l⟩ := hy z jz zk
      exact ⟨v,ab.trans u,l⟩
  refine ⟨S ∪ T,by rw [Finset.card_union_of_disjoint separate,sm,tw],?_⟩
  intro E
  rw [Finset.mem_union,hS,hT]
  constructor
  · rintro (⟨u,iu,uj,e⟩|⟨v,jv,vk,e⟩)
    · exact ⟨u,iu,uj.trans_le jk,e⟩
    · exact ⟨v,ij.trans jv,vk,e⟩
  · rintro ⟨z,iz,zk,h⟩
    rcases Nat.lt_or_ge z j with zj|jz
    · exact .inl ⟨z,iz,zj,h⟩
    · exact .inr ⟨z,jz,zk,h⟩

open scoped Classical in
theorem Area.single (h : Valid n (cell t i)) (lo : a ≤ key (cell t i)) :
    Area n t i (i+1) a (key (cell t i)+1) (weight (cell t i)) := by
  constructor
  · intro u iu ui
    have z : u=i := by omega
    subst u
    exact ⟨h,lo,Nat.lt_succ_self _⟩
  refine ⟨image n (cell t i),mass h,?_⟩
  intro E
  constructor
  · exact fun e => ⟨i,le_rfl,Nat.lt_succ_self _,e⟩
  · rintro ⟨u,iu,ui,e⟩
    have z : u=i := by omega
    subst u
    exact e

/-- Check consecutive rows and their aggregate contribution. -/
def scan (n t : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,a,b,m => decide (a=b ∧ m=0)
  | d+1,i,a,b,m =>
    let k := cell t i
    decide (Valid n k ∧ a ≤ key k ∧ weight k ≤ m) &&
    scan n t d (i+1) (key k+1) b (m-weight k)

open scoped Classical in
theorem scan_ok (n t d i a b m : ℕ) (h : scan n t d i a b m = true) :
    Area n t i (i+d) a b m ∧ a ≤ b := by
  induction d generalizing i a m with
  | zero =>
    rw [scan,decide_eq_true_eq] at h
    refine ⟨⟨fun u iu ui => (not_le_of_gt ui iu).elim,∅,h.2.symm,?_⟩,h.1.le⟩
    intro E
    simp only [Finset.notMem_empty,Region,false_iff]
    rintro ⟨u,iu,ui,_⟩
    exact (not_le_of_gt ui iu).elim
  | succ d ih =>
    rw [scan] at h
    simp only [Bool.and_eq_true] at h
    have g := h
    have v := of_decide_eq_true g.1
    obtain ⟨seg,le⟩ := ih _ _ _ g.2
    have lower : a ≤ key (cell t i)+1 := Nat.le.step v.2.1
    have cert := Area.join (Area.single v.1 v.2.1) seg (Nat.le_succ i)
      (Nat.le_add_right _ _) lower le
    rw [Nat.add_sub_of_le v.2.2, Nat.add_right_comm i 1 d] at cert
    exact ⟨cert,lower.trans le⟩

/-- Vertices covered by the indicated initial segment of a table. -/
def Covered (n t size : ℕ) (E : Space 32) := Region n t 0 size E

open scoped Classical in
theorem Area.count (seg : Area n t 0 k a b m) :
    Nat.card {E : Space 32 // Covered n t k E} = m := by
  obtain ⟨_,U,r,h⟩ := seg
  have e : Nat.card {E : Space 32 // Covered n t k E} = Nat.card U :=
    Nat.card_congr (Equiv.subtypeEquivRight fun E => (h E).symm)
  rw [e,Nat.card_eq_fintype_card,Fintype.card_coe,r]

end
end LeanPool.ShortBinaryCodes.General.Peer32.Layer
