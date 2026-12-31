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

public import LeanPool.ShortBinaryCodes.Rebuild32Designs
public import LeanPool.ShortBinaryCodes.Rebuild32Four
public import LeanPool.ShortBinaryCodes.Rebuild32Coset
public import LeanPool.ShortBinaryCodes.Fold32Sharp
public import LeanPool.ShortBinaryCodes.Fold32Odd

/-! Recovering a binary code from its words of least positive weight.
Words use fixed coordinates. Isomorphism allows an arbitrary permutation. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.Recovery
open Finset
noncomputable section

/-- Binary words of length n. -/
abbrev W (n : ℕ) := Fin n → ZMod 2
/-- Binary linear subspaces on n labelled positions. -/
abbrev Code (n : ℕ) := Submodule (ZMod 2) (W n)

open scoped Classical in
/-- The number of nonzero coordinates of a word. -/
def wt {n : ℕ} (w : W n) := (univ.filter fun i => w i ≠ 0).card
open scoped Classical in
/-- Each nonzero word has weight at least twelve. -/
def far {n : ℕ} (C : Code n) := ∀ x : C, x ≠ 0 → 12 ≤ wt x.val
/-- The code has dimension ten. -/
def ten {n : ℕ} (C : Code n) := Module.finrank (ZMod 2) C = 10

open scoped Classical in
/-- All weight-twelve words vanish at this coordinate. -/
def gap (C : Code 32) (i : Fin 32) : Prop := ∀ w ∈ C, wt w = 12 → w i = 0
/-- A code of dimension ten and distance at least twelve with a missed position. -/
def Family (C : Code 32) : Prop := far C ∧ ten C ∧ ∃ i, gap C i

open scoped Classical in
/-- A permutation of the 32 coordinates carries one code onto the other. -/
def Carries (C D : Code 32) (p : Equiv.Perm (Fin 32)) :=
  ∀ w : W 32, w ∈ C ↔ (fun i => w (p i)) ∈ D

/-- Equivalence of the two codes by a permutation of coordinates. -/
def Equivalent (C D : Code 32) := ∃ p, Carries C D p
/-- Order of the coordinate automorphism group of the code. -/
def order (C : Code 32) := Nat.card {p // Carries C C p}

open scoped Classical in
/-- Some position vanishes on every codeword. -/
def ZeroCol (C : Code 32) := ∃ i, ∀ w ∈ C, w i = 0
open scoped Classical in
/-- Two distinct positions agree on every codeword. -/
def Repeated (C : Code 32) := ∃ i j, i ≠ j ∧ ∀ w ∈ C, w i = w j
open scoped Classical in
/-- All columns are nonzero and pairwise distinct. -/
def Projective (C : Code 32) :=
  (∀ i : Fin 32, ∃ x : C, x.val i ≠ 0) ∧
  (∀ i j : Fin 32, i ≠ j → ∃ x : C, x.val i ≠ x.val j)

open scoped Classical in
/-- Three distinct coordinate functionals sum to zero. -/
def Triple (C : Code 32) :=
  ∃ a b c : Fin 32, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ w ∈ C, w a = w b + w c

open scoped Classical in
/-- Number of words of the given weight. -/
def countAt (C : Code 32) (t : ℕ) :=
  letI : Fintype C := Fintype.ofFinite C
  (univ.filter fun x : C => wt x.val = t).card

open scoped Classical in
/-- The second moment after subtracting the parity character from the signed weight. -/
def energy {n : ℕ} (C : Code n) : ℤ :=
  letI : Fintype C := Fintype.ofFinite C
  ∑ x : C, ((n : ℤ) - 2 * (wt x.val : ℤ) - (if wt x.val % 2 = 0 then 1 else -1)) ^ 2

open scoped Classical in
/-- This coordinate records the parity of the word. -/
def parity {n : ℕ} (C : Code n) (i : Fin n) :=
  ∀ w ∈ C, w i = 0 ↔ wt w % 2 = 0

/-- Removing this position leaves pairwise distinct columns. -/
def separated {n : ℕ} (C : Code n) (i : Fin n) :=
  ∀ j k : Fin n, j < k → (∀ x : C, x.val j = x.val k) → j = i ∨ k = i

/-- The frequencies for weight pairs starting at 12, 16 and 20 are 310, 527 and 186. -/
def Collapsed (C : Code 32) :=
  countAt C 12 + countAt C 13 = 310 ∧
  countAt C 16 + countAt C 17 = 527 ∧
  countAt C 20 + countAt C 21 = 186

open scoped Classical in
/-- The set of codewords of weight twelve. -/
def low (C : Code 32) := {w | w ∈ C ∧ wt w = 12}
/-- The binary linear span of the weight-twelve words. -/
def H (C : Code 32) := Submodule.span (ZMod 2) (low C)
/-- Adjoin one vector to the span of the weight-twelve words. -/
def extend (C : Code 32) (y : W 32) := H C ⊔ Submodule.span (ZMod 2) {y}
/-- Number of admissible dimension-eleven extensions containing the enlarged span. -/
def parents (C : Code 32) :=
  Nat.card {D : Code 32 // far D ∧ Module.finrank (ZMod 2) D = 11 ∧
    extend C (fun _ => 1) ≤ D}

open scoped Classical in
/-- The given permutation carries the weight-twelve words onto one another. -/
def Same (C D : Code 32) (p : Equiv.Perm (Fin 32)) :=
  ∀ w : W 32, w ∈ low C ↔ (fun i => w (p i)) ∈ low D
/-- Isomorphism of minimum-support systems on the whole set of coordinates. -/
def Diagram (C D : Code 32) := ∃ p, Same C D p
/-- Order of the coordinate stabilizer of the weight-twelve system. -/
def symmetry (C : Code 32) := Nat.card {p // Same C C p}

open scoped Classical in
/-- Exactly two weight-twelve words contain this coordinate set in their support. -/
def twice (C : Code 32) (s : Finset (Fin 32)) : Prop :=
  ∃ x y : W 32, x ≠ y ∧ ∀ w : W 32,
    (w ∈ low C ∧ ∀ i ∈ s, w i ≠ 0) ↔ w = x ∨ w = y

open scoped Classical in
/-- Number of four-sets lying in exactly two weight-twelve supports. -/
def q (C : Code 32) := ((powersetCard 4 (univ : Finset (Fin 32))).filter (twice C)).card
/-- Number of codes in the family with the same labelled set of minimum words. -/
def copies (C : Code 32) := Nat.card {E : Code 32 // Family E ∧ low C = low E}
/-- Number of labelled word sets with the specified number of reconstructions. -/
def mass (n : ℕ) :=
  Nat.card {S : Set (W 32) // Nat.card {C : Code 32 // Family C ∧ low C = S} = n}

/-- The given distance is a lower bound and is achieved by some codeword. -/
def Exact (C : Code 32) (y : W 32) (d : ℕ) : Prop :=
  (∀ x : C, d ≤ wt (x.val + y)) ∧ ∃ x : C, wt (x.val + y) = d

/-- Cosets of the span whose distance from it is exactly the given value. -/
def deepest (C : Code 32) (i : ℕ) :=
  {u : (W 32) ⧸ H C // ∃ y : W 32, (H C).mkQ y = u ∧ Exact (H C) y i}

/-- Number of words of weight thirteen in the given coset of the span. -/
def Leaders (C : Code 32) (y : W 32) :=
  Nat.card {w : W 32 // (H C).mkQ w = (H C).mkQ y ∧ wt w = 13}

/-- Four-set counts, labelled multiplicities and support-system stabilizer orders. -/
def entries : Fin 19 → ℕ × ℕ × ℕ :=
  ![(155,1,155),(310,1,155),(4285,2,20),(4655,2,20),(9356,2,2),
    (9398,2,2),(9417,2,2),(9430,2,2),(9451,2,2),(9493,2,2),
    (10050,2,5),(10114,1,1),(10240,1,5),(10264,1,1),(10277,1,1),
    (10289,1,1),(10311,1,1),(10474,1,1),(10615,1,5)]

/-- The code belongs to the family and realizes the specified triple of invariants. -/
def row (i : Fin 19) (C : Code 32) :=
  Family C ∧ (q C, copies C, symmetry C) = entries i

open LeanPool.ShortBinaryCodes.General.Deep32 (cells)
open LeanPool.ShortBinaryCodes.General.Mass32 (distance)
open LeanPool.ShortBinaryCodes.General.Rebuild32
open LeanPool.ShortBinaryCodes.General.Mark32 (Idx)

private theorem exact_iff (C : Code 32) (y : W 32) (d : ℕ) :
    Exact C y d ↔ distance C y = d := by
  have h := LeanPool.ShortBinaryCodes.General.Deep32.dist_ge C y d
  constructor
  · rintro ⟨l,x,e⟩
    exact le_antisymm ((LeanPool.ShortBinaryCodes.General.Mass32.distance_le C y x).trans e.le)
      (h.mpr l)
  · intro z
    obtain ⟨x,e⟩ := LeanPool.ShortBinaryCodes.General.Mass32.nearest C y
    exact ⟨h.mp z.ge,x,e.trans z⟩

private theorem reach (C : Code 32) (y : W 32) (d : ℕ) :
    (∃ x : C, wt (x.val + y) ≤ d) ↔ distance C y ≤ d := by
  constructor
  · rintro ⟨x,h⟩
    exact (LeanPool.ShortBinaryCodes.General.Mass32.distance_le C y x).trans h
  · intro h
    obtain ⟨x,e⟩ := LeanPool.ShortBinaryCodes.General.Mass32.nearest C y
    exact ⟨x,e.le.trans h⟩

private theorem deep_eq (C : Code 32) (d : ℕ) :
    deepest C d = cells (H C) (fun y => distance (H C) y = d) := by
  unfold deepest cells
  simp only [exact_iff]

open scoped Classical in
/-- The three invariants for the given choice of base and column tag. -/
private def profile (x : Idx) :=
  (Q2.value x, (if multi x.2 then 2 else 1 : ℕ), table x.2)

open scoped Classical in
private theorem by_index (C : Code 32) (x : Idx)
    (h : Equivalent C (LeanPool.ShortBinaryCodes.General.Mark32.rep x)) :
    (q C, copies C, symmetry C) = profile x := by
  apply congrArg₂ Prod.mk (Q2.lookup x h)
  refine congrArg₂ Prod.mk ?_ (sym_table x h)
  change LeanPool.ShortBinaryCodes.General.Rebuild32.copies C = _
  rw [copies_table x h]
  by_cases b : multi x.2 <;> simp only [b,ite_true,ite_false]

theorem character_test (n : ℕ) (C : Code n) (h : n % 2 = 0) (k : ℕ) :
    energy C = ((n : ℤ) - 1) * 2 ^ k ↔
    Module.finrank (ZMod 2) C = k ∧ ∃ i, parity C i ∧ separated C i :=
  LeanPool.ShortBinaryCodes.General.Fold32.even_energy_iff C h k

open scoped Classical in
theorem odd_failure :
    ∃ C D : Code 5, (∀ i : Fin 5, ∃ x : C, x.val i ≠ 0) ∧
    (∀ i : Fin 5, ∃ x : D, x.val i ≠ 0) ∧
    Module.finrank (ZMod 2) C = 1 ∧ Module.finrank (ZMod 2) D = 2 ∧
    energy C = 32 ∧ energy D = 32 :=
  LeanPool.ShortBinaryCodes.General.Fold32.odd_full_support_example

theorem criterion (C : Code 32) :
    Family C ↔ far C ∧ energy C = 31744 :=
  LeanPool.ShortBinaryCodes.General.Fold32.family_iff_distance_energy C

theorem recognition (C : Code 32) (d : far C) (k : ten C) :
    ((∃ i, gap C i) ↔ Collapsed C) ∧ (Collapsed C ↔ energy C = 31744) ∧
    (energy C = 31744 ↔ energy C < 33792) :=
  LeanPool.ShortBinaryCodes.General.Fold32.recognition C d k

theorem strict_cutoff :
    ∃ C : Code 32, Projective C ∧ ten C ∧ far C ∧
    (∃ x : C, wt x.val = 12) ∧ energy C = 33792 ∧ (∀ i, ¬gap C i) ∧ ¬Family C :=
  LeanPool.ShortBinaryCodes.General.Fold32.cutoff_example

open scoped Classical in
theorem strict_distance :
    ∃ D : Code 32, Projective D ∧ ten D ∧ energy D = 31744 ∧
    (∀ y : D, y ≠ 0 → 11 ≤ wt y.val) ∧ (∃ y : D, wt y.val = 11) ∧ ¬Collapsed D ∧ ¬Family D :=
  LeanPool.ShortBinaryCodes.General.Fold32.distance_eleven_example

open scoped Classical in
theorem span (C : Code 32) (h : Family C) :
    ∀ w : W 32, w ∈ H C ↔ w ∈ C ∧ wt w % 2 = 0 :=
  span_low C h

open scoped Classical in
theorem dimension (C : Code 32) (h : Family C) :
    Module.finrank (ZMod 2) (H C) = if ZeroCol C then 10 else 9 :=
  finrank_span_low C h

theorem classification :
    ∃ r : Fin 19 → Code 32, (∀ i, Family (r i)) ∧
    (∀ i j, Diagram (r i) (r j) → i = j) ∧ ∀ C, Family C → ∃ i, Diagram C (r i) :=
  nineteen

theorem scalar_test (C D : Code 32) (h : Family C) (k : Family D) :
    Diagram C D ↔ q C = q D :=
  Q2.complete h k

theorem spectrum (C : Code 32) (h : Family C) :
    ∃ i, row i C :=
  by
  obtain ⟨x,f⟩ := LeanPool.ShortBinaryCodes.General.Mark32.covers C h
  obtain ⟨i,t⟩ := (by decide +kernel : ∀ y : Idx, ∃ i, profile y = entries i) x
  exact ⟨i,h,(by_index C x f).trans t⟩

theorem realization (i : Fin 19) :
    ∃ C, row i C :=
  by
  obtain ⟨x,t⟩ := (by decide +kernel : ∀ j : Fin 19, ∃ y : Idx, profile y = entries j) i
  have e := LeanPool.ShortBinaryCodes.General.Sharp32.Equivalent.refl
    (LeanPool.ShortBinaryCodes.General.Mark32.rep x)
  exact ⟨_,LeanPool.ShortBinaryCodes.General.Mark32.valid x,(by_index _ x e).trans t⟩

theorem inequivalent (C : Code 32) (h : Family C) :
    (∃ D, Family D ∧ low C = low D ∧ ¬Equivalent C D) ↔ q C = 10050 :=
  Q2.exceptional h

open scoped Classical in
theorem multiplicity (C : Code 32) (h : Family C) :
    copies C = if Repeated C ∨ Triple C ∨ q C = 10050 then 2 else 1 :=
  by
  obtain ⟨x,f⟩ := LeanPool.ShortBinaryCodes.General.Mark32.covers C h
  have e : Ambiguous C ↔ Repeated C ∨ Triple C ∨ q C = 10050 := by
    have b := (alt_not_equiv x f).symm.trans (Q2.exceptional h)
    exact (ambiguous_iff x f).trans (or_congr Iff.rfl (or_congr Iff.rfl b))
  change LeanPool.ShortBinaryCodes.General.Rebuild32.copies C = _
  rw [copies_value h]
  by_cases t : Ambiguous C
  · rw [ite_eq_left t,ite_eq_left (e.mp t)]
  · rw [ite_eq_right t,ite_eq_right (mt e.mpr t)]

theorem parent_count (C : Code 32) (h : Family C) :
    copies C = parents C :=
  copies_eq h

theorem unique_mass :
    mass 1 * 155 = 994 * Nat.factorial 32 :=
  single_mass

theorem ambiguous_mass :
    mass 2 * 310 = 1023 * Nat.factorial 32 :=
  double_mass

theorem span_cover (C : Code 32) (h : Family C) (z : ¬ ZeroCol C) :
    (∀ y, ∃ x : H C, wt (x.val + y) ≤ 13) ∧ ∃ y, Exact (H C) y 13 :=
  by
  simp only [reach,exact_iff]
  exact coset_radius h z

open scoped Classical in
theorem deep_iff (C : Code 32) (h : Family C) (z : ¬ ZeroCol C) (y : W 32) :
    Exact (H C) y 13 ↔ Family (extend C y) ∧
    low C = low (extend C y) ∧ y ∉ H C :=
  (exact_iff _ _ _).trans (coset_exact h z y)

theorem deep_counts (C : Code 32) (h : Family C) (z : ¬ ZeroCol C) :
    Nat.card (deepest C 13) = copies C ∧
    Nat.card {y : W 32 // Exact (H C) y 13} = 512 * copies C :=
  by
  simp only [deep_eq,exact_iff]
  exact ⟨coset_classes h z,coset_count h z⟩

open scoped Classical in
theorem leaders (C : Code 32) (h : Family C) (z : ¬ ZeroCol C) (y : W 32) (l : Exact (H C) y 13) :
    Leaders C y = if Repeated C then 120 else if Triple C then 152 else 160 :=
  (coset_representatives h z y ((exact_iff _ _ _).mp l)).trans (coset_weight h z)

theorem all_leaders (C : Code 32) (h : Family C) (z : ¬ ZeroCol C) :
    Nat.card {y : W 32 // Exact (H C) y 13 ∧ wt y = 13} = copies C * countAt C 13 :=
  by
  simp only [exact_iff]
  exact coset_all_leaders h z

theorem zero_case (C : Code 32) (h : Family C) (z : ZeroCol C) :
    H C = C ∧ (∀ y, ∃ x : H C, wt (x.val + y) ≤ 12) ∧
    Exact (H C) (fun _ => 1) 12 ∧ Nat.card (deepest C 12) = 1 ∧
    Nat.card {y : W 32 // Exact (H C) y 12} = 1024 :=
  by
  obtain ⟨e,all,one⟩ := coset_zero h z
  obtain ⟨n,b⟩ := coset_zero_count h z
  simp only [reach,exact_iff,deep_eq]
  exact ⟨e,all,one,b,n⟩

end
end LeanPool.ShortBinaryCodes.Recovery
