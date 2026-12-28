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

public import LeanPool.ShortBinaryCodes.LayersEnvelope
public import LeanPool.ShortBinaryCodes.Peer32Degree

/-! Public interface for the length-32 comparison. Each result is proved directly
by its namesake in LeanPool.ShortBinaryCodes.General. The kernel checks the definitions. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.Layers
open Finset
noncomputable section

/-- Binary linear subspaces on n labelled coordinates. -/
abbrev Space (n : ℕ) := Submodule (ZMod 2) (Fin n → ZMod 2)

open scoped Classical in
/-- Hamming weight, counting nonzero coordinates. -/
def wt {n : ℕ} (w : Fin n → ZMod 2) : ℕ :=
  (univ.filter fun i => w i ≠ 0).card

namespace Sep32
/-- Binary words indexed by the 32 positions. -/
abbrev W := Fin 32 → ZMod 2
end Sep32

open Sep32
namespace Class32

open scoped Classical in
/-- The positions on which the word is nonzero. -/
def supp (a : W) := univ.filter fun i => a i ≠ 0

end Class32

namespace Sharp32

/-- The all-ones word. -/
def ones : W := fun _ => 1

open scoped Classical in
/-- Every nonzero word has weight 12, 16 or 20. -/
def Allowed (C : Space 32) : Prop :=
  ∀ x : C, x ≠ 0 → wt x.val = 12 ∨ wt x.val = 16 ∨ wt x.val = 20

open scoped Classical in
/-- The code contains the all-ones word and all other nonzero words have weight 12, 16 or 20. -/
def ExtendedAllowed (D : Space 32) : Prop :=
  ones ∈ D ∧ ∀ x : D, x ≠ 0 → x.val ≠ ones →
    wt x.val = 12 ∨ wt x.val = 16 ∨ wt x.val = 20

open scoped Classical in
/-- Equivalence by permutation of all 32 positions, including zero or repeated columns. -/
def Equivalent (D E : Space 32) : Prop :=
  ∃ p : Equiv.Perm (Fin 32), ∀ w : W, w ∈ D ↔ (fun i => w (p i)) ∈ E

open scoped Classical in
/-- Number of positions at which every codeword vanishes. -/
def zeros (C : Space 32) : ℕ :=
  letI : Fintype C := Fintype.ofFinite C
  (univ.filter fun i : Fin 32 => ∀ x : C, x.val i = 0).card

open scoped Classical in
/-- Number of words of the specified weight in the code. -/
def countAt (C : Space 32) (t : ℕ) : ℕ :=
  letI : Fintype C := Fintype.ofFinite C
  (univ.filter fun x : C => wt x.val = t).card

/-- The one-dimensional subspace spanned by the all-ones word. -/
def line : Space 32 := Submodule.span (ZMod 2) {ones}
/-- The subspace obtained by adjoining the all-ones word on the same coordinates. -/
def extension (C : Space 32) : Space 32 := C ⊔ line
/-- The second code is a direct complement to the all-ones line in the first. -/
def IsComplement (D E : Space 32) : Prop :=
  Disjoint E line ∧ extension E = D

end Sharp32

open Sharp32

namespace Group32

open scoped Classical in
/-- Order of the group of coordinate permutations preserving the code. -/
def order (C : Space 32) : ℕ :=
  Nat.card {p : Equiv.Perm (Fin 32) // ∀ w : W, w ∈ C ↔ (fun i => w (p i)) ∈ C}

end Group32

namespace Design32
open Class32 (supp)

/- Every parent gives the same 3-design parameters and local intersections. -/
open scoped Classical in
theorem point_design (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (i : Fin 32) :
    Nat.card {x : D // wt x.val = 12 ∧ i ∈ supp x.val} = 186 :=
  @LeanPool.ShortBinaryCodes.General.Design32.point_design D hd hk i

open scoped Classical in
theorem pair_design (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (i j : Fin 32) (hij : i ≠ j) :
    Nat.card {x : D // wt x.val = 12 ∧ i ∈ supp x.val ∧ j ∈ supp x.val} = 66 :=
  @LeanPool.ShortBinaryCodes.General.Design32.pair_design D hd hk i j hij

open scoped Classical in
theorem triple_design (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (i j k : Fin 32)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Nat.card {x : D // wt x.val = 12 ∧ i ∈ supp x.val ∧
      j ∈ supp x.val ∧ k ∈ supp x.val} = 22 :=
  @LeanPool.ShortBinaryCodes.General.Design32.triple_design D hd hk i j k hij hik hjk

open scoped Classical in
theorem intersection_numbers (D : Space 32)
    (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (a : D) (ha : wt a.val = 12) :
    Nat.card {b : D // wt b.val = 12 ∧ (supp a.val ∩ supp b.val).card = 2} = 60 ∧
    Nat.card {b : D // wt b.val = 12 ∧ (supp a.val ∩ supp b.val).card = 4} = 255 ∧
    Nat.card {b : D // wt b.val = 12 ∧ (supp a.val ∩ supp b.val).card = 6} = 180 :=
  @LeanPool.ShortBinaryCodes.General.Design32.intersection_numbers D hd hk a ha

open scoped Classical in
theorem split12_count (D : Space 32)
    (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (w : D) (hw : wt w.val = 12) :
    Nat.card {x : D // wt x.val = 12 ∧ wt (x.val + w.val) = 12} = 180 :=
  @LeanPool.ShortBinaryCodes.General.Design32.split12_count D hd hk w hw

open scoped Classical in
theorem split16_count (D : Space 32)
    (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (w : D) (hw : wt w.val = 16) :
    Nat.card {x : D // wt x.val = 12 ∧ wt (x.val + w.val) = 12} = 120 :=
  @LeanPool.ShortBinaryCodes.General.Design32.split16_count D hd hk w hw

open scoped Classical in
theorem split20_count (D : Space 32)
    (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) (w : D) (hw : wt w.val = 20) :
    Nat.card {x : D // wt x.val = 12 ∧ wt (x.val + w.val) = 12} = 60 :=
  @LeanPool.ShortBinaryCodes.General.Design32.split20_count D hd hk w hw

open scoped Classical in
theorem span_minimum (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) :
    Submodule.span (ZMod 2) {w : W | w ∈ D ∧ wt w = 12} = D :=
  @LeanPool.ShortBinaryCodes.General.Design32.span_minimum D hd hk

end Design32

namespace Mass32

/-- The word lies at distance exactly j from the code. -/
def layer (D : Space 32) (y : W) (j : ℕ) : Prop :=
  (∀ x : D, j ≤ wt (x.val + y)) ∧ ∃ x : D, wt (x.val + y) = j

open scoped Classical in
/-- Codewords at distance j from a specified word. -/
def near (D : Space 32) (y : W) (j : ℕ) : Finset D :=
  letI : Fintype D := Fintype.ofFinite _
  univ.filter fun x : D => wt (x.val + y) = j

/-- Number of codewords at distance six from the given word. -/
def multi (D : Space 32) (y : W) := (near D y 6).card

/-- Every odd-weight word is within distance seven of the code. -/
def OddBound (D : Space 32) : Prop :=
  ∀ y : W, wt y % 2 = 1 → ∃ x : D, wt (x.val + y) ≤ 7

/-- Coset counts for distances zero through eight in an optimal parent. -/
def profile : List ℕ := [1,32,496,4960,35960,201376,691920,842208,320199]

open scoped Classical in
theorem nearest_counts (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) :
    Nat.card {y : W // multi D y = 1} = 492528 * 2048 ∧
    Nat.card {y : W // multi D y = 2} = 184512 * 2048 ∧
    Nat.card {y : W // multi D y = 3} = 14880 * 2048 :=
  @LeanPool.ShortBinaryCodes.General.Mass32.nearest_counts D hd hk

end Mass32

open Mass32

namespace Odd32

open scoped Classical in
theorem all_odd (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) : OddBound D :=
  @LeanPool.ShortBinaryCodes.General.Odd32.all_odd D hd hk

end Odd32

namespace Deep32

open scoped Classical in
/-- Every nonzero codeword has weight at least twelve. -/
abbrev far (C : Space 32) := ∀ x : C, x ≠ 0 → 12 ≤ wt x.val

theorem distribution (D : Space 32) (hd : far D) (hk : Module.finrank (ZMod 2) D = 11) :
    (∀ y : W, ∃ x : D, wt (x.val + y) ≤ 8) ∧
    (∃ y : W, ∀ x : D, 8 ≤ wt (x.val + y)) ∧
    (∀ j : ℕ, Nat.card {y : W // layer D y j} = profile.getD j 0 * 2048) :=
  @LeanPool.ShortBinaryCodes.General.Deep32.distribution D hd hk

theorem quotient_counts (D : Space 32) (hd : far D)
    (hk : Module.finrank (ZMod 2) D = 11) (j : ℕ) :
    Nat.card {s : W ⧸ D // ∃ y : W, D.mkQ y = s ∧ layer D y j} =
      [1,32,496,4960,35960,201376,691920,842208,320199].getD j 0 :=
  @LeanPool.ShortBinaryCodes.General.Deep32.quotient_counts D hd hk j

open scoped Classical in
theorem deepest (C : Space 32) (hw : Allowed C) (hk : Module.finrank (ZMod 2) C = 10) :
    (∀ y : W, ∃ x : C, wt (x.val + y) ≤ 12) ∧
    (∀ x : C, 12 ≤ wt (x.val + ones)) ∧
    (∀ y : W, (∀ x : C, 12 ≤ wt (x.val + y)) ↔ y + ones ∈ C) :=
  @LeanPool.ShortBinaryCodes.General.Deep32.deepest C hw hk

theorem deepest_count (C : Space 32) (hw : Allowed C) (hk : Module.finrank (ZMod 2) C = 10) :
    Nat.card {y : W // layer C y 12} = 1024 ∧
    Nat.card {s : W ⧸ C // ∃ y : W, C.mkQ y = s ∧ layer C y 12} = 1 :=
  @LeanPool.ShortBinaryCodes.General.Deep32.deepest_count C hw hk

end Deep32

open Deep32

namespace Hit32

open scoped Classical in
/-- The chosen coordinates meet every weight-20 support. -/
def hits (C : Space 32) (s : Finset (Fin 32)) : Prop :=
  ∀ x : C, wt x.val = 20 → ∃ i ∈ s, x.val i ≠ 0

open scoped Classical in
/-- Number of four-element sets meeting every weight-20 support. -/
def transversals (C : Space 32) : ℕ :=
  ((powersetCard 4 (univ : Finset (Fin 32))).filter (hits C)).card

theorem joint_count (C : Space 32) (hw : Allowed C) (hk : Module.finrank (ZMod 2) C = 10) :
    Nat.card {q : W ⧸ C // ∃ y : W, C.mkQ y = q ∧ layer C y 4 ∧ layer C (y + ones) 10} =
      transversals C :=
  @LeanPool.ShortBinaryCodes.General.Hit32.joint_count C hw hk

theorem complete {C E : Space 32} (hc : Allowed C) (kc : Module.finrank (ZMod 2) C = 10)
    (he : Allowed E) (ke : Module.finrank (ZMod 2) E = 10) :
    Equivalent C E ↔ transversals C = transversals E :=
  @LeanPool.ShortBinaryCodes.General.Hit32.complete C E hc kc he ke

theorem spectrum (t : ℕ) :
    (∃ C : Space 32, Allowed C ∧ Module.finrank (ZMod 2) C = 10 ∧ transversals C = t) ↔
    t = 230 ∨ t = 305 ∨ t = 930 ∨ t = 1085 :=
  @LeanPool.ShortBinaryCodes.General.Hit32.spectrum t

theorem zero_criterion (C : Space 32) (hc : Allowed C) (kc : Module.finrank (ZMod 2) C = 10) :
    zeros C = 1 ↔ 930 ≤ transversals C :=
  @LeanPool.ShortBinaryCodes.General.Hit32.zero_criterion C hc kc

end Hit32

open Hit32 (transversals)

namespace Hyper32

/--
Containment in an eleven-dimensional code of minimum distance at least twelve on the same
coordinates.
-/
def Liftable (C : Space 32) :=
  ∃ D : Space 32, far D ∧ Module.finrank (ZMod 2) D = 11 ∧ C ≤ D

/-- An extendible ten-dimensional code of minimum distance at least twelve. -/
def Eligible (C : Space 32) :=
  far C ∧ Module.finrank (ZMod 2) C = 10 ∧ Liftable C

open scoped Classical in
/-- The second subspace lies in the first, has dimension ten and contains the all-ones word. -/
def Member (D C : Space 32) : Prop :=
  C ≤ D ∧ Module.finrank (ZMod 2) C = 10 ∧ ones ∈ C

/-- Number of labelled eleven-dimensional supercodes of minimum distance at least twelve. -/
def parentCount (C : Space 32) : ℕ :=
  Nat.card {D : Space 32 // far D ∧ Module.finrank (ZMod 2) D = 11 ∧ C ≤ D}

theorem all_hyperplanes (D : Space 32) (hd : far D)
    (hk : Module.finrank (ZMod 2) D = 11) :
    Nat.card {C : Space 32 // Member D C} = 1023 ∧
    Nat.card {C : Space 32 // IsComplement D C} = 1024 ∧
    Nat.card {C : Space 32 // C ≤ D ∧ Module.finrank (ZMod 2) C = 10} = 2047 :=
  @LeanPool.ShortBinaryCodes.General.Hyper32.all_hyperplanes D hd hk

theorem cover_bound (C : Space 32) (h : far C) (k : Module.finrank (ZMod 2) C = 10)
    (y : W) : ∃ x : C, wt (x.val + y) ≤ 12 :=
  @LeanPool.ShortBinaryCodes.General.Hyper32.cover_bound C h k y

theorem extendible (C : Space 32) (h : far C) (k : Module.finrank (ZMod 2) C = 10) :
    (∃ y, layer C y 12) ↔ Liftable C :=
  @LeanPool.ShortBinaryCodes.General.Hyper32.extendible C h k

open scoped Classical in
theorem no_constant (C : Space 32) (h : far C) (k : Module.finrank (ZMod 2) C = 10)
    (one : ones ∉ C) : (∃ y, layer C y 12) ↔ Allowed C :=
  @LeanPool.ShortBinaryCodes.General.Hyper32.no_constant C h k one

theorem one_or_two (C : Space 32) (hc : Eligible C) :
    parentCount C = 1 ∨ parentCount C = 2 :=
  @LeanPool.ShortBinaryCodes.General.Hyper32.one_or_two C hc

open scoped Classical in
theorem five_classes :
    ∃ R : Fin 5 → Space 32,
      (∀ i, Eligible (R i) ∧ ones ∈ R i) ∧
      (∀ i j, Equivalent (R i) (R j) → i = j) ∧
      ∀ C : Space 32, Eligible C → ones ∈ C → ∃! i, Equivalent C (R i) :=
  @LeanPool.ShortBinaryCodes.General.Hyper32.five_classes

/-- Four-set transversal counts in the order of the nine representatives. -/
def score : Fin 9 → ℕ := ![230,930,305,1085,270,240,390,280,160]
/-- Orders of the coordinate automorphism groups of the nine representatives. -/
def sizes : Fin 9 → ℕ := ![5,155,5,155,10,20,10,20,160]
/-- Numbers of labelled parents containing each of the nine representatives. -/
def degrees : Fin 9 → ℕ := ![1,1,1,1,1,2,1,2,2]
/-- Numbers of weight-12 words in the nine representatives. -/
def light : Fin 9 → ℕ := ![246,310,246,310,240,256,240,256,240]
/-- Numbers of weight-16 words in the nine representatives. -/
def middle : Fin 9 → ℕ := ![527,527,527,527,542,510,542,510,542]
/-- Numbers of weight-20 words in the nine representatives. -/
def heavy : Fin 9 → ℕ := ![250,186,250,186,240,256,240,256,240]

theorem nine_classes :
    ∃ R : Fin 9 → Space 32,
      (∀ i, Eligible (R i) ∧ transversals (R i) = score i) ∧
      (∀ i j, Equivalent (R i) (R j) → i = j) ∧
      ∀ C : Space 32, Eligible C → ∃! i, Equivalent C (R i) :=
  @LeanPool.ShortBinaryCodes.General.Hyper32.nine_classes

theorem classification {C E : Space 32} (hc : Eligible C) (he : Eligible E) :
    Equivalent C E ↔ transversals C = transversals E :=
  @LeanPool.ShortBinaryCodes.General.Hyper32.classification C E hc he

theorem catalogue (C : Space 32) (hc : Eligible C) :
    ∃! i : Fin 9, transversals C = score i ∧
      countAt C 12 = light i ∧ countAt C 16 = middle i ∧ countAt C 20 = heavy i ∧
      Group32.order C = sizes i ∧ parentCount C = degrees i ∧
      Nat.card {s : W ⧸ C // ∃ y : W, C.mkQ y = s ∧ layer C y 12} = degrees i ∧
      Nat.card {y : W // layer C y 12} = degrees i * 1024 :=
  @LeanPool.ShortBinaryCodes.General.Hyper32.catalogue C hc

theorem labelled :
    Nat.card {C : Space 32 // Eligible C} * 4960 = 3567 * Nat.factorial 32 ∧
    Nat.card {C : Space 32 // Eligible C ∧ parentCount C = 1} * 4960 = 3040 * Nat.factorial 32 ∧
    Nat.card {C : Space 32 // Eligible C ∧ parentCount C = 2} * 4960 = 527 * Nat.factorial 32 :=
  @LeanPool.ShortBinaryCodes.General.Hyper32.labelled

/-- The dimension, weight restrictions and counts shared by the two boundary examples. -/
def commonProfile (C : Space 32) : Prop :=
  Module.finrank (ZMod 2) C = 10 ∧ ExtendedAllowed C ∧
    countAt C 12 = 240 ∧ countAt C 16 = 542 ∧ countAt C 20 = 240

theorem boundary :
    ∃ C E : Space 32, commonProfile C ∧ commonProfile E ∧
      (∀ t : ℕ, countAt C t = countAt E t) ∧
      transversals C = 160 ∧ transversals E = 272 ∧ Liftable C ∧ ¬ Liftable E :=
  @LeanPool.ShortBinaryCodes.General.Hyper32.boundary

end Hyper32

namespace Peer32

/-- A length-32 parent of dimension eleven and minimum distance at least twelve. -/
def Optimal (D : Space 32) : Prop :=
  far D ∧ Module.finrank (ZMod 2) D = 11

open scoped Classical in
/-- Distinct labelled optimal parents whose intersection has dimension ten. -/
def Adj (D E : Space 32) : Prop :=
  Optimal D ∧ Optimal E ∧ E ≠ D ∧ Module.finrank (ZMod 2) (D ⊓ E : Space 32) = 10

theorem degrees (D : Space 32) (hd : far D) (hk : Module.finrank (ZMod 2) D = 11) :
    Nat.card {E : Space 32 // Adj D E ∧ Equivalent D E} = 496 ∧
    Nat.card {E : Space 32 // Adj D E ∧ ¬ Equivalent D E} = 31 ∧
    Nat.card {E : Space 32 // Adj D E} = 527 :=
  @LeanPool.ShortBinaryCodes.General.Peer32.degrees D hd hk

end Peer32

end
end LeanPool.ShortBinaryCodes.Layers
