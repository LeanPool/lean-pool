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

public import LeanPool.ShortBinaryCodes.ShortSolution
public import LeanPool.ShortBinaryCodes.LayersSolution
public import LeanPool.ShortBinaryCodes.MissedSolution
public import LeanPool.ShortBinaryCodes.GeometrySolution
public import LeanPool.ShortBinaryCodes.RecoverySolution
public import LeanPool.ShortBinaryCodes.RanksSolution
public import LeanPool.ShortBinaryCodes.Edge32
public import LeanPool.ShortBinaryCodes.ExactRange
public import LeanPool.ShortBinaryCodes.Vacuity
meta import LeanPoolLinters.Challenge

/-!
Binary linear codes of lengths 31 and 32, their subcodes and weight restrictions.
All coordinates are retained. Equivalence is by coordinate permutation.
The final eight statements treat character bounds and a family of other lengths.
-/

challenge_pair

open Finset
open LeanPool.ShortBinaryCodes.General

public theorem problem_square_bound :
    ∀ {n : ℕ} (C : Space n) (_hn : 2 < n)
      (_hw : ∀ w : C, w ≠ 0 → (n : ℤ) - 2 * wt w.val = 0 ∨ ((n : ℤ) - 2 * wt w.val)^2 = 2 * n),
      2 ^ Module.finrank (ZMod 2) C ≤ n ^ 2 ∧
        (2 ^ Module.finrank (ZMod 2) C = n ^ 2 ↔ PairSumsDistinct C) :=
  LeanPool.ShortBinaryCodes.General.square_bound

public theorem problem_length32_pair_criterion :
    ∀ (C : Space 32) (_hw : ∀ w : C, w ≠ 0 → wt w.val = 12 ∨ wt w.val = 16 ∨ wt w.val = 20),
      Module.finrank (ZMod 2) C = 10 ↔ PairSumsDistinct C :=
  LeanPool.ShortBinaryCodes.General.length32_pair_criterion

public theorem problem_sharp32_optimal :
    (∀ C : Space 32, Sharp32.Allowed C → Module.finrank (ZMod 2) C ≤ 10) ∧
    ∃ C : Space 32, Sharp32.Allowed C ∧ Module.finrank (ZMod 2) C = 10 ∧
      Sharp32.Projective C ∧ Sharp32.AllThree C :=
  LeanPool.ShortBinaryCodes.General.Sharp32.optimal

public theorem problem_sharp32_spectrum :
    ∀ (C : Space 32) (_hw : Sharp32.Allowed C) (_hk : Module.finrank (ZMod 2) C = 10),
      Sharp32.Realizes C 0 246 527 250 ∨ Sharp32.Realizes C 1 310 527 186 :=
  LeanPool.ShortBinaryCodes.General.Sharp32.spectrum

public theorem problem_sharp32_extension_spec :
    ∀ (C : Space 32) (_hw : Sharp32.Allowed C) (_hk : Module.finrank (ZMod 2) C = 10),
      Sharp32.ExtendedAllowed (Sharp32.extension C) ∧
        Module.finrank (ZMod 2) (Sharp32.extension C) = 11 :=
  LeanPool.ShortBinaryCodes.General.Sharp32.extension_spec

public theorem problem_sharp32_selfComplementary :
    ∀ (D : Space 32) (_hd : Sharp32.ExtendedAllowed D) (_hk : Module.finrank (ZMod 2) D = 11),
      Sharp32.ComplementCounts D :=
  LeanPool.ShortBinaryCodes.General.Sharp32.selfComplementary

public theorem problem_sharp32_extended_spectrum :
    ∀ (D : Space 32) (_hd : Sharp32.ExtendedAllowed D) (_hk : Module.finrank (ZMod 2) D = 11),
      Sharp32.ExtendedSpectrum D :=
  LeanPool.ShortBinaryCodes.General.Sharp32.extended_spectrum

public theorem problem_sharp32_complement_iff :
    ∀ (D : Space 32) (_hd : Sharp32.ExtendedAllowed D) (_hk : Module.finrank (ZMod 2) D = 11)
      (E : Space 32),
      Sharp32.IsComplement D E ↔ E ≤ D ∧ Sharp32.Allowed E ∧ Module.finrank (ZMod 2) E = 10 :=
  LeanPool.ShortBinaryCodes.General.Sharp32.complement_iff

public theorem problem_sharp32_two_parents :
    ∃ D D' : Space 32, Sharp32.ExtendedAllowed D ∧ Module.finrank (ZMod 2) D = 11 ∧
    Sharp32.ExtendedAllowed D' ∧ Module.finrank (ZMod 2) D' = 11 ∧ ¬ Sharp32.Equivalent D D' ∧
    ∀ E : Space 32, Sharp32.ExtendedAllowed E → Module.finrank (ZMod 2) E = 11 →
      Sharp32.Equivalent E D ∨ Sharp32.Equivalent E D' :=
  LeanPool.ShortBinaryCodes.General.Sharp32.two_parents

public theorem problem_sharp32_equivalence_criterion :
    ∀ (C E : Space 32) (_hc : Sharp32.Allowed C) (_kc : Module.finrank (ZMod 2) C = 10)
      (_he : Sharp32.Allowed E) (_ke : Module.finrank (ZMod 2) E = 10),
      Sharp32.Equivalent C E ↔ Sharp32.Equivalent (Sharp32.extension C) (Sharp32.extension E) ∧
        Sharp32.zeros C = Sharp32.zeros E :=
  LeanPool.ShortBinaryCodes.General.Sharp32.equivalence_criterion

public theorem problem_sharp32_four_classes :
    ∃ R : Fin 4 → Space 32,
      (∀ i, Sharp32.Allowed (R i) ∧ Module.finrank (ZMod 2) (R i) = 10 ∧
        Sharp32.zeros (R i) = i.val % 2) ∧
      (∀ i j, Sharp32.Equivalent (R i) (R j) → i = j) ∧
      ∀ C : Space 32, Sharp32.Allowed C → Module.finrank (ZMod 2) C = 10 →
        ∃! i, Sharp32.Equivalent C (R i) :=
  LeanPool.ShortBinaryCodes.General.Sharp32.four_classes

public theorem problem_sharp32_class_size :
    ∀ (D : Space 32) (_hd : Sharp32.ExtendedAllowed D) (_hk : Module.finrank (ZMod 2) D = 11)
      (C : Space 32) (_hc : Sharp32.IsComplement D C),
      Nat.card {E : Space 32 // Sharp32.IsComplement D E ∧ Sharp32.Equivalent E C} =
        if Sharp32.zeros C = 0 then 992 else 32 :=
  LeanPool.ShortBinaryCodes.General.Sharp32.class_size

public theorem problem_parent32_short_optimal :
    (∀ C : Space 19, (∀ x : C, x ≠ 0 → 6 ≤ wt x.val) →
      Module.finrank (ZMod 2) C ≤ 9) ∧
    ∃ C : Space 19, (∀ x : C, x ≠ 0 → 6 ≤ wt x.val) ∧
      Module.finrank (ZMod 2) C = 9 ∧ (∃ x : C, wt x.val = 6) :=
  LeanPool.ShortBinaryCodes.General.Parent32.short_optimal

public theorem problem_parent32_forced :
    ∀ (D : Space 32) (_hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val) (_hk : Module.finrank (ZMod 2) D = 11),
      Sharp32.ExtendedAllowed D :=
  LeanPool.ShortBinaryCodes.General.Parent32.forced

public theorem problem_parent32_optimal_parents :
    (∀ D : Space 32, (∀ x : D, x ≠ 0 → 12 ≤ wt x.val) →
      Module.finrank (ZMod 2) D ≤ 11) ∧
    ∃ R : Fin 2 → Space 32,
      (∀ i, (∀ x : R i, x ≠ 0 → 12 ≤ wt x.val) ∧
        Module.finrank (ZMod 2) (R i) = 11 ∧ (∃ x : R i, wt x.val = 12)) ∧
      (∀ i j, Sharp32.Equivalent (R i) (R j) → i = j) ∧
      ∀ D : Space 32, (∀ x : D, x ≠ 0 → 12 ≤ wt x.val) →
        Module.finrank (ZMod 2) D = 11 → ∃! i, Sharp32.Equivalent D (R i) :=
  LeanPool.ShortBinaryCodes.General.Parent32.optimal_parents

public theorem problem_group32_parent_automorphisms :
    ∀ (D : Space 32) (_hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val) (_hk : Module.finrank (ZMod 2) D = 11),
      Group32.order D = 4960 :=
  LeanPool.ShortBinaryCodes.General.Group32.parent_automorphisms

public theorem problem_group32_complement_automorphisms :
    ∀ (C : Space 32) (_hc : Sharp32.Allowed C) (_hk : Module.finrank (ZMod 2) C = 10),
      Group32.order C = if Sharp32.zeros C = 0 then 5 else 155 :=
  LeanPool.ShortBinaryCodes.General.Group32.complement_automorphisms

public theorem problem_group32_parent_count :
    Nat.card {D : Space 32 // (∀ x : D, x ≠ 0 → 12 ≤ wt x.val) ∧
      Module.finrank (ZMod 2) D = 11} * 4960 = 2 * Nat.factorial 32 :=
  LeanPool.ShortBinaryCodes.General.Group32.parent_count

public theorem problem_group32_complement_count :
    ∀ (z : Fin 2),
      Nat.card {C : Space 32 // Sharp32.Allowed C ∧ Module.finrank (ZMod 2) C = 10 ∧
        Sharp32.zeros C = z.val} *
        (if z.val = 0 then 5 else 155) = 2 * Nat.factorial 32 :=
  LeanPool.ShortBinaryCodes.General.Group32.complement_count

public theorem problem_group32_same_group :
    ∃ D E : Space 32,
      (∀ x : D, x ≠ 0 → 12 ≤ wt x.val) ∧ Module.finrank (ZMod 2) D = 11 ∧
      (∀ x : E, x ≠ 0 → 12 ≤ wt x.val) ∧ Module.finrank (ZMod 2) E = 11 ∧
      ¬ Sharp32.Equivalent D E ∧
      ∀ p : Equiv.Perm (Fin 32),
        (∀ w : Fin 32 → ZMod 2, w ∈ D ↔ (fun i => w (p i)) ∈ D) ↔
        (∀ w : Fin 32 → ZMod 2, w ∈ E ↔ (fun i => w (p i)) ∈ E) :=
  LeanPool.ShortBinaryCodes.General.Group32.same_group

public theorem problem_base31_forced :
    ∀ (C : Space 31) (_hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val) (_hk : Module.finrank (ZMod 2) C = 10),
      ∀ x : C, x ≠ 0 → wt x.val = 12 ∨ wt x.val = 16 ∨ wt x.val = 20 :=
  LeanPool.ShortBinaryCodes.General.Base31.forced

public theorem problem_distance31_optimal :
    (∀ C : Space 31, Distance31.far C → Module.finrank (ZMod 2) C ≤ 10) ∧
    ∃ R : Fin 2 → Space 31,
      (∀ i, Distance31.far (R i) ∧ Module.finrank (ZMod 2) (R i) = 10 ∧
        Pad31.countAt31 (R i) 12 = 310 ∧ Pad31.countAt31 (R i) 16 = 527 ∧
          Pad31.countAt31 (R i) 20 = 186) ∧
      (∀ i j, Pad31.Equivalent31 (R i) (R j) → i = j) ∧
      ∀ C : Space 31, Distance31.far C → Module.finrank (ZMod 2) C = 10 →
        ∃! i, Pad31.Equivalent31 C (R i) :=
  LeanPool.ShortBinaryCodes.General.Distance31.optimal

public theorem problem_distance31_profile :
    ∀ (C : Space 31) (_hd : Distance31.far C) (_hk : Module.finrank (ZMod 2) C = 10),
      Pad31.countAt31 C 12 = 310 ∧ Pad31.countAt31 C 16 = 527 ∧ Pad31.countAt31 C 20 = 186 ∧
      (∀ i : Fin 31, ∃ x : C, x.val i ≠ 0) ∧
      (∀ i j : Fin 31, i ≠ j → ∃ x : C, x.val i ≠ x.val j) :=
  LeanPool.ShortBinaryCodes.General.Distance31.profile

public theorem problem_distance31_parent_iff :
    ∀ (C D : Space 31) (_hc : Distance31.far C) (_kc : Module.finrank (ZMod 2) C = 10)
      (_hd : Distance31.far D) (_kd : Module.finrank (ZMod 2) D = 10),
      Pad31.Equivalent31 C D ↔ Sharp32.Equivalent (Sharp32.extension (Pad31.pad C))
        (Sharp32.extension (Pad31.pad D)) :=
  LeanPool.ShortBinaryCodes.General.Distance31.parent_iff

public theorem problem_distance31_unique_extension :
    ∀ (C : Space 31) (_hd : Distance31.far C) (_hk : Module.finrank (ZMod 2) C = 10),
      ∃! D : Space 32, Distance31.far D ∧ Module.finrank (ZMod 2) D = 11 ∧ Pad31.pad C ≤ D :=
  LeanPool.ShortBinaryCodes.General.Distance31.unique_extension

public theorem problem_distance31_labelled_bijection :
    ∃ e : {C : Space 31 // Distance31.far C ∧ Module.finrank (ZMod 2) C = 10} ≃
      {D : Space 32 // Distance31.far D ∧ Module.finrank (ZMod 2) D = 11},
      (∀ C, (e C).val = Sharp32.extension (Pad31.pad C.val)) ∧
      (∀ D, (e.symm D).val = Distance31.shorten D.val) :=
  LeanPool.ShortBinaryCodes.General.Distance31.labelled_bijection

public theorem problem_distance31_symmetry :
    ∀ (C : Space 31) (_hd : Distance31.far C) (_hk : Module.finrank (ZMod 2) C = 10),
      Pad31.order31 C = 155 ∧ ∃ p : Equiv.Perm (Fin 31),
        (∀ w : Fin 31 → ZMod 2, w ∈ C ↔ (fun i => w (p i)) ∈ C) ∧
        orderOf p = 31 ∧ p.IsCycle ∧
        ∀ i j : Fin 31, ∃ k : ℕ, k < 31 ∧ (p ^ k) i = j :=
  LeanPool.ShortBinaryCodes.General.Distance31.symmetry

public theorem problem_distance31_cyclic_classes :
    ∃ R : Fin 2 → Space 31,
      (∀ i, Distance31.far (R i) ∧ Module.finrank (ZMod 2) (R i) = 10 ∧ Pad31.Cyclic31 (R i)) ∧
      (∀ i j, Pad31.Equivalent31 (R i) (R j) → i = j) ∧
      ∀ C : Space 31, Distance31.far C → Module.finrank (ZMod 2) C = 10 →
        ∃! i, Pad31.Equivalent31 C (R i) :=
  LeanPool.ShortBinaryCodes.General.Distance31.cyclic_classes

public theorem problem_distance31_labelled_per_class :
    ∀ (C : Space 31) (_hd : Distance31.far C) (_hk : Module.finrank (ZMod 2) C = 10),
      Nat.card {D : Space 31 // Pad31.Equivalent31 C D} * 155 = Nat.factorial 31 :=
  LeanPool.ShortBinaryCodes.General.Distance31.labelled_per_class

public theorem problem_distance31_labelled_count :
    Nat.card {C : Space 31 // Distance31.far C ∧ Module.finrank (ZMod 2) C = 10} * 155 =
      2 * Nat.factorial 31 :=
  LeanPool.ShortBinaryCodes.General.Distance31.labelled_count

public theorem problem_cyclicmass_per_class :
    ∀ (C : Space 31) (_hd : Distance31.far C) (_hk : Module.finrank (ZMod 2) C = 10),
      Nat.card {D : Space 31 // Pad31.Equivalent31 C D ∧ Pad31.Cyclic31 D} = 6 :=
  LeanPool.ShortBinaryCodes.General.CyclicMass.per_class

public theorem problem_cyclicmass_all_cyclic :
    Nat.card {C : Space 31 // Distance31.far C ∧ Module.finrank (ZMod 2) C = 10 ∧
      Pad31.Cyclic31 C} = 12 :=
  LeanPool.ShortBinaryCodes.General.CyclicMass.all_cyclic

public theorem problem_distance31_radius :
    ∀ {C : Space 31} (_hd : Distance31.far C) (_hk : Module.finrank (ZMod 2) C = 10),
      (∀ y : Distance31.Word, ∃ x : C, wt (x.val + y) ≤ 11) ∧
      (∃ y : Distance31.Word, ∀ x : C, 11 ≤ wt (x.val + y)) :=
  LeanPool.ShortBinaryCodes.General.Distance31.radius

public theorem problem_distance31_deepest_iff :
    ∀ {C : Space 31} (_hd : Distance31.far C) (_hk : Module.finrank (ZMod 2) C = 10)
      (y : Distance31.Word),
      (∀ x : C, 11 ≤ wt (x.val + y)) ↔ Distance31.anti y ∈ C :=
  LeanPool.ShortBinaryCodes.General.Distance31.deepest_iff

public theorem problem_distance31_outer_distances :
    ∀ (C : Space 31) (_hd : Distance31.far C) (_hk : Module.finrank (ZMod 2) C = 10)
      (y : Distance31.Word) (_hy : ∀ x : C, 11 ≤ wt (x.val + y)),
      Distance31.neighbours C y 11 = 186 ∧ Distance31.neighbours C y 15 = 527 ∧
        Distance31.neighbours C y 19 = 310 ∧ Distance31.neighbours C y 31 = 1 :=
  LeanPool.ShortBinaryCodes.General.Distance31.outer_distances

public theorem problem_distance31_farthest_count :
    ∀ {C : Space 31} (_hd : Distance31.far C) (_hk : Module.finrank (ZMod 2) C = 10),
      Nat.card {y : Distance31.Word // ∀ x : C, 11 ≤ wt (x.val + y)} = 1024 :=
  LeanPool.ShortBinaryCodes.General.Distance31.farthest_count

public theorem problem_binarydual_macWilliams :
    ∀ {n : ℕ} (C : Space n) [Fintype C] (k : ℕ),
      (∑ x : C, BinaryDual.kraw n (wt x.val) k) =
        (2 : ℤ)^Module.finrank (ZMod 2) C * BinaryDual.weightCount (BinaryDual.dual C) k :=
  LeanPool.ShortBinaryCodes.General.BinaryDual.macWilliams

public theorem problem_binarydual_spectrum31 :
    ∀ (C : Space 31) (_hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val) (_hk : Module.finrank (ZMod 2) C = 10)
      (k : ℕ),
      BinaryDual.weightCount (BinaryDual.dual C) k = BinaryDual.profile31.getD k 0 :=
  LeanPool.ShortBinaryCodes.General.BinaryDual.spectrum31

public theorem problem_binarydual_spectrum32 :
    ∀ (C : Space 32) (_hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val) (_hk : Module.finrank (ZMod 2) C = 11)
      (k : ℕ),
      BinaryDual.weightCount (BinaryDual.dual C) k = BinaryDual.profile32.getD k 0 :=
  LeanPool.ShortBinaryCodes.General.BinaryDual.spectrum32

public theorem problem_binarydual_dual31 :
    ∀ (C : Space 31) (_hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val) (_hk : Module.finrank (ZMod 2) C = 10),
      (∀ x : BinaryDual.dual C, x ≠ 0 → 5 ≤ wt x.val) ∧
      (∃ x : BinaryDual.dual C, wt x.val = 5) ∧ BinaryDual.weightCount (BinaryDual.dual C) 5 =
        186 :=
  LeanPool.ShortBinaryCodes.General.BinaryDual.dual31

public theorem problem_binarydual_dual32 :
    ∀ (C : Space 32) (_hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val) (_hk : Module.finrank (ZMod 2) C = 11),
      (∀ x : BinaryDual.dual C, x ≠ 0 → 6 ≤ wt x.val) ∧
      (∃ x : BinaryDual.dual C, wt x.val = 6) ∧ BinaryDual.weightCount (BinaryDual.dual C) 6 =
        992 :=
  LeanPool.ShortBinaryCodes.General.BinaryDual.dual32

public theorem problem_binarydual_design31 :
    ∀ (C : Space 31) (_hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val) (_hk : Module.finrank (ZMod 2) C = 10)
      (T : Finset (Fin 31)) (_ht : T.card = 2),
      (BinaryDual.blocksThrough C 5 T).card = 4 :=
  LeanPool.ShortBinaryCodes.General.BinaryDual.design31

public theorem problem_binarydual_design32 :
    ∀ (C : Space 32) (_hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val) (_hk : Module.finrank (ZMod 2) C = 11)
      (T : Finset (Fin 32)) (_ht : T.card = 3),
      (BinaryDual.blocksThrough C 6 T).card = 4 :=
  LeanPool.ShortBinaryCodes.General.BinaryDual.design32

public theorem problem_binarydual_hamming :
    ∀ {n : ℕ} (x y : Fin n → ZMod 2),
      wt (x + y) = (univ.filter fun i => x i ≠ y i).card :=
  LeanPool.ShortBinaryCodes.General.BinaryDual.hamming

public theorem problem_binarydual_packing31 :
    ∀ (C : Space 31) (_hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val) (_hk : Module.finrank (ZMod 2) C = 10)
      (y : Fin 31 → ZMod 2),
      let N := BinaryDual.neighbours (BinaryDual.dual C) y
      N 3 + N 2 + 5 * N 1 + 5 * N 0 = 5 :=
  LeanPool.ShortBinaryCodes.General.BinaryDual.packing31

public theorem problem_binarydual_packing32 :
    ∀ (C : Space 32) (_hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val) (_hk : Module.finrank (ZMod 2) C = 11)
      (y : Fin 32 → ZMod 2),
      let N := BinaryDual.neighbours (BinaryDual.dual C) y
      N 4 + 8 * N 3 + 10 * N 2 + 40 * N 1 + 40 * N 0 = 40 :=
  LeanPool.ShortBinaryCodes.General.BinaryDual.packing32

public theorem problem_binarydual_radius31 :
    ∀ (C : Space 31) (_hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val) (_hk : Module.finrank (ZMod 2) C = 10),
      (∀ y : Fin 31 → ZMod 2, ∃ x : BinaryDual.dual C, wt (x.val + y) ≤ 3) ∧
      (∃ y : Fin 31 → ZMod 2, ∀ x : BinaryDual.dual C, 3 ≤ wt (x.val + y)) ∧
      (∀ y : Fin 31 → ZMod 2, (∀ x : BinaryDual.dual C, 3 ≤ wt (x.val + y)) →
        BinaryDual.neighbours (BinaryDual.dual C) y 3 = 5) :=
  LeanPool.ShortBinaryCodes.General.BinaryDual.radius31

public theorem problem_binarydual_radius32 :
    ∀ (C : Space 32) (_hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val) (_hk : Module.finrank (ZMod 2) C = 11),
      (∀ y : Fin 32 → ZMod 2, ∃ x : BinaryDual.dual C, wt (x.val + y) ≤ 4) ∧
      (∃ y : Fin 32 → ZMod 2, ∀ x : BinaryDual.dual C, 4 ≤ wt (x.val + y)) ∧
      (∀ y : Fin 32 → ZMod 2, (∀ x : BinaryDual.dual C, 4 ≤ wt (x.val + y)) →
        BinaryDual.neighbours (BinaryDual.dual C) y 4 = 40) :=
  LeanPool.ShortBinaryCodes.General.BinaryDual.radius32

-- Distance layers and extensions on the original 32 coordinates.
open LeanPool.ShortBinaryCodes

public theorem problem_layers_design32_point_design :
    ∀ (D : Layers.Space 32) (_hd : ∀ x : D, x ≠ 0 → 12 ≤ Layers.wt x.val)
      (_hk : Module.finrank (ZMod 2) D = 11) (i : Fin 32),
      Nat.card {x : D // Layers.wt x.val = 12 ∧ i ∈ Layers.Class32.supp x.val} = 186 :=
  LeanPool.ShortBinaryCodes.Layers.Design32.point_design

public theorem problem_layers_design32_pair_design :
    ∀ (D : Layers.Space 32) (_hd : ∀ x : D, x ≠ 0 → 12 ≤ Layers.wt x.val)
      (_hk : Module.finrank (ZMod 2) D = 11) (i j : Fin 32) (_hij : i ≠ j),
      Nat.card {x : D // Layers.wt x.val = 12 ∧ i ∈ Layers.Class32.supp x.val ∧
        j ∈ Layers.Class32.supp x.val} = 66 :=
  LeanPool.ShortBinaryCodes.Layers.Design32.pair_design

public theorem problem_layers_design32_triple_design :
    ∀ (D : Layers.Space 32) (_hd : ∀ x : D, x ≠ 0 → 12 ≤ Layers.wt x.val)
      (_hk : Module.finrank (ZMod 2) D = 11) (i j k : Fin 32) (_hij : i ≠ j) (_hik : i ≠ k)
      (_hjk : j ≠ k),
      Nat.card {x : D // Layers.wt x.val = 12 ∧ i ∈ Layers.Class32.supp x.val ∧
        j ∈ Layers.Class32.supp x.val ∧ k ∈ Layers.Class32.supp x.val} = 22 :=
  LeanPool.ShortBinaryCodes.Layers.Design32.triple_design

public theorem problem_layers_design32_intersection_numbers :
    ∀ (D : Layers.Space 32) (_hd : ∀ x : D, x ≠ 0 → 12 ≤ Layers.wt x.val)
      (_hk : Module.finrank (ZMod 2) D = 11) (a : D) (_ha : Layers.wt a.val = 12),
      Nat.card {b : D // Layers.wt b.val = 12 ∧ (Layers.Class32.supp a.val ∩
        Layers.Class32.supp b.val).card = 2} = 60 ∧
      Nat.card {b : D // Layers.wt b.val = 12 ∧ (Layers.Class32.supp a.val ∩
        Layers.Class32.supp b.val).card = 4} = 255 ∧
      Nat.card {b : D // Layers.wt b.val = 12 ∧ (Layers.Class32.supp a.val ∩
        Layers.Class32.supp b.val).card = 6} = 180 :=
  LeanPool.ShortBinaryCodes.Layers.Design32.intersection_numbers

public theorem problem_layers_design32_split12_count :
    ∀ (D : Layers.Space 32) (_hd : ∀ x : D, x ≠ 0 → 12 ≤ Layers.wt x.val)
      (_hk : Module.finrank (ZMod 2) D = 11) (w : D) (_hw : Layers.wt w.val = 12),
      Nat.card {x : D // Layers.wt x.val = 12 ∧ Layers.wt (x.val + w.val) = 12} = 180 :=
  LeanPool.ShortBinaryCodes.Layers.Design32.split12_count

public theorem problem_layers_design32_split16_count :
    ∀ (D : Layers.Space 32) (_hd : ∀ x : D, x ≠ 0 → 12 ≤ Layers.wt x.val)
      (_hk : Module.finrank (ZMod 2) D = 11) (w : D) (_hw : Layers.wt w.val = 16),
      Nat.card {x : D // Layers.wt x.val = 12 ∧ Layers.wt (x.val + w.val) = 12} = 120 :=
  LeanPool.ShortBinaryCodes.Layers.Design32.split16_count

public theorem problem_layers_design32_split20_count :
    ∀ (D : Layers.Space 32) (_hd : ∀ x : D, x ≠ 0 → 12 ≤ Layers.wt x.val)
      (_hk : Module.finrank (ZMod 2) D = 11) (w : D) (_hw : Layers.wt w.val = 20),
      Nat.card {x : D // Layers.wt x.val = 12 ∧ Layers.wt (x.val + w.val) = 12} = 60 :=
  LeanPool.ShortBinaryCodes.Layers.Design32.split20_count

public theorem problem_layers_design32_span_minimum :
    ∀ (D : Layers.Space 32) (_hd : ∀ x : D, x ≠ 0 → 12 ≤ Layers.wt x.val)
      (_hk : Module.finrank (ZMod 2) D = 11),
      Submodule.span (ZMod 2) {w : Layers.Sep32.W | w ∈ D ∧ Layers.wt w = 12} = D :=
  LeanPool.ShortBinaryCodes.Layers.Design32.span_minimum

public theorem problem_layers_mass32_nearest_counts :
    ∀ (D : Layers.Space 32) (_hd : ∀ x : D, x ≠ 0 → 12 ≤ Layers.wt x.val)
      (_hk : Module.finrank (ZMod 2) D = 11),
      Nat.card {y : Layers.Sep32.W // Layers.Mass32.multi D y = 1} = 492528 * 2048 ∧
      Nat.card {y : Layers.Sep32.W // Layers.Mass32.multi D y = 2} = 184512 * 2048 ∧
      Nat.card {y : Layers.Sep32.W // Layers.Mass32.multi D y = 3} = 14880 * 2048 :=
  LeanPool.ShortBinaryCodes.Layers.Mass32.nearest_counts

public theorem problem_layers_odd32_all_odd :
    ∀ (D : Layers.Space 32) (_hd : ∀ x : D, x ≠ 0 → 12 ≤ Layers.wt x.val)
      (_hk : Module.finrank (ZMod 2) D = 11),
      Layers.Mass32.OddBound D :=
  LeanPool.ShortBinaryCodes.Layers.Odd32.all_odd

public theorem problem_layers_deep32_distribution :
    ∀ (D : Layers.Space 32) (_hd : Layers.Deep32.far D) (_hk : Module.finrank (ZMod 2) D = 11),
      (∀ y : Layers.Sep32.W, ∃ x : D, Layers.wt (x.val + y) ≤ 8) ∧
      (∃ y : Layers.Sep32.W, ∀ x : D, 8 ≤ Layers.wt (x.val + y)) ∧
      (∀ j : ℕ, Nat.card {y : Layers.Sep32.W // Layers.Mass32.layer D y j} =
        Layers.Mass32.profile.getD j 0 * 2048) :=
  LeanPool.ShortBinaryCodes.Layers.Deep32.distribution

public theorem problem_layers_deep32_quotient_counts :
    ∀ (D : Layers.Space 32) (_hd : Layers.Deep32.far D) (_hk : Module.finrank (ZMod 2) D = 11)
      (j : ℕ),
      Nat.card {s : Layers.Sep32.W ⧸ D // ∃ y : Layers.Sep32.W, D.mkQ y = s ∧
        Layers.Mass32.layer D y j} =
        [1,32,496,4960,35960,201376,691920,842208,320199].getD j 0 :=
  LeanPool.ShortBinaryCodes.Layers.Deep32.quotient_counts

public theorem problem_layers_deep32_deepest :
    ∀ (C : Layers.Space 32) (_hw : Layers.Sharp32.Allowed C) (_hk : Module.finrank (ZMod 2) C = 10),
      (∀ y : Layers.Sep32.W, ∃ x : C, Layers.wt (x.val + y) ≤ 12) ∧
      (∀ x : C, 12 ≤ Layers.wt (x.val + Layers.Sharp32.ones)) ∧
      (∀ y : Layers.Sep32.W, (∀ x : C, 12 ≤ Layers.wt (x.val + y)) ↔ y + Layers.Sharp32.ones ∈ C) :=
  LeanPool.ShortBinaryCodes.Layers.Deep32.deepest

public theorem problem_layers_deep32_deepest_count :
    ∀ (C : Layers.Space 32) (_hw : Layers.Sharp32.Allowed C) (_hk : Module.finrank (ZMod 2) C = 10),
      Nat.card {y : Layers.Sep32.W // Layers.Mass32.layer C y 12} = 1024 ∧
      Nat.card {s : Layers.Sep32.W ⧸ C // ∃ y : Layers.Sep32.W, C.mkQ y = s ∧
        Layers.Mass32.layer C y 12} = 1 :=
  LeanPool.ShortBinaryCodes.Layers.Deep32.deepest_count

public theorem problem_layers_hit32_joint_count :
    ∀ (C : Layers.Space 32) (_hw : Layers.Sharp32.Allowed C) (_hk : Module.finrank (ZMod 2) C = 10),
      Nat.card {q : Layers.Sep32.W ⧸ C // ∃ y : Layers.Sep32.W, C.mkQ y = q ∧
        Layers.Mass32.layer C y 4 ∧ Layers.Mass32.layer C (y + Layers.Sharp32.ones) 10} =
        Layers.Hit32.transversals C :=
  LeanPool.ShortBinaryCodes.Layers.Hit32.joint_count

public theorem problem_layers_hit32_complete :
    ∀ {C E : Layers.Space 32} (_hc : Layers.Sharp32.Allowed C)
      (_kc : Module.finrank (ZMod 2) C = 10) (_he : Layers.Sharp32.Allowed E)
      (_ke : Module.finrank (ZMod 2) E = 10),
      Layers.Sharp32.Equivalent C E ↔ Layers.Hit32.transversals C = Layers.Hit32.transversals E :=
  LeanPool.ShortBinaryCodes.Layers.Hit32.complete

public theorem problem_layers_hit32_spectrum :
    ∀ (t : ℕ),
      (∃ C : Layers.Space 32, Layers.Sharp32.Allowed C ∧ Module.finrank (ZMod 2) C = 10 ∧
        Layers.Hit32.transversals C = t) ↔
      t = 230 ∨ t = 305 ∨ t = 930 ∨ t = 1085 :=
  LeanPool.ShortBinaryCodes.Layers.Hit32.spectrum

public theorem problem_layers_hit32_zero_criterion :
    ∀ (C : Layers.Space 32) (_hc : Layers.Sharp32.Allowed C) (_kc : Module.finrank (ZMod 2) C = 10),
      Layers.Sharp32.zeros C = 1 ↔ 930 ≤ Layers.Hit32.transversals C :=
  LeanPool.ShortBinaryCodes.Layers.Hit32.zero_criterion

public theorem problem_layers_hyper32_all_hyperplanes :
    ∀ (D : Layers.Space 32) (_hd : Layers.Deep32.far D) (_hk : Module.finrank (ZMod 2) D = 11),
      Nat.card {C : Layers.Space 32 // Layers.Hyper32.Member D C} = 1023 ∧
      Nat.card {C : Layers.Space 32 // Layers.Sharp32.IsComplement D C} = 1024 ∧
      Nat.card {C : Layers.Space 32 // C ≤ D ∧ Module.finrank (ZMod 2) C = 10} = 2047 :=
  LeanPool.ShortBinaryCodes.Layers.Hyper32.all_hyperplanes

public theorem problem_layers_hyper32_cover_bound :
    ∀ (C : Layers.Space 32) (_h : Layers.Deep32.far C) (_k : Module.finrank (ZMod 2) C = 10)
      (y : Layers.Sep32.W),
      ∃ x : C, Layers.wt (x.val + y) ≤ 12 :=
  LeanPool.ShortBinaryCodes.Layers.Hyper32.cover_bound

public theorem problem_layers_hyper32_extendible :
    ∀ (C : Layers.Space 32) (_h : Layers.Deep32.far C) (_k : Module.finrank (ZMod 2) C = 10),
      (∃ y, Layers.Mass32.layer C y 12) ↔ Layers.Hyper32.Liftable C :=
  LeanPool.ShortBinaryCodes.Layers.Hyper32.extendible

public theorem problem_layers_hyper32_no_constant :
    ∀ (C : Layers.Space 32) (_h : Layers.Deep32.far C) (_k : Module.finrank (ZMod 2) C = 10)
      (_one : Layers.Sharp32.ones ∉ C),
      (∃ y, Layers.Mass32.layer C y 12) ↔ Layers.Sharp32.Allowed C :=
  LeanPool.ShortBinaryCodes.Layers.Hyper32.no_constant

public theorem problem_layers_hyper32_one_or_two :
    ∀ (C : Layers.Space 32) (_hc : Layers.Hyper32.Eligible C),
      Layers.Hyper32.parentCount C = 1 ∨ Layers.Hyper32.parentCount C = 2 :=
  LeanPool.ShortBinaryCodes.Layers.Hyper32.one_or_two

public theorem problem_layers_hyper32_five_classes :
    ∃ R : Fin 5 → Layers.Space 32,
      (∀ i, Layers.Hyper32.Eligible (R i) ∧ Layers.Sharp32.ones ∈ R i) ∧
      (∀ i j, Layers.Sharp32.Equivalent (R i) (R j) → i = j) ∧
      ∀ C : Layers.Space 32, Layers.Hyper32.Eligible C → Layers.Sharp32.ones ∈ C →
        ∃! i, Layers.Sharp32.Equivalent C (R i) :=
  LeanPool.ShortBinaryCodes.Layers.Hyper32.five_classes

public theorem problem_layers_hyper32_nine_classes :
    ∃ R : Fin 9 → Layers.Space 32,
      (∀ i, Layers.Hyper32.Eligible (R i) ∧ Layers.Hit32.transversals (R i) =
        Layers.Hyper32.score i) ∧
      (∀ i j, Layers.Sharp32.Equivalent (R i) (R j) → i = j) ∧
      ∀ C : Layers.Space 32, Layers.Hyper32.Eligible C → ∃! i, Layers.Sharp32.Equivalent C (R i) :=
  LeanPool.ShortBinaryCodes.Layers.Hyper32.nine_classes

public theorem problem_layers_hyper32_classification :
    ∀ {C E : Layers.Space 32} (_hc : Layers.Hyper32.Eligible C) (_he : Layers.Hyper32.Eligible E),
      Layers.Sharp32.Equivalent C E ↔ Layers.Hit32.transversals C = Layers.Hit32.transversals E :=
  LeanPool.ShortBinaryCodes.Layers.Hyper32.classification

public theorem problem_layers_hyper32_catalogue :
    ∀ (C : Layers.Space 32) (_hc : Layers.Hyper32.Eligible C),
      ∃! i : Fin 9, Layers.Hit32.transversals C = Layers.Hyper32.score i ∧
        Layers.Sharp32.countAt C 12 = Layers.Hyper32.light i ∧ Layers.Sharp32.countAt C 16 =
          Layers.Hyper32.middle i ∧ Layers.Sharp32.countAt C 20 = Layers.Hyper32.heavy i ∧
        Layers.Group32.order C = Layers.Hyper32.sizes i ∧ Layers.Hyper32.parentCount C =
          Layers.Hyper32.degrees i ∧
        Nat.card {s : Layers.Sep32.W ⧸ C // ∃ y : Layers.Sep32.W, C.mkQ y = s ∧
          Layers.Mass32.layer C y 12} = Layers.Hyper32.degrees i ∧
        Nat.card {y : Layers.Sep32.W // Layers.Mass32.layer C y 12} =
          Layers.Hyper32.degrees i * 1024 :=
  LeanPool.ShortBinaryCodes.Layers.Hyper32.catalogue

public theorem problem_layers_hyper32_labelled :
    Nat.card {C : Layers.Space 32 // Layers.Hyper32.Eligible C} * 4960 = 3567 * Nat.factorial 32 ∧
    Nat.card {C : Layers.Space 32 // Layers.Hyper32.Eligible C ∧ Layers.Hyper32.parentCount C =
      1} * 4960 = 3040 * Nat.factorial 32 ∧
    Nat.card {C : Layers.Space 32 // Layers.Hyper32.Eligible C ∧ Layers.Hyper32.parentCount C =
      2} * 4960 = 527 * Nat.factorial 32 :=
  LeanPool.ShortBinaryCodes.Layers.Hyper32.labelled

public theorem problem_layers_hyper32_boundary :
    ∃ C E : Layers.Space 32, Layers.Hyper32.commonProfile C ∧ Layers.Hyper32.commonProfile E ∧
      (∀ t : ℕ, Layers.Sharp32.countAt C t = Layers.Sharp32.countAt E t) ∧
      Layers.Hit32.transversals C = 160 ∧ Layers.Hit32.transversals E = 272 ∧
        Layers.Hyper32.Liftable C ∧ ¬ Layers.Hyper32.Liftable E :=
  LeanPool.ShortBinaryCodes.Layers.Hyper32.boundary

public theorem problem_layers_peer32_degrees :
    ∀ (D : Layers.Space 32) (_hd : Layers.Deep32.far D) (_hk : Module.finrank (ZMod 2) D = 11),
      Nat.card {E : Layers.Space 32 // Layers.Peer32.Adj D E ∧ Layers.Sharp32.Equivalent D E} =
        496 ∧
      Nat.card {E : Layers.Space 32 // Layers.Peer32.Adj D E ∧ ¬ Layers.Sharp32.Equivalent D E} =
        31 ∧
      Nat.card {E : Layers.Space 32 // Layers.Peer32.Adj D E} = 527 :=
  LeanPool.ShortBinaryCodes.Layers.Peer32.degrees

-- Unmarked equivalence for codes with a missed coordinate and the last layers at length 31.

public theorem problem_missed_classification :
    ∃ r, Missed.Pattern r :=
  LeanPool.ShortBinaryCodes.Missed.classification

public theorem problem_missed_gap_iff :
    ∀ (C : Missed.Code 32) (_d : Missed.far C) (_k : Missed.ten C) (i : Fin 32),
      Missed.gap C i ↔ ∀ w ∈ C, w i = 0 ↔ Missed.wt w % 2 = 0 :=
  LeanPool.ShortBinaryCodes.Missed.gap_iff

public theorem problem_missed_positions :
    open scoped Classical in
    ∀ (C : Missed.Code 32) (_h : Missed.Family C),
      Nat.card {i : Fin 32 // Missed.gap C i} = if Missed.Repeated C then 2 else 1 :=
  LeanPool.ShortBinaryCodes.Missed.positions

public theorem problem_missed_triple_test :
    ∀ (C : Missed.Code 32) (_h : Missed.Family C) (i : Fin 32) (_g : Missed.gap C i),
      Missed.Triple C ↔ ∃! p, Missed.PairAt C i p :=
  LeanPool.ShortBinaryCodes.Missed.triple_test

public theorem problem_missed_mass :
    Nat.card {C : Missed.Code 32 // Missed.Family C} * 155 = 2017 * Nat.factorial 32 :=
  LeanPool.ShortBinaryCodes.Missed.mass

public theorem problem_missed_mass_by_type :
    Nat.card {C : Missed.Code 32 // Missed.Family C ∧ Missed.ZeroCol C} * 155 =
      2 * Nat.factorial 32 ∧
    Nat.card {C : Missed.Code 32 // Missed.Family C ∧ Missed.Repeated C} * 155 =
      31 * Nat.factorial 32 ∧
    Nat.card {C : Missed.Code 32 // Missed.Family C ∧ Missed.Projective C} * 155 =
      1984 * Nat.factorial 32 :=
  LeanPool.ShortBinaryCodes.Missed.mass_by_type

public theorem problem_missed_mass_by_triple :
    Nat.card {C : Missed.Code 32 // Missed.Family C ∧ Missed.Triple C} * 155 =
      930 * Nat.factorial 32 ∧
    Nat.card {C : Missed.Code 32 // Missed.Family C ∧ Missed.Projective C ∧
      ¬Missed.Triple C} * 155 =
      1054 * Nat.factorial 32 :=
  LeanPool.ShortBinaryCodes.Missed.mass_by_triple

public theorem problem_missed_weights :
    ∀ (C : Missed.Code 32) (_h : Missed.Family C) (w : Missed.W 32) (_hw : w ∈ C),
      Missed.wt w = 0 ∨ Missed.wt w = 12 ∨ Missed.wt w = 13 ∨ Missed.wt w = 16 ∨ Missed.wt w = 17 ∨
      Missed.wt w = 20 ∨ Missed.wt w = 21 :=
  LeanPool.ShortBinaryCodes.Missed.weights

public theorem problem_missed_enumerator :
    ∀ (C : Missed.Code 32) (_h : Missed.Family C),
      (Missed.ZeroCol C ∧ Missed.Counts C 310 0 527 0 186 0) ∨
      (Missed.Repeated C ∧ Missed.Counts C 190 120 255 272 66 120) ∨
      (Missed.Projective C ∧ Missed.Triple C ∧ Missed.Counts C 158 152 255 272 98 88) ∨
      (Missed.Projective C ∧ ¬Missed.Triple C ∧ Missed.Counts C 150 160 271 256 90 96) :=
  LeanPool.ShortBinaryCodes.Missed.enumerator

public theorem problem_missed_radius :
    ∀ (C : Missed.Code 32) (_h : Missed.Family C),
      (∀ y : Missed.W 32, ∃ x : C, Missed.wt (x.val + y) ≤ Missed.R C) ∧
        Missed.Exact C Missed.one (Missed.R C) :=
  LeanPool.ShortBinaryCodes.Missed.radius

public theorem problem_missed_farthest :
    ∀ (C : Missed.Code 32) (_h : Missed.Family C) (y : Missed.W 32),
      Missed.AtLeast C y (Missed.R C) ↔ y + Missed.one ∈ C ∨
        (¬Missed.ZeroCol C ∧ ∃ i, Missed.gap C i ∧ y + Missed.one + Missed.unit i ∈ C) :=
  LeanPool.ShortBinaryCodes.Missed.farthest

public theorem problem_missed_farthest_count :
    ∀ (C : Missed.Code 32) (_h : Missed.Family C),
      Nat.card {y : Missed.W 32 // Missed.AtLeast C y (Missed.R C)} = Missed.N C * 1024 :=
  LeanPool.ShortBinaryCodes.Missed.farthest_count

public theorem problem_missed_last_pair :
    ∀ (D : Missed.Code 31) (_d : Missed.far D) (_k : Missed.ten D) (y : Missed.W 31),
      Missed.AtLeast D y 10 ↔ ∃ x : D, Missed.wt (x.val + Missed.anti y) ≤ 1 :=
  LeanPool.ShortBinaryCodes.Missed.last_pair

public theorem problem_missed_penultimate :
    ∀ (D : Missed.Code 31) (_d : Missed.far D) (_k : Missed.ten D) (y : Missed.W 31),
      Missed.Exact D y 10 ↔ ∃ x : D, Missed.wt (x.val + Missed.anti y) = 1 :=
  LeanPool.ShortBinaryCodes.Missed.penultimate

public theorem problem_missed_layer_count :
    ∀ (D : Missed.Code 31) (_d : Missed.far D) (_k : Missed.ten D),
      Nat.card {y : Missed.W 31 // Missed.Exact D y 10} = 31 * 1024 :=
  LeanPool.ShortBinaryCodes.Missed.layer_count

-- Intersection graph of the labelled optimal length-32 codes.

public theorem problem_geometry_inhabited_graph :
    ∃ D E : Geometry.Code, Geometry.Across D E :=
  LeanPool.ShortBinaryCodes.Geometry.inhabited_graph

public theorem problem_geometry_swap_criterion :
    ∀ (D E : Geometry.Code) (_d : Geometry.Optimal D),
      Geometry.Within D E ↔
        ∃ i j : Fin 32, i ≠ j ∧ Geometry.Carries D E (Equiv.swap i j) :=
  LeanPool.ShortBinaryCodes.Geometry.swap_criterion

public theorem problem_geometry_within_components :
    ∀ (D E : Geometry.Code) (_d : Geometry.Optimal D),
      Relation.ReflTransGen Geometry.Within D E ↔ Geometry.Equivalent D E :=
  LeanPool.ShortBinaryCodes.Geometry.within_components

public theorem problem_geometry_connected :
    ∀ (D E : Geometry.Code) (_d : Geometry.Optimal D) (_e : Geometry.Optimal E),
      Relation.ReflTransGen Geometry.Adj D E :=
  LeanPool.ShortBinaryCodes.Geometry.connected

public theorem problem_geometry_bipartite :
    ∃ f : Geometry.Code → Bool, ∀ D E, Geometry.Adj D E → f D ≠ f E :=
  LeanPool.ShortBinaryCodes.Geometry.bipartite

public theorem problem_geometry_core_chart :
    ∀ (D : Geometry.Code) (_d : Geometry.Optimal D),
      ∃ p : Geometry.Perm, ∀ w : Geometry.W, w ∈ Geometry.Core D ↔
        (fun i => w (p i)) ∈ Geometry.flat :=
  LeanPool.ShortBinaryCodes.Geometry.core_chart

public theorem problem_geometry_core_size :
    ∀ (D : Geometry.Code) (_d : Geometry.Optimal D),
      Nat.card (Geometry.Core D) = 64 :=
  LeanPool.ShortBinaryCodes.Geometry.core_size

public theorem problem_geometry_core_weight :
    ∀ (D : Geometry.Code) (_d : Geometry.Optimal D) (w : Geometry.W) (_h : w ∈ Geometry.Core D)
      (_z : w ≠ 0) (_o : w ≠ Geometry.ones),
      Geometry.wt w = 16 :=
  LeanPool.ShortBinaryCodes.Geometry.core_weight

public theorem problem_geometry_component_core :
    ∀ (D E : Geometry.Code) (_d : Geometry.Optimal D) (_e : Geometry.Optimal E),
      Geometry.Part D E ↔ Geometry.Core D = Geometry.Core E :=
  LeanPool.ShortBinaryCodes.Geometry.component_core

public theorem problem_geometry_core_within :
    ∀ (D E : Geometry.Code) (_h : Geometry.Within D E),
      Nat.card (Geometry.Core D ∩ Geometry.Core E : Set Geometry.W) = 32 :=
  LeanPool.ShortBinaryCodes.Geometry.core_within

public theorem problem_geometry_part_count :
    ∀ (D : Geometry.Code) (_d : Geometry.Optimal D),
      Nat.card {E : Geometry.Code // Geometry.Part D E} = 129024 :=
  LeanPool.ShortBinaryCodes.Geometry.part_count

public theorem problem_geometry_arcs :
    ∀ (D E U V : Geometry.Code) (_a : Geometry.Across D E) (_b : Geometry.Across U V),
      ∃ f : Equiv.Perm Geometry.Code, f D = U ∧ f E = V ∧ Geometry.Symmetry f :=
  LeanPool.ShortBinaryCodes.Geometry.arcs

public theorem problem_geometry_diameter_bound :
    ∀ (D E : Geometry.Code) (_d : Geometry.Optimal D) (_g : Geometry.Part D E),
      ∃ n ≤ 7, Geometry.Walk n D E :=
  LeanPool.ShortBinaryCodes.Geometry.diameter_bound

public theorem problem_geometry_opposite_vertex :
    ∀ (D : Geometry.Code) (_d : Geometry.Optimal D),
      ∃! E, Geometry.Shell 7 D E :=
  LeanPool.ShortBinaryCodes.Geometry.opposite_vertex

public theorem problem_geometry_opposite_iff :
    ∀ (D E : Geometry.Code) (_d : Geometry.Optimal D) (_e : Geometry.Optimal E),
      Geometry.Shell 7 D E ↔ E ≠ D ∧ Geometry.groupOf D = Geometry.groupOf E :=
  LeanPool.ShortBinaryCodes.Geometry.opposite_iff

public theorem problem_geometry_opposite_across :
    ∀ (D E : Geometry.Code) (_d : Geometry.Optimal D) (_h : Geometry.Shell 7 D E),
      Geometry.Optimal E ∧ ¬ Geometry.Equivalent D E :=
  LeanPool.ShortBinaryCodes.Geometry.opposite_across

public theorem problem_geometry_meet_far :
    ∀ (D E : Geometry.Code) (_d : Geometry.Optimal D) (_h : Geometry.Shell 7 D E),
      ((D ⊓ E : Geometry.Code) : Set Geometry.W) = Geometry.Core D :=
  LeanPool.ShortBinaryCodes.Geometry.meet_far

public theorem problem_geometry_reverse_edge :
    ∀ (D E U V : Geometry.Code) (_a : Geometry.Across D E) (_u : Geometry.Shell 7 D U)
      (_v : Geometry.Shell 7 E V),
      Module.finrank (ZMod 2) (U ⊓ V : Geometry.Code) = 7 ∧ Geometry.Shell 5 U V :=
  LeanPool.ShortBinaryCodes.Geometry.reverse_edge

public theorem problem_geometry_symmetry_count :
    ∀ (D : Geometry.Code) (_d : Geometry.Optimal D),
      Nat.card {f : Equiv.Perm Geometry.Code // Geometry.Supported D f} = 19998720 :=
  LeanPool.ShortBinaryCodes.Geometry.symmetry_count

public theorem problem_geometry_coordinate_iff :
    ∀ (D : Geometry.Code) (_d : Geometry.Optimal D) (f : Equiv.Perm Geometry.Code)
      (_s : Geometry.Symmetry f),
      Geometry.Equivalent D (f D) ↔ ∃ p : Geometry.Perm, ∀ C, Geometry.Part D C →
        Geometry.Carries C (f C) p :=
  LeanPool.ShortBinaryCodes.Geometry.coordinate_iff

public theorem problem_geometry_distance_profile :
    ∀ (D : Geometry.Code) (_d : Geometry.Optimal D),
      Geometry.level 0 D = 1 ∧ Geometry.level 1 D = 31 ∧ Geometry.level 2 D = 620 ∧
        Geometry.level 3 D = 8215 ∧
        Geometry.level 4 D = 46221 ∧ Geometry.level 5 D = 56265 ∧ Geometry.level 6 D = 17670 ∧
          Geometry.level 7 D = 1 :=
  LeanPool.ShortBinaryCodes.Geometry.distance_profile

public theorem problem_geometry_second_split :
    ∀ (D : Geometry.Code) (_d : Geometry.Optimal D),
      Nat.card {E : Geometry.Code // Geometry.Shell 2 D E ∧ Geometry.overlap D E = 1} = 310 ∧
      Nat.card {E : Geometry.Code // Geometry.Shell 2 D E ∧ Geometry.overlap D E = 2} = 310 ∧
      ∀ E, Geometry.Shell 2 D E → Geometry.overlap D E = 1 ∨ Geometry.overlap D E = 2 :=
  LeanPool.ShortBinaryCodes.Geometry.second_split

public theorem problem_geometry_unequal_intersections :
    ∀ (D : Geometry.Code) (_d : Geometry.Optimal D),
      ¬ ∃ m : ℕ, ∀ E, Geometry.Shell 2 D E → Geometry.overlap D E = m :=
  LeanPool.ShortBinaryCodes.Geometry.unequal_intersections

-- Recovering codes from their weight-twelve words on all 32 coordinates.

public theorem problem_recovery_character_test :
    ∀ (n : ℕ) (C : Recovery.Code n) (_h : n % 2 = 0) (k : ℕ),
      Recovery.energy C = ((n : ℤ) - 1) * 2 ^ k ↔
      Module.finrank (ZMod 2) C = k ∧ ∃ i, Recovery.parity C i ∧ Recovery.separated C i :=
  LeanPool.ShortBinaryCodes.Recovery.character_test

public theorem problem_recovery_odd_failure :
    ∃ C D : Recovery.Code 5, (∀ i : Fin 5, ∃ x : C, x.val i ≠ 0) ∧
    (∀ i : Fin 5, ∃ x : D, x.val i ≠ 0) ∧
    Module.finrank (ZMod 2) C = 1 ∧ Module.finrank (ZMod 2) D = 2 ∧
    Recovery.energy C = 32 ∧ Recovery.energy D = 32 :=
  LeanPool.ShortBinaryCodes.Recovery.odd_failure

public theorem problem_recovery_criterion :
    ∀ (C : Recovery.Code 32),
      Recovery.Family C ↔ Recovery.far C ∧ Recovery.energy C = 31744 :=
  LeanPool.ShortBinaryCodes.Recovery.criterion

public theorem problem_recovery_recognition :
    ∀ (C : Recovery.Code 32) (_d : Recovery.far C) (_k : Recovery.ten C),
      ((∃ i, Recovery.gap C i) ↔ Recovery.Collapsed C) ∧ (Recovery.Collapsed C ↔
        Recovery.energy C = 31744) ∧
      (Recovery.energy C = 31744 ↔ Recovery.energy C < 33792) :=
  LeanPool.ShortBinaryCodes.Recovery.recognition

public theorem problem_recovery_strict_cutoff :
    ∃ C : Recovery.Code 32, Recovery.Projective C ∧ Recovery.ten C ∧ Recovery.far C ∧
    (∃ x : C, Recovery.wt x.val = 12) ∧ Recovery.energy C = 33792 ∧ (∀ i, ¬Recovery.gap C i) ∧
      ¬Recovery.Family C :=
  LeanPool.ShortBinaryCodes.Recovery.strict_cutoff

public theorem problem_recovery_strict_distance :
    ∃ D : Recovery.Code 32, Recovery.Projective D ∧ Recovery.ten D ∧ Recovery.energy D = 31744 ∧
    (∀ y : D, y ≠ 0 → 11 ≤ Recovery.wt y.val) ∧ (∃ y : D, Recovery.wt y.val = 11) ∧
      ¬Recovery.Collapsed D ∧ ¬Recovery.Family D :=
  LeanPool.ShortBinaryCodes.Recovery.strict_distance

public theorem problem_recovery_span :
    ∀ (C : Recovery.Code 32) (_h : Recovery.Family C),
      ∀ w : Recovery.W 32, w ∈ Recovery.H C ↔ w ∈ C ∧ Recovery.wt w % 2 = 0 :=
  LeanPool.ShortBinaryCodes.Recovery.span

public theorem problem_recovery_dimension :
    open scoped Classical in
    ∀ (C : Recovery.Code 32) (_h : Recovery.Family C),
      Module.finrank (ZMod 2) (Recovery.H C) = if Recovery.ZeroCol C then 10 else 9 :=
  LeanPool.ShortBinaryCodes.Recovery.dimension

public theorem problem_recovery_classification :
    ∃ r : Fin 19 → Recovery.Code 32, (∀ i, Recovery.Family (r i)) ∧
    (∀ i j, Recovery.Diagram (r i) (r j) → i = j) ∧ ∀ C, Recovery.Family C →
      ∃ i, Recovery.Diagram C (r i) :=
  LeanPool.ShortBinaryCodes.Recovery.classification

public theorem problem_recovery_scalar_test :
    ∀ (C D : Recovery.Code 32) (_h : Recovery.Family C) (_k : Recovery.Family D),
      Recovery.Diagram C D ↔ Recovery.q C = Recovery.q D :=
  LeanPool.ShortBinaryCodes.Recovery.scalar_test

public theorem problem_recovery_spectrum :
    ∀ (C : Recovery.Code 32) (_h : Recovery.Family C),
      ∃ i, Recovery.row i C :=
  LeanPool.ShortBinaryCodes.Recovery.spectrum

public theorem problem_recovery_realization :
    ∀ (i : Fin 19),
      ∃ C, Recovery.row i C :=
  LeanPool.ShortBinaryCodes.Recovery.realization

public theorem problem_recovery_inequivalent :
    ∀ (C : Recovery.Code 32) (_h : Recovery.Family C),
      (∃ D, Recovery.Family D ∧ Recovery.low C = Recovery.low D ∧ ¬Recovery.Equivalent C D) ↔
        Recovery.q C = 10050 :=
  LeanPool.ShortBinaryCodes.Recovery.inequivalent

public theorem problem_recovery_multiplicity :
    open scoped Classical in
    ∀ (C : Recovery.Code 32) (_h : Recovery.Family C),
      Recovery.copies C = if Recovery.Repeated C ∨ Recovery.Triple C ∨ Recovery.q C =
        10050 then 2 else 1 :=
  LeanPool.ShortBinaryCodes.Recovery.multiplicity

public theorem problem_recovery_parent_count :
    ∀ (C : Recovery.Code 32) (_h : Recovery.Family C),
      Recovery.copies C = Recovery.parents C :=
  LeanPool.ShortBinaryCodes.Recovery.parent_count

public theorem problem_recovery_unique_mass :
    Recovery.mass 1 * 155 = 994 * Nat.factorial 32 :=
  LeanPool.ShortBinaryCodes.Recovery.unique_mass

public theorem problem_recovery_ambiguous_mass :
    Recovery.mass 2 * 310 = 1023 * Nat.factorial 32 :=
  LeanPool.ShortBinaryCodes.Recovery.ambiguous_mass

public theorem problem_recovery_span_cover :
    ∀ (C : Recovery.Code 32) (_h : Recovery.Family C) (_z : ¬ Recovery.ZeroCol C),
      (∀ y, ∃ x : Recovery.H C, Recovery.wt (x.val + y) ≤ 13) ∧
        ∃ y, Recovery.Exact (Recovery.H C) y 13 :=
  LeanPool.ShortBinaryCodes.Recovery.span_cover

public theorem problem_recovery_deep_iff :
    ∀ (C : Recovery.Code 32) (_h : Recovery.Family C) (_z : ¬ Recovery.ZeroCol C)
      (y : Recovery.W 32),
      Recovery.Exact (Recovery.H C) y 13 ↔ Recovery.Family (Recovery.extend C y) ∧
      Recovery.low C = Recovery.low (Recovery.extend C y) ∧ y ∉ Recovery.H C :=
  LeanPool.ShortBinaryCodes.Recovery.deep_iff

public theorem problem_recovery_deep_counts :
    ∀ (C : Recovery.Code 32) (_h : Recovery.Family C) (_z : ¬ Recovery.ZeroCol C),
      Nat.card (Recovery.deepest C 13) = Recovery.copies C ∧
      Nat.card {y : Recovery.W 32 // Recovery.Exact (Recovery.H C) y 13} =
        512 * Recovery.copies C :=
  LeanPool.ShortBinaryCodes.Recovery.deep_counts

public theorem problem_recovery_leaders :
    open scoped Classical in
    ∀ (C : Recovery.Code 32) (_h : Recovery.Family C) (_z : ¬ Recovery.ZeroCol C)
      (y : Recovery.W 32) (_l : Recovery.Exact (Recovery.H C) y 13),
      Recovery.Leaders C y = if Recovery.Repeated C then 120 else if Recovery.Triple C then 152
        else 160 :=
  LeanPool.ShortBinaryCodes.Recovery.leaders

public theorem problem_recovery_all_leaders :
    ∀ (C : Recovery.Code 32) (_h : Recovery.Family C) (_z : ¬ Recovery.ZeroCol C),
      Nat.card {y : Recovery.W 32 // Recovery.Exact (Recovery.H C) y 13 ∧ Recovery.wt y = 13} =
        Recovery.copies C * Recovery.countAt C 13 :=
  LeanPool.ShortBinaryCodes.Recovery.all_leaders

public theorem problem_recovery_zero_case :
    ∀ (C : Recovery.Code 32) (_h : Recovery.Family C) (_z : Recovery.ZeroCol C),
      Recovery.H C = C ∧ (∀ y, ∃ x : Recovery.H C, Recovery.wt (x.val + y) ≤ 12) ∧
      Recovery.Exact (Recovery.H C) (fun _ => 1) 12 ∧ Nat.card (Recovery.deepest C 12) = 1 ∧
      Nat.card {y : Recovery.W 32 // Recovery.Exact (Recovery.H C) y 12} = 1024 :=
  LeanPool.ShortBinaryCodes.Recovery.zero_case

-- Exact ranks of the weight-twelve spans in subcodes of a fixed parent.

public theorem problem_ranks_projection :
    ∀ (n : ℕ) (C D : Ranks.Code n) (_h : D ≤ C) (f : Ranks.Form D) (j : ℤ),
      2 * j * Ranks.mult D f + n ≤ Ranks.collisions C +
        j * (j + 1) * 2 ^ (Module.finrank Ranks.F C - Module.finrank Ranks.F D) :=
  LeanPool.ShortBinaryCodes.Ranks.projection

public theorem problem_ranks_light_multiplicity :
    ∀ (n : ℕ) (C D : Ranks.Code n) (_h : D ≤ C) (_l : Ranks.light C D) (b : ℤ) (_hb : 0 ≤ b)
      (_wide : ∀ x : D, x ≠ 0 → (n : ℤ) - 2 * Ranks.wt x.val ≤ b) (f : Ranks.Form C),
      (2 : ℤ) ^ Module.finrank Ranks.F C * (Ranks.mult C f + Ranks.mult C 0) ≤
        2 * ((2 : ℤ) ^ Module.finrank Ranks.F D * b + n - b) :=
  LeanPool.ShortBinaryCodes.Ranks.light_multiplicity

public theorem problem_ranks_two_moments :
    ∀ (n : ℕ) (C D : Ranks.Code n) (_h : D ≤ C) (_l : Ranks.light C D) (a b : ℤ)
      (_wide : ∀ x : C, 2 * (Ranks.wt x.val : ℤ) ≤ n + b)
      (_bound : ∀ x : D, x ≠ 0 → ((n : ℤ) - 2 * Ranks.wt x.val) ^ 2 ≤ a),
      (2 : ℤ) ^ Module.finrank Ranks.F C * (Ranks.collisions C + b * Ranks.mult C 0) ≤
        (2 : ℤ) ^ Module.finrank Ranks.F D * (a + b * Ranks.mult D 0) + n ^ 2 - a :=
  LeanPool.ShortBinaryCodes.Ranks.two_moments

public theorem problem_ranks_quotient :
    ∀ (n : ℕ) (C D : Ranks.Code n) (_h : D ≤ C) (_l : Ranks.light C D) (a b j : ℤ) (_hb : 0 ≤ b)
      (_hj : 0 < j) (_wide : ∀ x : C, 2 * (Ranks.wt x.val : ℤ) ≤ n + b)
      (_bound : ∀ x : D, x ≠ 0 → ((n : ℤ) - 2 * Ranks.wt x.val) ^ 2 ≤ a)
      (_large : b ≤ 2 * j * 2 ^ (Module.finrank Ranks.F C - Module.finrank Ranks.F D)),
      (2 : ℤ) ^ Module.finrank Ranks.F C * (2 * (n + b * Ranks.mult C 0) - b * (j + 1)) ≤
        2 * (2 ^ Module.finrank Ranks.F D * a + n ^ 2 - a) :=
  LeanPool.ShortBinaryCodes.Ranks.quotient

public theorem problem_ranks_generate :
    ∀ (n : ℕ) (C D : Ranks.Code n) (_h : D ≤ C) (r : ℕ)
      (_rank : Module.finrank Ranks.F C ≤ Module.finrank Ranks.F D + r) (_s : Ranks.uniquePairs C)
      (b : ℤ) (_wide : ∀ x : D, 2 * (Ranks.wt x.val : ℤ) ≤ n + b)
      (_strict : (b + 1) ^ 2 < 4 * ((n : ℤ) - 2 * 2 ^ r + b * Ranks.mult D 0)),
      Submodule.span Ranks.F {x : D | 2 * Ranks.wt x.val < n} = ⊤ :=
  LeanPool.ShortBinaryCodes.Ranks.generate

public theorem problem_ranks_drop_two :
    ∀ (C D : Ranks.Code 32) (_h : D ≤ C) (_l : Ranks.light C D) (_w : Ranks.window C)
      (_k : 6 ≤ Module.finrank Ranks.F C)
      (_gap : Module.finrank Ranks.F D + 2 ≤ Module.finrank Ranks.F C),
      Module.finrank Ranks.F C = 6 ∧ Module.finrank Ranks.F D = 4 ∧ Ranks.mult C 0 = 0 :=
  LeanPool.ShortBinaryCodes.Ranks.drop_two

public theorem problem_ranks_interval31 :
    ∀ (C : Ranks.Code 31) (_w : Ranks.window C) (_k : 6 ≤ Module.finrank Ranks.F C),
      Module.finrank Ranks.F C ≤ Module.finrank Ranks.F (Submodule.span Ranks.F {x | x ∈ C ∧
        Ranks.wt x < 16}) + 1 :=
  LeanPool.ShortBinaryCodes.Ranks.interval31

public theorem problem_ranks_gap_at_five :
    ∀ (D : Ranks.Code 32) (_w : Ranks.weights D) (_z : 0 < Ranks.mult D 0)
      (_h : Module.finrank Ranks.F D = 5),
      Module.finrank Ranks.F (Ranks.twelves D) ≠ 1 :=
  LeanPool.ShortBinaryCodes.Ranks.gap_at_five

public theorem problem_ranks_restrict_rank :
    ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V] (S : Set V)
      (D : Submodule K V) (_hs : S ⊆ D) (u v : ℕ) (_hu : u ≤ Module.finrank K (Submodule.span K S))
      (_hv : v + Module.finrank K (Submodule.span K S) ≤ Module.finrank K D),
      ∃ E : Submodule K V, E ≤ D ∧ Module.finrank K E = u + v ∧
        Module.finrank K (Submodule.span K (S ∩ (E : Set V))) = u :=
  LeanPool.ShortBinaryCodes.Ranks.restrict_rank

public theorem problem_ranks_spectrum32 :
    ∀ (C : Ranks.Code 32) (_w : Ranks.weights C) (_h : Module.finrank Ranks.F C = 10) (k r : ℕ),
      Ranks.attained C k r ↔
        k ≤ 10 ∧ r ≤ k ∧ (k = 5 → Ranks.zeros C = 1 → r ≠ 1) ∧
        (k = 6 → 4 + Ranks.zeros C ≤ r) ∧ (k = 7 → 6 + Ranks.zeros C ≤ r) ∧
        (8 ≤ k → r = k) :=
  LeanPool.ShortBinaryCodes.Ranks.spectrum32

public theorem problem_ranks_threshold32 :
    ∀ (C : Ranks.Code 32) (_w : Ranks.weights C) (_h : Module.finrank Ranks.F C = 10),
      (∀ D : Ranks.Code 32, D ≤ C → 8 ≤ Module.finrank Ranks.F D + Ranks.zeros C →
        Ranks.twelves D = D) ∧
        ∃ D : Ranks.Code 32, D ≤ C ∧ Module.finrank Ranks.F D + Ranks.zeros C = 7 ∧
          Ranks.twelves D < D :=
  LeanPool.ShortBinaryCodes.Ranks.threshold32

public theorem problem_ranks_spectrum31 :
    ∀ (C : Ranks.Code 31) (_d : ∀ x : C, x ≠ 0 → 12 ≤ Ranks.wt x.val)
      (_h : Module.finrank Ranks.F C = 10) (k r : ℕ),
      Ranks.attained C k r ↔
        k ≤ 10 ∧ r ≤ k ∧ (k = 5 → r ≠ 1) ∧ (k = 6 → 5 ≤ r) ∧
        (7 ≤ k → r = k) :=
  LeanPool.ShortBinaryCodes.Ranks.spectrum31

public theorem problem_ranks_extremal31 :
    ∀ (D : Ranks.Code 31) (_d : ∀ x : D, x ≠ 0 → 12 ≤ Ranks.wt x.val)
      (_h : Module.finrank Ranks.F D = 10),
      ∃ C : Ranks.Code 31, C ≤ D ∧ Module.finrank Ranks.F C = 6 ∧
        Nat.card {x : C // Ranks.wt x.val = 12} = 21 ∧ Nat.card {x : C // Ranks.wt x.val = 16} =
          25 ∧
        Nat.card {x : C // Ranks.wt x.val = 20} = 17 ∧
        Module.finrank Ranks.F (Ranks.twelves C) = 5 ∧ Ranks.twelves C < C :=
  LeanPool.ShortBinaryCodes.Ranks.extremal31

public theorem problem_edge32_collision :
    ∃ C E : Space 32, Edge32.Example C ∧ Edge32.Example E ∧
      (∀ t : ℕ, Sharp32.countAt C t = Sharp32.countAt E t) ∧
      Hit32.transversals C = 10085 ∧ Hit32.transversals E = 10085 ∧
      ¬ Sharp32.Equivalent C E :=
  LeanPool.ShortBinaryCodes.General.Edge32.collision

public theorem problem_dimension_obstruction :
    ∀ {n : ℕ} (C : Space n) (b : ℤ)
      (_hw : ∀ x : C, x ≠ 0 →
        (n : ℤ) - 2 * (wt x.val : ℤ) = 0 ∨ ((n : ℤ) - 2 * (wt x.val : ℤ)) ^ 2 = 2 * b),
      (2 : ℤ) ^ Module.finrank (ZMod 2) C * (2 * (n : ℤ) ^ 2 - (b + 1) ^ 2) ≤
        (n : ℤ) ^ 4 - 2 * b * (n : ℤ) ^ 2 :=
  LeanPool.ShortBinaryCodes.General.dimension_obstruction

public theorem problem_cubic_divisibility :
    ∀ {n : ℕ} (C : Space n) (b : ℤ) (_even : Even (n : ℤ))
      (_hw : ∀ x : C, x ≠ 0 →
        (n : ℤ) - 2 * (wt x.val : ℤ) = 0 ∨ ((n : ℤ) - 2 * (wt x.val : ℤ)) ^ 2 = 2 * b),
      (2 : ℤ) * 2 ^ Module.finrank (ZMod 2) C ∣ (n : ℤ) ^ 3 - 2 * b * n :=
  LeanPool.ShortBinaryCodes.General.cubic_divisibility

public theorem problem_length32 :
    ∀ (C : Space 32) (_hw : ∀ x : C, x ≠ 0 →
      wt x.val = 12 ∨ wt x.val = 16 ∨ wt x.val = 20),
      Module.finrank (ZMod 2) C ≤ 10 :=
  LeanPool.ShortBinaryCodes.General.length32

public theorem problem_length40 :
    ∀ (C : Space 40) (_hw : ∀ x : C, x ≠ 0 →
      wt x.val = 16 ∨ wt x.val = 20 ∨ wt x.val = 24),
      Module.finrank (ZMod 2) C ≤ 10 :=
  LeanPool.ShortBinaryCodes.General.length40

public theorem problem_length96 :
    ∀ (C : Space 96) (_hw : ∀ x : C, x ≠ 0 →
      wt x.val = 40 ∨ wt x.val = 48 ∨ wt x.val = 56),
      Module.finrank (ZMod 2) C ≤ 12 :=
  LeanPool.ShortBinaryCodes.General.length96

public theorem problem_ruledOut :
    ∀ (n k t : ℕ)
      (_par : (n, k, t) ∈ ([(120, 12, 24), (160, 13, 16), (168, 13, 24), (192, 12, 24),
        (192, 14, 16), (216, 13, 24), (24, 12, 8), (32, 11, 8), (64, 14, 16), (72, 12, 24),
        (96, 13, 16)] : List (ℕ × ℕ × ℕ)))
      (C : Space n) (_dim : k ≤ Module.finrank (ZMod 2) C)
      (_hw : ∀ x : C, x ≠ 0 →
        wt x.val = (n - t) / 2 ∨ wt x.val = n / 2 ∨ wt x.val = (n + t) / 2),
      False :=
  LeanPool.ShortBinaryCodes.General.ruledOut

public theorem problem_maximum :
    ∀ (u t n : ℕ) (_hu : 3 ≤ u) (_ht : t = 2 ^ u) (_hn : n = t * (t - 1)),
      IsGreatest {k | ∃ C : Space n,
        Module.finrank (ZMod 2) C = k ∧ Pairs.profile t n C} (3 * u) :=
  LeanPool.ShortBinaryCodes.General.Pairs.maximum

public theorem problem_spectrum :
    ∀ (u t n : ℕ) (_hu : 3 ≤ u) (_ht : t = 2 ^ u) (_hn : n = t * (t - 1)) (k : ℕ),
      (∃ C : Space n, Module.finrank (ZMod 2) C = k ∧ Pairs.profile t n C ∧
        Pairs.distinct C ∧ Pairs.allThree t n C) ↔
      2 * u < k ∧ k ≤ 3 * u :=
  LeanPool.ShortBinaryCodes.General.Pairs.spectrum
