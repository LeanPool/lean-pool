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
public import LeanPool.ShortBinaryCodes.ExactRange
public import LeanPool.ShortBinaryCodes.Vacuity
meta import LeanPoolLinters.Challenge

/-!
The length-32 three-weight problem and the optimal codes of lengths 31 and 32.
All coordinates are retained. Equivalence is by coordinate permutation.
The last eight statements concern central weights. The family maximum allows
missing weights, while the projective spectrum requires all three weights.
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

open LeanPool.ShortBinaryCodes.General.Pairs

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
      IsGreatest {k | ∃ C : Space n, Module.finrank (ZMod 2) C = k ∧ profile t n C} (3 * u) :=
  LeanPool.ShortBinaryCodes.General.Pairs.maximum

public theorem problem_spectrum :
    ∀ (u t n : ℕ) (_hu : 3 ≤ u) (_ht : t = 2 ^ u) (_hn : n = t * (t - 1)) (k : ℕ),
      (∃ C : Space n, Module.finrank (ZMod 2) C = k ∧ profile t n C ∧
        distinct C ∧ allThree t n C) ↔ 2 * u < k ∧ k ≤ 3 * u :=
  LeanPool.ShortBinaryCodes.General.Pairs.spectrum
