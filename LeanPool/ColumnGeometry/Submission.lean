/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.ColumnGeometry.ExactSolution
public import LeanPool.ColumnGeometry.PlaneSolution
public import LeanPool.ColumnGeometry.LineSharp
public import LeanPool.ColumnGeometry.FlagSolution
public import LeanPool.ColumnGeometry.TranslatedTriples
public import LeanPool.ColumnGeometry.PairLabelBounds
meta import LeanPoolLinters.Challenge

/-!
# Column multiplicities, affine spans, optimal flags and translated triples

The length-48 extrema allow repeated columns. The length-43 exclusion assumes
projectivity. The flag problem fixes all eight rows and their all-one extension.
The two translated counts use every additive target, including zero.
Pair sums count positions i < j. The bounds concern a nonzero target and the
four targets in a two-dimensional subspace of the dual.
-/

challenge_pair

open LeanPool.ColumnGeometry Finset

public theorem problem_collision_extrema :
    open scoped Classical in
    (∀ (C : Code) [Fintype C] (_d : Module.finrank (ZMod 2) C = 8)
      (_w : ∀ x : C, x ≠ 0 → weight x.val = 20 ∨ weight x.val = 24 ∨ weight x.val = 28),
      (∑ i : Fin 48, ∑ j : Fin 48, if i < j ∧ (∀ x : C, x.val i = x.val j)
        then (1 : ℤ) else 0) ≤ 4 ∧ 67 ≤ (univ.filter fun x : C => weight x.val = 24).card) ∧
    ∃ C : Code, Module.finrank (ZMod 2) C = 8 ∧ FullSupport C ∧
      (∀ x : C, x ≠ 0 → weight x.val = 20 ∨ weight x.val = 24 ∨ weight x.val = 28) ∧
      (∑ i : Fin 48, ∑ j : Fin 48, if i < j ∧ (∀ x : C, x.val i = x.val j)
        then (1 : ℤ) else 0) = 4 ∧
      ∀ [Fintype C], (univ.filter fun x : C => weight x.val = 24).card = 67 :=
  LeanPool.ColumnGeometry.collisionExtrema

public theorem problem_plane_maximum :
    IsGreatest {k : ℕ | ∃ C : Code, Module.finrank (ZMod 2) C = 8 ∧ AllowedWeights C ∧
      ∃ (a b d : Position) (S : Finset Position), S.card = k ∧
        ∀ x : C, x.val b = x.val a → x.val d = x.val a →
          ∀ j ∈ S, x.val j = x.val a} 6 :=
  LeanPool.ColumnGeometry.planeMaximum

public theorem problem_no_projective_43 :
    ∀ (C : Submodule (ZMod 2) (Fin 43 → ZMod 2))
      (_dim : Module.finrank (ZMod 2) C = 7)
      (_nz : ∀ i : Fin 43, ∃ x : C, x.val i ≠ 0)
      (_sep : ∀ i j : Fin 43, i ≠ j → ∃ x : C, x.val i ≠ x.val j)
      (_w : ∀ x : C, x ≠ 0 →
        let k := (univ.filter (fun i => x.val i ≠ 0)).card; k = 20 ∨ k = 24 ∨ k = 28), False :=
  LeanPool.ColumnGeometry.noProjective43

public theorem problem_line_maximum :
    IsGreatest {k : ℕ | ∃ C : Code, Module.finrank (ZMod 2) C = 8 ∧ AllowedWeights C ∧
      ∃ (a b : Position) (S : Finset Position), S.card = k ∧
        ∀ x : C, x.val b = x.val a →
          ∀ j ∈ S, x.val j = x.val a} 4 :=
  LeanPool.ColumnGeometry.lineMaximum

open Flag48 Module

public theorem problem_two_flags :
    finrank (ZMod 2) C = 8 ∧ FullSupport C ∧ AllowedWeights C ∧
    finrank (ZMod 2) D = 9 ∧
    ∃ F G : ℕ → Code, Optimal C 8 false F ∧ Optimal D 9 true G ∧
      ∀ r ≤ 6, F r = G r :=
  Flag48.two_flags

open Triple48

public theorem problem_translated_triples :
    open scoped Classical in
    ∀ (C : Code) (u : C →+ ZMod 2)
      (_d : Module.finrank (ZMod 2) C = 8) (_hw : AllowedWeights C),
      let m := ∑ i, if label C i = u then (1 : ℤ) else 0
      let p := ∑ i, ∑ j, if i < j ∧ label C i + label C j = 0 then (1 : ℤ) else 0
      let hit := fun i j k => if label C i + label C j + label C k = u then (1 : ℤ) else 0
      (∑ i, ∑ j, ∑ k, hit i j k) = 420 + 64 * m ∧
      6 * (∑ i, ∑ j, ∑ k, if i < j ∧ j < k ∧ label C i ≠ u ∧ label C j ≠ u ∧ label C k ≠ u
        then hit i j k else 0) = 420 - 80 * m - 6 * m * p + 2 * m ^ 3 :=
  Triple48.totals

public theorem problem_one_label :
    ∀ (C : Code) (a : C →+ ZMod 2) (_d : Module.finrank (ZMod 2) C = 8)
      (_hw : AllowedWeights C) (_ha : a ≠ 0),
      PairEnergy.count C 0 - 8 ≤ PairEnergy.count C a ∧
        PairEnergy.count C a + PairEnergy.count C 0 ≤ 16 :=
  LeanPool.ColumnGeometry.PairEnergy.oneLabel

public theorem problem_four_labels :
    ∀ (C : Code) (a b : C →+ ZMod 2) (_d : Module.finrank (ZMod 2) C = 8)
      (_hw : AllowedWeights C) (_ha : a ≠ 0) (_hb : b ≠ 0) (_hne : a ≠ b),
      PairEnergy.count C 0 + PairEnergy.count C a + PairEnergy.count C b +
        PairEnergy.count C (a + b) ≤ 25 :=
  LeanPool.ColumnGeometry.PairEnergy.fourLabels
