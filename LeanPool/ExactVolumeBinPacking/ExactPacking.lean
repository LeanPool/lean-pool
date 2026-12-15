/-
Copyright (c) 2026 Kuber Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kuber Mehta
-/
module

-- Modified for Lean Pool.

public import LeanPool.ExactVolumeBinPacking.PackingStatement
public import LeanPool.ExactVolumeBinPacking.PackingSource
public import LeanPool.ExactVolumeBinPacking.VolumePad
public import LeanPool.ExactVolumeBinPacking.ScoreBridge
public import LeanPool.ExactVolumeBinPacking.FractionalLift
public import LeanPool.ExactVolumeBinPacking.ReadMatching

/-!
# Exact Packing
-/

@[expose] public section

namespace ExactPacking

open Finset OAI.BinPackingGap

/-- The maximum number of disjoint nonpositive triples can fall arbitrarily far
below m, even with a fractional perfect matching of exact zero-sum triples. -/
theorem unbounded_deficit (d : ℕ) :
    ∃ X : Assignment, (∑ x, X.a x) = 0 ∧ X.Fractional ∧
      ∀ P, X.Matching P → P.card + d < X.m := by
  classical
  obtain ⟨I,B,lengths,item,_,hsize,hgap,hfit,htwo⟩ := PackingSource.exists_indexed (14*d)
  let w : TripleLift.Witness (VolumePad.Job I.Item B) (9*B) := {
    length := VolumePad.padLengths lengths
    item := VolumePad.flatItem item
    size := VolumePad.padSize I.size item
    full := VolumePad.flat_full I.size item
    twice := VolumePad.flat_twice item htwo }
  let X : Assignment := {
    V := w.Target
    finite := inferInstance
    decEq := inferInstance
    m := Fintype.card w.Vertex
    a := fun x => (w.score 10 x : ℝ)
    card_eq := w.card_target }
  have hp : ∀ i, 0 ≤ w.size i :=
    VolumePad.sizes_nonneg I.size item (fun i => (I.size_pos i).le) hfit
  obtain ⟨hz,hfr⟩ := w.fractional 10
  refine ⟨X,hz,hfr,?_⟩
  intro P hP
  obtain ⟨hcard,hdis,hnon⟩ := hP
  by_contra! hnear
  obtain ⟨G,gd,gs,gn,gb⟩ := w.clean_matching hp d P hcard hdis hnon hnear
  obtain ⟨place,hplace⟩ := ReadMatching.pack_of_triples w 10 hp (w.item_le_one hp) G gd gs gn
  let t := 2 * (Fintype.card w.Vertex - G.card)
  obtain ⟨oldPlace,holdPlace⟩ :=
    VolumePad.stripPositive I.size item (fun i => (hsize i).1) hfit t place hplace
  have hpack : HasPacking I (B+t) := by
    refine ⟨⟨oldPlace,fun b => ?_⟩⟩
    simpa only [sum_filter] using holdPlace b
  have hopt := opt_le_of_hasPacking hpack
  dsimp only [t] at hopt
  omega

/-- This is the negation of the published real-valued, labelled Conjecture 9.1. -/
theorem refute_conjecture_9_1 : ¬ YuanTengSun91 := by
  intro H
  obtain ⟨X,hz,hf,hno⟩ := unbounded_deficit 2
  have hEmpty : X.Matching ∅ := by
    simp [Assignment.Matching, Set.PairwiseDisjoint, Set.Pairwise]
  have hpos := hno ∅ hEmpty
  simp only [Finset.card_empty, zero_add] at hpos
  obtain ⟨P,hM,hP⟩ := H X (by omega) hz hf
  have := hno P hM
  omega

end ExactPacking
