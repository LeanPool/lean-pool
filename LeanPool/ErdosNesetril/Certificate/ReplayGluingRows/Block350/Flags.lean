/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayWitnessApplications
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedFlags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingConnected
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices

/-! Check the graph, flag and relabeling data used in gluing certificate rows for block 350. -/

@[expose] public section

namespace EN.Certificate.ReplayGluingRows.Block350


/-- Consecutive flag keys, part 0. -/
def blockChunk0 : Array FlagKey := #[
  ⟨0, 1023, 31, 0⟩,
  ⟨0, 1023, 31, 1⟩,
  ⟨0, 1023, 31, 2⟩,
  ⟨0, 1023, 31, 3⟩,
  ⟨0, 1023, 31, 4⟩,
  ⟨0, 1023, 31, 5⟩,
  ⟨0, 1023, 31, 6⟩,
  ⟨0, 1023, 31, 7⟩,
  ⟨0, 1023, 31, 8⟩,
  ⟨0, 1023, 31, 9⟩,
  ⟨1, 5887, 31, 0⟩,
  ⟨1, 5887, 63, 0⟩,
  ⟨1, 5887, 31, 1⟩,
  ⟨1, 5887, 63, 1⟩,
  ⟨1, 5887, 31, 2⟩,
  ⟨1, 5887, 63, 2⟩,
  ⟨1, 5887, 31, 3⟩,
  ⟨1, 5887, 63, 3⟩,
  ⟨1, 5887, 63, 4⟩,
  ⟨1, 5887, 31, 5⟩,
  ⟨1, 5887, 63, 5⟩,
  ⟨1, 5887, 31, 6⟩,
  ⟨1, 5887, 63, 6⟩,
  ⟨1, 5887, 31, 7⟩,
  ⟨1, 5887, 63, 7⟩,
  ⟨1, 5887, 31, 9⟩,
  ⟨1, 5887, 63, 9⟩,
  ⟨1, 5887, 31, 10⟩,
  ⟨1, 5887, 63, 10⟩,
  ⟨1, 5887, 31, 12⟩,
  ⟨1, 5887, 63, 12⟩,
  ⟨1, 6127, 31, 0⟩,
  ⟨1, 6127, 63, 0⟩,
  ⟨1, 6127, 31, 1⟩,
  ⟨1, 6127, 63, 1⟩,
  ⟨1, 6127, 31, 2⟩,
  ⟨1, 6127, 63, 2⟩,
  ⟨1, 6127, 31, 3⟩,
  ⟨1, 6127, 63, 3⟩,
  ⟨1, 6127, 31, 5⟩,
  ⟨1, 6127, 63, 5⟩,
  ⟨1, 6127, 31, 6⟩,
  ⟨1, 6127, 63, 6⟩,
  ⟨1, 6127, 31, 7⟩,
  ⟨1, 6127, 63, 7⟩,
  ⟨1, 6127, 63, 8⟩,
  ⟨1, 6127, 31, 9⟩,
  ⟨1, 6127, 63, 9⟩,
  ⟨1, 6127, 31, 10⟩,
  ⟨1, 6127, 63, 10⟩,
  ⟨1, 6127, 31, 12⟩,
  ⟨1, 6127, 63, 12⟩,
  ⟨1, 6143, 63, 0⟩,
  ⟨1, 6143, 63, 1⟩,
  ⟨1, 6143, 63, 2⟩,
  ⟨1, 6143, 63, 3⟩,
  ⟨1, 6143, 63, 4⟩,
  ⟨1, 6143, 63, 5⟩,
  ⟨1, 6143, 63, 6⟩,
  ⟨1, 6143, 63, 7⟩,
  ⟨1, 6143, 63, 8⟩,
  ⟨1, 6143, 63, 9⟩,
  ⟨1, 6143, 63, 10⟩,
  ⟨1, 6143, 63, 12⟩,
  ⟨1, 7919, 31, 0⟩,
  ⟨1, 7919, 63, 0⟩,
  ⟨1, 7919, 31, 1⟩,
  ⟨1, 7919, 63, 1⟩,
  ⟨1, 7919, 31, 2⟩,
  ⟨1, 7919, 63, 2⟩,
  ⟨1, 7919, 31, 3⟩,
  ⟨1, 7919, 63, 3⟩,
  ⟨1, 7919, 31, 5⟩,
  ⟨1, 7919, 63, 5⟩,
  ⟨1, 7919, 31, 6⟩,
  ⟨1, 7919, 63, 6⟩,
  ⟨1, 7919, 31, 7⟩,
  ⟨1, 7919, 63, 7⟩,
  ⟨1, 7919, 31, 9⟩,
  ⟨1, 7919, 63, 9⟩,
  ⟨1, 7919, 31, 10⟩,
  ⟨1, 7919, 63, 10⟩,
  ⟨1, 7919, 63, 11⟩,
  ⟨1, 7919, 31, 12⟩,
  ⟨1, 7919, 63, 12⟩,
  ⟨1, 7935, 63, 0⟩,
  ⟨1, 7935, 63, 1⟩,
  ⟨1, 7935, 63, 2⟩,
  ⟨1, 7935, 63, 3⟩,
  ⟨1, 7935, 63, 4⟩,
  ⟨1, 7935, 63, 5⟩,
  ⟨1, 7935, 63, 6⟩,
  ⟨1, 7935, 63, 7⟩,
  ⟨1, 7935, 63, 9⟩,
  ⟨1, 7935, 63, 10⟩,
  ⟨1, 7935, 63, 11⟩,
  ⟨1, 7935, 63, 12⟩,
  ⟨1, 8175, 63, 0⟩,
  ⟨1, 8175, 63, 1⟩,
  ⟨1, 8175, 63, 2⟩,
  ⟨1, 8175, 63, 3⟩,
  ⟨1, 8175, 63, 5⟩,
  ⟨1, 8175, 63, 6⟩,
  ⟨1, 8175, 63, 7⟩,
  ⟨1, 8175, 63, 8⟩,
  ⟨1, 8175, 63, 9⟩,
  ⟨1, 8175, 63, 10⟩,
  ⟨1, 8175, 63, 11⟩,
  ⟨1, 8175, 63, 12⟩,
  ⟨1, 8191, 63, 0⟩,
  ⟨1, 8191, 63, 1⟩,
  ⟨1, 8191, 63, 2⟩,
  ⟨1, 8191, 63, 3⟩,
  ⟨1, 8191, 63, 4⟩,
  ⟨1, 8191, 63, 5⟩,
  ⟨1, 8191, 63, 6⟩,
  ⟨1, 8191, 63, 7⟩,
  ⟨1, 8191, 63, 8⟩,
  ⟨1, 8191, 63, 9⟩,
  ⟨1, 8191, 63, 10⟩,
  ⟨1, 8191, 63, 11⟩,
  ⟨1, 8191, 63, 12⟩,
  ⟨1, 14063, 31, 0⟩,
  ⟨1, 14063, 63, 0⟩,
  ⟨1, 14063, 31, 1⟩,
  ⟨1, 14063, 63, 1⟩,
  ⟨1, 14063, 31, 2⟩,
  ⟨1, 14063, 63, 2⟩,
  ⟨1, 14063, 31, 3⟩,
  ⟨1, 14063, 63, 3⟩,
  ⟨1, 14063, 31, 5⟩,
  ⟨1, 14063, 63, 5⟩,
  ⟨1, 14063, 31, 6⟩,
  ⟨1, 14063, 63, 6⟩,
  ⟨1, 14063, 31, 7⟩,
  ⟨1, 14063, 63, 7⟩,
  ⟨1, 14063, 31, 9⟩,
  ⟨1, 14063, 63, 9⟩,
  ⟨1, 14063, 31, 10⟩,
  ⟨1, 14063, 63, 10⟩,
  ⟨1, 14063, 31, 12⟩,
  ⟨1, 14063, 63, 12⟩,
  ⟨1, 14063, 63, 13⟩,
  ⟨1, 14079, 63, 0⟩,
  ⟨1, 14079, 63, 1⟩,
  ⟨1, 14079, 63, 2⟩,
  ⟨1, 14079, 63, 3⟩,
  ⟨1, 14079, 63, 4⟩,
  ⟨1, 14079, 63, 5⟩,
  ⟨1, 14079, 63, 6⟩,
  ⟨1, 14079, 63, 7⟩,
  ⟨1, 14079, 63, 9⟩,
  ⟨1, 14079, 63, 10⟩,
  ⟨1, 14079, 63, 12⟩,
  ⟨1, 14079, 63, 13⟩,
  ⟨1, 14319, 63, 0⟩,
  ⟨1, 14319, 63, 1⟩,
  ⟨1, 14319, 63, 2⟩,
  ⟨1, 14319, 63, 3⟩,
  ⟨1, 14319, 63, 5⟩,
  ⟨1, 14319, 63, 6⟩,
  ⟨1, 14319, 63, 7⟩,
  ⟨1, 14319, 63, 8⟩,
  ⟨1, 14319, 63, 9⟩,
  ⟨1, 14319, 63, 10⟩,
  ⟨1, 14319, 63, 12⟩,
  ⟨1, 14319, 63, 13⟩,
  ⟨1, 14335, 63, 0⟩,
  ⟨1, 14335, 63, 1⟩,
  ⟨1, 14335, 63, 2⟩,
  ⟨1, 14335, 63, 3⟩,
  ⟨1, 14335, 63, 4⟩,
  ⟨1, 14335, 63, 5⟩,
  ⟨1, 14335, 63, 6⟩,
  ⟨1, 14335, 63, 7⟩,
  ⟨1, 14335, 63, 8⟩,
  ⟨1, 14335, 63, 9⟩,
  ⟨1, 14335, 63, 10⟩,
  ⟨1, 14335, 63, 12⟩,
  ⟨1, 14335, 63, 13⟩,
  ⟨1, 16111, 63, 0⟩,
  ⟨1, 16111, 63, 1⟩,
  ⟨1, 16111, 63, 2⟩,
  ⟨1, 16111, 63, 3⟩,
  ⟨1, 16111, 63, 5⟩,
  ⟨1, 16111, 63, 6⟩,
  ⟨1, 16111, 63, 7⟩,
  ⟨1, 16111, 63, 9⟩,
  ⟨1, 16111, 63, 10⟩,
  ⟨1, 16111, 63, 11⟩,
  ⟨1, 16111, 63, 12⟩
]

/-- Consecutive flag keys, part 1. -/
def blockChunk1 : Array FlagKey := #[
  ⟨1, 16111, 63, 13⟩,
  ⟨1, 16127, 63, 0⟩,
  ⟨1, 16127, 63, 1⟩,
  ⟨1, 16127, 63, 2⟩,
  ⟨1, 16127, 63, 3⟩,
  ⟨1, 16127, 63, 4⟩,
  ⟨1, 16127, 63, 5⟩,
  ⟨1, 16127, 63, 6⟩,
  ⟨1, 16127, 63, 7⟩,
  ⟨1, 16127, 63, 9⟩,
  ⟨1, 16127, 63, 10⟩,
  ⟨1, 16127, 63, 11⟩,
  ⟨1, 16127, 63, 12⟩,
  ⟨1, 16127, 63, 13⟩,
  ⟨1, 16367, 63, 0⟩,
  ⟨1, 16367, 63, 1⟩,
  ⟨1, 16367, 63, 2⟩,
  ⟨1, 16367, 63, 3⟩,
  ⟨1, 16367, 63, 5⟩,
  ⟨1, 16367, 63, 6⟩,
  ⟨1, 16367, 63, 7⟩,
  ⟨1, 16367, 63, 8⟩,
  ⟨1, 16367, 63, 9⟩,
  ⟨1, 16367, 63, 10⟩,
  ⟨1, 16367, 63, 11⟩,
  ⟨1, 16367, 63, 12⟩,
  ⟨1, 16367, 63, 13⟩,
  ⟨1, 16383, 63, 0⟩,
  ⟨1, 16383, 63, 1⟩,
  ⟨1, 16383, 63, 2⟩,
  ⟨1, 16383, 63, 3⟩,
  ⟨1, 16383, 63, 4⟩,
  ⟨1, 16383, 63, 5⟩,
  ⟨1, 16383, 63, 6⟩,
  ⟨1, 16383, 63, 7⟩,
  ⟨1, 16383, 63, 8⟩,
  ⟨1, 16383, 63, 9⟩,
  ⟨1, 16383, 63, 10⟩,
  ⟨1, 16383, 63, 11⟩,
  ⟨1, 16383, 63, 12⟩,
  ⟨1, 16383, 63, 13⟩,
  ⟨1, 22255, 31, 0⟩,
  ⟨1, 22255, 63, 0⟩,
  ⟨1, 22255, 31, 1⟩,
  ⟨1, 22255, 63, 1⟩,
  ⟨1, 22255, 31, 2⟩,
  ⟨1, 22255, 63, 2⟩,
  ⟨1, 22255, 31, 3⟩,
  ⟨1, 22255, 63, 3⟩,
  ⟨1, 22255, 31, 5⟩,
  ⟨1, 22255, 63, 5⟩,
  ⟨1, 22255, 31, 6⟩,
  ⟨1, 22255, 63, 6⟩,
  ⟨1, 22255, 31, 7⟩,
  ⟨1, 22255, 63, 7⟩,
  ⟨1, 22255, 31, 9⟩,
  ⟨1, 22255, 63, 9⟩,
  ⟨1, 22255, 31, 10⟩,
  ⟨1, 22255, 63, 10⟩,
  ⟨1, 22255, 31, 12⟩,
  ⟨1, 22255, 63, 12⟩,
  ⟨1, 22255, 63, 14⟩,
  ⟨1, 22271, 63, 0⟩,
  ⟨1, 22271, 63, 1⟩,
  ⟨1, 22271, 63, 2⟩,
  ⟨1, 22271, 63, 3⟩,
  ⟨1, 22271, 63, 4⟩,
  ⟨1, 22271, 63, 5⟩,
  ⟨1, 22271, 63, 6⟩,
  ⟨1, 22271, 63, 7⟩,
  ⟨1, 22271, 63, 9⟩,
  ⟨1, 22271, 63, 10⟩,
  ⟨1, 22271, 63, 12⟩,
  ⟨1, 22271, 63, 14⟩,
  ⟨1, 22511, 63, 0⟩,
  ⟨1, 22511, 63, 1⟩,
  ⟨1, 22511, 63, 2⟩,
  ⟨1, 22511, 63, 3⟩,
  ⟨1, 22511, 63, 5⟩,
  ⟨1, 22511, 63, 6⟩,
  ⟨1, 22511, 63, 7⟩,
  ⟨1, 22511, 63, 8⟩,
  ⟨1, 22511, 63, 9⟩,
  ⟨1, 22511, 63, 10⟩,
  ⟨1, 22511, 63, 12⟩,
  ⟨1, 22511, 63, 14⟩,
  ⟨1, 22527, 63, 0⟩,
  ⟨1, 22527, 63, 1⟩,
  ⟨1, 22527, 63, 2⟩,
  ⟨1, 22527, 63, 3⟩,
  ⟨1, 22527, 63, 4⟩,
  ⟨1, 22527, 63, 5⟩,
  ⟨1, 22527, 63, 6⟩,
  ⟨1, 22527, 63, 7⟩,
  ⟨1, 22527, 63, 8⟩,
  ⟨1, 22527, 63, 9⟩,
  ⟨1, 22527, 63, 10⟩,
  ⟨1, 22527, 63, 12⟩,
  ⟨1, 22527, 63, 14⟩,
  ⟨1, 24303, 63, 0⟩,
  ⟨1, 24303, 63, 1⟩,
  ⟨1, 24303, 63, 2⟩,
  ⟨1, 24303, 63, 3⟩,
  ⟨1, 24303, 63, 5⟩,
  ⟨1, 24303, 63, 6⟩,
  ⟨1, 24303, 63, 7⟩,
  ⟨1, 24303, 63, 9⟩,
  ⟨1, 24303, 63, 10⟩,
  ⟨1, 24303, 63, 11⟩,
  ⟨1, 24303, 63, 12⟩,
  ⟨1, 24303, 63, 14⟩,
  ⟨1, 24319, 63, 0⟩,
  ⟨1, 24319, 63, 1⟩,
  ⟨1, 24319, 63, 2⟩,
  ⟨1, 24319, 63, 3⟩,
  ⟨1, 24319, 63, 4⟩,
  ⟨1, 24319, 63, 5⟩,
  ⟨1, 24319, 63, 6⟩,
  ⟨1, 24319, 63, 7⟩,
  ⟨1, 24319, 63, 9⟩,
  ⟨1, 24319, 63, 10⟩,
  ⟨1, 24319, 63, 11⟩,
  ⟨1, 24319, 63, 12⟩,
  ⟨1, 24319, 63, 14⟩,
  ⟨1, 24559, 63, 0⟩,
  ⟨1, 24559, 63, 1⟩,
  ⟨1, 24559, 63, 2⟩,
  ⟨1, 24559, 63, 3⟩,
  ⟨1, 24559, 63, 5⟩,
  ⟨1, 24559, 63, 6⟩,
  ⟨1, 24559, 63, 7⟩,
  ⟨1, 24559, 63, 8⟩,
  ⟨1, 24559, 63, 9⟩,
  ⟨1, 24559, 63, 10⟩,
  ⟨1, 24559, 63, 11⟩,
  ⟨1, 24559, 63, 12⟩,
  ⟨1, 24559, 63, 14⟩,
  ⟨1, 24575, 63, 0⟩,
  ⟨1, 24575, 63, 1⟩,
  ⟨1, 24575, 63, 2⟩,
  ⟨1, 24575, 63, 3⟩,
  ⟨1, 24575, 63, 4⟩,
  ⟨1, 24575, 63, 5⟩,
  ⟨1, 24575, 63, 6⟩,
  ⟨1, 24575, 63, 7⟩,
  ⟨1, 24575, 63, 8⟩,
  ⟨1, 24575, 63, 9⟩,
  ⟨1, 24575, 63, 10⟩,
  ⟨1, 24575, 63, 11⟩,
  ⟨1, 24575, 63, 12⟩,
  ⟨1, 24575, 63, 14⟩,
  ⟨1, 30447, 63, 0⟩,
  ⟨1, 30447, 63, 1⟩,
  ⟨1, 30447, 63, 2⟩,
  ⟨1, 30447, 63, 3⟩,
  ⟨1, 30447, 63, 5⟩,
  ⟨1, 30447, 63, 6⟩,
  ⟨1, 30447, 63, 7⟩,
  ⟨1, 30447, 63, 9⟩,
  ⟨1, 30447, 63, 10⟩,
  ⟨1, 30447, 63, 12⟩,
  ⟨1, 30447, 63, 13⟩,
  ⟨1, 30447, 63, 14⟩,
  ⟨1, 30463, 63, 0⟩,
  ⟨1, 30463, 63, 1⟩,
  ⟨1, 30463, 63, 2⟩,
  ⟨1, 30463, 63, 3⟩,
  ⟨1, 30463, 63, 4⟩,
  ⟨1, 30463, 63, 5⟩,
  ⟨1, 30463, 63, 6⟩,
  ⟨1, 30463, 63, 7⟩,
  ⟨1, 30463, 63, 9⟩,
  ⟨1, 30463, 63, 10⟩,
  ⟨1, 30463, 63, 12⟩,
  ⟨1, 30463, 63, 13⟩,
  ⟨1, 30463, 63, 14⟩,
  ⟨1, 30703, 63, 0⟩,
  ⟨1, 30703, 63, 1⟩,
  ⟨1, 30703, 63, 2⟩,
  ⟨1, 30703, 63, 3⟩,
  ⟨1, 30703, 63, 5⟩,
  ⟨1, 30703, 63, 6⟩,
  ⟨1, 30703, 63, 7⟩,
  ⟨1, 30703, 63, 8⟩,
  ⟨1, 30703, 63, 9⟩,
  ⟨1, 30703, 63, 10⟩,
  ⟨1, 30703, 63, 12⟩,
  ⟨1, 30703, 63, 13⟩,
  ⟨1, 30703, 63, 14⟩,
  ⟨1, 30719, 63, 0⟩,
  ⟨1, 30719, 63, 1⟩
]

/-- Consecutive flag keys, part 2. -/
def blockChunk2 : Array FlagKey := #[
  ⟨1, 30719, 63, 2⟩,
  ⟨1, 30719, 63, 3⟩,
  ⟨1, 30719, 63, 4⟩,
  ⟨1, 30719, 63, 5⟩,
  ⟨1, 30719, 63, 6⟩,
  ⟨1, 30719, 63, 7⟩,
  ⟨1, 30719, 63, 8⟩,
  ⟨1, 30719, 63, 9⟩,
  ⟨1, 30719, 63, 10⟩,
  ⟨1, 30719, 63, 12⟩,
  ⟨1, 30719, 63, 13⟩,
  ⟨1, 30719, 63, 14⟩,
  ⟨1, 32495, 63, 0⟩,
  ⟨1, 32495, 63, 1⟩,
  ⟨1, 32495, 63, 2⟩,
  ⟨1, 32495, 63, 3⟩,
  ⟨1, 32495, 63, 5⟩,
  ⟨1, 32495, 63, 6⟩,
  ⟨1, 32495, 63, 7⟩,
  ⟨1, 32495, 63, 9⟩,
  ⟨1, 32495, 63, 10⟩,
  ⟨1, 32495, 63, 11⟩,
  ⟨1, 32495, 63, 12⟩,
  ⟨1, 32495, 63, 13⟩,
  ⟨1, 32495, 63, 14⟩,
  ⟨1, 32511, 63, 0⟩,
  ⟨1, 32511, 63, 1⟩,
  ⟨1, 32511, 63, 2⟩,
  ⟨1, 32511, 63, 3⟩,
  ⟨1, 32511, 63, 4⟩,
  ⟨1, 32511, 63, 5⟩,
  ⟨1, 32511, 63, 6⟩,
  ⟨1, 32511, 63, 7⟩,
  ⟨1, 32511, 63, 9⟩,
  ⟨1, 32511, 63, 10⟩,
  ⟨1, 32511, 63, 11⟩,
  ⟨1, 32511, 63, 12⟩,
  ⟨1, 32511, 63, 13⟩,
  ⟨1, 32511, 63, 14⟩,
  ⟨1, 32751, 63, 0⟩,
  ⟨1, 32751, 63, 1⟩,
  ⟨1, 32751, 63, 2⟩,
  ⟨1, 32751, 63, 3⟩,
  ⟨1, 32751, 63, 5⟩,
  ⟨1, 32751, 63, 6⟩,
  ⟨1, 32751, 63, 7⟩,
  ⟨1, 32751, 63, 8⟩,
  ⟨1, 32751, 63, 9⟩,
  ⟨1, 32751, 63, 10⟩,
  ⟨1, 32751, 63, 11⟩,
  ⟨1, 32751, 63, 12⟩,
  ⟨1, 32751, 63, 13⟩,
  ⟨1, 32751, 63, 14⟩,
  ⟨1, 32767, 63, 0⟩,
  ⟨1, 32767, 63, 1⟩,
  ⟨1, 32767, 63, 2⟩,
  ⟨1, 32767, 63, 3⟩,
  ⟨1, 32767, 63, 4⟩,
  ⟨1, 32767, 63, 5⟩,
  ⟨1, 32767, 63, 6⟩,
  ⟨1, 32767, 63, 7⟩,
  ⟨1, 32767, 63, 8⟩,
  ⟨1, 32767, 63, 9⟩,
  ⟨1, 32767, 63, 10⟩,
  ⟨1, 32767, 63, 11⟩,
  ⟨1, 32767, 63, 12⟩,
  ⟨1, 32767, 63, 13⟩,
  ⟨1, 32767, 63, 14⟩
]

/-- The root size and ordered flag specifications of this certificate block. -/
def block : CertificateBlock :=
  ⟨5, blockChunk0 ++ blockChunk1 ++ blockChunk2, #[]⟩

/-- The zero flag used by total indexing into this block's flag array. -/
local instance : Inhabited FlagKey := ⟨⟨0, 0, 0, 0⟩⟩

/-- The rooted type shared by the flags in this block. -/
def root : TypeKey := replayFlagType block.rootSize block.flags[0]!

theorem flagsSize : block.flags.size = 450 := by
  decide +kernel

/-- Read a flag by an index into the checked size of this certificate block. -/
def flagAt (i : Fin 450) : FlagKey := block.flags[i.val]'(flagsSize.symm ▸ i.isLt)

/-- Convert a natural index to a position in the ordered flag list. -/
def blockIndex (i : ℕ) : Fin block.flags.size :=
  letI : NeZero block.flags.size := ⟨by decide +kernel⟩
  Fin.ofNat _ i

theorem blockIndex_eq (i : Fin block.flags.size) : blockIndex i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)


private theorem flagPresentPart0 : ∀ i : Fin (indexSliceWidth 450 (0 : Fin ((450 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (0 : Fin ((450 + 15) / 16)) i))).isSome := by
  decide +kernel

private theorem flagPresentPart1 : ∀ i : Fin (indexSliceWidth 450 (1 : Fin ((450 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (1 : Fin ((450 + 15) / 16)) i))).isSome := by
  decide +kernel

private theorem flagPresentPart2 : ∀ i : Fin (indexSliceWidth 450 (2 : Fin ((450 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (2 : Fin ((450 + 15) / 16)) i))).isSome := by
  decide +kernel

private theorem flagPresentPart3 : ∀ i : Fin (indexSliceWidth 450 (3 : Fin ((450 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (3 : Fin ((450 + 15) / 16)) i))).isSome := by
  decide +kernel

private theorem flagPresentPart4 : ∀ i : Fin (indexSliceWidth 450 (4 : Fin ((450 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (4 : Fin ((450 + 15) / 16)) i))).isSome := by
  decide +kernel

private theorem flagPresentPart5 : ∀ i : Fin (indexSliceWidth 450 (5 : Fin ((450 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (5 : Fin ((450 + 15) / 16)) i))).isSome := by
  decide +kernel

private theorem flagPresentPart6 : ∀ i : Fin (indexSliceWidth 450 (6 : Fin ((450 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (6 : Fin ((450 + 15) / 16)) i))).isSome := by
  decide +kernel

private theorem flagPresentPart7 : ∀ i : Fin (indexSliceWidth 450 (7 : Fin ((450 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (7 : Fin ((450 + 15) / 16)) i))).isSome := by
  decide +kernel

private theorem flagPresentPart8 : ∀ i : Fin (indexSliceWidth 450 (8 : Fin ((450 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (8 : Fin ((450 + 15) / 16)) i))).isSome := by
  decide +kernel

private theorem flagPresentPart9 : ∀ i : Fin (indexSliceWidth 450 (9 : Fin ((450 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (9 : Fin ((450 + 15) / 16)) i))).isSome := by
  decide +kernel

private theorem flagPresentPart10 : ∀ i : Fin (indexSliceWidth 450 (10 : Fin ((450 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (10 : Fin ((450 + 15) / 16)) i))).isSome := by
  decide +kernel

private theorem flagPresentPart11 : ∀ i : Fin (indexSliceWidth 450 (11 : Fin ((450 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (11 : Fin ((450 + 15) / 16)) i))).isSome := by
  decide +kernel

private theorem flagPresentPart12 : ∀ i : Fin (indexSliceWidth 450 (12 : Fin ((450 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (12 : Fin ((450 + 15) / 16)) i))).isSome := by
  decide +kernel

private theorem flagPresentPart13 : ∀ i : Fin (indexSliceWidth 450 (13 : Fin ((450 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (13 : Fin ((450 + 15) / 16)) i))).isSome := by
  decide +kernel

private theorem flagPresentPart14 : ∀ i : Fin (indexSliceWidth 450 (14 : Fin ((450 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (14 : Fin ((450 + 15) / 16)) i))).isSome := by
  decide +kernel

private theorem flagPresentPart15 : ∀ i : Fin (indexSliceWidth 450 (15 : Fin ((450 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (15 : Fin ((450 + 15) / 16)) i))).isSome := by
  decide +kernel

private theorem flagPresentPart16 : ∀ i : Fin (indexSliceWidth 450 (16 : Fin ((450 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (16 : Fin ((450 + 15) / 16)) i))).isSome := by
  decide +kernel

private theorem flagPresentPart17 : ∀ i : Fin (indexSliceWidth 450 (17 : Fin ((450 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (17 : Fin ((450 + 15) / 16)) i))).isSome := by
  decide +kernel

private theorem flagPresentPart18 : ∀ i : Fin (indexSliceWidth 450 (18 : Fin ((450 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (18 : Fin ((450 + 15) / 16)) i))).isSome := by
  decide +kernel

private theorem flagPresentPart19 : ∀ i : Fin (indexSliceWidth 450 (19 : Fin ((450 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (19 : Fin ((450 + 15) / 16)) i))).isSome := by
  decide +kernel

private theorem flagPresentPart20 : ∀ i : Fin (indexSliceWidth 450 (20 : Fin ((450 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (20 : Fin ((450 + 15) / 16)) i))).isSome := by
  decide +kernel

private theorem flagPresentPart21 : ∀ i : Fin (indexSliceWidth 450 (21 : Fin ((450 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (21 : Fin ((450 + 15) / 16)) i))).isSome := by
  decide +kernel

private theorem flagPresentPart22 : ∀ i : Fin (indexSliceWidth 450 (22 : Fin ((450 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (22 : Fin ((450 + 15) / 16)) i))).isSome := by
  decide +kernel

private theorem flagPresentPart23 : ∀ i : Fin (indexSliceWidth 450 (23 : Fin ((450 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (23 : Fin ((450 + 15) / 16)) i))).isSome := by
  decide +kernel

private theorem flagPresentPart24 : ∀ i : Fin (indexSliceWidth 450 (24 : Fin ((450 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (24 : Fin ((450 + 15) / 16)) i))).isSome := by
  decide +kernel

private theorem flagPresentPart25 : ∀ i : Fin (indexSliceWidth 450 (25 : Fin ((450 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (25 : Fin ((450 + 15) / 16)) i))).isSome := by
  decide +kernel

private theorem flagPresentPart26 : ∀ i : Fin (indexSliceWidth 450 (26 : Fin ((450 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (26 : Fin ((450 + 15) / 16)) i))).isSome := by
  decide +kernel

private theorem flagPresentPart27 : ∀ i : Fin (indexSliceWidth 450 (27 : Fin ((450 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (27 : Fin ((450 + 15) / 16)) i))).isSome := by
  decide +kernel

private theorem flagPresentPart28 : ∀ i : Fin (indexSliceWidth 450 (28 : Fin ((450 + 15) / 16))),
    (decodeFlag root (flagAt (indexFromSlice (28 : Fin ((450 + 15) / 16)) i))).isSome := by
  decide +kernel

theorem flagsPresent : ∀ i : Fin block.flags.size, (decodeFlag root block.flags[i.val]).isSome := by
  have checked : ∀ i : Fin 450, (decodeFlag root (flagAt i)).isSome := by
    apply forallFin_of_slices
    intro part
    fin_cases part
    · exact flagPresentPart0
    · exact flagPresentPart1
    · exact flagPresentPart2
    · exact flagPresentPart3
    · exact flagPresentPart4
    · exact flagPresentPart5
    · exact flagPresentPart6
    · exact flagPresentPart7
    · exact flagPresentPart8
    · exact flagPresentPart9
    · exact flagPresentPart10
    · exact flagPresentPart11
    · exact flagPresentPart12
    · exact flagPresentPart13
    · exact flagPresentPart14
    · exact flagPresentPart15
    · exact flagPresentPart16
    · exact flagPresentPart17
    · exact flagPresentPart18
    · exact flagPresentPart19
    · exact flagPresentPart20
    · exact flagPresentPart21
    · exact flagPresentPart22
    · exact flagPresentPart23
    · exact flagPresentPart24
    · exact flagPresentPart25
    · exact flagPresentPart26
    · exact flagPresentPart27
    · exact flagPresentPart28
  intro i
  simpa only [flagAt, Fin.val_cast] using checked (i.cast flagsSize)

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩

theorem rootTree : (statusForest root.graph root.status).IsTree := by
  decide +kernel

end EN.Certificate.ReplayGluingRows.Block350
