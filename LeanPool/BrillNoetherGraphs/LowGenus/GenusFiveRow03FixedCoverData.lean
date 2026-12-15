/-
Copyright (c) 2026 Nathan Pflueger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nathan Pflueger
-/
module


public import LeanPool.BrillNoetherGraphs.LowGenus.GenusFiveRow03TreeParts
public import LeanPool.BrillNoetherGraphs.LowGenus.GenusFiveClosedCover
public import LeanPool.BrillNoetherGraphs.LowGenus.GenusFiveCoreAtlas
public import LeanPool.BrillNoetherGraphs.LowGenus.GenusFiveRow03CoverReceipts

meta import LeanPool.BrillNoetherGraphs.Utilities.Foundations.OriginalBinders -- shake: keep

/-! # Passive certificate data for the independent row-03 cover replay

Definitions retain their original names and bodies. The original cover module re-exports
this data and assembles the separately checked replay batches. -/

@[expose] public section

namespace AtanasovRanganathan.GenusFiveRow03FixedCover

open Utilities

open Certificate ExplicitPotential
open Certificate.ExplicitPotential
open Certificate.AffineCover
open GenusFiveCoreAtlas GenusFiveClosedCover Configurations

/-- Decode an integer coefficient list as a twelve-variable affine form: the first entry is the
constant and missing entries are zero. -/
def aff (data : List ℤ) : ExplicitPotential.AffineForm 12 where
  fixedValue := data.getD 0 0
  coefficient := fun coordinate => data.getD (coordinate.val + 1) 0

/-- The fixed degree-four row-03 divisor, with one chip at each of vertices zero, one, four, and
five. -/
def rowDivisor : Fin 8 → ℤ := fun vertex =>
  ([1, 1, 0, 0, 1, 1, 0, 0] : List ℤ).getD vertex.val 0

/-- The zero endpoint slopes and zero core potential used for an out-of-range witness-table
lookup. -/
def defaultWitness : AnchorWitness 12 8 12 := original_binders%
  { alpha := fun _ => 0, beta := fun _ => 0, potential := fun _ => 0 }

/-- Endpoint-slope witness 0 for the row-03 closed cover: `alpha` is zero. `beta` is zero. The
affine potential is zero. -/
def witness0 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ).getD edge.val 0,
    beta := fun edge => ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [], [], [], [], [],
      []] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 1 for the row-03 closed cover: `alpha` is 1 at slots 5, 6, 8, and
zero elsewhere. `beta` is -1 at slots 5, 6, 7, 8, and zero elsewhere. The nonzero affine
potentials occur at vertices 4, 5, 6, 7. -/
def witness1 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0] : List ℤ).getD edge.val 0,
    beta := fun edge => ([0, 0, 0, 0, 0, -1, -1, -1, -1, 0, 0, 0] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [], [], [0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0,
      1, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1]] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 2 for the row-03 closed cover: `alpha` is 1 at slots 6, 7, 8, and
zero elsewhere. `beta` is -1 at slots 5, 6, 7, 8, and zero elsewhere. The nonzero affine
potentials occur at vertices 4, 5, 6, 7. -/
def witness2 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0] : List ℤ).getD edge.val 0,
    beta := fun edge => ([0, 0, 0, 0, 0, -1, -1, -1, -1, 0, 0, 0] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0,
      0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0,
      1]] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 3 for the row-03 closed cover: `alpha` is 1 at slots 6, and zero
elsewhere. `beta` is -1 at slots 6, 8, and zero elsewhere. The nonzero affine potentials occur
at vertices 4, 5. -/
def witness3 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] : List ℤ).getD edge.val 0,
    beta := fun edge => ([0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [], [], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0,
      0, 1], [], []] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 4 for the row-03 closed cover: `alpha` is 1 at slots 8, and zero
elsewhere. `beta` is -1 at slots 6, 8, and zero elsewhere. The nonzero affine potentials occur
at vertices 4, 5. -/
def witness4 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0] : List ℤ).getD edge.val 0,
    beta := fun edge => ([0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0,
      0, 0, 0, 0, 0, 1], [], []] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 5 for the row-03 closed cover: `alpha` is -1 at slots 0; 1 at slots
5, 8, 11, and zero elsewhere. `beta` is -1 at slots 1, 5, 6, 8, 11, and zero elsewhere. The
nonzero affine potentials occur at vertices 2, 4, 5, 6. -/
def witness5 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([-1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1] : List ℤ).getD edge.val 0,
    beta := fun edge => ([0, -1, 0, 0, 0, -1, -1, 0, -1, 0, 0, -1] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1], [], [0, 0,
      0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      -1], []] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 6 for the row-03 closed cover: `alpha` is -1 at slots 2; 1 at slots
7, 8, and zero elsewhere. `beta` is -1 at slots 3, 6, 7, 8, and zero elsewhere. The nonzero
affine potentials occur at vertices 3, 4, 5. -/
def witness6 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([0, 0, -1, 0, 0, 0, 0, 1, 1, 0, 0, 0] : List ℤ).getD edge.val 0,
    beta := fun edge => ([0, 0, 0, -1, 0, 0, -1, -1, -1, 0, 0, 0] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [], [0, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0,
      0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [], []] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 7 for the row-03 closed cover: `alpha` is -1 at slots 0; 1 at slots
8, 11, and zero elsewhere. `beta` is -1 at slots 1, 6, 8, 11, and zero elsewhere. The nonzero
affine potentials occur at vertices 2, 4, 5, 6. -/
def witness7 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([-1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] : List ℤ).getD edge.val 0,
    beta := fun edge => ([0, -1, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1], [], [0, 0,
      0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      -1], []] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 8 for the row-03 closed cover: `alpha` is -1 at slots 2; 1 at slots
3, 8, and zero elsewhere. `beta` is -1 at slots 3, 6, 7, 8, and zero elsewhere. The nonzero
affine potentials occur at vertices 3, 4, 5. -/
def witness8 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([0, 0, -1, 1, 0, 0, 0, 0, 1, 0, 0, 0] : List ℤ).getD edge.val 0,
    beta := fun edge => ([0, 0, 0, -1, 0, 0, -1, -1, -1, 0, 0, 0] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [], [0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [], []] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 9 for the row-03 closed cover: `alpha` is -1 at slots 0; 1 at slots
1, 8, 11, and zero elsewhere. `beta` is -1 at slots 1, 5, 6, 8, 11, and zero elsewhere. The
nonzero affine potentials occur at vertices 2, 4, 5, 6. -/
def witness9 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([-1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] : List ℤ).getD edge.val 0,
    beta := fun edge => ([0, -1, 0, 0, 0, -1, -1, 0, -1, 0, 0, -1] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [0, 0, -1], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0,
      0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
      []] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 10 for the row-03 closed cover: `alpha` is -1 at slots 0; 1 at slots
1, 8, and zero elsewhere. `beta` is -1 at slots 1, 6, 8, 11, and zero elsewhere. The nonzero
affine potentials occur at vertices 2, 4, 5, 6. -/
def witness10 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([-1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0] : List ℤ).getD edge.val 0,
    beta := fun edge => ([0, -1, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [0, 0, -1], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0,
      0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, -1], []] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 11 for the row-03 closed cover: `alpha` is -1 at slots 0, 5; 1 at
slots 1, 8, 11, and zero elsewhere. `beta` is -1 at slots 1, 6, 8, 11, and zero elsewhere. The
nonzero affine potentials occur at vertices 2, 4, 5, 6. -/
def witness11 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([-1, 1, 0, 0, 0, -1, 0, 0, 1, 0, 0, 1] : List ℤ).getD edge.val 0,
    beta := fun edge => ([0, -1, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [0, 0, -1], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0,
      0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
      []] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 12 for the row-03 closed cover: `alpha` is -1 at slots 0, 5; 1 at
slots 1, 8, and zero elsewhere. `beta` is -1 at slots 1, 6, 8, 11; 1 at slots 5, and zero
elsewhere. The nonzero affine potentials occur at vertices 2, 4, 5, 6. -/
def witness12 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([-1, 1, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0] : List ℤ).getD edge.val 0,
    beta := fun edge => ([0, -1, 0, 0, 0, 1, -1, 0, -1, 0, 0, -1] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [0, 0, -1], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0,
      0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, -1, 0, 0, 0, -1],
      []] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 13 for the row-03 closed cover: `alpha` is -1 at slots 2; 1 at slots
8, and zero elsewhere. `beta` is -1 at slots 3, 6, 7, 8; 1 at slots 2, and zero elsewhere. The
nonzero affine potentials occur at vertices 3, 4, 5. -/
def witness13 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0] : List ℤ).getD edge.val 0,
    beta := fun edge => ([0, 0, 1, -1, 0, 0, -1, -1, -1, 0, 0, 0] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [], [0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [], []] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 14 for the row-03 closed cover: `alpha` is -1 at slots 0; 1 at slots
1, 6, 8, and zero elsewhere. `beta` is -1 at slots 1, 6, 8, 11, and zero elsewhere. The nonzero
affine potentials occur at vertices 2, 4, 5, 6. -/
def witness14 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([-1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0] : List ℤ).getD edge.val 0,
    beta := fun edge => ([0, -1, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [0, 0, -1], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0,
      0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, -1], []] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 15 for the row-03 closed cover: `alpha` is -1 at slots 0; 1 at slots
8, 11, and zero elsewhere. `beta` is -1 at slots 1, 5, 6, 8, 11; 1 at slots 0, and zero
elsewhere. The nonzero affine potentials occur at vertices 2, 4, 5, 6. -/
def witness15 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([-1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] : List ℤ).getD edge.val 0,
    beta := fun edge => ([1, -1, 0, 0, 0, -1, -1, 0, -1, 0, 0, -1] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [0, -1], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0,
      0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
      []] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 16 for the row-03 closed cover: `alpha` is -1 at slots 0; 1 at slots
1, 8, 11, and zero elsewhere. `beta` is -1 at slots 1, 6, 8, 11, and zero elsewhere. The nonzero
affine potentials occur at vertices 2, 4, 5, 6. -/
def witness16 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([-1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] : List ℤ).getD edge.val 0,
    beta := fun edge => ([0, -1, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [0, 0, -1], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0,
      0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
      []] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 17 for the row-03 closed cover: `alpha` is -1 at slots 0; 1 at slots
8, and zero elsewhere. `beta` is -1 at slots 1, 6, 8, 11; 1 at slots 0, and zero elsewhere. The
nonzero affine potentials occur at vertices 2, 4, 5, 6. -/
def witness17 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([-1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0] : List ℤ).getD edge.val 0,
    beta := fun edge => ([1, -1, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [0, -1], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0,
      0, 0, 0, 0, 0, 0, 0, 1], [0, -1], []] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 18 for the row-03 closed cover: `alpha` is -1 at slots 0, 5; 1 at
slots 8, 11, and zero elsewhere. `beta` is -1 at slots 1, 6, 8, 11; 1 at slots 0, and zero
elsewhere. The nonzero affine potentials occur at vertices 2, 4, 5, 6. -/
def witness18 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([-1, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 1] : List ℤ).getD edge.val 0,
    beta := fun edge => ([1, -1, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [0, -1], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0,
      0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
      []] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 19 for the row-03 closed cover: `alpha` is -1 at slots 0, 5; 1 at
slots 8, and zero elsewhere. `beta` is -1 at slots 1, 6, 8, 11; 1 at slots 0, 5, and zero
elsewhere. The nonzero affine potentials occur at vertices 2, 4, 5, 6. -/
def witness19 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([-1, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0] : List ℤ).getD edge.val 0,
    beta := fun edge => ([1, -1, 0, 0, 0, 1, -1, 0, -1, 0, 0, -1] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [0, -1], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0,
      0, 0, 0, 0, 0, 0, 0, 1], [0, -1, 0, 0, 0, 0, -1], []] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 20 for the row-03 closed cover: `alpha` is 1 at slots 5, 6, 7, 8, and
zero elsewhere. `beta` is -1 at slots 5, 6, 7, 8, and zero elsewhere. The nonzero affine
potentials occur at vertices 4, 5, 6, 7. -/
def witness20 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0] : List ℤ).getD edge.val 0,
    beta := fun edge => ([0, 0, 0, 0, 0, -1, -1, -1, -1, 0, 0, 0] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [], [], [0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0,
      0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0,
      1]] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 21 for the row-03 closed cover: `alpha` is -1 at slots 0; 1 at slots
6, 8, and zero elsewhere. `beta` is -1 at slots 1, 6, 8, 11, and zero elsewhere. The nonzero
affine potentials occur at vertices 2, 4, 5, 6. -/
def witness21 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([-1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0] : List ℤ).getD edge.val 0,
    beta := fun edge => ([0, -1, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [0, 0, 0, 0, 0, 0, 0, -1, 0, 1], [], [0, 0, 0, 0, 0,
      0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, -1, 0, 1],
      []] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 22 for the row-03 closed cover: `alpha` is -1 at slots 0; 1 at slots
1, 6, 8, and zero elsewhere. `beta` is -1 at slots 1, 5, 6, 8, 11, and zero elsewhere. The
nonzero affine potentials occur at vertices 2, 4, 5, 6. -/
def witness22 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([-1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0] : List ℤ).getD edge.val 0,
    beta := fun edge => ([0, -1, 0, 0, 0, -1, -1, 0, -1, 0, 0, -1] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [0, 0, -1], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0,
      0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, -1, 0, 1],
      []] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 23 for the row-03 closed cover: `alpha` is -1 at slots 0; 1 at slots
5, 6, 8, and zero elsewhere. `beta` is -1 at slots 1, 5, 6, 8, 11, and zero elsewhere. The
nonzero affine potentials occur at vertices 2, 4, 5, 6. -/
def witness23 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([-1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0] : List ℤ).getD edge.val 0,
    beta := fun edge => ([0, -1, 0, 0, 0, -1, -1, 0, -1, 0, 0, -1] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [0, 0, 0, 0, 0, 0, -1, -1, 0, 1], [], [0, 0, 0, 0, 0,
      0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, -1, 0, 1],
      []] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 24 for the row-03 closed cover: `alpha` is -1 at slots 0; 1 at slots
6, 8, and zero elsewhere. `beta` is -1 at slots 1, 5, 6, 8, 11; 1 at slots 0, and zero
elsewhere. The nonzero affine potentials occur at vertices 2, 4, 5, 6. -/
def witness24 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([-1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0] : List ℤ).getD edge.val 0,
    beta := fun edge => ([1, -1, 0, 0, 0, -1, -1, 0, -1, 0, 0, -1] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [0, -1], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0,
      0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, -1, 0, 1],
      []] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 25 for the row-03 closed cover: `alpha` is -1 at slots 0, 5; 1 at
slots 6, 8, and zero elsewhere. `beta` is -1 at slots 1, 6, 8, 11; 1 at slots 0, and zero
elsewhere. The nonzero affine potentials occur at vertices 2, 4, 5, 6. -/
def witness25 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([-1, 0, 0, 0, 0, -1, 1, 0, 1, 0, 0, 0] : List ℤ).getD edge.val 0,
    beta := fun edge => ([1, -1, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [0, -1], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0,
      0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, -1, 0, 1],
      []] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 26 for the row-03 closed cover: `alpha` is -1 at slots 0; 1 at slots
8, 11, and zero elsewhere. `beta` is -1 at slots 1, 6, 8, 11; 1 at slots 0, and zero elsewhere.
The nonzero affine potentials occur at vertices 2, 4, 5, 6. -/
def witness26 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([-1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] : List ℤ).getD edge.val 0,
    beta := fun edge => ([1, -1, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [0, -1], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0,
      0, 0, 0, 0, 0, 0, 0, 1], [0, -1], []] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 27 for the row-03 closed cover: `alpha` is -1 at slots 0, 5; 1 at
slots 1, 6, 8, and zero elsewhere. `beta` is -1 at slots 1, 6, 8, 11, and zero elsewhere. The
nonzero affine potentials occur at vertices 2, 4, 5, 6. -/
def witness27 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([-1, 1, 0, 0, 0, -1, 1, 0, 1, 0, 0, 0] : List ℤ).getD edge.val 0,
    beta := fun edge => ([0, -1, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [0, 0, -1], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0,
      0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, -1, 0, 1],
      []] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 28 for the row-03 closed cover: `alpha` is -1 at slots 0; 1 at slots
6, 8, and zero elsewhere. `beta` is -1 at slots 1, 6, 8, 11; 1 at slots 0, and zero elsewhere.
The nonzero affine potentials occur at vertices 2, 4, 5, 6. -/
def witness28 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([-1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0] : List ℤ).getD edge.val 0,
    beta := fun edge => ([1, -1, 0, 0, 0, 0, -1, 0, -1, 0, 0, -1] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [0, -1], [], [0, -1, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0,
      0, 0, 0, 0, 0, 1], [0, -1], []] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 29 for the row-03 closed cover: `alpha` is -1 at slots 0; 1 at slots
5, 6, and zero elsewhere. `beta` is -1 at slots 1, 5, 6, 8, and zero elsewhere. The nonzero
affine potentials occur at vertices 2, 4, 5. -/
def witness29 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([-1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0] : List ℤ).getD edge.val 0,
    beta := fun edge => ([0, -1, 0, 0, 0, -1, -1, 0, -1, 0, 0, 0] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [0, 0, 0, 0, 0, 0, -1], [], [0, 0, 0, 0, 0, 0, 0, 1],
      [0, 0, 0, 0, 0, 0, 0, 1], [], []] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 30 for the row-03 closed cover: `alpha` is -1 at slots 0; 1 at slots
6, and zero elsewhere. `beta` is -1 at slots 1, 5, 6, 8; 1 at slots 0, and zero elsewhere. The
nonzero affine potentials occur at vertices 2, 4, 5. -/
def witness30 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([-1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] : List ℤ).getD edge.val 0,
    beta := fun edge => ([1, -1, 0, 0, 0, -1, -1, 0, -1, 0, 0, 0] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [0, -1], [], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0,
      0, 0, 0, 1], [], []] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 31 for the row-03 closed cover: `alpha` is -1 at slots 0; 1 at slots
1, 6, and zero elsewhere. `beta` is -1 at slots 1, 5, 6, 8, and zero elsewhere. The nonzero
affine potentials occur at vertices 2, 4, 5. -/
def witness31 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([-1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] : List ℤ).getD edge.val 0,
    beta := fun edge => ([0, -1, 0, 0, 0, -1, -1, 0, -1, 0, 0, 0] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [0, 0, -1], [], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0,
      0, 0, 0, 0, 1], [], []] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 32 for the row-03 closed cover: `alpha` is -1 at slots 2, 11; 1 at
slots 6, 7, and zero elsewhere. `beta` is -1 at slots 3, 6, 7, 8; 1 at slots 11, and zero
elsewhere. The nonzero affine potentials occur at vertices 3, 4, 5, 7. -/
def witness32 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([0, 0, -1, 0, 0, 0, 1, 1, 0, 0, 0, -1] : List ℤ).getD edge.val 0,
    beta := fun edge => ([0, 0, 0, -1, 0, 0, -1, -1, -1, 0, 0, 1] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [], [0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1], [0, 0,
      0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      -1]] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 33 for the row-03 closed cover: `alpha` is -1 at slots 2, 11; 1 at
slots 6, and zero elsewhere. `beta` is -1 at slots 3, 6, 8; 1 at slots 11, and zero elsewhere.
The nonzero affine potentials occur at vertices 3, 4, 5, 7. -/
def witness33 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, -1] : List ℤ).getD edge.val 0,
    beta := fun edge => ([0, 0, 0, -1, 0, 0, -1, 0, -1, 0, 0, 1] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0,
      0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      -1]] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 34 for the row-03 closed cover: `alpha` is -1 at slots 2, 11; 1 at
slots 3, 6, and zero elsewhere. `beta` is -1 at slots 3, 6, 7, 8; 1 at slots 11, and zero
elsewhere. The nonzero affine potentials occur at vertices 3, 4, 5, 7. -/
def witness34 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([0, 0, -1, 1, 0, 0, 1, 0, 0, 0, 0, -1] : List ℤ).getD edge.val 0,
    beta := fun edge => ([0, 0, 0, -1, 0, 0, -1, -1, -1, 0, 0, 1] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [], [0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 1], [0,
      0, 0, 0, 0, 0, 0, 1], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      -1]] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 35 for the row-03 closed cover: `alpha` is -1 at slots 2, 11; 1 at
slots 3, 6, and zero elsewhere. `beta` is -1 at slots 3, 6, 8, and zero elsewhere. The nonzero
affine potentials occur at vertices 3, 4, 5, 7. -/
def witness35 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([0, 0, -1, 1, 0, 0, 1, 0, 0, 0, 0, -1] : List ℤ).getD edge.val 0,
    beta := fun edge => ([0, 0, 0, -1, 0, 0, -1, 0, -1, 0, 0, 0] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [], [0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 1], [0,
      0, 0, 0, 0, 0, 0, 1], [], [0, 0, 0, 0, -1]] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 36 for the row-03 closed cover: `alpha` is -1 at slots 2, 7, 11; 1 at
slots 3, 6, and zero elsewhere. `beta` is -1 at slots 3, 6, 8; 1 at slots 11, and zero
elsewhere. The nonzero affine potentials occur at vertices 3, 4, 5, 7. -/
def witness36 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 0, -1] : List ℤ).getD edge.val 0,
    beta := fun edge => ([0, 0, 0, -1, 0, 0, -1, 0, -1, 0, 0, 1] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [], [0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 1], [0,
      0, 0, 0, 0, 0, 0, 1], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      -1]] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 37 for the row-03 closed cover: `alpha` is -1 at slots 2, 7, 11; 1 at
slots 3, 6, and zero elsewhere. `beta` is -1 at slots 3, 6, 8; 1 at slots 7, and zero elsewhere.
The nonzero affine potentials occur at vertices 3, 4, 5, 7. -/
def witness37 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 0, -1] : List ℤ).getD edge.val 0,
    beta := fun edge => ([0, 0, 0, -1, 0, 0, -1, 1, -1, 0, 0, 0] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [], [0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 1], [0,
      0, 0, 0, 0, 0, 0, 1], [], [0, 0, 0, 0, -1, 0, 0, 0,
      -1]] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 38 for the row-03 closed cover: `alpha` is -1 at slots 2, 11; 1 at
slots 6, and zero elsewhere. `beta` is -1 at slots 3, 6, 7, 8; 1 at slots 2, 11, and zero
elsewhere. The nonzero affine potentials occur at vertices 3, 4, 5, 7. -/
def witness38 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, -1] : List ℤ).getD edge.val 0,
    beta := fun edge => ([0, 0, 1, -1, 0, 0, -1, -1, -1, 0, 0, 1] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [], [0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0,
      0, 0, 0, 0, 0, 1], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      -1]] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 39 for the row-03 closed cover: `alpha` is -1 at slots 2, 11; 1 at
slots 6, and zero elsewhere. `beta` is -1 at slots 3, 6, 8; 1 at slots 2, and zero elsewhere.
The nonzero affine potentials occur at vertices 3, 4, 5, 7. -/
def witness39 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, -1] : List ℤ).getD edge.val 0,
    beta := fun edge => ([0, 0, 1, -1, 0, 0, -1, 0, -1, 0, 0, 0] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [], [0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0,
      0, 0, 0, 0, 0, 1], [], [0, 0, 0, -1]] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 40 for the row-03 closed cover: `alpha` is -1 at slots 2, 7, 11; 1 at
slots 6, and zero elsewhere. `beta` is -1 at slots 3, 6, 8; 1 at slots 2, 11, and zero
elsewhere. The nonzero affine potentials occur at vertices 3, 4, 5, 7. -/
def witness40 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([0, 0, -1, 0, 0, 0, 1, -1, 0, 0, 0, -1] : List ℤ).getD edge.val 0,
    beta := fun edge => ([0, 0, 1, -1, 0, 0, -1, 0, -1, 0, 0, 1] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [], [0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0,
      0, 0, 0, 0, 0, 1], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      -1]] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 41 for the row-03 closed cover: `alpha` is -1 at slots 2, 7, 11; 1 at
slots 3, 6, 8, and zero elsewhere. `beta` is -1 at slots 3, 6, 8, and zero elsewhere. The
nonzero affine potentials occur at vertices 3, 4, 5, 7. -/
def witness41 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([0, 0, -1, 1, 0, 0, 1, -1, 1, 0, 0, -1] : List ℤ).getD edge.val 0,
    beta := fun edge => ([0, 0, 0, -1, 0, 0, -1, 0, -1, 0, 0, 0] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [], [0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 1], [0,
      0, 0, 0, 0, 0, 0, 1], [], [0, 0, 0, 0, 0, 0, 0, 1, 0,
      -1]] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 42 for the row-03 closed cover: `alpha` is -1 at slots 2, 11; 1 at
slots 3, 6, and zero elsewhere. `beta` is -1 at slots 3, 6, 8; 1 at slots 11, and zero
elsewhere. The nonzero affine potentials occur at vertices 3, 4, 5, 7. -/
def witness42 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([0, 0, -1, 1, 0, 0, 1, 0, 0, 0, 0, -1] : List ℤ).getD edge.val 0,
    beta := fun edge => ([0, 0, 0, -1, 0, 0, -1, 0, -1, 0, 0, 1] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [], [0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 1], [0,
      0, 0, 0, 0, 0, 0, 1], [], [0, 0, 0, 0, -1]] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 43 for the row-03 closed cover: `alpha` is -1 at slots 2, 7, 11; 1 at
slots 6, and zero elsewhere. `beta` is -1 at slots 3, 6, 8; 1 at slots 2, 7, and zero elsewhere.
The nonzero affine potentials occur at vertices 3, 4, 5, 7. -/
def witness43 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([0, 0, -1, 0, 0, 0, 1, -1, 0, 0, 0, -1] : List ℤ).getD edge.val 0,
    beta := fun edge => ([0, 0, 1, -1, 0, 0, -1, 1, -1, 0, 0, 0] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [], [0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0,
      0, 0, 0, 0, 0, 1], [], [0, 0, 0, -1, 0, 0, 0, 0, -1]] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 44 for the row-03 closed cover: `alpha` is -1 at slots 2, 11; 1 at
slots 6, 7, 8, and zero elsewhere. `beta` is -1 at slots 3, 6, 7, 8, and zero elsewhere. The
nonzero affine potentials occur at vertices 3, 4, 5, 7. -/
def witness44 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([0, 0, -1, 0, 0, 0, 1, 1, 1, 0, 0, -1] : List ℤ).getD edge.val 0,
    beta := fun edge => ([0, 0, 0, -1, 0, 0, -1, -1, -1, 0, 0, 0] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [], [0, 0, 0, 0, 0, 0, 0, 1, -1, -1], [0, 0, 0, 0, 0,
      0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [], [0, 0, 0, 0, 0, 0, 0, 1, 0,
      -1]] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 45 for the row-03 closed cover: `alpha` is -1 at slots 2, 11; 1 at
slots 6, 8, and zero elsewhere. `beta` is -1 at slots 3, 6, 8, and zero elsewhere. The nonzero
affine potentials occur at vertices 3, 4, 5, 7. -/
def witness45 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([0, 0, -1, 0, 0, 0, 1, 0, 1, 0, 0, -1] : List ℤ).getD edge.val 0,
    beta := fun edge => ([0, 0, 0, -1, 0, 0, -1, 0, -1, 0, 0, 0] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [], [0, 0, 0, 0, 0, 0, 0, 1, 0, -1], [0, 0, 0, 0, 0,
      0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [], [0, 0, 0, 0, 0, 0, 0, 1, 0,
      -1]] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 46 for the row-03 closed cover: `alpha` is -1 at slots 2, 11; 1 at
slots 3, 6, 8, and zero elsewhere. `beta` is -1 at slots 3, 6, 7, 8, and zero elsewhere. The
nonzero affine potentials occur at vertices 3, 4, 5, 7. -/
def witness46 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([0, 0, -1, 1, 0, 0, 1, 0, 1, 0, 0, -1] : List ℤ).getD edge.val 0,
    beta := fun edge => ([0, 0, 0, -1, 0, 0, -1, -1, -1, 0, 0, 0] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [], [0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 1], [0,
      0, 0, 0, 0, 0, 0, 1], [], [0, 0, 0, 0, 0, 0, 0, 1, 0,
      -1]] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 47 for the row-03 closed cover: `alpha` is -1 at slots 2, 11; 1 at
slots 6, 8, and zero elsewhere. `beta` is -1 at slots 3, 6, 7, 8; 1 at slots 2, and zero
elsewhere. The nonzero affine potentials occur at vertices 3, 4, 5, 7. -/
def witness47 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([0, 0, -1, 0, 0, 0, 1, 0, 1, 0, 0, -1] : List ℤ).getD edge.val 0,
    beta := fun edge => ([0, 0, 1, -1, 0, 0, -1, -1, -1, 0, 0, 0] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [], [0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0,
      0, 0, 0, 0, 0, 1], [], [0, 0, 0, 0, 0, 0, 0, 1, 0, -1]] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 48 for the row-03 closed cover: `alpha` is -1 at slots 2, 7, 11; 1 at
slots 6, 8, and zero elsewhere. `beta` is -1 at slots 3, 6, 8; 1 at slots 2, and zero elsewhere.
The nonzero affine potentials occur at vertices 3, 4, 5, 7. -/
def witness48 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([0, 0, -1, 0, 0, 0, 1, -1, 1, 0, 0, -1] : List ℤ).getD edge.val 0,
    beta := fun edge => ([0, 0, 1, -1, 0, 0, -1, 0, -1, 0, 0, 0] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [], [0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0,
      0, 0, 0, 0, 0, 1], [], [0, 0, 0, 0, 0, 0, 0, 1, 0, -1]] : List (List ℤ)).getD vertex.val []) }

/-- Endpoint-slope witness 49 for the row-03 closed cover: `alpha` is -1 at slots 2, 11; 1 at
slots 6, and zero elsewhere. `beta` is -1 at slots 3, 6, 8; 1 at slots 2, 11, and zero
elsewhere. The nonzero affine potentials occur at vertices 3, 4, 5, 7. -/
def witness49 : AnchorWitness 12 8 12 :=
  { alpha := fun edge => ([0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, -1] : List ℤ).getD edge.val 0,
    beta := fun edge => ([0, 0, 1, -1, 0, 0, -1, 0, -1, 0, 0, 1] : List ℤ).getD edge.val 0,
    potential := fun vertex => aff (([[], [], [], [0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0,
      0, 0, 0, 0, 0, 1], [], [0, 0, 0, -1]] : List (List ℤ)).getD vertex.val []) }

/-- The fifty endpoint-slope and affine-potential witnesses shared by the row-03 closed-cover
cells. -/
def witnesses : List (AnchorWitness 12 8 12) := original_binders%
  [witness0, witness1, witness2, witness3, witness4, witness5, witness6, witness7, witness8,
  witness9, witness10, witness11, witness12, witness13, witness14, witness15, witness16, witness17,
  witness18, witness19, witness20, witness21, witness22, witness23, witness24, witness25, witness26,
  witness27, witness28, witness29, witness30, witness31, witness32, witness33, witness34, witness35,
  witness36, witness37, witness38, witness39, witness40, witness41, witness42, witness43, witness44,
  witness45, witness46, witness47, witness48, witness49]


/-! Anchor geometry does not depend on the cone; check each used pair once. -/

/-- Closed-cover cell 0 for the fixed row-03 divisor, with 16 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 1, 2, 0, 0, 3, 4]`; `cell0_check` verifies its
explicit-potential certificate. -/
def cell0 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 1, 2, 0, 0, 3, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0]] }

/-- Closed-cover cell 1 for the fixed row-03 divisor, with 22 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 5, 6, 0, 0, 7, 4]`; `cell1_check` verifies its
explicit-potential certificate. -/
def cell1 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 5, 6, 0, 0, 7, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, -1], aff [0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
      aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]] }

/-- Closed-cover cell 2 for the fixed row-03 divisor, with 22 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 5, 8, 0, 0, 7, 4]`; `cell2_check` verifies its
explicit-potential certificate. -/
def cell2 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 5, 8, 0, 0, 7, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, -1], aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]] }

/-- Closed-cover cell 3 for the fixed row-03 divisor, with 21 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 9, 6, 0, 0, 7, 4]`; `cell3_check` verifies its
explicit-potential certificate. -/
def cell3 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 9, 6, 0, 0, 7, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
      aff [0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, -1], aff [0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
      aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]] }

/-- Closed-cover cell 4 for the fixed row-03 divisor, with 21 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 9, 8, 0, 0, 7, 4]`; `cell4_check` verifies its
explicit-potential certificate. -/
def cell4 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 9, 8, 0, 0, 7, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
      aff [0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, -1], aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]] }

/-- Closed-cover cell 5 for the fixed row-03 divisor, with 22 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 10, 6, 0, 0, 11, 4]`; `cell5_check` verifies its
explicit-potential certificate. -/
def cell5 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 10, 6, 0, 0, 11, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      aff [0, 0, -1, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, -1]] }

/-- Closed-cover cell 6 for the fixed row-03 divisor, with 22 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 10, 8, 0, 0, 11, 4]`; `cell6_check` verifies its
explicit-potential certificate. -/
def cell6 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 10, 8, 0, 0, 11, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      aff [0, 0, -1, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
      aff [0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, -1]] }

/-- Closed-cover cell 7 for the fixed row-03 divisor, with 23 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 10, 6, 0, 0, 12, 4]`; `cell7_check` verifies its
explicit-potential certificate. -/
def cell7 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 10, 6, 0, 0, 12, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      aff [0, 0, -1, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0],
      aff [0, 0, -1, 0, 0, 0, -1, 1, 0, -1, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1]] }

/-- Closed-cover cell 8 for the fixed row-03 divisor, with 23 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 10, 8, 0, 0, 12, 4]`; `cell8_check` verifies its
explicit-potential certificate. -/
def cell8 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 10, 8, 0, 0, 12, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      aff [0, 0, -1, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
      aff [0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0],
      aff [0, 0, -1, 0, 0, 0, -1, 1, 0, -1, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1]] }

/-- Closed-cover cell 9 for the fixed row-03 divisor, with 22 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 5, 13, 0, 0, 7, 4]`; `cell9_check` verifies its
explicit-potential certificate. -/
def cell9 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 5, 13, 0, 0, 7, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, -1], aff [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]] }

/-- Closed-cover cell 10 for the fixed row-03 divisor, with 21 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 9, 13, 0, 0, 7, 4]`; `cell10_check` verifies its
explicit-potential certificate. -/
def cell10 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 9, 13, 0, 0, 7, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
      aff [0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, -1], aff [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]] }

/-- Closed-cover cell 11 for the fixed row-03 divisor, with 20 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 10, 13, 0, 0, 14, 4]`; `cell11_check` verifies
its explicit-potential certificate. -/
def cell11 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 10, 13, 0, 0, 14, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      aff [0, 0, -1, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
      aff [0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0]] }

/-- Closed-cover cell 12 for the fixed row-03 divisor, with 22 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 10, 13, 0, 0, 11, 4]`; `cell12_check` verifies
its explicit-potential certificate. -/
def cell12 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 10, 13, 0, 0, 11, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      aff [0, 0, -1, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
      aff [0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, -1]] }

/-- Closed-cover cell 13 for the fixed row-03 divisor, with 23 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 10, 13, 0, 0, 12, 4]`; `cell13_check` verifies
its explicit-potential certificate. -/
def cell13 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 10, 13, 0, 0, 12, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      aff [0, 0, -1, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
      aff [0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0],
      aff [0, 0, -1, 0, 0, 0, -1, 1, 0, -1, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1]] }

/-- Closed-cover cell 14 for the fixed row-03 divisor, with 21 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 15, 6, 0, 0, 7, 4]`; `cell14_check` verifies its
explicit-potential certificate. -/
def cell14 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 15, 6, 0, 0, 7, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, -1], aff [0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
      aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]] }

/-- Closed-cover cell 15 for the fixed row-03 divisor, with 21 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 15, 8, 0, 0, 7, 4]`; `cell15_check` verifies its
explicit-potential certificate. -/
def cell15 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 15, 8, 0, 0, 7, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, -1], aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]] }

/-- Closed-cover cell 16 for the fixed row-03 divisor, with 23 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 10, 6, 0, 0, 7, 4]`; `cell16_check` verifies its
explicit-potential certificate. -/
def cell16 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 10, 6, 0, 0, 7, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      aff [0, 0, -1, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, -1]] }

/-- Closed-cover cell 17 for the fixed row-03 divisor, with 23 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 10, 8, 0, 0, 7, 4]`; `cell17_check` verifies its
explicit-potential certificate. -/
def cell17 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 10, 8, 0, 0, 7, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      aff [0, 0, -1, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
      aff [0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, -1]] }

/-- Closed-cover cell 18 for the fixed row-03 divisor, with 21 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 15, 13, 0, 0, 7, 4]`; `cell18_check` verifies its
explicit-potential certificate. -/
def cell18 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 15, 13, 0, 0, 7, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
      aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, -1], aff [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]] }

/-- Closed-cover cell 19 for the fixed row-03 divisor, with 23 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 10, 13, 0, 0, 7, 4]`; `cell19_check` verifies its
explicit-potential certificate. -/
def cell19 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 10, 13, 0, 0, 7, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      aff [0, 0, -1, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
      aff [0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, -1]] }

/-- Closed-cover cell 20 for the fixed row-03 divisor, with 21 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 16, 13, 0, 0, 7, 4]`; `cell20_check` verifies its
explicit-potential certificate. -/
def cell20 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 16, 13, 0, 0, 7, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
      aff [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, -1], aff [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]] }

/-- Closed-cover cell 21 for the fixed row-03 divisor, with 22 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 17, 6, 0, 0, 18, 4]`; `cell21_check` verifies its
explicit-potential certificate. -/
def cell21 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 17, 6, 0, 0, 18, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      aff [0, -1, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, -1]] }

/-- Closed-cover cell 22 for the fixed row-03 divisor, with 22 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 17, 13, 0, 0, 18, 4]`; `cell22_check` verifies
its explicit-potential certificate. -/
def cell22 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 17, 13, 0, 0, 18, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      aff [0, -1, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
      aff [0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, -1]] }

/-- Closed-cover cell 23 for the fixed row-03 divisor, with 22 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 10, 6, 0, 0, 16, 4]`; `cell23_check` verifies its
explicit-potential certificate. -/
def cell23 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 10, 6, 0, 0, 16, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      aff [0, 0, -1, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, -1]] }

/-- Closed-cover cell 24 for the fixed row-03 divisor, with 20 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 10, 6, 0, 0, 14, 4]`; `cell24_check` verifies its
explicit-potential certificate. -/
def cell24 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 10, 6, 0, 0, 14, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      aff [0, 0, -1, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0]] }

/-- Closed-cover cell 25 for the fixed row-03 divisor, with 22 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 17, 8, 0, 0, 18, 4]`; `cell25_check` verifies its
explicit-potential certificate. -/
def cell25 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 17, 8, 0, 0, 18, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      aff [0, -1, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
      aff [0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, -1]] }

/-- Closed-cover cell 26 for the fixed row-03 divisor, with 22 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 10, 8, 0, 0, 16, 4]`; `cell26_check` verifies its
explicit-potential certificate. -/
def cell26 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 10, 8, 0, 0, 16, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      aff [0, 0, -1, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
      aff [0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, -1]] }

/-- Closed-cover cell 27 for the fixed row-03 divisor, with 20 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 10, 8, 0, 0, 14, 4]`; `cell27_check` verifies its
explicit-potential certificate. -/
def cell27 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 10, 8, 0, 0, 14, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      aff [0, 0, -1, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
      aff [0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0]] }

/-- Closed-cover cell 28 for the fixed row-03 divisor, with 23 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 17, 6, 0, 0, 19, 4]`; `cell28_check` verifies its
explicit-potential certificate. -/
def cell28 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 17, 6, 0, 0, 19, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      aff [0, -1, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0],
      aff [0, -1, 0, 0, 0, 0, -1, 1, 0, -1, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1]] }

/-- Closed-cover cell 29 for the fixed row-03 divisor, with 23 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 17, 8, 0, 0, 19, 4]`; `cell29_check` verifies its
explicit-potential certificate. -/
def cell29 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 17, 8, 0, 0, 19, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      aff [0, -1, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
      aff [0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0],
      aff [0, -1, 0, 0, 0, 0, -1, 1, 0, -1, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1]] }

/-- Closed-cover cell 30 for the fixed row-03 divisor, with 23 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 17, 13, 0, 0, 19, 4]`; `cell30_check` verifies
its explicit-potential certificate. -/
def cell30 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 17, 13, 0, 0, 19, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      aff [0, -1, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
      aff [0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0],
      aff [0, -1, 0, 0, 0, 0, -1, 1, 0, -1, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1]] }

/-- Closed-cover cell 31 for the fixed row-03 divisor, with 22 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 20, 6, 0, 0, 21, 4]`; `cell31_check` verifies its
explicit-potential certificate. -/
def cell31 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 20, 6, 0, 0, 21, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, 0, 0, 0, -1, -1, 1, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 1, -1, -1, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0],
      aff [0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0],
      aff [0, 0, 1, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 1]] }

/-- Closed-cover cell 32 for the fixed row-03 divisor, with 20 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 22, 6, 0, 0, 21, 4]`; `cell32_check` verifies its
explicit-potential certificate. -/
def cell32 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 22, 6, 0, 0, 21, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0],
      aff [0, 0, -1, 0, 0, 0, 1, 1, 0, -1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 1], aff [0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0]] }

/-- Closed-cover cell 33 for the fixed row-03 divisor, with 21 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 23, 6, 0, 0, 21, 4]`; `cell33_check` verifies its
explicit-potential certificate. -/
def cell33 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 23, 6, 0, 0, 21, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, 0, 0, 0, 0, -1, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, -1, 0, 0, 0],
      aff [0, 0, 1, 0, 0, 0, -1, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 1], aff [0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0],
      aff [0, 0, 1, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0]] }

/-- Closed-cover cell 34 for the fixed row-03 divisor, with 20 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 24, 6, 0, 0, 21, 4]`; `cell34_check` verifies its
explicit-potential certificate. -/
def cell34 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 24, 6, 0, 0, 21, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0],
      aff [0, -1, 0, 0, 0, 0, 1, 1, 0, -1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 1], aff [0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0]] }

/-- Closed-cover cell 35 for the fixed row-03 divisor, with 22 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 20, 8, 0, 0, 21, 4]`; `cell35_check` verifies its
explicit-potential certificate. -/
def cell35 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 20, 8, 0, 0, 21, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, 0, 0, 0, -1, -1, 1, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 1, -1, -1, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0],
      aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
      aff [0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0],
      aff [0, 0, 1, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 1]] }

/-- Closed-cover cell 36 for the fixed row-03 divisor, with 20 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 22, 8, 0, 0, 21, 4]`; `cell36_check` verifies its
explicit-potential certificate. -/
def cell36 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 22, 8, 0, 0, 21, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0],
      aff [0, 0, -1, 0, 0, 0, 1, 1, 0, -1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 1], aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0]] }

/-- Closed-cover cell 37 for the fixed row-03 divisor, with 21 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 23, 8, 0, 0, 21, 4]`; `cell37_check` verifies its
explicit-potential certificate. -/
def cell37 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 23, 8, 0, 0, 21, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, 0, 0, 0, 0, -1, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, -1, 0, 0, 0],
      aff [0, 0, 1, 0, 0, 0, -1, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 1], aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0],
      aff [0, 0, 1, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0]] }

/-- Closed-cover cell 38 for the fixed row-03 divisor, with 20 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 24, 8, 0, 0, 21, 4]`; `cell38_check` verifies its
explicit-potential certificate. -/
def cell38 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 24, 8, 0, 0, 21, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0],
      aff [0, -1, 0, 0, 0, 0, 1, 1, 0, -1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 1], aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0]] }

/-- Closed-cover cell 39 for the fixed row-03 divisor, with 21 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 17, 6, 0, 0, 25, 4]`; `cell39_check` verifies its
explicit-potential certificate. -/
def cell39 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 17, 6, 0, 0, 25, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      aff [0, -1, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 1, -1, 0, 1, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 1]] }

/-- Closed-cover cell 40 for the fixed row-03 divisor, with 20 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 17, 8, 0, 0, 26, 4]`; `cell40_check` verifies its
explicit-potential certificate. -/
def cell40 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 17, 8, 0, 0, 26, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      aff [0, -1, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
      aff [0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]] }

/-- Closed-cover cell 41 for the fixed row-03 divisor, with 21 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 17, 8, 0, 0, 25, 4]`; `cell41_check` verifies its
explicit-potential certificate. -/
def cell41 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 17, 8, 0, 0, 25, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      aff [0, -1, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
      aff [0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 1, -1, 0, 1, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 1]] }

/-- Closed-cover cell 42 for the fixed row-03 divisor, with 21 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 10, 6, 0, 0, 27, 4]`; `cell42_check` verifies its
explicit-potential certificate. -/
def cell42 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 10, 6, 0, 0, 27, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      aff [0, 0, -1, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 1, -1, 0, 1, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 1]] }

/-- Closed-cover cell 43 for the fixed row-03 divisor, with 21 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 10, 8, 0, 0, 27, 4]`; `cell43_check` verifies its
explicit-potential certificate. -/
def cell43 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 10, 8, 0, 0, 27, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      aff [0, 0, -1, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
      aff [0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 1, -1, 0, 1, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 1]] }

/-- Closed-cover cell 44 for the fixed row-03 divisor, with 20 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 17, 6, 0, 0, 26, 4]`; `cell44_check` verifies its
explicit-potential certificate. -/
def cell44 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 17, 6, 0, 0, 26, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      aff [0, -1, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]] }

/-- Closed-cover cell 45 for the fixed row-03 divisor, with 20 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 17, 6, 0, 0, 28, 4]`; `cell45_check` verifies its
explicit-potential certificate. -/
def cell45 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 17, 6, 0, 0, 28, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      aff [0, -1, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0]] }

/-- Closed-cover cell 46 for the fixed row-03 divisor, with 20 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 17, 8, 0, 0, 28, 4]`; `cell46_check` verifies its
explicit-potential certificate. -/
def cell46 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 17, 8, 0, 0, 28, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      aff [0, -1, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
      aff [0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0]] }

/-- Closed-cover cell 47 for the fixed row-03 divisor, with 22 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 20, 13, 0, 0, 21, 4]`; `cell47_check` verifies
its explicit-potential certificate. -/
def cell47 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 20, 13, 0, 0, 21, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, 0, 0, 0, -1, -1, 1, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 1, -1, -1, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0],
      aff [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
      aff [0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0],
      aff [0, 0, 1, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 1]] }

/-- Closed-cover cell 48 for the fixed row-03 divisor, with 20 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 22, 13, 0, 0, 21, 4]`; `cell48_check` verifies
its explicit-potential certificate. -/
def cell48 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 22, 13, 0, 0, 21, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0],
      aff [0, 0, -1, 0, 0, 0, 1, 1, 0, -1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 1], aff [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0]] }

/-- Closed-cover cell 49 for the fixed row-03 divisor, with 21 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 23, 13, 0, 0, 21, 4]`; `cell49_check` verifies
its explicit-potential certificate. -/
def cell49 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 23, 13, 0, 0, 21, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, 0, 0, 0, 0, -1, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 1, 0, -1, 0, 0, 0],
      aff [0, 0, 1, 0, 0, 0, -1, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 1], aff [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0],
      aff [0, 0, 1, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0]] }

/-- Closed-cover cell 50 for the fixed row-03 divisor, with 20 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 24, 13, 0, 0, 21, 4]`; `cell50_check` verifies
its explicit-potential certificate. -/
def cell50 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 24, 13, 0, 0, 21, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0],
      aff [0, -1, 0, 0, 0, 0, 1, 1, 0, -1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 1], aff [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0]] }

/-- Closed-cover cell 51 for the fixed row-03 divisor, with 20 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 17, 13, 0, 0, 26, 4]`; `cell51_check` verifies
its explicit-potential certificate. -/
def cell51 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 17, 13, 0, 0, 26, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      aff [0, -1, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
      aff [0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]] }

/-- Closed-cover cell 52 for the fixed row-03 divisor, with 21 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 17, 13, 0, 0, 25, 4]`; `cell52_check` verifies
its explicit-potential certificate. -/
def cell52 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 17, 13, 0, 0, 25, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      aff [0, -1, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
      aff [0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 1, -1, 0, 1, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 1]] }

/-- Closed-cover cell 53 for the fixed row-03 divisor, with 21 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 10, 13, 0, 0, 27, 4]`; `cell53_check` verifies
its explicit-potential certificate. -/
def cell53 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 10, 13, 0, 0, 27, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      aff [0, 0, -1, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
      aff [0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 1, -1, 0, 1, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 1]] }

/-- Closed-cover cell 54 for the fixed row-03 divisor, with 20 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 17, 13, 0, 0, 28, 4]`; `cell54_check` verifies
its explicit-potential certificate. -/
def cell54 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 17, 13, 0, 0, 28, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      aff [0, -1, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
      aff [0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0]] }

/-- Closed-cover cell 55 for the fixed row-03 divisor, with 17 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 1, 6, 0, 0, 3, 4]`; `cell55_check` verifies its
explicit-potential certificate. -/
def cell55 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 1, 6, 0, 0, 3, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0]] }

/-- Closed-cover cell 56 for the fixed row-03 divisor, with 21 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 16, 6, 0, 0, 7, 4]`; `cell56_check` verifies its
explicit-potential certificate. -/
def cell56 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 16, 6, 0, 0, 7, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
      aff [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, -1], aff [0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
      aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]] }

/-- Closed-cover cell 57 for the fixed row-03 divisor, with 20 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 16, 6, 0, 0, 16, 4]`; `cell57_check` verifies its
explicit-potential certificate. -/
def cell57 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 16, 6, 0, 0, 16, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
      aff [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, -1], aff [0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0]] }

/-- Closed-cover cell 58 for the fixed row-03 divisor, with 17 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 1, 8, 0, 0, 3, 4]`; `cell58_check` verifies its
explicit-potential certificate. -/
def cell58 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 1, 8, 0, 0, 3, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0]] }

/-- Closed-cover cell 59 for the fixed row-03 divisor, with 17 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 1, 13, 0, 0, 3, 4]`; `cell59_check` verifies its
explicit-potential certificate. -/
def cell59 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 1, 13, 0, 0, 3, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0]] }

/-- Closed-cover cell 60 for the fixed row-03 divisor, with 23 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 22, 13, 0, 0, 11, 4]`; `cell60_check` verifies
its explicit-potential certificate. -/
def cell60 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 22, 13, 0, 0, 11, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0],
      aff [0, 0, -1, 0, 0, 0, 1, 1, 0, -1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 1], aff [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1],
      aff [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, -1]] }

/-- Closed-cover cell 61 for the fixed row-03 divisor, with 20 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 5, 2, 0, 0, 3, 4]`; `cell61_check` verifies its
explicit-potential certificate. -/
def cell61 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 5, 2, 0, 0, 3, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0]] }

/-- Closed-cover cell 62 for the fixed row-03 divisor, with 17 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 29, 2, 0, 0, 3, 4]`; `cell62_check` verifies its
explicit-potential certificate. -/
def cell62 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 29, 2, 0, 0, 3, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0]] }

/-- Closed-cover cell 63 for the fixed row-03 divisor, with 17 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 30, 2, 0, 0, 3, 4]`; `cell63_check` verifies its
explicit-potential certificate. -/
def cell63 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 30, 2, 0, 0, 3, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0]] }

/-- Closed-cover cell 64 for the fixed row-03 divisor, with 20 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 9, 2, 0, 0, 3, 4]`; `cell64_check` verifies its
explicit-potential certificate. -/
def cell64 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 9, 2, 0, 0, 3, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
      aff [0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, -1], aff [0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0]] }

/-- Closed-cover cell 65 for the fixed row-03 divisor, with 19 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 10, 2, 0, 0, 3, 4]`; `cell65_check` verifies its
explicit-potential certificate. -/
def cell65 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 10, 2, 0, 0, 3, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      aff [0, 0, -1, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0]] }

/-- Closed-cover cell 66 for the fixed row-03 divisor, with 17 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 31, 2, 0, 0, 3, 4]`; `cell66_check` verifies its
explicit-potential certificate. -/
def cell66 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 31, 2, 0, 0, 3, 4] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0]] }

/-- Closed-cover cell 67 for the fixed row-03 divisor, with 22 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 29, 32, 0, 0, 3, 33]`; `cell67_check` verifies
its explicit-potential certificate. -/
def cell67 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 29, 32, 0, 0, 3, 33] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], aff [0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, -1],
      aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1]] }

/-- Closed-cover cell 68 for the fixed row-03 divisor, with 22 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 31, 32, 0, 0, 3, 33]`; `cell68_check` verifies
its explicit-potential certificate. -/
def cell68 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 31, 32, 0, 0, 3, 33] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], aff [0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, -1],
      aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1]] }

/-- Closed-cover cell 69 for the fixed row-03 divisor, with 21 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 29, 34, 0, 0, 3, 33]`; `cell69_check` verifies
its explicit-potential certificate. -/
def cell69 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 29, 34, 0, 0, 3, 33] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, -1],
      aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1]] }

/-- Closed-cover cell 70 for the fixed row-03 divisor, with 22 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 29, 35, 0, 0, 3, 36]`; `cell70_check` verifies
its explicit-potential certificate. -/
def cell70 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 29, 35, 0, 0, 3, 36] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, -1, 0, 0, -1, 0, 1, 0, 0, 0],
      aff [0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, -1]] }

/-- Closed-cover cell 71 for the fixed row-03 divisor, with 23 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 29, 35, 0, 0, 3, 37]`; `cell71_check` verifies
its explicit-potential certificate. -/
def cell71 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 29, 35, 0, 0, 3, 37] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, -1, 0, 0, -1, 0, 1, 0, 0, 0],
      aff [0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, -1, 0, 0, -1, -1, 1, 0, 0, 0], aff [0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0,
      1], aff [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0]] }

/-- Closed-cover cell 72 for the fixed row-03 divisor, with 21 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 31, 34, 0, 0, 3, 33]`; `cell72_check` verifies
its explicit-potential certificate. -/
def cell72 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 31, 34, 0, 0, 3, 33] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, -1],
      aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1]] }

/-- Closed-cover cell 73 for the fixed row-03 divisor, with 22 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 31, 35, 0, 0, 3, 36]`; `cell73_check` verifies
its explicit-potential certificate. -/
def cell73 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 31, 35, 0, 0, 3, 36] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, -1, 0, 0, -1, 0, 1, 0, 0, 0],
      aff [0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, -1]] }

/-- Closed-cover cell 74 for the fixed row-03 divisor, with 23 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 31, 35, 0, 0, 3, 37]`; `cell74_check` verifies
its explicit-potential certificate. -/
def cell74 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 31, 35, 0, 0, 3, 37] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, -1, 0, 0, -1, 0, 1, 0, 0, 0],
      aff [0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, -1, 0, 0, -1, -1, 1, 0, 0, 0], aff [0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0,
      1], aff [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0]] }

/-- Closed-cover cell 75 for the fixed row-03 divisor, with 21 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 29, 38, 0, 0, 3, 33]`; `cell75_check` verifies
its explicit-potential certificate. -/
def cell75 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 29, 38, 0, 0, 3, 33] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, -1],
      aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1]] }

/-- Closed-cover cell 76 for the fixed row-03 divisor, with 21 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 31, 38, 0, 0, 3, 33]`; `cell76_check` verifies
its explicit-potential certificate. -/
def cell76 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 31, 38, 0, 0, 3, 33] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, -1],
      aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1]] }

/-- Closed-cover cell 77 for the fixed row-03 divisor, with 22 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 29, 39, 0, 0, 3, 40]`; `cell77_check` verifies
its explicit-potential certificate. -/
def cell77 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 29, 39, 0, 0, 3, 40] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, -1, 0, 0, 0, -1, 0, 1, 0, 0, 0],
      aff [0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, -1]] }

/-- Closed-cover cell 78 for the fixed row-03 divisor, with 21 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 29, 35, 0, 0, 3, 41]`; `cell78_check` verifies
its explicit-potential certificate. -/
def cell78 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 29, 35, 0, 0, 3, 41] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, -1, 0, 0, -1, 0, 1, 0, 0, 0],
      aff [0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, 1, 0, 0, 1, 1, -1, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 1]] }

/-- Closed-cover cell 79 for the fixed row-03 divisor, with 20 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 29, 35, 0, 0, 3, 42]`; `cell79_check` verifies
its explicit-potential certificate. -/
def cell79 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 29, 35, 0, 0, 3, 42] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, -1, 0, 0, -1, 0, 1, 0, 0, 0],
      aff [0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1]] }

/-- Closed-cover cell 80 for the fixed row-03 divisor, with 23 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 29, 39, 0, 0, 3, 43]`; `cell80_check` verifies
its explicit-potential certificate. -/
def cell80 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 29, 39, 0, 0, 3, 43] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, -1, 0, 0, 0, -1, 0, 1, 0, 0, 0],
      aff [0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0],
      aff [0, 0, 0, -1, 0, 0, 0, -1, -1, 1, 0, 0, 0], aff [0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0,
      1], aff [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0]] }

/-- Closed-cover cell 81 for the fixed row-03 divisor, with 22 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 31, 39, 0, 0, 3, 40]`; `cell81_check` verifies
its explicit-potential certificate. -/
def cell81 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 31, 39, 0, 0, 3, 40] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, -1, 0, 0, 0, -1, 0, 1, 0, 0, 0],
      aff [0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, -1]] }

/-- Closed-cover cell 82 for the fixed row-03 divisor, with 20 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 31, 35, 0, 0, 3, 42]`; `cell82_check` verifies
its explicit-potential certificate. -/
def cell82 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 31, 35, 0, 0, 3, 42] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, -1, 0, 0, -1, 0, 1, 0, 0, 0],
      aff [0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1]] }

/-- Closed-cover cell 83 for the fixed row-03 divisor, with 23 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 31, 39, 0, 0, 3, 43]`; `cell83_check` verifies
its explicit-potential certificate. -/
def cell83 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 31, 39, 0, 0, 3, 43] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, -1, 0, 0, 0, -1, 0, 1, 0, 0, 0],
      aff [0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0],
      aff [0, 0, 0, -1, 0, 0, 0, -1, -1, 1, 0, 0, 0], aff [0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0,
      1], aff [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0]] }

/-- Closed-cover cell 84 for the fixed row-03 divisor, with 22 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 30, 32, 0, 0, 3, 33]`; `cell84_check` verifies
its explicit-potential certificate. -/
def cell84 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 30, 32, 0, 0, 3, 33] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], aff [0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, -1],
      aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1]] }

/-- Closed-cover cell 85 for the fixed row-03 divisor, with 21 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 30, 34, 0, 0, 3, 33]`; `cell85_check` verifies
its explicit-potential certificate. -/
def cell85 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 30, 34, 0, 0, 3, 33] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, -1],
      aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1]] }

/-- Closed-cover cell 86 for the fixed row-03 divisor, with 22 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 30, 35, 0, 0, 3, 36]`; `cell86_check` verifies
its explicit-potential certificate. -/
def cell86 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 30, 35, 0, 0, 3, 36] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, -1, 0, 0, -1, 0, 1, 0, 0, 0],
      aff [0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, -1]] }

/-- Closed-cover cell 87 for the fixed row-03 divisor, with 23 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 30, 35, 0, 0, 3, 37]`; `cell87_check` verifies
its explicit-potential certificate. -/
def cell87 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 30, 35, 0, 0, 3, 37] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, -1, 0, 0, -1, 0, 1, 0, 0, 0],
      aff [0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, -1, 0, 0, -1, -1, 1, 0, 0, 0], aff [0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0,
      1], aff [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0]] }

/-- Closed-cover cell 88 for the fixed row-03 divisor, with 21 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 30, 38, 0, 0, 3, 33]`; `cell88_check` verifies
its explicit-potential certificate. -/
def cell88 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 30, 38, 0, 0, 3, 33] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 1],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, -1],
      aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1]] }

/-- Closed-cover cell 89 for the fixed row-03 divisor, with 22 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 30, 39, 0, 0, 3, 40]`; `cell89_check` verifies
its explicit-potential certificate. -/
def cell89 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 30, 39, 0, 0, 3, 40] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, -1, 0, 0, 0, -1, 0, 1, 0, 0, 0],
      aff [0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, -1],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, -1]] }

/-- Closed-cover cell 90 for the fixed row-03 divisor, with 20 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 30, 35, 0, 0, 3, 42]`; `cell90_check` verifies
its explicit-potential certificate. -/
def cell90 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 30, 35, 0, 0, 3, 42] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, -1, 0, 0, -1, 0, 1, 0, 0, 0],
      aff [0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1]] }

/-- Closed-cover cell 91 for the fixed row-03 divisor, with 23 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 30, 39, 0, 0, 3, 43]`; `cell91_check` verifies
its explicit-potential certificate. -/
def cell91 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 30, 39, 0, 0, 3, 43] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, -1, 0, 0, 0, -1, 0, 1, 0, 0, 0],
      aff [0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0],
      aff [0, 0, 0, -1, 0, 0, 0, -1, -1, 1, 0, 0, 0], aff [0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0,
      1], aff [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0]] }

/-- Closed-cover cell 92 for the fixed row-03 divisor, with 21 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 29, 44, 0, 0, 3, 45]`; `cell92_check` verifies
its explicit-potential certificate. -/
def cell92 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 29, 44, 0, 0, 3, 45] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, 1, 0, 0, 0, 1, -1, -1, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 1, -1, -1, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 1], aff [0, 0, 0, 1, 0, 0, 0, 1, 0, -1, 0, 0, 0],
      aff [0, 0, 0, 0, 1, 0, 0, 1, 0, -1, 0, 0, 0]] }

/-- Closed-cover cell 93 for the fixed row-03 divisor, with 21 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 31, 44, 0, 0, 3, 45]`; `cell93_check` verifies
its explicit-potential certificate. -/
def cell93 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 31, 44, 0, 0, 3, 45] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, 1, 0, 0, 0, 1, -1, -1, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 1, -1, -1, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 1], aff [0, 0, 0, 1, 0, 0, 0, 1, 0, -1, 0, 0, 0],
      aff [0, 0, 0, 0, 1, 0, 0, 1, 0, -1, 0, 0, 0]] }

/-- Closed-cover cell 94 for the fixed row-03 divisor, with 20 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 29, 46, 0, 0, 3, 45]`; `cell94_check` verifies
its explicit-potential certificate. -/
def cell94 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 29, 46, 0, 0, 3, 45] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 1, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 0, 0, 0, -1, 0, 0, -1, 1, 1, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 1], aff [0, 0, 0, 1, 0, 0, 0, 1, 0, -1, 0, 0, 0]] }

/-- Closed-cover cell 95 for the fixed row-03 divisor, with 20 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 31, 46, 0, 0, 3, 45]`; `cell95_check` verifies
its explicit-potential certificate. -/
def cell95 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 31, 46, 0, 0, 3, 45] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 1, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 0, 0, 0, -1, 0, 0, -1, 1, 1, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 1], aff [0, 0, 0, 1, 0, 0, 0, 1, 0, -1, 0, 0, 0]] }

/-- Closed-cover cell 96 for the fixed row-03 divisor, with 21 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 31, 35, 0, 0, 3, 41]`; `cell96_check` verifies
its explicit-potential certificate. -/
def cell96 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 31, 35, 0, 0, 3, 41] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, -1, 0, 0, -1, 0, 1, 0, 0, 0],
      aff [0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, 1, 0, 0, 1, 1, -1, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 1]] }

/-- Closed-cover cell 97 for the fixed row-03 divisor, with 20 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 29, 47, 0, 0, 3, 45]`; `cell97_check` verifies
its explicit-potential certificate. -/
def cell97 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 29, 47, 0, 0, 3, 45] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 1, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 0, 0, -1, 0, 0, 0, -1, 1, 1, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 1], aff [0, 0, 0, 0, 1, 0, 0, 1, 0, -1, 0, 0, 0]] }

/-- Closed-cover cell 98 for the fixed row-03 divisor, with 20 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 31, 47, 0, 0, 3, 45]`; `cell98_check` verifies
its explicit-potential certificate. -/
def cell98 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 31, 47, 0, 0, 3, 45] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 1, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 0, 0, -1, 0, 0, 0, -1, 1, 1, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 1], aff [0, 0, 0, 0, 1, 0, 0, 1, 0, -1, 0, 0, 0]] }

/-- Closed-cover cell 99 for the fixed row-03 divisor, with 21 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 29, 39, 0, 0, 3, 48]`; `cell99_check` verifies
its explicit-potential certificate. -/
def cell99 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 29, 39, 0, 0, 3, 48] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, -1, 0, 0, 0, -1, 0, 1, 0, 0, 0],
      aff [0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 1, 0, 0, 0, 1, 1, -1, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 1]] }

/-- Closed-cover cell 100 for the fixed row-03 divisor, with 21 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 31, 39, 0, 0, 3, 48]`; `cell100_check` verifies
its explicit-potential certificate. -/
def cell100 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 31, 39, 0, 0, 3, 48] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, -1, 0, 0, 0, -1, 0, 1, 0, 0, 0],
      aff [0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 1, 0, 0, 0, 1, 1, -1, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 1]] }

/-- Closed-cover cell 101 for the fixed row-03 divisor, with 21 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 30, 44, 0, 0, 3, 45]`; `cell101_check` verifies
its explicit-potential certificate. -/
def cell101 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 30, 44, 0, 0, 3, 45] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, 1, 0, 0, 0, 1, -1, -1, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 1, -1, -1, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 1], aff [0, 0, 0, 1, 0, 0, 0, 1, 0, -1, 0, 0, 0],
      aff [0, 0, 0, 0, 1, 0, 0, 1, 0, -1, 0, 0, 0]] }

/-- Closed-cover cell 102 for the fixed row-03 divisor, with 20 affine cone constraints. Anchors
zero through seven use witness indices `[0, 0, 30, 47, 0, 0, 3, 45]`; `cell102_check` verifies
its explicit-potential certificate. -/
def cell102 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 30, 47, 0, 0, 3, 45] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 1, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 0, 0, -1, 0, 0, 0, -1, 1, 1, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 1], aff [0, 0, 0, 0, 1, 0, 0, 1, 0, -1, 0, 0, 0]] }

/-- Cone 103 of the fixed row-03 degree-four divisor cover, using anchor-witness indices `0, 0,
30, 39, 0, 0, 3, 48` and the listed affine inequalities. -/
def cell103 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 30, 39, 0, 0, 3, 48] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, -1, 0, 0, 0, -1, 0, 1, 0, 0, 0],
      aff [0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 1, 0, 0, 0, 1, 1, -1, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 1]] }

/-- Cone 104 of the fixed row-03 degree-four divisor cover, using anchor-witness indices `0, 0,
31, 39, 0, 0, 3, 49` and the listed affine inequalities. -/
def cell104 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 31, 39, 0, 0, 3, 49] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, -1, 0, 0, 0, -1, 0, 1, 0, 0, 0],
      aff [0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1]] }

/-- Cone 105 of the fixed row-03 degree-four divisor cover, using anchor-witness indices `0, 0,
30, 35, 0, 0, 3, 41` and the listed affine inequalities. -/
def cell105 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 30, 35, 0, 0, 3, 41] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, -1, 0, 0, -1, 0, 1, 0, 0, 0],
      aff [0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, 1, 0, 0, 1, 1, -1, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 1]] }

/-- Cone 106 of the fixed row-03 degree-four divisor cover, using anchor-witness indices `0, 0,
30, 46, 0, 0, 3, 45` and the listed affine inequalities. -/
def cell106 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 30, 46, 0, 0, 3, 45] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 1, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 0, 0, 0, -1, 0, 0, -1, 1, 1, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 1], aff [0, 0, 0, 1, 0, 0, 0, 1, 0, -1, 0, 0, 0]] }

/-- Cone 107 of the fixed row-03 degree-four divisor cover, using anchor-witness indices `0, 0,
30, 39, 0, 0, 3, 49` and the listed affine inequalities. -/
def cell107 : CoordinateCell row03Core :=
  { divisor := rowDivisor
    witness := fun anchor =>
      witnesses.getD
        (([0, 0, 30, 39, 0, 0, 3, 49] : List Nat).getD anchor.val 0) defaultWitness
    cone := [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      aff [0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      aff [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0], aff [0, 0, 0, -1, 0, 0, 0, -1, 0, 1, 0, 0, 0],
      aff [0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1]] }

/-- The 108 coordinate cells used by the independent row-03 cover replay; each carries the fixed
degree-four divisor and its anchor witnesses. -/
def cells : List (CoordinateCell row03Core) := original_binders%
  [cell0, cell1, cell2, cell3, cell4, cell5, cell6, cell7, cell8, cell9, cell10, cell11, cell12,
  cell13, cell14, cell15, cell16, cell17, cell18, cell19, cell20, cell21, cell22, cell23, cell24,
  cell25, cell26, cell27, cell28, cell29, cell30, cell31, cell32, cell33, cell34, cell35, cell36,
  cell37, cell38, cell39, cell40, cell41, cell42, cell43, cell44, cell45, cell46, cell47, cell48,
  cell49, cell50, cell51, cell52, cell53, cell54, cell55, cell56, cell57, cell58, cell59, cell60,
  cell61, cell62, cell63, cell64, cell65, cell66, cell67, cell68, cell69, cell70, cell71, cell72,
  cell73, cell74, cell75, cell76, cell77, cell78, cell79, cell80, cell81, cell82, cell83, cell84,
  cell85, cell86, cell87, cell88, cell89, cell90, cell91, cell92, cell93, cell94, cell95, cell96,
  cell97, cell98, cell99, cell100, cell101, cell102, cell103, cell104, cell105, cell106, cell107]

/-- The twelve coordinate nonnegativity inequalities defining the ambient cone of allowed row-03
edge lengths. -/
def base : List (ExplicitPotential.AffineForm 12) :=
  [aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0,
  0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0,
  0, 1, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0,
  1, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
  0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
  0], aff [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

/-- The shared affine forms whose signs split the row-03 length cone in the compact cover tree. -/
def splitForms : List (ExplicitPotential.AffineForm 12) := original_binders%
  [aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0], aff
  [0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0,
  0, 0, 0, 0, 0, 1, 0, -1, 0, 0, -1], aff [0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0,
  1, 0, 0, 0, 0, -1, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, -1,
  1, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1], aff [0, -1, 1, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0], aff [0, 0, -1, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 0, -1, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1], aff [0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, 1, 0, 0, 0, -1, 0,
  0, 0, 0], aff [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, 0, -1, 0, 1, 0, 0,
  0], aff [0, 1, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  aff [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1], aff [0, 1, 0, 0, 0, 0, -1, -1, 0, 1, 0, 0, 0], aff
  [0, 1, 0, 0, 0, 0, 1, -1, 0, 1, 0, 0, 0], aff [0, 0, -1, 0, 0, 0, -1, 1, 0, -1, 0, 0, 0], aff [0,
  1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0], aff [0, -1, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, -1,
  0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0], aff [0, -1, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, -1], aff [0, 0, 0, 1, 0, 0,
  0, 0, -1, 0, 0, 0, -1], aff [0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, -1], aff [0, 0, 0, 1, 0, 0, 0,
  0, 0, 0, 0, 0, -1], aff [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, -1], aff [0, 0, 0, 1, 0, 0, 0, 1, -1,
  -1, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 1, -1, -1, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 1, 0, -1,
  0, 0, 0], aff [0, 0, 0, 1, 0, 0, 0, 1, 0, -1, 0, 0, 0], aff [0, 0, 0, 1, 0, 0, 0, 1, 1, -1, 0, 0,
  0], aff [0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 1], aff [0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 1],
  aff [0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1], aff [0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0], aff
  [0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0], aff [0,
  -1, 0, 0, 0, 0, -1, 1, 0, -1, 0, 0, 0], aff [0, 0, 0, 0, 0, 0, 1, 1, -1, -1, 0, 0, 0], aff [0, 0,
  0, 0, 0, 0, -1, -1, 1, 1, 0, 0, 0], aff [0, 0, -1, 0, 0, 0, 1, 1, 0, -1, 0, 0, 0], aff [0, -1, 0,
  0, 0, 0, 1, 1, 0, -1, 0, 0, 0], aff [0, 0, 1, 0, 0, 0, -1, -1, 0, 1, 0, 0, 0], aff [0, -1, 0, 0,
  0, 0, -1, 0, 0, 0, 0, 0, 1], aff [0, 0, 1, 0, 0, 0, 1, -1, 0, 1, 0, 0, 0], aff [0, 0, -1, 0, 0, 0,
  -1, 0, 0, 0, 0, 0, 1], aff [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, 0, 0, 0, 0, -1,
  0, 1, 0, 0, 1], aff [0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], aff [0, 0, 0, 0, 1, 0, 0, 0, 0, 0,
  0, 0, -1], aff [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, -1], aff [0, 0, 0, 0, -1, 0, 0, -1, 0, 1, 0,
  0, 0], aff [0, 0, 0, 0, -1, 0, 0, -1, -1, 1, 0, 0, 0], aff [0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0,
  1], aff [0, 0, 0, -1, 0, 0, 0, -1, 0, 1, 0, 0, 0], aff [0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1],
  aff [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 1], aff [0, 0, 0, -1, 0, 0, 0, -1, -1, 1, 0, 0, 0], aff
  [0, 0, 0, 0, 1, 0, 0, 1, 1, -1, 0, 0, 0], aff [0, 0, 0, 0, -1, 0, 0, -1, 1, 1, 0, 0, 0], aff [0,
  0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1], aff [0, 0, 0, -1, 0, 0, 0, -1, 1, 1, 0, 0, 0]]

/-- A branch of the final row-03 cover assembly, starting at split form 2
and combining the previously verified decision subtrees. -/
def treeAssemblyBranch0 : CompactCellTree :=
  .split 2
    (.split 3
      treePart0
      (.split 4
        (.split 5
          (.split 6
            (.split 7
              treePart1
              treePart2)
            (.split 8
              treePart3
              treePart4))
          (.split 9
            (.split 6
              (.split 10
                treePart5
                (.split 11
                  treePart6
                  treePart7))
              (.split 10
                treePart8
                (.split 11
                  (.split 12
                    treePart9
                    treePart10)
                  treePart11)))
            (.split 13
              (.split 14
                (.split 10
                  treePart12
                  treePart13)
                (.split 15
                  treePart14
                  treePart15))
              (.split 10
                treePart16
                (.split 11
                  (.split 12
                    treePart17
                    treePart18)
                  treePart19)))))
        (.split 6
          (.split 16
            (.split 17
              (.split 14
                treePart20
                treePart21)
              treePart22)
            (.split 18
              treePart23
              treePart24))
          (.split 8
            (.split 16
              treePart25
              treePart26)
            (.split 17
              treePart27
              treePart28)))))
    (.split 6
      (.split 14
        (.split 3
          treePart29
          (.split 4
            (.split 5
              treePart30
              (.split 19
                treePart31
                treePart32))
            (.split 20
              treePart33
              (.split 17
                treePart34
                treePart35))))
        (.split 3
          treePart36
          (.split 4
            (.split 7
              treePart37
              (.split 9
                treePart38
                treePart39))
            (.split 20
              treePart40
              (.split 17
                treePart41
                (.split 21
                  treePart42
                  treePart43))))))
      (.split 8
        (.split 3
          treePart44
          (.split 19
            (.split 4
              (.split 7
                treePart45
                treePart46)
              (.split 20
                treePart47
                treePart48))
            (.split 11
              (.split 16
                treePart49
                (.split 22
                  treePart50
                  treePart51))
              (.split 5
                treePart52
                (.split 10
                  treePart53
                  treePart54)))))
        (.split 3
          treePart55
          (.split 4
            (.split 9
              (.split 5
                treePart56
                treePart57)
              (.split 13
                treePart58
                treePart59))
            (.split 20
              treePart60
              (.split 17
                treePart61
                (.split 21
                  treePart62
                  treePart63)))))))

/-- A branch of the final row-03 cover assembly, starting at split form 4
and combining the previously verified decision subtrees. -/
def treeAssemblyBranch1 : CompactCellTree :=
  .split 4
    (.split 7
      (.split 5
        treePart64
        (.split 23
          (.split 3
            treePart65
            (.split 9
              treePart66
              (.split 10
                (.split 24
                  treePart67
                  treePart68)
                treePart69)))
          (.split 10
            (.split 3
              treePart70
              (.split 9
                treePart71
                (.split 13
                  treePart72
                  treePart73)))
            treePart74)))
      (.split 18
        (.split 19
          treePart75
          (.split 11
            (.split 3
              treePart76
              (.split 14
                treePart77
                treePart78))
            treePart79))
        (.split 25
          (.split 3
            treePart80
            (.split 9
              treePart81
              (.split 13
                treePart82
                treePart83)))
          (.split 26
            (.split 3
              treePart84
              (.split 24
                (.split 27
                  (.split 6
                    treePart85
                    treePart86)
                  treePart87)
                treePart88))
            treePart89))))
    (.split 3
      treePart90
      (.split 6
        (.split 17
          (.split 10
            treePart91
            (.split 11
              treePart92
              treePart93))
          (.split 21
            (.split 14
              treePart94
              treePart95)
            treePart96))
        (.split 16
          (.split 18
            treePart97
            (.split 24
              treePart98
              treePart99))
          (.split 18
            treePart100
            treePart101))))

/-- A branch of the final row-03 cover assembly, starting at split form 1
and combining the previously verified decision subtrees. -/
def treeAssemblyBranch2 : CompactCellTree :=
  .split 1
    treeAssemblyBranch0
    treeAssemblyBranch1

/-- A branch of the final row-03 cover assembly, starting at split form 28
and combining the previously verified decision subtrees. -/
def treeAssemblyBranch3 : CompactCellTree :=
  .split 28
    (.split 23
      (.split 29
        (.split 30
          treePart102
          (.split 26
            treePart103
            treePart104))
        (.split 31
          (.split 8
            treePart105
            treePart106)
          (.split 26
            (.split 32
              treePart107
              treePart108)
            (.split 32
              treePart109
              treePart110))))
      (.split 29
        (.split 30
          treePart111
          treePart112)
        (.split 31
          (.split 8
            treePart113
            treePart114)
          (.split 10
            (.split 32
              treePart115
              treePart116)
            treePart117))))
    (.split 23
      (.split 33
        (.split 34
          treePart118
          (.split 35
            treePart119
            treePart120))
        (.split 36
          (.split 8
            treePart121
            treePart122)
          (.split 37
            (.split 26
              treePart123
              treePart124)
            (.split 8
              treePart125
              treePart126))))
      (.split 34
        (.split 33
          treePart127
          (.split 36
            treePart128
            treePart129))
        (.split 15
          (.split 38
            treePart130
            treePart131)
          (.split 39
            treePart132
            treePart133))))

/-- The complete row-03 closed-cover decision tree, assembling the 134 checked subtrees in order
and starting with split form zero. Its leaves refer to the shared cell and Farkas-receipt
tables. -/
def tree : CompactCellTree :=
  .split 0
    treeAssemblyBranch2
    treeAssemblyBranch3

end AtanasovRanganathan.GenusFiveRow03FixedCover
