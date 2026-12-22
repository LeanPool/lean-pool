/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Kepler.Nli.RestCompact.ConcavCerts0 — RIBCYXU V4 orbits 0000, 0001, 0011.

Zero-Mathlib pure-`Nat` `AA1` explicit `SplitTree` certificate shard (zero wasted internal evals).
Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/
module

public import LeanPool.Kepler.Nli.Certs.RestCompact.ConcavAA1Core

@[expose] public section

namespace Kepler.Nli.RestCompact.ConcavCerts0

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 vec6)
open Kepler.Nli.RestCompact.ConcavAA1


/-- Exact rational parameter for certificate replay for upstream entry `qG1`. -/
def qG1 : QR := ⟨1, 0⟩
/-- Exact rational parameter for certificate replay for upstream entry `q0`. -/
def q0 : QR := ⟨0, 0⟩
/-- Coordinate mask for the linear cutoff factors in the interval evaluator for upstream entry
`ribLm`. -/
def ribLm : Fin 6 → Bool := vec6 true true true true true true
/-- Target coefficients and coordinate mask for the concavity certificate for upstream entry
`ribCfg`. -/
def ribCfg : ConcavAA1Cfg := packConcavAA1Cfg qG1 ribLm q0 q0
/-- Coordinate mask for the linear cutoff factors in the interval evaluator for upstream entry
`iyoLm`. -/
def iyoLm : Fin 6 → Bool := vec6 false true true true true true
/-- Target coefficients and coordinate mask for the concavity certificate for upstream entry
`iyoCfg`. -/
def iyoCfg : ConcavAA1Cfg := packConcavAA1Cfg qG1 iyoLm q0 q0

/-- Subdivision and leaf certificates for the interval checker for upstream entry
`rib_0000_0000_t`. -/
noncomputable def rib_0000_0000_t : SplitTree :=
  (.node 4 ⟨27897, 12499⟩ (.node 4 ⟨52897, 24999⟩ (.node 1 ⟨27897, 12499⟩ .leaf .leaf) (.node 1
    ⟨27897, 12499⟩ .leaf .leaf)) (.node 1 ⟨27897, 12499⟩ (.node 4 ⟨58691, 24999⟩ .leaf .leaf)
    .leaf))
theorem rib_0000_0000 : checkD2Slot1Tree ribCfg ribLm 1 rib_0000_0000_t ⟨vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨52897, 24999⟩ ⟨15397, 6249⟩ ⟨52897, 24999⟩ ⟨52897, 24999⟩ ⟨15397, 6249⟩ ⟨52897, 24999⟩⟩ = true := by decide +kernel  -- 7 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`rib_0000_0001_t`. -/
noncomputable def rib_0000_0001_t : SplitTree :=
  (.node 4 ⟨27897, 12499⟩ (.node 4 ⟨52897, 24999⟩ (.node 1 ⟨27897, 12499⟩ .leaf .leaf) (.node 1
    ⟨27897, 12499⟩ .leaf .leaf)) (.node 1 ⟨27897, 12499⟩ (.node 1 ⟨52897, 24999⟩ .leaf .leaf)
    .leaf))
theorem rib_0000_0001 : checkD2Slot1Tree ribCfg ribLm 1 rib_0000_0001_t ⟨vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨52897, 24999⟩, vec6 ⟨52897, 24999⟩ ⟨15397, 6249⟩ ⟨52897, 24999⟩ ⟨52897, 24999⟩ ⟨15397, 6249⟩ ⟨27897, 12499⟩⟩ = true := by decide +kernel  -- 7 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`rib_0000_0011_t`. -/
noncomputable def rib_0000_0011_t : SplitTree :=
  (.node 4 ⟨27897, 12499⟩ (.node 1 ⟨27897, 12499⟩ (.node 4 ⟨52897, 24999⟩ .leaf .leaf) .leaf) (.node
    1 ⟨27897, 12499⟩ (.node 1 ⟨52897, 24999⟩ .leaf .leaf) .leaf))
theorem rib_0000_0011 : checkD2Slot1Tree ribCfg ribLm 1 rib_0000_0011_t ⟨vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨52897, 24999⟩ ⟨2, 0⟩ ⟨52897, 24999⟩, vec6 ⟨52897, 24999⟩ ⟨15397, 6249⟩ ⟨52897, 24999⟩ ⟨27897, 12499⟩ ⟨15397, 6249⟩ ⟨27897, 12499⟩⟩ = true := by decide +kernel  -- 6 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`rib_0000_0101_t`. -/
noncomputable def rib_0000_0101_t : SplitTree :=
  (.node 4 ⟨27897, 12499⟩ (.node 4 ⟨52897, 24999⟩ (.node 1 ⟨27897, 12499⟩ .leaf .leaf) (.node 1
    ⟨27897, 12499⟩ .leaf .leaf)) (.node 1 ⟨27897, 12499⟩ (.node 1 ⟨52897, 24999⟩ .leaf .leaf)
    .leaf))
theorem rib_0000_0101 : checkD2Slot1Tree ribCfg ribLm 1 rib_0000_0101_t ⟨vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨52897, 24999⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨52897, 24999⟩, vec6 ⟨52897, 24999⟩ ⟨15397, 6249⟩ ⟨27897, 12499⟩ ⟨52897, 24999⟩ ⟨15397, 6249⟩ ⟨27897, 12499⟩⟩ = true := by decide +kernel  -- 7 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`rib_0000_0110_t`. -/
noncomputable def rib_0000_0110_t : SplitTree :=
  (.node 4 ⟨27897, 12499⟩ (.node 4 ⟨52897, 24999⟩ (.node 1 ⟨27897, 12499⟩ .leaf .leaf) (.node 1
    ⟨27897, 12499⟩ .leaf .leaf)) (.node 1 ⟨27897, 12499⟩ (.node 1 ⟨52897, 24999⟩ .leaf .leaf)
    .leaf))
theorem rib_0000_0110 : checkD2Slot1Tree ribCfg ribLm 1 rib_0000_0110_t ⟨vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨52897, 24999⟩ ⟨52897, 24999⟩ ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨52897, 24999⟩ ⟨15397, 6249⟩ ⟨27897, 12499⟩ ⟨27897, 12499⟩ ⟨15397, 6249⟩ ⟨52897, 24999⟩⟩ = true := by decide +kernel  -- 7 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`rib_0000_0111_t`. -/
noncomputable def rib_0000_0111_t : SplitTree :=
  (.node 4 ⟨27897, 12499⟩ (.node 1 ⟨27897, 12499⟩ (.node 4 ⟨52897, 24999⟩ .leaf .leaf) .leaf) (.node
    1 ⟨27897, 12499⟩ .leaf .leaf))
theorem rib_0000_0111 : checkD2Slot1Tree ribCfg ribLm 1 rib_0000_0111_t ⟨vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨52897, 24999⟩ ⟨52897, 24999⟩ ⟨2, 0⟩ ⟨52897, 24999⟩, vec6 ⟨52897, 24999⟩ ⟨15397, 6249⟩ ⟨27897, 12499⟩ ⟨27897, 12499⟩ ⟨15397, 6249⟩ ⟨27897, 12499⟩⟩ = true := by decide +kernel  -- 5 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`rib_0000_1111_t`. -/
noncomputable def rib_0000_1111_t : SplitTree :=
  (.node 4 ⟨27897, 12499⟩ (.node 4 ⟨52897, 24999⟩ (.node 1 ⟨27897, 12499⟩ .leaf .leaf) (.node 1
    ⟨27897, 12499⟩ .leaf .leaf)) (.node 1 ⟨27897, 12499⟩ .leaf .leaf))
theorem rib_0000_1111 : checkD2Slot1Tree ribCfg ribLm 1 rib_0000_1111_t ⟨vec6 ⟨52897, 24999⟩ ⟨2, 0⟩ ⟨52897, 24999⟩ ⟨52897, 24999⟩ ⟨2, 0⟩ ⟨52897, 24999⟩, vec6 ⟨27897, 12499⟩ ⟨15397, 6249⟩ ⟨27897, 12499⟩ ⟨27897, 12499⟩ ⟨15397, 6249⟩ ⟨27897, 12499⟩⟩ = true := by decide +kernel  -- 6 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry `rib_0001_t`. -/
noncomputable def rib_0001_t : SplitTree :=
  (.node 4 ⟨27897, 12499⟩ (.node 1 ⟨27897, 12499⟩ (.node 4 ⟨52897, 24999⟩ (.node 3 ⟨52897, 24999⟩
    (.node 4 ⟨102897, 49999⟩ (.node 1 ⟨52897, 24999⟩ (.node 1 ⟨102897, 49999⟩ (.node 0 ⟨52897,
    24999⟩ .leaf .leaf) .leaf) (.node 1 ⟨108691, 49999⟩ .leaf .leaf)) (.node 1 ⟨52897, 24999⟩ (.node
    1 ⟨102897, 49999⟩ (.node 0 ⟨52897, 24999⟩ .leaf .leaf) .leaf) (.node 1 ⟨108691, 49999⟩ .leaf
    .leaf))) (.node 4 ⟨102897, 49999⟩ (.node 1 ⟨52897, 24999⟩ (.node 1 ⟨102897, 49999⟩ (.node 4
    ⟨202897, 99999⟩ .leaf .leaf) .leaf) (.node 1 ⟨108691, 49999⟩ .leaf .leaf)) (.node 1 ⟨52897,
    24999⟩ (.node 1 ⟨102897, 49999⟩ .leaf .leaf) (.node 1 ⟨108691, 49999⟩ .leaf .leaf)))) (.node 3
    ⟨52897, 24999⟩ (.node 1 ⟨52897, 24999⟩ (.node 4 ⟨108691, 49999⟩ (.node 1 ⟨102897, 49999⟩ (.node
    0 ⟨52897, 24999⟩ .leaf .leaf) .leaf) (.node 1 ⟨102897, 49999⟩ .leaf .leaf)) (.node 4 ⟨108691,
    49999⟩ (.node 1 ⟨108691, 49999⟩ .leaf .leaf) (.node 1 ⟨108691, 49999⟩ .leaf .leaf))) (.node 1
    ⟨52897, 24999⟩ (.node 4 ⟨108691, 49999⟩ (.node 1 ⟨102897, 49999⟩ .leaf .leaf) (.node 1 ⟨102897,
    49999⟩ .leaf .leaf)) (.node 4 ⟨108691, 49999⟩ .leaf .leaf)))) (.node 4 ⟨52897, 24999⟩ (.node 3
    ⟨52897, 24999⟩ (.node 4 ⟨102897, 49999⟩ (.node 1 ⟨58691, 24999⟩ .leaf .leaf) (.node 1 ⟨58691,
    24999⟩ .leaf .leaf)) (.node 4 ⟨102897, 49999⟩ (.node 1 ⟨58691, 24999⟩ .leaf .leaf) (.node 1
    ⟨58691, 24999⟩ .leaf .leaf))) (.node 3 ⟨52897, 24999⟩ (.node 1 ⟨58691, 24999⟩ (.node 4 ⟨108691,
    49999⟩ .leaf .leaf) .leaf) (.node 1 ⟨58691, 24999⟩ .leaf .leaf)))) (.node 1 ⟨27897, 12499⟩
    (.node 4 ⟨58691, 24999⟩ (.node 3 ⟨52897, 24999⟩ (.node 1 ⟨52897, 24999⟩ (.node 4 ⟨22897, 9999⟩
    (.node 1 ⟨102897, 49999⟩ .leaf .leaf) (.node 1 ⟨102897, 49999⟩ .leaf .leaf)) (.node 4 ⟨22897,
    9999⟩ .leaf .leaf)) (.node 1 ⟨52897, 24999⟩ (.node 4 ⟨22897, 9999⟩ (.node 1 ⟨102897, 49999⟩
    .leaf .leaf) (.node 1 ⟨102897, 49999⟩ .leaf .leaf)) (.node 4 ⟨22897, 9999⟩ .leaf .leaf))) (.node
    3 ⟨52897, 24999⟩ (.node 1 ⟨52897, 24999⟩ (.node 1 ⟨102897, 49999⟩ .leaf .leaf) (.node 4 ⟨120279,
    49999⟩ .leaf .leaf)) (.node 1 ⟨52897, 24999⟩ (.node 4 ⟨120279, 49999⟩ (.node 1 ⟨102897, 49999⟩
    .leaf .leaf) (.node 1 ⟨102897, 49999⟩ .leaf .leaf)) .leaf))) (.node 4 ⟨58691, 24999⟩ (.node 3
    ⟨52897, 24999⟩ (.node 1 ⟨58691, 24999⟩ .leaf .leaf) (.node 1 ⟨58691, 24999⟩ .leaf .leaf)) (.node
    3 ⟨52897, 24999⟩ (.node 1 ⟨58691, 24999⟩ .leaf .leaf) (.node 1 ⟨58691, 24999⟩ .leaf .leaf)))))
theorem rib_0001 : checkD2Slot1Tree ribCfg ribLm 1 rib_0001_t ⟨vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨27897, 12499⟩, vec6 ⟨27897, 12499⟩ ⟨15397, 6249⟩ ⟨27897, 12499⟩ ⟨27897, 12499⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 76 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry `rib_0011_t`. -/
noncomputable def rib_0011_t : SplitTree :=
  (.node 4 ⟨27897, 12499⟩ (.node 1 ⟨27897, 12499⟩ (.node 4 ⟨52897, 24999⟩ (.node 4 ⟨102897, 49999⟩
    (.node 1 ⟨52897, 24999⟩ (.node 5 ⟨58691, 24999⟩ (.node 1 ⟨102897, 49999⟩ .leaf .leaf) (.node 3
    ⟨58691, 24999⟩ .leaf .leaf)) (.node 1 ⟨108691, 49999⟩ (.node 5 ⟨58691, 24999⟩ .leaf .leaf)
    .leaf)) (.node 1 ⟨52897, 24999⟩ (.node 1 ⟨102897, 49999⟩ (.node 5 ⟨58691, 24999⟩ .leaf .leaf)
    (.node 5 ⟨58691, 24999⟩ .leaf .leaf)) (.node 1 ⟨108691, 49999⟩ (.node 5 ⟨58691, 24999⟩ .leaf
    .leaf) .leaf))) (.node 4 ⟨108691, 49999⟩ (.node 1 ⟨52897, 24999⟩ (.node 1 ⟨102897, 49999⟩ (.node
    5 ⟨58691, 24999⟩ .leaf .leaf) (.node 5 ⟨58691, 24999⟩ .leaf .leaf)) (.node 1 ⟨108691, 49999⟩
    .leaf .leaf)) (.node 1 ⟨52897, 24999⟩ (.node 1 ⟨102897, 49999⟩ (.node 5 ⟨58691, 24999⟩ .leaf
    .leaf) (.node 5 ⟨58691, 24999⟩ .leaf .leaf)) (.node 1 ⟨108691, 49999⟩ .leaf .leaf)))) (.node 4
    ⟨52897, 24999⟩ (.node 4 ⟨102897, 49999⟩ (.node 1 ⟨58691, 24999⟩ (.node 1 ⟨22897, 9999⟩ .leaf
    .leaf) .leaf) (.node 1 ⟨58691, 24999⟩ (.node 1 ⟨22897, 9999⟩ .leaf .leaf) .leaf)) (.node 4
    ⟨108691, 49999⟩ (.node 1 ⟨58691, 24999⟩ (.node 1 ⟨22897, 9999⟩ .leaf .leaf) .leaf) (.node 1
    ⟨58691, 24999⟩ (.node 1 ⟨22897, 9999⟩ .leaf .leaf) .leaf)))) (.node 1 ⟨27897, 12499⟩ (.node 4
    ⟨58691, 24999⟩ (.node 1 ⟨52897, 24999⟩ (.node 4 ⟨22897, 9999⟩ (.node 1 ⟨102897, 49999⟩ (.node 5
    ⟨58691, 24999⟩ .leaf .leaf) (.node 5 ⟨58691, 24999⟩ .leaf .leaf)) (.node 1 ⟨102897, 49999⟩
    (.node 5 ⟨58691, 24999⟩ .leaf .leaf) .leaf)) (.node 4 ⟨22897, 9999⟩ (.node 1 ⟨108691, 49999⟩
    .leaf .leaf) (.node 1 ⟨108691, 49999⟩ .leaf .leaf))) (.node 1 ⟨52897, 24999⟩ (.node 4 ⟨120279,
    49999⟩ (.node 1 ⟨102897, 49999⟩ (.node 5 ⟨58691, 24999⟩ .leaf .leaf) .leaf) (.node 1 ⟨102897,
    49999⟩ (.node 5 ⟨58691, 24999⟩ .leaf .leaf) .leaf)) (.node 4 ⟨120279, 49999⟩ (.node 1 ⟨108691,
    49999⟩ .leaf .leaf) (.node 1 ⟨108691, 49999⟩ .leaf .leaf)))) (.node 4 ⟨58691, 24999⟩ (.node 1
    ⟨58691, 24999⟩ (.node 4 ⟨22897, 9999⟩ (.node 1 ⟨22897, 9999⟩ .leaf .leaf) .leaf) (.node 4
    ⟨22897, 9999⟩ .leaf .leaf)) (.node 1 ⟨58691, 24999⟩ (.node 4 ⟨120279, 49999⟩ .leaf .leaf)
    .leaf))))
theorem rib_0011 : checkD2Slot1Tree ribCfg ribLm 1 rib_0011_t ⟨vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨27897, 12499⟩ ⟨2, 0⟩ ⟨27897, 12499⟩, vec6 ⟨27897, 12499⟩ ⟨15397, 6249⟩ ⟨27897, 12499⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 67 leaves
end Kepler.Nli.RestCompact.ConcavCerts0

namespace Kepler.Nli.RestCompact.ConcavCerts1

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 vec6)
open Kepler.Nli.RestCompact.ConcavAA1


/-- Exact rational parameter for certificate replay for upstream entry `qG1`. -/
def qG1 : QR := ⟨1, 0⟩
/-- Exact rational parameter for certificate replay for upstream entry `q0`. -/
def q0 : QR := ⟨0, 0⟩
/-- Coordinate mask for the linear cutoff factors in the interval evaluator for upstream entry
`ribLm`. -/
def ribLm : Fin 6 → Bool := vec6 true true true true true true
/-- Target coefficients and coordinate mask for the concavity certificate for upstream entry
`ribCfg`. -/
def ribCfg : ConcavAA1Cfg := packConcavAA1Cfg qG1 ribLm q0 q0
/-- Coordinate mask for the linear cutoff factors in the interval evaluator for upstream entry
`iyoLm`. -/
def iyoLm : Fin 6 → Bool := vec6 false true true true true true
/-- Target coefficients and coordinate mask for the concavity certificate for upstream entry
`iyoCfg`. -/
def iyoCfg : ConcavAA1Cfg := packConcavAA1Cfg qG1 iyoLm q0 q0

/-- Subdivision and leaf certificates for the interval checker for upstream entry `rib_0101_t`. -/
noncomputable def rib_0101_t : SplitTree :=
  (.node 4 ⟨27897, 12499⟩ (.node 1 ⟨27897, 12499⟩ (.node 4 ⟨52897, 24999⟩ (.node 0 ⟨52897, 24999⟩
    (.node 1 ⟨52897, 24999⟩ (.node 3 ⟨52897, 24999⟩ (.node 4 ⟨102897, 49999⟩ (.node 1 ⟨102897,
    49999⟩ (.node 5 ⟨58691, 24999⟩ .leaf .leaf) .leaf) (.node 1 ⟨102897, 49999⟩ (.node 5 ⟨58691,
    24999⟩ .leaf .leaf) .leaf)) (.node 4 ⟨102897, 49999⟩ (.node 1 ⟨102897, 49999⟩ .leaf .leaf)
    (.node 1 ⟨102897, 49999⟩ .leaf .leaf))) (.node 4 ⟨102897, 49999⟩ (.node 1 ⟨108691, 49999⟩ (.node
    3 ⟨52897, 24999⟩ .leaf .leaf) .leaf) (.node 1 ⟨108691, 49999⟩ .leaf .leaf))) (.node 1 ⟨52897,
    24999⟩ (.node 4 ⟨102897, 49999⟩ (.node 1 ⟨102897, 49999⟩ (.node 3 ⟨52897, 24999⟩ .leaf .leaf)
    (.node 3 ⟨52897, 24999⟩ .leaf .leaf)) (.node 1 ⟨102897, 49999⟩ (.node 3 ⟨52897, 24999⟩ .leaf
    .leaf) (.node 3 ⟨52897, 24999⟩ .leaf .leaf))) (.node 4 ⟨102897, 49999⟩ (.node 1 ⟨108691, 49999⟩
    .leaf .leaf) (.node 1 ⟨108691, 49999⟩ .leaf .leaf)))) (.node 0 ⟨52897, 24999⟩ (.node 1 ⟨52897,
    24999⟩ (.node 4 ⟨108691, 49999⟩ (.node 1 ⟨102897, 49999⟩ (.node 3 ⟨52897, 24999⟩ .leaf .leaf)
    (.node 3 ⟨52897, 24999⟩ .leaf .leaf)) (.node 1 ⟨102897, 49999⟩ (.node 3 ⟨52897, 24999⟩ .leaf
    .leaf) (.node 3 ⟨52897, 24999⟩ .leaf .leaf))) (.node 4 ⟨108691, 49999⟩ (.node 1 ⟨108691, 49999⟩
    .leaf .leaf) (.node 1 ⟨108691, 49999⟩ .leaf .leaf))) (.node 1 ⟨52897, 24999⟩ (.node 4 ⟨108691,
    49999⟩ (.node 1 ⟨102897, 49999⟩ (.node 3 ⟨52897, 24999⟩ .leaf .leaf) .leaf) (.node 1 ⟨102897,
    49999⟩ (.node 3 ⟨52897, 24999⟩ .leaf .leaf) .leaf)) (.node 4 ⟨108691, 49999⟩ (.node 1 ⟨108691,
    49999⟩ .leaf .leaf) (.node 1 ⟨108691, 49999⟩ .leaf .leaf))))) (.node 4 ⟨52897, 24999⟩ (.node 0
    ⟨52897, 24999⟩ (.node 1 ⟨58691, 24999⟩ (.node 4 ⟨102897, 49999⟩ (.node 1 ⟨22897, 9999⟩ .leaf
    .leaf) .leaf) .leaf) (.node 1 ⟨58691, 24999⟩ (.node 4 ⟨102897, 49999⟩ .leaf .leaf) .leaf))
    (.node 0 ⟨52897, 24999⟩ (.node 1 ⟨58691, 24999⟩ (.node 4 ⟨108691, 49999⟩ .leaf .leaf) .leaf)
    (.node 1 ⟨58691, 24999⟩ .leaf .leaf)))) (.node 1 ⟨27897, 12499⟩ (.node 4 ⟨58691, 24999⟩ (.node 0
    ⟨52897, 24999⟩ (.node 1 ⟨52897, 24999⟩ (.node 1 ⟨102897, 49999⟩ (.node 4 ⟨22897, 9999⟩ (.node 3
    ⟨52897, 24999⟩ .leaf .leaf) (.node 3 ⟨52897, 24999⟩ .leaf .leaf)) (.node 4 ⟨22897, 9999⟩ .leaf
    .leaf)) (.node 4 ⟨22897, 9999⟩ (.node 1 ⟨108691, 49999⟩ .leaf .leaf) (.node 1 ⟨108691, 49999⟩
    .leaf .leaf))) (.node 1 ⟨52897, 24999⟩ (.node 1 ⟨102897, 49999⟩ (.node 4 ⟨22897, 9999⟩ (.node 3
    ⟨52897, 24999⟩ .leaf .leaf) .leaf) .leaf) (.node 4 ⟨22897, 9999⟩ .leaf .leaf))) (.node 0 ⟨52897,
    24999⟩ (.node 1 ⟨52897, 24999⟩ (.node 1 ⟨102897, 49999⟩ (.node 4 ⟨120279, 49999⟩ (.node 3
    ⟨52897, 24999⟩ .leaf .leaf) .leaf) .leaf) (.node 1 ⟨108691, 49999⟩ .leaf .leaf)) (.node 1
    ⟨52897, 24999⟩ (.node 1 ⟨102897, 49999⟩ (.node 4 ⟨120279, 49999⟩ .leaf .leaf) .leaf) (.node 1
    ⟨108691, 49999⟩ .leaf .leaf)))) (.node 4 ⟨58691, 24999⟩ (.node 0 ⟨52897, 24999⟩ (.node 1 ⟨58691,
    24999⟩ .leaf .leaf) (.node 1 ⟨58691, 24999⟩ .leaf .leaf)) (.node 1 ⟨58691, 24999⟩ (.node 4
    ⟨120279, 49999⟩ (.node 1 ⟨22897, 9999⟩ .leaf .leaf) (.node 1 ⟨22897, 9999⟩ .leaf .leaf)) (.node
    4 ⟨120279, 49999⟩ .leaf .leaf)))))
theorem rib_0101 : checkD2Slot1Tree ribCfg ribLm 1 rib_0101_t ⟨vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨27897, 12499⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨27897, 12499⟩, vec6 ⟨27897, 12499⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨27897, 12499⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 98 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry `rib_0110_t`. -/
noncomputable def rib_0110_t : SplitTree :=
  (.node 4 ⟨27897, 12499⟩ (.node 1 ⟨27897, 12499⟩ (.node 4 ⟨52897, 24999⟩ (.node 4 ⟨102897, 49999⟩
    (.node 0 ⟨52897, 24999⟩ (.node 1 ⟨52897, 24999⟩ (.node 1 ⟨102897, 49999⟩ .leaf .leaf) .leaf)
    (.node 1 ⟨52897, 24999⟩ (.node 1 ⟨102897, 49999⟩ .leaf .leaf) .leaf)) (.node 0 ⟨52897, 24999⟩
    (.node 1 ⟨52897, 24999⟩ (.node 1 ⟨102897, 49999⟩ .leaf .leaf) .leaf) (.node 1 ⟨52897, 24999⟩
    (.node 1 ⟨102897, 49999⟩ .leaf .leaf) .leaf))) (.node 4 ⟨108691, 49999⟩ (.node 1 ⟨52897, 24999⟩
    (.node 1 ⟨102897, 49999⟩ (.node 4 ⟨42897, 19999⟩ (.node 1 ⟨202897, 99999⟩ (.node 2 ⟨58691,
    24999⟩ .leaf .leaf) (.node 2 ⟨58691, 24999⟩ .leaf .leaf)) (.node 1 ⟨202897, 99999⟩ (.node 2
    ⟨58691, 24999⟩ .leaf .leaf) (.node 2 ⟨58691, 24999⟩ .leaf .leaf))) (.node 4 ⟨42897, 19999⟩
    (.node 1 ⟨208691, 99999⟩ .leaf .leaf) (.node 1 ⟨208691, 99999⟩ .leaf .leaf))) (.node 1 ⟨108691,
    49999⟩ (.node 4 ⟨42897, 19999⟩ .leaf .leaf) .leaf)) (.node 1 ⟨52897, 24999⟩ (.node 1 ⟨102897,
    49999⟩ (.node 4 ⟨220279, 99999⟩ (.node 1 ⟨202897, 99999⟩ (.node 2 ⟨58691, 24999⟩ .leaf .leaf)
    (.node 2 ⟨58691, 24999⟩ .leaf .leaf)) (.node 1 ⟨202897, 99999⟩ (.node 2 ⟨58691, 24999⟩ .leaf
    .leaf) .leaf)) (.node 4 ⟨220279, 99999⟩ (.node 1 ⟨208691, 99999⟩ .leaf .leaf) (.node 1 ⟨208691,
    99999⟩ .leaf .leaf))) (.node 1 ⟨108691, 49999⟩ (.node 4 ⟨220279, 99999⟩ .leaf .leaf) .leaf))))
    (.node 4 ⟨52897, 24999⟩ (.node 4 ⟨102897, 49999⟩ (.node 0 ⟨52897, 24999⟩ (.node 1 ⟨58691, 24999⟩
    .leaf .leaf) (.node 1 ⟨58691, 24999⟩ .leaf .leaf)) (.node 0 ⟨52897, 24999⟩ (.node 1 ⟨58691,
    24999⟩ .leaf .leaf) (.node 1 ⟨58691, 24999⟩ .leaf .leaf))) (.node 4 ⟨108691, 49999⟩ (.node 1
    ⟨58691, 24999⟩ (.node 1 ⟨22897, 9999⟩ .leaf .leaf) .leaf) (.node 1 ⟨58691, 24999⟩ (.node 1
    ⟨22897, 9999⟩ .leaf .leaf) .leaf)))) (.node 1 ⟨27897, 12499⟩ (.node 4 ⟨58691, 24999⟩ (.node 4
    ⟨22897, 9999⟩ (.node 1 ⟨52897, 24999⟩ (.node 1 ⟨102897, 49999⟩ (.node 4 ⟨226073, 99999⟩ (.node 1
    ⟨202897, 99999⟩ (.node 2 ⟨58691, 24999⟩ .leaf .leaf) .leaf) (.node 1 ⟨202897, 99999⟩ (.node 2
    ⟨58691, 24999⟩ .leaf .leaf) .leaf)) (.node 4 ⟨226073, 99999⟩ (.node 1 ⟨208691, 99999⟩ .leaf
    .leaf) (.node 1 ⟨208691, 99999⟩ .leaf .leaf))) (.node 1 ⟨108691, 49999⟩ .leaf .leaf)) (.node 1
    ⟨52897, 24999⟩ (.node 1 ⟨102897, 49999⟩ (.node 4 ⟨231867, 99999⟩ (.node 1 ⟨202897, 99999⟩ .leaf
    .leaf) (.node 1 ⟨202897, 99999⟩ .leaf .leaf)) (.node 4 ⟨231867, 99999⟩ .leaf .leaf)) (.node 1
    ⟨108691, 49999⟩ .leaf .leaf))) (.node 1 ⟨52897, 24999⟩ (.node 4 ⟨120279, 49999⟩ (.node 1
    ⟨102897, 49999⟩ (.node 1 ⟨202897, 99999⟩ (.node 4 ⟨237661, 99999⟩ .leaf .leaf) .leaf) (.node 1
    ⟨208691, 99999⟩ .leaf .leaf)) (.node 1 ⟨102897, 49999⟩ (.node 1 ⟨202897, 99999⟩ .leaf .leaf)
    .leaf)) (.node 4 ⟨120279, 49999⟩ (.node 1 ⟨108691, 49999⟩ .leaf .leaf) (.node 1 ⟨108691, 49999⟩
    .leaf .leaf)))) (.node 4 ⟨58691, 24999⟩ (.node 4 ⟨22897, 9999⟩ (.node 1 ⟨58691, 24999⟩ (.node 1
    ⟨22897, 9999⟩ .leaf .leaf) .leaf) (.node 1 ⟨58691, 24999⟩ (.node 1 ⟨22897, 9999⟩ .leaf .leaf)
    .leaf)) (.node 1 ⟨58691, 24999⟩ (.node 4 ⟨120279, 49999⟩ (.node 1 ⟨22897, 9999⟩ .leaf .leaf)
    (.node 1 ⟨22897, 9999⟩ .leaf .leaf)) (.node 4 ⟨120279, 49999⟩ .leaf .leaf)))))
theorem rib_0110 : checkD2Slot1Tree ribCfg ribLm 1 rib_0110_t ⟨vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨27897, 12499⟩ ⟨27897, 12499⟩ ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨27897, 12499⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨27897, 12499⟩⟩ = true := by decide +kernel  -- 99 leaves
end Kepler.Nli.RestCompact.ConcavCerts1

namespace Kepler.Nli.RestCompact.ConcavCerts2

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 vec6)
open Kepler.Nli.RestCompact.ConcavAA1


/-- Exact rational parameter for certificate replay for upstream entry `qG1`. -/
def qG1 : QR := ⟨1, 0⟩
/-- Exact rational parameter for certificate replay for upstream entry `q0`. -/
def q0 : QR := ⟨0, 0⟩
/-- Coordinate mask for the linear cutoff factors in the interval evaluator for upstream entry
`ribLm`. -/
def ribLm : Fin 6 → Bool := vec6 true true true true true true
/-- Target coefficients and coordinate mask for the concavity certificate for upstream entry
`ribCfg`. -/
def ribCfg : ConcavAA1Cfg := packConcavAA1Cfg qG1 ribLm q0 q0
/-- Coordinate mask for the linear cutoff factors in the interval evaluator for upstream entry
`iyoLm`. -/
def iyoLm : Fin 6 → Bool := vec6 false true true true true true
/-- Target coefficients and coordinate mask for the concavity certificate for upstream entry
`iyoCfg`. -/
def iyoCfg : ConcavAA1Cfg := packConcavAA1Cfg qG1 iyoLm q0 q0

/-- Subdivision and leaf certificates for the interval checker for upstream entry `rib_0111_t`. -/
noncomputable def rib_0111_t : SplitTree :=
  (.node 4 ⟨27897, 12499⟩ (.node 1 ⟨27897, 12499⟩ (.node 4 ⟨52897, 24999⟩ (.node 4 ⟨102897, 49999⟩
    (.node 1 ⟨52897, 24999⟩ (.node 3 ⟨58691, 24999⟩ (.node 1 ⟨102897, 49999⟩ (.node 0 ⟨52897, 24999⟩
    .leaf .leaf) (.node 4 ⟨202897, 99999⟩ .leaf .leaf)) (.node 1 ⟨102897, 49999⟩ (.node 4 ⟨202897,
    99999⟩ (.node 1 ⟨202897, 99999⟩ .leaf .leaf) (.node 1 ⟨202897, 99999⟩ .leaf .leaf)) .leaf))
    (.node 1 ⟨108691, 49999⟩ (.node 3 ⟨58691, 24999⟩ .leaf .leaf) (.node 3 ⟨58691, 24999⟩ .leaf
    .leaf))) (.node 1 ⟨52897, 24999⟩ (.node 3 ⟨58691, 24999⟩ (.node 1 ⟨102897, 49999⟩ (.node 0
    ⟨52897, 24999⟩ .leaf .leaf) .leaf) (.node 1 ⟨102897, 49999⟩ (.node 4 ⟨208691, 99999⟩ .leaf
    .leaf) .leaf)) (.node 1 ⟨108691, 49999⟩ (.node 3 ⟨58691, 24999⟩ .leaf .leaf) .leaf))) (.node 4
    ⟨108691, 49999⟩ (.node 1 ⟨52897, 24999⟩ (.node 1 ⟨102897, 49999⟩ (.node 3 ⟨58691, 24999⟩ (.node
    4 ⟨42897, 19999⟩ (.node 0 ⟨52897, 24999⟩ .leaf .leaf) .leaf) .leaf) (.node 3 ⟨58691, 24999⟩
    .leaf .leaf)) (.node 1 ⟨108691, 49999⟩ (.node 3 ⟨58691, 24999⟩ .leaf .leaf) .leaf)) (.node 1
    ⟨52897, 24999⟩ (.node 1 ⟨102897, 49999⟩ (.node 3 ⟨58691, 24999⟩ (.node 4 ⟨220279, 99999⟩ .leaf
    .leaf) .leaf) (.node 3 ⟨58691, 24999⟩ .leaf .leaf)) (.node 1 ⟨108691, 49999⟩ (.node 3 ⟨58691,
    24999⟩ .leaf .leaf) .leaf)))) (.node 4 ⟨52897, 24999⟩ (.node 4 ⟨102897, 49999⟩ (.node 1 ⟨58691,
    24999⟩ (.node 1 ⟨22897, 9999⟩ .leaf .leaf) .leaf) (.node 1 ⟨58691, 24999⟩ (.node 1 ⟨22897, 9999⟩
    .leaf .leaf) .leaf)) (.node 4 ⟨108691, 49999⟩ (.node 1 ⟨58691, 24999⟩ (.node 1 ⟨22897, 9999⟩
    .leaf .leaf) .leaf) (.node 1 ⟨58691, 24999⟩ (.node 1 ⟨22897, 9999⟩ .leaf .leaf) .leaf)))) (.node
    1 ⟨27897, 12499⟩ (.node 4 ⟨58691, 24999⟩ (.node 1 ⟨52897, 24999⟩ (.node 4 ⟨22897, 9999⟩ (.node 1
    ⟨102897, 49999⟩ (.node 3 ⟨58691, 24999⟩ .leaf .leaf) (.node 3 ⟨58691, 24999⟩ .leaf .leaf))
    (.node 1 ⟨102897, 49999⟩ (.node 3 ⟨58691, 24999⟩ .leaf .leaf) (.node 3 ⟨58691, 24999⟩ .leaf
    .leaf))) (.node 4 ⟨22897, 9999⟩ (.node 1 ⟨108691, 49999⟩ .leaf .leaf) (.node 1 ⟨108691, 49999⟩
    .leaf .leaf))) (.node 1 ⟨52897, 24999⟩ (.node 4 ⟨120279, 49999⟩ (.node 1 ⟨102897, 49999⟩ (.node
    3 ⟨58691, 24999⟩ .leaf .leaf) (.node 3 ⟨58691, 24999⟩ .leaf .leaf)) (.node 1 ⟨102897, 49999⟩
    (.node 3 ⟨58691, 24999⟩ .leaf .leaf) (.node 3 ⟨58691, 24999⟩ .leaf .leaf))) (.node 4 ⟨120279,
    49999⟩ (.node 1 ⟨108691, 49999⟩ .leaf .leaf) (.node 1 ⟨108691, 49999⟩ .leaf .leaf)))) (.node 4
    ⟨58691, 24999⟩ (.node 1 ⟨58691, 24999⟩ (.node 4 ⟨22897, 9999⟩ (.node 1 ⟨22897, 9999⟩ .leaf
    .leaf) .leaf) .leaf) (.node 1 ⟨58691, 24999⟩ (.node 4 ⟨120279, 49999⟩ .leaf .leaf) .leaf))))
theorem rib_0111 : checkD2Slot1Tree ribCfg ribLm 1 rib_0111_t ⟨vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨27897, 12499⟩ ⟨27897, 12499⟩ ⟨2, 0⟩ ⟨27897, 12499⟩, vec6 ⟨27897, 12499⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 82 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`rib_1111_0000_t`. -/
noncomputable def rib_1111_0000_t : SplitTree :=
  (.node 4 ⟨27897, 12499⟩ (.node 1 ⟨27897, 12499⟩ (.node 4 ⟨52897, 24999⟩ .leaf .leaf) .leaf) (.node
    1 ⟨27897, 12499⟩ .leaf .leaf))
theorem rib_1111_0000 : checkD2Slot1Tree ribCfg ribLm 1 rib_1111_0000_t ⟨vec6 ⟨27897, 12499⟩ ⟨2, 0⟩ ⟨27897, 12499⟩ ⟨27897, 12499⟩ ⟨2, 0⟩ ⟨27897, 12499⟩, vec6 ⟨58691, 24999⟩ ⟨15397, 6249⟩ ⟨58691, 24999⟩ ⟨58691, 24999⟩ ⟨15397, 6249⟩ ⟨58691, 24999⟩⟩ = true := by decide +kernel  -- 5 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`rib_1111_0001_t`. -/
noncomputable def rib_1111_0001_t : SplitTree :=
  (.node 4 ⟨27897, 12499⟩ (.node 1 ⟨27897, 12499⟩ (.node 4 ⟨52897, 24999⟩ .leaf .leaf) .leaf) (.node
    1 ⟨27897, 12499⟩ .leaf .leaf))
theorem rib_1111_0001 : checkD2Slot1Tree ribCfg ribLm 1 rib_1111_0001_t ⟨vec6 ⟨27897, 12499⟩ ⟨2, 0⟩ ⟨27897, 12499⟩ ⟨27897, 12499⟩ ⟨2, 0⟩ ⟨58691, 24999⟩, vec6 ⟨58691, 24999⟩ ⟨15397, 6249⟩ ⟨58691, 24999⟩ ⟨58691, 24999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 5 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`rib_1111_0011_t`. -/
noncomputable def rib_1111_0011_t : SplitTree :=
  (.node 4 ⟨27897, 12499⟩ (.node 1 ⟨27897, 12499⟩ (.node 4 ⟨52897, 24999⟩ .leaf .leaf) .leaf) (.node
    1 ⟨27897, 12499⟩ .leaf .leaf))
theorem rib_1111_0011 : checkD2Slot1Tree ribCfg ribLm 1 rib_1111_0011_t ⟨vec6 ⟨27897, 12499⟩ ⟨2, 0⟩ ⟨27897, 12499⟩ ⟨58691, 24999⟩ ⟨2, 0⟩ ⟨58691, 24999⟩, vec6 ⟨58691, 24999⟩ ⟨15397, 6249⟩ ⟨58691, 24999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 5 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`rib_1111_0101_t`. -/
noncomputable def rib_1111_0101_t : SplitTree :=
  (.node 4 ⟨27897, 12499⟩ (.node 4 ⟨52897, 24999⟩ (.node 1 ⟨27897, 12499⟩ .leaf .leaf) (.node 1
    ⟨27897, 12499⟩ .leaf .leaf)) (.node 1 ⟨27897, 12499⟩ (.node 1 ⟨52897, 24999⟩ .leaf .leaf)
    .leaf))
theorem rib_1111_0101 : checkD2Slot1Tree ribCfg ribLm 1 rib_1111_0101_t ⟨vec6 ⟨27897, 12499⟩ ⟨2, 0⟩ ⟨58691, 24999⟩ ⟨27897, 12499⟩ ⟨2, 0⟩ ⟨58691, 24999⟩, vec6 ⟨58691, 24999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨58691, 24999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 7 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`rib_1111_0110_t`. -/
noncomputable def rib_1111_0110_t : SplitTree :=
  (.node 4 ⟨27897, 12499⟩ (.node 1 ⟨27897, 12499⟩ (.node 4 ⟨52897, 24999⟩ .leaf .leaf) .leaf) (.node
    1 ⟨27897, 12499⟩ .leaf .leaf))
theorem rib_1111_0110 : checkD2Slot1Tree ribCfg ribLm 1 rib_1111_0110_t ⟨vec6 ⟨27897, 12499⟩ ⟨2, 0⟩ ⟨58691, 24999⟩ ⟨58691, 24999⟩ ⟨2, 0⟩ ⟨27897, 12499⟩, vec6 ⟨58691, 24999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨58691, 24999⟩⟩ = true := by decide +kernel  -- 5 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`rib_1111_0111_t`. -/
noncomputable def rib_1111_0111_t : SplitTree :=
  (.node 4 ⟨27897, 12499⟩ (.node 1 ⟨27897, 12499⟩ (.node 4 ⟨52897, 24999⟩ .leaf .leaf) .leaf) (.node
    1 ⟨27897, 12499⟩ .leaf .leaf))
theorem rib_1111_0111 : checkD2Slot1Tree ribCfg ribLm 1 rib_1111_0111_t ⟨vec6 ⟨27897, 12499⟩ ⟨2, 0⟩ ⟨58691, 24999⟩ ⟨58691, 24999⟩ ⟨2, 0⟩ ⟨58691, 24999⟩, vec6 ⟨58691, 24999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 5 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`rib_1111_1111_t`. -/
noncomputable def rib_1111_1111_t : SplitTree :=
  (.node 4 ⟨27897, 12499⟩ (.node 1 ⟨27897, 12499⟩ (.node 4 ⟨52897, 24999⟩ .leaf .leaf) .leaf) (.node
    1 ⟨27897, 12499⟩ .leaf .leaf))
theorem rib_1111_1111 : checkD2Slot1Tree ribCfg ribLm 1 rib_1111_1111_t ⟨vec6 ⟨58691, 24999⟩ ⟨2, 0⟩ ⟨58691, 24999⟩ ⟨58691, 24999⟩ ⟨2, 0⟩ ⟨58691, 24999⟩, vec6 ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 5 leaves
theorem rib_corners_ok : checkCornersOnly qG1 ribLm q0 q0 [0, 1, 2, 3, 4, 5] ⟨vec6 ⟨2001, 999⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel
end Kepler.Nli.RestCompact.ConcavCerts2
