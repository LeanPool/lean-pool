/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Kepler.Nli.RestCompact.ConcavCerts3 — IYOUOBF root V4 orbits + rL.

Zero-Mathlib pure-`Nat` `AA1` explicit `SplitTree` certificate shard (zero wasted internal evals).
Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/
module

public import LeanPool.Kepler.Nli.Certs.RestCompact.ConcavAA1Core

@[expose] public section

namespace Kepler.Nli.RestCompact.ConcavCerts3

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
`iyo_r_0000_t`. -/
noncomputable def iyo_r_0000_t : SplitTree :=
  (.node 1 ⟨27897, 12499⟩ (.node 2 ⟨52897, 24999⟩ (.node 1 ⟨52897, 24999⟩ (.node 4 ⟨179543, 65535⟩
    (.node 1 ⟨102897, 49999⟩ .leaf .leaf) (.node 5 ⟨52897, 24999⟩ .leaf .leaf)) (.node 5 ⟨52897,
    24999⟩ (.node 4 ⟨179543, 65535⟩ .leaf .leaf) .leaf)) (.node 1 ⟨52897, 24999⟩ (.node 4 ⟨179543,
    65535⟩ (.node 1 ⟨102897, 49999⟩ .leaf .leaf) (.node 1 ⟨102897, 49999⟩ .leaf .leaf)) (.node 4
    ⟨179543, 65535⟩ .leaf (.node 1 ⟨108691, 49999⟩ .leaf .leaf)))) (.node 1 ⟨58691, 24999⟩ (.node 5
    ⟨52897, 24999⟩ (.node 0 ⟨52897, 24999⟩ (.node 3 ⟨52897, 24999⟩ .leaf .leaf) .leaf) (.node 3
    ⟨52897, 24999⟩ .leaf .leaf)) (.node 5 ⟨52897, 24999⟩ (.node 0 ⟨52897, 24999⟩ (.node 3 ⟨52897,
    24999⟩ (.node 2 ⟨52897, 24999⟩ .leaf .leaf) .leaf) (.node 4 ⟨179543, 65535⟩ .leaf .leaf)) (.node
    3 ⟨52897, 24999⟩ (.node 0 ⟨52897, 24999⟩ .leaf .leaf) .leaf))))
theorem iyo_r_0000 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 3 i)) (tetPerm 3 0) iyo_r_0000_t ⟨vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨6627, 2499⟩ ⟨2, 0⟩, vec6 ⟨27897, 12499⟩ ⟨15397, 6249⟩ ⟨27897, 12499⟩ ⟨27897, 12499⟩ ⟨22627417, 7999999⟩ ⟨27897, 12499⟩⟩ = true := by decide +kernel  -- 27 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_r_0001_t`. -/
noncomputable def iyo_r_0001_t : SplitTree :=
  (.node 1 ⟨27897, 12499⟩ (.node 3 ⟨52897, 24999⟩ (.node 1 ⟨52897, 24999⟩ (.node 4 ⟨179543, 65535⟩
    (.node 1 ⟨102897, 49999⟩ .leaf .leaf) (.node 1 ⟨102897, 49999⟩ .leaf .leaf)) (.node 4 ⟨179543,
    65535⟩ .leaf (.node 1 ⟨108691, 49999⟩ .leaf .leaf))) (.node 1 ⟨52897, 24999⟩ (.node 4 ⟨179543,
    65535⟩ (.node 1 ⟨102897, 49999⟩ .leaf .leaf) (.node 1 ⟨102897, 49999⟩ .leaf .leaf)) (.node 4
    ⟨179543, 65535⟩ .leaf .leaf))) (.node 3 ⟨52897, 24999⟩ (.node 1 ⟨58691, 24999⟩ (.node 4 ⟨179543,
    65535⟩ .leaf .leaf) (.node 4 ⟨179543, 65535⟩ .leaf (.node 1 ⟨120279, 49999⟩ .leaf .leaf)))
    (.node 1 ⟨58691, 24999⟩ .leaf .leaf)))
theorem iyo_r_0001 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 3 i)) (tetPerm 3 0) iyo_r_0001_t ⟨vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨6627, 2499⟩ ⟨27897, 12499⟩, vec6 ⟨27897, 12499⟩ ⟨15397, 6249⟩ ⟨27897, 12499⟩ ⟨27897, 12499⟩ ⟨22627417, 7999999⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 20 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_r_0011_t`. -/
noncomputable def iyo_r_0011_t : SplitTree :=
  (.node 1 ⟨27897, 12499⟩ (.node 1 ⟨52897, 24999⟩ (.node 4 ⟨179543, 65535⟩ (.node 5 ⟨58691, 24999⟩
    (.node 1 ⟨102897, 49999⟩ .leaf .leaf) .leaf) (.node 5 ⟨58691, 24999⟩ (.node 1 ⟨102897, 49999⟩
    .leaf .leaf) .leaf)) (.node 4 ⟨179543, 65535⟩ (.node 1 ⟨108691, 49999⟩ .leaf .leaf) (.node 5
    ⟨58691, 24999⟩ .leaf .leaf))) (.node 1 ⟨58691, 24999⟩ (.node 4 ⟨179543, 65535⟩ .leaf .leaf)
    (.node 4 ⟨179543, 65535⟩ .leaf .leaf)))
theorem iyo_r_0011 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 3 i)) (tetPerm 3 0) iyo_r_0011_t ⟨vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨27897, 12499⟩ ⟨6627, 2499⟩ ⟨27897, 12499⟩, vec6 ⟨27897, 12499⟩ ⟨15397, 6249⟩ ⟨27897, 12499⟩ ⟨15397, 6249⟩ ⟨22627417, 7999999⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 14 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_r_0101_t`. -/
noncomputable def iyo_r_0101_t : SplitTree :=
  (.node 1 ⟨27897, 12499⟩ (.node 1 ⟨52897, 24999⟩ (.node 4 ⟨179543, 65535⟩ (.node 1 ⟨102897, 49999⟩
    (.node 0 ⟨52897, 24999⟩ .leaf .leaf) (.node 0 ⟨52897, 24999⟩ .leaf .leaf)) (.node 1 ⟨102897,
    49999⟩ (.node 0 ⟨52897, 24999⟩ .leaf .leaf) (.node 0 ⟨52897, 24999⟩ .leaf .leaf))) (.node 4
    ⟨179543, 65535⟩ (.node 1 ⟨108691, 49999⟩ (.node 0 ⟨52897, 24999⟩ .leaf .leaf) .leaf) (.node 1
    ⟨108691, 49999⟩ .leaf .leaf))) (.node 0 ⟨52897, 24999⟩ (.node 1 ⟨58691, 24999⟩ .leaf .leaf)
    (.node 1 ⟨58691, 24999⟩ .leaf .leaf)))
theorem iyo_r_0101 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 3 i)) (tetPerm 3 0) iyo_r_0101_t ⟨vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨27897, 12499⟩ ⟨2, 0⟩ ⟨6627, 2499⟩ ⟨27897, 12499⟩, vec6 ⟨27897, 12499⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨27897, 12499⟩ ⟨22627417, 7999999⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 17 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_r_0110_t`. -/
noncomputable def iyo_r_0110_t : SplitTree :=
  (.node 1 ⟨27897, 12499⟩ (.node 1 ⟨52897, 24999⟩ (.node 4 ⟨179543, 65535⟩ (.node 1 ⟨102897, 49999⟩
    (.node 4 ⟨176632, 65535⟩ (.node 1 ⟨202897, 99999⟩ .leaf .leaf) (.node 1 ⟨202897, 99999⟩ .leaf
    .leaf)) (.node 4 ⟨176632, 65535⟩ .leaf .leaf)) (.node 1 ⟨102897, 49999⟩ (.node 4 ⟨182453, 65535⟩
    (.node 0 ⟨52897, 24999⟩ .leaf .leaf) (.node 0 ⟨52897, 24999⟩ .leaf .leaf)) (.node 4 ⟨182453,
    65535⟩ .leaf .leaf))) (.node 4 ⟨179543, 65535⟩ (.node 1 ⟨108691, 49999⟩ .leaf .leaf) (.node 1
    ⟨108691, 49999⟩ .leaf .leaf))) (.node 0 ⟨52897, 24999⟩ (.node 1 ⟨58691, 24999⟩ .leaf .leaf)
    (.node 1 ⟨58691, 24999⟩ .leaf .leaf)))
theorem iyo_r_0110 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 3 i)) (tetPerm 3 0) iyo_r_0110_t ⟨vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨27897, 12499⟩ ⟨27897, 12499⟩ ⟨6627, 2499⟩ ⟨2, 0⟩, vec6 ⟨27897, 12499⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨22627417, 7999999⟩ ⟨27897, 12499⟩⟩ = true := by decide +kernel  -- 20 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_r_0111_t`. -/
noncomputable def iyo_r_0111_t : SplitTree :=
  (.node 1 ⟨27897, 12499⟩ (.node 1 ⟨52897, 24999⟩ (.node 4 ⟨179543, 65535⟩ (.node 1 ⟨102897, 49999⟩
    (.node 3 ⟨58691, 24999⟩ .leaf .leaf) .leaf) (.node 1 ⟨102897, 49999⟩ (.node 3 ⟨58691, 24999⟩
    .leaf .leaf) .leaf)) (.node 4 ⟨179543, 65535⟩ (.node 1 ⟨108691, 49999⟩ .leaf .leaf) (.node 1
    ⟨108691, 49999⟩ .leaf .leaf))) (.node 1 ⟨58691, 24999⟩ (.node 4 ⟨179543, 65535⟩ .leaf .leaf)
    .leaf))
theorem iyo_r_0111 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 3 i)) (tetPerm 3 0) iyo_r_0111_t ⟨vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨27897, 12499⟩ ⟨27897, 12499⟩ ⟨6627, 2499⟩ ⟨27897, 12499⟩, vec6 ⟨27897, 12499⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨22627417, 7999999⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 13 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_r_1111_t`. -/
noncomputable def iyo_r_1111_t : SplitTree :=
  (.node 1 ⟨27897, 12499⟩ (.node 1 ⟨52897, 24999⟩ (.node 4 ⟨179543, 65535⟩ (.node 1 ⟨102897, 49999⟩
    (.node 4 ⟨176632, 65535⟩ .leaf .leaf) .leaf) (.node 1 ⟨102897, 49999⟩ (.node 4 ⟨182453, 65535⟩
    .leaf .leaf) .leaf)) (.node 4 ⟨179543, 65535⟩ (.node 1 ⟨108691, 49999⟩ .leaf .leaf) (.node 1
    ⟨108691, 49999⟩ .leaf .leaf))) (.node 1 ⟨58691, 24999⟩ (.node 4 ⟨179543, 65535⟩ .leaf .leaf)
    .leaf))
theorem iyo_r_1111 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 3 i)) (tetPerm 3 0) iyo_r_1111_t ⟨vec6 ⟨27897, 12499⟩ ⟨2, 0⟩ ⟨27897, 12499⟩ ⟨27897, 12499⟩ ⟨6627, 2499⟩ ⟨27897, 12499⟩, vec6 ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨22627417, 7999999⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 13 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry `iyo_rL_t`. -/
noncomputable def iyo_rL_t : SplitTree :=
  (.node 5 ⟨27897, 12499⟩ (.node 3 ⟨27897, 12499⟩ (.node 2 ⟨27897, 12499⟩ (.node 0 ⟨111613, 49999⟩
    (.node 5 ⟨52897, 24999⟩ (.node 2 ⟨52897, 24999⟩ (.node 3 ⟨52897, 24999⟩ (.node 0 ⟨211663, 99999⟩
    .leaf .leaf) (.node 0 ⟨211663, 99999⟩ .leaf .leaf)) (.node 3 ⟨52897, 24999⟩ (.node 0 ⟨211663,
    99999⟩ .leaf .leaf) .leaf)) (.node 0 ⟨211663, 99999⟩ (.node 3 ⟨52897, 24999⟩ (.node 2 ⟨52897,
    24999⟩ .leaf .leaf) .leaf) (.node 2 ⟨52897, 24999⟩ .leaf .leaf))) (.node 5 ⟨52897, 24999⟩ (.node
    2 ⟨52897, 24999⟩ (.node 0 ⟨234789, 99999⟩ .leaf .leaf) .leaf) (.node 0 ⟨234789, 99999⟩ .leaf
    .leaf))) (.node 0 ⟨111613, 49999⟩ (.node 3 ⟨52897, 24999⟩ (.node 0 ⟨211663, 99999⟩ (.node 2
    ⟨58691, 24999⟩ .leaf .leaf) .leaf) (.node 2 ⟨58691, 24999⟩ .leaf .leaf)) (.node 2 ⟨58691, 24999⟩
    (.node 0 ⟨234789, 99999⟩ .leaf .leaf) (.node 0 ⟨234789, 99999⟩ .leaf .leaf)))) (.node 2 ⟨27897,
    12499⟩ (.node 0 ⟨111613, 49999⟩ (.node 2 ⟨52897, 24999⟩ (.node 5 ⟨52897, 24999⟩ (.node 3 ⟨58691,
    24999⟩ .leaf .leaf) .leaf) (.node 3 ⟨58691, 24999⟩ .leaf .leaf)) (.node 5 ⟨52897, 24999⟩ (.node
    2 ⟨52897, 24999⟩ .leaf .leaf) (.node 2 ⟨52897, 24999⟩ .leaf .leaf))) (.node 0 ⟨111613, 49999⟩
    (.node 2 ⟨58691, 24999⟩ (.node 3 ⟨58691, 24999⟩ .leaf .leaf) (.node 3 ⟨58691, 24999⟩ .leaf
    .leaf)) (.node 2 ⟨58691, 24999⟩ (.node 5 ⟨52897, 24999⟩ .leaf .leaf) .leaf)))) (.node 3 ⟨27897,
    12499⟩ (.node 2 ⟨27897, 12499⟩ (.node 0 ⟨111613, 49999⟩ (.node 0 ⟨211663, 99999⟩ (.node 3
    ⟨52897, 24999⟩ (.node 5 ⟨58691, 24999⟩ .leaf .leaf) .leaf) (.node 5 ⟨58691, 24999⟩ .leaf .leaf))
    (.node 5 ⟨58691, 24999⟩ (.node 0 ⟨234789, 99999⟩ .leaf .leaf) (.node 0 ⟨234789, 99999⟩ .leaf
    .leaf))) (.node 0 ⟨111613, 49999⟩ (.node 3 ⟨52897, 24999⟩ (.node 0 ⟨211663, 99999⟩ .leaf .leaf)
    (.node 0 ⟨211663, 99999⟩ .leaf .leaf)) (.node 0 ⟨234789, 99999⟩ (.node 3 ⟨52897, 24999⟩ .leaf
    .leaf) .leaf))) (.node 2 ⟨27897, 12499⟩ (.node 0 ⟨111613, 49999⟩ (.node 5 ⟨58691, 24999⟩ (.node
    3 ⟨58691, 24999⟩ .leaf .leaf) (.node 3 ⟨58691, 24999⟩ .leaf .leaf)) (.node 5 ⟨58691, 24999⟩
    (.node 2 ⟨52897, 24999⟩ .leaf .leaf) .leaf)) (.node 0 ⟨111613, 49999⟩ (.node 3 ⟨58691, 24999⟩
    (.node 0 ⟨211663, 99999⟩ .leaf .leaf) .leaf) (.node 1 ⟨179543, 65535⟩ .leaf .leaf)))))
theorem iyo_rL : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 0 i)) (tetPerm 0 0) iyo_rL_t ⟨vec6 ⟨2001, 999⟩ ⟨6627, 2499⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨15397, 6249⟩ ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 70 leaves
end Kepler.Nli.RestCompact.ConcavCerts3

namespace Kepler.Nli.RestCompact.ConcavCerts4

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

/-- Subdivision and leaf certificates for the interval checker for upstream entry `iyo_rLL_t`. -/
noncomputable def iyo_rLL_t : SplitTree :=
  (.node 5 ⟨27897, 12499⟩ (.node 4 ⟨27897, 12499⟩ (.node 1 ⟨27897, 12499⟩ (.node 2 ⟨111613, 49999⟩
    (.node 4 ⟨52897, 24999⟩ (.node 1 ⟨52897, 24999⟩ .leaf .leaf) (.node 1 ⟨52897, 24999⟩ .leaf
    .leaf)) (.node 4 ⟨52897, 24999⟩ (.node 2 ⟨234789, 99999⟩ .leaf .leaf) .leaf)) (.node 2 ⟨111613,
    49999⟩ (.node 4 ⟨52897, 24999⟩ .leaf .leaf) .leaf)) (.node 1 ⟨27897, 12499⟩ (.node 2 ⟨111613,
    49999⟩ (.node 4 ⟨58691, 24999⟩ .leaf .leaf) (.node 4 ⟨58691, 24999⟩ .leaf .leaf)) (.node 2
    ⟨111613, 49999⟩ .leaf .leaf))) (.node 4 ⟨27897, 12499⟩ (.node 1 ⟨27897, 12499⟩ (.node 2 ⟨111613,
    49999⟩ (.node 4 ⟨52897, 24999⟩ .leaf .leaf) (.node 4 ⟨52897, 24999⟩ .leaf .leaf)) (.node 2
    ⟨111613, 49999⟩ .leaf .leaf)) (.node 1 ⟨27897, 12499⟩ (.node 2 ⟨111613, 49999⟩ (.node 4 ⟨58691,
    24999⟩ .leaf .leaf) (.node 4 ⟨58691, 24999⟩ .leaf .leaf)) (.node 2 ⟨111613, 49999⟩ .leaf
    .leaf))))
theorem iyo_rLL : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 2 i)) (tetPerm 2 0) iyo_rLL_t ⟨vec6 ⟨6627, 2499⟩ ⟨2, 0⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 28 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry `iyo_rLH_t`. -/
noncomputable def iyo_rLH_t : SplitTree :=
  (.node 5 ⟨27897, 12499⟩ (.node 4 ⟨27897, 12499⟩ (.node 1 ⟨27897, 12499⟩ (.node 2 ⟨111613, 49999⟩
    (.node 4 ⟨52897, 24999⟩ (.node 2 ⟨211663, 99999⟩ (.node 1 ⟨52897, 24999⟩ .leaf .leaf) .leaf)
    (.node 2 ⟨211663, 99999⟩ .leaf .leaf)) (.node 4 ⟨52897, 24999⟩ (.node 2 ⟨234789, 99999⟩ .leaf
    .leaf) (.node 2 ⟨234789, 99999⟩ .leaf .leaf))) (.node 2 ⟨111613, 49999⟩ (.node 4 ⟨52897, 24999⟩
    .leaf .leaf) (.node 4 ⟨52897, 24999⟩ .leaf .leaf))) (.node 1 ⟨27897, 12499⟩ (.node 2 ⟨111613,
    49999⟩ (.node 4 ⟨58691, 24999⟩ (.node 2 ⟨211663, 99999⟩ .leaf .leaf) (.node 2 ⟨211663, 99999⟩
    .leaf .leaf)) (.node 4 ⟨58691, 24999⟩ (.node 2 ⟨234789, 99999⟩ .leaf .leaf) .leaf)) (.node 2
    ⟨111613, 49999⟩ (.node 4 ⟨58691, 24999⟩ .leaf .leaf) .leaf))) (.node 4 ⟨27897, 12499⟩ (.node 1
    ⟨27897, 12499⟩ (.node 2 ⟨111613, 49999⟩ (.node 4 ⟨52897, 24999⟩ (.node 1 ⟨52897, 24999⟩ .leaf
    .leaf) (.node 1 ⟨52897, 24999⟩ .leaf .leaf)) (.node 4 ⟨52897, 24999⟩ (.node 1 ⟨52897, 24999⟩
    .leaf .leaf) .leaf)) (.node 2 ⟨111613, 49999⟩ .leaf .leaf)) (.node 1 ⟨27897, 12499⟩ (.node 2
    ⟨111613, 49999⟩ (.node 4 ⟨58691, 24999⟩ .leaf .leaf) (.node 4 ⟨58691, 24999⟩ .leaf .leaf))
    (.node 2 ⟨111613, 49999⟩ .leaf .leaf))))
theorem iyo_rLH : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 2 i)) (tetPerm 2 0) iyo_rLH_t ⟨vec6 ⟨22627417, 7999999⟩ ⟨2, 0⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 38 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry `iyo_rH_t`. -/
noncomputable def iyo_rH_t : SplitTree :=
  (.node 5 ⟨27897, 12499⟩ (.node 3 ⟨27897, 12499⟩ (.node 2 ⟨27897, 12499⟩ (.node 0 ⟨111613, 49999⟩
    (.node 5 ⟨52897, 24999⟩ (.node 1 ⟨179543, 65535⟩ (.node 2 ⟨52897, 24999⟩ (.node 3 ⟨52897, 24999⟩
    .leaf .leaf) .leaf) (.node 3 ⟨52897, 24999⟩ (.node 2 ⟨52897, 24999⟩ (.node 0 ⟨211663, 99999⟩
    .leaf .leaf) .leaf) (.node 2 ⟨52897, 24999⟩ .leaf .leaf))) (.node 0 ⟨211663, 99999⟩ (.node 3
    ⟨52897, 24999⟩ (.node 2 ⟨52897, 24999⟩ .leaf .leaf) (.node 2 ⟨52897, 24999⟩ .leaf .leaf)) (.node
    3 ⟨52897, 24999⟩ (.node 2 ⟨52897, 24999⟩ .leaf .leaf) .leaf))) (.node 5 ⟨52897, 24999⟩ (.node 2
    ⟨52897, 24999⟩ (.node 3 ⟨52897, 24999⟩ (.node 0 ⟨234789, 99999⟩ .leaf .leaf) .leaf) (.node 0
    ⟨234789, 99999⟩ .leaf .leaf)) (.node 2 ⟨52897, 24999⟩ (.node 0 ⟨234789, 99999⟩ .leaf .leaf)
    .leaf))) (.node 0 ⟨111613, 49999⟩ (.node 3 ⟨52897, 24999⟩ (.node 0 ⟨211663, 99999⟩ (.node 5
    ⟨52897, 24999⟩ (.node 2 ⟨58691, 24999⟩ .leaf .leaf) .leaf) (.node 2 ⟨58691, 24999⟩ .leaf .leaf))
    (.node 0 ⟨211663, 99999⟩ (.node 2 ⟨58691, 24999⟩ .leaf .leaf) .leaf)) (.node 2 ⟨58691, 24999⟩
    (.node 0 ⟨234789, 99999⟩ .leaf .leaf) (.node 0 ⟨234789, 99999⟩ .leaf .leaf)))) (.node 2 ⟨27897,
    12499⟩ (.node 0 ⟨111613, 49999⟩ (.node 2 ⟨52897, 24999⟩ (.node 5 ⟨52897, 24999⟩ (.node 3 ⟨58691,
    24999⟩ (.node 0 ⟨211663, 99999⟩ .leaf .leaf) .leaf) (.node 3 ⟨58691, 24999⟩ .leaf .leaf)) (.node
    5 ⟨52897, 24999⟩ (.node 3 ⟨58691, 24999⟩ .leaf .leaf) .leaf)) (.node 5 ⟨52897, 24999⟩ (.node 2
    ⟨52897, 24999⟩ .leaf .leaf) (.node 2 ⟨52897, 24999⟩ .leaf .leaf))) (.node 0 ⟨111613, 49999⟩
    (.node 3 ⟨58691, 24999⟩ (.node 2 ⟨58691, 24999⟩ .leaf .leaf) (.node 2 ⟨58691, 24999⟩ .leaf
    .leaf)) (.node 2 ⟨58691, 24999⟩ .leaf .leaf)))) (.node 3 ⟨27897, 12499⟩ (.node 2 ⟨27897, 12499⟩
    (.node 0 ⟨111613, 49999⟩ (.node 0 ⟨211663, 99999⟩ (.node 3 ⟨52897, 24999⟩ (.node 2 ⟨52897,
    24999⟩ .leaf .leaf) (.node 5 ⟨58691, 24999⟩ .leaf .leaf)) (.node 3 ⟨52897, 24999⟩ (.node 5
    ⟨58691, 24999⟩ .leaf .leaf) .leaf)) (.node 5 ⟨58691, 24999⟩ (.node 0 ⟨234789, 99999⟩ .leaf
    .leaf) (.node 0 ⟨234789, 99999⟩ .leaf .leaf))) (.node 0 ⟨111613, 49999⟩ (.node 3 ⟨52897, 24999⟩
    (.node 0 ⟨211663, 99999⟩ .leaf .leaf) (.node 0 ⟨211663, 99999⟩ .leaf .leaf)) (.node 0 ⟨234789,
    99999⟩ .leaf .leaf))) (.node 2 ⟨27897, 12499⟩ (.node 0 ⟨111613, 49999⟩ (.node 5 ⟨58691, 24999⟩
    (.node 3 ⟨58691, 24999⟩ .leaf .leaf) (.node 3 ⟨58691, 24999⟩ .leaf .leaf)) (.node 5 ⟨58691,
    24999⟩ .leaf .leaf)) (.node 0 ⟨111613, 49999⟩ (.node 3 ⟨58691, 24999⟩ .leaf .leaf) .leaf))))
theorem iyo_rH : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 0 i)) (tetPerm 0 0) iyo_rH_t ⟨vec6 ⟨2001, 999⟩ ⟨6627, 2499⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩, vec6 ⟨15397, 6249⟩ ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 79 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry `iyo_rHL_t`. -/
noncomputable def iyo_rHL_t : SplitTree :=
  (.node 5 ⟨27897, 12499⟩ (.node 4 ⟨27897, 12499⟩ (.node 1 ⟨27897, 12499⟩ (.node 2 ⟨111613, 49999⟩
    (.node 4 ⟨52897, 24999⟩ (.node 1 ⟨52897, 24999⟩ (.node 2 ⟨211663, 99999⟩ (.node 5 ⟨52897, 24999⟩
    .leaf .leaf) .leaf) (.node 2 ⟨211663, 99999⟩ .leaf .leaf)) (.node 1 ⟨52897, 24999⟩ (.node 2
    ⟨211663, 99999⟩ .leaf .leaf) .leaf)) (.node 4 ⟨52897, 24999⟩ (.node 1 ⟨52897, 24999⟩ (.node 2
    ⟨234789, 99999⟩ .leaf .leaf) .leaf) (.node 1 ⟨52897, 24999⟩ .leaf .leaf))) (.node 2 ⟨111613,
    49999⟩ (.node 4 ⟨52897, 24999⟩ (.node 1 ⟨58691, 24999⟩ .leaf .leaf) .leaf) (.node 4 ⟨52897,
    24999⟩ .leaf .leaf))) (.node 1 ⟨27897, 12499⟩ (.node 2 ⟨111613, 49999⟩ (.node 4 ⟨58691, 24999⟩
    (.node 1 ⟨52897, 24999⟩ (.node 2 ⟨211663, 99999⟩ .leaf .leaf) .leaf) (.node 1 ⟨52897, 24999⟩
    .leaf .leaf)) (.node 4 ⟨58691, 24999⟩ (.node 1 ⟨52897, 24999⟩ .leaf .leaf) (.node 1 ⟨52897,
    24999⟩ .leaf .leaf))) (.node 2 ⟨111613, 49999⟩ (.node 4 ⟨58691, 24999⟩ .leaf .leaf) .leaf)))
    (.node 4 ⟨27897, 12499⟩ (.node 1 ⟨27897, 12499⟩ (.node 2 ⟨111613, 49999⟩ (.node 4 ⟨52897, 24999⟩
    (.node 1 ⟨52897, 24999⟩ (.node 5 ⟨58691, 24999⟩ .leaf .leaf) .leaf) (.node 1 ⟨52897, 24999⟩
    .leaf .leaf)) (.node 4 ⟨52897, 24999⟩ (.node 1 ⟨52897, 24999⟩ .leaf .leaf) (.node 1 ⟨52897,
    24999⟩ .leaf .leaf))) (.node 4 ⟨52897, 24999⟩ (.node 2 ⟨111613, 49999⟩ .leaf .leaf) (.node 2
    ⟨111613, 49999⟩ .leaf .leaf))) (.node 1 ⟨27897, 12499⟩ (.node 2 ⟨111613, 49999⟩ (.node 1 ⟨52897,
    24999⟩ .leaf .leaf) (.node 4 ⟨58691, 24999⟩ .leaf .leaf)) (.node 4 ⟨58691, 24999⟩ (.node 2
    ⟨111613, 49999⟩ .leaf .leaf) (.node 1 ⟨58691, 24999⟩ .leaf .leaf)))))
theorem iyo_rHL : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 2 i)) (tetPerm 2 0) iyo_rHL_t ⟨vec6 ⟨6627, 2499⟩ ⟨2, 0⟩ ⟨2001, 999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 51 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry `iyo_rHLL_t`. -/
noncomputable def iyo_rHLL_t : SplitTree :=
  (.node 2 ⟨27897, 12499⟩ (.node 1 ⟨27897, 12499⟩ (.node 4 ⟨111613, 49999⟩ (.node 4 ⟨211663, 99999⟩
    (.node 1 ⟨52897, 24999⟩ .leaf .leaf) (.node 1 ⟨52897, 24999⟩ .leaf .leaf)) (.node 1 ⟨52897,
    24999⟩ .leaf .leaf)) (.node 4 ⟨111613, 49999⟩ .leaf .leaf)) (.node 4 ⟨111613, 49999⟩ (.node 4
    ⟨211663, 99999⟩ (.node 1 ⟨27897, 12499⟩ .leaf .leaf) (.node 1 ⟨27897, 12499⟩ .leaf .leaf))
    (.node 1 ⟨27897, 12499⟩ .leaf .leaf)))
theorem iyo_rHLL : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 4 i)) (tetPerm 4 0) iyo_rHLL_t ⟨vec6 ⟨6627, 2499⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2001, 999⟩ ⟨2, 0⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩⟩ = true := by decide +kernel  -- 14 leaves
end Kepler.Nli.RestCompact.ConcavCerts4
