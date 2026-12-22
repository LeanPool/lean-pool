/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Kepler.Nli.RestCompact.ConcavCerts5 — IYOUOBF rHH, rHHL + corner closures.

Zero-Mathlib pure-`Nat` `AA1` explicit `SplitTree` certificate shard (zero wasted internal evals).
Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/
module

public import LeanPool.Kepler.Nli.Certs.RestCompact.ConcavAA1Core

@[expose] public section

namespace Kepler.Nli.RestCompact.ConcavCerts5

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

/-- Subdivision and leaf certificates for the interval checker for upstream entry `iyo_rHH_t`. -/
noncomputable def iyoRHHT : SplitTree :=
  (.node 5 ⟨27897, 12499⟩ (.node 4 ⟨27897, 12499⟩ (.node 1 ⟨27897, 12499⟩ (.node 2 ⟨111613, 49999⟩
    (.node 4 ⟨52897, 24999⟩ (.node 2 ⟨211663, 99999⟩ (.node 1 ⟨52897, 24999⟩ (.node 5 ⟨52897, 24999⟩
    (.node 1 ⟨102897, 49999⟩ (.node 4 ⟨102897, 49999⟩ (.node 5 ⟨102897, 49999⟩ (.node 2 ⟨411763,
    199999⟩ (.node 1 ⟨202897, 99999⟩ (.node 5 ⟨202897, 99999⟩ .leaf .leaf) .leaf) .leaf) .leaf)
    (.node 5 ⟨102897, 49999⟩ (.node 2 ⟨411763, 199999⟩ .leaf .leaf) .leaf)) (.node 4 ⟨102897, 49999⟩
    (.node 5 ⟨102897, 49999⟩ .leaf .leaf) .leaf)) (.node 1 ⟨102897, 49999⟩ (.node 4 ⟨102897, 49999⟩
    .leaf .leaf) .leaf)) (.node 5 ⟨52897, 24999⟩ (.node 1 ⟨108691, 49999⟩ .leaf .leaf) .leaf))
    (.node 1 ⟨52897, 24999⟩ (.node 5 ⟨52897, 24999⟩ (.node 1 ⟨102897, 49999⟩ (.node 4 ⟨102897,
    49999⟩ .leaf .leaf) .leaf) .leaf) (.node 5 ⟨52897, 24999⟩ .leaf .leaf))) (.node 2 ⟨211663,
    99999⟩ (.node 1 ⟨52897, 24999⟩ (.node 5 ⟨52897, 24999⟩ (.node 1 ⟨102897, 49999⟩ (.node 4
    ⟨108691, 49999⟩ .leaf .leaf) .leaf) .leaf) (.node 5 ⟨52897, 24999⟩ .leaf .leaf)) (.node 1
    ⟨52897, 24999⟩ (.node 5 ⟨52897, 24999⟩ .leaf .leaf) .leaf))) (.node 4 ⟨52897, 24999⟩ (.node 2
    ⟨234789, 99999⟩ (.node 1 ⟨52897, 24999⟩ (.node 5 ⟨52897, 24999⟩ .leaf .leaf) .leaf) (.node 1
    ⟨52897, 24999⟩ (.node 5 ⟨52897, 24999⟩ .leaf .leaf) .leaf)) (.node 2 ⟨234789, 99999⟩ (.node 1
    ⟨52897, 24999⟩ (.node 1 ⟨102897, 49999⟩ .leaf .leaf) .leaf) (.node 1 ⟨52897, 24999⟩ .leaf
    .leaf)))) (.node 2 ⟨111613, 49999⟩ (.node 4 ⟨52897, 24999⟩ (.node 1 ⟨58691, 24999⟩ (.node 2
    ⟨211663, 99999⟩ .leaf .leaf) .leaf) (.node 1 ⟨58691, 24999⟩ .leaf .leaf)) (.node 4 ⟨52897,
    24999⟩ (.node 1 ⟨58691, 24999⟩ .leaf .leaf) (.node 1 ⟨58691, 24999⟩ .leaf .leaf)))) (.node 1
    ⟨27897, 12499⟩ (.node 2 ⟨111613, 49999⟩ (.node 4 ⟨58691, 24999⟩ (.node 1 ⟨52897, 24999⟩ (.node 2
    ⟨211663, 99999⟩ (.node 5 ⟨52897, 24999⟩ (.node 1 ⟨102897, 49999⟩ .leaf .leaf) .leaf) (.node 1
    ⟨102897, 49999⟩ .leaf .leaf)) (.node 2 ⟨211663, 99999⟩ .leaf .leaf)) (.node 1 ⟨52897, 24999⟩
    (.node 2 ⟨211663, 99999⟩ (.node 1 ⟨102897, 49999⟩ .leaf .leaf) .leaf) .leaf)) (.node 4 ⟨58691,
    24999⟩ (.node 1 ⟨52897, 24999⟩ (.node 2 ⟨234789, 99999⟩ .leaf .leaf) .leaf) (.node 1 ⟨52897,
    24999⟩ (.node 2 ⟨234789, 99999⟩ .leaf .leaf) .leaf))) (.node 2 ⟨111613, 49999⟩ (.node 4 ⟨58691,
    24999⟩ (.node 1 ⟨58691, 24999⟩ .leaf .leaf) (.node 1 ⟨58691, 24999⟩ .leaf .leaf)) (.node 4
    ⟨58691, 24999⟩ .leaf .leaf)))) (.node 4 ⟨27897, 12499⟩ (.node 1 ⟨27897, 12499⟩ (.node 2 ⟨111613,
    49999⟩ (.node 4 ⟨52897, 24999⟩ (.node 1 ⟨52897, 24999⟩ (.node 2 ⟨211663, 99999⟩ (.node 5 ⟨58691,
    24999⟩ .leaf .leaf) .leaf) (.node 2 ⟨211663, 99999⟩ .leaf .leaf)) (.node 1 ⟨52897, 24999⟩ (.node
    2 ⟨211663, 99999⟩ .leaf .leaf) .leaf)) (.node 4 ⟨52897, 24999⟩ (.node 1 ⟨52897, 24999⟩ (.node 2
    ⟨234789, 99999⟩ .leaf .leaf) .leaf) (.node 1 ⟨52897, 24999⟩ .leaf .leaf))) (.node 2 ⟨111613,
    49999⟩ (.node 4 ⟨52897, 24999⟩ (.node 1 ⟨58691, 24999⟩ .leaf .leaf) .leaf) (.node 4 ⟨52897,
    24999⟩ .leaf .leaf))) (.node 1 ⟨27897, 12499⟩ (.node 2 ⟨111613, 49999⟩ (.node 4 ⟨58691, 24999⟩
    (.node 1 ⟨52897, 24999⟩ (.node 2 ⟨211663, 99999⟩ .leaf .leaf) .leaf) (.node 1 ⟨52897, 24999⟩
    .leaf .leaf)) (.node 4 ⟨58691, 24999⟩ (.node 1 ⟨52897, 24999⟩ .leaf .leaf) (.node 1 ⟨52897,
    24999⟩ .leaf .leaf))) (.node 2 ⟨111613, 49999⟩ (.node 4 ⟨58691, 24999⟩ .leaf .leaf) .leaf))))
theorem iyo_rHH : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 2 i)) (tetPerm 2 0) iyoRHHT ⟨vec6 ⟨22627417, 7999999⟩ ⟨2, 0⟩ ⟨2001, 999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 105 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry `iyo_rHHL_t`. -/
noncomputable def iyoRHHLT : SplitTree :=
  (.node 2 ⟨27897, 12499⟩ (.node 1 ⟨27897, 12499⟩ (.node 4 ⟨111613, 49999⟩ (.node 4 ⟨211663, 99999⟩
    (.node 1 ⟨52897, 24999⟩ (.node 2 ⟨52897, 24999⟩ (.node 1 ⟨102897, 49999⟩ (.node 2 ⟨102897,
    49999⟩ (.node 4 ⟨411763, 199999⟩ (.node 1 ⟨202897, 99999⟩ .leaf .leaf) .leaf) .leaf) .leaf)
    (.node 1 ⟨102897, 49999⟩ .leaf .leaf)) (.node 2 ⟨52897, 24999⟩ .leaf .leaf)) (.node 1 ⟨52897,
    24999⟩ (.node 2 ⟨52897, 24999⟩ (.node 1 ⟨102897, 49999⟩ .leaf .leaf) .leaf) .leaf)) (.node 1
    ⟨52897, 24999⟩ (.node 4 ⟨234789, 99999⟩ (.node 2 ⟨52897, 24999⟩ .leaf .leaf) .leaf) .leaf))
    (.node 4 ⟨111613, 49999⟩ (.node 4 ⟨211663, 99999⟩ (.node 1 ⟨58691, 24999⟩ .leaf .leaf) .leaf)
    .leaf)) (.node 1 ⟨27897, 12499⟩ (.node 4 ⟨111613, 49999⟩ (.node 4 ⟨211663, 99999⟩ (.node 1
    ⟨52897, 24999⟩ (.node 2 ⟨58691, 24999⟩ .leaf .leaf) .leaf) (.node 1 ⟨52897, 24999⟩ .leaf .leaf))
    (.node 4 ⟨234789, 99999⟩ (.node 1 ⟨52897, 24999⟩ .leaf .leaf) .leaf)) (.node 4 ⟨111613, 49999⟩
    (.node 4 ⟨211663, 99999⟩ .leaf .leaf) .leaf)))
theorem iyo_rHHL : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 4 i)) (tetPerm 4 0) iyoRHHLT ⟨vec6 ⟨22627417, 7999999⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2001, 999⟩ ⟨2, 0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩⟩ = true := by decide +kernel  -- 32 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rLLL_a4_t`. -/
noncomputable def iyoRLLLA4T : SplitTree :=
  (.node 2 ⟨27897, 12499⟩ (.node 1 ⟨27897, 12499⟩ (.node 4 ⟨111613, 49999⟩ .leaf .leaf) (.node 4
    ⟨111613, 49999⟩ .leaf .leaf)) (.node 1 ⟨27897, 12499⟩ (.node 4 ⟨111613, 49999⟩ .leaf .leaf)
    (.node 4 ⟨111613, 49999⟩ .leaf .leaf)))
theorem iyo_rLLL_a4 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 4 i)) (tetPerm 4 0) iyoRLLLA4T ⟨vec6 ⟨6627, 2499⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2001, 999⟩ ⟨2, 0⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩⟩ = true := by decide +kernel  -- 8 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rLLL_La5_t`. -/
noncomputable def iyoRLLLLa5T : SplitTree := (.node 1 ⟨27897, 12499⟩ .leaf .leaf)
theorem iyo_rLLL_La5 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 5 i)) (tetPerm 5 0) iyoRLLLLa5T ⟨vec6 ⟨6627, 2499⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2001, 999⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 2 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rLLL_LLa1_t`. -/
noncomputable def iyoRLLLLLa1T : SplitTree := .leaf
theorem iyo_rLLL_LLa1 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 1 i)) (tetPerm 1 0) iyoRLLLLLa1T ⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩⟩ = true := by decide +kernel  -- 1 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rLLL_LHa1_t`. -/
noncomputable def iyoRLLLLHa1T : SplitTree := .leaf
theorem iyo_rLLL_LHa1 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 1 i)) (tetPerm 1 0) iyoRLLLLHa1T ⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 1 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rLLL_Ha5_t`. -/
noncomputable def iyoRLLLHa5T : SplitTree := (.node 1 ⟨27897, 12499⟩ .leaf .leaf)
theorem iyo_rLLL_Ha5 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 5 i)) (tetPerm 5 0) iyoRLLLHa5T ⟨vec6 ⟨6627, 2499⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2001, 999⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 2 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rLLL_HLa1_t`. -/
noncomputable def iyoRLLLHLa1T : SplitTree := .leaf
theorem iyo_rLLL_HLa1 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 1 i)) (tetPerm 1 0) iyoRLLLHLa1T ⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩⟩ = true := by decide +kernel  -- 1 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rLLL_HHa1_t`. -/
noncomputable def iyoRLLLHHa1T : SplitTree := .leaf
theorem iyo_rLLL_HHa1 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 1 i)) (tetPerm 1 0) iyoRLLLHHa1T ⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 1 leaves
theorem iyo_rLLL_co : checkCornersOnly qG1 iyoLm q0 q0 [4, 5, 1] ⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rLLH_a5_t`. -/
noncomputable def iyoRLLHA5T : SplitTree :=
  (.node 2 ⟨27897, 12499⟩ (.node 1 ⟨27897, 12499⟩ (.node 1 ⟨52897, 24999⟩ .leaf .leaf) .leaf) (.node
    2 ⟨58691, 24999⟩ (.node 1 ⟨27897, 12499⟩ .leaf .leaf) (.node 1 ⟨27897, 12499⟩ .leaf .leaf)))
theorem iyo_rLLH_a5 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 5 i)) (tetPerm 5 0) iyoRLLHA5T ⟨vec6 ⟨6627, 2499⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2001, 999⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 7 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rLLH_La4_t`. -/
noncomputable def iyoRLLHLa4T : SplitTree := (.node 1 ⟨27897, 12499⟩ .leaf .leaf)
theorem iyo_rLLH_La4 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 4 i)) (tetPerm 4 0) iyoRLLHLa4T ⟨vec6 ⟨6627, 2499⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2001, 999⟩ ⟨15397, 6249⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 2 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rLLH_LLa1_t`. -/
noncomputable def iyoRLLHLLa1T : SplitTree := .leaf
theorem iyo_rLLH_LLa1 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 1 i)) (tetPerm 1 0) iyoRLLHLLa1T ⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩⟩ = true := by decide +kernel  -- 1 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rLLH_LHa1_t`. -/
noncomputable def iyoRLLHLHa1T : SplitTree := .leaf
theorem iyo_rLLH_LHa1 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 1 i)) (tetPerm 1 0) iyoRLLHLHa1T ⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩⟩ = true := by decide +kernel  -- 1 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rLLH_Ha4_t`. -/
noncomputable def iyoRLLHHa4T : SplitTree := (.node 4 ⟨111613, 49999⟩ .leaf .leaf)
theorem iyo_rLLH_Ha4 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 4 i)) (tetPerm 4 0) iyoRLLHHa4T ⟨vec6 ⟨6627, 2499⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2001, 999⟩ ⟨15397, 6249⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 2 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rLLH_HLa1_t`. -/
noncomputable def iyoRLLHHLa1T : SplitTree := .leaf
theorem iyo_rLLH_HLa1 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 1 i)) (tetPerm 1 0) iyoRLLHHLa1T ⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 1 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rLLH_HHa1_t`. -/
noncomputable def iyoRLLHHHa1T : SplitTree := .leaf
theorem iyo_rLLH_HHa1 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 1 i)) (tetPerm 1 0) iyoRLLHHHa1T ⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 1 leaves
theorem iyo_rLLH_co : checkCornersOnly qG1 iyoLm q0 q0 [5, 4, 1] ⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rLHL_a4_t`. -/
noncomputable def iyoRLHLA4T : SplitTree :=
  (.node 2 ⟨27897, 12499⟩ (.node 1 ⟨27897, 12499⟩ (.node 4 ⟨111613, 49999⟩ (.node 4 ⟨211663, 99999⟩
    .leaf .leaf) .leaf) (.node 4 ⟨111613, 49999⟩ .leaf .leaf)) (.node 1 ⟨27897, 12499⟩ (.node 4
    ⟨111613, 49999⟩ (.node 4 ⟨211663, 99999⟩ .leaf .leaf) .leaf) (.node 4 ⟨111613, 49999⟩ .leaf
    .leaf)))
theorem iyo_rLHL_a4 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 4 i)) (tetPerm 4 0) iyoRLHLA4T ⟨vec6 ⟨22627417, 7999999⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2001, 999⟩ ⟨2, 0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩⟩ = true := by decide +kernel  -- 10 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rLHL_La5_t`. -/
noncomputable def iyoRLHLLa5T : SplitTree :=
  (.node 1 ⟨27897, 12499⟩ (.node 1 ⟨52897, 24999⟩ .leaf .leaf) .leaf)
theorem iyo_rLHL_La5 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 5 i)) (tetPerm 5 0) iyoRLHLLa5T ⟨vec6 ⟨22627417, 7999999⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2001, 999⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 3 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rLHL_LLa1_t`. -/
noncomputable def iyoRLHLLLa1T : SplitTree := .leaf
theorem iyo_rLHL_LLa1 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 1 i)) (tetPerm 1 0) iyoRLHLLLa1T ⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩⟩ = true := by decide +kernel  -- 1 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rLHL_LHa1_t`. -/
noncomputable def iyoRLHLLHa1T : SplitTree := .leaf
theorem iyo_rLHL_LHa1 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 1 i)) (tetPerm 1 0) iyoRLHLLHa1T ⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 1 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rLHL_Ha5_t`. -/
noncomputable def iyoRLHLHa5T : SplitTree := (.node 1 ⟨27897, 12499⟩ .leaf .leaf)
theorem iyo_rLHL_Ha5 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 5 i)) (tetPerm 5 0) iyoRLHLHa5T ⟨vec6 ⟨22627417, 7999999⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2001, 999⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 2 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rLHL_HLa1_t`. -/
noncomputable def iyoRLHLHLa1T : SplitTree := .leaf
theorem iyo_rLHL_HLa1 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 1 i)) (tetPerm 1 0) iyoRLHLHLa1T ⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩⟩ = true := by decide +kernel  -- 1 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rLHL_HHa1_t`. -/
noncomputable def iyoRLHLHHa1T : SplitTree := .leaf
theorem iyo_rLHL_HHa1 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 1 i)) (tetPerm 1 0) iyoRLHLHHa1T ⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 1 leaves
theorem iyo_rLHL_co : checkCornersOnly qG1 iyoLm q0 q0 [4, 5, 1] ⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rLHH_a1_t`. -/
noncomputable def iyoRLHHA1T : SplitTree :=
  (.node 4 ⟨27897, 12499⟩ (.node 4 ⟨52897, 24999⟩ (.node 1 ⟨111613, 49999⟩ (.node 4 ⟨102897, 49999⟩
    .leaf .leaf) .leaf) (.node 1 ⟨111613, 49999⟩ .leaf .leaf)) (.node 4 ⟨58691, 24999⟩ (.node 1
    ⟨111613, 49999⟩ .leaf .leaf) (.node 1 ⟨111613, 49999⟩ .leaf .leaf)))
theorem iyo_rLHH_a1 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 1 i)) (tetPerm 1 0) iyoRLHHA1T ⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 9 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rLHH_La4_t`. -/
noncomputable def iyoRLHHLa4T : SplitTree :=
  (.node 2 ⟨27897, 12499⟩ (.node 1 ⟨27897, 12499⟩ .leaf .leaf) (.node 1 ⟨27897, 12499⟩ .leaf .leaf))
theorem iyo_rLHH_La4 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 4 i)) (tetPerm 4 0) iyoRLHHLa4T ⟨vec6 ⟨22627417, 7999999⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2001, 999⟩ ⟨15397, 6249⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2001, 999⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 4 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rLHH_LLa5_t`. -/
noncomputable def iyoRLHHLLa5T : SplitTree := .leaf
theorem iyo_rLHH_LLa5 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 5 i)) (tetPerm 5 0) iyoRLHHLLa5T ⟨vec6 ⟨22627417, 7999999⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2001, 999⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2001, 999⟩⟩ = true := by decide +kernel  -- 1 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rLHH_LHa5_t`. -/
noncomputable def iyoRLHHLHa5T : SplitTree := .leaf
theorem iyo_rLHH_LHa5 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 5 i)) (tetPerm 5 0) iyoRLHHLHa5T ⟨vec6 ⟨22627417, 7999999⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2001, 999⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2001, 999⟩⟩ = true := by decide +kernel  -- 1 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rLHH_Ha4_t`. -/
noncomputable def iyoRLHHHa4T : SplitTree := (.node 2 ⟨27897, 12499⟩ .leaf .leaf)
theorem iyo_rLHH_Ha4 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 4 i)) (tetPerm 4 0) iyoRLHHHa4T ⟨vec6 ⟨22627417, 7999999⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 2 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rLHH_HLa5_t`. -/
noncomputable def iyoRLHHHLa5T : SplitTree := .leaf
theorem iyo_rLHH_HLa5 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 5 i)) (tetPerm 5 0) iyoRLHHHLa5T ⟨vec6 ⟨22627417, 7999999⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 1 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rLHH_HHa5_t`. -/
noncomputable def iyoRLHHHHa5T : SplitTree := .leaf
theorem iyo_rLHH_HHa5 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 5 i)) (tetPerm 5 0) iyoRLHHHHa5T ⟨vec6 ⟨22627417, 7999999⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 1 leaves
theorem iyo_rLHH_co : checkCornersOnly qG1 iyoLm q0 q0 [1, 4, 5] ⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rHLLL_a5_t`. -/
noncomputable def iyoRHLLLA5T : SplitTree :=
  (.node 1 ⟨27897, 12499⟩ (.node 5 ⟨111613, 49999⟩ (.node 1 ⟨52897, 24999⟩ .leaf .leaf) .leaf)
    .leaf)
theorem iyo_rHLLL_a5 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 5 i)) (tetPerm 5 0) iyoRHLLLA5T ⟨vec6 ⟨6627, 2499⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2001, 999⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 4 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rHLLL_La1_t`. -/
noncomputable def iyoRHLLLLa1T : SplitTree := (.node 1 ⟨111613, 49999⟩ .leaf .leaf)
theorem iyo_rHLLL_La1 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 1 i)) (tetPerm 1 0) iyoRHLLLLa1T ⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩⟩ = true := by decide +kernel  -- 2 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rHLLL_Ha1_t`. -/
noncomputable def iyoRHLLLHa1T : SplitTree := .leaf
theorem iyo_rHLLL_Ha1 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 1 i)) (tetPerm 1 0) iyoRHLLLHa1T ⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 1 leaves
theorem iyo_rHLLL_co : checkCornersOnly qG1 iyoLm q0 q0 [5, 1] ⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rHLLH_a5_t`. -/
noncomputable def iyoRHLLHA5T : SplitTree := (.node 1 ⟨27897, 12499⟩ .leaf .leaf)
theorem iyo_rHLLH_a5 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 5 i)) (tetPerm 5 0) iyoRHLLHA5T ⟨vec6 ⟨6627, 2499⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2001, 999⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 2 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rHLLH_La1_t`. -/
noncomputable def iyoRHLLHLa1T : SplitTree := .leaf
theorem iyo_rHLLH_La1 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 1 i)) (tetPerm 1 0) iyoRHLLHLa1T ⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩⟩ = true := by decide +kernel  -- 1 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rHLLH_Ha1_t`. -/
noncomputable def iyoRHLLHHa1T : SplitTree := .leaf
theorem iyo_rHLLH_Ha1 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 1 i)) (tetPerm 1 0) iyoRHLLHHa1T ⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 1 leaves
theorem iyo_rHLLH_co : checkCornersOnly qG1 iyoLm q0 q0 [5, 1] ⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rHLH_a4_t`. -/
noncomputable def iyoRHLHA4T : SplitTree :=
  (.node 2 ⟨27897, 12499⟩ (.node 4 ⟨111613, 49999⟩ (.node 1 ⟨27897, 12499⟩ .leaf .leaf) (.node 1
    ⟨27897, 12499⟩ .leaf .leaf)) (.node 4 ⟨111613, 49999⟩ (.node 1 ⟨27897, 12499⟩ .leaf .leaf)
    (.node 1 ⟨27897, 12499⟩ .leaf .leaf)))
theorem iyo_rHLH_a4 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 4 i)) (tetPerm 4 0) iyoRHLHA4T ⟨vec6 ⟨6627, 2499⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2001, 999⟩ ⟨15397, 6249⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 8 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rHLH_La1_t`. -/
noncomputable def iyoRHLHLa1T : SplitTree := (.node 1 ⟨111613, 49999⟩ .leaf .leaf)
theorem iyo_rHLH_La1 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 1 i)) (tetPerm 1 0) iyoRHLHLa1T ⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 2 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rHLH_LLa5_t`. -/
noncomputable def iyoRHLHLLa5T : SplitTree := .leaf
theorem iyo_rHLH_LLa5 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 5 i)) (tetPerm 5 0) iyoRHLHLLa5T ⟨vec6 ⟨6627, 2499⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2001, 999⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2001, 999⟩⟩ = true := by decide +kernel  -- 1 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rHLH_LHa5_t`. -/
noncomputable def iyoRHLHLHa5T : SplitTree := .leaf
theorem iyo_rHLH_LHa5 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 5 i)) (tetPerm 5 0) iyoRHLHLHa5T ⟨vec6 ⟨6627, 2499⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 1 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rHLH_Ha1_t`. -/
noncomputable def iyoRHLHHa1T : SplitTree := (.node 1 ⟨111613, 49999⟩ .leaf .leaf)
theorem iyo_rHLH_Ha1 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 1 i)) (tetPerm 1 0) iyoRHLHHa1T ⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 2 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rHLH_HLa5_t`. -/
noncomputable def iyoRHLHHLa5T : SplitTree := .leaf
theorem iyo_rHLH_HLa5 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 5 i)) (tetPerm 5 0) iyoRHLHHLa5T ⟨vec6 ⟨6627, 2499⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2001, 999⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2001, 999⟩⟩ = true := by decide +kernel  -- 1 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rHLH_HHa5_t`. -/
noncomputable def iyoRHLHHHa5T : SplitTree := .leaf
theorem iyo_rHLH_HHa5 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 5 i)) (tetPerm 5 0) iyoRHLHHHa5T ⟨vec6 ⟨6627, 2499⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 1 leaves
theorem iyo_rHLH_co : checkCornersOnly qG1 iyoLm q0 q0 [4, 1, 5] ⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rHHLL_a5_t`. -/
noncomputable def iyoRHHLLA5T : SplitTree :=
  (.node 1 ⟨27897, 12499⟩ (.node 5 ⟨111613, 49999⟩ (.node 1 ⟨52897, 24999⟩ (.node 5 ⟨211663, 99999⟩
    (.node 1 ⟨102897, 49999⟩ (.node 5 ⟨411763, 199999⟩ .leaf .leaf) .leaf) .leaf) .leaf) .leaf)
    (.node 5 ⟨111613, 49999⟩ .leaf .leaf))
theorem iyo_rHHLL_a5 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 5 i)) (tetPerm 5 0) iyoRHHLLA5T ⟨vec6 ⟨22627417, 7999999⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2001, 999⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 8 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rHHLL_La1_t`. -/
noncomputable def iyoRHHLLLa1T : SplitTree :=
  (.node 1 ⟨111613, 49999⟩ (.node 1 ⟨211663, 99999⟩ .leaf .leaf) .leaf)
theorem iyo_rHHLL_La1 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 1 i)) (tetPerm 1 0) iyoRHHLLLa1T ⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩⟩ = true := by decide +kernel  -- 3 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rHHLL_Ha1_t`. -/
noncomputable def iyoRHHLLHa1T : SplitTree := .leaf
theorem iyo_rHHLL_Ha1 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 1 i)) (tetPerm 1 0) iyoRHHLLHa1T ⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 1 leaves
theorem iyo_rHHLL_co : checkCornersOnly qG1 iyoLm q0 q0 [5, 1] ⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rHHLH_a5_t`. -/
noncomputable def iyoRHHLHA5T : SplitTree :=
  (.node 1 ⟨27897, 12499⟩ (.node 1 ⟨52897, 24999⟩ .leaf .leaf) .leaf)
theorem iyo_rHHLH_a5 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 5 i)) (tetPerm 5 0) iyoRHHLHA5T ⟨vec6 ⟨22627417, 7999999⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2001, 999⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 3 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rHHLH_La1_t`. -/
noncomputable def iyoRHHLHLa1T : SplitTree := (.node 1 ⟨111613, 49999⟩ .leaf .leaf)
theorem iyo_rHHLH_La1 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 1 i)) (tetPerm 1 0) iyoRHHLHLa1T ⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩⟩ = true := by decide +kernel  -- 2 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rHHLH_Ha1_t`. -/
noncomputable def iyoRHHLHHa1T : SplitTree := .leaf
theorem iyo_rHHLH_Ha1 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 1 i)) (tetPerm 1 0) iyoRHHLHHa1T ⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 1 leaves
theorem iyo_rHHLH_co : checkCornersOnly qG1 iyoLm q0 q0 [5, 1] ⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rHHH_a4_t`. -/
noncomputable def iyoRHHHA4T : SplitTree :=
  (.node 2 ⟨27897, 12499⟩ (.node 4 ⟨111613, 49999⟩ (.node 4 ⟨211663, 99999⟩ (.node 1 ⟨27897, 12499⟩
    .leaf .leaf) (.node 1 ⟨27897, 12499⟩ .leaf .leaf)) (.node 1 ⟨27897, 12499⟩ .leaf .leaf)) (.node
    4 ⟨111613, 49999⟩ (.node 4 ⟨211663, 99999⟩ (.node 1 ⟨27897, 12499⟩ .leaf .leaf) (.node 1 ⟨27897,
    12499⟩ .leaf .leaf)) (.node 1 ⟨27897, 12499⟩ .leaf .leaf)))
theorem iyo_rHHH_a4 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 4 i)) (tetPerm 4 0) iyoRHHHA4T ⟨vec6 ⟨22627417, 7999999⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2001, 999⟩ ⟨15397, 6249⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 12 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rHHH_La5_t`. -/
noncomputable def iyoRHHHLa5T : SplitTree :=
  (.node 1 ⟨27897, 12499⟩ (.node 1 ⟨52897, 24999⟩ (.node 5 ⟨111613, 49999⟩ .leaf .leaf) .leaf)
    .leaf)
theorem iyo_rHHH_La5 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 5 i)) (tetPerm 5 0) iyoRHHHLa5T ⟨vec6 ⟨22627417, 7999999⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2001, 999⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 4 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rHHH_LLa1_t`. -/
noncomputable def iyoRHHHLLa1T : SplitTree := .leaf
theorem iyo_rHHH_LLa1 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 1 i)) (tetPerm 1 0) iyoRHHHLLa1T ⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩⟩ = true := by decide +kernel  -- 1 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rHHH_LHa1_t`. -/
noncomputable def iyoRHHHLHa1T : SplitTree := .leaf
theorem iyo_rHHH_LHa1 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 1 i)) (tetPerm 1 0) iyoRHHHLHa1T ⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 1 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rHHH_Ha5_t`. -/
noncomputable def iyoRHHHHa5T : SplitTree := (.node 1 ⟨27897, 12499⟩ .leaf .leaf)
theorem iyo_rHHH_Ha5 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 5 i)) (tetPerm 5 0) iyoRHHHHa5T ⟨vec6 ⟨22627417, 7999999⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2001, 999⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 2 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rHHH_HLa1_t`. -/
noncomputable def iyoRHHHHLa1T : SplitTree := .leaf
theorem iyo_rHHH_HLa1 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 1 i)) (tetPerm 1 0) iyoRHHHHLa1T ⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩⟩ = true := by decide +kernel  -- 1 leaves
/-- Subdivision and leaf certificates for the interval checker for upstream entry
`iyo_rHHH_HHa1_t`. -/
noncomputable def iyoRHHHHHa1T : SplitTree := .leaf
theorem iyo_rHHH_HHa1 : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 1 i)) (tetPerm 1 0) iyoRHHHHHa1T ⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 1 leaves
theorem iyo_rHHH_co : checkCornersOnly qG1 iyoLm q0 q0 [4, 5, 1] ⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel
end Kepler.Nli.RestCompact.ConcavCerts5
