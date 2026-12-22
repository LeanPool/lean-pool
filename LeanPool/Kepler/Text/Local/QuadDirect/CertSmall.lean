/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Zero-Mathlib Direct `SJet56` small certificates (`clean_y4_std3`, `clean_y5_lo`, `clean_y6_lo`).
`dirty_y1_std3` is retired and replaced by `IntervalOmkClose.mainEstimate_OMKYNLT_3336871894_proved`.
Imports ONLY `Kepler.Text.Local.PentHexDirect.CertCore56` (zero Mathlib, zero `FlatCore`).
Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import LeanPool.Kepler.Text.Local.PentHexDirect.CertCore56

@[expose] public section

namespace Kepler.Text.Local.QuadDirect

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 vec6)
open Kepler.Nli.Engines.LpCompact
open Kepler.Text.Local.PentHexDirect (evPhDy4 evPhDy5 evPhDy6 checkPhTreeDirect checkPhTreeDirect_bisect_eq)


/-! ## `clean_y4_std3` (96 evals) -/
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b3`. -/
noncomputable def cleanY4Std3B3 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t3`. -/
noncomputable def cleanY4Std3T3 : LpTreeL2Plus :=
  .bisect 2 ⟨(213 : Int), 99⟩ (.concaveSplit 3 0 [] (.quad 0 []) (.monoPin 4 false 0 [] (.k2t 0
    []))) (.monoPin 4 false 0 [] (.concaveSplit 3 0 [] (.k2t 0 []) (.k2t 0 [])))
private theorem clean_y4_std3_c3 : checkPhTreeDirect [evPhDy4] [] cleanY4Std3B3 cleanY4Std3T3 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b4`. -/
noncomputable def cleanY4Std3B4 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t4`. -/
noncomputable def cleanY4Std3T4 : LpTreeL2Plus :=
  .concaveSplit 3 0 [] (.monoPin 4 false 0 [] (.monoPin 5 false 0 [] (.k2t 0 []))) (.monoPin 4 false
    0 [] (.monoPin 5 false 0 [] (.bisect 2 ⟨(213 : Int), 99⟩ (.k2t 0 []) (.k2t 0 []))))
private theorem clean_y4_std3_c4 : checkPhTreeDirect [evPhDy4] [] cleanY4Std3B4 cleanY4Std3T4 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b2`. -/
noncomputable def cleanY4Std3B2 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t2`. -/
noncomputable def cleanY4Std3T2 : LpTreeL2Plus :=
  .bisect 3 ⟨(113 : Int), 49⟩ cleanY4Std3T3 cleanY4Std3T4
private theorem clean_y4_std3_c2 : checkPhTreeDirect [evPhDy4] [] cleanY4Std3B2 cleanY4Std3T2
    = true :=

  checkPhTreeDirect_bisect_eq cleanY4Std3B3 cleanY4Std3B4 (by decide +kernel) clean_y4_std3_c3 clean_y4_std3_c4
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b7`. -/
noncomputable def cleanY4Std3B7 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(239 : Int), 99⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t7`. -/
noncomputable def cleanY4Std3T7 : LpTreeL2Plus :=
  .concaveSplit 3 0 [] (.k2t 0 []) (.monoPin 4 false 0 [] (.monoPin 5 false 0 [] (.k2t 0 [])))
private theorem clean_y4_std3_c7 : checkPhTreeDirect [evPhDy4] [] cleanY4Std3B7 cleanY4Std3T7 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b8`. -/
noncomputable def cleanY4Std3B8 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(239 : Int), 99⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t8`. -/
noncomputable def cleanY4Std3T8 : LpTreeL2Plus :=
  .bisect 5 ⟨(113 : Int), 49⟩ (.concaveSplit 3 0 [] (.k2t 0 []) (.quad 0 [])) (.monoPin 5 false 0 []
    (.concaveSplit 3 0 [] (.k2t 0 []) (.k2t 0 [])))
private theorem clean_y4_std3_c8 : checkPhTreeDirect [evPhDy4] [] cleanY4Std3B8 cleanY4Std3T8 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b6`. -/
noncomputable def cleanY4Std3B6 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(239 : Int), 99⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t6`. -/
noncomputable def cleanY4Std3T6 : LpTreeL2Plus :=
  .bisect 4 ⟨(113 : Int), 49⟩ cleanY4Std3T7 cleanY4Std3T8
private theorem clean_y4_std3_c6 : checkPhTreeDirect [evPhDy4] [] cleanY4Std3B6 cleanY4Std3T6
    = true :=

  checkPhTreeDirect_bisect_eq cleanY4Std3B7 cleanY4Std3B8 (by decide +kernel) clean_y4_std3_c7 clean_y4_std3_c8
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b10`. -/
noncomputable def cleanY4Std3B10 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(239 : Int), 99⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t10`. -/
noncomputable def cleanY4Std3T10 : LpTreeL2Plus :=
  .monoPin 5 false 0 [] (.concaveSplit 3 0 [] (.k2t 0 []) (.monoPin 4 false 0 [] (.bisect 0 ⟨(113 :
    Int), 49⟩ (.k2t 0 []) (.k2t 0 []))))
private theorem clean_y4_std3_c10 : checkPhTreeDirect [evPhDy4] [] cleanY4Std3B10 cleanY4Std3T10 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b11`. -/
noncomputable def cleanY4Std3B11 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(239 : Int), 99⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t11`. -/
noncomputable def cleanY4Std3T11 : LpTreeL2Plus :=
  .monoPin 5 false 0 [] (.concaveSplit 3 0 [] (.k2t 0 []) (.monoPin 4 false 0 [] (.k2t 0 [])))
private theorem clean_y4_std3_c11 : checkPhTreeDirect [evPhDy4] [] cleanY4Std3B11 cleanY4Std3T11 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b9`. -/
noncomputable def cleanY4Std3B9 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(239 : Int), 99⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t9`. -/
noncomputable def cleanY4Std3T9 : LpTreeL2Plus :=
  .bisect 5 ⟨(113 : Int), 49⟩ cleanY4Std3T10 cleanY4Std3T11
private theorem clean_y4_std3_c9 : checkPhTreeDirect [evPhDy4] [] cleanY4Std3B9 cleanY4Std3T9
    = true :=

  checkPhTreeDirect_bisect_eq cleanY4Std3B10 cleanY4Std3B11 (by decide +kernel) clean_y4_std3_c10 clean_y4_std3_c11
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b5`. -/
noncomputable def cleanY4Std3B5 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t5`. -/
noncomputable def cleanY4Std3T5 : LpTreeL2Plus :=
  .bisect 1 ⟨(239 : Int), 99⟩ cleanY4Std3T6 cleanY4Std3T9
private theorem clean_y4_std3_c5 : checkPhTreeDirect [evPhDy4] [] cleanY4Std3B5 cleanY4Std3T5
    = true :=

  checkPhTreeDirect_bisect_eq cleanY4Std3B6 cleanY4Std3B9 (by decide +kernel) clean_y4_std3_c6 clean_y4_std3_c9
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b1`. -/
noncomputable def cleanY4Std3B1 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t1`. -/
noncomputable def cleanY4Std3T1 : LpTreeL2Plus :=
  .bisect 1 ⟨(113 : Int), 49⟩ cleanY4Std3T2 cleanY4Std3T5
private theorem clean_y4_std3_c1 : checkPhTreeDirect [evPhDy4] [] cleanY4Std3B1 cleanY4Std3T1
    = true :=

  checkPhTreeDirect_bisect_eq cleanY4Std3B2 cleanY4Std3B5 (by decide +kernel) clean_y4_std3_c2 clean_y4_std3_c5
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b15`. -/
noncomputable def cleanY4Std3B15 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(239 : Int), 99⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t15`. -/
noncomputable def cleanY4Std3T15 : LpTreeL2Plus :=
  .concaveSplit 3 0 [] (.k2t 0 []) (.monoPin 4 false 0 [] (.monoPin 5 false 0 [] (.k2t 0 [])))
private theorem clean_y4_std3_c15 : checkPhTreeDirect [evPhDy4] [] cleanY4Std3B15 cleanY4Std3T15 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b16`. -/
noncomputable def cleanY4Std3B16 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(239 : Int), 99⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t16`. -/
noncomputable def cleanY4Std3T16 : LpTreeL2Plus :=
  .bisect 4 ⟨(113 : Int), 49⟩ (.concaveSplit 3 0 [] (.k2t 0 []) (.quad 0 [])) (.monoPin 4 false 0 []
    (.concaveSplit 3 0 [] (.k2t 0 []) (.k2t 0 [])))
private theorem clean_y4_std3_c16 : checkPhTreeDirect [evPhDy4] [] cleanY4Std3B16 cleanY4Std3T16 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b14`. -/
noncomputable def cleanY4Std3B14 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(239 : Int), 99⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t14`. -/
noncomputable def cleanY4Std3T14 : LpTreeL2Plus :=
  .bisect 5 ⟨(113 : Int), 49⟩ cleanY4Std3T15 cleanY4Std3T16
private theorem clean_y4_std3_c14 : checkPhTreeDirect [evPhDy4] [] cleanY4Std3B14
    cleanY4Std3T14 = true :=

  checkPhTreeDirect_bisect_eq cleanY4Std3B15 cleanY4Std3B16 (by decide +kernel) clean_y4_std3_c15 clean_y4_std3_c16
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b18`. -/
noncomputable def cleanY4Std3B18 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(239 : Int), 99⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t18`. -/
noncomputable def cleanY4Std3T18 : LpTreeL2Plus :=
  .monoPin 4 false 0 [] (.concaveSplit 3 0 [] (.k2t 0 []) (.monoPin 5 false 0 [] (.bisect 0 ⟨(113 :
    Int), 49⟩ (.k2t 0 []) (.k2t 0 []))))
private theorem clean_y4_std3_c18 : checkPhTreeDirect [evPhDy4] [] cleanY4Std3B18 cleanY4Std3T18 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b19`. -/
noncomputable def cleanY4Std3B19 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(239 : Int), 99⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t19`. -/
noncomputable def cleanY4Std3T19 : LpTreeL2Plus :=
  .monoPin 4 false 0 [] (.concaveSplit 3 0 [] (.k2t 0 []) (.monoPin 5 false 0 [] (.k2t 0 [])))
private theorem clean_y4_std3_c19 : checkPhTreeDirect [evPhDy4] [] cleanY4Std3B19 cleanY4Std3T19 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b17`. -/
noncomputable def cleanY4Std3B17 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(239 : Int), 99⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t17`. -/
noncomputable def cleanY4Std3T17 : LpTreeL2Plus :=
  .bisect 4 ⟨(113 : Int), 49⟩ cleanY4Std3T18 cleanY4Std3T19
private theorem clean_y4_std3_c17 : checkPhTreeDirect [evPhDy4] [] cleanY4Std3B17
    cleanY4Std3T17 = true :=

  checkPhTreeDirect_bisect_eq cleanY4Std3B18 cleanY4Std3B19 (by decide +kernel) clean_y4_std3_c18 clean_y4_std3_c19
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b13`. -/
noncomputable def cleanY4Std3B13 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t13`. -/
noncomputable def cleanY4Std3T13 : LpTreeL2Plus :=
  .bisect 2 ⟨(239 : Int), 99⟩ cleanY4Std3T14 cleanY4Std3T17
private theorem clean_y4_std3_c13 : checkPhTreeDirect [evPhDy4] [] cleanY4Std3B13
    cleanY4Std3T13 = true :=

  checkPhTreeDirect_bisect_eq cleanY4Std3B14 cleanY4Std3B17 (by decide +kernel) clean_y4_std3_c14 clean_y4_std3_c17
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b23`. -/
noncomputable def cleanY4Std3B23 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t23`. -/
noncomputable def cleanY4Std3T23 : LpTreeL2Plus :=
  .concaveSplit 3 0 [] (.dualChol 0 [] (vec6Nat 772879 1000000 1000000 0 291600 291600)) (.monoPin 4
    false 0 [] (.monoPin 5 false 0 [] (.bisect 2 ⟨(239 : Int), 99⟩ (.k2t 0 []) (.bisect 1 ⟨(239 :
    Int), 99⟩ (.k2t 0 []) (.k2t 0 [])))))
private theorem clean_y4_std3_c23 : checkPhTreeDirect [evPhDy4] [] cleanY4Std3B23 cleanY4Std3T23 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b24`. -/
noncomputable def cleanY4Std3B24 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t24`. -/
noncomputable def cleanY4Std3T24 : LpTreeL2Plus :=
  .bisect 2 ⟨(239 : Int), 99⟩ (.monoPin 4 false 0 [] (.k2t 0 [])) (.monoPin 4 false 0 [] (.monoPin 5
    false 0 [] (.k2t 0 [])))
private theorem clean_y4_std3_c24 : checkPhTreeDirect [evPhDy4] [] cleanY4Std3B24 cleanY4Std3T24 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b22`. -/
noncomputable def cleanY4Std3B22 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t22`. -/
noncomputable def cleanY4Std3T22 : LpTreeL2Plus :=
  .bisect 5 ⟨(113 : Int), 49⟩ cleanY4Std3T23 cleanY4Std3T24
private theorem clean_y4_std3_c22 : checkPhTreeDirect [evPhDy4] [] cleanY4Std3B22
    cleanY4Std3T22 = true :=

  checkPhTreeDirect_bisect_eq cleanY4Std3B23 cleanY4Std3B24 (by decide +kernel) clean_y4_std3_c23 clean_y4_std3_c24
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b25`. -/
noncomputable def cleanY4Std3B25 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t25`. -/
noncomputable def cleanY4Std3T25 : LpTreeL2Plus :=
  .bisect 5 ⟨(113 : Int), 49⟩ (.bisect 1 ⟨(239 : Int), 99⟩ (.monoPin 4 false 0 [] (.k2t 0 []))
    (.monoPin 4 false 0 [] (.monoPin 5 false 0 [] (.k2t 0 [])))) (.bisect 3 ⟨(113 : Int), 49⟩ (.k2t
    0 []) (.monoPin 4 false 0 [] (.k2t 0 [])))
private theorem clean_y4_std3_c25 : checkPhTreeDirect [evPhDy4] [] cleanY4Std3B25 cleanY4Std3T25 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b21`. -/
noncomputable def cleanY4Std3B21 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t21`. -/
noncomputable def cleanY4Std3T21 : LpTreeL2Plus :=
  .bisect 4 ⟨(113 : Int), 49⟩ cleanY4Std3T22 cleanY4Std3T25
private theorem clean_y4_std3_c21 : checkPhTreeDirect [evPhDy4] [] cleanY4Std3B21
    cleanY4Std3T21 = true :=

  checkPhTreeDirect_bisect_eq cleanY4Std3B22 cleanY4Std3B25 (by decide +kernel) clean_y4_std3_c22 clean_y4_std3_c25
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b27`. -/
noncomputable def cleanY4Std3B27 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t27`. -/
noncomputable def cleanY4Std3T27 : LpTreeL2Plus :=
  .bisect 5 ⟨(113 : Int), 49⟩ (.concaveSplit 3 0 [] (.k2t 0 []) (.monoPin 4 false 0 [] (.monoPin 5
    false 0 [] (.k2t 0 [])))) (.monoPin 5 false 0 [] (.concaveSplit 3 0 [] (.k2t 0 []) (.k2t 0 [])))
private theorem clean_y4_std3_c27 : checkPhTreeDirect [evPhDy4] [] cleanY4Std3B27 cleanY4Std3T27 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b28`. -/
noncomputable def cleanY4Std3B28 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t28`. -/
noncomputable def cleanY4Std3T28 : LpTreeL2Plus :=
  .monoPin 4 false 0 [] (.bisect 5 ⟨(113 : Int), 49⟩ (.concaveSplit 3 0 [] (.k2t 0 []) (.k2t 0 []))
    (.k2t 0 []))
private theorem clean_y4_std3_c28 : checkPhTreeDirect [evPhDy4] [] cleanY4Std3B28 cleanY4Std3T28 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b26`. -/
noncomputable def cleanY4Std3B26 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t26`. -/
noncomputable def cleanY4Std3T26 : LpTreeL2Plus :=
  .bisect 4 ⟨(113 : Int), 49⟩ cleanY4Std3T27 cleanY4Std3T28
private theorem clean_y4_std3_c26 : checkPhTreeDirect [evPhDy4] [] cleanY4Std3B26
    cleanY4Std3T26 = true :=

  checkPhTreeDirect_bisect_eq cleanY4Std3B27 cleanY4Std3B28 (by decide +kernel) clean_y4_std3_c27 clean_y4_std3_c28
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b20`. -/
noncomputable def cleanY4Std3B20 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t20`. -/
noncomputable def cleanY4Std3T20 : LpTreeL2Plus :=
  .bisect 0 ⟨(113 : Int), 49⟩ cleanY4Std3T21 cleanY4Std3T26
private theorem clean_y4_std3_c20 : checkPhTreeDirect [evPhDy4] [] cleanY4Std3B20
    cleanY4Std3T20 = true :=

  checkPhTreeDirect_bisect_eq cleanY4Std3B21 cleanY4Std3B26 (by decide +kernel) clean_y4_std3_c21 clean_y4_std3_c26
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b12`. -/
noncomputable def cleanY4Std3B12 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t12`. -/
noncomputable def cleanY4Std3T12 : LpTreeL2Plus :=
  .bisect 1 ⟨(113 : Int), 49⟩ cleanY4Std3T13 cleanY4Std3T20
private theorem clean_y4_std3_c12 : checkPhTreeDirect [evPhDy4] [] cleanY4Std3B12
    cleanY4Std3T12 = true :=

  checkPhTreeDirect_bisect_eq cleanY4Std3B13 cleanY4Std3B20 (by decide +kernel) clean_y4_std3_c13 clean_y4_std3_c20
/-- Six-coordinate rational domain for upstream entry `box_clean_y4_std3`. -/
noncomputable def boxCleanY4Std3 : CBox6 :=
  { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 :
    Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 :
    Int), 24⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`tree_clean_y4_std3`. -/
noncomputable def treeCleanY4Std3 : LpTreeL2Plus :=
  .bisect 2 ⟨(113 : Int), 49⟩ cleanY4Std3T1 cleanY4Std3T12
theorem cert_clean_y4_std3 : checkPhTreeDirect [evPhDy4] [] boxCleanY4Std3 treeCleanY4Std3 =
    true :=

  checkPhTreeDirect_bisect_eq cleanY4Std3B1 cleanY4Std3B12 (by decide +kernel) clean_y4_std3_c1 clean_y4_std3_c12

/-! ## `clean_y5_lo` (70 evals) -/
/-- Six-coordinate rational domain for upstream entry `clean_y5_lo_b3`. -/
noncomputable def cleanY5LoB3 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(9657 : Int), 3999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y5_lo_t3`. -/
noncomputable def cleanY5LoT3 : LpTreeL2Plus :=
  .bisect 1 ⟨(113 : Int), 49⟩ (.bisect 4 ⟨(113 : Int), 49⟩ (.monoPin 3 false 0 [] (.k2t 0 []))
    (.monoPin 3 false 0 [] (.k2t 0 []))) (.bisect 4 ⟨(113 : Int), 49⟩ (.monoPin 3 false 0 [] (.k2t 0
    [])) (.monoPin 3 false 0 [] (.k2t 0 [])))
private theorem clean_y5_lo_c3 : checkPhTreeDirect [evPhDy5] [] cleanY5LoB3 cleanY5LoT3 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y5_lo_b4`. -/
noncomputable def cleanY5LoB4 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(9657 : Int), 3999⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(5657 : Int), 1999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y5_lo_t4`. -/
noncomputable def cleanY5LoT4 : LpTreeL2Plus :=
  .bisect 1 ⟨(113 : Int), 49⟩ (.bisect 4 ⟨(113 : Int), 49⟩ (.monoPin 3 false 0 [] (.k2t 0 []))
    (.monoPin 3 false 0 [] (.k2t 0 []))) (.bisect 4 ⟨(113 : Int), 49⟩ (.k2t 0 []) (.quad 0 []))
private theorem clean_y5_lo_c4 : checkPhTreeDirect [evPhDy5] [] cleanY5LoB4 cleanY5LoT4 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y5_lo_b2`. -/
noncomputable def cleanY5LoB2 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(5657 : Int), 1999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y5_lo_t2`. -/
noncomputable def cleanY5LoT2 : LpTreeL2Plus :=
  .bisect 5 ⟨(9657 : Int), 3999⟩ cleanY5LoT3 cleanY5LoT4
private theorem clean_y5_lo_c2 : checkPhTreeDirect [evPhDy5] [] cleanY5LoB2 cleanY5LoT2 = true
    :=

  checkPhTreeDirect_bisect_eq cleanY5LoB3 cleanY5LoB4 (by decide +kernel) clean_y5_lo_c3 clean_y5_lo_c4
/-- Six-coordinate rational domain for upstream entry `clean_y5_lo_b6`. -/
noncomputable def cleanY5LoB6 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(9657 : Int), 3999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y5_lo_t6`. -/
noncomputable def cleanY5LoT6 : LpTreeL2Plus :=
  .bisect 4 ⟨(113 : Int), 49⟩ (.bisect 0 ⟨(239 : Int), 99⟩ (.monoPin 5 false 0 [] (.quad 0 []))
    (.monoPin 5 false 0 [] (.bisect 3 ⟨(557 : Int), 199⟩ (.k2t 0 []) (.k2t 0 [])))) (.bisect 1 ⟨(113
    : Int), 49⟩ (.monoPin 3 false 0 [] (.k2t 0 [])) (.monoPin 3 false 0 [] (.k2t 0 [])))
private theorem clean_y5_lo_c6 : checkPhTreeDirect [evPhDy5] [] cleanY5LoB6 cleanY5LoT6 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y5_lo_b7`. -/
noncomputable def cleanY5LoB7 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(9657 : Int), 3999⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(5657 : Int), 1999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y5_lo_t7`. -/
noncomputable def cleanY5LoT7 : LpTreeL2Plus :=
  .bisect 4 ⟨(113 : Int), 49⟩ (.bisect 0 ⟨(239 : Int), 99⟩ (.monoPin 5 false 0 [] (.k2t 0 []))
    (.monoPin 5 false 0 [] (.k2t 0 []))) (.bisect 1 ⟨(113 : Int), 49⟩ (.monoPin 3 false 0 [] (.k2t 0
    [])) (.quad 0 []))
private theorem clean_y5_lo_c7 : checkPhTreeDirect [evPhDy5] [] cleanY5LoB7 cleanY5LoT7 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y5_lo_b5`. -/
noncomputable def cleanY5LoB5 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(5657 : Int), 1999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y5_lo_t5`. -/
noncomputable def cleanY5LoT5 : LpTreeL2Plus :=
  .bisect 5 ⟨(9657 : Int), 3999⟩ cleanY5LoT6 cleanY5LoT7
private theorem clean_y5_lo_c5 : checkPhTreeDirect [evPhDy5] [] cleanY5LoB5 cleanY5LoT5 = true
    :=

  checkPhTreeDirect_bisect_eq cleanY5LoB6 cleanY5LoB7 (by decide +kernel) clean_y5_lo_c6 clean_y5_lo_c7
/-- Six-coordinate rational domain for upstream entry `clean_y5_lo_b1`. -/
noncomputable def cleanY5LoB1 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(5657 : Int), 1999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y5_lo_t1`. -/
noncomputable def cleanY5LoT1 : LpTreeL2Plus :=
  .bisect 0 ⟨(113 : Int), 49⟩ cleanY5LoT2 cleanY5LoT5
private theorem clean_y5_lo_c1 : checkPhTreeDirect [evPhDy5] [] cleanY5LoB1 cleanY5LoT1 = true
    :=

  checkPhTreeDirect_bisect_eq cleanY5LoB2 cleanY5LoB5 (by decide +kernel) clean_y5_lo_c2 clean_y5_lo_c5
/-- Six-coordinate rational domain for upstream entry `clean_y5_lo_b11`. -/
noncomputable def cleanY5LoB11 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(113 : Int), 49⟩ ⟨(9657 : Int), 3999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y5_lo_t11`. -/
noncomputable def cleanY5LoT11 : LpTreeL2Plus :=
  .bisect 3 ⟨(557 : Int), 199⟩ (.monoPin 3 false 0 [] (.bisect 2 ⟨(239 : Int), 99⟩ (.k2t 0 []) (.k2t
    0 []))) (.monoPin 3 false 0 [] (.quad 0 []))
private theorem clean_y5_lo_c11 : checkPhTreeDirect [evPhDy5] [] cleanY5LoB11 cleanY5LoT11 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y5_lo_b12`. -/
noncomputable def cleanY5LoB12 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(9657 : Int), 3999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y5_lo_t12`. -/
noncomputable def cleanY5LoT12 : LpTreeL2Plus :=
  .bisect 3 ⟨(557 : Int), 199⟩ (.monoPin 3 false 0 [] (.concaveSplit 4 0 [] (.k2t 0 []) (.monoPin 5
    false 0 [] (.k2t 0 [])))) (.monoPin 3 false 0 [] (.concaveSplit 4 0 [] (.k2t 0 []) (.k2t 0 [])))
private theorem clean_y5_lo_c12 : checkPhTreeDirect [evPhDy5] [] cleanY5LoB12 cleanY5LoT12 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y5_lo_b10`. -/
noncomputable def cleanY5LoB10 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(9657 : Int), 3999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y5_lo_t10`. -/
noncomputable def cleanY5LoT10 : LpTreeL2Plus :=
  .bisect 4 ⟨(113 : Int), 49⟩ cleanY5LoT11 cleanY5LoT12
private theorem clean_y5_lo_c10 : checkPhTreeDirect [evPhDy5] [] cleanY5LoB10 cleanY5LoT10 =
    true :=

  checkPhTreeDirect_bisect_eq cleanY5LoB11 cleanY5LoB12 (by decide +kernel) clean_y5_lo_c11 clean_y5_lo_c12
/-- Six-coordinate rational domain for upstream entry `clean_y5_lo_b13`. -/
noncomputable def cleanY5LoB13 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(9657 : Int), 3999⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(5657 : Int), 1999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y5_lo_t13`. -/
noncomputable def cleanY5LoT13 : LpTreeL2Plus :=
  .bisect 4 ⟨(113 : Int), 49⟩ (.bisect 2 ⟨(239 : Int), 99⟩ (.quad 0 []) (.monoPin 3 false 0 [] (.k2t
    0 []))) (.bisect 1 ⟨(113 : Int), 49⟩ (.monoPin 3 false 0 [] (.k2t 0 [])) (.k2t 0 []))
private theorem clean_y5_lo_c13 : checkPhTreeDirect [evPhDy5] [] cleanY5LoB13 cleanY5LoT13 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y5_lo_b9`. -/
noncomputable def cleanY5LoB9 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(5657 : Int), 1999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y5_lo_t9`. -/
noncomputable def cleanY5LoT9 : LpTreeL2Plus :=
  .bisect 5 ⟨(9657 : Int), 3999⟩ cleanY5LoT10 cleanY5LoT13
private theorem clean_y5_lo_c9 : checkPhTreeDirect [evPhDy5] [] cleanY5LoB9 cleanY5LoT9 = true
    :=

  checkPhTreeDirect_bisect_eq cleanY5LoB10 cleanY5LoB13 (by decide +kernel) clean_y5_lo_c10 clean_y5_lo_c13
/-- Six-coordinate rational domain for upstream entry `clean_y5_lo_b16`. -/
noncomputable def cleanY5LoB16 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(113 : Int), 49⟩ ⟨(9657 : Int), 3999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y5_lo_t16`. -/
noncomputable def cleanY5LoT16 : LpTreeL2Plus :=
  .bisect 3 ⟨(557 : Int), 199⟩ (.bisect 0 ⟨(239 : Int), 99⟩ (.k2t 0 []) (.monoPin 3 false 0 [] (.k2t
    0 []))) (.bisect 0 ⟨(239 : Int), 99⟩ (.k2t 0 []) (.k2t 0 []))
private theorem clean_y5_lo_c16 : checkPhTreeDirect [evPhDy5] [] cleanY5LoB16 cleanY5LoT16 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y5_lo_b17`. -/
noncomputable def cleanY5LoB17 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(9657 : Int), 3999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y5_lo_t17`. -/
noncomputable def cleanY5LoT17 : LpTreeL2Plus :=
  .bisect 3 ⟨(557 : Int), 199⟩ (.monoPin 3 false 0 [] (.concaveSplit 4 0 [] (.k2t 0 []) (.monoPin 5
    false 0 [] (.k2t 0 [])))) (.monoPin 3 false 0 [] (.concaveSplit 4 0 [] (.k2t 0 []) (.k2t 0 [])))
private theorem clean_y5_lo_c17 : checkPhTreeDirect [evPhDy5] [] cleanY5LoB17 cleanY5LoT17 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y5_lo_b15`. -/
noncomputable def cleanY5LoB15 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(9657 : Int), 3999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y5_lo_t15`. -/
noncomputable def cleanY5LoT15 : LpTreeL2Plus :=
  .bisect 4 ⟨(113 : Int), 49⟩ cleanY5LoT16 cleanY5LoT17
private theorem clean_y5_lo_c15 : checkPhTreeDirect [evPhDy5] [] cleanY5LoB15 cleanY5LoT15 =
    true :=

  checkPhTreeDirect_bisect_eq cleanY5LoB16 cleanY5LoB17 (by decide +kernel) clean_y5_lo_c16 clean_y5_lo_c17
/-- Six-coordinate rational domain for upstream entry `clean_y5_lo_b18`. -/
noncomputable def cleanY5LoB18 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(9657 : Int), 3999⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(5657 : Int), 1999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y5_lo_t18`. -/
noncomputable def cleanY5LoT18 : LpTreeL2Plus :=
  .bisect 4 ⟨(113 : Int), 49⟩ (.bisect 0 ⟨(239 : Int), 99⟩ (.quad 0 []) (.monoPin 3 false 0 [] (.k2t
    0 []))) (.bisect 1 ⟨(113 : Int), 49⟩ (.monoPin 3 false 0 [] (.k2t 0 [])) (.k2t 0 []))
private theorem clean_y5_lo_c18 : checkPhTreeDirect [evPhDy5] [] cleanY5LoB18 cleanY5LoT18 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y5_lo_b14`. -/
noncomputable def cleanY5LoB14 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(5657 : Int), 1999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y5_lo_t14`. -/
noncomputable def cleanY5LoT14 : LpTreeL2Plus :=
  .bisect 5 ⟨(9657 : Int), 3999⟩ cleanY5LoT15 cleanY5LoT18
private theorem clean_y5_lo_c14 : checkPhTreeDirect [evPhDy5] [] cleanY5LoB14 cleanY5LoT14 =
    true :=

  checkPhTreeDirect_bisect_eq cleanY5LoB15 cleanY5LoB18 (by decide +kernel) clean_y5_lo_c15 clean_y5_lo_c18
/-- Six-coordinate rational domain for upstream entry `clean_y5_lo_b8`. -/
noncomputable def cleanY5LoB8 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(5657 : Int), 1999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y5_lo_t8`. -/
noncomputable def cleanY5LoT8 : LpTreeL2Plus :=
  .bisect 0 ⟨(113 : Int), 49⟩ cleanY5LoT9 cleanY5LoT14
private theorem clean_y5_lo_c8 : checkPhTreeDirect [evPhDy5] [] cleanY5LoB8 cleanY5LoT8 = true
    :=

  checkPhTreeDirect_bisect_eq cleanY5LoB9 cleanY5LoB14 (by decide +kernel) clean_y5_lo_c9 clean_y5_lo_c14
/-- Six-coordinate rational domain for upstream entry `box_clean_y5_lo`. -/
noncomputable def boxCleanY5Lo : CBox6 :=
  { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 :
    Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(63 :
    Int), 24⟩ ⟨(5657 : Int), 1999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`tree_clean_y5_lo`. -/
noncomputable def treeCleanY5Lo : LpTreeL2Plus :=
  .bisect 2 ⟨(113 : Int), 49⟩ cleanY5LoT1 cleanY5LoT8
theorem cert_clean_y5_lo : checkPhTreeDirect [evPhDy5] [] boxCleanY5Lo treeCleanY5Lo = true :=
  checkPhTreeDirect_bisect_eq cleanY5LoB1 cleanY5LoB8 (by decide +kernel) clean_y5_lo_c1 clean_y5_lo_c8

/-! ## `clean_y6_lo` (42 evals) -/
/-- Six-coordinate rational domain for upstream entry `clean_y6_lo_b2`. -/
noncomputable def cleanY6LoB2 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(2 : Int), 0⟩ ⟨(5657 : Int), 1999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y6_lo_t2`. -/
noncomputable def cleanY6LoT2 : LpTreeL2Plus :=
  .bisect 5 ⟨(9657 : Int), 3999⟩ (.bisect 3 ⟨(557 : Int), 199⟩ (.bisect 2 ⟨(113 : Int), 49⟩ (.k2t 0
    []) (.k2t 0 [])) (.bisect 2 ⟨(113 : Int), 49⟩ (.k2t 0 []) (.k2t 0 []))) (.concaveSplit 5 0 []
    (.monoPin 3 false 0 [] (.k2t 0 [])) (.monoPin 3 false 0 [] (.bisect 2 ⟨(113 : Int), 49⟩ (.k2t 0
    []) (.k2t 0 []))))
private theorem clean_y6_lo_c2 : checkPhTreeDirect [evPhDy6] [] cleanY6LoB2 cleanY6LoT2 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y6_lo_b4`. -/
noncomputable def cleanY6LoB4 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(2 : Int), 0⟩ ⟨(9657 : Int), 3999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y6_lo_t4`. -/
noncomputable def cleanY6LoT4 : LpTreeL2Plus :=
  .bisect 3 ⟨(557 : Int), 199⟩ (.bisect 0 ⟨(239 : Int), 99⟩ (.k2t 0 []) (.concaveSplit 5 0 [] (.k2t
    0 []) (.k2t 0 []))) (.bisect 0 ⟨(239 : Int), 99⟩ (.k2t 0 []) (.quad 0 []))
private theorem clean_y6_lo_c4 : checkPhTreeDirect [evPhDy6] [] cleanY6LoB4 cleanY6LoT4 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y6_lo_b5`. -/
noncomputable def cleanY6LoB5 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(9657 : Int), 3999⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(2 : Int), 0⟩ ⟨(5657 : Int), 1999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y6_lo_t5`. -/
noncomputable def cleanY6LoT5 : LpTreeL2Plus :=
  .concaveSplit 5 0 [] (.monoPin 3 false 0 [] (.k2t 0 [])) (.monoPin 3 false 0 [] (.bisect 2 ⟨(113 :
    Int), 49⟩ (.k2t 0 []) (.k2t 0 [])))
private theorem clean_y6_lo_c5 : checkPhTreeDirect [evPhDy6] [] cleanY6LoB5 cleanY6LoT5 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y6_lo_b3`. -/
noncomputable def cleanY6LoB3 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(2 : Int), 0⟩ ⟨(5657 : Int), 1999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y6_lo_t3`. -/
noncomputable def cleanY6LoT3 : LpTreeL2Plus :=
  .bisect 5 ⟨(9657 : Int), 3999⟩ cleanY6LoT4 cleanY6LoT5
private theorem clean_y6_lo_c3 : checkPhTreeDirect [evPhDy6] [] cleanY6LoB3 cleanY6LoT3 = true
    :=

  checkPhTreeDirect_bisect_eq cleanY6LoB4 cleanY6LoB5 (by decide +kernel) clean_y6_lo_c4 clean_y6_lo_c5
/-- Six-coordinate rational domain for upstream entry `clean_y6_lo_b1`. -/
noncomputable def cleanY6LoB1 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(2 : Int), 0⟩ ⟨(5657 : Int), 1999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y6_lo_t1`. -/
noncomputable def cleanY6LoT1 : LpTreeL2Plus :=
  .bisect 0 ⟨(113 : Int), 49⟩ cleanY6LoT2 cleanY6LoT3
private theorem clean_y6_lo_c1 : checkPhTreeDirect [evPhDy6] [] cleanY6LoB1 cleanY6LoT1 = true
    :=

  checkPhTreeDirect_bisect_eq cleanY6LoB2 cleanY6LoB3 (by decide +kernel) clean_y6_lo_c2 clean_y6_lo_c3
/-- Six-coordinate rational domain for upstream entry `clean_y6_lo_b7`. -/
noncomputable def cleanY6LoB7 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(2 : Int), 0⟩ ⟨(5657 : Int), 1999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y6_lo_t7`. -/
noncomputable def cleanY6LoT7 : LpTreeL2Plus :=
  .bisect 5 ⟨(9657 : Int), 3999⟩ (.bisect 3 ⟨(557 : Int), 199⟩ (.bisect 1 ⟨(239 : Int), 99⟩ (.k2t 0
    []) (.k2t 0 [])) (.bisect 1 ⟨(239 : Int), 99⟩ (.k2t 0 []) (.k2t 0 []))) (.concaveSplit 5 0 []
    (.monoPin 3 false 0 [] (.k2t 0 [])) (.monoPin 3 false 0 [] (.bisect 2 ⟨(113 : Int), 49⟩ (.k2t 0
    []) (.k2t 0 []))))
private theorem clean_y6_lo_c7 : checkPhTreeDirect [evPhDy6] [] cleanY6LoB7 cleanY6LoT7 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y6_lo_b8`. -/
noncomputable def cleanY6LoB8 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(2 : Int), 0⟩ ⟨(5657 : Int), 1999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y6_lo_t8`. -/
noncomputable def cleanY6LoT8 : LpTreeL2Plus :=
  .bisect 5 ⟨(9657 : Int), 3999⟩ (.bisect 3 ⟨(557 : Int), 199⟩ (.bisect 0 ⟨(239 : Int), 99⟩ (.k2t 0
    []) (.quad 0 [])) (.bisect 0 ⟨(239 : Int), 99⟩ (.k2t 0 []) (.k2t 0 []))) (.concaveSplit 5 0 []
    (.monoPin 3 false 0 [] (.k2t 0 [])) (.monoPin 3 false 0 [] (.bisect 0 ⟨(239 : Int), 99⟩ (.k2t 0
    []) (.k2t 0 []))))
private theorem clean_y6_lo_c8 : checkPhTreeDirect [evPhDy6] [] cleanY6LoB8 cleanY6LoT8 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y6_lo_b6`. -/
noncomputable def cleanY6LoB6 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(2 : Int), 0⟩ ⟨(5657 : Int), 1999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y6_lo_t6`. -/
noncomputable def cleanY6LoT6 : LpTreeL2Plus :=
  .bisect 0 ⟨(113 : Int), 49⟩ cleanY6LoT7 cleanY6LoT8
private theorem clean_y6_lo_c6 : checkPhTreeDirect [evPhDy6] [] cleanY6LoB6 cleanY6LoT6 = true
    :=

  checkPhTreeDirect_bisect_eq cleanY6LoB7 cleanY6LoB8 (by decide +kernel) clean_y6_lo_c7 clean_y6_lo_c8
/-- Six-coordinate rational domain for upstream entry `box_clean_y6_lo`. -/
noncomputable def boxCleanY6Lo : CBox6 :=
  { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 :
    Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(2 :
    Int), 0⟩ ⟨(5657 : Int), 1999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`tree_clean_y6_lo`. -/
noncomputable def treeCleanY6Lo : LpTreeL2Plus :=
  .bisect 1 ⟨(113 : Int), 49⟩ cleanY6LoT1 cleanY6LoT6
theorem cert_clean_y6_lo : checkPhTreeDirect [evPhDy6] [] boxCleanY6Lo treeCleanY6Lo = true :=
  checkPhTreeDirect_bisect_eq cleanY6LoB1 cleanY6LoB6 (by decide +kernel) clean_y6_lo_c1 clean_y6_lo_c6

end Kepler.Text.Local.QuadDirect
