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
noncomputable def clean_y4_std3_b3 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t3`. -/
noncomputable def clean_y4_std3_t3 : LpTreeL2Plus :=
  .bisect 2 ⟨(213 : Int), 99⟩ (.concaveSplit 3 0 [] (.quad 0 []) (.monoPin 4 false 0 [] (.k2t 0
    []))) (.monoPin 4 false 0 [] (.concaveSplit 3 0 [] (.k2t 0 []) (.k2t 0 [])))
private theorem clean_y4_std3_c3 : checkPhTreeDirect [evPhDy4] [] clean_y4_std3_b3 clean_y4_std3_t3 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b4`. -/
noncomputable def clean_y4_std3_b4 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t4`. -/
noncomputable def clean_y4_std3_t4 : LpTreeL2Plus :=
  .concaveSplit 3 0 [] (.monoPin 4 false 0 [] (.monoPin 5 false 0 [] (.k2t 0 []))) (.monoPin 4 false
    0 [] (.monoPin 5 false 0 [] (.bisect 2 ⟨(213 : Int), 99⟩ (.k2t 0 []) (.k2t 0 []))))
private theorem clean_y4_std3_c4 : checkPhTreeDirect [evPhDy4] [] clean_y4_std3_b4 clean_y4_std3_t4 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b2`. -/
noncomputable def clean_y4_std3_b2 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t2`. -/
noncomputable def clean_y4_std3_t2 : LpTreeL2Plus :=
  .bisect 3 ⟨(113 : Int), 49⟩ clean_y4_std3_t3 clean_y4_std3_t4
private theorem clean_y4_std3_c2 : checkPhTreeDirect [evPhDy4] [] clean_y4_std3_b2 clean_y4_std3_t2
    = true :=

  checkPhTreeDirect_bisect_eq clean_y4_std3_b3 clean_y4_std3_b4 (by decide +kernel) clean_y4_std3_c3 clean_y4_std3_c4
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b7`. -/
noncomputable def clean_y4_std3_b7 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(239 : Int), 99⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t7`. -/
noncomputable def clean_y4_std3_t7 : LpTreeL2Plus :=
  .concaveSplit 3 0 [] (.k2t 0 []) (.monoPin 4 false 0 [] (.monoPin 5 false 0 [] (.k2t 0 [])))
private theorem clean_y4_std3_c7 : checkPhTreeDirect [evPhDy4] [] clean_y4_std3_b7 clean_y4_std3_t7 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b8`. -/
noncomputable def clean_y4_std3_b8 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(239 : Int), 99⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t8`. -/
noncomputable def clean_y4_std3_t8 : LpTreeL2Plus :=
  .bisect 5 ⟨(113 : Int), 49⟩ (.concaveSplit 3 0 [] (.k2t 0 []) (.quad 0 [])) (.monoPin 5 false 0 []
    (.concaveSplit 3 0 [] (.k2t 0 []) (.k2t 0 [])))
private theorem clean_y4_std3_c8 : checkPhTreeDirect [evPhDy4] [] clean_y4_std3_b8 clean_y4_std3_t8 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b6`. -/
noncomputable def clean_y4_std3_b6 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(239 : Int), 99⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t6`. -/
noncomputable def clean_y4_std3_t6 : LpTreeL2Plus :=
  .bisect 4 ⟨(113 : Int), 49⟩ clean_y4_std3_t7 clean_y4_std3_t8
private theorem clean_y4_std3_c6 : checkPhTreeDirect [evPhDy4] [] clean_y4_std3_b6 clean_y4_std3_t6
    = true :=

  checkPhTreeDirect_bisect_eq clean_y4_std3_b7 clean_y4_std3_b8 (by decide +kernel) clean_y4_std3_c7 clean_y4_std3_c8
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b10`. -/
noncomputable def clean_y4_std3_b10 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(239 : Int), 99⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t10`. -/
noncomputable def clean_y4_std3_t10 : LpTreeL2Plus :=
  .monoPin 5 false 0 [] (.concaveSplit 3 0 [] (.k2t 0 []) (.monoPin 4 false 0 [] (.bisect 0 ⟨(113 :
    Int), 49⟩ (.k2t 0 []) (.k2t 0 []))))
private theorem clean_y4_std3_c10 : checkPhTreeDirect [evPhDy4] [] clean_y4_std3_b10 clean_y4_std3_t10 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b11`. -/
noncomputable def clean_y4_std3_b11 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(239 : Int), 99⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t11`. -/
noncomputable def clean_y4_std3_t11 : LpTreeL2Plus :=
  .monoPin 5 false 0 [] (.concaveSplit 3 0 [] (.k2t 0 []) (.monoPin 4 false 0 [] (.k2t 0 [])))
private theorem clean_y4_std3_c11 : checkPhTreeDirect [evPhDy4] [] clean_y4_std3_b11 clean_y4_std3_t11 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b9`. -/
noncomputable def clean_y4_std3_b9 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(239 : Int), 99⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t9`. -/
noncomputable def clean_y4_std3_t9 : LpTreeL2Plus :=
  .bisect 5 ⟨(113 : Int), 49⟩ clean_y4_std3_t10 clean_y4_std3_t11
private theorem clean_y4_std3_c9 : checkPhTreeDirect [evPhDy4] [] clean_y4_std3_b9 clean_y4_std3_t9
    = true :=

  checkPhTreeDirect_bisect_eq clean_y4_std3_b10 clean_y4_std3_b11 (by decide +kernel) clean_y4_std3_c10 clean_y4_std3_c11
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b5`. -/
noncomputable def clean_y4_std3_b5 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t5`. -/
noncomputable def clean_y4_std3_t5 : LpTreeL2Plus :=
  .bisect 1 ⟨(239 : Int), 99⟩ clean_y4_std3_t6 clean_y4_std3_t9
private theorem clean_y4_std3_c5 : checkPhTreeDirect [evPhDy4] [] clean_y4_std3_b5 clean_y4_std3_t5
    = true :=

  checkPhTreeDirect_bisect_eq clean_y4_std3_b6 clean_y4_std3_b9 (by decide +kernel) clean_y4_std3_c6 clean_y4_std3_c9
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b1`. -/
noncomputable def clean_y4_std3_b1 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t1`. -/
noncomputable def clean_y4_std3_t1 : LpTreeL2Plus :=
  .bisect 1 ⟨(113 : Int), 49⟩ clean_y4_std3_t2 clean_y4_std3_t5
private theorem clean_y4_std3_c1 : checkPhTreeDirect [evPhDy4] [] clean_y4_std3_b1 clean_y4_std3_t1
    = true :=

  checkPhTreeDirect_bisect_eq clean_y4_std3_b2 clean_y4_std3_b5 (by decide +kernel) clean_y4_std3_c2 clean_y4_std3_c5
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b15`. -/
noncomputable def clean_y4_std3_b15 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(239 : Int), 99⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t15`. -/
noncomputable def clean_y4_std3_t15 : LpTreeL2Plus :=
  .concaveSplit 3 0 [] (.k2t 0 []) (.monoPin 4 false 0 [] (.monoPin 5 false 0 [] (.k2t 0 [])))
private theorem clean_y4_std3_c15 : checkPhTreeDirect [evPhDy4] [] clean_y4_std3_b15 clean_y4_std3_t15 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b16`. -/
noncomputable def clean_y4_std3_b16 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(239 : Int), 99⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t16`. -/
noncomputable def clean_y4_std3_t16 : LpTreeL2Plus :=
  .bisect 4 ⟨(113 : Int), 49⟩ (.concaveSplit 3 0 [] (.k2t 0 []) (.quad 0 [])) (.monoPin 4 false 0 []
    (.concaveSplit 3 0 [] (.k2t 0 []) (.k2t 0 [])))
private theorem clean_y4_std3_c16 : checkPhTreeDirect [evPhDy4] [] clean_y4_std3_b16 clean_y4_std3_t16 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b14`. -/
noncomputable def clean_y4_std3_b14 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(239 : Int), 99⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t14`. -/
noncomputable def clean_y4_std3_t14 : LpTreeL2Plus :=
  .bisect 5 ⟨(113 : Int), 49⟩ clean_y4_std3_t15 clean_y4_std3_t16
private theorem clean_y4_std3_c14 : checkPhTreeDirect [evPhDy4] [] clean_y4_std3_b14
    clean_y4_std3_t14 = true :=

  checkPhTreeDirect_bisect_eq clean_y4_std3_b15 clean_y4_std3_b16 (by decide +kernel) clean_y4_std3_c15 clean_y4_std3_c16
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b18`. -/
noncomputable def clean_y4_std3_b18 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(239 : Int), 99⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t18`. -/
noncomputable def clean_y4_std3_t18 : LpTreeL2Plus :=
  .monoPin 4 false 0 [] (.concaveSplit 3 0 [] (.k2t 0 []) (.monoPin 5 false 0 [] (.bisect 0 ⟨(113 :
    Int), 49⟩ (.k2t 0 []) (.k2t 0 []))))
private theorem clean_y4_std3_c18 : checkPhTreeDirect [evPhDy4] [] clean_y4_std3_b18 clean_y4_std3_t18 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b19`. -/
noncomputable def clean_y4_std3_b19 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(239 : Int), 99⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t19`. -/
noncomputable def clean_y4_std3_t19 : LpTreeL2Plus :=
  .monoPin 4 false 0 [] (.concaveSplit 3 0 [] (.k2t 0 []) (.monoPin 5 false 0 [] (.k2t 0 [])))
private theorem clean_y4_std3_c19 : checkPhTreeDirect [evPhDy4] [] clean_y4_std3_b19 clean_y4_std3_t19 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b17`. -/
noncomputable def clean_y4_std3_b17 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(239 : Int), 99⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t17`. -/
noncomputable def clean_y4_std3_t17 : LpTreeL2Plus :=
  .bisect 4 ⟨(113 : Int), 49⟩ clean_y4_std3_t18 clean_y4_std3_t19
private theorem clean_y4_std3_c17 : checkPhTreeDirect [evPhDy4] [] clean_y4_std3_b17
    clean_y4_std3_t17 = true :=

  checkPhTreeDirect_bisect_eq clean_y4_std3_b18 clean_y4_std3_b19 (by decide +kernel) clean_y4_std3_c18 clean_y4_std3_c19
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b13`. -/
noncomputable def clean_y4_std3_b13 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t13`. -/
noncomputable def clean_y4_std3_t13 : LpTreeL2Plus :=
  .bisect 2 ⟨(239 : Int), 99⟩ clean_y4_std3_t14 clean_y4_std3_t17
private theorem clean_y4_std3_c13 : checkPhTreeDirect [evPhDy4] [] clean_y4_std3_b13
    clean_y4_std3_t13 = true :=

  checkPhTreeDirect_bisect_eq clean_y4_std3_b14 clean_y4_std3_b17 (by decide +kernel) clean_y4_std3_c14 clean_y4_std3_c17
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b23`. -/
noncomputable def clean_y4_std3_b23 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t23`. -/
noncomputable def clean_y4_std3_t23 : LpTreeL2Plus :=
  .concaveSplit 3 0 [] (.dualChol 0 [] (vec6Nat 772879 1000000 1000000 0 291600 291600)) (.monoPin 4
    false 0 [] (.monoPin 5 false 0 [] (.bisect 2 ⟨(239 : Int), 99⟩ (.k2t 0 []) (.bisect 1 ⟨(239 :
    Int), 99⟩ (.k2t 0 []) (.k2t 0 [])))))
private theorem clean_y4_std3_c23 : checkPhTreeDirect [evPhDy4] [] clean_y4_std3_b23 clean_y4_std3_t23 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b24`. -/
noncomputable def clean_y4_std3_b24 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t24`. -/
noncomputable def clean_y4_std3_t24 : LpTreeL2Plus :=
  .bisect 2 ⟨(239 : Int), 99⟩ (.monoPin 4 false 0 [] (.k2t 0 [])) (.monoPin 4 false 0 [] (.monoPin 5
    false 0 [] (.k2t 0 [])))
private theorem clean_y4_std3_c24 : checkPhTreeDirect [evPhDy4] [] clean_y4_std3_b24 clean_y4_std3_t24 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b22`. -/
noncomputable def clean_y4_std3_b22 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t22`. -/
noncomputable def clean_y4_std3_t22 : LpTreeL2Plus :=
  .bisect 5 ⟨(113 : Int), 49⟩ clean_y4_std3_t23 clean_y4_std3_t24
private theorem clean_y4_std3_c22 : checkPhTreeDirect [evPhDy4] [] clean_y4_std3_b22
    clean_y4_std3_t22 = true :=

  checkPhTreeDirect_bisect_eq clean_y4_std3_b23 clean_y4_std3_b24 (by decide +kernel) clean_y4_std3_c23 clean_y4_std3_c24
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b25`. -/
noncomputable def clean_y4_std3_b25 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t25`. -/
noncomputable def clean_y4_std3_t25 : LpTreeL2Plus :=
  .bisect 5 ⟨(113 : Int), 49⟩ (.bisect 1 ⟨(239 : Int), 99⟩ (.monoPin 4 false 0 [] (.k2t 0 []))
    (.monoPin 4 false 0 [] (.monoPin 5 false 0 [] (.k2t 0 [])))) (.bisect 3 ⟨(113 : Int), 49⟩ (.k2t
    0 []) (.monoPin 4 false 0 [] (.k2t 0 [])))
private theorem clean_y4_std3_c25 : checkPhTreeDirect [evPhDy4] [] clean_y4_std3_b25 clean_y4_std3_t25 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b21`. -/
noncomputable def clean_y4_std3_b21 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t21`. -/
noncomputable def clean_y4_std3_t21 : LpTreeL2Plus :=
  .bisect 4 ⟨(113 : Int), 49⟩ clean_y4_std3_t22 clean_y4_std3_t25
private theorem clean_y4_std3_c21 : checkPhTreeDirect [evPhDy4] [] clean_y4_std3_b21
    clean_y4_std3_t21 = true :=

  checkPhTreeDirect_bisect_eq clean_y4_std3_b22 clean_y4_std3_b25 (by decide +kernel) clean_y4_std3_c22 clean_y4_std3_c25
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b27`. -/
noncomputable def clean_y4_std3_b27 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t27`. -/
noncomputable def clean_y4_std3_t27 : LpTreeL2Plus :=
  .bisect 5 ⟨(113 : Int), 49⟩ (.concaveSplit 3 0 [] (.k2t 0 []) (.monoPin 4 false 0 [] (.monoPin 5
    false 0 [] (.k2t 0 [])))) (.monoPin 5 false 0 [] (.concaveSplit 3 0 [] (.k2t 0 []) (.k2t 0 [])))
private theorem clean_y4_std3_c27 : checkPhTreeDirect [evPhDy4] [] clean_y4_std3_b27 clean_y4_std3_t27 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b28`. -/
noncomputable def clean_y4_std3_b28 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t28`. -/
noncomputable def clean_y4_std3_t28 : LpTreeL2Plus :=
  .monoPin 4 false 0 [] (.bisect 5 ⟨(113 : Int), 49⟩ (.concaveSplit 3 0 [] (.k2t 0 []) (.k2t 0 []))
    (.k2t 0 []))
private theorem clean_y4_std3_c28 : checkPhTreeDirect [evPhDy4] [] clean_y4_std3_b28 clean_y4_std3_t28 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b26`. -/
noncomputable def clean_y4_std3_b26 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t26`. -/
noncomputable def clean_y4_std3_t26 : LpTreeL2Plus :=
  .bisect 4 ⟨(113 : Int), 49⟩ clean_y4_std3_t27 clean_y4_std3_t28
private theorem clean_y4_std3_c26 : checkPhTreeDirect [evPhDy4] [] clean_y4_std3_b26
    clean_y4_std3_t26 = true :=

  checkPhTreeDirect_bisect_eq clean_y4_std3_b27 clean_y4_std3_b28 (by decide +kernel) clean_y4_std3_c27 clean_y4_std3_c28
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b20`. -/
noncomputable def clean_y4_std3_b20 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t20`. -/
noncomputable def clean_y4_std3_t20 : LpTreeL2Plus :=
  .bisect 0 ⟨(113 : Int), 49⟩ clean_y4_std3_t21 clean_y4_std3_t26
private theorem clean_y4_std3_c20 : checkPhTreeDirect [evPhDy4] [] clean_y4_std3_b20
    clean_y4_std3_t20 = true :=

  checkPhTreeDirect_bisect_eq clean_y4_std3_b21 clean_y4_std3_b26 (by decide +kernel) clean_y4_std3_c21 clean_y4_std3_c26
/-- Six-coordinate rational domain for upstream entry `clean_y4_std3_b12`. -/
noncomputable def clean_y4_std3_b12 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y4_std3_t12`. -/
noncomputable def clean_y4_std3_t12 : LpTreeL2Plus :=
  .bisect 1 ⟨(113 : Int), 49⟩ clean_y4_std3_t13 clean_y4_std3_t20
private theorem clean_y4_std3_c12 : checkPhTreeDirect [evPhDy4] [] clean_y4_std3_b12
    clean_y4_std3_t12 = true :=

  checkPhTreeDirect_bisect_eq clean_y4_std3_b13 clean_y4_std3_b20 (by decide +kernel) clean_y4_std3_c13 clean_y4_std3_c20
/-- Six-coordinate rational domain for upstream entry `box_clean_y4_std3`. -/
noncomputable def box_clean_y4_std3 : CBox6 :=
  { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 :
    Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 :
    Int), 24⟩ ⟨(63 : Int), 24⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`tree_clean_y4_std3`. -/
noncomputable def tree_clean_y4_std3 : LpTreeL2Plus :=
  .bisect 2 ⟨(113 : Int), 49⟩ clean_y4_std3_t1 clean_y4_std3_t12
theorem cert_clean_y4_std3 : checkPhTreeDirect [evPhDy4] [] box_clean_y4_std3 tree_clean_y4_std3 =
    true :=

  checkPhTreeDirect_bisect_eq clean_y4_std3_b1 clean_y4_std3_b12 (by decide +kernel) clean_y4_std3_c1 clean_y4_std3_c12

/-! ## `clean_y5_lo` (70 evals) -/
/-- Six-coordinate rational domain for upstream entry `clean_y5_lo_b3`. -/
noncomputable def clean_y5_lo_b3 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(9657 : Int), 3999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y5_lo_t3`. -/
noncomputable def clean_y5_lo_t3 : LpTreeL2Plus :=
  .bisect 1 ⟨(113 : Int), 49⟩ (.bisect 4 ⟨(113 : Int), 49⟩ (.monoPin 3 false 0 [] (.k2t 0 []))
    (.monoPin 3 false 0 [] (.k2t 0 []))) (.bisect 4 ⟨(113 : Int), 49⟩ (.monoPin 3 false 0 [] (.k2t 0
    [])) (.monoPin 3 false 0 [] (.k2t 0 [])))
private theorem clean_y5_lo_c3 : checkPhTreeDirect [evPhDy5] [] clean_y5_lo_b3 clean_y5_lo_t3 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y5_lo_b4`. -/
noncomputable def clean_y5_lo_b4 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(9657 : Int), 3999⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(5657 : Int), 1999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y5_lo_t4`. -/
noncomputable def clean_y5_lo_t4 : LpTreeL2Plus :=
  .bisect 1 ⟨(113 : Int), 49⟩ (.bisect 4 ⟨(113 : Int), 49⟩ (.monoPin 3 false 0 [] (.k2t 0 []))
    (.monoPin 3 false 0 [] (.k2t 0 []))) (.bisect 4 ⟨(113 : Int), 49⟩ (.k2t 0 []) (.quad 0 []))
private theorem clean_y5_lo_c4 : checkPhTreeDirect [evPhDy5] [] clean_y5_lo_b4 clean_y5_lo_t4 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y5_lo_b2`. -/
noncomputable def clean_y5_lo_b2 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(5657 : Int), 1999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y5_lo_t2`. -/
noncomputable def clean_y5_lo_t2 : LpTreeL2Plus :=
  .bisect 5 ⟨(9657 : Int), 3999⟩ clean_y5_lo_t3 clean_y5_lo_t4
private theorem clean_y5_lo_c2 : checkPhTreeDirect [evPhDy5] [] clean_y5_lo_b2 clean_y5_lo_t2 = true
    :=

  checkPhTreeDirect_bisect_eq clean_y5_lo_b3 clean_y5_lo_b4 (by decide +kernel) clean_y5_lo_c3 clean_y5_lo_c4
/-- Six-coordinate rational domain for upstream entry `clean_y5_lo_b6`. -/
noncomputable def clean_y5_lo_b6 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(9657 : Int), 3999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y5_lo_t6`. -/
noncomputable def clean_y5_lo_t6 : LpTreeL2Plus :=
  .bisect 4 ⟨(113 : Int), 49⟩ (.bisect 0 ⟨(239 : Int), 99⟩ (.monoPin 5 false 0 [] (.quad 0 []))
    (.monoPin 5 false 0 [] (.bisect 3 ⟨(557 : Int), 199⟩ (.k2t 0 []) (.k2t 0 [])))) (.bisect 1 ⟨(113
    : Int), 49⟩ (.monoPin 3 false 0 [] (.k2t 0 [])) (.monoPin 3 false 0 [] (.k2t 0 [])))
private theorem clean_y5_lo_c6 : checkPhTreeDirect [evPhDy5] [] clean_y5_lo_b6 clean_y5_lo_t6 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y5_lo_b7`. -/
noncomputable def clean_y5_lo_b7 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(9657 : Int), 3999⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(5657 : Int), 1999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y5_lo_t7`. -/
noncomputable def clean_y5_lo_t7 : LpTreeL2Plus :=
  .bisect 4 ⟨(113 : Int), 49⟩ (.bisect 0 ⟨(239 : Int), 99⟩ (.monoPin 5 false 0 [] (.k2t 0 []))
    (.monoPin 5 false 0 [] (.k2t 0 []))) (.bisect 1 ⟨(113 : Int), 49⟩ (.monoPin 3 false 0 [] (.k2t 0
    [])) (.quad 0 []))
private theorem clean_y5_lo_c7 : checkPhTreeDirect [evPhDy5] [] clean_y5_lo_b7 clean_y5_lo_t7 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y5_lo_b5`. -/
noncomputable def clean_y5_lo_b5 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(5657 : Int), 1999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y5_lo_t5`. -/
noncomputable def clean_y5_lo_t5 : LpTreeL2Plus :=
  .bisect 5 ⟨(9657 : Int), 3999⟩ clean_y5_lo_t6 clean_y5_lo_t7
private theorem clean_y5_lo_c5 : checkPhTreeDirect [evPhDy5] [] clean_y5_lo_b5 clean_y5_lo_t5 = true
    :=

  checkPhTreeDirect_bisect_eq clean_y5_lo_b6 clean_y5_lo_b7 (by decide +kernel) clean_y5_lo_c6 clean_y5_lo_c7
/-- Six-coordinate rational domain for upstream entry `clean_y5_lo_b1`. -/
noncomputable def clean_y5_lo_b1 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(5657 : Int), 1999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y5_lo_t1`. -/
noncomputable def clean_y5_lo_t1 : LpTreeL2Plus :=
  .bisect 0 ⟨(113 : Int), 49⟩ clean_y5_lo_t2 clean_y5_lo_t5
private theorem clean_y5_lo_c1 : checkPhTreeDirect [evPhDy5] [] clean_y5_lo_b1 clean_y5_lo_t1 = true
    :=

  checkPhTreeDirect_bisect_eq clean_y5_lo_b2 clean_y5_lo_b5 (by decide +kernel) clean_y5_lo_c2 clean_y5_lo_c5
/-- Six-coordinate rational domain for upstream entry `clean_y5_lo_b11`. -/
noncomputable def clean_y5_lo_b11 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(113 : Int), 49⟩ ⟨(9657 : Int), 3999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y5_lo_t11`. -/
noncomputable def clean_y5_lo_t11 : LpTreeL2Plus :=
  .bisect 3 ⟨(557 : Int), 199⟩ (.monoPin 3 false 0 [] (.bisect 2 ⟨(239 : Int), 99⟩ (.k2t 0 []) (.k2t
    0 []))) (.monoPin 3 false 0 [] (.quad 0 []))
private theorem clean_y5_lo_c11 : checkPhTreeDirect [evPhDy5] [] clean_y5_lo_b11 clean_y5_lo_t11 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y5_lo_b12`. -/
noncomputable def clean_y5_lo_b12 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(9657 : Int), 3999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y5_lo_t12`. -/
noncomputable def clean_y5_lo_t12 : LpTreeL2Plus :=
  .bisect 3 ⟨(557 : Int), 199⟩ (.monoPin 3 false 0 [] (.concaveSplit 4 0 [] (.k2t 0 []) (.monoPin 5
    false 0 [] (.k2t 0 [])))) (.monoPin 3 false 0 [] (.concaveSplit 4 0 [] (.k2t 0 []) (.k2t 0 [])))
private theorem clean_y5_lo_c12 : checkPhTreeDirect [evPhDy5] [] clean_y5_lo_b12 clean_y5_lo_t12 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y5_lo_b10`. -/
noncomputable def clean_y5_lo_b10 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(9657 : Int), 3999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y5_lo_t10`. -/
noncomputable def clean_y5_lo_t10 : LpTreeL2Plus :=
  .bisect 4 ⟨(113 : Int), 49⟩ clean_y5_lo_t11 clean_y5_lo_t12
private theorem clean_y5_lo_c10 : checkPhTreeDirect [evPhDy5] [] clean_y5_lo_b10 clean_y5_lo_t10 =
    true :=

  checkPhTreeDirect_bisect_eq clean_y5_lo_b11 clean_y5_lo_b12 (by decide +kernel) clean_y5_lo_c11 clean_y5_lo_c12
/-- Six-coordinate rational domain for upstream entry `clean_y5_lo_b13`. -/
noncomputable def clean_y5_lo_b13 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(9657 : Int), 3999⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(5657 : Int), 1999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y5_lo_t13`. -/
noncomputable def clean_y5_lo_t13 : LpTreeL2Plus :=
  .bisect 4 ⟨(113 : Int), 49⟩ (.bisect 2 ⟨(239 : Int), 99⟩ (.quad 0 []) (.monoPin 3 false 0 [] (.k2t
    0 []))) (.bisect 1 ⟨(113 : Int), 49⟩ (.monoPin 3 false 0 [] (.k2t 0 [])) (.k2t 0 []))
private theorem clean_y5_lo_c13 : checkPhTreeDirect [evPhDy5] [] clean_y5_lo_b13 clean_y5_lo_t13 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y5_lo_b9`. -/
noncomputable def clean_y5_lo_b9 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(5657 : Int), 1999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y5_lo_t9`. -/
noncomputable def clean_y5_lo_t9 : LpTreeL2Plus :=
  .bisect 5 ⟨(9657 : Int), 3999⟩ clean_y5_lo_t10 clean_y5_lo_t13
private theorem clean_y5_lo_c9 : checkPhTreeDirect [evPhDy5] [] clean_y5_lo_b9 clean_y5_lo_t9 = true
    :=

  checkPhTreeDirect_bisect_eq clean_y5_lo_b10 clean_y5_lo_b13 (by decide +kernel) clean_y5_lo_c10 clean_y5_lo_c13
/-- Six-coordinate rational domain for upstream entry `clean_y5_lo_b16`. -/
noncomputable def clean_y5_lo_b16 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(113 : Int), 49⟩ ⟨(9657 : Int), 3999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y5_lo_t16`. -/
noncomputable def clean_y5_lo_t16 : LpTreeL2Plus :=
  .bisect 3 ⟨(557 : Int), 199⟩ (.bisect 0 ⟨(239 : Int), 99⟩ (.k2t 0 []) (.monoPin 3 false 0 [] (.k2t
    0 []))) (.bisect 0 ⟨(239 : Int), 99⟩ (.k2t 0 []) (.k2t 0 []))
private theorem clean_y5_lo_c16 : checkPhTreeDirect [evPhDy5] [] clean_y5_lo_b16 clean_y5_lo_t16 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y5_lo_b17`. -/
noncomputable def clean_y5_lo_b17 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(9657 : Int), 3999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y5_lo_t17`. -/
noncomputable def clean_y5_lo_t17 : LpTreeL2Plus :=
  .bisect 3 ⟨(557 : Int), 199⟩ (.monoPin 3 false 0 [] (.concaveSplit 4 0 [] (.k2t 0 []) (.monoPin 5
    false 0 [] (.k2t 0 [])))) (.monoPin 3 false 0 [] (.concaveSplit 4 0 [] (.k2t 0 []) (.k2t 0 [])))
private theorem clean_y5_lo_c17 : checkPhTreeDirect [evPhDy5] [] clean_y5_lo_b17 clean_y5_lo_t17 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y5_lo_b15`. -/
noncomputable def clean_y5_lo_b15 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(9657 : Int), 3999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y5_lo_t15`. -/
noncomputable def clean_y5_lo_t15 : LpTreeL2Plus :=
  .bisect 4 ⟨(113 : Int), 49⟩ clean_y5_lo_t16 clean_y5_lo_t17
private theorem clean_y5_lo_c15 : checkPhTreeDirect [evPhDy5] [] clean_y5_lo_b15 clean_y5_lo_t15 =
    true :=

  checkPhTreeDirect_bisect_eq clean_y5_lo_b16 clean_y5_lo_b17 (by decide +kernel) clean_y5_lo_c16 clean_y5_lo_c17
/-- Six-coordinate rational domain for upstream entry `clean_y5_lo_b18`. -/
noncomputable def clean_y5_lo_b18 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(9657 : Int), 3999⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(5657 : Int), 1999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y5_lo_t18`. -/
noncomputable def clean_y5_lo_t18 : LpTreeL2Plus :=
  .bisect 4 ⟨(113 : Int), 49⟩ (.bisect 0 ⟨(239 : Int), 99⟩ (.quad 0 []) (.monoPin 3 false 0 [] (.k2t
    0 []))) (.bisect 1 ⟨(113 : Int), 49⟩ (.monoPin 3 false 0 [] (.k2t 0 [])) (.k2t 0 []))
private theorem clean_y5_lo_c18 : checkPhTreeDirect [evPhDy5] [] clean_y5_lo_b18 clean_y5_lo_t18 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y5_lo_b14`. -/
noncomputable def clean_y5_lo_b14 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(5657 : Int), 1999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y5_lo_t14`. -/
noncomputable def clean_y5_lo_t14 : LpTreeL2Plus :=
  .bisect 5 ⟨(9657 : Int), 3999⟩ clean_y5_lo_t15 clean_y5_lo_t18
private theorem clean_y5_lo_c14 : checkPhTreeDirect [evPhDy5] [] clean_y5_lo_b14 clean_y5_lo_t14 =
    true :=

  checkPhTreeDirect_bisect_eq clean_y5_lo_b15 clean_y5_lo_b18 (by decide +kernel) clean_y5_lo_c15 clean_y5_lo_c18
/-- Six-coordinate rational domain for upstream entry `clean_y5_lo_b8`. -/
noncomputable def clean_y5_lo_b8 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(5657 : Int), 1999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y5_lo_t8`. -/
noncomputable def clean_y5_lo_t8 : LpTreeL2Plus :=
  .bisect 0 ⟨(113 : Int), 49⟩ clean_y5_lo_t9 clean_y5_lo_t14
private theorem clean_y5_lo_c8 : checkPhTreeDirect [evPhDy5] [] clean_y5_lo_b8 clean_y5_lo_t8 = true
    :=

  checkPhTreeDirect_bisect_eq clean_y5_lo_b9 clean_y5_lo_b14 (by decide +kernel) clean_y5_lo_c9 clean_y5_lo_c14
/-- Six-coordinate rational domain for upstream entry `box_clean_y5_lo`. -/
noncomputable def box_clean_y5_lo : CBox6 :=
  { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 :
    Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(63 :
    Int), 24⟩ ⟨(5657 : Int), 1999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`tree_clean_y5_lo`. -/
noncomputable def tree_clean_y5_lo : LpTreeL2Plus :=
  .bisect 2 ⟨(113 : Int), 49⟩ clean_y5_lo_t1 clean_y5_lo_t8
theorem cert_clean_y5_lo : checkPhTreeDirect [evPhDy5] [] box_clean_y5_lo tree_clean_y5_lo = true :=
  checkPhTreeDirect_bisect_eq clean_y5_lo_b1 clean_y5_lo_b8 (by decide +kernel) clean_y5_lo_c1 clean_y5_lo_c8

/-! ## `clean_y6_lo` (42 evals) -/
/-- Six-coordinate rational domain for upstream entry `clean_y6_lo_b2`. -/
noncomputable def clean_y6_lo_b2 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(2 : Int), 0⟩ ⟨(5657 : Int), 1999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y6_lo_t2`. -/
noncomputable def clean_y6_lo_t2 : LpTreeL2Plus :=
  .bisect 5 ⟨(9657 : Int), 3999⟩ (.bisect 3 ⟨(557 : Int), 199⟩ (.bisect 2 ⟨(113 : Int), 49⟩ (.k2t 0
    []) (.k2t 0 [])) (.bisect 2 ⟨(113 : Int), 49⟩ (.k2t 0 []) (.k2t 0 []))) (.concaveSplit 5 0 []
    (.monoPin 3 false 0 [] (.k2t 0 [])) (.monoPin 3 false 0 [] (.bisect 2 ⟨(113 : Int), 49⟩ (.k2t 0
    []) (.k2t 0 []))))
private theorem clean_y6_lo_c2 : checkPhTreeDirect [evPhDy6] [] clean_y6_lo_b2 clean_y6_lo_t2 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y6_lo_b4`. -/
noncomputable def clean_y6_lo_b4 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(2 : Int), 0⟩ ⟨(9657 : Int), 3999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y6_lo_t4`. -/
noncomputable def clean_y6_lo_t4 : LpTreeL2Plus :=
  .bisect 3 ⟨(557 : Int), 199⟩ (.bisect 0 ⟨(239 : Int), 99⟩ (.k2t 0 []) (.concaveSplit 5 0 [] (.k2t
    0 []) (.k2t 0 []))) (.bisect 0 ⟨(239 : Int), 99⟩ (.k2t 0 []) (.quad 0 []))
private theorem clean_y6_lo_c4 : checkPhTreeDirect [evPhDy6] [] clean_y6_lo_b4 clean_y6_lo_t4 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y6_lo_b5`. -/
noncomputable def clean_y6_lo_b5 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(9657 : Int), 3999⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(2 : Int), 0⟩ ⟨(5657 : Int), 1999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y6_lo_t5`. -/
noncomputable def clean_y6_lo_t5 : LpTreeL2Plus :=
  .concaveSplit 5 0 [] (.monoPin 3 false 0 [] (.k2t 0 [])) (.monoPin 3 false 0 [] (.bisect 2 ⟨(113 :
    Int), 49⟩ (.k2t 0 []) (.k2t 0 [])))
private theorem clean_y6_lo_c5 : checkPhTreeDirect [evPhDy6] [] clean_y6_lo_b5 clean_y6_lo_t5 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y6_lo_b3`. -/
noncomputable def clean_y6_lo_b3 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(2 : Int), 0⟩ ⟨(5657 : Int), 1999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y6_lo_t3`. -/
noncomputable def clean_y6_lo_t3 : LpTreeL2Plus :=
  .bisect 5 ⟨(9657 : Int), 3999⟩ clean_y6_lo_t4 clean_y6_lo_t5
private theorem clean_y6_lo_c3 : checkPhTreeDirect [evPhDy6] [] clean_y6_lo_b3 clean_y6_lo_t3 = true
    :=

  checkPhTreeDirect_bisect_eq clean_y6_lo_b4 clean_y6_lo_b5 (by decide +kernel) clean_y6_lo_c4 clean_y6_lo_c5
/-- Six-coordinate rational domain for upstream entry `clean_y6_lo_b1`. -/
noncomputable def clean_y6_lo_b1 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(2 : Int), 0⟩ ⟨(5657 : Int), 1999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y6_lo_t1`. -/
noncomputable def clean_y6_lo_t1 : LpTreeL2Plus :=
  .bisect 0 ⟨(113 : Int), 49⟩ clean_y6_lo_t2 clean_y6_lo_t3
private theorem clean_y6_lo_c1 : checkPhTreeDirect [evPhDy6] [] clean_y6_lo_b1 clean_y6_lo_t1 = true
    :=

  checkPhTreeDirect_bisect_eq clean_y6_lo_b2 clean_y6_lo_b3 (by decide +kernel) clean_y6_lo_c2 clean_y6_lo_c3
/-- Six-coordinate rational domain for upstream entry `clean_y6_lo_b7`. -/
noncomputable def clean_y6_lo_b7 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(2 : Int), 0⟩ ⟨(5657 : Int), 1999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y6_lo_t7`. -/
noncomputable def clean_y6_lo_t7 : LpTreeL2Plus :=
  .bisect 5 ⟨(9657 : Int), 3999⟩ (.bisect 3 ⟨(557 : Int), 199⟩ (.bisect 1 ⟨(239 : Int), 99⟩ (.k2t 0
    []) (.k2t 0 [])) (.bisect 1 ⟨(239 : Int), 99⟩ (.k2t 0 []) (.k2t 0 []))) (.concaveSplit 5 0 []
    (.monoPin 3 false 0 [] (.k2t 0 [])) (.monoPin 3 false 0 [] (.bisect 2 ⟨(113 : Int), 49⟩ (.k2t 0
    []) (.k2t 0 []))))
private theorem clean_y6_lo_c7 : checkPhTreeDirect [evPhDy6] [] clean_y6_lo_b7 clean_y6_lo_t7 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y6_lo_b8`. -/
noncomputable def clean_y6_lo_b8 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(2 : Int), 0⟩ ⟨(5657 : Int), 1999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y6_lo_t8`. -/
noncomputable def clean_y6_lo_t8 : LpTreeL2Plus :=
  .bisect 5 ⟨(9657 : Int), 3999⟩ (.bisect 3 ⟨(557 : Int), 199⟩ (.bisect 0 ⟨(239 : Int), 99⟩ (.k2t 0
    []) (.quad 0 [])) (.bisect 0 ⟨(239 : Int), 99⟩ (.k2t 0 []) (.k2t 0 []))) (.concaveSplit 5 0 []
    (.monoPin 3 false 0 [] (.k2t 0 [])) (.monoPin 3 false 0 [] (.bisect 0 ⟨(239 : Int), 99⟩ (.k2t 0
    []) (.k2t 0 []))))
private theorem clean_y6_lo_c8 : checkPhTreeDirect [evPhDy6] [] clean_y6_lo_b8 clean_y6_lo_t8 = true := by decide +kernel
/-- Six-coordinate rational domain for upstream entry `clean_y6_lo_b6`. -/
noncomputable def clean_y6_lo_b6 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(2 : Int), 0⟩ ⟨(5657 : Int), 1999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`clean_y6_lo_t6`. -/
noncomputable def clean_y6_lo_t6 : LpTreeL2Plus :=
  .bisect 0 ⟨(113 : Int), 49⟩ clean_y6_lo_t7 clean_y6_lo_t8
private theorem clean_y6_lo_c6 : checkPhTreeDirect [evPhDy6] [] clean_y6_lo_b6 clean_y6_lo_t6 = true
    :=

  checkPhTreeDirect_bisect_eq clean_y6_lo_b7 clean_y6_lo_b8 (by decide +kernel) clean_y6_lo_c7 clean_y6_lo_c8
/-- Six-coordinate rational domain for upstream entry `box_clean_y6_lo`. -/
noncomputable def box_clean_y6_lo : CBox6 :=
  { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 :
    Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(2 :
    Int), 0⟩ ⟨(5657 : Int), 1999⟩ }
/-- Interval proof tree for the linear-programming inequality for upstream entry
`tree_clean_y6_lo`. -/
noncomputable def tree_clean_y6_lo : LpTreeL2Plus :=
  .bisect 1 ⟨(113 : Int), 49⟩ clean_y6_lo_t1 clean_y6_lo_t6
theorem cert_clean_y6_lo : checkPhTreeDirect [evPhDy6] [] box_clean_y6_lo tree_clean_y6_lo = true :=
  checkPhTreeDirect_bisect_eq clean_y6_lo_b1 clean_y6_lo_b6 (by decide +kernel) clean_y6_lo_c1 clean_y6_lo_c6

end Kepler.Text.Local.QuadDirect
