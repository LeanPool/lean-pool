/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import Std

/-! # Even Table -/

@[expose] public section

namespace Sun273568.Even

/-- The numerical cutoff parameter for the even table construction. -/
def cutoff (a : Nat) : Nat :=
  if a == 32 || a == 3104 then 2272000000
  else if a == 416 || a == 3488 then 416000000
  else if a == 3744 then 96000000
  else 36000000

/-- Check the allowed condition in the even table reduction. -/
def allowed (r : Nat) : Bool :=
  (r % 8 != 7) && (r % 32 != 28) && (r % 128 != 112) && (r % 512 != 448) &&
    (r % 256 != 0)

/-- Check the ok condition in the even table reduction. -/
def ok (a m : Nat) : Bool :=
  (m % 11 != 0) && decide (260 * m ^ 6 ≤ 22 * cutoff a) &&
    allowed ((22 * a + 512 - (4 * m ^ 6) % 512) % 512) &&
    ((22 * a + 1) % 3 == (4 * m ^ 6) % 3) &&
    ((22 * a) % 5 == (4 * m ^ 6) % 5 || (22 * a + 1) % 5 == (4 * m ^ 6) % 5 ||
      (22 * a + 4) % 5 == (4 * m ^ 6) % 5)

/-- Check the check condition in the even table reduction. -/
def check (a : Nat) : Bool :=
  (a % 2 != 0 || a % 64 == 0 || a % 3 == 1) ||
  (List.range 25).any (ok a)

/-- The batch data for the even table construction. -/
def batch (k : Nat) := (List.range 240).all (fun i => check (240 * k + i))

theorem tab0 : batch 0 = true := by decide +kernel

theorem tab1 : batch 1 = true := by decide +kernel

theorem tab2 : batch 2 = true := by decide +kernel

theorem tab3 : batch 3 = true := by decide +kernel

theorem tab4 : batch 4 = true := by decide +kernel

theorem tab5 : batch 5 = true := by decide +kernel

theorem tab6 : batch 6 = true := by decide +kernel

theorem tab7 : batch 7 = true := by decide +kernel

theorem tab8 : batch 8 = true := by decide +kernel

theorem tab9 : batch 9 = true := by decide +kernel

theorem tab10 : batch 10 = true := by decide +kernel

theorem tab11 : batch 11 = true := by decide +kernel

theorem tab12 : batch 12 = true := by decide +kernel

theorem tab13 : batch 13 = true := by decide +kernel

theorem tab14 : batch 14 = true := by decide +kernel

theorem tab15 : batch 15 = true := by decide +kernel

theorem table (a : Nat) (h : a < 3840) : check a = true := by
  have hf : (List.range 16).all batch = true := by
    change [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15].all batch = true
    simp only [List.all_cons, List.all_nil, tab0, tab1, tab2, tab3, tab4, tab5, tab6, tab7, tab8,
      tab9, tab10, tab11, tab12, tab13, tab14, tab15, Bool.and_true]
  have hh := List.all_eq_true.mp hf (a / 240) (List.mem_range.mpr (by omega))
  have hi := List.all_eq_true.mp (show (List.range 240).all (fun i => check (240 * (a / 240) +
    i)) =
      true from hh) (a % 240) (List.mem_range.mpr (by omega))
  rwa [Nat.div_add_mod] at hi

end Sun273568.Even
