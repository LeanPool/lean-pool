/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Shift.Grid
import Mathlib.Tactic.IntervalCases

/-! # Kernel checks of the radial corrections -/

public section
namespace Lieb.Shift

set_option Elab.async false

theorem pass0 : (row 0).pass = true := by decide +kernel
theorem pass1 : (row 1).pass = true := by decide +kernel
theorem pass2 : (row 2).pass = true := by decide +kernel
theorem pass3 : (row 3).pass = true := by decide +kernel
theorem pass4 : (row 4).pass = true := by decide +kernel
theorem pass5 : (row 5).pass = true := by decide +kernel
theorem pass6 : (row 6).pass = true := by decide +kernel
theorem pass7 : (row 7).pass = true := by decide +kernel
theorem pass8 : (row 8).pass = true := by decide +kernel
theorem pass9 : (row 9).pass = true := by decide +kernel
theorem pass10 : (row 10).pass = true := by decide +kernel
theorem pass11 : (row 11).pass = true := by decide +kernel
theorem pass12 : (row 12).pass = true := by decide +kernel
theorem pass13 : (row 13).pass = true := by decide +kernel
theorem pass14 : (row 14).pass = true := by decide +kernel
theorem pass15 : (row 15).pass = true := by decide +kernel
theorem pass16 : (row 16).pass = true := by decide +kernel
theorem pass17 : (row 17).pass = true := by decide +kernel
theorem pass18 : (row 18).pass = true := by decide +kernel
theorem pass19 : (row 19).pass = true := by decide +kernel
theorem pass20 : (row 20).pass = true := by decide +kernel
theorem pass21 : (row 21).pass = true := by decide +kernel
theorem pass22 : (row 22).pass = true := by decide +kernel
theorem pass23 : (row 23).pass = true := by decide +kernel
theorem pass24 : (row 24).pass = true := by decide +kernel
theorem pass25 : (row 25).pass = true := by decide +kernel
theorem pass26 : (row 26).pass = true := by decide +kernel
theorem pass27 : (row 27).pass = true := by decide +kernel
theorem pass28 : (row 28).pass = true := by decide +kernel
theorem pass29 : (row 29).pass = true := by decide +kernel
theorem pass30 : (row 30).pass = true := by decide +kernel
theorem pass31 : (row 31).pass = true := by decide +kernel
theorem pass32 : (row 32).pass = true := by decide +kernel
theorem pass33 : (row 33).pass = true := by decide +kernel
theorem pass34 : (row 34).pass = true := by decide +kernel
theorem pass35 : (row 35).pass = true := by decide +kernel
theorem pass36 : (row 36).pass = true := by decide +kernel
theorem pass37 : (row 37).pass = true := by decide +kernel
theorem pass38 : (row 38).pass = true := by decide +kernel
theorem pass39 : (row 39).pass = true := by decide +kernel

theorem pass_all (i : ℕ) (hi : i < 40) : (row i).pass = true := by
  interval_cases i
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
  · exact pass4
  · exact pass5
  · exact pass6
  · exact pass7
  · exact pass8
  · exact pass9
  · exact pass10
  · exact pass11
  · exact pass12
  · exact pass13
  · exact pass14
  · exact pass15
  · exact pass16
  · exact pass17
  · exact pass18
  · exact pass19
  · exact pass20
  · exact pass21
  · exact pass22
  · exact pass23
  · exact pass24
  · exact pass25
  · exact pass26
  · exact pass27
  · exact pass28
  · exact pass29
  · exact pass30
  · exact pass31
  · exact pass32
  · exact pass33
  · exact pass34
  · exact pass35
  · exact pass36
  · exact pass37
  · exact pass38
  · exact pass39

end Lieb.Shift
