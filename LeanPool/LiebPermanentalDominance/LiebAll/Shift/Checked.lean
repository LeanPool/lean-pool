/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Shift.Checked.Rows00To04
public import LeanPool.LiebPermanentalDominance.LiebAll.Shift.Checked.Rows05To09
public import LeanPool.LiebPermanentalDominance.LiebAll.Shift.Checked.Rows10To14
public import LeanPool.LiebPermanentalDominance.LiebAll.Shift.Checked.Rows15To19
public import LeanPool.LiebPermanentalDominance.LiebAll.Shift.Checked.Rows20To24
public import LeanPool.LiebPermanentalDominance.LiebAll.Shift.Checked.Rows25To29
public import LeanPool.LiebPermanentalDominance.LiebAll.Shift.Checked.Rows30To34
public import LeanPool.LiebPermanentalDominance.LiebAll.Shift.Checked.Rows35To39
import Mathlib.Tactic.IntervalCases

/-! # Kernel checks of the radial corrections -/

public section

namespace Lieb.Shift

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
