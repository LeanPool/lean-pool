/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.Totient

/-! # The totient ratio bound

The finite base cases for the induction use the prime-factor recurrence for the totient.
-/

@[expose] public section

namespace GoldbachEnergy

private def checkedSlice := checkTotientRange (2 * ·) ok

private theorem checkedSlice_correct {start size m : ℕ} (checked : checkedSlice start size = true)
    (hstart : start ≤ m) (hend : m < start + size) : ok (2 * m) (2 * m).totient = true :=
  checkTotientRange_correct checked hstart hend

private def Checked (start stop : ℕ) : Prop :=
  ∀ m, start ≤ m → m < stop → ok (2 * m) (2 * m).totient = true

private theorem checkedJoin {left middle right : ℕ} (lower : Checked left middle)
    (upper : Checked middle right) : Checked left right := by
  intro m hleft hright
  by_cases hm : m < middle
  · exact lower m hleft hm
  · exact upper m (le_of_not_gt hm) hright

private theorem checked1 : Checked 1 101 :=
  fun _ hstart hend => checkedSlice_correct (start := 1) (size := 100)
    (by decide +kernel) hstart hend

private theorem checked101 : Checked 101 201 :=
  fun _ hstart hend => checkedSlice_correct (start := 101) (size := 100)
    (by decide +kernel) hstart hend

private theorem checked201 : Checked 201 301 :=
  fun _ hstart hend => checkedSlice_correct (start := 201) (size := 100)
    (by decide +kernel) hstart hend

private theorem checked301 : Checked 301 401 :=
  fun _ hstart hend => checkedSlice_correct (start := 301) (size := 100)
    (by decide +kernel) hstart hend

private theorem checked401 : Checked 401 501 :=
  fun _ hstart hend => checkedSlice_correct (start := 401) (size := 100)
    (by decide +kernel) hstart hend

private theorem checked501 : Checked 501 601 :=
  fun _ hstart hend => checkedSlice_correct (start := 501) (size := 100)
    (by decide +kernel) hstart hend

private theorem checked601 : Checked 601 701 :=
  fun _ hstart hend => checkedSlice_correct (start := 601) (size := 100)
    (by decide +kernel) hstart hend

private theorem checked701 : Checked 701 801 :=
  fun _ hstart hend => checkedSlice_correct (start := 701) (size := 100)
    (by decide +kernel) hstart hend

private theorem checked801 : Checked 801 901 :=
  fun _ hstart hend => checkedSlice_correct (start := 801) (size := 100)
    (by decide +kernel) hstart hend

private theorem checked901 : Checked 901 1001 :=
  fun _ hstart hend => checkedSlice_correct (start := 901) (size := 100)
    (by decide +kernel) hstart hend

private theorem checked1001 : Checked 1001 1101 :=
  fun _ hstart hend => checkedSlice_correct (start := 1001) (size := 100)
    (by decide +kernel) hstart hend

private theorem checked1101 : Checked 1101 1166 :=
  fun _ hstart hend => checkedSlice_correct (start := 1101) (size := 65)
    (by decide +kernel) hstart hend

private theorem checkedTable : Checked 1 1166 :=
  checkedJoin
    (checkedJoin (checkedJoin checked1 (checkedJoin checked101 checked201))
      (checkedJoin checked301 (checkedJoin checked401 checked501)))
    (checkedJoin (checkedJoin checked601 (checkedJoin checked701 checked801))
      (checkedJoin checked901 (checkedJoin checked1001 checked1101)))

/-- A uniform lower bound for the square of the totient above the small-case threshold. -/
theorem phi_ratio (n : ℕ) (h : 2331 ≤ n) : 120 * n < n.totient ^ 2 :=
  all_totient (fun m hstart hend => checkedTable m hstart (by omega)) n h

end GoldbachEnergy
