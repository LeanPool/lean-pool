/-
Copyright (c) 2026 JD Jones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JD Jones
-/

/-
Adapted from JD-Jones-ASES/persistent-sos, commit
d432ff9a67594cc0fa7a7af1913320b46d2a86db.
Original MIT notice (retained under the permission to sublicense):

MIT License

Copyright (c) 2026 JD Jones

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

module

public import LeanPool.PersistentSOS.MomentBlockFull0Data
public import LeanPool.PersistentSOS.SchurUpdateCheck

/-!
# Integer Schur checks for stages 4 through 6

These kernel checks use only the integer matrix data and the Boolean checker.
-/

public section

namespace PersistentSOS

theorem momentBlockFull0Stage4_checked :
    checkIntegerSchurRows id momentBlockFull0Stage4 momentBlockFull0Stage5
      (37788621552805100777283433380138) = true := by
  refine checkIntegerSchurRows_of_split (leftSize := 11) (rightSize := 12) ?_ ?_
  · decide +kernel
  · decide +kernel

theorem momentBlockFull0Stage5_checked :
    checkIntegerSchurRows id momentBlockFull0Stage5 momentBlockFull0Stage6
      (446401646662782787320944432891295635868) = true := by
  refine checkIntegerSchurRows_of_split (leftSize := 11) (rightSize := 11) ?_ ?_
  · decide +kernel
  · decide +kernel

theorem momentBlockFull0Stage6_checked :
    checkIntegerSchurRows id momentBlockFull0Stage6 momentBlockFull0Stage7
      (1923707158678150201899330964651535171639857294) = true := by
  refine checkIntegerSchurRows_of_split (leftSize := 10) (rightSize := 11) ?_ ?_
  · decide +kernel
  · decide +kernel

end PersistentSOS
