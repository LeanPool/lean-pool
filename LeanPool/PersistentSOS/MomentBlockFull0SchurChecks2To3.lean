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
# Integer Schur checks for stages 2 through 3

These kernel checks use only the integer matrix data and the Boolean checker.
-/

public section

namespace PersistentSOS

theorem momentBlockFull0Stage2_checked_firstRows :
    checkIntegerSchurRows (Fin.castAdd 13 : Fin 12 → _)
      momentBlockFull0Stage2 momentBlockFull0Stage3
      (119627585843864631) = true := by
  decide +kernel

theorem momentBlockFull0Stage2_checked_lastRows :
    checkIntegerSchurRows (Fin.natAdd 12 : Fin 13 → _) momentBlockFull0Stage2 momentBlockFull0Stage3
      (119627585843864631) = true := by
  decide +kernel

theorem momentBlockFull0Stage3_checked_firstRows :
    checkIntegerSchurRows (Fin.castAdd 12 : Fin 12 → _)
      momentBlockFull0Stage3 momentBlockFull0Stage4
      (2203657213483261276564022) = true := by
  decide +kernel

theorem momentBlockFull0Stage3_checked_lastRows :
    checkIntegerSchurRows (Fin.natAdd 12 : Fin 12 → _) momentBlockFull0Stage3 momentBlockFull0Stage4
      (2203657213483261276564022) = true := by
  decide +kernel

end PersistentSOS
