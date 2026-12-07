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
# Integer Schur checks for stages 10 through 15

These kernel checks use only the integer matrix data and the Boolean checker.
-/

public section

namespace PersistentSOS

theorem momentBlockFull0Stage10_checked :
    checkIntegerSchurRows id momentBlockFull0Stage10 momentBlockFull0Stage11
      (34561535069389069592098393609264156370712154364300862953273139676473) = true := by
  decide +kernel

theorem momentBlockFull0Stage11_checked :
    checkIntegerSchurRows id momentBlockFull0Stage11 momentBlockFull0Stage12
      (2527217969538333548343375792657934772317626846256498137010805719338681588) = true := by
  decide +kernel

theorem momentBlockFull0Stage12_checked :
    checkIntegerSchurRows id momentBlockFull0Stage12 momentBlockFull0Stage13
      (755056374531704706639560641699264475888561252757247054018662644650894582588403) = true := by
  decide +kernel

theorem momentBlockFull0Stage13_checked :
    checkIntegerSchurRows id momentBlockFull0Stage13 momentBlockFull0Stage14
      (302282677391569003353895410009431779736279896258953094590784667407429716152511796424)
      = true := by
  decide +kernel

theorem momentBlockFull0Stage14_checked :
    checkIntegerSchurRows id momentBlockFull0Stage14 momentBlockFull0Stage15
      (241937662857451058764338007389609057488521077140633070297581497740643677390649179167977221)
      = true := by
  decide +kernel

theorem momentBlockFull0Stage15_checked :
    checkIntegerSchurRows id momentBlockFull0Stage15 momentBlockFull0Stage16
      (certificateInteger0) = true := by
  decide +kernel

end PersistentSOS
