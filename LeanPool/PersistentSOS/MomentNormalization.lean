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

public import LeanPool.PersistentSOS.MomentNumerator
public import Mathlib.Algebra.BigOperators.Fin

/-! # Normalization of the exact moment numerator table

The two integer sums can be checked directly from the table while the
positive-semidefinite block certificates build independently.
-/

public section

namespace PersistentSOS

private theorem moment_quadratic_list_sum :
    (List.ofFn fun i : Fin 14 => momentNumerator (2 * 5 ^ i.val)).sum = 1000000000 := by
  decide +kernel

theorem momentNumerator_sum_squares :
    (∑ i : Fin 14, momentNumerator (2 * 5 ^ i.val)) = 1000000000 := by
  simpa only [List.sum_ofFn] using moment_quadratic_list_sum

private theorem moment_quartic_list_sum :
    (List.ofFn fun i : Fin 14 =>
      (List.ofFn fun j : Fin 14 => momentNumerator (2 * 5 ^ i.val + 2 * 5 ^ j.val)).sum).sum =
      1000000000 := by
  decide +kernel

theorem momentNumerator_sum_square_products :
    (∑ i : Fin 14, ∑ j : Fin 14, momentNumerator (2 * 5 ^ i.val + 2 * 5 ^ j.val)) =
      1000000000 := by
  simpa only [List.sum_ofFn] using moment_quartic_list_sum

end PersistentSOS
