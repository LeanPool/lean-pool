/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadTarget
public import LeanPool.SunFourSquareCubic.A273568QuadDone1
public import LeanPool.SunFourSquareCubic.A273568QuadDone2
public import LeanPool.SunFourSquareCubic.A273568QuadDone3
public import LeanPool.SunFourSquareCubic.A273568QuadDone5
public import LeanPool.SunFourSquareCubic.A273568QuadDone6
public import LeanPool.SunFourSquareCubic.A273568QuadDone8

/-! # Sun's four-square cubic conjecture -/

@[expose] public section

namespace Sun273568

/-- Unconditional formal proof of Zhi-Wei Sun's conjecture (OEIS A273568):
    Every natural number n can be written as w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2
    with w, x, y, z : ℤ, 0 ≤ x, 0 ≤ y, 0 ≤ z, and w + x + 2 * y - 4 * z = 2 * m ^ 3
    for some m : ℕ. -/
theorem a273568_complete :
    ∀ n : ℕ, ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) ∧
      0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧
      ∃ m : ℕ, w + x + 2 * y - 4 * z = 2 * (m : ℤ) ^ 3 :=
  Quad.conditional
    Quad.Prune1.data_done
    Quad.Prune2.data_done
    Quad.Prune3.data_done
    Quad.Prune5.data_done
    Quad.Prune6.data_done
    Quad.Prune8.data_done

end Sun273568
