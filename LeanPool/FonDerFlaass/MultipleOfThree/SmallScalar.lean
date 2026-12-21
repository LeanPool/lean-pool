/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.SmallScalarCore
public import LeanPool.FonDerFlaass.MultipleOfThree.SmallFinite

/-! # Small Scalar -/

@[expose] public section

namespace Fdf

theorem smallScalar
    (r α β a b m e DA DB Pa2 Pb2 H3 Q : ℤ)
    (hr : 2 ≤ r) (hR : r < 40) (hα : 0 < α) (hβ : 0 < β)
    (hrab : α + β = r) (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m)
    (he : a + b + m = e) (he' : e < α * β)
    (hDA : DA = β + (α * β - e) / (r - 1)) (hDB : DB = α + (α * β - e) / (r - 1))
    (hPa : DA * Pa2 ≤ 2 * (DA ^ 2 * a + a ^ 2)) (hPb : DB * Pb2 ≤ 2 * (DB ^ 2 * b + b ^ 2))
    (hH0 : H3 ≤ 3 * (r * α * β - r * e - 2 * r * m))
    (hH1 : 2 * H3 ≤ 6 * (r * α * β - 2 * r * e - 2 * r * m + 2 * (DA + DB) * m) + 3 * (Pa2 + Pb2))
    (hQ0 : 0 ≤ Q)
    (hQ1 : Q ≥ smallBase r - 2 * (r - 1) * e - (3 * r - 2) * min a b)
    (hQA : a ≤ b → 2 * Q ≥ 2 * (smallBase r - 2 * (r - 1) * e - (r + β - 2) * a) - Pa2)
    (hQB : b ≤ a → 2 * Q ≥ 2 * (smallBase r - 2 * (r - 1) * e - (r + α - 2) * b) - Pb2) :
    3 * Q ≥ H3 := by
  exact smallScalarCore r α β a b m e DA DB Pa2 Pb2 H3 Q hr
    (smallRFastChecked r.toNat (by omega) (by omega))
    hα hβ hrab ha hb hm he he' hDA hDB hPa hPb hH0 hH1 hQ0 hQ1 hQA hQB

end Fdf
