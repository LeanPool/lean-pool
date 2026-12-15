/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import LeanPool.ElboimSly.Foundations.SRW.LatticeSum

/-!
# The lattice sum: finite-sum form and summability

Exponential lattice sums (the finite-sum form behind it), used in SRW content of Lemma 8.2 (b).
-/

@[expose] public section

open Set Filter
open scoped NNReal Real

namespace ElboimSly
namespace SRW

theorem summable_lattice (d : ℕ) {c R : ℝ} (hc : 0 < c) (hR : 0 ≤ R) :
    Summable fun v : Fin d → ℤ => (if R ≤ ‖v‖ then Real.exp (-c * ‖v‖) else 0) :=
  summable_of_sum_le (fun v => by split_ifs <;> positivity)
    (fun S => lattice_sum_finset d hc hR S)

end SRW
end ElboimSly
