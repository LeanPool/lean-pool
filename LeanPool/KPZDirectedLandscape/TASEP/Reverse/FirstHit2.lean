/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Reverse.Defs
import LeanPool.KPZDirectedLandscape.TASEP.Reverse.Endpoints2
import LeanPool.KPZDirectedLandscape.TASEP.Reverse.Reversal2
import LeanPool.KPZDirectedLandscape.TASEP.Reverse.FirstHit
import Mathlib.Probability.ConditionalProbability

/-! MQR (2.21) and (2.27) below the last particle barrier. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
private theorem reverse_hitPay_reverse (bs p : List ℤ) (h : bs.length = p.length) :
    reverseHitPay bs.reverse p.reverse = reverseHitPay bs p := by
  unfold reverseHitPay
  rw [← List.reverse_zipWith h, List.any_reverse]

open Classical in
theorem boundary_kernel_eq_hit_of_le {N : ℕ} (y : Config N) (n : Fin N) (x z : ℤ)
    (hz : z ≤ y.val n) :
    boundaryKernel y n x z = strictHitSum (y.val n) (fun m w => qBar m w z) (particlePrefix y n) x
      := by
  let bs := particlePrefix y n
  have hl (b : ℤ) (hb : b ∈ bs) : y.val n ≤ b :=
    reverse_particlePrefix_lower y n b hb
  calc
    boundaryKernel y n x z = reverseRightModes x bs.reverse z :=
      reverse_boundaryKernel_eq_rightModes y n x z hz
    _ = reverseUpPay x bs.reverse.length z (reverseHitPay bs.reverse) :=
      reverse_rightModes_eq_upPay x bs.reverse z (reverse_particlePrefix_pairwise y n)
        (fun b hb => hz.trans (hl b (List.mem_reverse.mp hb)))
    _ = reverseDownPay z bs.length x (reverseHitPay bs) := by
      rw [List.length_reverse]
      apply reverse_upPay_eq_downPay
      intro p hp
      have h := reverse_hitPay_reverse bs p.reverse (by simpa only [List.length_reverse] using
        hp.symm)
      simpa only [List.reverse_reverse] using h
    _ = strictHitSum (y.val n) (fun m w => qBar m w z) bs x :=
      reverse_downPay_eq_strictHitSum (y.val n) z x bs hz hl

end KPZDirectedLandscape.TASEP
