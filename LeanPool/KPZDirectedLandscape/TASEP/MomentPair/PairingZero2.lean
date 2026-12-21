/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.MomentPair.PairingZero
public import LeanPool.KPZDirectedLandscape.TASEP.Boundary.Centers2
import Mathlib.Data.List.OfFn

/-! Evaluation at the particle label in the three zero-time mode comparisons. -/

public section

namespace KPZDirectedLandscape.TASEP

theorem phi_backwardDifference_particle_pairing {N : ℕ} (y : Config N) (n j k : Fin N)
    (hj : j ≤ n) (hk : k ≤ n) :
    (2 : ℝ) ^ (y.val k) * (phiBackwardDifference^[n.val - k.val]
      (boundaryPolynomial ((Finset.Ioc j n).sort (· ≥ ·) |>.map y.val) (y.val j))) (y.val k) =
        if k = j then 1 else 0 := by
  rw [boundary_particle_centers_eq_ofFn]
  let a (l : Fin (n.val - j.val)) := y.val ⟨n.val - l.val, by omega⟩
  let centers := List.ofFn a
  change (2 : ℝ) ^ (y.val k) * (phiBackwardDifference^[n.val - k.val]
    (boundaryPolynomial centers (y.val j))) (y.val k) = _
  have hlen : centers.length = n.val - j.val := List.length_ofFn
  have hjv : j.val ≤ n.val := hj
  have hkv : k.val ≤ n.val := hk
  by_cases hnj : n = j
  · have hn : n.val = j.val := congrArg Fin.val hnj
    have hnil : centers = [] := by
      simpa only [List.drop_zero] using
        (List.drop_eq_nil_of_le (as := centers) (i := 0) (by omega))
    rw [hnil]
    by_cases hkj : k = j
    · subst k
      rw [ite_eq_left rfl, show n.val - j.val = 0 by omega, Function.iterate_zero_apply]
      change (2 : ℝ) ^ y.val j * (2 : ℝ) ^ (-y.val j) = 1
      rw [← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero]
    · have hne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
      rw [ite_eq_right hkj, phi_backwardDifference_iterate_boundary_eq_zero _ _ _ (by
        rw [List.length_nil]
        omega)]
      exact mul_zero _
  by_cases hkj : k = j
  · subst k
    rw [ite_eq_left rfl, phi_backwardDifference_iterate_boundary _ _ _ (by omega),
      List.drop_eq_nil_of_le (by omega)]
    change (2 : ℝ) ^ y.val j * (2 : ℝ) ^ (-y.val j) = 1
    rw [← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero]
  · rw [ite_eq_right hkj]
    rcases lt_or_gt_of_ne hkj with hlt | hgt
    · have hlt' : k.val < j.val := hlt
      rw [phi_backwardDifference_iterate_boundary_eq_zero _ _ _ (by omega)]
      exact mul_zero _
    · have hgt' : j.val < k.val := hgt
      have hm : n.val - k.val < centers.length := by omega
      rw [phi_backwardDifference_iterate_boundary _ _ _ hm.le, List.drop_eq_getElem_cons hm]
      have hcenter : getElem centers (n.val - k.val) hm = y.val k := by
        rw [show getElem centers (n.val - k.val) hm = a ⟨n.val - k.val, by omega⟩ from
          List.getElem_ofFn hm]
        dsimp only [a]
        exact congrArg y.val (Fin.ext (by
          change n.val - (n.val - k.val) = k.val
          omega))
      rw [hcenter, boundaryPolynomial_cons_anchor, mul_zero]

end KPZDirectedLandscape.TASEP
