/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanMetricDerivation at commit
8b01b216ff3f9ea58f01e04bce61d60f05f3f103.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.NativeVariation
public import LeanPool.LatticeDiracDerivation.Metric.Response

/-! # The normalized characteristic polynomial -/

@[expose] public section
namespace LeanMetric.Regulation
open Filter Topology
noncomputable section

/-- x = |χ|²/361, z = |Ψ|²/361. Both numbers are local. -/
def shell (x z f : ℝ) := (f - 1) * (f - x) - z * f

theorem fromAction (r p f : ℝ) :
    shell (r ^ 2 / 361) (p ^ 2 / 361) f = poly r p f := by
  unfold shell poly m11 m22 mix
  ring

/-- A finite comparison, without assuming any occupancy law. -/
theorem slower_iff {x z f X Z F : ℝ}
    (pf : 1 < f) (pF : 1 < F) (ux : X ≤ 1)
    (old : shell x z f = 0) (new : shell X Z F = 0) :
    F < f ↔ (X - x) * (f - 1) < (z - Z) * f := by
  have pf' : 0 < f := by linarith
  have pF' : 0 < F := by linarith
  have h : 0 < F*f-X := by nlinarith
  have id : F*((z-Z)*f-(X-x)*(f-1)) = (f-F)*(F*f-X) := by
    unfold shell at *
    linear_combination f*new - F*old
  constructor
  · intro lt
    have t : 0 < F*((z-Z)*f-(X-x)*(f-1)) := id.symm ▸ mul_pos (sub_pos.mpr lt) h
    exact sub_pos.mp (pos_of_mul_pos_right t pF'.le)
  · intro lt
    have t : 0 < (f-F)*(F*f-X) := by rw [← id]; exact mul_pos pF' (sub_pos.mpr lt)
    exact sub_pos.mp (pos_of_mul_pos_left t h.le)

/-- The prepared rotating family. Its capacity to slow signals comes
from the joint change of both field densities. -/
def prepared (x z : ℝ) :=
  z * (3 / 2) * (1 - 15 * (x - 1) ^ 4) = 15 * (x - 1) ^ 4 * x - 3 * (x - 1) ^ 5

/-- Numerator factor in the prepared density law after removing the factor `1 - x`. -/
def numerator (x : ℝ) := 2 * (1 - x) ^ 3 * (1 + 4 * x)

/-- Denominator in the prepared density law as a function of the first density `x`. -/
def denominator (x : ℝ) := 1 - 15 * (1 - x) ^ 4

theorem balance {x z : ℝ} (h : prepared x z) :
    z * denominator x = (1 - x) * numerator x := by
  unfold prepared at h
  unfold denominator numerator
  linear_combination (2/3)*h

theorem denom_pos {x : ℝ} (lx : 225 / 361 ≤ x) (ux : x ≤ 1) :
    0 < denominator x := by
  have power : (1-x)^4 ≤ (136/361)^4 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  unfold denominator
  linarith

theorem decreasing : StrictAntiOn numerator (Set.Icc (225 / 361 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · unfold numerator; fun_prop
  intro x hx
  rw [interior_Icc] at hx
  have d : HasDerivAt numerator (2*(1-x)^2*(1-16*x)) x := by
    unfold numerator
    convert (((((hasDerivAt_id' x).const_sub 1).pow 3).const_mul 2).mul
      (((hasDerivAt_id' x).const_mul 4).const_add 1)) using 1
    simp only [Pi.pow_apply]
    ring
  rw [d.deriv]
  exact mul_neg_of_pos_of_neg (mul_pos (by norm_num)
    (sq_pos_of_pos (by linarith [hx.2]))) (by linarith [hx.1])

theorem occupancy {x z X Z : ℝ} (lx : 225 / 361 ≤ x) (lt : x < X) (uX : X < 1)
    (pZ : 0 < Z) (st : prepared x z) (st' : prepared X Z) :
    Z * (1 - x) < z * (1 - X) := by
  have ux := lt.trans uX
  have hp := denom_pos lx ux.le
  have dn : denominator x ≤ denominator X := by
    unfold denominator
    linarith [pow_le_pow_left₀ (show 0 ≤ 1-X by linarith)
      (show 1-X ≤ 1-x by linarith) 4]
  have nm := decreasing ⟨lx,ux.le⟩ ⟨lx.trans lt.le,uX.le⟩ lt
  apply lt_of_mul_lt_mul_right _ hp.le
  calc
    Z*(1-x)*denominator x ≤ Z*(1-x)*denominator X :=
      mul_le_mul_of_nonneg_left dn (mul_nonneg pZ.le (by linarith))
    _ = (1-X)*(1-x)*numerator X := by linear_combination (1-x)*balance st'
    _ < (1-X)*(1-x)*numerator x :=
      mul_lt_mul_of_pos_left nm (mul_pos (by linarith) (by linarith))
    _ = z*(1-X)*denominator x := by linear_combination -(1-X)*balance st

/-- Compare distinct homogeneous preparations with a fixed observer.
No numerical value of either radius is selected. -/
theorem higher_slower {x z f X Z F : ℝ}
    (lx : 225 / 361 ≤ x) (lt : x < X) (uX : X < 1)
    (pZ : 0 < Z) (st : prepared x z) (st' : prepared X Z)
    (pf : 1 < f) (pF : 1 < F)
    (old : shell x z f = 0) (new : shell X Z F = 0) : F < f := by
  apply (slower_iff pf pF uX.le old new).mpr
  have dec := occupancy lx lt uX pZ st st'
  have a : z*(X-x) < (z-Z)*(1-x) := by linarith
  have b : (f-1)*(1-x) < z*f := by
    unfold shell at old
    nlinarith [sq_pos_of_pos (sub_pos.mpr pf)]
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ 1-x by linarith)
  linarith [mul_lt_mul_of_pos_left b (sub_pos.mpr lt),
    mul_lt_mul_of_pos_right a (show 0 < f by linarith)]

/-- Holding occupancy fixed reverses this prediction. -/
theorem fixedPopulation {x z f X F : ℝ} (lt : x < X) (ux : X ≤ 1)
    (pf : 1 < f) (pF : 1 < F)
    (old : shell x z f = 0) (new : shell X z F = 0) : f < F := by
  apply (slower_iff pF pf (lt.le.trans ux) new old).mpr
  rw [sub_self,zero_mul]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr lt) (sub_pos.mpr pF)

end
end LeanMetric.Regulation
