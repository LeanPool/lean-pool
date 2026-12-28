/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanRadiationPressureDerivation. -/
module

public import LeanPool.C19RadiationRecoil.Launch

/-! # Matter charge and bond-current balance on the slab -/

@[expose] public section
namespace RadiationPressure

open LeanDirac C19Core.CoarseGraining LeanGauge.Matter Complex
open scoped BigOperators
noncomputable section

/-- Directed action bonds on the planar quotient, including their reverse orientations. -/
def bond := c19Bond geometry

/-- The time-link charge multiplied by the positive native timestep. -/
def linkCharge (p q : State Plane) (z : Plane) : ℝ :=
  ∑ j, cross (p.psi z j) (q.psi z j)

theorem linkCharge_eq (p q : State Plane) (z : Plane) :
    linkCharge p q z = dt * charge dt p q z := by
  simp only [linkCharge, charge]
  field_simp [dt_pos.ne']

theorem linkCharge_step (p q : State Plane) (z : Plane) :
    linkCharge q (next p q) z - linkCharge p q z = -tau * outward q bond z := by
  have h := continuity dt dt_pos.ne' p q (next p q) bond rfl z
  have hc := (div_eq_iff dt_pos.ne').mp (eq_neg_of_add_eq_zero_left h)
  rw [linkCharge_eq, linkCharge_eq, ← mul_sub, hc, ← dt_sq]
  ring

theorem linkCharge_total (p q : State Plane) :
    ∑ z, linkCharge q (next p q) z = ∑ z, linkCharge p q z := by
  simp only [linkCharge_eq, ← Finset.mul_sum]
  rw [total_charge dt dt_pos.ne' p q (next p q) bond rfl]

theorem initialCharge (on : Bool) (dir : ℝ) (z : Plane) :
    linkCharge (launch on dir true) (launch on dir false) z = if z = 0 then 1 else 0 := by
  by_cases hz : z = 0 <;>
    simp [linkCharge, launch, matter, vec, hz, Fin.sum_univ_three, cross]

theorem initialTotal (on : Bool) (dir : ℝ) :
    ∑ z, linkCharge (launch on dir true) (launch on dir false) z = 1 := by
  simp_rw [initialCharge]
  simp

/-- Supported area-field phase pairing before the action bond weight is applied. -/
def overlap (q : State Plane) (i j : Plane) : ℝ :=
  ∑ k, cross (LeanGauge.area q k i) (LeanGauge.area q k j)

theorem overlap_swap (q : State Plane) (i j : Plane) : overlap q i j = -overlap q j i := by
  rw [overlap, overlap, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [cross, Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

@[simp] theorem overlap_self (q : State Plane) (i : Plane) : overlap q i i = 0 := by
  linarith [overlap_swap q i i]

theorem outward_plane (q : State Plane) (z : Plane) :
    outward q bond z = -(12 / 361 : ℝ) * (overlap q z (z + 1) + overlap q z (z - 1)) := by
  have fexpr (b : Bond Plane) : flux q b = -(b.weight / 19 ^ 2) * overlap q b.source b.target := rfl
  let source (e : C19Edge Plane) := point z (bond e).source * flux q (bond e)
  let target (e : C19Edge Plane) := point z (bond e).target * flux q (bond e)
  let rev : C19Edge Plane ≃ C19Edge Plane := c19EdgeReverseEquiv geometry
  have hre (e : C19Edge Plane) : target (rev e) = -source e := by
    change target (reverseC19Edge geometry e) = _
    dsimp only [target, source, bond]
    rw [c19_reverse_bond_target, fexpr, c19_reverse_bond_weight, c19_reverse_bond_source,
      c19_reverse_bond_target, fexpr,
      overlap_swap q (c19Bond geometry e).target (c19Bond geometry e).source]
    ring
  have hsum : ∑ e, target e = -(∑ e, source e) := by
    rw [← rev.sum_comp target]
    simp_rw [hre, Finset.sum_neg_distrib]
  have hsource : ∑ e, source e = ∑ n, -(c19Weight n / 361) *
      overlap q z (geometry.neighbor z n) := by
    simp only [source, point, fexpr, bond, c19Bond]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n _
    rw [Finset.sum_eq_single z]
    · norm_num
    · intro i _ hi
      simp [hi]
    · simp
  unfold outward
  simp_rw [sub_mul]
  change (∑ e : C19Edge Plane, (source e - target e)) = _
  rw [Finset.sum_sub_distrib, hsum, hsource]
  norm_num [geometry, c19Coord, c19Weight, Fin.sum_univ_succ, sub_eq_add_neg]
  ring

theorem linkCharge_mirror (p q : State Plane) (z : Plane) :
    linkCharge (mirror p) (mirror q) z = linkCharge p q (-z) := rfl

/-- The unwrapped longitudinal first moment when charge is supported in [-1,1]. -/
def moment (p q : State Plane) : ℝ := linkCharge p q 1 - linkCharge p q (-1)

theorem moment_mirror (p q : State Plane) : moment (mirror p) (mirror q) = -moment p q := by
  simp only [moment, linkCharge_mirror, neg_neg, neg_sub]

theorem initial_moment (on : Bool) (dir : ℝ) :
    moment (launch on dir true) (launch on dir false) = 0 := by
  simp [moment, initialCharge, show (1 : Plane) ≠ 0 by decide]

theorem second_moment (on : Bool) (dir : ℝ) :
    moment (launch on dir false) (second on dir) = 0 := by
  have h (z : Plane) (hz : z ≠ 0) :
      linkCharge (launch on dir false) (second on dir) z = 0 := by
    simp [linkCharge, launch, matter, hz, cross]
  simp [moment, h 1 (by decide), h (-1) (by decide)]

theorem second_total (on : Bool) (dir : ℝ) :
    ∑ z, linkCharge (launch on dir false) (second on dir) z = 1 := by
  exact (linkCharge_total _ _).trans (initialTotal on dir)

theorem third_total (on : Bool) (dir : ℝ) :
    ∑ z, linkCharge (second on dir) (third on dir) z = 1 := by
  exact (linkCharge_total _ _).trans (second_total on dir)

theorem third_moment (on : Bool) (dir : ℝ) :
    moment (second on dir) (third on dir) =
      -tau * (outward (second on dir) bond 1 - outward (second on dir) bond (-1)) := by
  have h₁ := linkCharge_step (launch on dir false) (second on dir) 1
  have h₂ := linkCharge_step (launch on dir false) (second on dir) (-1)
  change linkCharge (second on dir) (third on dir) 1 - _ = _ at h₁
  change linkCharge (second on dir) (third on dir) (-1) - _ = _ at h₂
  rw [mul_sub]
  have h₀ := second_moment on dir
  unfold moment at h₀ ⊢
  linarith

end
end RadiationPressure
