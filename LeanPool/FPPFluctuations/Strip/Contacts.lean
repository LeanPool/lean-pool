/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Strip.Defs
import LeanPool.FPPFluctuations.Strip.Metric
import Mathlib.Tactic.Linarith

/-! # Two-source arrival times and the contact band -/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric

namespace FPPFluctuations.Strip.Frame

variable {m M : ℝ} (Fr : Frame m M)

private theorem A_le_add {x y : Pt 1} (hx : x ∈ strip Fr.n) (hy : y ∈ strip Fr.n) :
    Fr.A x ≤ Fr.A y + Fr.d y x :=
  stripDist_triangle Fr.bounds (pt_zero_mem_strip (zero_le_one.trans Fr.one_le_n) _) hy hx

private theorem B_le_add {x y : Pt 1} (hx : x ∈ strip Fr.n) (hy : y ∈ strip Fr.n) :
    Fr.B x ≤ Fr.B y + Fr.d y x :=
  stripDist_triangle Fr.bounds (pt_zero_mem_strip (zero_le_one.trans Fr.one_le_n) _) hy hx

/-- `D` is 1-Lipschitz in `d` (l.105). -/
theorem D_le_add (c : ℝ) {x y : Pt 1} (hx : x ∈ strip Fr.n) (hy : y ∈ strip Fr.n) :
    Fr.D c x ≤ Fr.D c y + Fr.d y x := by
  unfold D
  rw [← min_add_add_right]
  exact min_le_min (Fr.A_le_add hx hy) (by linarith only [Fr.B_le_add hx hy])

private theorem Fa_le_A_add_V {x : Pt 1} (hx : x ∈ strip Fr.n) : Fr.Fa ≤ Fr.A x + Fr.V x :=
  toTerminal_le_add Fr.bounds (pt_zero_mem_strip (zero_le_one.trans Fr.one_le_n) _) hx

private theorem Fb_le_B_add_V {x : Pt 1} (hx : x ∈ strip Fr.n) : Fr.Fb ≤ Fr.B x + Fr.V x :=
  toTerminal_le_add Fr.bounds (pt_zero_mem_strip (zero_le_one.trans Fr.one_le_n) _) hx

/-- `D(x) + V(x) ≥ U` (l.105). -/
theorem U_le_D_add_V (c : ℝ) {x : Pt 1} (hx : x ∈ strip Fr.n) : Fr.U c ≤ Fr.D c x + Fr.V x := by
  unfold U D
  rw [← min_add_add_right]
  exact min_le_min (Fr.Fa_le_A_add_V hx) (by linarith only [Fr.Fb_le_B_add_V hx])

private theorem d_le_of_dist_le {h : ℝ} {x y : Pt 1} (hx : x ∈ strip Fr.n) (hy : y ∈ strip Fr.n)
    (hxy : dist x y ≤ h) : Fr.d x y ≤ M * h :=
  (stripDist_le_mul_dist Fr.bounds hx hy).trans
    (mul_le_mul_of_nonneg_left hxy Fr.bounds.upper_pos.le)

private theorem contact_witness_time {h c : ℝ} {p : ℤ × ℤ} (hp : Fr.IsContact h c p)
    {x : Pt 1} (hx : x ∈ strip Fr.n) (hxp : dist x (label p) ≤ h) :
    Fr.D c x + Fr.V x ≤ Fr.U c + (1 + 2 * M) * h := by
  have hpx : dist (label p) x ≤ h := (dist_comm _ _).le.trans hxp
  have hd := (Fr.D_le_add c hx hp.1).trans
    (add_le_add (le_refl _) (Fr.d_le_of_dist_le hp.1 hx hpx))
  have hv : Fr.V x ≤ Fr.d x (label p) + Fr.V (label p) :=
    toTerminal_le_add Fr.bounds hx hp.1
  have hv' := hv.trans (add_le_add (Fr.d_le_of_dist_le hx hp.1 hxp) (le_refl _))
  linarith only [hd, hv', hp.2.1]

/-- Eq. `band`: on every contact `|F(a) − F(b) − c| ≤ C₀ h` with `C₀ = 1 + 2M`. -/
theorem abs_sub_le_of_isContact {h c : ℝ} {p : ℤ × ℤ} (hp : Fr.IsContact h c p) :
    |Fr.Fa - Fr.Fb - c| ≤ (1 + 2 * M) * h := by
  obtain ⟨x, hx, hxp, hA⟩ := hp.2.2.1
  obtain ⟨y, hy, hyp, hB⟩ := hp.2.2.2
  have hAx : Fr.D c x = Fr.A x := min_eq_left hA.le
  have hBy : Fr.D c y = Fr.B y + c := min_eq_right hB.le
  have htx := Fr.contact_witness_time hp hx hxp
  have hty := Fr.contact_witness_time hp hy hyp
  rw [hAx] at htx
  rw [hBy] at hty
  have hUa : Fr.U c ≤ Fr.Fa := min_le_left _ _
  have hUb : Fr.U c ≤ Fr.Fb + c := min_le_right _ _
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [hty, Fr.Fb_le_B_add_V hy, hUa]
  · linarith only [htx, Fr.Fa_le_A_add_V hx, hUb]

/-- l.120: `A(p) + V(p) ≤ F(a) + C₀ h` on a contact (and likewise for `B`). -/
theorem A_add_V_le_of_isContact {h c : ℝ} {p : ℤ × ℤ} (hp : Fr.IsContact h c p) :
    Fr.A (label p) + Fr.V (label p) ≤ Fr.Fa + (1 + 2 * M) * h := by
  obtain ⟨x, hx, hxp, hA⟩ := hp.2.2.1
  have hAx : Fr.D c x = Fr.A x := min_eq_left hA.le
  have hAp := Fr.A_le_add hp.1 hx
  rw [← hAx] at hAp
  have hd := Fr.D_le_add c hx hp.1
  have hxp' := Fr.d_le_of_dist_le hx hp.1 hxp
  have hpx : dist (label p) x ≤ h := (dist_comm _ _).le.trans hxp
  have hpx' := Fr.d_le_of_dist_le hp.1 hx hpx
  have hUa : Fr.U c ≤ Fr.Fa := min_le_left _ _
  linarith only [hAp, hd, hxp', hpx', hp.2.1, hUa]

end FPPFluctuations.Strip.Frame
