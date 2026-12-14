/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Gate.Defs
import LeanPool.FPPFluctuations.Gate.Curves
import LeanPool.FPPFluctuations.Strip.Metric
import Mathlib.Topology.Order.Compact

/-! # Near-optimal prefixes and tails cut at the gate circle -/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric

namespace FPPFluctuations.Gate

open Strip

/-- Cut a near-optimal prefix to a nearby witness at radius `E`, then connect its cut point to
the center via the witness. The connecting leg costs at most `Mh`. -/
theorem gate_exists_prefix_hit {m M : ℝ} (Fr : Frame m M) {s w p : Pt 1}
    (hs : s ∈ strip Fr.n) (hw : w ∈ strip Fr.n) (hp : p ∈ strip Fr.n) {E h : ℝ}
    (hstart : E ≤ dist p s) (hnear : dist w p ≤ h) (hh : h ≤ E) :
    ∃ y ∈ strip Fr.n, dist y p = E ∧
      Fr.d s y + Fr.d y p ≤ Fr.d s w + M * h + 1 := by
  obtain ⟨γ, h0, h1, hS, hγ⟩ := exists_curve_le Fr hs hw zero_lt_one
  have hwE : dist p w ≤ E := by rw [dist_comm]; exact hnear.trans hh
  have hc : ContinuousOn (fun t => dist (γ.toFun t) p) (Icc (0 : ℝ) 1) :=
    fun t ht => (γ.continuousOn t ht).dist continuousWithinAt_const
  have hends : E ∈ Icc (dist (γ.toFun 1) p) (dist (γ.toFun 0) p) := by
    rw [h0, h1, dist_comm w, dist_comm s]
    exact ⟨hwE, hstart⟩
  obtain ⟨t, ht, htE⟩ := intermediate_value_Icc' zero_le_one hc hends
  have hpref := arcCost_add_d_le Fr γ hS (s := 0) le_rfl ht.1 ht.2
  rw [arcCost_zero, zero_add, h0] at hpref
  have hsuf := arcCost_add_d_le Fr γ hS ht.1 ht.2 le_rfl
  rw [arcCost_one, h1] at hsuf
  have htri : Fr.d (γ.toFun t) p ≤ Fr.d (γ.toFun t) w + Fr.d w p :=
    stripDist_triangle Fr.bounds (hS t ht) hw hp
  have hwp : Fr.d w p ≤ M * h :=
    (stripDist_le_mul_dist Fr.bounds hw hp).trans
      (mul_le_mul_of_nonneg_left hnear Fr.bounds.upper_pos.le)
  exact ⟨γ.toFun t, hS t ht, htE, by linarith only [hpref, hsuf, htri, hwp, hγ]⟩

/-- The portion of a one-near-minimizing tail after its cut point bounds the terminal profile. -/
theorem gate_tail_split {m M : ℝ} (Fr : Frame m M) {p : Pt 1}
    {γ : RectifiableCurve (Pt 1)} (hγ : IsTail Fr p γ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Fr.d p (γ.toFun t) + Fr.V (γ.toFun t) ≤ Fr.V p + 1 := by
  obtain ⟨h0, h1, hS, hcost⟩ := hγ
  have hpref := arcCost_add_d_le Fr γ hS (s := 0) le_rfl ht.1 ht.2
  rw [arcCost_zero, zero_add, h0] at hpref
  have hsuf := arcCost_add_V_le Fr γ hS h1 ht
  linarith only [hpref, hsuf, hcost]

end FPPFluctuations.Gate
