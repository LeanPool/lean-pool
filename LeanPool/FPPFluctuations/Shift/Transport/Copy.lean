/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Shift.Transport.Geometry
import LeanPool.FPPFluctuations.Array.Locality
import Mathlib.Tactic.Linarith

/-! # Density agreement near a path when no opposite type is nearby -/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric
open FPPFluctuations.Strip FPPFluctuations.Array

namespace FPPFluctuations.Shift

universe u

/-- The translation used for a path of the given source type. -/
@[expose] def transportStep (q : Bool) : ℤ × ℤ := if q then (0, 1) else 0

theorem transportStep_fst (q : Bool) : (transportStep q).1 = 0 := by
  cases q <;> rfl

private theorem transport_thickening_witness {r R : ℝ} (hR : 0 < R) (hr : r < R)
    {i : ℤ × ℤ} {x : Pt 1} (hx : x ∈ cthickening r (cell i)) :
    ∃ z ∈ cell i, dist x z ≤ R := by
  have hh := cthickening_subset_iUnion_closedBall_of_lt (cell i) hR hr hx
  obtain ⟨z, hz⟩ := mem_iUnion.mp hh
  obtain ⟨hzi, hzx⟩ := mem_iUnion.mp hz
  exact ⟨z, hzi, hzx⟩

private theorem transport_dist_label_of_mem_cellK {n : ℝ} {i : ℤ × ℤ} {x : Pt 1}
    (hx : x ∈ cellK n i) : dist x (label i) ≤ 5 := by
  obtain ⟨z, hz, hxz⟩ := transport_thickening_witness (by norm_num : (0 : ℝ) < 3)
    (by norm_num : (2 : ℝ) < 3) hx.1
  exact (dist_triangle x z (label i)).trans
    (by linarith only [hxz, transport_dist_label_of_mem_cell hz])

private theorem transport_dist_label_step (i v : ℤ × ℤ) (hv : v.1 = 0)
    (hv' : |(v.2 : ℝ)| ≤ 1) : dist (label (i + v)) (label i) ≤ 1 := by
  have he : latticeShift v (label i) = label (i + v) := by
    unfold label
    rw [transport_shift_pt]
    simp only [Prod.fst_add, Prod.snd_add, Int.cast_add, add_comm]
  rw [← he]
  exact transport_dist_shift_step _ v hv hv'

/-- The copy rule gives density agreement at a strip point unless a point of the opposite
strict type lies within distance eleven. -/
theorem transport_density_eq_of_no_opposite (X : Setting.{u} 1)
    (A : SquareArray X.toNoiseModel) {m M : ℝ} (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) {n a b : ℝ} (hn : 1 ≤ n) (hab : a < b)
    (c : ℝ) (ξ ξ' : ℤ × ℤ → A.Ξ) (hξ : ∀ i, ξ i ∈ A.goodCell)
    (hξ' : ∀ i, ξ' i ∈ A.goodCell) (lab : ℤ × ℤ → Bool)
    (hA : ∀ i, relevantCell n i → lab i = true →
      ∃ x ∈ cellK n i, (frameOf X hm hX n a b hn hab (A.glue ξ)).IsTypeA c x)
    (hB : ∀ i, relevantCell n i → lab i = false →
      ∃ x ∈ cellK n i, (frameOf X hm hX n a b hn hab (A.glue ξ)).IsTypeB c x)
    (hcopy : ∀ i, relevantCell n i →
      ξ' (dest lab i) = ξ i ∨ lab (i + (0, 1)) ≠ lab i ∨ lab (i - (0, 1)) ≠ lab i)
    (q : Bool) {x : Pt 1} (hx : x ∈ strip n)
    (hno : ∀ y ∈ strip n, dist y x ≤ 11 →
      ¬ (if q then (frameOf X hm hX n a b hn hab (A.glue ξ)).IsTypeB c y
        else (frameOf X hm hX n a b hn hab (A.glue ξ)).IsTypeA c y)) :
    X.ρ (A.glue ξ') (latticeShift (transportStep q) x) = X.ρ (A.glue ξ) x := by
  let v := transportStep q
  rw [← A.density_glue_shift X v hξ x]
  apply A.density_eq_of_agree X hξ' (fun j => hξ (j - v))
  rintro j ⟨y, hyc, hyb⟩
  let i := j - v
  have hij : i + v = j := sub_add_cancel _ _
  obtain ⟨z, rfl⟩ := (latticeShift v).surjective y
  have hzc : z ∈ cthickening (1 / 4) (cell i) :=
    (transport_shift_mem_thickening v i _ z).1 (hij ▸ hyc)
  have hzx : dist z x < 5 / 4 := by
    change dist (latticeShift v z) (latticeShift v x) < _ at hyb
    rwa [(latticeShift v).dist_map] at hyb
  obtain ⟨w, hw, hzw⟩ := transport_thickening_witness (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 4 : ℝ) < 1 / 2) hzc
  have hxw : dist x w ≤ 2 := (dist_triangle x z w).trans (by
    rw [dist_comm x z]
    linarith only [hzx, hzw])
  have hrel : relevantCell n i := ⟨x, mem_cthickening_of_dist_le x w 2 _ hw hxw, hx⟩
  have hix : dist (label i) x ≤ 5 := by
    rw [dist_comm]
    exact transport_dist_label_of_mem_cellK ⟨mem_cthickening_of_dist_le x w 2 _ hw hxw, hx⟩
  have hlab (k : ℤ × ℤ) (hk : relevantCell n k) (hki : dist (label k) (label i) ≤ 1) :
      lab k = q := by
    by_contra hne
    have hh : ∃ t ∈ cellK n k, if q then
        (frameOf X hm hX n a b hn hab (A.glue ξ)).IsTypeB c t
        else (frameOf X hm hX n a b hn hab (A.glue ξ)).IsTypeA c t := by
      cases hq : q <;> cases hl : lab k
      · exact (hne (hl.trans hq.symm)).elim
      · simpa only [Bool.false_eq_true, ite_false] using hA k hk hl
      · simpa only [ite_true] using hB k hk hl
      · exact (hne (hl.trans hq.symm)).elim
    obtain ⟨t, ht, htopp⟩ := hh
    apply hno t ht.2 _ htopp
    have htk := transport_dist_label_of_mem_cellK ht
    calc
      dist t x ≤ dist t (label k) + dist (label k) x := dist_triangle _ _ _
      _ ≤ dist t (label k) + (dist (label k) (label i) + dist (label i) x) :=
        add_le_add_right (dist_triangle _ _ _) _
      _ ≤ 11 := by linarith only [htk, hki, hix]
  have hi := hlab i hrel (by rw [dist_self]; norm_num)
  have hup : lab (i + (0, 1)) = q :=
    hlab _ (transport_relevant_shift rfl hrel) (transport_dist_label_step _ _ rfl (by norm_num))
  have hdown : lab (i - (0, 1)) = q := by
    rw [sub_eq_add_neg]
    exact hlab _ (transport_relevant_shift rfl hrel)
      (transport_dist_label_step _ _ rfl (by norm_num))
  have hdest : dest lab i = i + v := by
    cases q <;> simp only [dest, hi, v, transportStep, Bool.false_eq_true, ite_false,
      ite_true, add_zero]
  rcases hcopy i hrel with hc | hu | hd
  · rwa [hdest, hij] at hc
  · exact (hu (hup.trans hi.symm)).elim
  · exact (hd (hdown.trans hi.symm)).elim

end FPPFluctuations.Shift
