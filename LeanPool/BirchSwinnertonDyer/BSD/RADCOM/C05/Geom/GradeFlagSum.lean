/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Geom.GradeFlag

/-!
# Grading to the product; sum identities
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Stack
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {C : Sheet} {ι : Type*}

variable [Fintype ι] (s : C.Stack ι) [LinearOrder ι] [C.Length] [C.Complete]

open scoped Classical in
/-- The graded cut whose components are the graded pieces of `A`. -/
def toGr (A : Set.Iic s.total.full) : s.Gr :=
  fun i => ⟨s.gradeCut A i, s.gradeCut_le_full ..⟩

open scoped Classical in
theorem grade_toGr : Grade 1 s.toGr where
  nonneg := zero_le_one
  top := funext fun i => Subtype.ext (s.gradeCut_full i)
  mono := fun _ _ h => s.gradeCut_mono h
  len_eq A := by
    have h : len (s.ungrade (s.toGr A)) = len A := s.len_gradedCut A.property
    rw [s.embed_ungrade.len_eq, one_mul] at h
    rw [h, one_mul]

open scoped Classical in
theorem pushF_toGr (x : s.total.Flag) :
    pushF s.toGr x = WProd.join (s.gradeFlag x) :=
  cut_ext fun t => by
    rw [s.grade_toGr.toPush.cut_pushF, WProd.cut_join]
    exact funext fun i => Subtype.ext (s.atCut_gradeFlag x i t).symm

variable (x y : s.total.Flag)

open scoped Classical in
theorem pair_chargeFlag_eq {c : ι → ℝ} (hc : Antitone c) :
    pair x (s.chargeFlag c) = ∑ i, c i * len (s.gradeFlag x i) := by
  rw [← s.pair_gradedFlag_charge x hc, gradedFlag, pair_chargeFlag]

open scoped Classical in
theorem sum_len_gradeFlag : ∑ i, len (s.gradeFlag x i) = len x := by
  simpa only [gradedFlag, len_boxFlag, one_mul] using s.via_gradedFlag.len_map x

open scoped Classical in
theorem pair_chargeFlag_le (c : ι → ℝ) :
    pair x (s.chargeFlag c) ≤ ∑ i, c i * len (s.gradeFlag x i) := by
  simpa only [gradedFlag, pair_chargeFlag] using s.pair_charge_le x c

open scoped Classical in
theorem le_sum_pair_gradeFlag : pair x y ≤ ∑ i, pair (s.gradeFlag x i) (s.gradeFlag y i) := by
  simpa only [gradedFlag, pair_boxFlag, one_mul] using s.via_gradedFlag.le_pair_map x y

open scoped Classical in
theorem sum_dist_gradeFlag :
    ∑ i, dist (s.gradeFlag x i) (s.gradeFlag y i) ^ 2 ≤ dist x y ^ 2 := by
  simpa only [gradedFlag, dist_boxFlag_sq, one_mul] using s.via_gradedFlag.dist_map_sq_le x y

open scoped Classical in
theorem sum_size_gradeFlag : ∑ i, size (s.gradeFlag x i) ^ 2 = size x ^ 2 := by
  simpa only [gradedFlag, size_boxFlag_sq, one_mul] using s.via_gradedFlag.size_map_sq x

open scoped Classical in
theorem sum_displ_gradeFlag : ∑ i, displ 0 (s.gradeFlag x i) = displ 0 x := by
  rw [← displ_boxFlag, boxFlag_zero, ← gradedFlag,
    s.via_gradedFlag.marginal_map, ENNReal.ofReal_one, one_smul]

open scoped Classical in
theorem blocks_grade_eq (A : Set.Iic s.total.full) :
    s.blocks.grade A = s.ungrade (s.toGr A) :=
  eq_of_forall_ge_iff fun B => by
    rw [Blocks.grade, Blocks.glue, iSup_le_iff]
    change _ ↔ s.box (s.gradeCut A) ≤ B
    rw [box_le_iff]
    refine forall_congr' fun i => ?_
    change (s.blocks.block i : C.Cut) ⊓
      ((s.blocks.mask (Set.Iio i) : C.Cut) ⊔ (A : C.Cut)) ≤ B ↔ _
    rw [coe_block, mask_singleton, coe_mask, map_inc_gradeCut]

open scoped Classical in
theorem coe_blocks_grade (A : Set.Iic s.total.full) :
    (s.blocks.grade A : C.Cut) = s.gradedCut A := by
  rw [blocks_grade_eq]
  rfl

open scoped Classical in
theorem cut_gradedFlag (t : ℝ) :
    cut (s.gradedFlag x) t = s.blocks.grade (cut x t) :=
  Subtype.ext ((s.atCut_gradedFlag x t).trans (s.coe_blocks_grade _).symm)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Stack
