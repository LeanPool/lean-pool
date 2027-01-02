/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.EN.LargeHeat
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.EN.BuildEm
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.EN.GradeAPI

/-!
# Discharge of GradeAPI
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

variable {s : Scale}

lemma grades (G : Geo s) [ProjLaw G] : GradeResults G := by
  have := emAPI
  exact {
    grade_tensor := ENProof.grade_tensor
    grade_shift := ENProof.grade_shift
    grade_pair := ENProof.grade_pair
    grade_spectator := ENProof.grade_spectator
    grade_inter_em := ENProof.grade_inter_em
    grade_inter := ENProof.grade_inter
    grade_dist := ENProof.grade_dist
    grade_size := ENProof.grade_size
    grade_len := ENProof.grade_len
    grade_entropy := ENProof.grade_entropy
    disp_grade1 := ENProof.disp_grade1
    grade1 := ENProof.grade1
    disp_target1 := ENProof.disp_target1
    target1 := ENProof.target1
    lower_grade1 := ENProof.lower_grade1
    upper_grade1 := ENProof.upper_grade1
    disp_grade2 := ENProof.disp_grade2
    grade2 := ENProof.grade2
    disp_target2 := ENProof.disp_target2
    target2 := ENProof.target2
    lower_grade2 := ENProof.lower_grade2
    upper_grade2 := ENProof.upper_grade2
    disp_row_grade := ENProof.disp_row_grade
    row_grade := ENProof.row_grade
    disp_col_grade := ENProof.disp_col_grade
    col_grade := ENProof.col_grade
    defect_nonneg := ENProof.defect_nonneg
    defect_le := ENProof.defect_le
    defect_comp := ENProof.defect_comp
    disp_sq_le := ENProof.disp_sq_le
    len_le := ENProof.len_le
    len_nonneg := ENProof.len_nonneg
  }

lemma lattice (G : Geo s) : LatticeResults G where
  val_box := ENProof.val_box
  box_le_box := ENProof.box_le_box
  box_inf := ENProof.box_inf
  box_sup := ENProof.box_sup
  val_act := ENProof.val_act
  act_le := ENProof.act_le
  act_inf := ENProof.act_inf
  act_sup := ENProof.act_sup
  val_port := ENProof.val_port
  val_ker := ENProof.val_ker
  port_inf := ENProof.port_inf
  ker_sup := ENProof.ker_sup
  port_emit := ENProof.port_emit
  ker_emit := ENProof.ker_emit
  tag_inf := ENProof.tag_inf
  tag_sup := ENProof.tag_sup
  grade_sort := ENProof.grade_sort
  emit_sup_iff := ENProof.emit_sup_iff
  disp_sup := ENProof.disp_sup
  sort := ENProof.sort
  fresh := ENProof.fresh
  heat_split := ENProof.heat_split

/-- Grading, entropy, emitter operations. Includes `EmAPI`. -/
instance gradeAPI : GradeAPI where
  toEmAPI := emAPI
  grade_inst := grades
  lattice_inst := lattice

end OAI.NumberTheory.HeckeWeil.Ent.ENProof
