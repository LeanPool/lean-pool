/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NominalAlphaTransport
public import LeanPool.NFWeakPartition.WPPCompactSyntaxFVExplicitPart010
public import LeanPool.NFWeakPartition.FocusedFVPaths

/-! NF weak partition development: NominalAlphaRepairedBase001024Nnc. -/


public section


namespace NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

open scoped Fol
open NFChoice.Foundation
open NFChoice.Foundation.ExactLiteralTrial
open NFChoice.SemanticCore
open NFChoice.ReplaySupport
open NFChoice.Compiler.CompactSourceSyntax
open NFChoice.Compiler.CompactSyntaxFVExplicit
open NFChoice.Compiler.WPPCompactSyntaxFVExplicit
open NFChoice.Compiler.CoreFVSimp
open NFChoice.DefinitionLeaves.AlphaFocusedSupport
open NFChoice.DefinitionLeaves.AlphaFocusedFV
open NFChoice.DirectNominalPrf
open NFChoice.DirectNominalPrf.Nominal

/-! Shared variables, support facts, and alpha certificates for `nominalDfNnc`. -/


namespace NncAlpha

/-- Bound variable `alphaDummy000` used by `nominalDfNnc`. -/
@[expose]
noncomputable def alphaDummy000 : Var :=
  (freshVar ((∅ : Finset Var)) 0)

/-- Bound variable `alphaDummy001` used by `nominalDfNnc`. -/
@[expose]
noncomputable def alphaDummy001 : Var :=
  (freshVar ((∅ : Finset Var)) 1)

/-- Bound variable `alphaDummy002` used by `nominalDfNnc`. -/
@[expose]
noncomputable def alphaDummy002 : Var :=
  (freshVar (((Class.cab alphaDummy000 (synWa (Wff.classMem (synC0c) (Class.cv alphaDummy000))
    (synWral alphaDummy001 (Class.cv alphaDummy000) (Wff.classMem (synCplc (Class.cv alphaDummy001)
    (synC1c)) (Class.cv alphaDummy000)))))).fv) 0)

/-- Bound variable `alphaDummy003` used by `nominalDfNnc`. -/
@[expose]
noncomputable def alphaDummy003 : Var :=
  (freshVar (((Class.cab alphaDummy000 (synWa (Wff.classMem (synC0c) (Class.cv alphaDummy000))
    (synWral alphaDummy001 (Class.cv alphaDummy000) (Wff.classMem (synCplc (Class.cv alphaDummy001)
    (synC1c)) (Class.cv alphaDummy000)))))).fv) 1)

/-- Bound variable `alphaDummy004` used by `nominalDfNnc`. -/
@[expose]
noncomputable def alphaDummy004 (y b : Var) : Var :=
  (freshVar (((Class.cab b (synWa (Wff.classMem (synC0c) (Class.cv b)) (synWral y (Class.cv b)
    (Wff.classMem (synCplc (Class.cv y) (synC1c)) (Class.cv b)))))).fv) 0)

/-- Bound variable `alphaDummy005` used by `nominalDfNnc`. -/
@[expose]
noncomputable def alphaDummy005 (y b : Var) : Var :=
  (freshVar (((Class.cab b (synWa (Wff.classMem (synC0c) (Class.cv b)) (synWral y (Class.cv b)
    (Wff.classMem (synCplc (Class.cv y) (synC1c)) (Class.cv b)))))).fv) 1)

/-- Bound variable `alphaDummy006` used by `nominalDfNnc`. -/
@[expose]
noncomputable def alphaDummy006 : Var :=
  (freshVar (((synC0)).fv) 0)

/-- Bound variable `alphaDummy007` used by `nominalDfNnc`. -/
@[expose]
noncomputable def alphaDummy007 : Var :=
  (freshVar (((synCnin (synCvv) (synCcompl (synCvv)))).fv ∪ ((synCnin (synCvv)
    (synCcompl (synCvv)))).fv) 0)

/-- Bound variable `alphaDummy008` used by `nominalDfNnc`. -/
@[expose]
noncomputable def alphaDummy008 : Var :=
  (freshVar (((synCvv)).fv ∪ ((synCcompl (synCvv))).fv) 0)

/-- Bound variable `alphaDummy009` used by `nominalDfNnc`. -/
@[expose]
noncomputable def alphaDummy009 : Var :=
  (freshVar (((synCvv)).fv ∪ ((synCvv)).fv) 0)

/-- Bound variable `alphaDummy010` used by `nominalDfNnc`. -/
@[expose]
noncomputable def alphaDummy010 : Var :=
  (freshVar (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) 0)

/-- Bound variable `alphaDummy011` used by `nominalDfNnc`. -/
@[expose]
noncomputable def alphaDummy011 : Var :=
  (freshVar (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) 1)

/-- Bound variable `alphaDummy012` used by `nominalDfNnc`. -/
@[expose]
noncomputable def alphaDummy012 : Var :=
  (freshVar (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) 2)

/-- Bound variable `alphaDummy013` used by `nominalDfNnc`. -/
@[expose]
noncomputable def alphaDummy013 (y : Var) : Var :=
  (freshVar (((Class.cv y)).fv ∪ ((synC1c)).fv) 0)

/-- Bound variable `alphaDummy014` used by `nominalDfNnc`. -/
@[expose]
noncomputable def alphaDummy014 (y : Var) : Var :=
  (freshVar (((Class.cv y)).fv ∪ ((synC1c)).fv) 1)

/-- Bound variable `alphaDummy015` used by `nominalDfNnc`. -/
@[expose]
noncomputable def alphaDummy015 (y : Var) : Var :=
  (freshVar (((Class.cv y)).fv ∪ ((synC1c)).fv) 2)

/-- Bound variable `alphaDummy016` used by `nominalDfNnc`. -/
@[expose]
noncomputable def alphaDummy016 : Var :=
  (freshVar (((Class.cv alphaDummy001)).fv) 0)

/-- Bound variable `alphaDummy017` used by `nominalDfNnc`. -/
@[expose]
noncomputable def alphaDummy017 : Var :=
  (freshVar (((synCnin (Class.cv alphaDummy011) (Class.cv alphaDummy012))).fv ∪
    ((synCnin (Class.cv alphaDummy011) (Class.cv alphaDummy012))).fv) 0)

/-- Bound variable `alphaDummy018` used by `nominalDfNnc`. -/
@[expose]
noncomputable def alphaDummy018 (y : Var) : Var :=
  (freshVar (((synCnin (Class.cv (alphaDummy014 y)) (Class.cv (alphaDummy015 y)))).fv ∪
    ((synCnin (Class.cv (alphaDummy014 y)) (Class.cv (alphaDummy015 y)))).fv) 0)

/-- Bound variable `alphaDummy019` used by `nominalDfNnc`. -/
@[expose]
noncomputable def alphaDummy019 : Var :=
  (freshVar (((Class.cv alphaDummy011)).fv ∪ ((Class.cv alphaDummy012)).fv) 0)

/-- Bound variable `alphaDummy020` used by `nominalDfNnc`. -/
@[expose]
noncomputable def alphaDummy020 (y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy014 y))).fv ∪ ((Class.cv (alphaDummy015 y))).fv) 0)

/-- Bound variable `alphaDummy021` used by `nominalDfNnc`. -/
@[expose]
noncomputable def alphaDummy021 : Var :=
  (freshVar (((synCcompl (Class.cv alphaDummy011))).fv ∪ ((synCcompl (Class.cv alphaDummy012))).fv)
    0)

/-- Bound variable `alphaDummy022` used by `nominalDfNnc`. -/
@[expose]
noncomputable def alphaDummy022 (y : Var) : Var :=
  (freshVar (((synCcompl (Class.cv (alphaDummy014 y)))).fv ∪
    ((synCcompl (Class.cv (alphaDummy015 y)))).fv) 0)

/-- Bound variable `alphaDummy023` used by `nominalDfNnc`. -/
@[expose]
noncomputable def alphaDummy023 : Var :=
  (freshVar (((Class.cv alphaDummy011)).fv ∪ ((Class.cv alphaDummy011)).fv) 0)

/-- Bound variable `alphaDummy024` used by `nominalDfNnc`. -/
@[expose]
noncomputable def alphaDummy024 (y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy014 y))).fv ∪ ((Class.cv (alphaDummy014 y))).fv) 0)

/-- Bound variable `alphaDummy025` used by `nominalDfNnc`. -/
@[expose]
noncomputable def alphaDummy025 : Var :=
  (freshVar (((Class.cv alphaDummy012)).fv ∪ ((Class.cv alphaDummy012)).fv) 0)

/-- Bound variable `alphaDummy026` used by `nominalDfNnc`. -/
@[expose]
noncomputable def alphaDummy026 (y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy015 y))).fv ∪ ((Class.cv (alphaDummy015 y))).fv) 0)

theorem support_part_0000 : alphaDummy001 ∈ (((Class.cv alphaDummy001)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0000 : alphaDummy001 ∈ (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) := by
  exact (Finset.mem_union_left (((synC1c)).fv) support_part_0000)

theorem support_part_0001 (y : Var) : y ∈ (((Class.cv y)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0001 (y : Var) : y ∈ (((Class.cv y)).fv ∪ ((synC1c)).fv) := by
  exact (Finset.mem_union_left (((synC1c)).fv) (support_part_0001 y))

theorem support_part_0002 : alphaDummy001 ∈ (((Class.cv alphaDummy001)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0002 : alphaDummy001 ∈ (((Class.cv alphaDummy001)).fv) := by
  exact support_part_0002

theorem support_part_0003 :
    alphaDummy011 ∈ (((synCnin (Class.cv alphaDummy011) (Class.cv alphaDummy012))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    true_or]

theorem support_mem_0003 :
    alphaDummy011 ∈ (((synCnin (Class.cv alphaDummy011) (Class.cv alphaDummy012))).fv ∪
      ((synCnin (Class.cv alphaDummy011) (Class.cv alphaDummy012))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv alphaDummy011) (Class.cv alphaDummy012))).fv)
      support_part_0003)

theorem support_part_0004 (y : Var) :
    (alphaDummy014 y) ∈ (((synCnin (Class.cv (alphaDummy014 y)) (Class.cv (alphaDummy015 y)))).fv)
      := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    true_or]

theorem support_mem_0004 (y : Var) :
    (alphaDummy014 y) ∈ (((synCnin (Class.cv (alphaDummy014 y)) (Class.cv (alphaDummy015 y)))).fv ∪
      ((synCnin (Class.cv (alphaDummy014 y)) (Class.cv (alphaDummy015 y)))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv (alphaDummy014 y)) (Class.cv (alphaDummy015 y)))).fv)
      (support_part_0004 y))

theorem support_part_0005 : alphaDummy011 ∈ (((Class.cv alphaDummy011)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0005 :
    alphaDummy011 ∈ (((Class.cv alphaDummy011)).fv ∪ ((Class.cv alphaDummy012)).fv) := by
  exact (Finset.mem_union_left (((Class.cv alphaDummy012)).fv) support_part_0005)

theorem support_part_0006 (y : Var) : (alphaDummy014 y) ∈ (((Class.cv (alphaDummy014 y))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0006 (y : Var) :
    (alphaDummy014 y) ∈ (((Class.cv (alphaDummy014 y))).fv ∪ ((Class.cv (alphaDummy015 y))).fv) :=
  by
  exact (Finset.mem_union_left (((Class.cv (alphaDummy015 y))).fv) (support_part_0006 y))

theorem support_part_0007 :
    alphaDummy012 ∈ (((synCnin (Class.cv alphaDummy011) (Class.cv alphaDummy012))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    or_true]

theorem support_mem_0007 :
    alphaDummy012 ∈ (((synCnin (Class.cv alphaDummy011) (Class.cv alphaDummy012))).fv ∪
      ((synCnin (Class.cv alphaDummy011) (Class.cv alphaDummy012))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv alphaDummy011) (Class.cv alphaDummy012))).fv)
      support_part_0007)

theorem support_part_0008 (y : Var) :
    (alphaDummy015 y) ∈ (((synCnin (Class.cv (alphaDummy014 y)) (Class.cv (alphaDummy015 y)))).fv)
      := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    or_true]

theorem support_mem_0008 (y : Var) :
    (alphaDummy015 y) ∈ (((synCnin (Class.cv (alphaDummy014 y)) (Class.cv (alphaDummy015 y)))).fv ∪
      ((synCnin (Class.cv (alphaDummy014 y)) (Class.cv (alphaDummy015 y)))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv (alphaDummy014 y)) (Class.cv (alphaDummy015 y)))).fv)
      (support_part_0008 y))

theorem support_part_0009 : alphaDummy012 ∈ (((Class.cv alphaDummy012)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0009 :
    alphaDummy012 ∈ (((Class.cv alphaDummy011)).fv ∪ ((Class.cv alphaDummy012)).fv) := by
  exact (Finset.mem_union_right (((Class.cv alphaDummy011)).fv) support_part_0009)

theorem support_part_0010 (y : Var) : (alphaDummy015 y) ∈ (((Class.cv (alphaDummy015 y))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0010 (y : Var) :
    (alphaDummy015 y) ∈ (((Class.cv (alphaDummy014 y))).fv ∪ ((Class.cv (alphaDummy015 y))).fv) :=
  by
  exact (Finset.mem_union_right (((Class.cv (alphaDummy014 y))).fv) (support_part_0010 y))

theorem support_part_0011 : alphaDummy011 ∈ (((synCcompl (Class.cv alphaDummy011))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0011 :
    alphaDummy011 ∈ (((synCcompl (Class.cv alphaDummy011))).fv ∪
      ((synCcompl (Class.cv alphaDummy012))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (Class.cv alphaDummy012))).fv) support_part_0011)

theorem support_part_0012 (y : Var) :
    (alphaDummy014 y) ∈ (((synCcompl (Class.cv (alphaDummy014 y)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0012 (y : Var) :
    (alphaDummy014 y) ∈ (((synCcompl (Class.cv (alphaDummy014 y)))).fv ∪
      ((synCcompl (Class.cv (alphaDummy015 y)))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (Class.cv (alphaDummy015 y)))).fv) (support_part_0012 y))

theorem support_part_0013 : alphaDummy011 ∈ (((Class.cv alphaDummy011)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0013 :
    alphaDummy011 ∈ (((Class.cv alphaDummy011)).fv ∪ ((Class.cv alphaDummy011)).fv) := by
  exact (Finset.mem_union_left (((Class.cv alphaDummy011)).fv) support_part_0013)

theorem support_part_0014 (y : Var) : (alphaDummy014 y) ∈ (((Class.cv (alphaDummy014 y))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0014 (y : Var) :
    (alphaDummy014 y) ∈ (((Class.cv (alphaDummy014 y))).fv ∪ ((Class.cv (alphaDummy014 y))).fv) :=
  by
  exact (Finset.mem_union_left (((Class.cv (alphaDummy014 y))).fv) (support_part_0014 y))

theorem support_part_0015 : alphaDummy012 ∈ (((synCcompl (Class.cv alphaDummy012))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0015 :
    alphaDummy012 ∈ (((synCcompl (Class.cv alphaDummy011))).fv ∪
      ((synCcompl (Class.cv alphaDummy012))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (Class.cv alphaDummy011))).fv) support_part_0015)

theorem support_part_0016 (y : Var) :
    (alphaDummy015 y) ∈ (((synCcompl (Class.cv (alphaDummy015 y)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0016 (y : Var) :
    (alphaDummy015 y) ∈ (((synCcompl (Class.cv (alphaDummy014 y)))).fv ∪
      ((synCcompl (Class.cv (alphaDummy015 y)))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (Class.cv (alphaDummy014 y)))).fv) (support_part_0016 y))

theorem support_part_0017 : alphaDummy012 ∈ (((Class.cv alphaDummy012)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0017 :
    alphaDummy012 ∈ (((Class.cv alphaDummy012)).fv ∪ ((Class.cv alphaDummy012)).fv) := by
  exact (Finset.mem_union_left (((Class.cv alphaDummy012)).fv) support_part_0017)

theorem support_part_0018 (y : Var) : (alphaDummy015 y) ∈ (((Class.cv (alphaDummy015 y))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0018 (y : Var) :
    (alphaDummy015 y) ∈ (((Class.cv (alphaDummy015 y))).fv ∪ ((Class.cv (alphaDummy015 y))).fv) :=
  by
  exact (Finset.mem_union_left (((Class.cv (alphaDummy015 y))).fv) (support_part_0018 y))

/-- Alpha certificate `splitAlpha0000` used by `nominalDfNnc`. -/
@[expose]
noncomputable def splitAlpha0000 (y b : Var) :
    TAlphaWff [(alphaDummy012, (alphaDummy015 y)), (alphaDummy011, (alphaDummy014 y)),
      (alphaDummy010, (alphaDummy013 y)), (alphaDummy001, y), (alphaDummy000, b),
      (alphaDummy003, (alphaDummy005 y b)), (alphaDummy002, (alphaDummy004 y b))]
      (Wff.imp (Wff.classEq (synCin (Class.cv alphaDummy011) (Class.cv alphaDummy012)) (synC0))
      (Wff.neg (Wff.classEq (Class.cv alphaDummy010) (synCun (Class.cv alphaDummy011)
      (Class.cv alphaDummy012))))) (Wff.imp (Wff.classEq (synCin (Class.cv (alphaDummy014 y))
      (Class.cv (alphaDummy015 y))) (synC0)) (Wff.neg (Wff.classEq (Class.cv (alphaDummy013 y))
      (synCun (Class.cv (alphaDummy014 y)) (Class.cv (alphaDummy015 y)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0005 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0006 y) 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar support_mem_0003 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0004 y) 0)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv y)).fv ∪ ((synC1c)).fv) (by decide)) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0009 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0010 y) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0007 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0008 y) 0)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.objEq (TAlphaVar.here _ _ _) (TAlphaVar.here _ _ _)) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.objEq (TAlphaVar.here _ _ _) (TAlphaVar.here _ _ _)) <| TAlphaWff.neg <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv y)).fv ∪ ((synC1c)).fv) (by decide)) <| TAlphaVar.there
        (freshVar_injective (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv y)).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0013 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0014 y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0011 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0012 y) 0)) <| TAlphaVar.there
        (freshVar_injective (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv y)).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0017 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0018 y) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0015 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0016 y) 0)) <| TAlphaVar.here _ _ _

end NncAlpha

open NncAlpha

/-- Checked nominal proof certificate identified upstream as `nominal_df_nnc`. -/
@[expose]
noncomputable def nominalDfNnc (y : Var) (b : Var) (dv_b_y : b ≠ y) :
    Nominal.NPrf
      (.classEq (synCnnc) (synCint (.cab b (synWa (.classMem (synC0c) (.cv b))
              (synWral y (.cv b) (.classMem (synCplc (.cv y) (synC1c)) (.cv b))))))) :=
  by
  exact Nominal.alphaClassEq <| TAlphaClass.cab <| TAlphaWff.all <| TAlphaWff.imp
      (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
        TAlphaWff.conj
          (TAlphaWff.classMem
              (TAlphaClass.cab <| TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                TAlphaWff.neg <| TAlphaWff.conj
                  (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                    TAlphaWff.objEq (TAlphaVar.here _ _ _) (TAlphaVar.here _ _ _)) <|
                TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                TAlphaWff.neg <| TAlphaWff.conjSelf <|
                TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                TAlphaWff.objEq (TAlphaVar.here _ _ _) (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
            TAlphaVar.here _ _ _) <| TAlphaWff.all <| TAlphaWff.imp
          (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
            TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide)) dv_b_y <|
            TAlphaVar.here _ _ _) <| TAlphaWff.classMem
          (TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
              (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0000 1))
                  (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0001 y) 1)) <| TAlphaVar.there
                  (Nat.ne_of_lt (mem_lt_freshVar support_mem_0000 0))
                  (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0001 y) 0)) <|
                TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
              (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                TAlphaWff.ex <| TAlphaWff.classEq
                  (TAlphaClass.cv <| TAlphaVar.there
                      (freshVar_injective ((∅ : Finset Var)) (by decide))
                      (freshVar_injective ((∅ : Finset Var)) (by decide)) <|
                    TAlphaVar.here _ _ _) <| TAlphaClass.cab <|
                TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0002 0))
                  (Nat.ne_of_lt (mem_lt_freshVar support_mem_0002 0)) <| TAlphaVar.here _ _ _) <|
            TAlphaWff.neg (splitAlpha0000 y b)) <| TAlphaClass.cv <|
        TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide)) dv_b_y <|
        TAlphaVar.here _ _ _) <| TAlphaWff.objMem
      (TAlphaVar.there
          (freshVar_injective (((Class.cab alphaDummy000 (synWa (Wff.classMem (synC0c) (Class.cv
              alphaDummy000)) (synWral alphaDummy001 (Class.cv alphaDummy000) (Wff.classMem (synCplc
              (Class.cv alphaDummy001) (synC1c)) (Class.cv alphaDummy000)))))).fv) (by decide))
          (freshVar_injective (((Class.cab b (synWa (Wff.classMem (synC0c) (Class.cv b)) (synWral y
              (Class.cv b) (Wff.classMem (synCplc (Class.cv y) (synC1c)) (Class.cv b)))))).fv) (by
              decide)) <| TAlphaVar.here _ _ _) <| TAlphaVar.here _ _ _

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
