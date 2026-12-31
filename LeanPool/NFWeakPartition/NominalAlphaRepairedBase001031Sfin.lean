/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NominalAlphaTransport
public import LeanPool.NFWeakPartition.WPPCompactSyntaxFVExplicitPart010
public import LeanPool.NFWeakPartition.FocusedFVPaths

/-! NF weak partition development: NominalAlphaRepairedBase001031Sfin. -/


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

/-! Shared variables, support facts, and alpha certificates for `nominalDfSfin`. -/


namespace SfinAlpha

/-- Bound variable `alphaDummy000` used by `nominalDfSfin`. -/
@[expose]
noncomputable def alphaDummy000 (M N : Class) : Var :=
  (freshVar ((M).fv ∪ (N).fv) 0)

/-- Bound variable `alphaDummy001` used by `nominalDfSfin`. -/
@[expose]
noncomputable def alphaDummy001 : Var :=
  (freshVar ((∅ : Finset Var)) 0)

/-- Bound variable `alphaDummy002` used by `nominalDfSfin`. -/
@[expose]
noncomputable def alphaDummy002 : Var :=
  (freshVar ((∅ : Finset Var)) 1)

/-- Bound variable `alphaDummy003` used by `nominalDfSfin`. -/
@[expose]
noncomputable def alphaDummy003 : Var :=
  (freshVar (((Class.cab alphaDummy001 (synWa (Wff.classMem (synC0c) (Class.cv alphaDummy001))
    (synWral alphaDummy002 (Class.cv alphaDummy001) (Wff.classMem (synCplc (Class.cv alphaDummy002)
    (synC1c)) (Class.cv alphaDummy001)))))).fv) 0)

/-- Bound variable `alphaDummy004` used by `nominalDfSfin`. -/
@[expose]
noncomputable def alphaDummy004 : Var :=
  (freshVar (((Class.cab alphaDummy001 (synWa (Wff.classMem (synC0c) (Class.cv alphaDummy001))
    (synWral alphaDummy002 (Class.cv alphaDummy001) (Wff.classMem (synCplc (Class.cv alphaDummy002)
    (synC1c)) (Class.cv alphaDummy001)))))).fv) 1)

/-- Bound variable `alphaDummy005` used by `nominalDfSfin`. -/
@[expose]
noncomputable def alphaDummy005 : Var :=
  (freshVar (((synC0)).fv) 0)

/-- Bound variable `alphaDummy006` used by `nominalDfSfin`. -/
@[expose]
noncomputable def alphaDummy006 : Var :=
  (freshVar (((synCnin (synCvv) (synCcompl (synCvv)))).fv ∪ ((synCnin (synCvv)
    (synCcompl (synCvv)))).fv) 0)

/-- Bound variable `alphaDummy007` used by `nominalDfSfin`. -/
@[expose]
noncomputable def alphaDummy007 : Var :=
  (freshVar (((synCvv)).fv ∪ ((synCcompl (synCvv))).fv) 0)

/-- Bound variable `alphaDummy008` used by `nominalDfSfin`. -/
@[expose]
noncomputable def alphaDummy008 : Var :=
  (freshVar (((synCvv)).fv ∪ ((synCvv)).fv) 0)

/-- Bound variable `alphaDummy009` used by `nominalDfSfin`. -/
@[expose]
noncomputable def alphaDummy009 : Var :=
  (freshVar (((Class.cv alphaDummy002)).fv ∪ ((synC1c)).fv) 0)

/-- Bound variable `alphaDummy010` used by `nominalDfSfin`. -/
@[expose]
noncomputable def alphaDummy010 : Var :=
  (freshVar (((Class.cv alphaDummy002)).fv ∪ ((synC1c)).fv) 1)

/-- Bound variable `alphaDummy011` used by `nominalDfSfin`. -/
@[expose]
noncomputable def alphaDummy011 : Var :=
  (freshVar (((Class.cv alphaDummy002)).fv ∪ ((synC1c)).fv) 2)

/-- Bound variable `alphaDummy012` used by `nominalDfSfin`. -/
@[expose]
noncomputable def alphaDummy012 : Var :=
  (freshVar (((Class.cv alphaDummy002)).fv) 0)

/-- Bound variable `alphaDummy013` used by `nominalDfSfin`. -/
@[expose]
noncomputable def alphaDummy013 : Var :=
  (freshVar (((synCnin (Class.cv alphaDummy010) (Class.cv alphaDummy011))).fv ∪
    ((synCnin (Class.cv alphaDummy010) (Class.cv alphaDummy011))).fv) 0)

/-- Bound variable `alphaDummy014` used by `nominalDfSfin`. -/
@[expose]
noncomputable def alphaDummy014 : Var :=
  (freshVar (((Class.cv alphaDummy010)).fv ∪ ((Class.cv alphaDummy011)).fv) 0)

/-- Bound variable `alphaDummy015` used by `nominalDfSfin`. -/
@[expose]
noncomputable def alphaDummy015 : Var :=
  (freshVar (((synCcompl (Class.cv alphaDummy010))).fv ∪ ((synCcompl (Class.cv alphaDummy011))).fv)
    0)

/-- Bound variable `alphaDummy016` used by `nominalDfSfin`. -/
@[expose]
noncomputable def alphaDummy016 : Var :=
  (freshVar (((Class.cv alphaDummy010)).fv ∪ ((Class.cv alphaDummy010)).fv) 0)

/-- Bound variable `alphaDummy017` used by `nominalDfSfin`. -/
@[expose]
noncomputable def alphaDummy017 : Var :=
  (freshVar (((Class.cv alphaDummy011)).fv ∪ ((Class.cv alphaDummy011)).fv) 0)

/-- Bound variable `alphaDummy018` used by `nominalDfSfin`. -/
@[expose]
noncomputable def alphaDummy018 (M N : Class) : Var :=
  (freshVar (((synCnin (synCpw (Class.cv (alphaDummy000 M N))) (synC1c))).fv ∪
    ((synCnin (synCpw (Class.cv (alphaDummy000 M N))) (synC1c))).fv) 0)

/-- Bound variable `alphaDummy019` used by `nominalDfSfin`. -/
@[expose]
noncomputable def alphaDummy019 (a : Var) : Var :=
  (freshVar (((synCnin (synCpw (Class.cv a)) (synC1c))).fv ∪ ((synCnin (synCpw (Class.cv a))
    (synC1c))).fv) 0)

/-- Bound variable `alphaDummy020` used by `nominalDfSfin`. -/
@[expose]
noncomputable def alphaDummy020 (M N : Class) : Var :=
  (freshVar (((synCpw (Class.cv (alphaDummy000 M N)))).fv ∪ ((synC1c)).fv) 0)

/-- Bound variable `alphaDummy021` used by `nominalDfSfin`. -/
@[expose]
noncomputable def alphaDummy021 (a : Var) : Var :=
  (freshVar (((synCpw (Class.cv a))).fv ∪ ((synC1c)).fv) 0)

/-- Bound variable `alphaDummy022` used by `nominalDfSfin`. -/
@[expose]
noncomputable def alphaDummy022 (M N : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy000 M N))).fv) 0)

/-- Bound variable `alphaDummy023` used by `nominalDfSfin`. -/
@[expose]
noncomputable def alphaDummy023 (a : Var) : Var :=
  (freshVar (((Class.cv a)).fv) 0)

/-- Bound variable `alphaDummy024` used by `nominalDfSfin`. -/
@[expose]
noncomputable def alphaDummy024 (M N : Class) : Var :=
  (freshVar (((synCnin (Class.cv (alphaDummy022 M N)) (Class.cv (alphaDummy000 M N)))).fv ∪
    ((synCnin (Class.cv (alphaDummy022 M N)) (Class.cv (alphaDummy000 M N)))).fv) 0)

/-- Bound variable `alphaDummy025` used by `nominalDfSfin`. -/
@[expose]
noncomputable def alphaDummy025 (a : Var) : Var :=
  (freshVar (((synCnin (Class.cv (alphaDummy023 a)) (Class.cv a))).fv ∪
    ((synCnin (Class.cv (alphaDummy023 a)) (Class.cv a))).fv) 0)

/-- Bound variable `alphaDummy026` used by `nominalDfSfin`. -/
@[expose]
noncomputable def alphaDummy026 (M N : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy022 M N))).fv ∪ ((Class.cv (alphaDummy000 M N))).fv) 0)

/-- Bound variable `alphaDummy027` used by `nominalDfSfin`. -/
@[expose]
noncomputable def alphaDummy027 (a : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy023 a))).fv ∪ ((Class.cv a)).fv) 0)

theorem fresh_029 (M N : Class) : (alphaDummy000 M N) ∉ ((M).fv ∪ (N).fv) := by
  exact freshVar_not_mem ((M).fv ∪ (N).fv) 0

theorem support_part_0000 : alphaDummy002 ∈ (((Class.cv alphaDummy002)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0000 : alphaDummy002 ∈ (((Class.cv alphaDummy002)).fv ∪ ((synC1c)).fv) := by
  exact (Finset.mem_union_left (((synC1c)).fv) support_part_0000)

theorem support_part_0001 : alphaDummy002 ∈ (((Class.cv alphaDummy002)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0001 : alphaDummy002 ∈ (((Class.cv alphaDummy002)).fv) := by
  exact support_part_0001

theorem support_part_0002 :
    alphaDummy010 ∈ (((synCnin (Class.cv alphaDummy010) (Class.cv alphaDummy011))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    true_or]

theorem support_mem_0002 :
    alphaDummy010 ∈ (((synCnin (Class.cv alphaDummy010) (Class.cv alphaDummy011))).fv ∪
      ((synCnin (Class.cv alphaDummy010) (Class.cv alphaDummy011))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv alphaDummy010) (Class.cv alphaDummy011))).fv)
      support_part_0002)

theorem support_part_0003 : alphaDummy010 ∈ (((Class.cv alphaDummy010)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0003 :
    alphaDummy010 ∈ (((Class.cv alphaDummy010)).fv ∪ ((Class.cv alphaDummy011)).fv) := by
  exact (Finset.mem_union_left (((Class.cv alphaDummy011)).fv) support_part_0003)

theorem support_part_0004 :
    alphaDummy011 ∈ (((synCnin (Class.cv alphaDummy010) (Class.cv alphaDummy011))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    or_true]

theorem support_mem_0004 :
    alphaDummy011 ∈ (((synCnin (Class.cv alphaDummy010) (Class.cv alphaDummy011))).fv ∪
      ((synCnin (Class.cv alphaDummy010) (Class.cv alphaDummy011))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv alphaDummy010) (Class.cv alphaDummy011))).fv)
      support_part_0004)

theorem support_part_0005 : alphaDummy011 ∈ (((Class.cv alphaDummy011)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0005 :
    alphaDummy011 ∈ (((Class.cv alphaDummy010)).fv ∪ ((Class.cv alphaDummy011)).fv) := by
  exact (Finset.mem_union_right (((Class.cv alphaDummy010)).fv) support_part_0005)

theorem support_part_0006 : alphaDummy010 ∈ (((synCcompl (Class.cv alphaDummy010))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0006 :
    alphaDummy010 ∈ (((synCcompl (Class.cv alphaDummy010))).fv ∪
      ((synCcompl (Class.cv alphaDummy011))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (Class.cv alphaDummy011))).fv) support_part_0006)

theorem support_part_0007 : alphaDummy010 ∈ (((Class.cv alphaDummy010)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0007 :
    alphaDummy010 ∈ (((Class.cv alphaDummy010)).fv ∪ ((Class.cv alphaDummy010)).fv) := by
  exact (Finset.mem_union_left (((Class.cv alphaDummy010)).fv) support_part_0007)

theorem support_part_0008 : alphaDummy011 ∈ (((synCcompl (Class.cv alphaDummy011))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0008 :
    alphaDummy011 ∈ (((synCcompl (Class.cv alphaDummy010))).fv ∪
      ((synCcompl (Class.cv alphaDummy011))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (Class.cv alphaDummy010))).fv) support_part_0008)

theorem support_part_0009 : alphaDummy011 ∈ (((Class.cv alphaDummy011)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0009 :
    alphaDummy011 ∈ (((Class.cv alphaDummy011)).fv ∪ ((Class.cv alphaDummy011)).fv) := by
  exact (Finset.mem_union_left (((Class.cv alphaDummy011)).fv) support_part_0009)

theorem support_part_0010 (M N : Class) :
    (alphaDummy022 M N) ∈ (((synCnin (Class.cv (alphaDummy022 M N))
      (Class.cv (alphaDummy000 M N)))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    true_or]

theorem support_mem_0010 (M N : Class) :
    (alphaDummy022 M N) ∈ (((synCnin (Class.cv (alphaDummy022 M N))
      (Class.cv (alphaDummy000 M N)))).fv ∪ ((synCnin (Class.cv (alphaDummy022 M N))
      (Class.cv (alphaDummy000 M N)))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv (alphaDummy022 M N)) (Class.cv (alphaDummy000 M N)))).fv)
      (support_part_0010 M N))

theorem support_part_0011 (a : Var) :
    (alphaDummy023 a) ∈ (((synCnin (Class.cv (alphaDummy023 a)) (Class.cv a))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    true_or]

theorem support_mem_0011 (a : Var) :
    (alphaDummy023 a) ∈ (((synCnin (Class.cv (alphaDummy023 a)) (Class.cv a))).fv ∪
      ((synCnin (Class.cv (alphaDummy023 a)) (Class.cv a))).fv) := by
  exact
    (Finset.mem_union_left (((synCnin (Class.cv (alphaDummy023 a)) (Class.cv a))).fv)
      (support_part_0011 a))

theorem support_part_0012 (M N : Class) :
    (alphaDummy022 M N) ∈ (((Class.cv (alphaDummy022 M N))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0012 (M N : Class) :
    (alphaDummy022 M N) ∈ (((Class.cv (alphaDummy022 M N))).fv ∪
      ((Class.cv (alphaDummy000 M N))).fv) := by
  exact (Finset.mem_union_left (((Class.cv (alphaDummy000 M N))).fv) (support_part_0012 M N))

theorem support_part_0013 (a : Var) : (alphaDummy023 a) ∈ (((Class.cv (alphaDummy023 a))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0013 (a : Var) :
    (alphaDummy023 a) ∈ (((Class.cv (alphaDummy023 a))).fv ∪ ((Class.cv a)).fv) := by
  exact (Finset.mem_union_left (((Class.cv a)).fv) (support_part_0013 a))

theorem support_part_0014 (M N : Class) :
    (alphaDummy000 M N) ∈ (((synCnin (synCpw (Class.cv (alphaDummy000 M N))) (synC1c))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_c1c,
    fv_syn_cnin, fv_syn_cpw, eq_self, true_or]

theorem support_mem_0014 (M N : Class) :
    (alphaDummy000 M N) ∈ (((synCnin (synCpw (Class.cv (alphaDummy000 M N))) (synC1c))).fv ∪
      ((synCnin (synCpw (Class.cv (alphaDummy000 M N))) (synC1c))).fv) := by
  exact
    (Finset.mem_union_left (((synCnin (synCpw (Class.cv (alphaDummy000 M N))) (synC1c))).fv)
      (support_part_0014 M N))

theorem support_part_0015 (a : Var) : a ∈ (((synCnin (synCpw (Class.cv a)) (synC1c))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_c1c,
    fv_syn_cnin, fv_syn_cpw, eq_self, true_or]

theorem support_mem_0015 (a : Var) :
    a ∈ (((synCnin (synCpw (Class.cv a)) (synC1c))).fv ∪ ((synCnin (synCpw (Class.cv a))
      (synC1c))).fv) := by
  exact
    (Finset.mem_union_left (((synCnin (synCpw (Class.cv a)) (synC1c))).fv)
      (support_part_0015 a))

theorem support_part_0016 (M N : Class) :
    (alphaDummy000 M N) ∈ (((synCpw (Class.cv (alphaDummy000 M N)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_cpw, eq_self]

theorem support_mem_0016 (M N : Class) :
    (alphaDummy000 M N) ∈ (((synCpw (Class.cv (alphaDummy000 M N)))).fv ∪ ((synC1c)).fv) := by
  exact (Finset.mem_union_left (((synC1c)).fv) (support_part_0016 M N))

theorem support_part_0017 (a : Var) : a ∈ (((synCpw (Class.cv a))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_cpw, eq_self]

theorem support_mem_0017 (a : Var) : a ∈ (((synCpw (Class.cv a))).fv ∪ ((synC1c)).fv) := by
  exact (Finset.mem_union_left (((synC1c)).fv) (support_part_0017 a))

theorem support_part_0018 (M N : Class) :
    (alphaDummy000 M N) ∈ (((Class.cv (alphaDummy000 M N))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0018 (M N : Class) :
    (alphaDummy000 M N) ∈ (((Class.cv (alphaDummy000 M N))).fv) := by
  exact (support_part_0018 M N)

theorem support_part_0019 (a : Var) : a ∈ (((Class.cv a)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0019 (a : Var) : a ∈ (((Class.cv a)).fv) := by
  exact (support_part_0019 a)

theorem support_part_0020 (M N : Class) :
    (alphaDummy000 M N) ∈ (((synCnin (Class.cv (alphaDummy022 M N))
      (Class.cv (alphaDummy000 M N)))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    or_true]

theorem support_mem_0020 (M N : Class) :
    (alphaDummy000 M N) ∈ (((synCnin (Class.cv (alphaDummy022 M N))
      (Class.cv (alphaDummy000 M N)))).fv ∪ ((synCnin (Class.cv (alphaDummy022 M N))
      (Class.cv (alphaDummy000 M N)))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv (alphaDummy022 M N)) (Class.cv (alphaDummy000 M N)))).fv)
      (support_part_0020 M N))

theorem support_part_0021 (a : Var) :
    a ∈ (((synCnin (Class.cv (alphaDummy023 a)) (Class.cv a))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    or_true]

theorem support_mem_0021 (a : Var) :
    a ∈ (((synCnin (Class.cv (alphaDummy023 a)) (Class.cv a))).fv ∪
      ((synCnin (Class.cv (alphaDummy023 a)) (Class.cv a))).fv) := by
  exact
    (Finset.mem_union_left (((synCnin (Class.cv (alphaDummy023 a)) (Class.cv a))).fv)
      (support_part_0021 a))

theorem support_part_0022 (M N : Class) :
    (alphaDummy000 M N) ∈ (((Class.cv (alphaDummy000 M N))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0022 (M N : Class) :
    (alphaDummy000 M N) ∈ (((Class.cv (alphaDummy022 M N))).fv ∪
      ((Class.cv (alphaDummy000 M N))).fv) := by
  exact (Finset.mem_union_right (((Class.cv (alphaDummy022 M N))).fv) (support_part_0022 M N))

theorem support_part_0023 (a : Var) : a ∈ (((Class.cv a)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0023 (a : Var) : a ∈ (((Class.cv (alphaDummy023 a))).fv ∪ ((Class.cv a)).fv) :=
  by
  exact (Finset.mem_union_right (((Class.cv (alphaDummy023 a))).fv) (support_part_0023 a))

/-- Alpha certificate `splitAlpha0000` used by `nominalDfSfin`. -/
@[expose]
noncomputable def splitAlpha0000 :
    TAlphaWff [(alphaDummy011, alphaDummy011), (alphaDummy010, alphaDummy010),
      (alphaDummy009, alphaDummy009), (alphaDummy002, alphaDummy002),
      (alphaDummy001, alphaDummy001), (alphaDummy004, alphaDummy004),
      (alphaDummy003, alphaDummy003)] (Wff.imp (Wff.classEq (synCin (Class.cv alphaDummy010)
      (Class.cv alphaDummy011)) (synC0)) (Wff.neg (Wff.classEq (Class.cv alphaDummy009)
      (synCun (Class.cv alphaDummy010) (Class.cv alphaDummy011)))))
      (Wff.imp (Wff.classEq (synCin (Class.cv alphaDummy010) (Class.cv alphaDummy011)) (synC0))
      (Wff.neg (Wff.classEq (Class.cv alphaDummy009) (synCun (Class.cv alphaDummy010)
      (Class.cv alphaDummy011))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0003 0))
                (Nat.ne_of_lt (mem_lt_freshVar support_mem_0003 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar support_mem_0002 0))
                (Nat.ne_of_lt (mem_lt_freshVar support_mem_0002 0)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv alphaDummy002)).fv ∪ ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv alphaDummy002)).fv ∪ ((synC1c)).fv) (by decide)) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0005 0))
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0005 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0004 0))
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0004 0)) <| TAlphaVar.here _ _ _) <|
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
        (freshVar_injective (((Class.cv alphaDummy002)).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv alphaDummy002)).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv alphaDummy002)).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv alphaDummy002)).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0007 0))
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0007 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0006 0))
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0006 0)) <| TAlphaVar.there
        (freshVar_injective (((Class.cv alphaDummy002)).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv alphaDummy002)).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0009 0))
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0009 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0008 0))
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0008 0)) <| TAlphaVar.here _ _ _

/-- Alpha certificate `splitAlpha0001` used by `nominalDfSfin`. -/
@[expose]
noncomputable def splitAlpha0001 (M : Class) :
    TAlphaWff [] (Wff.classMem M (synCnnc)) (Wff.classMem M (synCnnc)) :=
  TAlphaWff.classMem
    (TAlphaClass.reflOfFvFresh _ _
        (by
          intro a b h hne
          simp only [List.not_mem_nil] at h)) <| TAlphaClass.cab <| TAlphaWff.all <| TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.conj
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
          TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide))
            (freshVar_injective ((∅ : Finset Var)) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaWff.classMem
        (TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0000 1))
                (Nat.ne_of_lt (mem_lt_freshVar support_mem_0000 1)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar support_mem_0000 0))
                (Nat.ne_of_lt (mem_lt_freshVar support_mem_0000 0)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective ((∅ : Finset Var)) (by decide))
                    (freshVar_injective ((∅ : Finset Var)) (by decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaClass.cab <| TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0001 0))
                (Nat.ne_of_lt (mem_lt_freshVar support_mem_0001 0)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.neg splitAlpha0000) <| TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective ((∅ : Finset Var)) (by decide))
        (freshVar_injective ((∅ : Finset Var)) (by decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.objMem
    (TAlphaVar.there
        (freshVar_injective (((Class.cab alphaDummy001 (synWa (Wff.classMem (synC0c) (Class.cv
            alphaDummy001)) (synWral alphaDummy002 (Class.cv alphaDummy001) (Wff.classMem (synCplc
            (Class.cv alphaDummy002) (synC1c)) (Class.cv alphaDummy001)))))).fv) (by decide))
        (freshVar_injective (((Class.cab alphaDummy001 (synWa (Wff.classMem (synC0c) (Class.cv
            alphaDummy001)) (synWral alphaDummy002 (Class.cv alphaDummy001) (Wff.classMem (synCplc
            (Class.cv alphaDummy002) (synC1c)) (Class.cv alphaDummy001)))))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaVar.here _ _ _

/-- Alpha certificate `splitAlpha0002` used by `nominalDfSfin`. -/
@[expose]
noncomputable def splitAlpha0002 (N : Class) :
    TAlphaWff [] (Wff.classMem N (synCnnc)) (Wff.classMem N (synCnnc)) :=
  TAlphaWff.classMem
    (TAlphaClass.reflOfFvFresh _ _
        (by
          intro a b h hne
          simp only [List.not_mem_nil] at h)) <| TAlphaClass.cab <| TAlphaWff.all <| TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.conj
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
          TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide))
            (freshVar_injective ((∅ : Finset Var)) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaWff.classMem
        (TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0000 1))
                (Nat.ne_of_lt (mem_lt_freshVar support_mem_0000 1)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar support_mem_0000 0))
                (Nat.ne_of_lt (mem_lt_freshVar support_mem_0000 0)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective ((∅ : Finset Var)) (by decide))
                    (freshVar_injective ((∅ : Finset Var)) (by decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaClass.cab <| TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0001 0))
                (Nat.ne_of_lt (mem_lt_freshVar support_mem_0001 0)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.neg splitAlpha0000) <| TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective ((∅ : Finset Var)) (by decide))
        (freshVar_injective ((∅ : Finset Var)) (by decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.objMem
    (TAlphaVar.there
        (freshVar_injective (((Class.cab alphaDummy001 (synWa (Wff.classMem (synC0c) (Class.cv
            alphaDummy001)) (synWral alphaDummy002 (Class.cv alphaDummy001) (Wff.classMem (synCplc
            (Class.cv alphaDummy002) (synC1c)) (Class.cv alphaDummy001)))))).fv) (by decide))
        (freshVar_injective (((Class.cab alphaDummy001 (synWa (Wff.classMem (synC0c) (Class.cv
            alphaDummy001)) (synWral alphaDummy002 (Class.cv alphaDummy001) (Wff.classMem (synCplc
            (Class.cv alphaDummy002) (synC1c)) (Class.cv alphaDummy001)))))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaVar.here _ _ _

/-- Alpha certificate `splitAlpha0003` used by `nominalDfSfin`. -/
@[expose]
noncomputable def splitAlpha0003 (M N : Class) (a : Var) :
    TAlphaWff [((alphaDummy018 M N), (alphaDummy019 a)), ((alphaDummy000 M N), a)]
      (Wff.imp (Wff.classMem (Class.cv (alphaDummy018 M N))
      (synCnin (synCpw (Class.cv (alphaDummy000 M N))) (synC1c)))
      (Wff.neg (Wff.classMem (Class.cv (alphaDummy018 M N))
      (synCnin (synCpw (Class.cv (alphaDummy000 M N))) (synC1c)))))
      (Wff.imp (Wff.classMem (Class.cv (alphaDummy019 a)) (synCnin (synCpw (Class.cv a)) (synC1c)))
      (Wff.neg (Wff.classMem (Class.cv (alphaDummy019 a)) (synCnin (synCpw (Class.cv a))
      (synC1c))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0012 M N) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 a) 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0010 M N) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0011 a) 0)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0022 M N) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0023 a) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0020 M N) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0021 a) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0018 M N) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0019 a) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0016 M N) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0017 a) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0014 M N) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0015 a) 0)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide))
        (freshVar_injective ((∅ : Finset Var)) (by decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaClass.cab <| TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
  TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0001 0))
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0001 0)) <| TAlphaVar.here _ _ _

end SfinAlpha

open SfinAlpha

/-- Checked nominal proof certificate identified upstream as `nominal_df_sfin`. -/
@[expose]
noncomputable def nominalDfSfin (M : Class) (N : Class) (a : Var) (dv_M_a : a ∉ M.fv)
    (dv_N_a : a ∉ N.fv) :
    Nominal.NPrf
      (synWb (synWsfin M N) (synW3a (.classMem M (synCnnc)) (.classMem N (synCnnc))
          (synWex a (synWa (.classMem (synCpw1 (.cv a)) M)
              (.classMem (synCpw (.cv a)) N))))) :=
  by
  have fresh_029 := fresh_029 M N
  change
    Nominal.NPrf
      (Wff.biimp (synWsfin M N)
        (synW3a (Wff.classMem M (synCnnc)) (Wff.classMem N (synCnnc)) (synWex a
            (synWa (Wff.classMem (synCpw1 (Class.cv a)) M)
              (Wff.classMem (synCpw (Class.cv a)) N)))))
  exact Nominal.alphaBiimp <|
    TAlphaWff.conj (TAlphaWff.conj (splitAlpha0001 M) (splitAlpha0002 N)) <| TAlphaWff.ex <|
    TAlphaWff.conj
      (TAlphaWff.classMem
          (TAlphaClass.cab (TAlphaWff.neg (TAlphaWff.neg (splitAlpha0003 M N a)))) <|
        TAlphaClass.reflOfFvFresh _ _
          (by
            intro a b h hne
            simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
            repeat' ((rcases h with ⟨rfl, rfl⟩))
            aesop)) <| TAlphaWff.classMem
      (TAlphaClass.cab <| TAlphaWff.classEq
          (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
            TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
            TAlphaWff.neg <| TAlphaWff.conj
              (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0012 M N) 0))
                  (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 a) 0)) <| TAlphaVar.there
                  (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0010 M N) 0))
                  (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0011 a) 0)) <|
                TAlphaVar.here _ _ _) <|
            TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
            TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0022 M N) 0))
              (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0023 a) 0)) <| TAlphaVar.there
              (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0020 M N) 0))
              (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0021 a) 0)) <| TAlphaVar.there
              (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0018 M N) 0))
              (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0019 a) 0)) <| TAlphaVar.here _ _ _) <|
        TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
    TAlphaClass.reflOfFvFresh _ _
      (by
        intro a b h hne
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
        repeat' ((rcases h with ⟨rfl, rfl⟩))
        aesop)

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
