/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NominalAlphaTransport
public import LeanPool.NFWeakPartition.WPPCompactSyntaxFVExplicitPart010
public import LeanPool.NFWeakPartition.FocusedFVPaths

/-! NF weak partition development: NominalAlphaRepairedBase001032Spfin. -/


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

/-! Shared variables, support facts, and alpha certificates for `nominalDfSpfin`. -/


namespace SpfinAlpha

/-- Bound variable `alphaDummy000` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def alphaDummy000 : Var :=
  (freshVar ((∅ : Finset Var)) 0)

/-- Bound variable `alphaDummy001` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def alphaDummy001 : Var :=
  (freshVar ((∅ : Finset Var)) 1)

/-- Bound variable `alphaDummy002` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def alphaDummy002 : Var :=
  (freshVar ((∅ : Finset Var)) 2)

/-- Bound variable `alphaDummy003` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def alphaDummy003 : Var :=
  (freshVar (((Class.cab alphaDummy000 (synWa (Wff.classMem (synCncfin (synCvv))
    (Class.cv alphaDummy000)) (synWral alphaDummy001 (Class.cv alphaDummy000)
    (Wff.all alphaDummy002 (Wff.imp (synWsfin (Class.cv alphaDummy002) (Class.cv alphaDummy001))
    (Wff.objMem alphaDummy002 alphaDummy000))))))).fv) 0)

/-- Bound variable `alphaDummy004` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def alphaDummy004 : Var :=
  (freshVar (((Class.cab alphaDummy000 (synWa (Wff.classMem (synCncfin (synCvv))
    (Class.cv alphaDummy000)) (synWral alphaDummy001 (Class.cv alphaDummy000)
    (Wff.all alphaDummy002 (Wff.imp (synWsfin (Class.cv alphaDummy002) (Class.cv alphaDummy001))
    (Wff.objMem alphaDummy002 alphaDummy000))))))).fv) 1)

/-- Bound variable `alphaDummy005` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def alphaDummy005 (x z a : Var) : Var :=
  (freshVar (((Class.cab a (synWa (Wff.classMem (synCncfin (synCvv)) (Class.cv a))
    (synWral x (Class.cv a) (Wff.all z (Wff.imp (synWsfin (Class.cv z) (Class.cv x))
    (Wff.objMem z a))))))).fv) 0)

/-- Bound variable `alphaDummy006` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def alphaDummy006 (x z a : Var) : Var :=
  (freshVar (((Class.cab a (synWa (Wff.classMem (synCncfin (synCvv)) (Class.cv a))
    (synWral x (Class.cv a) (Wff.all z (Wff.imp (synWsfin (Class.cv z) (Class.cv x))
    (Wff.objMem z a))))))).fv) 1)

/-- Bound variable `alphaDummy007` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def alphaDummy007 : Var :=
  (freshVar (((synCvv)).fv) 0)

/-- Bound variable `alphaDummy008` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def alphaDummy008 : Var :=
  (freshVar (({ alphaDummy007 } : Finset Var) ∪ ((synWa (Wff.classMem (Class.cv alphaDummy007)
    (synCnnc)) (Wff.classMem (synCvv) (Class.cv alphaDummy007)))).fv) 0)

/-- Bound variable `alphaDummy009` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def alphaDummy009 : Var :=
  (freshVar (((Class.cab alphaDummy008 (Wff.classEq (Class.cab alphaDummy007
    (synWa (Wff.classMem (Class.cv alphaDummy007) (synCnnc)) (Wff.classMem (synCvv)
    (Class.cv alphaDummy007)))) (synCsn (Class.cv alphaDummy008))))).fv) 0)

/-- Bound variable `alphaDummy010` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def alphaDummy010 : Var :=
  (freshVar (((Class.cab alphaDummy008 (Wff.classEq (Class.cab alphaDummy007
    (synWa (Wff.classMem (Class.cv alphaDummy007) (synCnnc)) (Wff.classMem (synCvv)
    (Class.cv alphaDummy007)))) (synCsn (Class.cv alphaDummy008))))).fv) 1)

/-- Bound variable `alphaDummy011` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def alphaDummy011 : Var :=
  (freshVar (((Class.cab alphaDummy000 (synWa (Wff.classMem (synC0c) (Class.cv alphaDummy000))
    (synWral alphaDummy001 (Class.cv alphaDummy000) (Wff.classMem (synCplc (Class.cv alphaDummy001)
    (synC1c)) (Class.cv alphaDummy000)))))).fv) 0)

/-- Bound variable `alphaDummy012` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def alphaDummy012 : Var :=
  (freshVar (((Class.cab alphaDummy000 (synWa (Wff.classMem (synC0c) (Class.cv alphaDummy000))
    (synWral alphaDummy001 (Class.cv alphaDummy000) (Wff.classMem (synCplc (Class.cv alphaDummy001)
    (synC1c)) (Class.cv alphaDummy000)))))).fv) 1)

/-- Bound variable `alphaDummy013` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def alphaDummy013 : Var :=
  (freshVar (((synC0)).fv) 0)

/-- Bound variable `alphaDummy014` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def alphaDummy014 : Var :=
  (freshVar (((synCnin (synCvv) (synCcompl (synCvv)))).fv ∪ ((synCnin (synCvv)
    (synCcompl (synCvv)))).fv) 0)

/-- Bound variable `alphaDummy015` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def alphaDummy015 : Var :=
  (freshVar (((synCvv)).fv ∪ ((synCcompl (synCvv))).fv) 0)

/-- Bound variable `alphaDummy016` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def alphaDummy016 : Var :=
  (freshVar (((synCvv)).fv ∪ ((synCvv)).fv) 0)

/-- Bound variable `alphaDummy017` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def alphaDummy017 : Var :=
  (freshVar (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) 0)

/-- Bound variable `alphaDummy018` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def alphaDummy018 : Var :=
  (freshVar (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) 1)

/-- Bound variable `alphaDummy019` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def alphaDummy019 : Var :=
  (freshVar (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) 2)

/-- Bound variable `alphaDummy020` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def alphaDummy020 : Var :=
  (freshVar (((Class.cv alphaDummy001)).fv) 0)

/-- Bound variable `alphaDummy021` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def alphaDummy021 : Var :=
  (freshVar (((synCnin (Class.cv alphaDummy018) (Class.cv alphaDummy019))).fv ∪
    ((synCnin (Class.cv alphaDummy018) (Class.cv alphaDummy019))).fv) 0)

/-- Bound variable `alphaDummy022` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def alphaDummy022 : Var :=
  (freshVar (((Class.cv alphaDummy018)).fv ∪ ((Class.cv alphaDummy019)).fv) 0)

/-- Bound variable `alphaDummy023` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def alphaDummy023 : Var :=
  (freshVar (((synCcompl (Class.cv alphaDummy018))).fv ∪ ((synCcompl (Class.cv alphaDummy019))).fv)
    0)

/-- Bound variable `alphaDummy024` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def alphaDummy024 : Var :=
  (freshVar (((Class.cv alphaDummy018)).fv ∪ ((Class.cv alphaDummy018)).fv) 0)

/-- Bound variable `alphaDummy025` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def alphaDummy025 : Var :=
  (freshVar (((Class.cv alphaDummy019)).fv ∪ ((Class.cv alphaDummy019)).fv) 0)

/-- Bound variable `alphaDummy026` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def alphaDummy026 : Var :=
  (freshVar (((Class.cv alphaDummy008)).fv) 0)

/-- Bound variable `alphaDummy027` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def alphaDummy027 : Var :=
  (freshVar (((Class.cv alphaDummy002)).fv ∪ ((Class.cv alphaDummy001)).fv) 0)

/-- Bound variable `alphaDummy028` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def alphaDummy028 (x z : Var) : Var :=
  (freshVar (((Class.cv z)).fv ∪ ((Class.cv x)).fv) 0)

/-- Bound variable `alphaDummy029` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def alphaDummy029 : Var :=
  (freshVar (((synCnin (synCpw (Class.cv alphaDummy027)) (synC1c))).fv ∪
    ((synCnin (synCpw (Class.cv alphaDummy027)) (synC1c))).fv) 0)

/-- Bound variable `alphaDummy030` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def alphaDummy030 (x z : Var) : Var :=
  (freshVar (((synCnin (synCpw (Class.cv (alphaDummy028 x z))) (synC1c))).fv ∪
    ((synCnin (synCpw (Class.cv (alphaDummy028 x z))) (synC1c))).fv) 0)

/-- Bound variable `alphaDummy031` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def alphaDummy031 : Var :=
  (freshVar (((synCpw (Class.cv alphaDummy027))).fv ∪ ((synC1c)).fv) 0)

/-- Bound variable `alphaDummy032` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def alphaDummy032 (x z : Var) : Var :=
  (freshVar (((synCpw (Class.cv (alphaDummy028 x z)))).fv ∪ ((synC1c)).fv) 0)

/-- Bound variable `alphaDummy033` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def alphaDummy033 : Var :=
  (freshVar (((Class.cv alphaDummy027)).fv) 0)

/-- Bound variable `alphaDummy034` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def alphaDummy034 (x z : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy028 x z))).fv) 0)

/-- Bound variable `alphaDummy035` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def alphaDummy035 : Var :=
  (freshVar (((synCnin (Class.cv alphaDummy033) (Class.cv alphaDummy027))).fv ∪
    ((synCnin (Class.cv alphaDummy033) (Class.cv alphaDummy027))).fv) 0)

/-- Bound variable `alphaDummy036` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def alphaDummy036 (x z : Var) : Var :=
  (freshVar (((synCnin (Class.cv (alphaDummy034 x z)) (Class.cv (alphaDummy028 x z)))).fv ∪
    ((synCnin (Class.cv (alphaDummy034 x z)) (Class.cv (alphaDummy028 x z)))).fv) 0)

/-- Bound variable `alphaDummy037` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def alphaDummy037 : Var :=
  (freshVar (((Class.cv alphaDummy033)).fv ∪ ((Class.cv alphaDummy027)).fv) 0)

/-- Bound variable `alphaDummy038` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def alphaDummy038 (x z : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy034 x z))).fv ∪ ((Class.cv (alphaDummy028 x z))).fv) 0)

theorem support_part_0000 : alphaDummy001 ∈ (((Class.cv alphaDummy001)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0000 : alphaDummy001 ∈ (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) := by
  exact (Finset.mem_union_left (((synC1c)).fv) support_part_0000)

theorem support_part_0001 : alphaDummy001 ∈ (((Class.cv alphaDummy001)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0001 : alphaDummy001 ∈ (((Class.cv alphaDummy001)).fv) := by
  exact support_part_0001

theorem support_part_0002 :
    alphaDummy018 ∈ (((synCnin (Class.cv alphaDummy018) (Class.cv alphaDummy019))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    true_or]

theorem support_mem_0002 :
    alphaDummy018 ∈ (((synCnin (Class.cv alphaDummy018) (Class.cv alphaDummy019))).fv ∪
      ((synCnin (Class.cv alphaDummy018) (Class.cv alphaDummy019))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv alphaDummy018) (Class.cv alphaDummy019))).fv)
      support_part_0002)

theorem support_part_0003 : alphaDummy018 ∈ (((Class.cv alphaDummy018)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0003 :
    alphaDummy018 ∈ (((Class.cv alphaDummy018)).fv ∪ ((Class.cv alphaDummy019)).fv) := by
  exact (Finset.mem_union_left (((Class.cv alphaDummy019)).fv) support_part_0003)

theorem support_part_0004 :
    alphaDummy019 ∈ (((synCnin (Class.cv alphaDummy018) (Class.cv alphaDummy019))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    or_true]

theorem support_mem_0004 :
    alphaDummy019 ∈ (((synCnin (Class.cv alphaDummy018) (Class.cv alphaDummy019))).fv ∪
      ((synCnin (Class.cv alphaDummy018) (Class.cv alphaDummy019))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv alphaDummy018) (Class.cv alphaDummy019))).fv)
      support_part_0004)

theorem support_part_0005 : alphaDummy019 ∈ (((Class.cv alphaDummy019)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0005 :
    alphaDummy019 ∈ (((Class.cv alphaDummy018)).fv ∪ ((Class.cv alphaDummy019)).fv) := by
  exact (Finset.mem_union_right (((Class.cv alphaDummy018)).fv) support_part_0005)

theorem support_part_0006 : alphaDummy018 ∈ (((synCcompl (Class.cv alphaDummy018))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0006 :
    alphaDummy018 ∈ (((synCcompl (Class.cv alphaDummy018))).fv ∪
      ((synCcompl (Class.cv alphaDummy019))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (Class.cv alphaDummy019))).fv) support_part_0006)

theorem support_part_0007 : alphaDummy018 ∈ (((Class.cv alphaDummy018)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0007 :
    alphaDummy018 ∈ (((Class.cv alphaDummy018)).fv ∪ ((Class.cv alphaDummy018)).fv) := by
  exact (Finset.mem_union_left (((Class.cv alphaDummy018)).fv) support_part_0007)

theorem support_part_0008 : alphaDummy019 ∈ (((synCcompl (Class.cv alphaDummy019))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0008 :
    alphaDummy019 ∈ (((synCcompl (Class.cv alphaDummy018))).fv ∪
      ((synCcompl (Class.cv alphaDummy019))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (Class.cv alphaDummy018))).fv) support_part_0008)

theorem support_part_0009 : alphaDummy019 ∈ (((Class.cv alphaDummy019)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0009 :
    alphaDummy019 ∈ (((Class.cv alphaDummy019)).fv ∪ ((Class.cv alphaDummy019)).fv) := by
  exact (Finset.mem_union_left (((Class.cv alphaDummy019)).fv) support_part_0009)

theorem support_part_0010 : alphaDummy008 ∈ (((Class.cv alphaDummy008)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0010 : alphaDummy008 ∈ (((Class.cv alphaDummy008)).fv) := by
  exact support_part_0010

theorem support_part_0011 :
    alphaDummy033 ∈ (((synCnin (Class.cv alphaDummy033) (Class.cv alphaDummy027))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    true_or]

theorem support_mem_0011 :
    alphaDummy033 ∈ (((synCnin (Class.cv alphaDummy033) (Class.cv alphaDummy027))).fv ∪
      ((synCnin (Class.cv alphaDummy033) (Class.cv alphaDummy027))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv alphaDummy033) (Class.cv alphaDummy027))).fv)
      support_part_0011)

theorem support_part_0012 (x z : Var) :
    (alphaDummy034 x z) ∈ (((synCnin (Class.cv (alphaDummy034 x z))
      (Class.cv (alphaDummy028 x z)))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    true_or]

theorem support_mem_0012 (x z : Var) :
    (alphaDummy034 x z) ∈ (((synCnin (Class.cv (alphaDummy034 x z))
      (Class.cv (alphaDummy028 x z)))).fv ∪ ((synCnin (Class.cv (alphaDummy034 x z))
      (Class.cv (alphaDummy028 x z)))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv (alphaDummy034 x z)) (Class.cv (alphaDummy028 x z)))).fv)
      (support_part_0012 x z))

theorem support_part_0013 : alphaDummy033 ∈ (((Class.cv alphaDummy033)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0013 :
    alphaDummy033 ∈ (((Class.cv alphaDummy033)).fv ∪ ((Class.cv alphaDummy027)).fv) := by
  exact (Finset.mem_union_left (((Class.cv alphaDummy027)).fv) support_part_0013)

theorem support_part_0014 (x z : Var) :
    (alphaDummy034 x z) ∈ (((Class.cv (alphaDummy034 x z))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0014 (x z : Var) :
    (alphaDummy034 x z) ∈ (((Class.cv (alphaDummy034 x z))).fv ∪
      ((Class.cv (alphaDummy028 x z))).fv) := by
  exact (Finset.mem_union_left (((Class.cv (alphaDummy028 x z))).fv) (support_part_0014 x z))

theorem support_part_0015 :
    alphaDummy027 ∈ (((synCnin (synCpw (Class.cv alphaDummy027)) (synC1c))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_c1c,
    fv_syn_cnin, fv_syn_cpw, eq_self, true_or]

theorem support_mem_0015 :
    alphaDummy027 ∈ (((synCnin (synCpw (Class.cv alphaDummy027)) (synC1c))).fv ∪
      ((synCnin (synCpw (Class.cv alphaDummy027)) (synC1c))).fv) := by
  exact
    (Finset.mem_union_left (((synCnin (synCpw (Class.cv alphaDummy027)) (synC1c))).fv)
      support_part_0015)

theorem support_part_0016 (x z : Var) :
    (alphaDummy028 x z) ∈ (((synCnin (synCpw (Class.cv (alphaDummy028 x z))) (synC1c))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_c1c,
    fv_syn_cnin, fv_syn_cpw, eq_self, true_or]

theorem support_mem_0016 (x z : Var) :
    (alphaDummy028 x z) ∈ (((synCnin (synCpw (Class.cv (alphaDummy028 x z))) (synC1c))).fv ∪
      ((synCnin (synCpw (Class.cv (alphaDummy028 x z))) (synC1c))).fv) := by
  exact
    (Finset.mem_union_left (((synCnin (synCpw (Class.cv (alphaDummy028 x z))) (synC1c))).fv)
      (support_part_0016 x z))

theorem support_part_0017 : alphaDummy027 ∈ (((synCpw (Class.cv alphaDummy027))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_cpw, eq_self]

theorem support_mem_0017 :
    alphaDummy027 ∈ (((synCpw (Class.cv alphaDummy027))).fv ∪ ((synC1c)).fv) := by
  exact (Finset.mem_union_left (((synC1c)).fv) support_part_0017)

theorem support_part_0018 (x z : Var) :
    (alphaDummy028 x z) ∈ (((synCpw (Class.cv (alphaDummy028 x z)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_cpw, eq_self]

theorem support_mem_0018 (x z : Var) :
    (alphaDummy028 x z) ∈ (((synCpw (Class.cv (alphaDummy028 x z)))).fv ∪ ((synC1c)).fv) := by
  exact (Finset.mem_union_left (((synC1c)).fv) (support_part_0018 x z))

theorem support_part_0019 : alphaDummy027 ∈ (((Class.cv alphaDummy027)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0019 : alphaDummy027 ∈ (((Class.cv alphaDummy027)).fv) := by
  exact support_part_0019

theorem support_part_0020 (x z : Var) :
    (alphaDummy028 x z) ∈ (((Class.cv (alphaDummy028 x z))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0020 (x z : Var) :
    (alphaDummy028 x z) ∈ (((Class.cv (alphaDummy028 x z))).fv) := by
  exact (support_part_0020 x z)

theorem support_part_0021 :
    alphaDummy027 ∈ (((synCnin (Class.cv alphaDummy033) (Class.cv alphaDummy027))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    or_true]

theorem support_mem_0021 :
    alphaDummy027 ∈ (((synCnin (Class.cv alphaDummy033) (Class.cv alphaDummy027))).fv ∪
      ((synCnin (Class.cv alphaDummy033) (Class.cv alphaDummy027))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv alphaDummy033) (Class.cv alphaDummy027))).fv)
      support_part_0021)

theorem support_part_0022 (x z : Var) :
    (alphaDummy028 x z) ∈ (((synCnin (Class.cv (alphaDummy034 x z))
      (Class.cv (alphaDummy028 x z)))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    or_true]

theorem support_mem_0022 (x z : Var) :
    (alphaDummy028 x z) ∈ (((synCnin (Class.cv (alphaDummy034 x z))
      (Class.cv (alphaDummy028 x z)))).fv ∪ ((synCnin (Class.cv (alphaDummy034 x z))
      (Class.cv (alphaDummy028 x z)))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv (alphaDummy034 x z)) (Class.cv (alphaDummy028 x z)))).fv)
      (support_part_0022 x z))

theorem support_part_0023 : alphaDummy027 ∈ (((Class.cv alphaDummy027)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0023 :
    alphaDummy027 ∈ (((Class.cv alphaDummy033)).fv ∪ ((Class.cv alphaDummy027)).fv) := by
  exact (Finset.mem_union_right (((Class.cv alphaDummy033)).fv) support_part_0023)

theorem support_part_0024 (x z : Var) :
    (alphaDummy028 x z) ∈ (((Class.cv (alphaDummy028 x z))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0024 (x z : Var) :
    (alphaDummy028 x z) ∈ (((Class.cv (alphaDummy034 x z))).fv ∪
      ((Class.cv (alphaDummy028 x z))).fv) := by
  exact (Finset.mem_union_right (((Class.cv (alphaDummy034 x z))).fv) (support_part_0024 x z))

theorem support_part_0025 : alphaDummy002 ∈ (((Class.cv alphaDummy002)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0025 :
    alphaDummy002 ∈ (((Class.cv alphaDummy002)).fv ∪ ((Class.cv alphaDummy001)).fv) := by
  exact (Finset.mem_union_left (((Class.cv alphaDummy001)).fv) support_part_0025)

theorem support_part_0026 (z : Var) : z ∈ (((Class.cv z)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0026 (x z : Var) : z ∈ (((Class.cv z)).fv ∪ ((Class.cv x)).fv) := by
  exact (Finset.mem_union_left (((Class.cv x)).fv) (support_part_0026 z))

theorem support_part_0027 : alphaDummy001 ∈ (((Class.cv alphaDummy001)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0027 :
    alphaDummy001 ∈ (((Class.cv alphaDummy002)).fv ∪ ((Class.cv alphaDummy001)).fv) := by
  exact (Finset.mem_union_right (((Class.cv alphaDummy002)).fv) support_part_0027)

theorem support_part_0028 (x : Var) : x ∈ (((Class.cv x)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0028 (x z : Var) : x ∈ (((Class.cv z)).fv ∪ ((Class.cv x)).fv) := by
  exact (Finset.mem_union_right (((Class.cv z)).fv) (support_part_0028 x))

/-- Alpha certificate `splitAlpha0000` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def splitAlpha0000 (x z a : Var) :
    TAlphaWff [(alphaDummy019, alphaDummy019), (alphaDummy018, alphaDummy018),
      (alphaDummy017, alphaDummy017), (alphaDummy001, alphaDummy001),
      (alphaDummy000, alphaDummy000), (alphaDummy012, alphaDummy012),
      (alphaDummy011, alphaDummy011), (alphaDummy007, alphaDummy007),
      (alphaDummy008, alphaDummy008), (alphaDummy010, alphaDummy010),
      (alphaDummy009, alphaDummy009), (alphaDummy000, a), (alphaDummy004, (alphaDummy006 x z a)),
      (alphaDummy003, (alphaDummy005 x z a))] (Wff.imp (Wff.classEq (synCin (Class.cv alphaDummy018)
      (Class.cv alphaDummy019)) (synC0)) (Wff.neg (Wff.classEq (Class.cv alphaDummy017)
      (synCun (Class.cv alphaDummy018) (Class.cv alphaDummy019)))))
      (Wff.imp (Wff.classEq (synCin (Class.cv alphaDummy018) (Class.cv alphaDummy019)) (synC0))
      (Wff.neg (Wff.classEq (Class.cv alphaDummy017) (synCun (Class.cv alphaDummy018)
      (Class.cv alphaDummy019))))) :=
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
                (freshVar_injective (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) (by decide)) <|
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
        (freshVar_injective (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0007 0))
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0007 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0006 0))
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0006 0)) <| TAlphaVar.there
        (freshVar_injective (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0009 0))
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0009 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0008 0))
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0008 0)) <| TAlphaVar.here _ _ _

/-- Alpha certificate `splitAlpha0001` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def splitAlpha0001 (x z a : Var) :
    TAlphaWff [(alphaDummy007, alphaDummy007), (alphaDummy008, alphaDummy008),
      (alphaDummy010, alphaDummy010), (alphaDummy009, alphaDummy009), (alphaDummy000, a),
      (alphaDummy004, (alphaDummy006 x z a)), (alphaDummy003, (alphaDummy005 x z a))]
      (Wff.imp (Wff.classMem (Class.cv alphaDummy007) (synCnnc)) (Wff.neg (Wff.classMem (synCvv)
      (Class.cv alphaDummy007)))) (Wff.imp (Wff.classMem (Class.cv alphaDummy007) (synCnnc))
      (Wff.neg (Wff.classMem (synCvv) (Class.cv alphaDummy007)))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.all <| TAlphaWff.imp
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.conj
            (TAlphaWff.classMem
                (TAlphaClass.cab <| TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.objEq (TAlphaVar.here _ _ _) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.objEq (TAlphaVar.here _ _ _) (TAlphaVar.here _ _ _)) <|
              TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaWff.all <| TAlphaWff.imp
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
                        (freshVar_injective ((∅ : Finset Var)) (by decide)) <|
                      TAlphaVar.here _ _ _) <| TAlphaClass.cab <|
                  TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0001 0))
                    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0001 0)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.neg (splitAlpha0000 x z a)) <| TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective ((∅ : Finset Var)) (by decide))
            (freshVar_injective ((∅ : Finset Var)) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaWff.objMem
        (TAlphaVar.there
            (freshVar_injective (((Class.cab alphaDummy000 (synWa (Wff.classMem (synC0c) (Class.cv
                alphaDummy000)) (synWral alphaDummy001 (Class.cv alphaDummy000) (Wff.classMem
                (synCplc (Class.cv alphaDummy001) (synC1c)) (Class.cv alphaDummy000)))))).fv) (by
                decide))
            (freshVar_injective (((Class.cab alphaDummy000 (synWa (Wff.classMem (synC0c) (Class.cv
                alphaDummy000)) (synWral alphaDummy001 (Class.cv alphaDummy000) (Wff.classMem
                (synCplc (Class.cv alphaDummy001) (synC1c)) (Class.cv alphaDummy000)))))).fv) (by
                decide)) <| TAlphaVar.here _ _ _) <| TAlphaVar.here _ _ _) <| TAlphaWff.neg <|
  TAlphaWff.classMem
    (TAlphaClass.cab (TAlphaWff.objEq (TAlphaVar.here _ _ _) (TAlphaVar.here _ _ _))) <|
  TAlphaClass.cv (TAlphaVar.here _ _ _)

/-- Alpha certificate `splitAlpha0002` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def splitAlpha0002 (x z a : Var) :
    TAlphaWff [(alphaDummy019, alphaDummy019), (alphaDummy018, alphaDummy018),
      (alphaDummy017, alphaDummy017), (alphaDummy001, alphaDummy001),
      (alphaDummy000, alphaDummy000), (alphaDummy012, alphaDummy012),
      (alphaDummy011, alphaDummy011), (alphaDummy002, z), (alphaDummy001, x), (alphaDummy000, a),
      (alphaDummy004, (alphaDummy006 x z a)), (alphaDummy003, (alphaDummy005 x z a))]
      (Wff.imp (Wff.classEq (synCin (Class.cv alphaDummy018) (Class.cv alphaDummy019)) (synC0))
      (Wff.neg (Wff.classEq (Class.cv alphaDummy017) (synCun (Class.cv alphaDummy018)
      (Class.cv alphaDummy019))))) (Wff.imp (Wff.classEq (synCin (Class.cv alphaDummy018)
      (Class.cv alphaDummy019)) (synC0)) (Wff.neg (Wff.classEq (Class.cv alphaDummy017)
      (synCun (Class.cv alphaDummy018) (Class.cv alphaDummy019))))) :=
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
                (freshVar_injective (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) (by decide)) <|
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
        (freshVar_injective (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0007 0))
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0007 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0006 0))
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0006 0)) <| TAlphaVar.there
        (freshVar_injective (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0009 0))
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0009 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0008 0))
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0008 0)) <| TAlphaVar.here _ _ _

/-- Alpha certificate `splitAlpha0003` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def splitAlpha0003 (x z a : Var) (dv_x_z : x ≠ z) :
    TAlphaWff [(alphaDummy002, z), (alphaDummy001, x), (alphaDummy000, a),
      (alphaDummy004, (alphaDummy006 x z a)), (alphaDummy003, (alphaDummy005 x z a))]
      (Wff.classMem (Class.cv alphaDummy001) (synCnnc)) (Wff.classMem (Class.cv x) (synCnnc)) :=
  TAlphaWff.classMem
    (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide)) dv_x_z <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.all <| TAlphaWff.imp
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
          TAlphaWff.neg (splitAlpha0002 x z a)) <| TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective ((∅ : Finset Var)) (by decide))
        (freshVar_injective ((∅ : Finset Var)) (by decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.objMem
    (TAlphaVar.there
        (freshVar_injective (((Class.cab alphaDummy000 (synWa (Wff.classMem (synC0c) (Class.cv
            alphaDummy000)) (synWral alphaDummy001 (Class.cv alphaDummy000) (Wff.classMem (synCplc
            (Class.cv alphaDummy001) (synC1c)) (Class.cv alphaDummy000)))))).fv) (by decide))
        (freshVar_injective (((Class.cab alphaDummy000 (synWa (Wff.classMem (synC0c) (Class.cv
            alphaDummy000)) (synWral alphaDummy001 (Class.cv alphaDummy000) (Wff.classMem (synCplc
            (Class.cv alphaDummy001) (synC1c)) (Class.cv alphaDummy000)))))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaVar.here _ _ _

/-- Alpha certificate `splitAlpha0004` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def splitAlpha0004 (x z a : Var) (dv_x_z : x ≠ z) :
    TAlphaWff [(alphaDummy002, z), (alphaDummy001, x), (alphaDummy000, a),
      (alphaDummy004, (alphaDummy006 x z a)), (alphaDummy003, (alphaDummy005 x z a))]
      (Wff.neg (Wff.imp (Wff.classMem (Class.cv alphaDummy002) (synCnnc))
      (Wff.neg (Wff.classMem (Class.cv alphaDummy001) (synCnnc)))))
      (Wff.neg (Wff.imp (Wff.classMem (Class.cv z) (synCnnc)) (Wff.neg (Wff.classMem (Class.cv x)
      (synCnnc))))) :=
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.all <| TAlphaWff.imp
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.conj
            (TAlphaWff.classMem
                (TAlphaClass.cab <| TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.objEq (TAlphaVar.here _ _ _) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.objEq (TAlphaVar.here _ _ _) (TAlphaVar.here _ _ _)) <|
              TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaWff.all <| TAlphaWff.imp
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
                        (freshVar_injective ((∅ : Finset Var)) (by decide)) <|
                      TAlphaVar.here _ _ _) <| TAlphaClass.cab <|
                  TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0001 0))
                    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0001 0)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.neg (splitAlpha0002 x z a)) <| TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective ((∅ : Finset Var)) (by decide))
            (freshVar_injective ((∅ : Finset Var)) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaWff.objMem
        (TAlphaVar.there
            (freshVar_injective (((Class.cab alphaDummy000 (synWa (Wff.classMem (synC0c) (Class.cv
                alphaDummy000)) (synWral alphaDummy001 (Class.cv alphaDummy000) (Wff.classMem
                (synCplc (Class.cv alphaDummy001) (synC1c)) (Class.cv alphaDummy000)))))).fv) (by
                decide))
            (freshVar_injective (((Class.cab alphaDummy000 (synWa (Wff.classMem (synC0c) (Class.cv
                alphaDummy000)) (synWral alphaDummy001 (Class.cv alphaDummy000) (Wff.classMem
                (synCplc (Class.cv alphaDummy001) (synC1c)) (Class.cv alphaDummy000)))))).fv) (by
                decide)) <| TAlphaVar.here _ _ _) <| TAlphaVar.here _ _ _)
    (splitAlpha0003 x z a dv_x_z)

/-- Alpha certificate `splitAlpha0005` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def splitAlpha0005 (x z a : Var) :
    TAlphaWff [(alphaDummy029, (alphaDummy030 x z)), (alphaDummy027, (alphaDummy028 x z)),
      (alphaDummy002, z), (alphaDummy001, x), (alphaDummy000, a),
      (alphaDummy004, (alphaDummy006 x z a)), (alphaDummy003, (alphaDummy005 x z a))]
      (Wff.imp (Wff.classMem (Class.cv alphaDummy029) (synCnin (synCpw (Class.cv alphaDummy027))
      (synC1c))) (Wff.neg (Wff.classMem (Class.cv alphaDummy029)
      (synCnin (synCpw (Class.cv alphaDummy027)) (synC1c)))))
      (Wff.imp (Wff.classMem (Class.cv (alphaDummy030 x z))
      (synCnin (synCpw (Class.cv (alphaDummy028 x z))) (synC1c)))
      (Wff.neg (Wff.classMem (Class.cv (alphaDummy030 x z))
      (synCnin (synCpw (Class.cv (alphaDummy028 x z))) (synC1c))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0013 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0014 x z) 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar support_mem_0011 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0012 x z) 0)) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0023 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0024 x z) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0021 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0022 x z) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0019 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0020 x z) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0017 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0018 x z) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0015 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0016 x z) 0)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide))
        (freshVar_injective ((∅ : Finset Var)) (by decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaClass.cab <| TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
  TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0001 0))
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0001 0)) <| TAlphaVar.here _ _ _

/-- Alpha certificate `splitAlpha0006` used by `nominalDfSpfin`. -/
@[expose]
noncomputable def splitAlpha0006 (x z a : Var) (dv_a_x : a ≠ x) (dv_a_z : a ≠ z) (dv_x_z : x ≠ z) :
    TAlphaWff [(alphaDummy000, a), (alphaDummy004, (alphaDummy006 x z a)),
      (alphaDummy003, (alphaDummy005 x z a))] (Wff.imp (Wff.classMem (synCncfin (synCvv))
      (Class.cv alphaDummy000)) (Wff.neg (synWral alphaDummy001 (Class.cv alphaDummy000)
      (Wff.all alphaDummy002 (Wff.imp (synWsfin (Class.cv alphaDummy002) (Class.cv alphaDummy001))
      (Wff.objMem alphaDummy002 alphaDummy000)))))) (Wff.imp (Wff.classMem (synCncfin (synCvv))
      (Class.cv a)) (Wff.neg (synWral x (Class.cv a) (Wff.all z (Wff.imp (synWsfin (Class.cv z)
      (Class.cv x)) (Wff.objMem z a)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem
        (TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.objMem
                (TAlphaVar.there
                    (freshVar_injective (((Class.cab alphaDummy008 (Wff.classEq (Class.cab
                        alphaDummy007 (synWa (Wff.classMem (Class.cv alphaDummy007) (synCnnc))
                        (Wff.classMem (synCvv) (Class.cv alphaDummy007)))) (synCsn (Class.cv
                        alphaDummy008))))).fv) (by decide))
                    (freshVar_injective (((Class.cab alphaDummy008 (Wff.classEq (Class.cab
                        alphaDummy007 (synWa (Wff.classMem (Class.cv alphaDummy007) (synCnnc))
                        (Wff.classMem (synCvv) (Class.cv alphaDummy007)))) (synCsn (Class.cv
                        alphaDummy008))))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.cab <|
          TAlphaWff.classEq (TAlphaClass.cab (TAlphaWff.neg (splitAlpha0001 x z a))) <|
          TAlphaClass.cab <| TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0010 0))
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0010 0)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaWff.neg <| TAlphaWff.all <| TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide)) dv_a_x <|
      TAlphaVar.here _ _ _) <| TAlphaWff.all <| TAlphaWff.imp
    (TAlphaWff.conj (splitAlpha0004 x z a dv_x_z) <| TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem
            (TAlphaClass.cab (TAlphaWff.neg (TAlphaWff.neg (splitAlpha0005 x z a)))) <|
          TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0025 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0026 x z) 0)) <| TAlphaVar.here _ _ _) <|
      TAlphaWff.classMem
        (TAlphaClass.cab <| TAlphaWff.classEq
            (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0013 0))
                    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0014 x z) 0)) <| TAlphaVar.there
                    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0011 0))
                    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0012 x z) 0)) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0023 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0024 x z) 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar support_mem_0021 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0022 x z) 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar support_mem_0019 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0020 x z) 0)) <|
              TAlphaVar.here _ _ _) <| TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0027 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0028 x z) 0)) <|
      TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide)) dv_x_z <|
      TAlphaVar.here _ _ _) <| TAlphaWff.objMem (TAlphaVar.here _ _ _) <|
  TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide)) dv_a_z <|
  TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide)) dv_a_x (TAlphaVar.here _ _ _)

end SpfinAlpha

open SpfinAlpha

/-- Checked nominal proof certificate identified upstream as `nominal_df_spfin`. -/
@[expose]
noncomputable def nominalDfSpfin (x : Var) (z : Var) (a : Var) (dv_a_x : a ≠ x)
    (dv_a_z : a ≠ z) (dv_x_z : x ≠ z) :
    Nominal.NPrf
      (.classEq (synCspfin) (synCint (.cab a
            (synWa (.classMem (synCncfin (synCvv)) (.cv a)) (synWral x (.cv a)
                (.all z (.imp (synWsfin (.cv z) (.cv x)) (.objMem z a)))))))) :=
  by
  exact Nominal.alphaClassEq <| TAlphaClass.cab <| TAlphaWff.all <| TAlphaWff.imp
      (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
        TAlphaWff.neg (splitAlpha0006 x z a dv_a_x dv_a_z dv_x_z)) <| TAlphaWff.objMem
      (TAlphaVar.there
          (freshVar_injective (((Class.cab alphaDummy000 (synWa (Wff.classMem (synCncfin (synCvv))
              (Class.cv alphaDummy000)) (synWral alphaDummy001 (Class.cv alphaDummy000) (Wff.all
              alphaDummy002 (Wff.imp (synWsfin (Class.cv alphaDummy002) (Class.cv alphaDummy001))
              (Wff.objMem alphaDummy002 alphaDummy000))))))).fv) (by decide))
          (freshVar_injective (((Class.cab a (synWa (Wff.classMem (synCncfin (synCvv)) (Class.cv a))
              (synWral x (Class.cv a) (Wff.all z (Wff.imp (synWsfin (Class.cv z) (Class.cv x))
              (Wff.objMem z a))))))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
    TAlphaVar.here _ _ _

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
