/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NominalAlphaTransport
public import LeanPool.NFWeakPartition.WPPCompactSyntaxFVExplicitPart010
public import LeanPool.NFWeakPartition.FocusedFVPaths

/-! NF weak partition development: NominalAlphaRepairedBase001033Phi. -/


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

/-! Shared variables, support facts, and alpha certificates for `nominalDfPhi`. -/


namespace PhiAlpha

/-- Bound variable `alphaDummy000` used by `nominalDfPhi`. -/
@[expose]
noncomputable def alphaDummy000 (A : Class) : Var :=
  (freshVar ((A).fv) 0)

/-- Bound variable `alphaDummy001` used by `nominalDfPhi`. -/
@[expose]
noncomputable def alphaDummy001 (A : Class) : Var :=
  (freshVar ((A).fv) 1)

/-- Bound variable `alphaDummy002` used by `nominalDfPhi`. -/
@[expose]
noncomputable def alphaDummy002 (A : Class) : Var :=
  (freshVar (((Wff.classMem (Class.cv (alphaDummy000 A)) (synCnnc))).fv ∪
    ((synCplc (Class.cv (alphaDummy000 A)) (synC1c))).fv ∪ ((Class.cv (alphaDummy000 A))).fv) 0)

/-- Bound variable `alphaDummy003` used by `nominalDfPhi`. -/
@[expose]
noncomputable def alphaDummy003 (x : Var) : Var :=
  (freshVar (((Wff.classMem (Class.cv x) (synCnnc))).fv ∪ ((synCplc (Class.cv x) (synC1c))).fv ∪
    ((Class.cv x)).fv) 0)

/-- Bound variable `alphaDummy004` used by `nominalDfPhi`. -/
@[expose]
noncomputable def alphaDummy004 (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy000 A))).fv ∪ ((synC1c)).fv) 0)

/-- Bound variable `alphaDummy005` used by `nominalDfPhi`. -/
@[expose]
noncomputable def alphaDummy005 (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy000 A))).fv ∪ ((synC1c)).fv) 1)

/-- Bound variable `alphaDummy006` used by `nominalDfPhi`. -/
@[expose]
noncomputable def alphaDummy006 (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy000 A))).fv ∪ ((synC1c)).fv) 2)

/-- Bound variable `alphaDummy007` used by `nominalDfPhi`. -/
@[expose]
noncomputable def alphaDummy007 (x : Var) : Var :=
  (freshVar (((Class.cv x)).fv ∪ ((synC1c)).fv) 0)

/-- Bound variable `alphaDummy008` used by `nominalDfPhi`. -/
@[expose]
noncomputable def alphaDummy008 (x : Var) : Var :=
  (freshVar (((Class.cv x)).fv ∪ ((synC1c)).fv) 1)

/-- Bound variable `alphaDummy009` used by `nominalDfPhi`. -/
@[expose]
noncomputable def alphaDummy009 (x : Var) : Var :=
  (freshVar (((Class.cv x)).fv ∪ ((synC1c)).fv) 2)

/-- Bound variable `alphaDummy010` used by `nominalDfPhi`. -/
@[expose]
noncomputable def alphaDummy010 : Var :=
  (freshVar ((∅ : Finset Var)) 0)

/-- Bound variable `alphaDummy011` used by `nominalDfPhi`. -/
@[expose]
noncomputable def alphaDummy011 : Var :=
  (freshVar ((∅ : Finset Var)) 1)

/-- Bound variable `alphaDummy012` used by `nominalDfPhi`. -/
@[expose]
noncomputable def alphaDummy012 : Var :=
  (freshVar (((Class.cv alphaDummy011)).fv) 0)

/-- Bound variable `alphaDummy013` used by `nominalDfPhi`. -/
@[expose]
noncomputable def alphaDummy013 (A : Class) : Var :=
  (freshVar (((synCnin (Class.cv (alphaDummy005 A)) (Class.cv (alphaDummy006 A)))).fv ∪
    ((synCnin (Class.cv (alphaDummy005 A)) (Class.cv (alphaDummy006 A)))).fv) 0)

/-- Bound variable `alphaDummy014` used by `nominalDfPhi`. -/
@[expose]
noncomputable def alphaDummy014 (x : Var) : Var :=
  (freshVar (((synCnin (Class.cv (alphaDummy008 x)) (Class.cv (alphaDummy009 x)))).fv ∪
    ((synCnin (Class.cv (alphaDummy008 x)) (Class.cv (alphaDummy009 x)))).fv) 0)

/-- Bound variable `alphaDummy015` used by `nominalDfPhi`. -/
@[expose]
noncomputable def alphaDummy015 (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy005 A))).fv ∪ ((Class.cv (alphaDummy006 A))).fv) 0)

/-- Bound variable `alphaDummy016` used by `nominalDfPhi`. -/
@[expose]
noncomputable def alphaDummy016 (x : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy008 x))).fv ∪ ((Class.cv (alphaDummy009 x))).fv) 0)

/-- Bound variable `alphaDummy017` used by `nominalDfPhi`. -/
@[expose]
noncomputable def alphaDummy017 : Var :=
  (freshVar (((synCnin (synCvv) (synCcompl (synCvv)))).fv ∪ ((synCnin (synCvv)
    (synCcompl (synCvv)))).fv) 0)

/-- Bound variable `alphaDummy018` used by `nominalDfPhi`. -/
@[expose]
noncomputable def alphaDummy018 : Var :=
  (freshVar (((synCvv)).fv ∪ ((synCcompl (synCvv))).fv) 0)

/-- Bound variable `alphaDummy019` used by `nominalDfPhi`. -/
@[expose]
noncomputable def alphaDummy019 : Var :=
  (freshVar (((synCvv)).fv ∪ ((synCvv)).fv) 0)

/-- Bound variable `alphaDummy020` used by `nominalDfPhi`. -/
@[expose]
noncomputable def alphaDummy020 (A : Class) : Var :=
  (freshVar (((synCcompl (Class.cv (alphaDummy005 A)))).fv ∪
    ((synCcompl (Class.cv (alphaDummy006 A)))).fv) 0)

/-- Bound variable `alphaDummy021` used by `nominalDfPhi`. -/
@[expose]
noncomputable def alphaDummy021 (x : Var) : Var :=
  (freshVar (((synCcompl (Class.cv (alphaDummy008 x)))).fv ∪
    ((synCcompl (Class.cv (alphaDummy009 x)))).fv) 0)

/-- Bound variable `alphaDummy022` used by `nominalDfPhi`. -/
@[expose]
noncomputable def alphaDummy022 (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy005 A))).fv ∪ ((Class.cv (alphaDummy005 A))).fv) 0)

/-- Bound variable `alphaDummy023` used by `nominalDfPhi`. -/
@[expose]
noncomputable def alphaDummy023 (x : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy008 x))).fv ∪ ((Class.cv (alphaDummy008 x))).fv) 0)

/-- Bound variable `alphaDummy024` used by `nominalDfPhi`. -/
@[expose]
noncomputable def alphaDummy024 (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy006 A))).fv ∪ ((Class.cv (alphaDummy006 A))).fv) 0)

/-- Bound variable `alphaDummy025` used by `nominalDfPhi`. -/
@[expose]
noncomputable def alphaDummy025 (x : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy009 x))).fv ∪ ((Class.cv (alphaDummy009 x))).fv) 0)

/-- Bound variable `alphaDummy026` used by `nominalDfPhi`. -/
@[expose]
noncomputable def alphaDummy026 : Var :=
  (freshVar (((Class.cab alphaDummy010 (synWa (Wff.classMem (synC0c) (Class.cv alphaDummy010))
    (synWral alphaDummy011 (Class.cv alphaDummy010) (Wff.classMem (synCplc (Class.cv alphaDummy011)
    (synC1c)) (Class.cv alphaDummy010)))))).fv) 0)

/-- Bound variable `alphaDummy027` used by `nominalDfPhi`. -/
@[expose]
noncomputable def alphaDummy027 : Var :=
  (freshVar (((Class.cab alphaDummy010 (synWa (Wff.classMem (synC0c) (Class.cv alphaDummy010))
    (synWral alphaDummy011 (Class.cv alphaDummy010) (Wff.classMem (synCplc (Class.cv alphaDummy011)
    (synC1c)) (Class.cv alphaDummy010)))))).fv) 1)

/-- Bound variable `alphaDummy028` used by `nominalDfPhi`. -/
@[expose]
noncomputable def alphaDummy028 : Var :=
  (freshVar (((synC0)).fv) 0)

/-- Bound variable `alphaDummy029` used by `nominalDfPhi`. -/
@[expose]
noncomputable def alphaDummy029 : Var :=
  (freshVar (((Class.cv alphaDummy011)).fv ∪ ((synC1c)).fv) 0)

/-- Bound variable `alphaDummy030` used by `nominalDfPhi`. -/
@[expose]
noncomputable def alphaDummy030 : Var :=
  (freshVar (((Class.cv alphaDummy011)).fv ∪ ((synC1c)).fv) 1)

/-- Bound variable `alphaDummy031` used by `nominalDfPhi`. -/
@[expose]
noncomputable def alphaDummy031 : Var :=
  (freshVar (((Class.cv alphaDummy011)).fv ∪ ((synC1c)).fv) 2)

/-- Bound variable `alphaDummy032` used by `nominalDfPhi`. -/
@[expose]
noncomputable def alphaDummy032 : Var :=
  (freshVar (((synCnin (Class.cv alphaDummy030) (Class.cv alphaDummy031))).fv ∪
    ((synCnin (Class.cv alphaDummy030) (Class.cv alphaDummy031))).fv) 0)

/-- Bound variable `alphaDummy033` used by `nominalDfPhi`. -/
@[expose]
noncomputable def alphaDummy033 : Var :=
  (freshVar (((Class.cv alphaDummy030)).fv ∪ ((Class.cv alphaDummy031)).fv) 0)

/-- Bound variable `alphaDummy034` used by `nominalDfPhi`. -/
@[expose]
noncomputable def alphaDummy034 : Var :=
  (freshVar (((synCcompl (Class.cv alphaDummy030))).fv ∪ ((synCcompl (Class.cv alphaDummy031))).fv)
    0)

/-- Bound variable `alphaDummy035` used by `nominalDfPhi`. -/
@[expose]
noncomputable def alphaDummy035 : Var :=
  (freshVar (((Class.cv alphaDummy030)).fv ∪ ((Class.cv alphaDummy030)).fv) 0)

/-- Bound variable `alphaDummy036` used by `nominalDfPhi`. -/
@[expose]
noncomputable def alphaDummy036 : Var :=
  (freshVar (((Class.cv alphaDummy031)).fv ∪ ((Class.cv alphaDummy031)).fv) 0)

theorem fresh_043 (A : Class) : (alphaDummy000 A) ∉ ((A).fv) := by
  exact freshVar_not_mem ((A).fv) 0

theorem fresh_044 (A : Class) : (alphaDummy001 A) ∉ ((A).fv) := by
  exact freshVar_not_mem ((A).fv) 1

theorem support_part_0000 (A : Class) : (alphaDummy000 A) ∈ (((Class.cv (alphaDummy000 A))).fv) :=
  by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0000 (A : Class) :
    (alphaDummy000 A) ∈ (((Wff.classMem (Class.cv (alphaDummy000 A)) (synCnnc))).fv ∪
      ((synCplc (Class.cv (alphaDummy000 A)) (synC1c))).fv ∪ ((Class.cv (alphaDummy000 A))).fv) :=
  by
  exact
    (Finset.mem_union_right (((Wff.classMem (Class.cv (alphaDummy000 A)) (synCnnc))).fv ∪
        ((synCplc (Class.cv (alphaDummy000 A)) (synC1c))).fv) (support_part_0000 A))

theorem support_part_0001 (x : Var) : x ∈ (((Class.cv x)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0001 (x : Var) :
    x ∈ (((Wff.classMem (Class.cv x) (synCnnc))).fv ∪ ((synCplc (Class.cv x) (synC1c))).fv ∪
      ((Class.cv x)).fv) := by
  exact
    (Finset.mem_union_right (((Wff.classMem (Class.cv x) (synCnnc))).fv ∪
        ((synCplc (Class.cv x) (synC1c))).fv) (support_part_0001 x))

theorem support_part_0002 (A : Class) : (alphaDummy000 A) ∈ (((Class.cv (alphaDummy000 A))).fv) :=
  by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0002 (A : Class) :
    (alphaDummy000 A) ∈ (((Class.cv (alphaDummy000 A))).fv ∪ ((synC1c)).fv) := by
  exact (Finset.mem_union_left (((synC1c)).fv) (support_part_0002 A))

theorem support_part_0003 (x : Var) : x ∈ (((Class.cv x)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0003 (x : Var) : x ∈ (((Class.cv x)).fv ∪ ((synC1c)).fv) := by
  exact (Finset.mem_union_left (((synC1c)).fv) (support_part_0003 x))

theorem support_part_0004 : alphaDummy011 ∈ (((Class.cv alphaDummy011)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0004 : alphaDummy011 ∈ (((Class.cv alphaDummy011)).fv) := by
  exact support_part_0004

theorem support_part_0005 (A : Class) :
    (alphaDummy005 A) ∈ (((synCnin (Class.cv (alphaDummy005 A)) (Class.cv (alphaDummy006 A)))).fv)
      := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    true_or]

theorem support_mem_0005 (A : Class) :
    (alphaDummy005 A) ∈ (((synCnin (Class.cv (alphaDummy005 A)) (Class.cv (alphaDummy006 A)))).fv ∪
      ((synCnin (Class.cv (alphaDummy005 A)) (Class.cv (alphaDummy006 A)))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv (alphaDummy005 A)) (Class.cv (alphaDummy006 A)))).fv)
      (support_part_0005 A))

theorem support_part_0006 (x : Var) :
    (alphaDummy008 x) ∈ (((synCnin (Class.cv (alphaDummy008 x)) (Class.cv (alphaDummy009 x)))).fv)
      := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    true_or]

theorem support_mem_0006 (x : Var) :
    (alphaDummy008 x) ∈ (((synCnin (Class.cv (alphaDummy008 x)) (Class.cv (alphaDummy009 x)))).fv ∪
      ((synCnin (Class.cv (alphaDummy008 x)) (Class.cv (alphaDummy009 x)))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv (alphaDummy008 x)) (Class.cv (alphaDummy009 x)))).fv)
      (support_part_0006 x))

theorem support_part_0007 (A : Class) : (alphaDummy005 A) ∈ (((Class.cv (alphaDummy005 A))).fv) :=
  by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0007 (A : Class) :
    (alphaDummy005 A) ∈ (((Class.cv (alphaDummy005 A))).fv ∪ ((Class.cv (alphaDummy006 A))).fv) :=
  by
  exact (Finset.mem_union_left (((Class.cv (alphaDummy006 A))).fv) (support_part_0007 A))

theorem support_part_0008 (x : Var) : (alphaDummy008 x) ∈ (((Class.cv (alphaDummy008 x))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0008 (x : Var) :
    (alphaDummy008 x) ∈ (((Class.cv (alphaDummy008 x))).fv ∪ ((Class.cv (alphaDummy009 x))).fv) :=
  by
  exact (Finset.mem_union_left (((Class.cv (alphaDummy009 x))).fv) (support_part_0008 x))

theorem support_part_0009 (A : Class) :
    (alphaDummy006 A) ∈ (((synCnin (Class.cv (alphaDummy005 A)) (Class.cv (alphaDummy006 A)))).fv)
      := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    or_true]

theorem support_mem_0009 (A : Class) :
    (alphaDummy006 A) ∈ (((synCnin (Class.cv (alphaDummy005 A)) (Class.cv (alphaDummy006 A)))).fv ∪
      ((synCnin (Class.cv (alphaDummy005 A)) (Class.cv (alphaDummy006 A)))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv (alphaDummy005 A)) (Class.cv (alphaDummy006 A)))).fv)
      (support_part_0009 A))

theorem support_part_0010 (x : Var) :
    (alphaDummy009 x) ∈ (((synCnin (Class.cv (alphaDummy008 x)) (Class.cv (alphaDummy009 x)))).fv)
      := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    or_true]

theorem support_mem_0010 (x : Var) :
    (alphaDummy009 x) ∈ (((synCnin (Class.cv (alphaDummy008 x)) (Class.cv (alphaDummy009 x)))).fv ∪
      ((synCnin (Class.cv (alphaDummy008 x)) (Class.cv (alphaDummy009 x)))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv (alphaDummy008 x)) (Class.cv (alphaDummy009 x)))).fv)
      (support_part_0010 x))

theorem support_part_0011 (A : Class) : (alphaDummy006 A) ∈ (((Class.cv (alphaDummy006 A))).fv) :=
  by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0011 (A : Class) :
    (alphaDummy006 A) ∈ (((Class.cv (alphaDummy005 A))).fv ∪ ((Class.cv (alphaDummy006 A))).fv) :=
  by
  exact (Finset.mem_union_right (((Class.cv (alphaDummy005 A))).fv) (support_part_0011 A))

theorem support_part_0012 (x : Var) : (alphaDummy009 x) ∈ (((Class.cv (alphaDummy009 x))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0012 (x : Var) :
    (alphaDummy009 x) ∈ (((Class.cv (alphaDummy008 x))).fv ∪ ((Class.cv (alphaDummy009 x))).fv) :=
  by
  exact (Finset.mem_union_right (((Class.cv (alphaDummy008 x))).fv) (support_part_0012 x))

theorem support_part_0013 (A : Class) :
    (alphaDummy005 A) ∈ (((synCcompl (Class.cv (alphaDummy005 A)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0013 (A : Class) :
    (alphaDummy005 A) ∈ (((synCcompl (Class.cv (alphaDummy005 A)))).fv ∪
      ((synCcompl (Class.cv (alphaDummy006 A)))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (Class.cv (alphaDummy006 A)))).fv) (support_part_0013 A))

theorem support_part_0014 (x : Var) :
    (alphaDummy008 x) ∈ (((synCcompl (Class.cv (alphaDummy008 x)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0014 (x : Var) :
    (alphaDummy008 x) ∈ (((synCcompl (Class.cv (alphaDummy008 x)))).fv ∪
      ((synCcompl (Class.cv (alphaDummy009 x)))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (Class.cv (alphaDummy009 x)))).fv) (support_part_0014 x))

theorem support_part_0015 (A : Class) : (alphaDummy005 A) ∈ (((Class.cv (alphaDummy005 A))).fv) :=
  by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0015 (A : Class) :
    (alphaDummy005 A) ∈ (((Class.cv (alphaDummy005 A))).fv ∪ ((Class.cv (alphaDummy005 A))).fv) :=
  by
  exact (Finset.mem_union_left (((Class.cv (alphaDummy005 A))).fv) (support_part_0015 A))

theorem support_part_0016 (x : Var) : (alphaDummy008 x) ∈ (((Class.cv (alphaDummy008 x))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0016 (x : Var) :
    (alphaDummy008 x) ∈ (((Class.cv (alphaDummy008 x))).fv ∪ ((Class.cv (alphaDummy008 x))).fv) :=
  by
  exact (Finset.mem_union_left (((Class.cv (alphaDummy008 x))).fv) (support_part_0016 x))

theorem support_part_0017 (A : Class) :
    (alphaDummy006 A) ∈ (((synCcompl (Class.cv (alphaDummy006 A)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0017 (A : Class) :
    (alphaDummy006 A) ∈ (((synCcompl (Class.cv (alphaDummy005 A)))).fv ∪
      ((synCcompl (Class.cv (alphaDummy006 A)))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (Class.cv (alphaDummy005 A)))).fv) (support_part_0017 A))

theorem support_part_0018 (x : Var) :
    (alphaDummy009 x) ∈ (((synCcompl (Class.cv (alphaDummy009 x)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0018 (x : Var) :
    (alphaDummy009 x) ∈ (((synCcompl (Class.cv (alphaDummy008 x)))).fv ∪
      ((synCcompl (Class.cv (alphaDummy009 x)))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (Class.cv (alphaDummy008 x)))).fv) (support_part_0018 x))

theorem support_part_0019 (A : Class) : (alphaDummy006 A) ∈ (((Class.cv (alphaDummy006 A))).fv) :=
  by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0019 (A : Class) :
    (alphaDummy006 A) ∈ (((Class.cv (alphaDummy006 A))).fv ∪ ((Class.cv (alphaDummy006 A))).fv) :=
  by
  exact (Finset.mem_union_left (((Class.cv (alphaDummy006 A))).fv) (support_part_0019 A))

theorem support_part_0020 (x : Var) : (alphaDummy009 x) ∈ (((Class.cv (alphaDummy009 x))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0020 (x : Var) :
    (alphaDummy009 x) ∈ (((Class.cv (alphaDummy009 x))).fv ∪ ((Class.cv (alphaDummy009 x))).fv) :=
  by
  exact (Finset.mem_union_left (((Class.cv (alphaDummy009 x))).fv) (support_part_0020 x))

theorem support_part_0021 : alphaDummy011 ∈ (((Class.cv alphaDummy011)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0021 : alphaDummy011 ∈ (((Class.cv alphaDummy011)).fv ∪ ((synC1c)).fv) := by
  exact (Finset.mem_union_left (((synC1c)).fv) support_part_0021)

theorem support_part_0022 :
    alphaDummy030 ∈ (((synCnin (Class.cv alphaDummy030) (Class.cv alphaDummy031))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    true_or]

theorem support_mem_0022 :
    alphaDummy030 ∈ (((synCnin (Class.cv alphaDummy030) (Class.cv alphaDummy031))).fv ∪
      ((synCnin (Class.cv alphaDummy030) (Class.cv alphaDummy031))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv alphaDummy030) (Class.cv alphaDummy031))).fv)
      support_part_0022)

theorem support_part_0023 : alphaDummy030 ∈ (((Class.cv alphaDummy030)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0023 :
    alphaDummy030 ∈ (((Class.cv alphaDummy030)).fv ∪ ((Class.cv alphaDummy031)).fv) := by
  exact (Finset.mem_union_left (((Class.cv alphaDummy031)).fv) support_part_0023)

theorem support_part_0024 :
    alphaDummy031 ∈ (((synCnin (Class.cv alphaDummy030) (Class.cv alphaDummy031))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    or_true]

theorem support_mem_0024 :
    alphaDummy031 ∈ (((synCnin (Class.cv alphaDummy030) (Class.cv alphaDummy031))).fv ∪
      ((synCnin (Class.cv alphaDummy030) (Class.cv alphaDummy031))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv alphaDummy030) (Class.cv alphaDummy031))).fv)
      support_part_0024)

theorem support_part_0025 : alphaDummy031 ∈ (((Class.cv alphaDummy031)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0025 :
    alphaDummy031 ∈ (((Class.cv alphaDummy030)).fv ∪ ((Class.cv alphaDummy031)).fv) := by
  exact (Finset.mem_union_right (((Class.cv alphaDummy030)).fv) support_part_0025)

theorem support_part_0026 : alphaDummy030 ∈ (((synCcompl (Class.cv alphaDummy030))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0026 :
    alphaDummy030 ∈ (((synCcompl (Class.cv alphaDummy030))).fv ∪
      ((synCcompl (Class.cv alphaDummy031))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (Class.cv alphaDummy031))).fv) support_part_0026)

theorem support_part_0027 : alphaDummy030 ∈ (((Class.cv alphaDummy030)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0027 :
    alphaDummy030 ∈ (((Class.cv alphaDummy030)).fv ∪ ((Class.cv alphaDummy030)).fv) := by
  exact (Finset.mem_union_left (((Class.cv alphaDummy030)).fv) support_part_0027)

theorem support_part_0028 : alphaDummy031 ∈ (((synCcompl (Class.cv alphaDummy031))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0028 :
    alphaDummy031 ∈ (((synCcompl (Class.cv alphaDummy030))).fv ∪
      ((synCcompl (Class.cv alphaDummy031))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (Class.cv alphaDummy030))).fv) support_part_0028)

theorem support_part_0029 : alphaDummy031 ∈ (((Class.cv alphaDummy031)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0029 :
    alphaDummy031 ∈ (((Class.cv alphaDummy031)).fv ∪ ((Class.cv alphaDummy031)).fv) := by
  exact (Finset.mem_union_left (((Class.cv alphaDummy031)).fv) support_part_0029)

/-- Alpha certificate `splitAlpha0000` used by `nominalDfPhi`. -/
@[expose]
noncomputable def splitAlpha0000 (x y : Var) (A : Class) :
    TAlphaWff [((alphaDummy006 A), (alphaDummy009 x)), ((alphaDummy005 A), (alphaDummy008 x)),
      ((alphaDummy004 A), (alphaDummy007 x)), ((alphaDummy002 A), (alphaDummy003 x)),
      ((alphaDummy000 A), x), ((alphaDummy001 A), y)]
      (Wff.imp (Wff.classEq (synCin (Class.cv (alphaDummy005 A)) (Class.cv (alphaDummy006 A)))
      (synC0)) (Wff.neg (Wff.classEq (Class.cv (alphaDummy004 A))
      (synCun (Class.cv (alphaDummy005 A)) (Class.cv (alphaDummy006 A))))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (alphaDummy008 x)) (Class.cv (alphaDummy009 x)))
      (synC0)) (Wff.neg (Wff.classEq (Class.cv (alphaDummy007 x))
      (synCun (Class.cv (alphaDummy008 x)) (Class.cv (alphaDummy009 x)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0007 A) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0008 x) 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0005 A) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0006 x) 0)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (alphaDummy000 A))).fv ∪ ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv x)).fv ∪ ((synC1c)).fv) (by decide)) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0011 A) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0012 x) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0009 A) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0010 x) 0)) <| TAlphaVar.here _ _ _) <|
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
        (freshVar_injective (((Class.cv (alphaDummy000 A))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv x)).fv ∪ ((synC1c)).fv) (by decide)) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy000 A))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv x)).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0015 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0016 x) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0014 x) 0)) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy000 A))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv x)).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0019 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0020 x) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0017 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0018 x) 0)) <| TAlphaVar.here _ _ _

/-- Alpha certificate `splitAlpha0001` used by `nominalDfPhi`. -/
@[expose]
noncomputable def splitAlpha0001 (x y : Var) (A : Class) :
    TAlphaWff [(alphaDummy031, alphaDummy031), (alphaDummy030, alphaDummy030),
      (alphaDummy029, alphaDummy029), (alphaDummy011, alphaDummy011),
      (alphaDummy010, alphaDummy010), (alphaDummy027, alphaDummy027),
      (alphaDummy026, alphaDummy026), ((alphaDummy002 A), (alphaDummy003 x)), ((alphaDummy000 A),
      x), ((alphaDummy001 A), y)] (Wff.imp (Wff.classEq (synCin (Class.cv alphaDummy030)
      (Class.cv alphaDummy031)) (synC0)) (Wff.neg (Wff.classEq (Class.cv alphaDummy029)
      (synCun (Class.cv alphaDummy030) (Class.cv alphaDummy031)))))
      (Wff.imp (Wff.classEq (synCin (Class.cv alphaDummy030) (Class.cv alphaDummy031)) (synC0))
      (Wff.neg (Wff.classEq (Class.cv alphaDummy029) (synCun (Class.cv alphaDummy030)
      (Class.cv alphaDummy031))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0023 0))
                (Nat.ne_of_lt (mem_lt_freshVar support_mem_0023 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar support_mem_0022 0))
                (Nat.ne_of_lt (mem_lt_freshVar support_mem_0022 0)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv alphaDummy011)).fv ∪ ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv alphaDummy011)).fv ∪ ((synC1c)).fv) (by decide)) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0025 0))
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0025 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0024 0))
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0024 0)) <| TAlphaVar.here _ _ _) <|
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
        (freshVar_injective (((Class.cv alphaDummy011)).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv alphaDummy011)).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv alphaDummy011)).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv alphaDummy011)).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0027 0))
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0027 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0026 0))
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0026 0)) <| TAlphaVar.there
        (freshVar_injective (((Class.cv alphaDummy011)).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv alphaDummy011)).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0029 0))
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0029 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0028 0))
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0028 0)) <| TAlphaVar.here _ _ _

/-- Alpha certificate `splitAlpha0002` used by `nominalDfPhi`. -/
@[expose]
noncomputable def splitAlpha0002 (x y : Var) (A : Class) :
    TAlphaWff [((alphaDummy002 A), (alphaDummy003 x)), ((alphaDummy000 A), x), ((alphaDummy001 A),
      y)] (Wff.classMem (Class.cv (alphaDummy000 A)) (synCnnc)) (Wff.classMem (Class.cv x)
      (synCnnc)) :=
  TAlphaWff.classMem
    (TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0000 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0001 x) 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaClass.cab <| TAlphaWff.all <| TAlphaWff.imp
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
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0021 1))
                (Nat.ne_of_lt (mem_lt_freshVar support_mem_0021 1)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar support_mem_0021 0))
                (Nat.ne_of_lt (mem_lt_freshVar support_mem_0021 0)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective ((∅ : Finset Var)) (by decide))
                    (freshVar_injective ((∅ : Finset Var)) (by decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaClass.cab <| TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0004 0))
                (Nat.ne_of_lt (mem_lt_freshVar support_mem_0004 0)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.neg (splitAlpha0001 x y A)) <| TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective ((∅ : Finset Var)) (by decide))
        (freshVar_injective ((∅ : Finset Var)) (by decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.objMem
    (TAlphaVar.there
        (freshVar_injective (((Class.cab alphaDummy010 (synWa (Wff.classMem (synC0c) (Class.cv
            alphaDummy010)) (synWral alphaDummy011 (Class.cv alphaDummy010) (Wff.classMem (synCplc
            (Class.cv alphaDummy011) (synC1c)) (Class.cv alphaDummy010)))))).fv) (by decide))
        (freshVar_injective (((Class.cab alphaDummy010 (synWa (Wff.classMem (synC0c) (Class.cv
            alphaDummy010)) (synWral alphaDummy011 (Class.cv alphaDummy010) (Wff.classMem (synCplc
            (Class.cv alphaDummy011) (synC1c)) (Class.cv alphaDummy010)))))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaVar.here _ _ _

end PhiAlpha

open PhiAlpha

/-- Checked nominal proof certificate identified upstream as `nominal_df_phi`. -/
@[expose]
noncomputable def nominalDfPhi (x : Var) (y : Var) (A : Class) (dv_A_x : x ∉ A.fv)
    (dv_A_y : y ∉ A.fv) (dv_x_y : x ≠ y) :
    Nominal.NPrf
      (.classEq (synCphi A) (.cab y (synWrex x A (.classEq (.cv y)
              (synCif (.classMem (.cv x) (synCnnc)) (synCplc (.cv x) (synC1c))
                (.cv x)))))) :=
  by
  have fresh_043 := fresh_043 A
  have fresh_044 := fresh_044 A
  exact Nominal.alphaClassEq <| TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
      (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
        TAlphaClass.reflOfFvFresh _ _
          (by
            intro a b h hne
            simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
            repeat' ((rcases h with ⟨rfl, rfl⟩))
            all_goals aesop)) <| TAlphaWff.classEq
      (TAlphaClass.cv <|
        TAlphaVar.there (freshVar_injective ((A).fv) (by decide)) (Ne.symm dv_x_y) <|
        TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
      (TAlphaWff.neg <|
        TAlphaWff.conj
          (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
            TAlphaWff.ex <| TAlphaWff.conj
              (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0002 A) 1))
                  (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0003 x) 1)) <| TAlphaVar.there
                  (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0002 A) 0))
                  (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0003 x) 0)) <| TAlphaVar.there
                  (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0000 A) 0))
                  (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0001 x) 0)) <|
                TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
              (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                TAlphaWff.ex <| TAlphaWff.classEq
                  (TAlphaClass.cv <| TAlphaVar.there
                      (freshVar_injective ((∅ : Finset Var)) (by decide))
                      (freshVar_injective ((∅ : Finset Var)) (by decide)) <|
                    TAlphaVar.here _ _ _) <| TAlphaClass.cab <|
                TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0004 0))
                  (Nat.ne_of_lt (mem_lt_freshVar support_mem_0004 0)) <| TAlphaVar.here _ _ _) <|
            TAlphaWff.neg (splitAlpha0000 x y A))
          (splitAlpha0002 x y A)) <| TAlphaWff.conj
      (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
        TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0000 A) 0))
          (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0001 x) 0)) <| TAlphaVar.here _ _ _) <|
    TAlphaWff.neg (splitAlpha0002 x y A)

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
