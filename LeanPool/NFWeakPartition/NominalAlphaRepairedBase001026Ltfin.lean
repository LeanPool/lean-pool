/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NominalAlphaTransport
public import LeanPool.NFWeakPartition.WPPCompactSyntaxFVExplicitPart010
public import LeanPool.NFWeakPartition.FocusedFVPaths

/-! NF weak partition development: NominalAlphaRepairedBase001026Ltfin. -/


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

/-! Shared variables, support facts, and alpha certificates for `nominalDfLtfin`. -/


namespace LtfinAlpha

/-- Bound variable `alphaDummy000` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy000 : Var :=
  (freshVar ((∅ : Finset Var)) 0)

/-- Bound variable `alphaDummy001` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy001 : Var :=
  (freshVar ((∅ : Finset Var)) 1)

/-- Bound variable `alphaDummy002` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy002 : Var :=
  (freshVar ((∅ : Finset Var)) 2)

/-- Bound variable `alphaDummy003` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy003 : Var :=
  (freshVar ((∅ : Finset Var)) 3)

/-- Bound variable `alphaDummy004` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy004 : Var :=
  (freshVar (((synCcompl (synCsn (synCsn (Class.cv alphaDummy000))))).fv ∪
    ((synCcompl (synCsn (synCpr (Class.cv alphaDummy000) (Class.cv alphaDummy001))))).fv) 0)

/-- Bound variable `alphaDummy005` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy005 (m n : Var) : Var :=
  (freshVar (((synCcompl (synCsn (synCsn (Class.cv m))))).fv ∪
    ((synCcompl (synCsn (synCpr (Class.cv m) (Class.cv n))))).fv) 0)

/-- Bound variable `alphaDummy006` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy006 : Var :=
  (freshVar (((synCsn (synCsn (Class.cv alphaDummy000)))).fv ∪
    ((synCsn (synCsn (Class.cv alphaDummy000)))).fv) 0)

/-- Bound variable `alphaDummy007` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy007 (m : Var) : Var :=
  (freshVar (((synCsn (synCsn (Class.cv m)))).fv ∪ ((synCsn (synCsn (Class.cv m)))).fv) 0)

/-- Bound variable `alphaDummy008` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy008 : Var :=
  (freshVar (((synCsn (Class.cv alphaDummy000))).fv) 0)

/-- Bound variable `alphaDummy009` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy009 (m : Var) : Var :=
  (freshVar (((synCsn (Class.cv m))).fv) 0)

/-- Bound variable `alphaDummy010` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy010 : Var :=
  (freshVar (((Class.cv alphaDummy000)).fv) 0)

/-- Bound variable `alphaDummy011` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy011 (m : Var) : Var :=
  (freshVar (((Class.cv m)).fv) 0)

/-- Bound variable `alphaDummy012` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy012 : Var :=
  (freshVar (((synCsn (synCpr (Class.cv alphaDummy000) (Class.cv alphaDummy001)))).fv ∪
    ((synCsn (synCpr (Class.cv alphaDummy000) (Class.cv alphaDummy001)))).fv) 0)

/-- Bound variable `alphaDummy013` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy013 (m n : Var) : Var :=
  (freshVar (((synCsn (synCpr (Class.cv m) (Class.cv n)))).fv ∪ ((synCsn (synCpr (Class.cv m)
    (Class.cv n)))).fv) 0)

/-- Bound variable `alphaDummy014` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy014 : Var :=
  (freshVar (((synCpr (Class.cv alphaDummy000) (Class.cv alphaDummy001))).fv) 0)

/-- Bound variable `alphaDummy015` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy015 (m n : Var) : Var :=
  (freshVar (((synCpr (Class.cv m) (Class.cv n))).fv) 0)

/-- Bound variable `alphaDummy016` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy016 : Var :=
  (freshVar (((synCcompl (synCsn (Class.cv alphaDummy000)))).fv ∪
    ((synCcompl (synCsn (Class.cv alphaDummy001)))).fv) 0)

/-- Bound variable `alphaDummy017` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy017 (m n : Var) : Var :=
  (freshVar (((synCcompl (synCsn (Class.cv m)))).fv ∪ ((synCcompl (synCsn (Class.cv n)))).fv) 0)

/-- Bound variable `alphaDummy018` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy018 : Var :=
  (freshVar (((synCsn (Class.cv alphaDummy000))).fv ∪ ((synCsn (Class.cv alphaDummy000))).fv) 0)

/-- Bound variable `alphaDummy019` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy019 (m : Var) : Var :=
  (freshVar (((synCsn (Class.cv m))).fv ∪ ((synCsn (Class.cv m))).fv) 0)

/-- Bound variable `alphaDummy020` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy020 : Var :=
  (freshVar (((synCsn (Class.cv alphaDummy001))).fv ∪ ((synCsn (Class.cv alphaDummy001))).fv) 0)

/-- Bound variable `alphaDummy021` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy021 (n : Var) : Var :=
  (freshVar (((synCsn (Class.cv n))).fv ∪ ((synCsn (Class.cv n))).fv) 0)

/-- Bound variable `alphaDummy022` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy022 : Var :=
  (freshVar (((Class.cv alphaDummy001)).fv) 0)

/-- Bound variable `alphaDummy023` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy023 (n : Var) : Var :=
  (freshVar (((Class.cv n)).fv) 0)

/-- Bound variable `alphaDummy024` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy024 : Var :=
  (freshVar (((synCnin (synCvv) (synCcompl (synCvv)))).fv ∪ ((synCnin (synCvv)
    (synCcompl (synCvv)))).fv) 0)

/-- Bound variable `alphaDummy025` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy025 : Var :=
  (freshVar (((synCvv)).fv ∪ ((synCcompl (synCvv))).fv) 0)

/-- Bound variable `alphaDummy026` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy026 : Var :=
  (freshVar (((synCvv)).fv ∪ ((synCvv)).fv) 0)

/-- Bound variable `alphaDummy027` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy027 : Var :=
  (freshVar (((Class.cab alphaDummy000 (synWa (Wff.classMem (synC0c) (Class.cv alphaDummy000))
    (synWral alphaDummy001 (Class.cv alphaDummy000) (Wff.classMem (synCplc (Class.cv alphaDummy001)
    (synC1c)) (Class.cv alphaDummy000)))))).fv) 0)

/-- Bound variable `alphaDummy028` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy028 : Var :=
  (freshVar (((Class.cab alphaDummy000 (synWa (Wff.classMem (synC0c) (Class.cv alphaDummy000))
    (synWral alphaDummy001 (Class.cv alphaDummy000) (Wff.classMem (synCplc (Class.cv alphaDummy001)
    (synC1c)) (Class.cv alphaDummy000)))))).fv) 1)

/-- Bound variable `alphaDummy029` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy029 : Var :=
  (freshVar (((synC0)).fv) 0)

/-- Bound variable `alphaDummy030` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy030 : Var :=
  (freshVar (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) 0)

/-- Bound variable `alphaDummy031` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy031 : Var :=
  (freshVar (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) 1)

/-- Bound variable `alphaDummy032` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy032 : Var :=
  (freshVar (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) 2)

/-- Bound variable `alphaDummy033` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy033 : Var :=
  (freshVar (((synCnin (Class.cv alphaDummy031) (Class.cv alphaDummy032))).fv ∪
    ((synCnin (Class.cv alphaDummy031) (Class.cv alphaDummy032))).fv) 0)

/-- Bound variable `alphaDummy034` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy034 : Var :=
  (freshVar (((Class.cv alphaDummy031)).fv ∪ ((Class.cv alphaDummy032)).fv) 0)

/-- Bound variable `alphaDummy035` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy035 : Var :=
  (freshVar (((synCcompl (Class.cv alphaDummy031))).fv ∪ ((synCcompl (Class.cv alphaDummy032))).fv)
    0)

/-- Bound variable `alphaDummy036` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy036 : Var :=
  (freshVar (((Class.cv alphaDummy031)).fv ∪ ((Class.cv alphaDummy031)).fv) 0)

/-- Bound variable `alphaDummy037` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy037 : Var :=
  (freshVar (((Class.cv alphaDummy032)).fv ∪ ((Class.cv alphaDummy032)).fv) 0)

/-- Bound variable `alphaDummy038` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy038 : Var :=
  (freshVar (((synCplc (Class.cv alphaDummy000) (Class.cv alphaDummy002))).fv ∪ ((synC1c)).fv) 0)

/-- Bound variable `alphaDummy039` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy039 : Var :=
  (freshVar (((synCplc (Class.cv alphaDummy000) (Class.cv alphaDummy002))).fv ∪ ((synC1c)).fv) 1)

/-- Bound variable `alphaDummy040` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy040 : Var :=
  (freshVar (((synCplc (Class.cv alphaDummy000) (Class.cv alphaDummy002))).fv ∪ ((synC1c)).fv) 2)

/-- Bound variable `alphaDummy041` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy041 (m p : Var) : Var :=
  (freshVar (((synCplc (Class.cv m) (Class.cv p))).fv ∪ ((synC1c)).fv) 0)

/-- Bound variable `alphaDummy042` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy042 (m p : Var) : Var :=
  (freshVar (((synCplc (Class.cv m) (Class.cv p))).fv ∪ ((synC1c)).fv) 1)

/-- Bound variable `alphaDummy043` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy043 (m p : Var) : Var :=
  (freshVar (((synCplc (Class.cv m) (Class.cv p))).fv ∪ ((synC1c)).fv) 2)

/-- Bound variable `alphaDummy044` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy044 : Var :=
  (freshVar (((Class.cv alphaDummy000)).fv ∪ ((Class.cv alphaDummy002)).fv) 0)

/-- Bound variable `alphaDummy045` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy045 : Var :=
  (freshVar (((Class.cv alphaDummy000)).fv ∪ ((Class.cv alphaDummy002)).fv) 1)

/-- Bound variable `alphaDummy046` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy046 : Var :=
  (freshVar (((Class.cv alphaDummy000)).fv ∪ ((Class.cv alphaDummy002)).fv) 2)

/-- Bound variable `alphaDummy047` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy047 (m p : Var) : Var :=
  (freshVar (((Class.cv m)).fv ∪ ((Class.cv p)).fv) 0)

/-- Bound variable `alphaDummy048` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy048 (m p : Var) : Var :=
  (freshVar (((Class.cv m)).fv ∪ ((Class.cv p)).fv) 1)

/-- Bound variable `alphaDummy049` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy049 (m p : Var) : Var :=
  (freshVar (((Class.cv m)).fv ∪ ((Class.cv p)).fv) 2)

/-- Bound variable `alphaDummy050` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy050 : Var :=
  (freshVar (((synCnin (Class.cv alphaDummy045) (Class.cv alphaDummy046))).fv ∪
    ((synCnin (Class.cv alphaDummy045) (Class.cv alphaDummy046))).fv) 0)

/-- Bound variable `alphaDummy051` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy051 (m p : Var) : Var :=
  (freshVar (((synCnin (Class.cv (alphaDummy048 m p)) (Class.cv (alphaDummy049 m p)))).fv ∪
    ((synCnin (Class.cv (alphaDummy048 m p)) (Class.cv (alphaDummy049 m p)))).fv) 0)

/-- Bound variable `alphaDummy052` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy052 : Var :=
  (freshVar (((Class.cv alphaDummy045)).fv ∪ ((Class.cv alphaDummy046)).fv) 0)

/-- Bound variable `alphaDummy053` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy053 (m p : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy048 m p))).fv ∪ ((Class.cv (alphaDummy049 m p))).fv) 0)

/-- Bound variable `alphaDummy054` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy054 : Var :=
  (freshVar (((synCcompl (Class.cv alphaDummy045))).fv ∪ ((synCcompl (Class.cv alphaDummy046))).fv)
    0)

/-- Bound variable `alphaDummy055` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy055 (m p : Var) : Var :=
  (freshVar (((synCcompl (Class.cv (alphaDummy048 m p)))).fv ∪
    ((synCcompl (Class.cv (alphaDummy049 m p)))).fv) 0)

/-- Bound variable `alphaDummy056` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy056 : Var :=
  (freshVar (((Class.cv alphaDummy045)).fv ∪ ((Class.cv alphaDummy045)).fv) 0)

/-- Bound variable `alphaDummy057` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy057 (m p : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy048 m p))).fv ∪ ((Class.cv (alphaDummy048 m p))).fv) 0)

/-- Bound variable `alphaDummy058` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy058 : Var :=
  (freshVar (((Class.cv alphaDummy046)).fv ∪ ((Class.cv alphaDummy046)).fv) 0)

/-- Bound variable `alphaDummy059` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy059 (m p : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy049 m p))).fv ∪ ((Class.cv (alphaDummy049 m p))).fv) 0)

/-- Bound variable `alphaDummy060` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy060 : Var :=
  (freshVar (((synCnin (Class.cv alphaDummy039) (Class.cv alphaDummy040))).fv ∪
    ((synCnin (Class.cv alphaDummy039) (Class.cv alphaDummy040))).fv) 0)

/-- Bound variable `alphaDummy061` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy061 (m p : Var) : Var :=
  (freshVar (((synCnin (Class.cv (alphaDummy042 m p)) (Class.cv (alphaDummy043 m p)))).fv ∪
    ((synCnin (Class.cv (alphaDummy042 m p)) (Class.cv (alphaDummy043 m p)))).fv) 0)

/-- Bound variable `alphaDummy062` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy062 : Var :=
  (freshVar (((Class.cv alphaDummy039)).fv ∪ ((Class.cv alphaDummy040)).fv) 0)

/-- Bound variable `alphaDummy063` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy063 (m p : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy042 m p))).fv ∪ ((Class.cv (alphaDummy043 m p))).fv) 0)

/-- Bound variable `alphaDummy064` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy064 : Var :=
  (freshVar (((synCcompl (Class.cv alphaDummy039))).fv ∪ ((synCcompl (Class.cv alphaDummy040))).fv)
    0)

/-- Bound variable `alphaDummy065` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy065 (m p : Var) : Var :=
  (freshVar (((synCcompl (Class.cv (alphaDummy042 m p)))).fv ∪
    ((synCcompl (Class.cv (alphaDummy043 m p)))).fv) 0)

/-- Bound variable `alpha_dummy_066` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy066 : Var :=
  (freshVar (((Class.cv alphaDummy039)).fv ∪ ((Class.cv alphaDummy039)).fv) 0)

/-- Bound variable `alpha_dummy_067` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy067 (m p : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy042 m p))).fv ∪ ((Class.cv (alphaDummy042 m p))).fv) 0)

/-- Bound variable `alpha_dummy_068` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy068 : Var :=
  (freshVar (((Class.cv alphaDummy040)).fv ∪ ((Class.cv alphaDummy040)).fv) 0)

/-- Bound variable `alpha_dummy_069` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def alphaDummy069 (m p : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy043 m p))).fv ∪ ((Class.cv (alphaDummy043 m p))).fv) 0)

theorem support_part_0000 :
    alphaDummy000 ∈ (((synCcompl (synCsn (synCsn (Class.cv alphaDummy000))))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0000 :
    alphaDummy000 ∈ (((synCcompl (synCsn (synCsn (Class.cv alphaDummy000))))).fv ∪
      ((synCcompl (synCsn (synCpr (Class.cv alphaDummy000) (Class.cv alphaDummy001))))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (synCsn
            (synCpr (Class.cv alphaDummy000) (Class.cv alphaDummy001))))).fv)
      support_part_0000)

theorem support_part_0001 (m : Var) : m ∈ (((synCcompl (synCsn (synCsn (Class.cv m))))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0001 (m n : Var) :
    m ∈ (((synCcompl (synCsn (synCsn (Class.cv m))))).fv ∪ ((synCcompl (synCsn (synCpr (Class.cv m)
      (Class.cv n))))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (synCsn (synCpr (Class.cv m) (Class.cv n))))).fv)
      (support_part_0001 m))

theorem support_part_0002 : alphaDummy000 ∈ (((synCsn (synCsn (Class.cv alphaDummy000)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0002 :
    alphaDummy000 ∈ (((synCsn (synCsn (Class.cv alphaDummy000)))).fv ∪
      ((synCsn (synCsn (Class.cv alphaDummy000)))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (synCsn (Class.cv alphaDummy000)))).fv)
      support_part_0002)

theorem support_part_0003 (m : Var) : m ∈ (((synCsn (synCsn (Class.cv m)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0003 (m : Var) :
    m ∈ (((synCsn (synCsn (Class.cv m)))).fv ∪ ((synCsn (synCsn (Class.cv m)))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (synCsn (Class.cv m)))).fv) (support_part_0003 m))

theorem support_part_0004 : alphaDummy000 ∈ (((synCsn (Class.cv alphaDummy000))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0004 : alphaDummy000 ∈ (((synCsn (Class.cv alphaDummy000))).fv) := by
  exact support_part_0004

theorem support_part_0005 (m : Var) : m ∈ (((synCsn (Class.cv m))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0005 (m : Var) : m ∈ (((synCsn (Class.cv m))).fv) := by
  exact (support_part_0005 m)

theorem support_part_0006 : alphaDummy000 ∈ (((Class.cv alphaDummy000)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0006 : alphaDummy000 ∈ (((Class.cv alphaDummy000)).fv) := by
  exact support_part_0006

theorem support_part_0007 (m : Var) : m ∈ (((Class.cv m)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0007 (m : Var) : m ∈ (((Class.cv m)).fv) := by
  exact (support_part_0007 m)

theorem support_part_0008 :
    alphaDummy000 ∈ (((synCsn (synCpr (Class.cv alphaDummy000) (Class.cv alphaDummy001)))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr,
    fv_syn_csn, eq_self, true_or]

theorem support_mem_0008 :
    alphaDummy000 ∈ (((synCsn (synCpr (Class.cv alphaDummy000) (Class.cv alphaDummy001)))).fv ∪
      ((synCsn (synCpr (Class.cv alphaDummy000) (Class.cv alphaDummy001)))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCsn (synCpr (Class.cv alphaDummy000) (Class.cv alphaDummy001)))).fv)
      support_part_0008)

theorem support_part_0009 (m n : Var) : m ∈ (((synCsn (synCpr (Class.cv m) (Class.cv n)))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr,
    fv_syn_csn, eq_self, true_or]

theorem support_mem_0009 (m n : Var) :
    m ∈ (((synCsn (synCpr (Class.cv m) (Class.cv n)))).fv ∪ ((synCsn (synCpr (Class.cv m)
      (Class.cv n)))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (synCpr (Class.cv m) (Class.cv n)))).fv)
      (support_part_0009 m n))

theorem support_part_0010 :
    alphaDummy000 ∈ (((synCpr (Class.cv alphaDummy000) (Class.cv alphaDummy001))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr, eq_self,
    true_or]

theorem support_mem_0010 :
    alphaDummy000 ∈ (((synCpr (Class.cv alphaDummy000) (Class.cv alphaDummy001))).fv) := by
  exact support_part_0010

theorem support_part_0011 (m n : Var) : m ∈ (((synCpr (Class.cv m) (Class.cv n))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr, eq_self,
    true_or]

theorem support_mem_0011 (m n : Var) : m ∈ (((synCpr (Class.cv m) (Class.cv n))).fv) := by
  exact (support_part_0011 m n)

theorem support_part_0012 : alphaDummy000 ∈ (((synCcompl (synCsn (Class.cv alphaDummy000)))).fv) :=
  by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0012 :
    alphaDummy000 ∈ (((synCcompl (synCsn (Class.cv alphaDummy000)))).fv ∪
      ((synCcompl (synCsn (Class.cv alphaDummy001)))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (synCsn (Class.cv alphaDummy001)))).fv)
      support_part_0012)

theorem support_part_0013 (m : Var) : m ∈ (((synCcompl (synCsn (Class.cv m)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0013 (m n : Var) :
    m ∈ (((synCcompl (synCsn (Class.cv m)))).fv ∪ ((synCcompl (synCsn (Class.cv n)))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (synCsn (Class.cv n)))).fv) (support_part_0013 m))

theorem support_part_0014 : alphaDummy000 ∈ (((synCsn (Class.cv alphaDummy000))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0014 :
    alphaDummy000 ∈ (((synCsn (Class.cv alphaDummy000))).fv ∪
      ((synCsn (Class.cv alphaDummy000))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (Class.cv alphaDummy000))).fv) support_part_0014)

theorem support_part_0015 (m : Var) : m ∈ (((synCsn (Class.cv m))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0015 (m : Var) :
    m ∈ (((synCsn (Class.cv m))).fv ∪ ((synCsn (Class.cv m))).fv) := by
  exact (Finset.mem_union_left (((synCsn (Class.cv m))).fv) (support_part_0015 m))

theorem support_part_0016 :
    alphaDummy001 ∈ (((synCcompl (synCsn (synCpr (Class.cv alphaDummy000)
      (Class.cv alphaDummy001))))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_ccompl,
    fv_syn_cpr, fv_syn_csn, eq_self, or_true]

theorem support_mem_0016 :
    alphaDummy001 ∈ (((synCcompl (synCsn (synCsn (Class.cv alphaDummy000))))).fv ∪
      ((synCcompl (synCsn (synCpr (Class.cv alphaDummy000) (Class.cv alphaDummy001))))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (synCsn (synCsn (Class.cv alphaDummy000))))).fv)
      support_part_0016)

theorem support_part_0017 (m n : Var) :
    n ∈ (((synCcompl (synCsn (synCpr (Class.cv m) (Class.cv n))))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_ccompl,
    fv_syn_cpr, fv_syn_csn, eq_self, or_true]

theorem support_mem_0017 (m n : Var) :
    n ∈ (((synCcompl (synCsn (synCsn (Class.cv m))))).fv ∪ ((synCcompl (synCsn (synCpr (Class.cv m)
      (Class.cv n))))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (synCsn (synCsn (Class.cv m))))).fv)
      (support_part_0017 m n))

theorem support_part_0018 :
    alphaDummy001 ∈ (((synCsn (synCpr (Class.cv alphaDummy000) (Class.cv alphaDummy001)))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr,
    fv_syn_csn, eq_self, or_true]

theorem support_mem_0018 :
    alphaDummy001 ∈ (((synCsn (synCpr (Class.cv alphaDummy000) (Class.cv alphaDummy001)))).fv ∪
      ((synCsn (synCpr (Class.cv alphaDummy000) (Class.cv alphaDummy001)))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCsn (synCpr (Class.cv alphaDummy000) (Class.cv alphaDummy001)))).fv)
      support_part_0018)

theorem support_part_0019 (m n : Var) : n ∈ (((synCsn (synCpr (Class.cv m) (Class.cv n)))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr,
    fv_syn_csn, eq_self, or_true]

theorem support_mem_0019 (m n : Var) :
    n ∈ (((synCsn (synCpr (Class.cv m) (Class.cv n)))).fv ∪ ((synCsn (synCpr (Class.cv m)
      (Class.cv n)))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (synCpr (Class.cv m) (Class.cv n)))).fv)
      (support_part_0019 m n))

theorem support_part_0020 :
    alphaDummy001 ∈ (((synCpr (Class.cv alphaDummy000) (Class.cv alphaDummy001))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr, eq_self,
    or_true]

theorem support_mem_0020 :
    alphaDummy001 ∈ (((synCpr (Class.cv alphaDummy000) (Class.cv alphaDummy001))).fv) := by
  exact support_part_0020

theorem support_part_0021 (m n : Var) : n ∈ (((synCpr (Class.cv m) (Class.cv n))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr, eq_self,
    or_true]

theorem support_mem_0021 (m n : Var) : n ∈ (((synCpr (Class.cv m) (Class.cv n))).fv) := by
  exact (support_part_0021 m n)

theorem support_part_0022 : alphaDummy001 ∈ (((synCcompl (synCsn (Class.cv alphaDummy001)))).fv) :=
  by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0022 :
    alphaDummy001 ∈ (((synCcompl (synCsn (Class.cv alphaDummy000)))).fv ∪
      ((synCcompl (synCsn (Class.cv alphaDummy001)))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (synCsn (Class.cv alphaDummy000)))).fv)
      support_part_0022)

theorem support_part_0023 (n : Var) : n ∈ (((synCcompl (synCsn (Class.cv n)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0023 (m n : Var) :
    n ∈ (((synCcompl (synCsn (Class.cv m)))).fv ∪ ((synCcompl (synCsn (Class.cv n)))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (synCsn (Class.cv m)))).fv) (support_part_0023 n))

theorem support_part_0024 : alphaDummy001 ∈ (((synCsn (Class.cv alphaDummy001))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0024 :
    alphaDummy001 ∈ (((synCsn (Class.cv alphaDummy001))).fv ∪
      ((synCsn (Class.cv alphaDummy001))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (Class.cv alphaDummy001))).fv) support_part_0024)

theorem support_part_0025 (n : Var) : n ∈ (((synCsn (Class.cv n))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0025 (n : Var) :
    n ∈ (((synCsn (Class.cv n))).fv ∪ ((synCsn (Class.cv n))).fv) := by
  exact (Finset.mem_union_left (((synCsn (Class.cv n))).fv) (support_part_0025 n))

theorem support_part_0026 : alphaDummy001 ∈ (((Class.cv alphaDummy001)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0026 : alphaDummy001 ∈ (((Class.cv alphaDummy001)).fv) := by
  exact support_part_0026

theorem support_part_0027 (n : Var) : n ∈ (((Class.cv n)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0027 (n : Var) : n ∈ (((Class.cv n)).fv) := by
  exact (support_part_0027 n)

theorem support_part_0028 : alphaDummy001 ∈ (((Class.cv alphaDummy001)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0028 : alphaDummy001 ∈ (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) := by
  exact (Finset.mem_union_left (((synC1c)).fv) support_part_0028)

theorem support_part_0029 :
    alphaDummy031 ∈ (((synCnin (Class.cv alphaDummy031) (Class.cv alphaDummy032))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    true_or]

theorem support_mem_0029 :
    alphaDummy031 ∈ (((synCnin (Class.cv alphaDummy031) (Class.cv alphaDummy032))).fv ∪
      ((synCnin (Class.cv alphaDummy031) (Class.cv alphaDummy032))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv alphaDummy031) (Class.cv alphaDummy032))).fv)
      support_part_0029)

theorem support_part_0030 : alphaDummy031 ∈ (((Class.cv alphaDummy031)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0030 :
    alphaDummy031 ∈ (((Class.cv alphaDummy031)).fv ∪ ((Class.cv alphaDummy032)).fv) := by
  exact (Finset.mem_union_left (((Class.cv alphaDummy032)).fv) support_part_0030)

theorem support_part_0031 :
    alphaDummy032 ∈ (((synCnin (Class.cv alphaDummy031) (Class.cv alphaDummy032))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    or_true]

theorem support_mem_0031 :
    alphaDummy032 ∈ (((synCnin (Class.cv alphaDummy031) (Class.cv alphaDummy032))).fv ∪
      ((synCnin (Class.cv alphaDummy031) (Class.cv alphaDummy032))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv alphaDummy031) (Class.cv alphaDummy032))).fv)
      support_part_0031)

theorem support_part_0032 : alphaDummy032 ∈ (((Class.cv alphaDummy032)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0032 :
    alphaDummy032 ∈ (((Class.cv alphaDummy031)).fv ∪ ((Class.cv alphaDummy032)).fv) := by
  exact (Finset.mem_union_right (((Class.cv alphaDummy031)).fv) support_part_0032)

theorem support_part_0033 : alphaDummy031 ∈ (((synCcompl (Class.cv alphaDummy031))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0033 :
    alphaDummy031 ∈ (((synCcompl (Class.cv alphaDummy031))).fv ∪
      ((synCcompl (Class.cv alphaDummy032))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (Class.cv alphaDummy032))).fv) support_part_0033)

theorem support_part_0034 : alphaDummy031 ∈ (((Class.cv alphaDummy031)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0034 :
    alphaDummy031 ∈ (((Class.cv alphaDummy031)).fv ∪ ((Class.cv alphaDummy031)).fv) := by
  exact (Finset.mem_union_left (((Class.cv alphaDummy031)).fv) support_part_0034)

theorem support_part_0035 : alphaDummy032 ∈ (((synCcompl (Class.cv alphaDummy032))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0035 :
    alphaDummy032 ∈ (((synCcompl (Class.cv alphaDummy031))).fv ∪
      ((synCcompl (Class.cv alphaDummy032))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (Class.cv alphaDummy031))).fv) support_part_0035)

theorem support_part_0036 : alphaDummy032 ∈ (((Class.cv alphaDummy032)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0036 :
    alphaDummy032 ∈ (((Class.cv alphaDummy032)).fv ∪ ((Class.cv alphaDummy032)).fv) := by
  exact (Finset.mem_union_left (((Class.cv alphaDummy032)).fv) support_part_0036)

theorem support_part_0037 :
    alphaDummy000 ∈ (((synCplc (Class.cv alphaDummy000) (Class.cv alphaDummy002))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cplc, eq_self,
    true_or]

theorem support_mem_0037 :
    alphaDummy000 ∈ (((synCplc (Class.cv alphaDummy000) (Class.cv alphaDummy002))).fv ∪
      ((synC1c)).fv) := by
  exact (Finset.mem_union_left (((synC1c)).fv) support_part_0037)

theorem support_part_0038 (m p : Var) : m ∈ (((synCplc (Class.cv m) (Class.cv p))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cplc, eq_self,
    true_or]

theorem support_mem_0038 (m p : Var) :
    m ∈ (((synCplc (Class.cv m) (Class.cv p))).fv ∪ ((synC1c)).fv) := by
  exact (Finset.mem_union_left (((synC1c)).fv) (support_part_0038 m p))

theorem support_part_0039 : alphaDummy000 ∈ (((Class.cv alphaDummy000)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0039 :
    alphaDummy000 ∈ (((Class.cv alphaDummy000)).fv ∪ ((Class.cv alphaDummy002)).fv) := by
  exact (Finset.mem_union_left (((Class.cv alphaDummy002)).fv) support_part_0039)

theorem support_part_0040 (m : Var) : m ∈ (((Class.cv m)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0040 (m p : Var) : m ∈ (((Class.cv m)).fv ∪ ((Class.cv p)).fv) := by
  exact (Finset.mem_union_left (((Class.cv p)).fv) (support_part_0040 m))

theorem support_part_0041 :
    alphaDummy002 ∈ (((synCplc (Class.cv alphaDummy000) (Class.cv alphaDummy002))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cplc, eq_self,
    or_true]

theorem support_mem_0041 :
    alphaDummy002 ∈ (((synCplc (Class.cv alphaDummy000) (Class.cv alphaDummy002))).fv ∪
      ((synC1c)).fv) := by
  exact (Finset.mem_union_left (((synC1c)).fv) support_part_0041)

theorem support_part_0042 (m p : Var) : p ∈ (((synCplc (Class.cv m) (Class.cv p))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cplc, eq_self,
    or_true]

theorem support_mem_0042 (m p : Var) :
    p ∈ (((synCplc (Class.cv m) (Class.cv p))).fv ∪ ((synC1c)).fv) := by
  exact (Finset.mem_union_left (((synC1c)).fv) (support_part_0042 m p))

theorem support_part_0043 : alphaDummy002 ∈ (((Class.cv alphaDummy002)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0043 :
    alphaDummy002 ∈ (((Class.cv alphaDummy000)).fv ∪ ((Class.cv alphaDummy002)).fv) := by
  exact (Finset.mem_union_right (((Class.cv alphaDummy000)).fv) support_part_0043)

theorem support_part_0044 (p : Var) : p ∈ (((Class.cv p)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0044 (m p : Var) : p ∈ (((Class.cv m)).fv ∪ ((Class.cv p)).fv) := by
  exact (Finset.mem_union_right (((Class.cv m)).fv) (support_part_0044 p))

theorem support_part_0045 :
    alphaDummy045 ∈ (((synCnin (Class.cv alphaDummy045) (Class.cv alphaDummy046))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    true_or]

theorem support_mem_0045 :
    alphaDummy045 ∈ (((synCnin (Class.cv alphaDummy045) (Class.cv alphaDummy046))).fv ∪
      ((synCnin (Class.cv alphaDummy045) (Class.cv alphaDummy046))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv alphaDummy045) (Class.cv alphaDummy046))).fv)
      support_part_0045)

theorem support_part_0046 (m p : Var) :
    (alphaDummy048 m p) ∈ (((synCnin (Class.cv (alphaDummy048 m p))
      (Class.cv (alphaDummy049 m p)))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    true_or]

theorem support_mem_0046 (m p : Var) :
    (alphaDummy048 m p) ∈ (((synCnin (Class.cv (alphaDummy048 m p))
      (Class.cv (alphaDummy049 m p)))).fv ∪ ((synCnin (Class.cv (alphaDummy048 m p))
      (Class.cv (alphaDummy049 m p)))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv (alphaDummy048 m p)) (Class.cv (alphaDummy049 m p)))).fv)
      (support_part_0046 m p))

theorem support_part_0047 : alphaDummy045 ∈ (((Class.cv alphaDummy045)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0047 :
    alphaDummy045 ∈ (((Class.cv alphaDummy045)).fv ∪ ((Class.cv alphaDummy046)).fv) := by
  exact (Finset.mem_union_left (((Class.cv alphaDummy046)).fv) support_part_0047)

theorem support_part_0048 (m p : Var) :
    (alphaDummy048 m p) ∈ (((Class.cv (alphaDummy048 m p))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0048 (m p : Var) :
    (alphaDummy048 m p) ∈ (((Class.cv (alphaDummy048 m p))).fv ∪
      ((Class.cv (alphaDummy049 m p))).fv) := by
  exact (Finset.mem_union_left (((Class.cv (alphaDummy049 m p))).fv) (support_part_0048 m p))

theorem support_part_0049 :
    alphaDummy046 ∈ (((synCnin (Class.cv alphaDummy045) (Class.cv alphaDummy046))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    or_true]

theorem support_mem_0049 :
    alphaDummy046 ∈ (((synCnin (Class.cv alphaDummy045) (Class.cv alphaDummy046))).fv ∪
      ((synCnin (Class.cv alphaDummy045) (Class.cv alphaDummy046))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv alphaDummy045) (Class.cv alphaDummy046))).fv)
      support_part_0049)

theorem support_part_0050 (m p : Var) :
    (alphaDummy049 m p) ∈ (((synCnin (Class.cv (alphaDummy048 m p))
      (Class.cv (alphaDummy049 m p)))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    or_true]

theorem support_mem_0050 (m p : Var) :
    (alphaDummy049 m p) ∈ (((synCnin (Class.cv (alphaDummy048 m p))
      (Class.cv (alphaDummy049 m p)))).fv ∪ ((synCnin (Class.cv (alphaDummy048 m p))
      (Class.cv (alphaDummy049 m p)))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv (alphaDummy048 m p)) (Class.cv (alphaDummy049 m p)))).fv)
      (support_part_0050 m p))

theorem support_part_0051 : alphaDummy046 ∈ (((Class.cv alphaDummy046)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0051 :
    alphaDummy046 ∈ (((Class.cv alphaDummy045)).fv ∪ ((Class.cv alphaDummy046)).fv) := by
  exact (Finset.mem_union_right (((Class.cv alphaDummy045)).fv) support_part_0051)

theorem support_part_0052 (m p : Var) :
    (alphaDummy049 m p) ∈ (((Class.cv (alphaDummy049 m p))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0052 (m p : Var) :
    (alphaDummy049 m p) ∈ (((Class.cv (alphaDummy048 m p))).fv ∪
      ((Class.cv (alphaDummy049 m p))).fv) := by
  exact (Finset.mem_union_right (((Class.cv (alphaDummy048 m p))).fv) (support_part_0052 m p))

theorem support_part_0053 : alphaDummy045 ∈ (((synCcompl (Class.cv alphaDummy045))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0053 :
    alphaDummy045 ∈ (((synCcompl (Class.cv alphaDummy045))).fv ∪
      ((synCcompl (Class.cv alphaDummy046))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (Class.cv alphaDummy046))).fv) support_part_0053)

theorem support_part_0054 (m p : Var) :
    (alphaDummy048 m p) ∈ (((synCcompl (Class.cv (alphaDummy048 m p)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0054 (m p : Var) :
    (alphaDummy048 m p) ∈ (((synCcompl (Class.cv (alphaDummy048 m p)))).fv ∪
      ((synCcompl (Class.cv (alphaDummy049 m p)))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (Class.cv (alphaDummy049 m p)))).fv) (support_part_0054 m
        p))

theorem support_part_0055 : alphaDummy045 ∈ (((Class.cv alphaDummy045)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0055 :
    alphaDummy045 ∈ (((Class.cv alphaDummy045)).fv ∪ ((Class.cv alphaDummy045)).fv) := by
  exact (Finset.mem_union_left (((Class.cv alphaDummy045)).fv) support_part_0055)

theorem support_part_0056 (m p : Var) :
    (alphaDummy048 m p) ∈ (((Class.cv (alphaDummy048 m p))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0056 (m p : Var) :
    (alphaDummy048 m p) ∈ (((Class.cv (alphaDummy048 m p))).fv ∪
      ((Class.cv (alphaDummy048 m p))).fv) := by
  exact (Finset.mem_union_left (((Class.cv (alphaDummy048 m p))).fv) (support_part_0056 m p))

theorem support_part_0057 : alphaDummy046 ∈ (((synCcompl (Class.cv alphaDummy046))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0057 :
    alphaDummy046 ∈ (((synCcompl (Class.cv alphaDummy045))).fv ∪
      ((synCcompl (Class.cv alphaDummy046))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (Class.cv alphaDummy045))).fv) support_part_0057)

theorem support_part_0058 (m p : Var) :
    (alphaDummy049 m p) ∈ (((synCcompl (Class.cv (alphaDummy049 m p)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0058 (m p : Var) :
    (alphaDummy049 m p) ∈ (((synCcompl (Class.cv (alphaDummy048 m p)))).fv ∪
      ((synCcompl (Class.cv (alphaDummy049 m p)))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (Class.cv (alphaDummy048 m p)))).fv) (support_part_0058 m
        p))

theorem support_part_0059 : alphaDummy046 ∈ (((Class.cv alphaDummy046)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0059 :
    alphaDummy046 ∈ (((Class.cv alphaDummy046)).fv ∪ ((Class.cv alphaDummy046)).fv) := by
  exact (Finset.mem_union_left (((Class.cv alphaDummy046)).fv) support_part_0059)

theorem support_part_0060 (m p : Var) :
    (alphaDummy049 m p) ∈ (((Class.cv (alphaDummy049 m p))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0060 (m p : Var) :
    (alphaDummy049 m p) ∈ (((Class.cv (alphaDummy049 m p))).fv ∪
      ((Class.cv (alphaDummy049 m p))).fv) := by
  exact (Finset.mem_union_left (((Class.cv (alphaDummy049 m p))).fv) (support_part_0060 m p))

theorem support_part_0061 :
    alphaDummy039 ∈ (((synCnin (Class.cv alphaDummy039) (Class.cv alphaDummy040))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    true_or]

theorem support_mem_0061 :
    alphaDummy039 ∈ (((synCnin (Class.cv alphaDummy039) (Class.cv alphaDummy040))).fv ∪
      ((synCnin (Class.cv alphaDummy039) (Class.cv alphaDummy040))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv alphaDummy039) (Class.cv alphaDummy040))).fv)
      support_part_0061)

theorem support_part_0062 (m p : Var) :
    (alphaDummy042 m p) ∈ (((synCnin (Class.cv (alphaDummy042 m p))
      (Class.cv (alphaDummy043 m p)))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    true_or]

theorem support_mem_0062 (m p : Var) :
    (alphaDummy042 m p) ∈ (((synCnin (Class.cv (alphaDummy042 m p))
      (Class.cv (alphaDummy043 m p)))).fv ∪ ((synCnin (Class.cv (alphaDummy042 m p))
      (Class.cv (alphaDummy043 m p)))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv (alphaDummy042 m p)) (Class.cv (alphaDummy043 m p)))).fv)
      (support_part_0062 m p))

theorem support_part_0063 : alphaDummy039 ∈ (((Class.cv alphaDummy039)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0063 :
    alphaDummy039 ∈ (((Class.cv alphaDummy039)).fv ∪ ((Class.cv alphaDummy040)).fv) := by
  exact (Finset.mem_union_left (((Class.cv alphaDummy040)).fv) support_part_0063)

theorem support_part_0064 (m p : Var) :
    (alphaDummy042 m p) ∈ (((Class.cv (alphaDummy042 m p))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0064 (m p : Var) :
    (alphaDummy042 m p) ∈ (((Class.cv (alphaDummy042 m p))).fv ∪
      ((Class.cv (alphaDummy043 m p))).fv) := by
  exact (Finset.mem_union_left (((Class.cv (alphaDummy043 m p))).fv) (support_part_0064 m p))

theorem support_part_0065 :
    alphaDummy040 ∈ (((synCnin (Class.cv alphaDummy039) (Class.cv alphaDummy040))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    or_true]

theorem support_mem_0065 :
    alphaDummy040 ∈ (((synCnin (Class.cv alphaDummy039) (Class.cv alphaDummy040))).fv ∪
      ((synCnin (Class.cv alphaDummy039) (Class.cv alphaDummy040))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv alphaDummy039) (Class.cv alphaDummy040))).fv)
      support_part_0065)

theorem support_part_0066 (m p : Var) :
    (alphaDummy043 m p) ∈ (((synCnin (Class.cv (alphaDummy042 m p))
      (Class.cv (alphaDummy043 m p)))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    or_true]

theorem support_mem_0066 (m p : Var) :
    (alphaDummy043 m p) ∈ (((synCnin (Class.cv (alphaDummy042 m p))
      (Class.cv (alphaDummy043 m p)))).fv ∪ ((synCnin (Class.cv (alphaDummy042 m p))
      (Class.cv (alphaDummy043 m p)))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv (alphaDummy042 m p)) (Class.cv (alphaDummy043 m p)))).fv)
      (support_part_0066 m p))

theorem support_part_0067 : alphaDummy040 ∈ (((Class.cv alphaDummy040)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0067 :
    alphaDummy040 ∈ (((Class.cv alphaDummy039)).fv ∪ ((Class.cv alphaDummy040)).fv) := by
  exact (Finset.mem_union_right (((Class.cv alphaDummy039)).fv) support_part_0067)

theorem support_part_0068 (m p : Var) :
    (alphaDummy043 m p) ∈ (((Class.cv (alphaDummy043 m p))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0068 (m p : Var) :
    (alphaDummy043 m p) ∈ (((Class.cv (alphaDummy042 m p))).fv ∪
      ((Class.cv (alphaDummy043 m p))).fv) := by
  exact (Finset.mem_union_right (((Class.cv (alphaDummy042 m p))).fv) (support_part_0068 m p))

theorem support_part_0069 : alphaDummy039 ∈ (((synCcompl (Class.cv alphaDummy039))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0069 :
    alphaDummy039 ∈ (((synCcompl (Class.cv alphaDummy039))).fv ∪
      ((synCcompl (Class.cv alphaDummy040))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (Class.cv alphaDummy040))).fv) support_part_0069)

theorem support_part_0070 (m p : Var) :
    (alphaDummy042 m p) ∈ (((synCcompl (Class.cv (alphaDummy042 m p)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0070 (m p : Var) :
    (alphaDummy042 m p) ∈ (((synCcompl (Class.cv (alphaDummy042 m p)))).fv ∪
      ((synCcompl (Class.cv (alphaDummy043 m p)))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (Class.cv (alphaDummy043 m p)))).fv) (support_part_0070 m
        p))

theorem support_part_0071 : alphaDummy039 ∈ (((Class.cv alphaDummy039)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0071 :
    alphaDummy039 ∈ (((Class.cv alphaDummy039)).fv ∪ ((Class.cv alphaDummy039)).fv) := by
  exact (Finset.mem_union_left (((Class.cv alphaDummy039)).fv) support_part_0071)

theorem support_part_0072 (m p : Var) :
    (alphaDummy042 m p) ∈ (((Class.cv (alphaDummy042 m p))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0072 (m p : Var) :
    (alphaDummy042 m p) ∈ (((Class.cv (alphaDummy042 m p))).fv ∪
      ((Class.cv (alphaDummy042 m p))).fv) := by
  exact (Finset.mem_union_left (((Class.cv (alphaDummy042 m p))).fv) (support_part_0072 m p))

theorem support_part_0073 : alphaDummy040 ∈ (((synCcompl (Class.cv alphaDummy040))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0073 :
    alphaDummy040 ∈ (((synCcompl (Class.cv alphaDummy039))).fv ∪
      ((synCcompl (Class.cv alphaDummy040))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (Class.cv alphaDummy039))).fv) support_part_0073)

theorem support_part_0074 (m p : Var) :
    (alphaDummy043 m p) ∈ (((synCcompl (Class.cv (alphaDummy043 m p)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0074 (m p : Var) :
    (alphaDummy043 m p) ∈ (((synCcompl (Class.cv (alphaDummy042 m p)))).fv ∪
      ((synCcompl (Class.cv (alphaDummy043 m p)))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (Class.cv (alphaDummy042 m p)))).fv) (support_part_0074 m
        p))

theorem support_part_0075 : alphaDummy040 ∈ (((Class.cv alphaDummy040)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0075 :
    alphaDummy040 ∈ (((Class.cv alphaDummy040)).fv ∪ ((Class.cv alphaDummy040)).fv) := by
  exact (Finset.mem_union_left (((Class.cv alphaDummy040)).fv) support_part_0075)

theorem support_part_0076 (m p : Var) :
    (alphaDummy043 m p) ∈ (((Class.cv (alphaDummy043 m p))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0076 (m p : Var) :
    (alphaDummy043 m p) ∈ (((Class.cv (alphaDummy043 m p))).fv ∪
      ((Class.cv (alphaDummy043 m p))).fv) := by
  exact (Finset.mem_union_left (((Class.cv (alphaDummy043 m p))).fv) (support_part_0076 m p))

/-- Alpha certificate `splitAlpha0000` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def splitAlpha0000 (x m n : Var) (dv_m_n : m ≠ n) :
    TAlphaWff [(alphaDummy016, (alphaDummy017 m n)), (alphaDummy014, (alphaDummy015 m n)),
      (alphaDummy012, (alphaDummy013 m n)), (alphaDummy004, (alphaDummy005 m n)),
      (alphaDummy001, n), (alphaDummy000, m), (alphaDummy003, x)]
      (Wff.imp (Wff.classMem (Class.cv alphaDummy016) (synCcompl (synCsn (Class.cv alphaDummy000))))
      (Wff.neg (Wff.classMem (Class.cv alphaDummy016)
      (synCcompl (synCsn (Class.cv alphaDummy001))))))
      (Wff.imp (Wff.classMem (Class.cv (alphaDummy017 m n)) (synCcompl (synCsn (Class.cv m))))
      (Wff.neg (Wff.classMem (Class.cv (alphaDummy017 m n)) (synCcompl (synCsn (Class.cv n)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0006 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0007 m) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0014 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0015 m) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0012 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 m n) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0010 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0011 m n) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0008 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0009 m n) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0000 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0001 m n) 0)) <|
      TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide)) dv_m_n <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conjSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
  TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0026 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0027 n) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0024 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0025 n) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0022 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0023 m n) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0020 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0021 m n) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0018 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0019 m n) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0016 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0017 m n) 0)) <| TAlphaVar.here _ _ _

/-- Alpha certificate `splitAlpha0001` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def splitAlpha0001 (x m n p : Var) :
    TAlphaWff [(alphaDummy032, alphaDummy032), (alphaDummy031, alphaDummy031),
      (alphaDummy030, alphaDummy030), (alphaDummy001, alphaDummy001),
      (alphaDummy000, alphaDummy000), (alphaDummy028, alphaDummy028),
      (alphaDummy027, alphaDummy027), (alphaDummy002, p), (alphaDummy001, n), (alphaDummy000, m),
      (alphaDummy003, x)] (Wff.imp (Wff.classEq (synCin (Class.cv alphaDummy031)
      (Class.cv alphaDummy032)) (synC0)) (Wff.neg (Wff.classEq (Class.cv alphaDummy030)
      (synCun (Class.cv alphaDummy031) (Class.cv alphaDummy032)))))
      (Wff.imp (Wff.classEq (synCin (Class.cv alphaDummy031) (Class.cv alphaDummy032)) (synC0))
      (Wff.neg (Wff.classEq (Class.cv alphaDummy030) (synCun (Class.cv alphaDummy031)
      (Class.cv alphaDummy032))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0030 0))
                (Nat.ne_of_lt (mem_lt_freshVar support_mem_0030 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar support_mem_0029 0))
                (Nat.ne_of_lt (mem_lt_freshVar support_mem_0029 0)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) (by decide)) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0032 0))
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0032 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0031 0))
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0031 0)) <| TAlphaVar.here _ _ _) <|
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
      TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0034 0))
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0034 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0033 0))
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0033 0)) <| TAlphaVar.there
        (freshVar_injective (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0036 0))
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0036 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0035 0))
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0035 0)) <| TAlphaVar.here _ _ _

/-- Alpha certificate `splitAlpha0002` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def splitAlpha0002 (x m n p : Var) :
    TAlphaWff [(alphaDummy046, (alphaDummy049 m p)), (alphaDummy045, (alphaDummy048 m p)),
      (alphaDummy044, (alphaDummy047 m p)), (alphaDummy039, (alphaDummy042 m p)),
      (alphaDummy038, (alphaDummy041 m p)), (alphaDummy002, p), (alphaDummy001, n),
      (alphaDummy000, m), (alphaDummy003, x)] (Wff.imp (Wff.classEq (synCin (Class.cv alphaDummy045)
      (Class.cv alphaDummy046)) (synC0)) (Wff.neg (Wff.classEq (Class.cv alphaDummy044)
      (synCun (Class.cv alphaDummy045) (Class.cv alphaDummy046)))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (alphaDummy048 m p)) (Class.cv (alphaDummy049 m p)))
      (synC0)) (Wff.neg (Wff.classEq (Class.cv (alphaDummy047 m p))
      (synCun (Class.cv (alphaDummy048 m p)) (Class.cv (alphaDummy049 m p)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0047 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0048 m p) 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar support_mem_0045 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0046 m p) 0)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv alphaDummy000)).fv ∪ ((Class.cv alphaDummy002)).fv)
                    (by decide))
                (freshVar_injective (((Class.cv m)).fv ∪ ((Class.cv p)).fv) (by decide)) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0051 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0052 m p) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0049 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0050 m p) 0)) <| TAlphaVar.here _ _ _) <|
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
        (freshVar_injective (((Class.cv alphaDummy000)).fv ∪ ((Class.cv alphaDummy002)).fv) (by
            decide))
        (freshVar_injective (((Class.cv m)).fv ∪ ((Class.cv p)).fv) (by decide)) <| TAlphaVar.there
        (freshVar_injective (((Class.cv alphaDummy000)).fv ∪ ((Class.cv alphaDummy002)).fv) (by
            decide))
        (freshVar_injective (((Class.cv m)).fv ∪ ((Class.cv p)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0055 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0056 m p) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0053 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0054 m p) 0)) <| TAlphaVar.there
        (freshVar_injective (((Class.cv alphaDummy000)).fv ∪ ((Class.cv alphaDummy002)).fv) (by
            decide))
        (freshVar_injective (((Class.cv m)).fv ∪ ((Class.cv p)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0059 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0060 m p) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0057 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0058 m p) 0)) <| TAlphaVar.here _ _ _

/-- Alpha certificate `splitAlpha0003` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def splitAlpha0003 (x m n p : Var) :
    TAlphaWff [(alphaDummy040, (alphaDummy043 m p)), (alphaDummy039, (alphaDummy042 m p)),
      (alphaDummy038, (alphaDummy041 m p)), (alphaDummy002, p), (alphaDummy001, n),
      (alphaDummy000, m), (alphaDummy003, x)] (Wff.imp (Wff.classEq (synCin (Class.cv alphaDummy039)
      (Class.cv alphaDummy040)) (synC0)) (Wff.neg (Wff.classEq (Class.cv alphaDummy038)
      (synCun (Class.cv alphaDummy039) (Class.cv alphaDummy040)))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (alphaDummy042 m p)) (Class.cv (alphaDummy043 m p)))
      (synC0)) (Wff.neg (Wff.classEq (Class.cv (alphaDummy041 m p))
      (synCun (Class.cv (alphaDummy042 m p)) (Class.cv (alphaDummy043 m p)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0063 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0064 m p) 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar support_mem_0061 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0062 m p) 0)) <| TAlphaVar.there
                (freshVar_injective (((synCplc (Class.cv alphaDummy000) (Class.cv
                    alphaDummy002))).fv ∪ ((synC1c)).fv) (by decide))
                (freshVar_injective (((synCplc (Class.cv m) (Class.cv p))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0067 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0068 m p) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0065 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0066 m p) 0)) <| TAlphaVar.here _ _ _) <|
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
        (freshVar_injective (((synCplc (Class.cv alphaDummy000) (Class.cv alphaDummy002))).fv ∪
            ((synC1c)).fv) (by decide))
        (freshVar_injective (((synCplc (Class.cv m) (Class.cv p))).fv ∪ ((synC1c)).fv) (by
            decide)) <| TAlphaVar.there
        (freshVar_injective (((synCplc (Class.cv alphaDummy000) (Class.cv alphaDummy002))).fv ∪
            ((synC1c)).fv) (by decide))
        (freshVar_injective (((synCplc (Class.cv m) (Class.cv p))).fv ∪ ((synC1c)).fv) (by
            decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0071 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0072 m p) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0069 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0070 m p) 0)) <| TAlphaVar.there
        (freshVar_injective (((synCplc (Class.cv alphaDummy000) (Class.cv alphaDummy002))).fv ∪
            ((synC1c)).fv) (by decide))
        (freshVar_injective (((synCplc (Class.cv m) (Class.cv p))).fv ∪ ((synC1c)).fv) (by
            decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conjSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0075 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0076 m p) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0073 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0074 m p) 0)) <| TAlphaVar.here _ _ _

/-- Alpha certificate `splitAlpha0004` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def splitAlpha0004 (x m n p : Var) (dv_m_n : m ≠ n) (dv_m_p : m ≠ p)
    (dv_n_p : n ≠ p) :
    TAlphaWff [(alphaDummy002, p), (alphaDummy001, n), (alphaDummy000, m), (alphaDummy003, x)]
      (Wff.imp (Wff.classMem (Class.cv alphaDummy002) (synCnnc))
      (Wff.neg (Wff.classEq (Class.cv alphaDummy001) (synCplc (synCplc (Class.cv alphaDummy000)
      (Class.cv alphaDummy002)) (synC1c))))) (Wff.imp (Wff.classMem (Class.cv p) (synCnnc))
      (Wff.neg (Wff.classEq (Class.cv n) (synCplc (synCplc (Class.cv m) (Class.cv p)) (synC1c)))))
      :=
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
                  TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0028 1))
                    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0028 1)) <| TAlphaVar.there
                    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0028 0))
                    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0028 0)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.ex <| TAlphaWff.classEq
                    (TAlphaClass.cv <| TAlphaVar.there
                        (freshVar_injective ((∅ : Finset Var)) (by decide))
                        (freshVar_injective ((∅ : Finset Var)) (by decide)) <|
                      TAlphaVar.here _ _ _) <| TAlphaClass.cab <|
                  TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0026 0))
                    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0026 0)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.neg (splitAlpha0001 x m n p)) <| TAlphaClass.cv <| TAlphaVar.there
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
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide)) dv_n_p <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0039 1))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0040 m p) 1)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0039 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0040 m p) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0037 1))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0038 m p) 1)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0037 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0038 m p) 0)) <|
          TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide)) dv_m_p <|
          TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide)) dv_m_n <|
          TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0043 2))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0044 m p) 2)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0043 1))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0044 m p) 1)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0043 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0044 m p) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0041 1))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0042 m p) 1)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0041 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0042 m p) 0)) <| TAlphaVar.here _ _ _) <|
      TAlphaWff.neg (splitAlpha0002 x m n p)) <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide))
            (freshVar_injective ((∅ : Finset Var)) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0026 0))
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0026 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.neg (splitAlpha0003 x m n p)

/-- Alpha certificate `splitAlpha0005` used by `nominalDfLtfin`. -/
@[expose]
noncomputable def splitAlpha0005 (x m n p : Var) (dv_m_n : m ≠ n) (dv_m_p : m ≠ p) (dv_m_x : m ≠ x)
    (dv_n_p : n ≠ p) (dv_n_x : n ≠ x) :
    TAlphaWff [(alphaDummy001, n), (alphaDummy000, m), (alphaDummy003, x)]
      (Wff.imp (Wff.classEq (Class.cv alphaDummy003) (synCopk (Class.cv alphaDummy000)
      (Class.cv alphaDummy001))) (Wff.neg (synWa (synWne (Class.cv alphaDummy000) (synC0))
      (synWrex alphaDummy002 (synCnnc) (Wff.classEq (Class.cv alphaDummy001)
      (synCplc (synCplc (Class.cv alphaDummy000) (Class.cv alphaDummy002)) (synC1c)))))))
      (Wff.imp (Wff.classEq (Class.cv x) (synCopk (Class.cv m) (Class.cv n)))
      (Wff.neg (synWa (synWne (Class.cv m) (synC0)) (synWrex p (synCnnc) (Wff.classEq (Class.cv n)
      (synCplc (synCplc (Class.cv m) (Class.cv p)) (synC1c))))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cv <|
          TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide)) (Ne.symm dv_n_x) <|
          TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide)) (Ne.symm dv_m_x) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0006 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0007 m) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0004 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0005 m) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0002 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0003 m) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0000 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0001 m n) 0)) <|
          TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide)) dv_m_n <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg (TAlphaWff.neg (splitAlpha0000 x m n dv_m_n))) <| TAlphaWff.neg <|
  TAlphaWff.conj
    (TAlphaWff.neg <| TAlphaWff.classEq
        (TAlphaClass.cv <|
          TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide)) dv_m_n <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.objEq (TAlphaVar.here _ _ _) (TAlphaVar.here _ _ _)) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.objEq (TAlphaVar.here _ _ _) (TAlphaVar.here _ _ _)) <| TAlphaWff.ex <|
  TAlphaWff.neg (splitAlpha0004 x m n p dv_m_n dv_m_p dv_n_p)

end LtfinAlpha

open LtfinAlpha

/-- Checked nominal proof certificate identified upstream as `nominal_df_ltfin`. -/
@[expose]
noncomputable def nominalDfLtfin (x : Var) (m : Var) (n : Var) (p : Var)
    (dv_m_n : m ≠ n) (dv_m_p : m ≠ p) (dv_m_x : m ≠ x) (dv_n_p : n ≠ p) (dv_n_x : n ≠ x)
    (__dv_p_x : p ≠ x) :
    Nominal.NPrf
      (.classEq (synCltfin) (.cab x (synWex m (synWex n
              (synWa (.classEq (.cv x) (synCopk (.cv m) (.cv n)))
                (synWa (synWne (.cv m) (synC0)) (synWrex p (synCnnc) (.classEq (.cv n)
                      (synCplc (synCplc (.cv m) (.cv p)) (synC1c)))))))))) :=
  by
  exact Nominal.alphaClassEq <| TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.ex <|
    TAlphaWff.neg (splitAlpha0005 x m n p dv_m_n dv_m_p dv_m_x dv_n_p dv_n_x)

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
