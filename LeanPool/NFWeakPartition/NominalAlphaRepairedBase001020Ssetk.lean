/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NominalAlphaTransport
public import LeanPool.NFWeakPartition.WPPCompactSyntaxFVExplicitPart010
public import LeanPool.NFWeakPartition.FocusedFVPaths

/-! NF weak partition development: NominalAlphaRepairedBase001020Ssetk. -/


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

/-! Shared variables, support facts, and alpha certificates for `nominalDfSsetk`. -/


namespace SsetkAlpha

/-- Bound variable `alphaDummy000` used by `nominalDfSsetk`. -/
@[expose]
noncomputable def alphaDummy000 : Var :=
  (freshVar ((∅ : Finset Var)) 0)

/-- Bound variable `alphaDummy001` used by `nominalDfSsetk`. -/
@[expose]
noncomputable def alphaDummy001 : Var :=
  (freshVar ((∅ : Finset Var)) 1)

/-- Bound variable `alphaDummy002` used by `nominalDfSsetk`. -/
@[expose]
noncomputable def alphaDummy002 : Var :=
  (freshVar ((∅ : Finset Var)) 2)

/-- Bound variable `alphaDummy003` used by `nominalDfSsetk`. -/
@[expose]
noncomputable def alphaDummy003 : Var :=
  (freshVar (((synCcompl (synCsn (synCsn (Class.cv alphaDummy001))))).fv ∪
    ((synCcompl (synCsn (synCpr (Class.cv alphaDummy001) (Class.cv alphaDummy002))))).fv) 0)

/-- Bound variable `alphaDummy004` used by `nominalDfSsetk`. -/
@[expose]
noncomputable def alphaDummy004 (y z : Var) : Var :=
  (freshVar (((synCcompl (synCsn (synCsn (Class.cv y))))).fv ∪
    ((synCcompl (synCsn (synCpr (Class.cv y) (Class.cv z))))).fv) 0)

/-- Bound variable `alphaDummy005` used by `nominalDfSsetk`. -/
@[expose]
noncomputable def alphaDummy005 : Var :=
  (freshVar (((synCsn (synCsn (Class.cv alphaDummy001)))).fv ∪
    ((synCsn (synCsn (Class.cv alphaDummy001)))).fv) 0)

/-- Bound variable `alphaDummy006` used by `nominalDfSsetk`. -/
@[expose]
noncomputable def alphaDummy006 (y : Var) : Var :=
  (freshVar (((synCsn (synCsn (Class.cv y)))).fv ∪ ((synCsn (synCsn (Class.cv y)))).fv) 0)

/-- Bound variable `alphaDummy007` used by `nominalDfSsetk`. -/
@[expose]
noncomputable def alphaDummy007 : Var :=
  (freshVar (((synCsn (Class.cv alphaDummy001))).fv) 0)

/-- Bound variable `alphaDummy008` used by `nominalDfSsetk`. -/
@[expose]
noncomputable def alphaDummy008 (y : Var) : Var :=
  (freshVar (((synCsn (Class.cv y))).fv) 0)

/-- Bound variable `alphaDummy009` used by `nominalDfSsetk`. -/
@[expose]
noncomputable def alphaDummy009 : Var :=
  (freshVar (((Class.cv alphaDummy001)).fv) 0)

/-- Bound variable `alphaDummy010` used by `nominalDfSsetk`. -/
@[expose]
noncomputable def alphaDummy010 (y : Var) : Var :=
  (freshVar (((Class.cv y)).fv) 0)

/-- Bound variable `alphaDummy011` used by `nominalDfSsetk`. -/
@[expose]
noncomputable def alphaDummy011 : Var :=
  (freshVar (((synCsn (synCpr (Class.cv alphaDummy001) (Class.cv alphaDummy002)))).fv ∪
    ((synCsn (synCpr (Class.cv alphaDummy001) (Class.cv alphaDummy002)))).fv) 0)

/-- Bound variable `alphaDummy012` used by `nominalDfSsetk`. -/
@[expose]
noncomputable def alphaDummy012 (y z : Var) : Var :=
  (freshVar (((synCsn (synCpr (Class.cv y) (Class.cv z)))).fv ∪ ((synCsn (synCpr (Class.cv y)
    (Class.cv z)))).fv) 0)

/-- Bound variable `alphaDummy013` used by `nominalDfSsetk`. -/
@[expose]
noncomputable def alphaDummy013 : Var :=
  (freshVar (((synCpr (Class.cv alphaDummy001) (Class.cv alphaDummy002))).fv) 0)

/-- Bound variable `alphaDummy014` used by `nominalDfSsetk`. -/
@[expose]
noncomputable def alphaDummy014 (y z : Var) : Var :=
  (freshVar (((synCpr (Class.cv y) (Class.cv z))).fv) 0)

/-- Bound variable `alphaDummy015` used by `nominalDfSsetk`. -/
@[expose]
noncomputable def alphaDummy015 : Var :=
  (freshVar (((synCcompl (synCsn (Class.cv alphaDummy001)))).fv ∪
    ((synCcompl (synCsn (Class.cv alphaDummy002)))).fv) 0)

/-- Bound variable `alphaDummy016` used by `nominalDfSsetk`. -/
@[expose]
noncomputable def alphaDummy016 (y z : Var) : Var :=
  (freshVar (((synCcompl (synCsn (Class.cv y)))).fv ∪ ((synCcompl (synCsn (Class.cv z)))).fv) 0)

/-- Bound variable `alphaDummy017` used by `nominalDfSsetk`. -/
@[expose]
noncomputable def alphaDummy017 : Var :=
  (freshVar (((synCsn (Class.cv alphaDummy001))).fv ∪ ((synCsn (Class.cv alphaDummy001))).fv) 0)

/-- Bound variable `alphaDummy018` used by `nominalDfSsetk`. -/
@[expose]
noncomputable def alphaDummy018 (y : Var) : Var :=
  (freshVar (((synCsn (Class.cv y))).fv ∪ ((synCsn (Class.cv y))).fv) 0)

/-- Bound variable `alphaDummy019` used by `nominalDfSsetk`. -/
@[expose]
noncomputable def alphaDummy019 : Var :=
  (freshVar (((synCsn (Class.cv alphaDummy002))).fv ∪ ((synCsn (Class.cv alphaDummy002))).fv) 0)

/-- Bound variable `alphaDummy020` used by `nominalDfSsetk`. -/
@[expose]
noncomputable def alphaDummy020 (z : Var) : Var :=
  (freshVar (((synCsn (Class.cv z))).fv ∪ ((synCsn (Class.cv z))).fv) 0)

/-- Bound variable `alphaDummy021` used by `nominalDfSsetk`. -/
@[expose]
noncomputable def alphaDummy021 : Var :=
  (freshVar (((Class.cv alphaDummy002)).fv) 0)

/-- Bound variable `alphaDummy022` used by `nominalDfSsetk`. -/
@[expose]
noncomputable def alphaDummy022 (z : Var) : Var :=
  (freshVar (((Class.cv z)).fv) 0)

/-- Bound variable `alphaDummy023` used by `nominalDfSsetk`. -/
@[expose]
noncomputable def alphaDummy023 : Var :=
  (freshVar (((synCnin (Class.cv alphaDummy001) (Class.cv alphaDummy002))).fv ∪
    ((synCnin (Class.cv alphaDummy001) (Class.cv alphaDummy002))).fv) 0)

/-- Bound variable `alphaDummy024` used by `nominalDfSsetk`. -/
@[expose]
noncomputable def alphaDummy024 (y z : Var) : Var :=
  (freshVar (((synCnin (Class.cv y) (Class.cv z))).fv ∪ ((synCnin (Class.cv y) (Class.cv z))).fv) 0)

/-- Bound variable `alphaDummy025` used by `nominalDfSsetk`. -/
@[expose]
noncomputable def alphaDummy025 : Var :=
  (freshVar (((Class.cv alphaDummy001)).fv ∪ ((Class.cv alphaDummy002)).fv) 0)

/-- Bound variable `alphaDummy026` used by `nominalDfSsetk`. -/
@[expose]
noncomputable def alphaDummy026 (y z : Var) : Var :=
  (freshVar (((Class.cv y)).fv ∪ ((Class.cv z)).fv) 0)

theorem support_part_0000 :
    alphaDummy001 ∈ (((synCcompl (synCsn (synCsn (Class.cv alphaDummy001))))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0000 :
    alphaDummy001 ∈ (((synCcompl (synCsn (synCsn (Class.cv alphaDummy001))))).fv ∪
      ((synCcompl (synCsn (synCpr (Class.cv alphaDummy001) (Class.cv alphaDummy002))))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (synCsn
            (synCpr (Class.cv alphaDummy001) (Class.cv alphaDummy002))))).fv)
      support_part_0000)

theorem support_part_0001 (y : Var) : y ∈ (((synCcompl (synCsn (synCsn (Class.cv y))))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0001 (y z : Var) :
    y ∈ (((synCcompl (synCsn (synCsn (Class.cv y))))).fv ∪ ((synCcompl (synCsn (synCpr (Class.cv y)
      (Class.cv z))))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (synCsn (synCpr (Class.cv y) (Class.cv z))))).fv)
      (support_part_0001 y))

theorem support_part_0002 : alphaDummy001 ∈ (((synCsn (synCsn (Class.cv alphaDummy001)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0002 :
    alphaDummy001 ∈ (((synCsn (synCsn (Class.cv alphaDummy001)))).fv ∪
      ((synCsn (synCsn (Class.cv alphaDummy001)))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (synCsn (Class.cv alphaDummy001)))).fv)
      support_part_0002)

theorem support_part_0003 (y : Var) : y ∈ (((synCsn (synCsn (Class.cv y)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0003 (y : Var) :
    y ∈ (((synCsn (synCsn (Class.cv y)))).fv ∪ ((synCsn (synCsn (Class.cv y)))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (synCsn (Class.cv y)))).fv) (support_part_0003 y))

theorem support_part_0004 : alphaDummy001 ∈ (((synCsn (Class.cv alphaDummy001))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0004 : alphaDummy001 ∈ (((synCsn (Class.cv alphaDummy001))).fv) := by
  exact support_part_0004

theorem support_part_0005 (y : Var) : y ∈ (((synCsn (Class.cv y))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0005 (y : Var) : y ∈ (((synCsn (Class.cv y))).fv) := by
  exact (support_part_0005 y)

theorem support_part_0006 : alphaDummy001 ∈ (((Class.cv alphaDummy001)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0006 : alphaDummy001 ∈ (((Class.cv alphaDummy001)).fv) := by
  exact support_part_0006

theorem support_part_0007 (y : Var) : y ∈ (((Class.cv y)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0007 (y : Var) : y ∈ (((Class.cv y)).fv) := by
  exact (support_part_0007 y)

theorem support_part_0008 :
    alphaDummy001 ∈ (((synCsn (synCpr (Class.cv alphaDummy001) (Class.cv alphaDummy002)))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr,
    fv_syn_csn, eq_self, true_or]

theorem support_mem_0008 :
    alphaDummy001 ∈ (((synCsn (synCpr (Class.cv alphaDummy001) (Class.cv alphaDummy002)))).fv ∪
      ((synCsn (synCpr (Class.cv alphaDummy001) (Class.cv alphaDummy002)))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCsn (synCpr (Class.cv alphaDummy001) (Class.cv alphaDummy002)))).fv)
      support_part_0008)

theorem support_part_0009 (y z : Var) : y ∈ (((synCsn (synCpr (Class.cv y) (Class.cv z)))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr,
    fv_syn_csn, eq_self, true_or]

theorem support_mem_0009 (y z : Var) :
    y ∈ (((synCsn (synCpr (Class.cv y) (Class.cv z)))).fv ∪ ((synCsn (synCpr (Class.cv y)
      (Class.cv z)))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (synCpr (Class.cv y) (Class.cv z)))).fv)
      (support_part_0009 y z))

theorem support_part_0010 :
    alphaDummy001 ∈ (((synCpr (Class.cv alphaDummy001) (Class.cv alphaDummy002))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr, eq_self,
    true_or]

theorem support_mem_0010 :
    alphaDummy001 ∈ (((synCpr (Class.cv alphaDummy001) (Class.cv alphaDummy002))).fv) := by
  exact support_part_0010

theorem support_part_0011 (y z : Var) : y ∈ (((synCpr (Class.cv y) (Class.cv z))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr, eq_self,
    true_or]

theorem support_mem_0011 (y z : Var) : y ∈ (((synCpr (Class.cv y) (Class.cv z))).fv) := by
  exact (support_part_0011 y z)

theorem support_part_0012 : alphaDummy001 ∈ (((synCcompl (synCsn (Class.cv alphaDummy001)))).fv) :=
  by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0012 :
    alphaDummy001 ∈ (((synCcompl (synCsn (Class.cv alphaDummy001)))).fv ∪
      ((synCcompl (synCsn (Class.cv alphaDummy002)))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (synCsn (Class.cv alphaDummy002)))).fv)
      support_part_0012)

theorem support_part_0013 (y : Var) : y ∈ (((synCcompl (synCsn (Class.cv y)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0013 (y z : Var) :
    y ∈ (((synCcompl (synCsn (Class.cv y)))).fv ∪ ((synCcompl (synCsn (Class.cv z)))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (synCsn (Class.cv z)))).fv) (support_part_0013 y))

theorem support_part_0014 : alphaDummy001 ∈ (((synCsn (Class.cv alphaDummy001))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0014 :
    alphaDummy001 ∈ (((synCsn (Class.cv alphaDummy001))).fv ∪
      ((synCsn (Class.cv alphaDummy001))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (Class.cv alphaDummy001))).fv) support_part_0014)

theorem support_part_0015 (y : Var) : y ∈ (((synCsn (Class.cv y))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0015 (y : Var) :
    y ∈ (((synCsn (Class.cv y))).fv ∪ ((synCsn (Class.cv y))).fv) := by
  exact (Finset.mem_union_left (((synCsn (Class.cv y))).fv) (support_part_0015 y))

theorem support_part_0016 :
    alphaDummy002 ∈ (((synCcompl (synCsn (synCpr (Class.cv alphaDummy001)
      (Class.cv alphaDummy002))))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_ccompl,
    fv_syn_cpr, fv_syn_csn, eq_self, or_true]

theorem support_mem_0016 :
    alphaDummy002 ∈ (((synCcompl (synCsn (synCsn (Class.cv alphaDummy001))))).fv ∪
      ((synCcompl (synCsn (synCpr (Class.cv alphaDummy001) (Class.cv alphaDummy002))))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (synCsn (synCsn (Class.cv alphaDummy001))))).fv)
      support_part_0016)

theorem support_part_0017 (y z : Var) :
    z ∈ (((synCcompl (synCsn (synCpr (Class.cv y) (Class.cv z))))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_ccompl,
    fv_syn_cpr, fv_syn_csn, eq_self, or_true]

theorem support_mem_0017 (y z : Var) :
    z ∈ (((synCcompl (synCsn (synCsn (Class.cv y))))).fv ∪ ((synCcompl (synCsn (synCpr (Class.cv y)
      (Class.cv z))))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (synCsn (synCsn (Class.cv y))))).fv)
      (support_part_0017 y z))

theorem support_part_0018 :
    alphaDummy002 ∈ (((synCsn (synCpr (Class.cv alphaDummy001) (Class.cv alphaDummy002)))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr,
    fv_syn_csn, eq_self, or_true]

theorem support_mem_0018 :
    alphaDummy002 ∈ (((synCsn (synCpr (Class.cv alphaDummy001) (Class.cv alphaDummy002)))).fv ∪
      ((synCsn (synCpr (Class.cv alphaDummy001) (Class.cv alphaDummy002)))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCsn (synCpr (Class.cv alphaDummy001) (Class.cv alphaDummy002)))).fv)
      support_part_0018)

theorem support_part_0019 (y z : Var) : z ∈ (((synCsn (synCpr (Class.cv y) (Class.cv z)))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr,
    fv_syn_csn, eq_self, or_true]

theorem support_mem_0019 (y z : Var) :
    z ∈ (((synCsn (synCpr (Class.cv y) (Class.cv z)))).fv ∪ ((synCsn (synCpr (Class.cv y)
      (Class.cv z)))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (synCpr (Class.cv y) (Class.cv z)))).fv)
      (support_part_0019 y z))

theorem support_part_0020 :
    alphaDummy002 ∈ (((synCpr (Class.cv alphaDummy001) (Class.cv alphaDummy002))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr, eq_self,
    or_true]

theorem support_mem_0020 :
    alphaDummy002 ∈ (((synCpr (Class.cv alphaDummy001) (Class.cv alphaDummy002))).fv) := by
  exact support_part_0020

theorem support_part_0021 (y z : Var) : z ∈ (((synCpr (Class.cv y) (Class.cv z))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr, eq_self,
    or_true]

theorem support_mem_0021 (y z : Var) : z ∈ (((synCpr (Class.cv y) (Class.cv z))).fv) := by
  exact (support_part_0021 y z)

theorem support_part_0022 : alphaDummy002 ∈ (((synCcompl (synCsn (Class.cv alphaDummy002)))).fv) :=
  by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0022 :
    alphaDummy002 ∈ (((synCcompl (synCsn (Class.cv alphaDummy001)))).fv ∪
      ((synCcompl (synCsn (Class.cv alphaDummy002)))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (synCsn (Class.cv alphaDummy001)))).fv)
      support_part_0022)

theorem support_part_0023 (z : Var) : z ∈ (((synCcompl (synCsn (Class.cv z)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0023 (y z : Var) :
    z ∈ (((synCcompl (synCsn (Class.cv y)))).fv ∪ ((synCcompl (synCsn (Class.cv z)))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (synCsn (Class.cv y)))).fv) (support_part_0023 z))

theorem support_part_0024 : alphaDummy002 ∈ (((synCsn (Class.cv alphaDummy002))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0024 :
    alphaDummy002 ∈ (((synCsn (Class.cv alphaDummy002))).fv ∪
      ((synCsn (Class.cv alphaDummy002))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (Class.cv alphaDummy002))).fv) support_part_0024)

theorem support_part_0025 (z : Var) : z ∈ (((synCsn (Class.cv z))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0025 (z : Var) :
    z ∈ (((synCsn (Class.cv z))).fv ∪ ((synCsn (Class.cv z))).fv) := by
  exact (Finset.mem_union_left (((synCsn (Class.cv z))).fv) (support_part_0025 z))

theorem support_part_0026 : alphaDummy002 ∈ (((Class.cv alphaDummy002)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0026 : alphaDummy002 ∈ (((Class.cv alphaDummy002)).fv) := by
  exact support_part_0026

theorem support_part_0027 (z : Var) : z ∈ (((Class.cv z)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0027 (z : Var) : z ∈ (((Class.cv z)).fv) := by
  exact (support_part_0027 z)

theorem support_part_0028 :
    alphaDummy001 ∈ (((synCnin (Class.cv alphaDummy001) (Class.cv alphaDummy002))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    true_or]

theorem support_mem_0028 :
    alphaDummy001 ∈ (((synCnin (Class.cv alphaDummy001) (Class.cv alphaDummy002))).fv ∪
      ((synCnin (Class.cv alphaDummy001) (Class.cv alphaDummy002))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv alphaDummy001) (Class.cv alphaDummy002))).fv)
      support_part_0028)

theorem support_part_0029 (y z : Var) : y ∈ (((synCnin (Class.cv y) (Class.cv z))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    true_or]

theorem support_mem_0029 (y z : Var) :
    y ∈ (((synCnin (Class.cv y) (Class.cv z))).fv ∪ ((synCnin (Class.cv y) (Class.cv z))).fv) := by
  exact
    (Finset.mem_union_left (((synCnin (Class.cv y) (Class.cv z))).fv) (support_part_0029 y z))

theorem support_part_0030 : alphaDummy001 ∈ (((Class.cv alphaDummy001)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0030 :
    alphaDummy001 ∈ (((Class.cv alphaDummy001)).fv ∪ ((Class.cv alphaDummy002)).fv) := by
  exact (Finset.mem_union_left (((Class.cv alphaDummy002)).fv) support_part_0030)

theorem support_part_0031 (y : Var) : y ∈ (((Class.cv y)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0031 (y z : Var) : y ∈ (((Class.cv y)).fv ∪ ((Class.cv z)).fv) := by
  exact (Finset.mem_union_left (((Class.cv z)).fv) (support_part_0031 y))

theorem support_part_0032 :
    alphaDummy002 ∈ (((synCnin (Class.cv alphaDummy001) (Class.cv alphaDummy002))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    or_true]

theorem support_mem_0032 :
    alphaDummy002 ∈ (((synCnin (Class.cv alphaDummy001) (Class.cv alphaDummy002))).fv ∪
      ((synCnin (Class.cv alphaDummy001) (Class.cv alphaDummy002))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv alphaDummy001) (Class.cv alphaDummy002))).fv)
      support_part_0032)

theorem support_part_0033 (y z : Var) : z ∈ (((synCnin (Class.cv y) (Class.cv z))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    or_true]

theorem support_mem_0033 (y z : Var) :
    z ∈ (((synCnin (Class.cv y) (Class.cv z))).fv ∪ ((synCnin (Class.cv y) (Class.cv z))).fv) := by
  exact
    (Finset.mem_union_left (((synCnin (Class.cv y) (Class.cv z))).fv) (support_part_0033 y z))

theorem support_part_0034 : alphaDummy002 ∈ (((Class.cv alphaDummy002)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0034 :
    alphaDummy002 ∈ (((Class.cv alphaDummy001)).fv ∪ ((Class.cv alphaDummy002)).fv) := by
  exact (Finset.mem_union_right (((Class.cv alphaDummy001)).fv) support_part_0034)

theorem support_part_0035 (z : Var) : z ∈ (((Class.cv z)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0035 (y z : Var) : z ∈ (((Class.cv y)).fv ∪ ((Class.cv z)).fv) := by
  exact (Finset.mem_union_right (((Class.cv y)).fv) (support_part_0035 z))

/-- Alpha certificate `splitAlpha0000` used by `nominalDfSsetk`. -/
@[expose]
noncomputable def splitAlpha0000 (x y z : Var) (dv_y_z : y ≠ z) :
    TAlphaWff [(alphaDummy015, (alphaDummy016 y z)), (alphaDummy013, (alphaDummy014 y z)),
      (alphaDummy011, (alphaDummy012 y z)), (alphaDummy003, (alphaDummy004 y z)),
      (alphaDummy002, z), (alphaDummy001, y), (alphaDummy000, x)]
      (Wff.imp (Wff.classMem (Class.cv alphaDummy015) (synCcompl (synCsn (Class.cv alphaDummy001))))
      (Wff.neg (Wff.classMem (Class.cv alphaDummy015)
      (synCcompl (synCsn (Class.cv alphaDummy002))))))
      (Wff.imp (Wff.classMem (Class.cv (alphaDummy016 y z)) (synCcompl (synCsn (Class.cv y))))
      (Wff.neg (Wff.classMem (Class.cv (alphaDummy016 y z)) (synCcompl (synCsn (Class.cv z)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0006 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0007 y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0014 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0015 y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0012 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 y z) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0010 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0011 y z) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0008 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0009 y z) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0000 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0001 y z) 0)) <|
      TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide)) dv_y_z <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conjSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
  TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0026 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0027 z) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0024 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0025 z) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0022 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0023 y z) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0020 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0021 y z) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0018 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0019 y z) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0016 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0017 y z) 0)) <| TAlphaVar.here _ _ _

/-- Alpha certificate `splitAlpha0001` used by `nominalDfSsetk`. -/
@[expose]
noncomputable def splitAlpha0001 (x y z : Var) (dv_x_y : x ≠ y) (dv_x_z : x ≠ z) (dv_y_z : y ≠ z) :
    TAlphaWff [(alphaDummy002, z), (alphaDummy001, y), (alphaDummy000, x)]
      (Wff.imp (Wff.classEq (Class.cv alphaDummy000) (synCopk (Class.cv alphaDummy001)
      (Class.cv alphaDummy002))) (Wff.neg (synWss (Class.cv alphaDummy001)
      (Class.cv alphaDummy002)))) (Wff.imp (Wff.classEq (Class.cv x) (synCopk (Class.cv y)
      (Class.cv z))) (Wff.neg (synWss (Class.cv y) (Class.cv z)))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cv <|
          TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide)) dv_x_z <|
          TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide)) dv_x_y <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0006 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0007 y) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0004 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0005 y) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0002 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0003 y) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0000 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0001 y z) 0)) <|
          TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide)) dv_y_z <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg (TAlphaWff.neg (splitAlpha0000 x y z dv_y_z))) <| TAlphaWff.neg <|
  TAlphaWff.classEq
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0030 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0031 y z) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0028 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0029 y z) 0)) <|
          TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide)) dv_y_z <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0034 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0035 y z) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0032 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0033 y z) 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaClass.cv <| TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide)) dv_y_z <|
  TAlphaVar.here _ _ _

end SsetkAlpha

open SsetkAlpha

/-- Checked nominal proof certificate identified upstream as `nominal_df_ssetk`. -/
@[expose]
noncomputable def nominalDfSsetk (x : Var) (y : Var) (z : Var) (dv_x_y : x ≠ y)
    (dv_x_z : x ≠ z) (dv_y_z : y ≠ z) :
    Nominal.NPrf
      (.classEq (synCssetk) (.cab x (synWex y (synWex z
              (synWa (.classEq (.cv x) (synCopk (.cv y) (.cv z)))
                (synWss (.cv y) (.cv z))))))) :=
  by
  exact Nominal.alphaClassEq <| TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.ex <|
    TAlphaWff.neg (splitAlpha0001 x y z dv_x_y dv_x_z dv_y_z)

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
