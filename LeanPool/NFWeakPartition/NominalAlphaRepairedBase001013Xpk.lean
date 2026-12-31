/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NominalAlphaTransport
public import LeanPool.NFWeakPartition.WPPCompactSyntaxFVExplicitPart010
public import LeanPool.NFWeakPartition.FocusedFVPaths

/-! NF weak partition development: NominalAlphaRepairedBase001013Xpk. -/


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

/-! Shared variables, support facts, and alpha certificates for `nominalDfXpk`. -/


namespace XpkAlpha

/-- Bound variable `alphaDummy000` used by `nominalDfXpk`. -/
@[expose]
noncomputable def alphaDummy000 (A B : Class) : Var :=
  (freshVar ((A).fv ∪ (B).fv) 0)

/-- Bound variable `alphaDummy001` used by `nominalDfXpk`. -/
@[expose]
noncomputable def alphaDummy001 (A B : Class) : Var :=
  (freshVar ((A).fv ∪ (B).fv) 1)

/-- Bound variable `alphaDummy002` used by `nominalDfXpk`. -/
@[expose]
noncomputable def alphaDummy002 (A B : Class) : Var :=
  (freshVar ((A).fv ∪ (B).fv) 2)

/-- Bound variable `alphaDummy003` used by `nominalDfXpk`. -/
@[expose]
noncomputable def alphaDummy003 (A B : Class) : Var :=
  (freshVar (((synCcompl (synCsn (synCsn (Class.cv (alphaDummy001 A B)))))).fv ∪
    ((synCcompl (synCsn (synCpr (Class.cv (alphaDummy001 A B))
    (Class.cv (alphaDummy002 A B)))))).fv) 0)

/-- Bound variable `alphaDummy004` used by `nominalDfXpk`. -/
@[expose]
noncomputable def alphaDummy004 (y z : Var) : Var :=
  (freshVar (((synCcompl (synCsn (synCsn (Class.cv y))))).fv ∪
    ((synCcompl (synCsn (synCpr (Class.cv y) (Class.cv z))))).fv) 0)

/-- Bound variable `alphaDummy005` used by `nominalDfXpk`. -/
@[expose]
noncomputable def alphaDummy005 (A B : Class) : Var :=
  (freshVar (((synCsn (synCsn (Class.cv (alphaDummy001 A B))))).fv ∪
    ((synCsn (synCsn (Class.cv (alphaDummy001 A B))))).fv) 0)

/-- Bound variable `alphaDummy006` used by `nominalDfXpk`. -/
@[expose]
noncomputable def alphaDummy006 (y : Var) : Var :=
  (freshVar (((synCsn (synCsn (Class.cv y)))).fv ∪ ((synCsn (synCsn (Class.cv y)))).fv) 0)

/-- Bound variable `alphaDummy007` used by `nominalDfXpk`. -/
@[expose]
noncomputable def alphaDummy007 (A B : Class) : Var :=
  (freshVar (((synCsn (Class.cv (alphaDummy001 A B)))).fv) 0)

/-- Bound variable `alphaDummy008` used by `nominalDfXpk`. -/
@[expose]
noncomputable def alphaDummy008 (y : Var) : Var :=
  (freshVar (((synCsn (Class.cv y))).fv) 0)

/-- Bound variable `alphaDummy009` used by `nominalDfXpk`. -/
@[expose]
noncomputable def alphaDummy009 (A B : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy001 A B))).fv) 0)

/-- Bound variable `alphaDummy010` used by `nominalDfXpk`. -/
@[expose]
noncomputable def alphaDummy010 (y : Var) : Var :=
  (freshVar (((Class.cv y)).fv) 0)

/-- Bound variable `alphaDummy011` used by `nominalDfXpk`. -/
@[expose]
noncomputable def alphaDummy011 (A B : Class) : Var :=
  (freshVar (((synCsn (synCpr (Class.cv (alphaDummy001 A B)) (Class.cv (alphaDummy002 A B))))).fv ∪
    ((synCsn (synCpr (Class.cv (alphaDummy001 A B)) (Class.cv (alphaDummy002 A B))))).fv) 0)

/-- Bound variable `alphaDummy012` used by `nominalDfXpk`. -/
@[expose]
noncomputable def alphaDummy012 (y z : Var) : Var :=
  (freshVar (((synCsn (synCpr (Class.cv y) (Class.cv z)))).fv ∪ ((synCsn (synCpr (Class.cv y)
    (Class.cv z)))).fv) 0)

/-- Bound variable `alphaDummy013` used by `nominalDfXpk`. -/
@[expose]
noncomputable def alphaDummy013 (A B : Class) : Var :=
  (freshVar (((synCpr (Class.cv (alphaDummy001 A B)) (Class.cv (alphaDummy002 A B)))).fv) 0)

/-- Bound variable `alphaDummy014` used by `nominalDfXpk`. -/
@[expose]
noncomputable def alphaDummy014 (y z : Var) : Var :=
  (freshVar (((synCpr (Class.cv y) (Class.cv z))).fv) 0)

/-- Bound variable `alphaDummy015` used by `nominalDfXpk`. -/
@[expose]
noncomputable def alphaDummy015 (A B : Class) : Var :=
  (freshVar (((synCcompl (synCsn (Class.cv (alphaDummy001 A B))))).fv ∪
    ((synCcompl (synCsn (Class.cv (alphaDummy002 A B))))).fv) 0)

/-- Bound variable `alphaDummy016` used by `nominalDfXpk`. -/
@[expose]
noncomputable def alphaDummy016 (y z : Var) : Var :=
  (freshVar (((synCcompl (synCsn (Class.cv y)))).fv ∪ ((synCcompl (synCsn (Class.cv z)))).fv) 0)

/-- Bound variable `alphaDummy017` used by `nominalDfXpk`. -/
@[expose]
noncomputable def alphaDummy017 (A B : Class) : Var :=
  (freshVar (((synCsn (Class.cv (alphaDummy001 A B)))).fv ∪
    ((synCsn (Class.cv (alphaDummy001 A B)))).fv) 0)

/-- Bound variable `alphaDummy018` used by `nominalDfXpk`. -/
@[expose]
noncomputable def alphaDummy018 (y : Var) : Var :=
  (freshVar (((synCsn (Class.cv y))).fv ∪ ((synCsn (Class.cv y))).fv) 0)

/-- Bound variable `alphaDummy019` used by `nominalDfXpk`. -/
@[expose]
noncomputable def alphaDummy019 (A B : Class) : Var :=
  (freshVar (((synCsn (Class.cv (alphaDummy002 A B)))).fv ∪
    ((synCsn (Class.cv (alphaDummy002 A B)))).fv) 0)

/-- Bound variable `alphaDummy020` used by `nominalDfXpk`. -/
@[expose]
noncomputable def alphaDummy020 (z : Var) : Var :=
  (freshVar (((synCsn (Class.cv z))).fv ∪ ((synCsn (Class.cv z))).fv) 0)

/-- Bound variable `alphaDummy021` used by `nominalDfXpk`. -/
@[expose]
noncomputable def alphaDummy021 (A B : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy002 A B))).fv) 0)

/-- Bound variable `alphaDummy022` used by `nominalDfXpk`. -/
@[expose]
noncomputable def alphaDummy022 (z : Var) : Var :=
  (freshVar (((Class.cv z)).fv) 0)

theorem fresh_020 (A B : Class) : (alphaDummy000 A B) ∉ ((A).fv ∪ (B).fv) := by
  exact freshVar_not_mem ((A).fv ∪ (B).fv) 0

theorem fresh_021 (A B : Class) : (alphaDummy001 A B) ∉ ((A).fv ∪ (B).fv) := by
  exact freshVar_not_mem ((A).fv ∪ (B).fv) 1

theorem fresh_022 (A B : Class) : (alphaDummy002 A B) ∉ ((A).fv ∪ (B).fv) := by
  exact freshVar_not_mem ((A).fv ∪ (B).fv) 2

theorem support_part_0000 (A B : Class) :
    (alphaDummy001 A B) ∈ (((synCcompl (synCsn (synCsn (Class.cv (alphaDummy001 A B)))))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0000 (A B : Class) :
    (alphaDummy001 A B) ∈ (((synCcompl (synCsn (synCsn (Class.cv (alphaDummy001 A B)))))).fv ∪
      ((synCcompl (synCsn (synCpr (Class.cv (alphaDummy001 A B))
      (Class.cv (alphaDummy002 A B)))))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (synCsn
            (synCpr (Class.cv (alphaDummy001 A B)) (Class.cv (alphaDummy002 A B)))))).fv)
      (support_part_0000 A B))

theorem support_part_0001 (y : Var) : y ∈ (((synCcompl (synCsn (synCsn (Class.cv y))))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0001 (y z : Var) :
    y ∈ (((synCcompl (synCsn (synCsn (Class.cv y))))).fv ∪ ((synCcompl (synCsn (synCpr (Class.cv y)
      (Class.cv z))))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (synCsn (synCpr (Class.cv y) (Class.cv z))))).fv)
      (support_part_0001 y))

theorem support_part_0002 (A B : Class) :
    (alphaDummy001 A B) ∈ (((synCsn (synCsn (Class.cv (alphaDummy001 A B))))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0002 (A B : Class) :
    (alphaDummy001 A B) ∈ (((synCsn (synCsn (Class.cv (alphaDummy001 A B))))).fv ∪
      ((synCsn (synCsn (Class.cv (alphaDummy001 A B))))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (synCsn (Class.cv (alphaDummy001 A B))))).fv)
      (support_part_0002 A B))

theorem support_part_0003 (y : Var) : y ∈ (((synCsn (synCsn (Class.cv y)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0003 (y : Var) :
    y ∈ (((synCsn (synCsn (Class.cv y)))).fv ∪ ((synCsn (synCsn (Class.cv y)))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (synCsn (Class.cv y)))).fv) (support_part_0003 y))

theorem support_part_0004 (A B : Class) :
    (alphaDummy001 A B) ∈ (((synCsn (Class.cv (alphaDummy001 A B)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0004 (A B : Class) :
    (alphaDummy001 A B) ∈ (((synCsn (Class.cv (alphaDummy001 A B)))).fv) := by
  exact (support_part_0004 A B)

theorem support_part_0005 (y : Var) : y ∈ (((synCsn (Class.cv y))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0005 (y : Var) : y ∈ (((synCsn (Class.cv y))).fv) := by
  exact (support_part_0005 y)

theorem support_part_0006 (A B : Class) :
    (alphaDummy001 A B) ∈ (((Class.cv (alphaDummy001 A B))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0006 (A B : Class) :
    (alphaDummy001 A B) ∈ (((Class.cv (alphaDummy001 A B))).fv) := by
  exact (support_part_0006 A B)

theorem support_part_0007 (y : Var) : y ∈ (((Class.cv y)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0007 (y : Var) : y ∈ (((Class.cv y)).fv) := by
  exact (support_part_0007 y)

theorem support_part_0008 (A B : Class) :
    (alphaDummy001 A B) ∈ (((synCsn (synCpr (Class.cv (alphaDummy001 A B))
      (Class.cv (alphaDummy002 A B))))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr,
    fv_syn_csn, eq_self, true_or]

theorem support_mem_0008 (A B : Class) :
    (alphaDummy001 A B) ∈ (((synCsn (synCpr (Class.cv (alphaDummy001 A B))
      (Class.cv (alphaDummy002 A B))))).fv ∪ ((synCsn (synCpr (Class.cv (alphaDummy001 A B))
      (Class.cv (alphaDummy002 A B))))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCsn (synCpr (Class.cv (alphaDummy001 A B)) (Class.cv (alphaDummy002 A B))))).fv)
      (support_part_0008 A B))

theorem support_part_0009 (y z : Var) : y ∈ (((synCsn (synCpr (Class.cv y) (Class.cv z)))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr,
    fv_syn_csn, eq_self, true_or]

theorem support_mem_0009 (y z : Var) :
    y ∈ (((synCsn (synCpr (Class.cv y) (Class.cv z)))).fv ∪ ((synCsn (synCpr (Class.cv y)
      (Class.cv z)))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (synCpr (Class.cv y) (Class.cv z)))).fv)
      (support_part_0009 y z))

theorem support_part_0010 (A B : Class) :
    (alphaDummy001 A B) ∈ (((synCpr (Class.cv (alphaDummy001 A B))
      (Class.cv (alphaDummy002 A B)))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr, eq_self,
    true_or]

theorem support_mem_0010 (A B : Class) :
    (alphaDummy001 A B) ∈ (((synCpr (Class.cv (alphaDummy001 A B))
      (Class.cv (alphaDummy002 A B)))).fv) := by
  exact (support_part_0010 A B)

theorem support_part_0011 (y z : Var) : y ∈ (((synCpr (Class.cv y) (Class.cv z))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr, eq_self,
    true_or]

theorem support_mem_0011 (y z : Var) : y ∈ (((synCpr (Class.cv y) (Class.cv z))).fv) := by
  exact (support_part_0011 y z)

theorem support_part_0012 (A B : Class) :
    (alphaDummy001 A B) ∈ (((synCcompl (synCsn (Class.cv (alphaDummy001 A B))))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0012 (A B : Class) :
    (alphaDummy001 A B) ∈ (((synCcompl (synCsn (Class.cv (alphaDummy001 A B))))).fv ∪
      ((synCcompl (synCsn (Class.cv (alphaDummy002 A B))))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (synCsn (Class.cv (alphaDummy002 A B))))).fv)
      (support_part_0012 A B))

theorem support_part_0013 (y : Var) : y ∈ (((synCcompl (synCsn (Class.cv y)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0013 (y z : Var) :
    y ∈ (((synCcompl (synCsn (Class.cv y)))).fv ∪ ((synCcompl (synCsn (Class.cv z)))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (synCsn (Class.cv z)))).fv) (support_part_0013 y))

theorem support_part_0014 (A B : Class) :
    (alphaDummy001 A B) ∈ (((synCsn (Class.cv (alphaDummy001 A B)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0014 (A B : Class) :
    (alphaDummy001 A B) ∈ (((synCsn (Class.cv (alphaDummy001 A B)))).fv ∪
      ((synCsn (Class.cv (alphaDummy001 A B)))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (Class.cv (alphaDummy001 A B)))).fv) (support_part_0014 A B))

theorem support_part_0015 (y : Var) : y ∈ (((synCsn (Class.cv y))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0015 (y : Var) :
    y ∈ (((synCsn (Class.cv y))).fv ∪ ((synCsn (Class.cv y))).fv) := by
  exact (Finset.mem_union_left (((synCsn (Class.cv y))).fv) (support_part_0015 y))

theorem support_part_0016 (A B : Class) :
    (alphaDummy002 A B) ∈ (((synCcompl (synCsn (synCpr (Class.cv (alphaDummy001 A B))
      (Class.cv (alphaDummy002 A B)))))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_ccompl,
    fv_syn_cpr, fv_syn_csn, eq_self, or_true]

theorem support_mem_0016 (A B : Class) :
    (alphaDummy002 A B) ∈ (((synCcompl (synCsn (synCsn (Class.cv (alphaDummy001 A B)))))).fv ∪
      ((synCcompl (synCsn (synCpr (Class.cv (alphaDummy001 A B))
      (Class.cv (alphaDummy002 A B)))))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (synCsn (synCsn (Class.cv (alphaDummy001 A B)))))).fv)
      (support_part_0016 A B))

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

theorem support_part_0018 (A B : Class) :
    (alphaDummy002 A B) ∈ (((synCsn (synCpr (Class.cv (alphaDummy001 A B))
      (Class.cv (alphaDummy002 A B))))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr,
    fv_syn_csn, eq_self, or_true]

theorem support_mem_0018 (A B : Class) :
    (alphaDummy002 A B) ∈ (((synCsn (synCpr (Class.cv (alphaDummy001 A B))
      (Class.cv (alphaDummy002 A B))))).fv ∪ ((synCsn (synCpr (Class.cv (alphaDummy001 A B))
      (Class.cv (alphaDummy002 A B))))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCsn (synCpr (Class.cv (alphaDummy001 A B)) (Class.cv (alphaDummy002 A B))))).fv)
      (support_part_0018 A B))

theorem support_part_0019 (y z : Var) : z ∈ (((synCsn (synCpr (Class.cv y) (Class.cv z)))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr,
    fv_syn_csn, eq_self, or_true]

theorem support_mem_0019 (y z : Var) :
    z ∈ (((synCsn (synCpr (Class.cv y) (Class.cv z)))).fv ∪ ((synCsn (synCpr (Class.cv y)
      (Class.cv z)))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (synCpr (Class.cv y) (Class.cv z)))).fv)
      (support_part_0019 y z))

theorem support_part_0020 (A B : Class) :
    (alphaDummy002 A B) ∈ (((synCpr (Class.cv (alphaDummy001 A B))
      (Class.cv (alphaDummy002 A B)))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr, eq_self,
    or_true]

theorem support_mem_0020 (A B : Class) :
    (alphaDummy002 A B) ∈ (((synCpr (Class.cv (alphaDummy001 A B))
      (Class.cv (alphaDummy002 A B)))).fv) := by
  exact (support_part_0020 A B)

theorem support_part_0021 (y z : Var) : z ∈ (((synCpr (Class.cv y) (Class.cv z))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr, eq_self,
    or_true]

theorem support_mem_0021 (y z : Var) : z ∈ (((synCpr (Class.cv y) (Class.cv z))).fv) := by
  exact (support_part_0021 y z)

theorem support_part_0022 (A B : Class) :
    (alphaDummy002 A B) ∈ (((synCcompl (synCsn (Class.cv (alphaDummy002 A B))))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0022 (A B : Class) :
    (alphaDummy002 A B) ∈ (((synCcompl (synCsn (Class.cv (alphaDummy001 A B))))).fv ∪
      ((synCcompl (synCsn (Class.cv (alphaDummy002 A B))))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (synCsn (Class.cv (alphaDummy001 A B))))).fv)
      (support_part_0022 A B))

theorem support_part_0023 (z : Var) : z ∈ (((synCcompl (synCsn (Class.cv z)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0023 (y z : Var) :
    z ∈ (((synCcompl (synCsn (Class.cv y)))).fv ∪ ((synCcompl (synCsn (Class.cv z)))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (synCsn (Class.cv y)))).fv) (support_part_0023 z))

theorem support_part_0024 (A B : Class) :
    (alphaDummy002 A B) ∈ (((synCsn (Class.cv (alphaDummy002 A B)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0024 (A B : Class) :
    (alphaDummy002 A B) ∈ (((synCsn (Class.cv (alphaDummy002 A B)))).fv ∪
      ((synCsn (Class.cv (alphaDummy002 A B)))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (Class.cv (alphaDummy002 A B)))).fv) (support_part_0024 A B))

theorem support_part_0025 (z : Var) : z ∈ (((synCsn (Class.cv z))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0025 (z : Var) :
    z ∈ (((synCsn (Class.cv z))).fv ∪ ((synCsn (Class.cv z))).fv) := by
  exact (Finset.mem_union_left (((synCsn (Class.cv z))).fv) (support_part_0025 z))

theorem support_part_0026 (A B : Class) :
    (alphaDummy002 A B) ∈ (((Class.cv (alphaDummy002 A B))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0026 (A B : Class) :
    (alphaDummy002 A B) ∈ (((Class.cv (alphaDummy002 A B))).fv) := by
  exact (support_part_0026 A B)

theorem support_part_0027 (z : Var) : z ∈ (((Class.cv z)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0027 (z : Var) : z ∈ (((Class.cv z)).fv) := by
  exact (support_part_0027 z)

/-- Alpha certificate `splitAlpha0000` used by `nominalDfXpk`. -/
@[expose]
noncomputable def splitAlpha0000 (x y z : Var) (A B : Class) (dv_y_z : y ≠ z) :
    TAlphaWff [((alphaDummy015 A B), (alphaDummy016 y z)), ((alphaDummy013 A B),
      (alphaDummy014 y z)), ((alphaDummy011 A B), (alphaDummy012 y z)), ((alphaDummy003 A B),
      (alphaDummy004 y z)), ((alphaDummy002 A B), z), ((alphaDummy001 A B), y),
      ((alphaDummy000 A B), x)] (Wff.imp (Wff.classMem (Class.cv (alphaDummy015 A B))
      (synCcompl (synCsn (Class.cv (alphaDummy001 A B)))))
      (Wff.neg (Wff.classMem (Class.cv (alphaDummy015 A B))
      (synCcompl (synCsn (Class.cv (alphaDummy002 A B)))))))
      (Wff.imp (Wff.classMem (Class.cv (alphaDummy016 y z)) (synCcompl (synCsn (Class.cv y))))
      (Wff.neg (Wff.classMem (Class.cv (alphaDummy016 y z)) (synCcompl (synCsn (Class.cv z)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0006 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0007 y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0014 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0015 y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0012 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 y z) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0010 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0011 y z) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0008 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0009 y z) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0000 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0001 y z) 0)) <|
      TAlphaVar.there (freshVar_injective ((A).fv ∪ (B).fv) (by decide)) dv_y_z <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conjSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
  TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0026 A B) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0027 z) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0024 A B) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0025 z) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0022 A B) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0023 y z) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0020 A B) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0021 y z) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0018 A B) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0019 y z) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0016 A B) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0017 y z) 0)) <| TAlphaVar.here _ _ _

end XpkAlpha

open XpkAlpha

/-- Checked nominal proof certificate identified upstream as `nominal_df_xpk`. -/
@[expose]
noncomputable def nominalDfXpk (x : Var) (y : Var) (z : Var) (A : Class) (B : Class)
    (dv_A_x : x ∉ A.fv) (dv_A_y : y ∉ A.fv) (dv_A_z : z ∉ A.fv) (dv_B_x : x ∉ B.fv)
    (dv_B_y : y ∉ B.fv) (dv_B_z : z ∉ B.fv) (dv_x_y : x ≠ y) (dv_x_z : x ≠ z)
    (dv_y_z : y ≠ z) :
    Nominal.NPrf
      (.classEq (synCxpk A B) (.cab x (synWex y (synWex z
              (synWa (.classEq (.cv x) (synCopk (.cv y) (.cv z)))
                (synWa (.classMem (.cv y) A) (.classMem (.cv z) B))))))) :=
  by
  have fresh_020 := fresh_020 A B
  have fresh_021 := fresh_021 A B
  have fresh_022 := fresh_022 A B
  exact Nominal.alphaClassEq <| TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.ex <| TAlphaWff.conj
      (TAlphaWff.classEq
          (TAlphaClass.cv <|
            TAlphaVar.there (freshVar_injective ((A).fv ∪ (B).fv) (by decide)) dv_x_z <|
            TAlphaVar.there (freshVar_injective ((A).fv ∪ (B).fv) (by decide)) dv_x_y <|
            TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
          (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
            TAlphaWff.neg <| TAlphaWff.conjSelf <|
            TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
            TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
            TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
            TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0006 A B) 0))
              (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0007 y) 0)) <| TAlphaVar.there
              (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0004 A B) 0))
              (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0005 y) 0)) <| TAlphaVar.there
              (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0002 A B) 0))
              (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0003 y) 0)) <| TAlphaVar.there
              (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0000 A B) 0))
              (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0001 y z) 0)) <|
            TAlphaVar.there (freshVar_injective ((A).fv ∪ (B).fv) (by decide)) dv_y_z <|
            TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
        TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
        TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
        TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
        TAlphaWff.neg (TAlphaWff.neg (splitAlpha0000 x y z A B dv_y_z))) <| TAlphaWff.conj
      (TAlphaWff.classMem
          (TAlphaClass.cv <|
            TAlphaVar.there (freshVar_injective ((A).fv ∪ (B).fv) (by decide)) dv_y_z <|
            TAlphaVar.here _ _ _) <|
        TAlphaClass.reflOfFvFresh _ _
          (by
            intro a b h hne
            simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
            repeat' ((rcases h with ⟨rfl, rfl⟩))
            all_goals aesop)) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
    TAlphaClass.reflOfFvFresh _ _
      (by
        intro a b h hne
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
        repeat' ((rcases h with ⟨rfl, rfl⟩))
        all_goals aesop)

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
