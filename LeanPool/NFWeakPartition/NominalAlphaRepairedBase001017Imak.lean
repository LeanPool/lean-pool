/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NominalAlphaTransport
public import LeanPool.NFWeakPartition.WPPCompactSyntaxFVExplicitPart010
public import LeanPool.NFWeakPartition.FocusedFVPaths

/-! NF weak partition development: NominalAlphaRepairedBase001017Imak. -/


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

/-! Shared variables, support facts, and alpha certificates for `nominalDfImak`. -/


namespace ImakAlpha

/-- Bound variable `alphaDummy000` used by `nominalDfImak`. -/
@[expose]
noncomputable def alphaDummy000 (A B : Class) : Var :=
  (freshVar ((A).fv ∪ (B).fv) 0)

/-- Bound variable `alphaDummy001` used by `nominalDfImak`. -/
@[expose]
noncomputable def alphaDummy001 (A B : Class) : Var :=
  (freshVar ((A).fv ∪ (B).fv) 1)

/-- Bound variable `alphaDummy002` used by `nominalDfImak`. -/
@[expose]
noncomputable def alphaDummy002 (A B : Class) : Var :=
  (freshVar (((synCcompl (synCsn (synCsn (Class.cv (alphaDummy001 A B)))))).fv ∪
    ((synCcompl (synCsn (synCpr (Class.cv (alphaDummy001 A B))
    (Class.cv (alphaDummy000 A B)))))).fv) 0)

/-- Bound variable `alphaDummy003` used by `nominalDfImak`. -/
@[expose]
noncomputable def alphaDummy003 (x y : Var) : Var :=
  (freshVar (((synCcompl (synCsn (synCsn (Class.cv y))))).fv ∪
    ((synCcompl (synCsn (synCpr (Class.cv y) (Class.cv x))))).fv) 0)

/-- Bound variable `alphaDummy004` used by `nominalDfImak`. -/
@[expose]
noncomputable def alphaDummy004 (A B : Class) : Var :=
  (freshVar (((synCsn (synCsn (Class.cv (alphaDummy001 A B))))).fv ∪
    ((synCsn (synCsn (Class.cv (alphaDummy001 A B))))).fv) 0)

/-- Bound variable `alphaDummy005` used by `nominalDfImak`. -/
@[expose]
noncomputable def alphaDummy005 (y : Var) : Var :=
  (freshVar (((synCsn (synCsn (Class.cv y)))).fv ∪ ((synCsn (synCsn (Class.cv y)))).fv) 0)

/-- Bound variable `alphaDummy006` used by `nominalDfImak`. -/
@[expose]
noncomputable def alphaDummy006 (A B : Class) : Var :=
  (freshVar (((synCsn (Class.cv (alphaDummy001 A B)))).fv) 0)

/-- Bound variable `alphaDummy007` used by `nominalDfImak`. -/
@[expose]
noncomputable def alphaDummy007 (y : Var) : Var :=
  (freshVar (((synCsn (Class.cv y))).fv) 0)

/-- Bound variable `alphaDummy008` used by `nominalDfImak`. -/
@[expose]
noncomputable def alphaDummy008 (A B : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy001 A B))).fv) 0)

/-- Bound variable `alphaDummy009` used by `nominalDfImak`. -/
@[expose]
noncomputable def alphaDummy009 (y : Var) : Var :=
  (freshVar (((Class.cv y)).fv) 0)

/-- Bound variable `alphaDummy010` used by `nominalDfImak`. -/
@[expose]
noncomputable def alphaDummy010 (A B : Class) : Var :=
  (freshVar (((synCsn (synCpr (Class.cv (alphaDummy001 A B)) (Class.cv (alphaDummy000 A B))))).fv ∪
    ((synCsn (synCpr (Class.cv (alphaDummy001 A B)) (Class.cv (alphaDummy000 A B))))).fv) 0)

/-- Bound variable `alphaDummy011` used by `nominalDfImak`. -/
@[expose]
noncomputable def alphaDummy011 (x y : Var) : Var :=
  (freshVar (((synCsn (synCpr (Class.cv y) (Class.cv x)))).fv ∪ ((synCsn (synCpr (Class.cv y)
    (Class.cv x)))).fv) 0)

/-- Bound variable `alphaDummy012` used by `nominalDfImak`. -/
@[expose]
noncomputable def alphaDummy012 (A B : Class) : Var :=
  (freshVar (((synCpr (Class.cv (alphaDummy001 A B)) (Class.cv (alphaDummy000 A B)))).fv) 0)

/-- Bound variable `alphaDummy013` used by `nominalDfImak`. -/
@[expose]
noncomputable def alphaDummy013 (x y : Var) : Var :=
  (freshVar (((synCpr (Class.cv y) (Class.cv x))).fv) 0)

/-- Bound variable `alphaDummy014` used by `nominalDfImak`. -/
@[expose]
noncomputable def alphaDummy014 (A B : Class) : Var :=
  (freshVar (((synCcompl (synCsn (Class.cv (alphaDummy001 A B))))).fv ∪
    ((synCcompl (synCsn (Class.cv (alphaDummy000 A B))))).fv) 0)

/-- Bound variable `alphaDummy015` used by `nominalDfImak`. -/
@[expose]
noncomputable def alphaDummy015 (x y : Var) : Var :=
  (freshVar (((synCcompl (synCsn (Class.cv y)))).fv ∪ ((synCcompl (synCsn (Class.cv x)))).fv) 0)

/-- Bound variable `alphaDummy016` used by `nominalDfImak`. -/
@[expose]
noncomputable def alphaDummy016 (A B : Class) : Var :=
  (freshVar (((synCsn (Class.cv (alphaDummy001 A B)))).fv ∪
    ((synCsn (Class.cv (alphaDummy001 A B)))).fv) 0)

/-- Bound variable `alphaDummy017` used by `nominalDfImak`. -/
@[expose]
noncomputable def alphaDummy017 (y : Var) : Var :=
  (freshVar (((synCsn (Class.cv y))).fv ∪ ((synCsn (Class.cv y))).fv) 0)

/-- Bound variable `alphaDummy018` used by `nominalDfImak`. -/
@[expose]
noncomputable def alphaDummy018 (A B : Class) : Var :=
  (freshVar (((synCsn (Class.cv (alphaDummy000 A B)))).fv ∪
    ((synCsn (Class.cv (alphaDummy000 A B)))).fv) 0)

/-- Bound variable `alphaDummy019` used by `nominalDfImak`. -/
@[expose]
noncomputable def alphaDummy019 (x : Var) : Var :=
  (freshVar (((synCsn (Class.cv x))).fv ∪ ((synCsn (Class.cv x))).fv) 0)

/-- Bound variable `alphaDummy020` used by `nominalDfImak`. -/
@[expose]
noncomputable def alphaDummy020 (A B : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy000 A B))).fv) 0)

/-- Bound variable `alphaDummy021` used by `nominalDfImak`. -/
@[expose]
noncomputable def alphaDummy021 (x : Var) : Var :=
  (freshVar (((Class.cv x)).fv) 0)

theorem fresh_020 (A B : Class) : (alphaDummy000 A B) ∉ ((A).fv ∪ (B).fv) := by
  exact freshVar_not_mem ((A).fv ∪ (B).fv) 0

theorem fresh_021 (A B : Class) : (alphaDummy001 A B) ∉ ((A).fv ∪ (B).fv) := by
  exact freshVar_not_mem ((A).fv ∪ (B).fv) 1

theorem support_part_0000 (A B : Class) :
    (alphaDummy001 A B) ∈ (((synCcompl (synCsn (synCsn (Class.cv (alphaDummy001 A B)))))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0000 (A B : Class) :
    (alphaDummy001 A B) ∈ (((synCcompl (synCsn (synCsn (Class.cv (alphaDummy001 A B)))))).fv ∪
      ((synCcompl (synCsn (synCpr (Class.cv (alphaDummy001 A B))
      (Class.cv (alphaDummy000 A B)))))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (synCsn
            (synCpr (Class.cv (alphaDummy001 A B)) (Class.cv (alphaDummy000 A B)))))).fv)
      (support_part_0000 A B))

theorem support_part_0001 (y : Var) : y ∈ (((synCcompl (synCsn (synCsn (Class.cv y))))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0001 (x y : Var) :
    y ∈ (((synCcompl (synCsn (synCsn (Class.cv y))))).fv ∪ ((synCcompl (synCsn (synCpr (Class.cv y)
      (Class.cv x))))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (synCsn (synCpr (Class.cv y) (Class.cv x))))).fv)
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
      (Class.cv (alphaDummy000 A B))))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr,
    fv_syn_csn, eq_self, true_or]

theorem support_mem_0008 (A B : Class) :
    (alphaDummy001 A B) ∈ (((synCsn (synCpr (Class.cv (alphaDummy001 A B))
      (Class.cv (alphaDummy000 A B))))).fv ∪ ((synCsn (synCpr (Class.cv (alphaDummy001 A B))
      (Class.cv (alphaDummy000 A B))))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCsn (synCpr (Class.cv (alphaDummy001 A B)) (Class.cv (alphaDummy000 A B))))).fv)
      (support_part_0008 A B))

theorem support_part_0009 (x y : Var) : y ∈ (((synCsn (synCpr (Class.cv y) (Class.cv x)))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr,
    fv_syn_csn, eq_self, true_or]

theorem support_mem_0009 (x y : Var) :
    y ∈ (((synCsn (synCpr (Class.cv y) (Class.cv x)))).fv ∪ ((synCsn (synCpr (Class.cv y)
      (Class.cv x)))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (synCpr (Class.cv y) (Class.cv x)))).fv)
      (support_part_0009 x y))

theorem support_part_0010 (A B : Class) :
    (alphaDummy001 A B) ∈ (((synCpr (Class.cv (alphaDummy001 A B))
      (Class.cv (alphaDummy000 A B)))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr, eq_self,
    true_or]

theorem support_mem_0010 (A B : Class) :
    (alphaDummy001 A B) ∈ (((synCpr (Class.cv (alphaDummy001 A B))
      (Class.cv (alphaDummy000 A B)))).fv) := by
  exact (support_part_0010 A B)

theorem support_part_0011 (x y : Var) : y ∈ (((synCpr (Class.cv y) (Class.cv x))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr, eq_self,
    true_or]

theorem support_mem_0011 (x y : Var) : y ∈ (((synCpr (Class.cv y) (Class.cv x))).fv) := by
  exact (support_part_0011 x y)

theorem support_part_0012 (A B : Class) :
    (alphaDummy001 A B) ∈ (((synCcompl (synCsn (Class.cv (alphaDummy001 A B))))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0012 (A B : Class) :
    (alphaDummy001 A B) ∈ (((synCcompl (synCsn (Class.cv (alphaDummy001 A B))))).fv ∪
      ((synCcompl (synCsn (Class.cv (alphaDummy000 A B))))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (synCsn (Class.cv (alphaDummy000 A B))))).fv)
      (support_part_0012 A B))

theorem support_part_0013 (y : Var) : y ∈ (((synCcompl (synCsn (Class.cv y)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0013 (x y : Var) :
    y ∈ (((synCcompl (synCsn (Class.cv y)))).fv ∪ ((synCcompl (synCsn (Class.cv x)))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (synCsn (Class.cv x)))).fv) (support_part_0013 y))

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
    (alphaDummy000 A B) ∈ (((synCcompl (synCsn (synCpr (Class.cv (alphaDummy001 A B))
      (Class.cv (alphaDummy000 A B)))))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_ccompl,
    fv_syn_cpr, fv_syn_csn, eq_self, or_true]

theorem support_mem_0016 (A B : Class) :
    (alphaDummy000 A B) ∈ (((synCcompl (synCsn (synCsn (Class.cv (alphaDummy001 A B)))))).fv ∪
      ((synCcompl (synCsn (synCpr (Class.cv (alphaDummy001 A B))
      (Class.cv (alphaDummy000 A B)))))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (synCsn (synCsn (Class.cv (alphaDummy001 A B)))))).fv)
      (support_part_0016 A B))

theorem support_part_0017 (x y : Var) :
    x ∈ (((synCcompl (synCsn (synCpr (Class.cv y) (Class.cv x))))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_ccompl,
    fv_syn_cpr, fv_syn_csn, eq_self, or_true]

theorem support_mem_0017 (x y : Var) :
    x ∈ (((synCcompl (synCsn (synCsn (Class.cv y))))).fv ∪ ((synCcompl (synCsn (synCpr (Class.cv y)
      (Class.cv x))))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (synCsn (synCsn (Class.cv y))))).fv)
      (support_part_0017 x y))

theorem support_part_0018 (A B : Class) :
    (alphaDummy000 A B) ∈ (((synCsn (synCpr (Class.cv (alphaDummy001 A B))
      (Class.cv (alphaDummy000 A B))))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr,
    fv_syn_csn, eq_self, or_true]

theorem support_mem_0018 (A B : Class) :
    (alphaDummy000 A B) ∈ (((synCsn (synCpr (Class.cv (alphaDummy001 A B))
      (Class.cv (alphaDummy000 A B))))).fv ∪ ((synCsn (synCpr (Class.cv (alphaDummy001 A B))
      (Class.cv (alphaDummy000 A B))))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCsn (synCpr (Class.cv (alphaDummy001 A B)) (Class.cv (alphaDummy000 A B))))).fv)
      (support_part_0018 A B))

theorem support_part_0019 (x y : Var) : x ∈ (((synCsn (synCpr (Class.cv y) (Class.cv x)))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr,
    fv_syn_csn, eq_self, or_true]

theorem support_mem_0019 (x y : Var) :
    x ∈ (((synCsn (synCpr (Class.cv y) (Class.cv x)))).fv ∪ ((synCsn (synCpr (Class.cv y)
      (Class.cv x)))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (synCpr (Class.cv y) (Class.cv x)))).fv)
      (support_part_0019 x y))

theorem support_part_0020 (A B : Class) :
    (alphaDummy000 A B) ∈ (((synCpr (Class.cv (alphaDummy001 A B))
      (Class.cv (alphaDummy000 A B)))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr, eq_self,
    or_true]

theorem support_mem_0020 (A B : Class) :
    (alphaDummy000 A B) ∈ (((synCpr (Class.cv (alphaDummy001 A B))
      (Class.cv (alphaDummy000 A B)))).fv) := by
  exact (support_part_0020 A B)

theorem support_part_0021 (x y : Var) : x ∈ (((synCpr (Class.cv y) (Class.cv x))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr, eq_self,
    or_true]

theorem support_mem_0021 (x y : Var) : x ∈ (((synCpr (Class.cv y) (Class.cv x))).fv) := by
  exact (support_part_0021 x y)

theorem support_part_0022 (A B : Class) :
    (alphaDummy000 A B) ∈ (((synCcompl (synCsn (Class.cv (alphaDummy000 A B))))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0022 (A B : Class) :
    (alphaDummy000 A B) ∈ (((synCcompl (synCsn (Class.cv (alphaDummy001 A B))))).fv ∪
      ((synCcompl (synCsn (Class.cv (alphaDummy000 A B))))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (synCsn (Class.cv (alphaDummy001 A B))))).fv)
      (support_part_0022 A B))

theorem support_part_0023 (x : Var) : x ∈ (((synCcompl (synCsn (Class.cv x)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0023 (x y : Var) :
    x ∈ (((synCcompl (synCsn (Class.cv y)))).fv ∪ ((synCcompl (synCsn (Class.cv x)))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (synCsn (Class.cv y)))).fv) (support_part_0023 x))

theorem support_part_0024 (A B : Class) :
    (alphaDummy000 A B) ∈ (((synCsn (Class.cv (alphaDummy000 A B)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0024 (A B : Class) :
    (alphaDummy000 A B) ∈ (((synCsn (Class.cv (alphaDummy000 A B)))).fv ∪
      ((synCsn (Class.cv (alphaDummy000 A B)))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (Class.cv (alphaDummy000 A B)))).fv) (support_part_0024 A B))

theorem support_part_0025 (x : Var) : x ∈ (((synCsn (Class.cv x))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0025 (x : Var) :
    x ∈ (((synCsn (Class.cv x))).fv ∪ ((synCsn (Class.cv x))).fv) := by
  exact (Finset.mem_union_left (((synCsn (Class.cv x))).fv) (support_part_0025 x))

theorem support_part_0026 (A B : Class) :
    (alphaDummy000 A B) ∈ (((Class.cv (alphaDummy000 A B))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0026 (A B : Class) :
    (alphaDummy000 A B) ∈ (((Class.cv (alphaDummy000 A B))).fv) := by
  exact (support_part_0026 A B)

theorem support_part_0027 (x : Var) : x ∈ (((Class.cv x)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0027 (x : Var) : x ∈ (((Class.cv x)).fv) := by
  exact (support_part_0027 x)

/-- Alpha certificate `splitAlpha0000` used by `nominalDfImak`. -/
@[expose]
noncomputable def splitAlpha0000 (x y : Var) (A B : Class) (dv_x_y : x ≠ y) :
    TAlphaWff [((alphaDummy014 A B), (alphaDummy015 x y)), ((alphaDummy012 A B),
      (alphaDummy013 x y)), ((alphaDummy010 A B), (alphaDummy011 x y)), ((alphaDummy002 A B),
      (alphaDummy003 x y)), ((alphaDummy001 A B), y), ((alphaDummy000 A B), x)]
      (Wff.imp (Wff.classMem (Class.cv (alphaDummy014 A B))
      (synCcompl (synCsn (Class.cv (alphaDummy001 A B)))))
      (Wff.neg (Wff.classMem (Class.cv (alphaDummy014 A B))
      (synCcompl (synCsn (Class.cv (alphaDummy000 A B)))))))
      (Wff.imp (Wff.classMem (Class.cv (alphaDummy015 x y)) (synCcompl (synCsn (Class.cv y))))
      (Wff.neg (Wff.classMem (Class.cv (alphaDummy015 x y)) (synCcompl (synCsn (Class.cv x)))))) :=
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
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 x y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0010 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0011 x y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0008 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0009 x y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0000 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0001 x y) 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.neg <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
  TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
  TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0026 A B) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0027 x) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0024 A B) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0025 x) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0022 A B) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0023 x y) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0020 A B) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0021 x y) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0018 A B) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0019 x y) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0016 A B) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0017 x y) 0)) <|
  TAlphaVar.there (freshVar_injective ((A).fv ∪ (B).fv) (by decide)) dv_x_y (TAlphaVar.here _ _ _)

end ImakAlpha

open ImakAlpha

/-- Checked nominal proof certificate identified upstream as `nominal_df_imak`. -/
@[expose]
noncomputable def nominalDfImak (x : Var) (y : Var) (A : Class) (B : Class)
    (dv_A_x : x ∉ A.fv) (dv_A_y : y ∉ A.fv) (dv_B_x : x ∉ B.fv) (dv_B_y : y ∉ B.fv)
    (dv_x_y : x ≠ y) :
    Nominal.NPrf
      (.classEq (synCimak A B)
        (.cab x (synWrex y B (.classMem (synCopk (.cv y) (.cv x)) A)))) :=
  by
  have fresh_020 := fresh_020 A B
  have fresh_021 := fresh_021 A B
  exact Nominal.alphaClassEq <| TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
      (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
        TAlphaClass.reflOfFvFresh _ _
          (by
            intro a b h hne
            simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
            repeat' ((rcases h with ⟨rfl, rfl⟩))
            all_goals aesop)) <| TAlphaWff.classMem
      (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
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
              (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0001 x y) 0)) <| TAlphaVar.here _ _ _) <|
        TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
        TAlphaWff.neg <| TAlphaWff.conjSelf <|
        TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
        TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
        TAlphaWff.neg (TAlphaWff.neg (splitAlpha0000 x y A B dv_x_y))) <|
    TAlphaClass.reflOfFvFresh _ _
      (by
        intro a b h hne
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
        repeat' ((rcases h with ⟨rfl, rfl⟩))
        all_goals aesop)

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
