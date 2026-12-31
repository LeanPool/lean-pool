/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NominalAlphaTransport
public import LeanPool.NFWeakPartition.WPPCompactSyntaxFVExplicitPart010
public import LeanPool.NFWeakPartition.FocusedFVPaths

/-! NF weak partition development: NominalAlphaRepairedBase001042ImaReflected001. -/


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

/-! Shared variables, support facts, and alpha certificates for `nominalDfIma`. -/


namespace ImaAlpha

/-- Bound variable `alphaDummy000` used by `nominalDfIma`. -/
@[expose]
noncomputable def alphaDummy000 (A B : Class) : Var :=
  (freshVar ((A).fv ∪ (B).fv) 0)

/-- Bound variable `alphaDummy001` used by `nominalDfIma`. -/
@[expose]
noncomputable def alphaDummy001 (A B : Class) : Var :=
  (freshVar ((A).fv ∪ (B).fv) 1)

/-- Bound variable `alphaDummy002` used by `nominalDfIma`. -/
@[expose]
noncomputable def alphaDummy002 (A B : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy001 A B))).fv ∪ ((Class.cv (alphaDummy000 A B))).fv) 0)

/-- Bound variable `alphaDummy003` used by `nominalDfIma`. -/
@[expose]
noncomputable def alphaDummy003 (A B : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy001 A B))).fv ∪ ((Class.cv (alphaDummy000 A B))).fv) 1)

/-- Bound variable `alphaDummy004` used by `nominalDfIma`. -/
@[expose]
noncomputable def alphaDummy004 (x y : Var) : Var :=
  (freshVar (((Class.cv y)).fv ∪ ((Class.cv x)).fv) 0)

/-- Bound variable `alphaDummy005` used by `nominalDfIma`. -/
@[expose]
noncomputable def alphaDummy005 (x y : Var) : Var :=
  (freshVar (((Class.cv y)).fv ∪ ((Class.cv x)).fv) 1)

/-- Bound variable `alphaDummy006` used by `nominalDfIma`. -/
@[expose]
noncomputable def alphaDummy006 (A B : Class) : Var :=
  (freshVar (((synCcompl (Class.cab (alphaDummy002 A B) (synWrex (alphaDummy003 A B)
    (Class.cv (alphaDummy001 A B)) (Wff.classEq (Class.cv (alphaDummy002 A B))
    (synCphi (Class.cv (alphaDummy003 A B)))))))).fv ∪ ((synCcompl (Class.cab (alphaDummy002 A B)
    (synWrex (alphaDummy003 A B) (Class.cv (alphaDummy000 A B))
    (Wff.classEq (Class.cv (alphaDummy002 A B)) (synCun (synCphi (Class.cv (alphaDummy003 A B)))
    (synCsn (synC0c)))))))).fv) 0)

/-- Bound variable `alphaDummy007` used by `nominalDfIma`. -/
@[expose]
noncomputable def alphaDummy007 (x y : Var) : Var :=
  (freshVar (((synCcompl (Class.cab (alphaDummy004 x y) (synWrex (alphaDummy005 x y) (Class.cv y)
    (Wff.classEq (Class.cv (alphaDummy004 x y)) (synCphi (Class.cv (alphaDummy005 x y)))))))).fv ∪
    ((synCcompl (Class.cab (alphaDummy004 x y) (synWrex (alphaDummy005 x y) (Class.cv x)
    (Wff.classEq (Class.cv (alphaDummy004 x y)) (synCun (synCphi (Class.cv (alphaDummy005 x y)))
    (synCsn (synC0c)))))))).fv) 0)

/-- Bound variable `alphaDummy008` used by `nominalDfIma`. -/
@[expose]
noncomputable def alphaDummy008 (A B : Class) : Var :=
  (freshVar (((Class.cab (alphaDummy002 A B) (synWrex (alphaDummy003 A B)
    (Class.cv (alphaDummy001 A B)) (Wff.classEq (Class.cv (alphaDummy002 A B))
    (synCphi (Class.cv (alphaDummy003 A B))))))).fv ∪ ((Class.cab (alphaDummy002 A B)
    (synWrex (alphaDummy003 A B) (Class.cv (alphaDummy001 A B))
    (Wff.classEq (Class.cv (alphaDummy002 A B)) (synCphi (Class.cv (alphaDummy003 A B))))))).fv) 0)

/-- Bound variable `alphaDummy009` used by `nominalDfIma`. -/
@[expose]
noncomputable def alphaDummy009 (x y : Var) : Var :=
  (freshVar (((Class.cab (alphaDummy004 x y) (synWrex (alphaDummy005 x y) (Class.cv y)
    (Wff.classEq (Class.cv (alphaDummy004 x y)) (synCphi (Class.cv (alphaDummy005 x y))))))).fv ∪
    ((Class.cab (alphaDummy004 x y) (synWrex (alphaDummy005 x y) (Class.cv y)
    (Wff.classEq (Class.cv (alphaDummy004 x y)) (synCphi (Class.cv (alphaDummy005 x y))))))).fv) 0)

/-- Bound variable `alphaDummy010` used by `nominalDfIma`. -/
@[expose]
noncomputable def alphaDummy010 (A B : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy003 A B))).fv) 0)

/-- Bound variable `alphaDummy011` used by `nominalDfIma`. -/
@[expose]
noncomputable def alphaDummy011 (A B : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy003 A B))).fv) 1)

/-- Bound variable `alphaDummy012` used by `nominalDfIma`. -/
@[expose]
noncomputable def alphaDummy012 (x y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy005 x y))).fv) 0)

/-- Bound variable `alphaDummy013` used by `nominalDfIma`. -/
@[expose]
noncomputable def alphaDummy013 (x y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy005 x y))).fv) 1)

/-- Bound variable `alphaDummy014` used by `nominalDfIma`. -/
@[expose]
noncomputable def alphaDummy014 (A B : Class) : Var :=
  (freshVar (((Wff.classMem (Class.cv (alphaDummy010 A B)) (synCnnc))).fv ∪
    ((synCplc (Class.cv (alphaDummy010 A B)) (synC1c))).fv ∪ ((Class.cv (alphaDummy010 A B))).fv) 0)

/-- Bound variable `alphaDummy015` used by `nominalDfIma`. -/
@[expose]
noncomputable def alphaDummy015 (x y : Var) : Var :=
  (freshVar (((Wff.classMem (Class.cv (alphaDummy012 x y)) (synCnnc))).fv ∪
    ((synCplc (Class.cv (alphaDummy012 x y)) (synC1c))).fv ∪ ((Class.cv (alphaDummy012 x y))).fv) 0)

/-- Bound variable `alphaDummy016` used by `nominalDfIma`. -/
@[expose]
noncomputable def alphaDummy016 (A B : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy010 A B))).fv ∪ ((synC1c)).fv) 0)

/-- Bound variable `alphaDummy017` used by `nominalDfIma`. -/
@[expose]
noncomputable def alphaDummy017 (A B : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy010 A B))).fv ∪ ((synC1c)).fv) 1)

/-- Bound variable `alphaDummy018` used by `nominalDfIma`. -/
@[expose]
noncomputable def alphaDummy018 (A B : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy010 A B))).fv ∪ ((synC1c)).fv) 2)

/-- Bound variable `alphaDummy019` used by `nominalDfIma`. -/
@[expose]
noncomputable def alphaDummy019 (x y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy012 x y))).fv ∪ ((synC1c)).fv) 0)

/-- Bound variable `alphaDummy020` used by `nominalDfIma`. -/
@[expose]
noncomputable def alphaDummy020 (x y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy012 x y))).fv ∪ ((synC1c)).fv) 1)

/-- Bound variable `alphaDummy021` used by `nominalDfIma`. -/
@[expose]
noncomputable def alphaDummy021 (x y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy012 x y))).fv ∪ ((synC1c)).fv) 2)

/-- Bound variable `alphaDummy022` used by `nominalDfIma`. -/
@[expose]
noncomputable def alphaDummy022 (A B : Class) : Var :=
  (freshVar (((synCnin (Class.cv (alphaDummy017 A B)) (Class.cv (alphaDummy018 A B)))).fv ∪
    ((synCnin (Class.cv (alphaDummy017 A B)) (Class.cv (alphaDummy018 A B)))).fv) 0)

/-- Bound variable `alphaDummy023` used by `nominalDfIma`. -/
@[expose]
noncomputable def alphaDummy023 (x y : Var) : Var :=
  (freshVar (((synCnin (Class.cv (alphaDummy020 x y)) (Class.cv (alphaDummy021 x y)))).fv ∪
    ((synCnin (Class.cv (alphaDummy020 x y)) (Class.cv (alphaDummy021 x y)))).fv) 0)

/-- Bound variable `alphaDummy024` used by `nominalDfIma`. -/
@[expose]
noncomputable def alphaDummy024 (A B : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy017 A B))).fv ∪ ((Class.cv (alphaDummy018 A B))).fv) 0)

/-- Bound variable `alphaDummy025` used by `nominalDfIma`. -/
@[expose]
noncomputable def alphaDummy025 (x y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy020 x y))).fv ∪ ((Class.cv (alphaDummy021 x y))).fv) 0)

/-- Bound variable `alphaDummy026` used by `nominalDfIma`. -/
@[expose]
noncomputable def alphaDummy026 (A B : Class) : Var :=
  (freshVar (((synCcompl (Class.cv (alphaDummy017 A B)))).fv ∪
    ((synCcompl (Class.cv (alphaDummy018 A B)))).fv) 0)

/-- Bound variable `alphaDummy027` used by `nominalDfIma`. -/
@[expose]
noncomputable def alphaDummy027 (x y : Var) : Var :=
  (freshVar (((synCcompl (Class.cv (alphaDummy020 x y)))).fv ∪
    ((synCcompl (Class.cv (alphaDummy021 x y)))).fv) 0)

/-- Bound variable `alphaDummy028` used by `nominalDfIma`. -/
@[expose]
noncomputable def alphaDummy028 (A B : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy017 A B))).fv ∪ ((Class.cv (alphaDummy017 A B))).fv) 0)

/-- Bound variable `alphaDummy029` used by `nominalDfIma`. -/
@[expose]
noncomputable def alphaDummy029 (x y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy020 x y))).fv ∪ ((Class.cv (alphaDummy020 x y))).fv) 0)

/-- Bound variable `alphaDummy030` used by `nominalDfIma`. -/
@[expose]
noncomputable def alphaDummy030 (A B : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy018 A B))).fv ∪ ((Class.cv (alphaDummy018 A B))).fv) 0)

/-- Bound variable `alphaDummy031` used by `nominalDfIma`. -/
@[expose]
noncomputable def alphaDummy031 (x y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy021 x y))).fv ∪ ((Class.cv (alphaDummy021 x y))).fv) 0)

/-- Bound variable `alphaDummy032` used by `nominalDfIma`. -/
@[expose]
noncomputable def alphaDummy032 (A B : Class) : Var :=
  (freshVar (((Class.cab (alphaDummy002 A B) (synWrex (alphaDummy003 A B)
    (Class.cv (alphaDummy000 A B)) (Wff.classEq (Class.cv (alphaDummy002 A B))
    (synCun (synCphi (Class.cv (alphaDummy003 A B))) (synCsn (synC0c))))))).fv ∪
    ((Class.cab (alphaDummy002 A B) (synWrex (alphaDummy003 A B) (Class.cv (alphaDummy000 A B))
    (Wff.classEq (Class.cv (alphaDummy002 A B)) (synCun (synCphi (Class.cv (alphaDummy003 A B)))
    (synCsn (synC0c))))))).fv) 0)

/-- Bound variable `alphaDummy033` used by `nominalDfIma`. -/
@[expose]
noncomputable def alphaDummy033 (x y : Var) : Var :=
  (freshVar (((Class.cab (alphaDummy004 x y) (synWrex (alphaDummy005 x y) (Class.cv x)
    (Wff.classEq (Class.cv (alphaDummy004 x y)) (synCun (synCphi (Class.cv (alphaDummy005 x y)))
    (synCsn (synC0c))))))).fv ∪ ((Class.cab (alphaDummy004 x y) (synWrex (alphaDummy005 x y)
    (Class.cv x) (Wff.classEq (Class.cv (alphaDummy004 x y))
    (synCun (synCphi (Class.cv (alphaDummy005 x y))) (synCsn (synC0c))))))).fv) 0)

/-- Bound variable `alphaDummy034` used by `nominalDfIma`. -/
@[expose]
noncomputable def alphaDummy034 (A B : Class) : Var :=
  (freshVar (((synCcompl (synCphi (Class.cv (alphaDummy003 A B))))).fv ∪
    ((synCcompl (synCsn (synC0c)))).fv) 0)

/-- Bound variable `alphaDummy035` used by `nominalDfIma`. -/
@[expose]
noncomputable def alphaDummy035 (x y : Var) : Var :=
  (freshVar (((synCcompl (synCphi (Class.cv (alphaDummy005 x y))))).fv ∪
    ((synCcompl (synCsn (synC0c)))).fv) 0)

/-- Bound variable `alphaDummy036` used by `nominalDfIma`. -/
@[expose]
noncomputable def alphaDummy036 (A B : Class) : Var :=
  (freshVar (((synCphi (Class.cv (alphaDummy003 A B)))).fv ∪
    ((synCphi (Class.cv (alphaDummy003 A B)))).fv) 0)

/-- Bound variable `alphaDummy037` used by `nominalDfIma`. -/
@[expose]
noncomputable def alphaDummy037 (x y : Var) : Var :=
  (freshVar (((synCphi (Class.cv (alphaDummy005 x y)))).fv ∪
    ((synCphi (Class.cv (alphaDummy005 x y)))).fv) 0)

theorem fresh_046 (A B : Class) : (alphaDummy000 A B) ∉ ((A).fv ∪ (B).fv) := by
  exact freshVar_not_mem ((A).fv ∪ (B).fv) 0

theorem fresh_047 (A B : Class) : (alphaDummy001 A B) ∉ ((A).fv ∪ (B).fv) := by
  exact freshVar_not_mem ((A).fv ∪ (B).fv) 1

theorem support_mem_0000 (A B : Class) :
    (alphaDummy001 A B) ∈ (((Class.cv (alphaDummy001 A B))).fv ∪
      ((Class.cv (alphaDummy000 A B))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0001 (A B : Class) :
    (alphaDummy001 A B) ∈ (((synCcompl (Class.cab (alphaDummy002 A B) (synWrex (alphaDummy003 A B)
      (Class.cv (alphaDummy001 A B)) (Wff.classEq (Class.cv (alphaDummy002 A B))
      (synCphi (Class.cv (alphaDummy003 A B)))))))).fv ∪ ((synCcompl (Class.cab (alphaDummy002 A B)
      (synWrex (alphaDummy003 A B) (Class.cv (alphaDummy000 A B))
      (Wff.classEq (Class.cv (alphaDummy002 A B)) (synCun (synCphi (Class.cv (alphaDummy003 A B)))
      (synCsn (synC0c)))))))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_ccompl]
  rw [fv_class_cab]
  with_reducible rw [Finset.mem_erase]
  constructor
  · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0000 A B) 0))
  · rw [fv_syn_wrex]
    with_reducible rw [Finset.mem_union]
    left
    with_reducible rw [Finset.mem_erase]
    constructor
    · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0000 A B) 1))
    · rw [fv_class_cv]
      exact Finset.mem_singleton_self _

theorem support_mem_0002 (x y : Var) : y ∈ (((Class.cv y)).fv ∪ ((Class.cv x)).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0003 (x y : Var) :
    y ∈ (((synCcompl (Class.cab (alphaDummy004 x y) (synWrex (alphaDummy005 x y) (Class.cv y)
      (Wff.classEq (Class.cv (alphaDummy004 x y)) (synCphi (Class.cv (alphaDummy005 x y)))))))).fv ∪
      ((synCcompl (Class.cab (alphaDummy004 x y) (synWrex (alphaDummy005 x y) (Class.cv x)
      (Wff.classEq (Class.cv (alphaDummy004 x y)) (synCun (synCphi (Class.cv (alphaDummy005 x y)))
      (synCsn (synC0c)))))))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_ccompl]
  rw [fv_class_cab]
  with_reducible rw [Finset.mem_erase]
  constructor
  · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0002 x y) 0))
  · rw [fv_syn_wrex]
    with_reducible rw [Finset.mem_union]
    left
    with_reducible rw [Finset.mem_erase]
    constructor
    · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0002 x y) 1))
    · rw [fv_class_cv]
      exact Finset.mem_singleton_self _

theorem support_mem_0004 (A B : Class) :
    (alphaDummy001 A B) ∈ (((Class.cab (alphaDummy002 A B) (synWrex (alphaDummy003 A B)
      (Class.cv (alphaDummy001 A B)) (Wff.classEq (Class.cv (alphaDummy002 A B))
      (synCphi (Class.cv (alphaDummy003 A B))))))).fv ∪ ((Class.cab (alphaDummy002 A B)
      (synWrex (alphaDummy003 A B) (Class.cv (alphaDummy001 A B))
      (Wff.classEq (Class.cv (alphaDummy002 A B)) (synCphi (Class.cv (alphaDummy003 A B))))))).fv)
      := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cab]
  with_reducible rw [Finset.mem_erase]
  constructor
  · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0000 A B) 0))
  · rw [fv_syn_wrex]
    with_reducible rw [Finset.mem_union]
    left
    with_reducible rw [Finset.mem_erase]
    constructor
    · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0000 A B) 1))
    · rw [fv_class_cv]
      exact Finset.mem_singleton_self _

theorem support_mem_0005 (x y : Var) :
    y ∈ (((Class.cab (alphaDummy004 x y) (synWrex (alphaDummy005 x y) (Class.cv y)
      (Wff.classEq (Class.cv (alphaDummy004 x y)) (synCphi (Class.cv (alphaDummy005 x y))))))).fv ∪
      ((Class.cab (alphaDummy004 x y) (synWrex (alphaDummy005 x y) (Class.cv y)
      (Wff.classEq (Class.cv (alphaDummy004 x y)) (synCphi (Class.cv (alphaDummy005 x y))))))).fv)
      := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cab]
  with_reducible rw [Finset.mem_erase]
  constructor
  · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0002 x y) 0))
  · rw [fv_syn_wrex]
    with_reducible rw [Finset.mem_union]
    left
    with_reducible rw [Finset.mem_erase]
    constructor
    · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0002 x y) 1))
    · rw [fv_class_cv]
      exact Finset.mem_singleton_self _

theorem support_mem_0006 (A B : Class) :
    (alphaDummy003 A B) ∈ (((Class.cv (alphaDummy003 A B))).fv) := by
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0007 (x y : Var) :
    (alphaDummy005 x y) ∈ (((Class.cv (alphaDummy005 x y))).fv) := by
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0008 (A B : Class) :
    (alphaDummy010 A B) ∈ (((Wff.classMem (Class.cv (alphaDummy010 A B)) (synCnnc))).fv ∪
      ((synCplc (Class.cv (alphaDummy010 A B)) (synC1c))).fv ∪ ((Class.cv (alphaDummy010 A B))).fv)
      := by
  with_reducible rw [Finset.mem_union]
  left
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_wff_classMem]
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0009 (x y : Var) :
    (alphaDummy012 x y) ∈ (((Wff.classMem (Class.cv (alphaDummy012 x y)) (synCnnc))).fv ∪
      ((synCplc (Class.cv (alphaDummy012 x y)) (synC1c))).fv ∪ ((Class.cv (alphaDummy012 x y))).fv)
      := by
  with_reducible rw [Finset.mem_union]
  left
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_wff_classMem]
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0010 (A B : Class) :
    (alphaDummy010 A B) ∈ (((Class.cv (alphaDummy010 A B))).fv ∪ ((synC1c)).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0011 (x y : Var) :
    (alphaDummy012 x y) ∈ (((Class.cv (alphaDummy012 x y))).fv ∪ ((synC1c)).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0012 (A B : Class) :
    (alphaDummy017 A B) ∈ (((synCnin (Class.cv (alphaDummy017 A B))
      (Class.cv (alphaDummy018 A B)))).fv ∪ ((synCnin (Class.cv (alphaDummy017 A B))
      (Class.cv (alphaDummy018 A B)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_cnin]
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0013 (x y : Var) :
    (alphaDummy020 x y) ∈ (((synCnin (Class.cv (alphaDummy020 x y))
      (Class.cv (alphaDummy021 x y)))).fv ∪ ((synCnin (Class.cv (alphaDummy020 x y))
      (Class.cv (alphaDummy021 x y)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_cnin]
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0014 (A B : Class) :
    (alphaDummy017 A B) ∈ (((Class.cv (alphaDummy017 A B))).fv ∪
      ((Class.cv (alphaDummy018 A B))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0015 (x y : Var) :
    (alphaDummy020 x y) ∈ (((Class.cv (alphaDummy020 x y))).fv ∪
      ((Class.cv (alphaDummy021 x y))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0016 (A B : Class) :
    (alphaDummy018 A B) ∈ (((synCnin (Class.cv (alphaDummy017 A B))
      (Class.cv (alphaDummy018 A B)))).fv ∪ ((synCnin (Class.cv (alphaDummy017 A B))
      (Class.cv (alphaDummy018 A B)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_cnin]
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0017 (x y : Var) :
    (alphaDummy021 x y) ∈ (((synCnin (Class.cv (alphaDummy020 x y))
      (Class.cv (alphaDummy021 x y)))).fv ∪ ((synCnin (Class.cv (alphaDummy020 x y))
      (Class.cv (alphaDummy021 x y)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_cnin]
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0018 (A B : Class) :
    (alphaDummy018 A B) ∈ (((Class.cv (alphaDummy017 A B))).fv ∪
      ((Class.cv (alphaDummy018 A B))).fv) := by
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0019 (x y : Var) :
    (alphaDummy021 x y) ∈ (((Class.cv (alphaDummy020 x y))).fv ∪
      ((Class.cv (alphaDummy021 x y))).fv) := by
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0020 (A B : Class) :
    (alphaDummy017 A B) ∈ (((synCcompl (Class.cv (alphaDummy017 A B)))).fv ∪
      ((synCcompl (Class.cv (alphaDummy018 A B)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_ccompl]
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0021 (x y : Var) :
    (alphaDummy020 x y) ∈ (((synCcompl (Class.cv (alphaDummy020 x y)))).fv ∪
      ((synCcompl (Class.cv (alphaDummy021 x y)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_ccompl]
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0022 (A B : Class) :
    (alphaDummy017 A B) ∈ (((Class.cv (alphaDummy017 A B))).fv ∪
      ((Class.cv (alphaDummy017 A B))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0023 (x y : Var) :
    (alphaDummy020 x y) ∈ (((Class.cv (alphaDummy020 x y))).fv ∪
      ((Class.cv (alphaDummy020 x y))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0024 (A B : Class) :
    (alphaDummy018 A B) ∈ (((synCcompl (Class.cv (alphaDummy017 A B)))).fv ∪
      ((synCcompl (Class.cv (alphaDummy018 A B)))).fv) := by
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_syn_ccompl]
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0025 (x y : Var) :
    (alphaDummy021 x y) ∈ (((synCcompl (Class.cv (alphaDummy020 x y)))).fv ∪
      ((synCcompl (Class.cv (alphaDummy021 x y)))).fv) := by
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_syn_ccompl]
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0026 (A B : Class) :
    (alphaDummy018 A B) ∈ (((Class.cv (alphaDummy018 A B))).fv ∪
      ((Class.cv (alphaDummy018 A B))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0027 (x y : Var) :
    (alphaDummy021 x y) ∈ (((Class.cv (alphaDummy021 x y))).fv ∪
      ((Class.cv (alphaDummy021 x y))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0028 (A B : Class) :
    (alphaDummy000 A B) ∈ (((Class.cv (alphaDummy001 A B))).fv ∪
      ((Class.cv (alphaDummy000 A B))).fv) := by
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0029 (A B : Class) :
    (alphaDummy000 A B) ∈ (((synCcompl (Class.cab (alphaDummy002 A B) (synWrex (alphaDummy003 A B)
      (Class.cv (alphaDummy001 A B)) (Wff.classEq (Class.cv (alphaDummy002 A B))
      (synCphi (Class.cv (alphaDummy003 A B)))))))).fv ∪ ((synCcompl (Class.cab (alphaDummy002 A B)
      (synWrex (alphaDummy003 A B) (Class.cv (alphaDummy000 A B))
      (Wff.classEq (Class.cv (alphaDummy002 A B)) (synCun (synCphi (Class.cv (alphaDummy003 A B)))
      (synCsn (synC0c)))))))).fv) := by
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_syn_ccompl]
  rw [fv_class_cab]
  with_reducible rw [Finset.mem_erase]
  constructor
  · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0028 A B) 0))
  · rw [fv_syn_wrex]
    with_reducible rw [Finset.mem_union]
    left
    with_reducible rw [Finset.mem_erase]
    constructor
    · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0028 A B) 1))
    · rw [fv_class_cv]
      exact Finset.mem_singleton_self _

theorem support_mem_0030 (x y : Var) : x ∈ (((Class.cv y)).fv ∪ ((Class.cv x)).fv) := by
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0031 (x y : Var) :
    x ∈ (((synCcompl (Class.cab (alphaDummy004 x y) (synWrex (alphaDummy005 x y) (Class.cv y)
      (Wff.classEq (Class.cv (alphaDummy004 x y)) (synCphi (Class.cv (alphaDummy005 x y)))))))).fv ∪
      ((synCcompl (Class.cab (alphaDummy004 x y) (synWrex (alphaDummy005 x y) (Class.cv x)
      (Wff.classEq (Class.cv (alphaDummy004 x y)) (synCun (synCphi (Class.cv (alphaDummy005 x y)))
      (synCsn (synC0c)))))))).fv) := by
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_syn_ccompl]
  rw [fv_class_cab]
  with_reducible rw [Finset.mem_erase]
  constructor
  · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0030 x y) 0))
  · rw [fv_syn_wrex]
    with_reducible rw [Finset.mem_union]
    left
    with_reducible rw [Finset.mem_erase]
    constructor
    · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0030 x y) 1))
    · rw [fv_class_cv]
      exact Finset.mem_singleton_self _

theorem support_mem_0032 (A B : Class) :
    (alphaDummy000 A B) ∈ (((Class.cab (alphaDummy002 A B) (synWrex (alphaDummy003 A B)
      (Class.cv (alphaDummy000 A B)) (Wff.classEq (Class.cv (alphaDummy002 A B))
      (synCun (synCphi (Class.cv (alphaDummy003 A B))) (synCsn (synC0c))))))).fv ∪
      ((Class.cab (alphaDummy002 A B) (synWrex (alphaDummy003 A B) (Class.cv (alphaDummy000 A B))
      (Wff.classEq (Class.cv (alphaDummy002 A B)) (synCun (synCphi (Class.cv (alphaDummy003 A B)))
      (synCsn (synC0c))))))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cab]
  with_reducible rw [Finset.mem_erase]
  constructor
  · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0028 A B) 0))
  · rw [fv_syn_wrex]
    with_reducible rw [Finset.mem_union]
    left
    with_reducible rw [Finset.mem_erase]
    constructor
    · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0028 A B) 1))
    · rw [fv_class_cv]
      exact Finset.mem_singleton_self _

theorem support_mem_0033 (x y : Var) :
    x ∈ (((Class.cab (alphaDummy004 x y) (synWrex (alphaDummy005 x y) (Class.cv x)
      (Wff.classEq (Class.cv (alphaDummy004 x y)) (synCun (synCphi (Class.cv (alphaDummy005 x y)))
      (synCsn (synC0c))))))).fv ∪ ((Class.cab (alphaDummy004 x y) (synWrex (alphaDummy005 x y)
      (Class.cv x) (Wff.classEq (Class.cv (alphaDummy004 x y))
      (synCun (synCphi (Class.cv (alphaDummy005 x y))) (synCsn (synC0c))))))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cab]
  with_reducible rw [Finset.mem_erase]
  constructor
  · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0030 x y) 0))
  · rw [fv_syn_wrex]
    with_reducible rw [Finset.mem_union]
    left
    with_reducible rw [Finset.mem_erase]
    constructor
    · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0030 x y) 1))
    · rw [fv_class_cv]
      exact Finset.mem_singleton_self _

theorem support_mem_0034 (A B : Class) :
    (alphaDummy003 A B) ∈ (((synCcompl (synCphi (Class.cv (alphaDummy003 A B))))).fv ∪
      ((synCcompl (synCsn (synC0c)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_ccompl]
  rw [fv_syn_cphi]
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0035 (x y : Var) :
    (alphaDummy005 x y) ∈ (((synCcompl (synCphi (Class.cv (alphaDummy005 x y))))).fv ∪
      ((synCcompl (synCsn (synC0c)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_ccompl]
  rw [fv_syn_cphi]
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0036 (A B : Class) :
    (alphaDummy003 A B) ∈ (((synCphi (Class.cv (alphaDummy003 A B)))).fv ∪
      ((synCphi (Class.cv (alphaDummy003 A B)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_cphi]
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0037 (x y : Var) :
    (alphaDummy005 x y) ∈ (((synCphi (Class.cv (alphaDummy005 x y)))).fv ∪
      ((synCphi (Class.cv (alphaDummy005 x y)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_cphi]
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem focused_notmem_0000 (A B : Class) : (alphaDummy000 A B) ∉ B.fv := by
  change freshVar ((A).fv ∪ (B).fv) 0 ∉ B.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0
      (fun u hu => Finset.mem_union_right _ (hu))

theorem wpp_notmem_0000 (A B : Class) : (alphaDummy000 A B) ∉ (B).fv := by
  exact (focused_notmem_0000 A B)

theorem wpp_notmem_0001 (x : Var) (B : Class) (dv_B_x : x ∉ B.fv) : x ∉ (B).fv := by
  exact dv_B_x

theorem focused_notmem_0001 (A B : Class) : (alphaDummy001 A B) ∉ B.fv := by
  change freshVar ((A).fv ∪ (B).fv) 1 ∉ B.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 1
      (fun u hu => Finset.mem_union_right _ (hu))

theorem wpp_notmem_0002 (A B : Class) : (alphaDummy001 A B) ∉ (B).fv := by
  exact (focused_notmem_0001 A B)

theorem wpp_notmem_0003 (y : Var) (B : Class) (dv_B_y : y ∉ B.fv) : y ∉ (B).fv := by
  exact dv_B_y

/-- Reflexivity certificate `wpp_refl_0000` used by `nominalDfIma`. -/
@[expose]
noncomputable def wppRefl0000 (x y : Var) (A B : Class) (dv_B_x : x ∉ B.fv) (dv_B_y : y ∉ B.fv) :
    TReflOn [((alphaDummy001 A B), y), ((alphaDummy000 A B), x)] (B).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0002 A B)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0003 y B dv_B_y)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0000 A B)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0001 x B dv_B_x)) (h_eq ▸ hu)) (TAlphaVar.free (by simp) (by
            simp))))

theorem wpp_notmem_0004 (A B : Class) : (alphaDummy000 A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0005 (x : Var) : x ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0006 (A B : Class) : (alphaDummy001 A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0007 (y : Var) : y ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0008 (A B : Class) : (alphaDummy006 A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0009 (x y : Var) : (alphaDummy007 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0010 (A B : Class) : (alphaDummy008 A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0011 (x y : Var) : (alphaDummy009 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0012 (A B : Class) : (alphaDummy002 A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0013 (x y : Var) : (alphaDummy004 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0014 (A B : Class) : (alphaDummy003 A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0015 (x y : Var) : (alphaDummy005 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0016 (A B : Class) : (alphaDummy011 A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0017 (x y : Var) : (alphaDummy013 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0018 (A B : Class) : (alphaDummy010 A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0019 (x y : Var) : (alphaDummy012 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0020 (A B : Class) : (alphaDummy014 A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0021 (x y : Var) : (alphaDummy015 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0022 (A B : Class) : (alphaDummy016 A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0023 (x y : Var) : (alphaDummy019 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0024 (A B : Class) : (alphaDummy017 A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0025 (x y : Var) : (alphaDummy020 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0026 (A B : Class) : (alphaDummy018 A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0027 (x y : Var) : (alphaDummy021 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0001` used by `nominalDfIma`. -/
@[expose]
noncomputable def wppRefl0001 (x y : Var) (A B : Class) :
    TReflOn [((alphaDummy018 A B), (alphaDummy021 x y)), ((alphaDummy017 A B), (alphaDummy020 x y)),
      ((alphaDummy016 A B), (alphaDummy019 x y)), ((alphaDummy014 A B), (alphaDummy015 x y)),
      ((alphaDummy010 A B), (alphaDummy012 x y)), ((alphaDummy011 A B), (alphaDummy013 x y)),
      ((alphaDummy003 A B), (alphaDummy005 x y)), ((alphaDummy002 A B), (alphaDummy004 x y)),
      ((alphaDummy008 A B), (alphaDummy009 x y)), ((alphaDummy006 A B), (alphaDummy007 x y)),
      ((alphaDummy001 A B), y), ((alphaDummy000 A B), x)] ((synC1c)).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0026 A B)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0027 x y)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0024 A B)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0025 x y)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0022 A B)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0023 x y)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0020 A B)) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0021 x y)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0018 A B)) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0019 x y)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => ((wpp_notmem_0016 A B)) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0017 x y)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => ((wpp_notmem_0014 A B)) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0015 x y)) (h_eq ▸ hu))
                  (TAlphaVar.there (fun h_eq => ((wpp_notmem_0012 A B)) (h_eq ▸ hu))
                    (fun h_eq => ((wpp_notmem_0013 x y)) (h_eq ▸ hu))
                    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0010 A B)) (h_eq ▸ hu))
                      (fun h_eq => ((wpp_notmem_0011 x y)) (h_eq ▸ hu))
                      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0008 A B)) (h_eq ▸ hu))
                        (fun h_eq => ((wpp_notmem_0009 x y)) (h_eq ▸ hu))
                        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0006 A B)) (h_eq ▸ hu))
                          (fun h_eq => ((wpp_notmem_0007 y)) (h_eq ▸ hu))
                          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0004 A B)) (h_eq ▸ hu))
                            (fun h_eq => ((wpp_notmem_0005 x)) (h_eq ▸ hu))
                            (TAlphaVar.free (by simp) (by simp))))))))))))))

theorem wpp_notmem_0028 (A B : Class) : (alphaDummy000 A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0029 (x : Var) : x ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0030 (A B : Class) : (alphaDummy001 A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0031 (y : Var) : y ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0032 (A B : Class) : (alphaDummy006 A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0033 (x y : Var) : (alphaDummy007 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0034 (A B : Class) : (alphaDummy008 A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0035 (x y : Var) : (alphaDummy009 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0036 (A B : Class) : (alphaDummy002 A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0037 (x y : Var) : (alphaDummy004 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0038 (A B : Class) : (alphaDummy003 A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0039 (x y : Var) : (alphaDummy005 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0040 (A B : Class) : (alphaDummy011 A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0041 (x y : Var) : (alphaDummy013 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0042 (A B : Class) : (alphaDummy010 A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0043 (x y : Var) : (alphaDummy012 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0044 (A B : Class) : (alphaDummy014 A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0045 (x y : Var) : (alphaDummy015 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0046 (A B : Class) : (alphaDummy016 A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0047 (x y : Var) : (alphaDummy019 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0048 (A B : Class) : (alphaDummy017 A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0049 (x y : Var) : (alphaDummy020 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0050 (A B : Class) : (alphaDummy018 A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0051 (x y : Var) : (alphaDummy021 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0002` used by `nominalDfIma`. -/
@[expose]
noncomputable def wppRefl0002 (x y : Var) (A B : Class) :
    TReflOn [((alphaDummy018 A B), (alphaDummy021 x y)), ((alphaDummy017 A B), (alphaDummy020 x y)),
      ((alphaDummy016 A B), (alphaDummy019 x y)), ((alphaDummy014 A B), (alphaDummy015 x y)),
      ((alphaDummy010 A B), (alphaDummy012 x y)), ((alphaDummy011 A B), (alphaDummy013 x y)),
      ((alphaDummy003 A B), (alphaDummy005 x y)), ((alphaDummy002 A B), (alphaDummy004 x y)),
      ((alphaDummy008 A B), (alphaDummy009 x y)), ((alphaDummy006 A B), (alphaDummy007 x y)),
      ((alphaDummy001 A B), y), ((alphaDummy000 A B), x)] ((synC0)).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0050 A B)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0051 x y)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0048 A B)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0049 x y)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0046 A B)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0047 x y)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0044 A B)) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0045 x y)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0042 A B)) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0043 x y)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => ((wpp_notmem_0040 A B)) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0041 x y)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => ((wpp_notmem_0038 A B)) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0039 x y)) (h_eq ▸ hu))
                  (TAlphaVar.there (fun h_eq => ((wpp_notmem_0036 A B)) (h_eq ▸ hu))
                    (fun h_eq => ((wpp_notmem_0037 x y)) (h_eq ▸ hu))
                    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0034 A B)) (h_eq ▸ hu))
                      (fun h_eq => ((wpp_notmem_0035 x y)) (h_eq ▸ hu))
                      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0032 A B)) (h_eq ▸ hu))
                        (fun h_eq => ((wpp_notmem_0033 x y)) (h_eq ▸ hu))
                        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0030 A B)) (h_eq ▸ hu))
                          (fun h_eq => ((wpp_notmem_0031 y)) (h_eq ▸ hu))
                          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0028 A B)) (h_eq ▸ hu))
                            (fun h_eq => ((wpp_notmem_0029 x)) (h_eq ▸ hu))
                            (TAlphaVar.free (by simp) (by simp))))))))))))))

/-- Alpha certificate `splitAlpha0000` used by `nominalDfIma`. -/
@[expose]
noncomputable def splitAlpha0000 (x y : Var) (A B : Class) :
    TAlphaWff [((alphaDummy018 A B), (alphaDummy021 x y)), ((alphaDummy017 A B),
      (alphaDummy020 x y)), ((alphaDummy016 A B), (alphaDummy019 x y)), ((alphaDummy014 A B),
      (alphaDummy015 x y)), ((alphaDummy010 A B), (alphaDummy012 x y)), ((alphaDummy011 A B),
      (alphaDummy013 x y)), ((alphaDummy003 A B), (alphaDummy005 x y)), ((alphaDummy002 A B),
      (alphaDummy004 x y)), ((alphaDummy008 A B), (alphaDummy009 x y)), ((alphaDummy006 A B),
      (alphaDummy007 x y)), ((alphaDummy001 A B), y), ((alphaDummy000 A B), x)]
      (Wff.imp (Wff.classEq (synCin (Class.cv (alphaDummy017 A B)) (Class.cv (alphaDummy018 A B)))
      (synC0)) (Wff.neg (Wff.classEq (Class.cv (alphaDummy016 A B))
      (synCun (Class.cv (alphaDummy017 A B)) (Class.cv (alphaDummy018 A B))))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (alphaDummy020 x y)) (Class.cv (alphaDummy021 x y)))
      (synC0)) (Wff.neg (Wff.classEq (Class.cv (alphaDummy019 x y))
      (synCun (Class.cv (alphaDummy020 x y)) (Class.cv (alphaDummy021 x y)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0014 A B) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0015 x y) 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0012 A B) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 x y) 0)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (alphaDummy010 A B))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (alphaDummy012 x y))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0018 A B) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0019 x y) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0016 A B) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0017 x y) 0)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.neg <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy010 A B))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy012 x y))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy010 A B))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy012 x y))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0022 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0023 x y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0020 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0021 x y) 0)) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy010 A B))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy012 x y))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0026 A B) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0027 x y) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0024 A B) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0025 x y) 0)) <| TAlphaVar.here _ _ _

theorem wpp_notmem_0052 (A B : Class) : (alphaDummy000 A B) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0053 (x : Var) : x ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0054 (A B : Class) : (alphaDummy001 A B) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0055 (y : Var) : y ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0056 (A B : Class) : (alphaDummy006 A B) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0057 (x y : Var) : (alphaDummy007 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0058 (A B : Class) : (alphaDummy008 A B) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0059 (x y : Var) : (alphaDummy009 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0060 (A B : Class) : (alphaDummy002 A B) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0061 (x y : Var) : (alphaDummy004 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0062 (A B : Class) : (alphaDummy003 A B) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0063 (x y : Var) : (alphaDummy005 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0064 (A B : Class) : (alphaDummy011 A B) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0065 (x y : Var) : (alphaDummy013 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0066 (A B : Class) : (alphaDummy010 A B) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0067 (x y : Var) : (alphaDummy012 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0068 (A B : Class) : (alphaDummy014 A B) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0069 (x y : Var) : (alphaDummy015 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0003` used by `nominalDfIma`. -/
@[expose]
noncomputable def wppRefl0003 (x y : Var) (A B : Class) :
    TReflOn [((alphaDummy014 A B), (alphaDummy015 x y)), ((alphaDummy010 A B), (alphaDummy012 x y)),
      ((alphaDummy011 A B), (alphaDummy013 x y)), ((alphaDummy003 A B), (alphaDummy005 x y)),
      ((alphaDummy002 A B), (alphaDummy004 x y)), ((alphaDummy008 A B), (alphaDummy009 x y)),
      ((alphaDummy006 A B), (alphaDummy007 x y)), ((alphaDummy001 A B), y), ((alphaDummy000 A B),
      x)] ((synCnnc)).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0068 A B)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0069 x y)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0066 A B)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0067 x y)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0064 A B)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0065 x y)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0062 A B)) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0063 x y)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0060 A B)) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0061 x y)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => ((wpp_notmem_0058 A B)) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0059 x y)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => ((wpp_notmem_0056 A B)) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0057 x y)) (h_eq ▸ hu))
                  (TAlphaVar.there (fun h_eq => ((wpp_notmem_0054 A B)) (h_eq ▸ hu))
                    (fun h_eq => ((wpp_notmem_0055 y)) (h_eq ▸ hu))
                    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0052 A B)) (h_eq ▸ hu))
                      (fun h_eq => ((wpp_notmem_0053 x)) (h_eq ▸ hu))
                      (TAlphaVar.free (by simp) (by simp)))))))))))

/-- Alpha certificate `splitAlpha0001` used by `nominalDfIma`. -/
@[expose]
noncomputable def splitAlpha0001 (x y : Var) (A B : Class) :
    TAlphaWff [((alphaDummy003 A B), (alphaDummy005 x y)), ((alphaDummy002 A B),
      (alphaDummy004 x y)), ((alphaDummy008 A B), (alphaDummy009 x y)), ((alphaDummy006 A B),
      (alphaDummy007 x y)), ((alphaDummy001 A B), y), ((alphaDummy000 A B), x)]
      (Wff.imp (Wff.classMem (Class.cv (alphaDummy003 A B)) (Class.cv (alphaDummy001 A B)))
      (Wff.neg (Wff.classEq (Class.cv (alphaDummy002 A B))
      (synCphi (Class.cv (alphaDummy003 A B))))))
      (Wff.imp (Wff.classMem (Class.cv (alphaDummy005 x y)) (Class.cv y))
      (Wff.neg (Wff.classEq (Class.cv (alphaDummy004 x y))
      (synCphi (Class.cv (alphaDummy005 x y)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0000 A B) 1))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0002 x y) 1)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0000 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0002 x y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0004 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0005 x y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0001 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0003 x y) 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy001 A B))).fv ∪ ((Class.cv (alphaDummy000 A
            B))).fv) (by decide))
        (freshVar_injective (((Class.cv y)).fv ∪ ((Class.cv x)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0006 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0007 x y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0006 A B) 1))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0007 x y) 1)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy003 A B))).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy005 x y))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0010 A B) 1))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0011 x y) 1)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0010 A B) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0011 x y) 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0008 A B) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0009 x y) 0)) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <|
          TAlphaWff.neg (splitAlpha0000 x y A B)) <| TAlphaWff.classMem
        (TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0008 A B) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0009 x y) 0)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0008 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0009 x y) 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0008 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0009 x y) 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])

theorem wpp_notmem_0070 (A B : Class) : (alphaDummy032 A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0071 (x y : Var) : (alphaDummy033 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0072 (A B : Class) : (alphaDummy034 A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0073 (x y : Var) : (alphaDummy035 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0074 (A B : Class) : (alphaDummy036 A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0075 (x y : Var) : (alphaDummy037 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0004` used by `nominalDfIma`. -/
@[expose]
noncomputable def wppRefl0004 (x y : Var) (A B : Class) :
    TReflOn [((alphaDummy018 A B), (alphaDummy021 x y)), ((alphaDummy017 A B), (alphaDummy020 x y)),
      ((alphaDummy016 A B), (alphaDummy019 x y)), ((alphaDummy014 A B), (alphaDummy015 x y)),
      ((alphaDummy010 A B), (alphaDummy012 x y)), ((alphaDummy011 A B), (alphaDummy013 x y)),
      ((alphaDummy036 A B), (alphaDummy037 x y)), ((alphaDummy034 A B), (alphaDummy035 x y)),
      ((alphaDummy003 A B), (alphaDummy005 x y)), ((alphaDummy002 A B), (alphaDummy004 x y)),
      ((alphaDummy032 A B), (alphaDummy033 x y)), ((alphaDummy006 A B), (alphaDummy007 x y)),
      ((alphaDummy001 A B), y), ((alphaDummy000 A B), x)] ((synC1c)).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0026 A B)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0027 x y)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0024 A B)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0025 x y)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0022 A B)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0023 x y)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0020 A B)) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0021 x y)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0018 A B)) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0019 x y)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => ((wpp_notmem_0016 A B)) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0017 x y)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => ((wpp_notmem_0074 A B)) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0075 x y)) (h_eq ▸ hu))
                  (TAlphaVar.there (fun h_eq => ((wpp_notmem_0072 A B)) (h_eq ▸ hu))
                    (fun h_eq => ((wpp_notmem_0073 x y)) (h_eq ▸ hu))
                    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0014 A B)) (h_eq ▸ hu))
                      (fun h_eq => ((wpp_notmem_0015 x y)) (h_eq ▸ hu))
                      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0012 A B)) (h_eq ▸ hu))
                        (fun h_eq => ((wpp_notmem_0013 x y)) (h_eq ▸ hu))
                        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0070 A B)) (h_eq ▸ hu))
                          (fun h_eq => ((wpp_notmem_0071 x y)) (h_eq ▸ hu))
                          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0008 A B)) (h_eq ▸ hu))
                            (fun h_eq => ((wpp_notmem_0009 x y)) (h_eq ▸ hu))
                            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0006 A B)) (h_eq ▸ hu))
                              (fun h_eq => ((wpp_notmem_0007 y)) (h_eq ▸ hu)) (TAlphaVar.there
                                (fun h_eq => ((wpp_notmem_0004 A B)) (h_eq ▸ hu))
                                (fun h_eq => ((wpp_notmem_0005 x)) (h_eq ▸ hu))
                                (TAlphaVar.free (by simp) (by simp))))))))))))))))

theorem wpp_notmem_0076 (A B : Class) : (alphaDummy032 A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0077 (x y : Var) : (alphaDummy033 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0078 (A B : Class) : (alphaDummy034 A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0079 (x y : Var) : (alphaDummy035 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0080 (A B : Class) : (alphaDummy036 A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0081 (x y : Var) : (alphaDummy037 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0005` used by `nominalDfIma`. -/
@[expose]
noncomputable def wppRefl0005 (x y : Var) (A B : Class) :
    TReflOn [((alphaDummy018 A B), (alphaDummy021 x y)), ((alphaDummy017 A B), (alphaDummy020 x y)),
      ((alphaDummy016 A B), (alphaDummy019 x y)), ((alphaDummy014 A B), (alphaDummy015 x y)),
      ((alphaDummy010 A B), (alphaDummy012 x y)), ((alphaDummy011 A B), (alphaDummy013 x y)),
      ((alphaDummy036 A B), (alphaDummy037 x y)), ((alphaDummy034 A B), (alphaDummy035 x y)),
      ((alphaDummy003 A B), (alphaDummy005 x y)), ((alphaDummy002 A B), (alphaDummy004 x y)),
      ((alphaDummy032 A B), (alphaDummy033 x y)), ((alphaDummy006 A B), (alphaDummy007 x y)),
      ((alphaDummy001 A B), y), ((alphaDummy000 A B), x)] ((synC0)).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0050 A B)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0051 x y)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0048 A B)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0049 x y)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0046 A B)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0047 x y)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0044 A B)) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0045 x y)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0042 A B)) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0043 x y)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => ((wpp_notmem_0040 A B)) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0041 x y)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => ((wpp_notmem_0080 A B)) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0081 x y)) (h_eq ▸ hu))
                  (TAlphaVar.there (fun h_eq => ((wpp_notmem_0078 A B)) (h_eq ▸ hu))
                    (fun h_eq => ((wpp_notmem_0079 x y)) (h_eq ▸ hu))
                    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0038 A B)) (h_eq ▸ hu))
                      (fun h_eq => ((wpp_notmem_0039 x y)) (h_eq ▸ hu))
                      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0036 A B)) (h_eq ▸ hu))
                        (fun h_eq => ((wpp_notmem_0037 x y)) (h_eq ▸ hu))
                        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0076 A B)) (h_eq ▸ hu))
                          (fun h_eq => ((wpp_notmem_0077 x y)) (h_eq ▸ hu))
                          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0032 A B)) (h_eq ▸ hu))
                            (fun h_eq => ((wpp_notmem_0033 x y)) (h_eq ▸ hu))
                            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0030 A B)) (h_eq ▸ hu))
                              (fun h_eq => ((wpp_notmem_0031 y)) (h_eq ▸ hu)) (TAlphaVar.there
                                (fun h_eq => ((wpp_notmem_0028 A B)) (h_eq ▸ hu))
                                (fun h_eq => ((wpp_notmem_0029 x)) (h_eq ▸ hu))
                                (TAlphaVar.free (by simp) (by simp))))))))))))))))

/-- Alpha certificate `splitAlpha0002` used by `nominalDfIma`. -/
@[expose]
noncomputable def splitAlpha0002 (x y : Var) (A B : Class) :
    TAlphaWff [((alphaDummy018 A B), (alphaDummy021 x y)), ((alphaDummy017 A B),
      (alphaDummy020 x y)), ((alphaDummy016 A B), (alphaDummy019 x y)), ((alphaDummy014 A B),
      (alphaDummy015 x y)), ((alphaDummy010 A B), (alphaDummy012 x y)), ((alphaDummy011 A B),
      (alphaDummy013 x y)), ((alphaDummy036 A B), (alphaDummy037 x y)), ((alphaDummy034 A B),
      (alphaDummy035 x y)), ((alphaDummy003 A B), (alphaDummy005 x y)), ((alphaDummy002 A B),
      (alphaDummy004 x y)), ((alphaDummy032 A B), (alphaDummy033 x y)), ((alphaDummy006 A B),
      (alphaDummy007 x y)), ((alphaDummy001 A B), y), ((alphaDummy000 A B), x)]
      (Wff.imp (Wff.classEq (synCin (Class.cv (alphaDummy017 A B)) (Class.cv (alphaDummy018 A B)))
      (synC0)) (Wff.neg (Wff.classEq (Class.cv (alphaDummy016 A B))
      (synCun (Class.cv (alphaDummy017 A B)) (Class.cv (alphaDummy018 A B))))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (alphaDummy020 x y)) (Class.cv (alphaDummy021 x y)))
      (synC0)) (Wff.neg (Wff.classEq (Class.cv (alphaDummy019 x y))
      (synCun (Class.cv (alphaDummy020 x y)) (Class.cv (alphaDummy021 x y)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0014 A B) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0015 x y) 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0012 A B) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 x y) 0)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (alphaDummy010 A B))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (alphaDummy012 x y))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0018 A B) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0019 x y) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0016 A B) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0017 x y) 0)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.neg <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy010 A B))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy012 x y))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy010 A B))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy012 x y))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0022 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0023 x y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0020 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0021 x y) 0)) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy010 A B))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy012 x y))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0026 A B) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0027 x y) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0024 A B) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0025 x y) 0)) <| TAlphaVar.here _ _ _

theorem wpp_notmem_0082 (A B : Class) : (alphaDummy032 A B) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0083 (x y : Var) : (alphaDummy033 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0084 (A B : Class) : (alphaDummy034 A B) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0085 (x y : Var) : (alphaDummy035 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0086 (A B : Class) : (alphaDummy036 A B) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0087 (x y : Var) : (alphaDummy037 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0006` used by `nominalDfIma`. -/
@[expose]
noncomputable def wppRefl0006 (x y : Var) (A B : Class) :
    TReflOn [((alphaDummy014 A B), (alphaDummy015 x y)), ((alphaDummy010 A B), (alphaDummy012 x y)),
      ((alphaDummy011 A B), (alphaDummy013 x y)), ((alphaDummy036 A B), (alphaDummy037 x y)),
      ((alphaDummy034 A B), (alphaDummy035 x y)), ((alphaDummy003 A B), (alphaDummy005 x y)),
      ((alphaDummy002 A B), (alphaDummy004 x y)), ((alphaDummy032 A B), (alphaDummy033 x y)),
      ((alphaDummy006 A B), (alphaDummy007 x y)), ((alphaDummy001 A B), y), ((alphaDummy000 A B),
      x)] ((synCnnc)).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0068 A B)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0069 x y)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0066 A B)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0067 x y)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0064 A B)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0065 x y)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0086 A B)) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0087 x y)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0084 A B)) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0085 x y)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => ((wpp_notmem_0062 A B)) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0063 x y)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => ((wpp_notmem_0060 A B)) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0061 x y)) (h_eq ▸ hu))
                  (TAlphaVar.there (fun h_eq => ((wpp_notmem_0082 A B)) (h_eq ▸ hu))
                    (fun h_eq => ((wpp_notmem_0083 x y)) (h_eq ▸ hu))
                    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0056 A B)) (h_eq ▸ hu))
                      (fun h_eq => ((wpp_notmem_0057 x y)) (h_eq ▸ hu))
                      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0054 A B)) (h_eq ▸ hu))
                        (fun h_eq => ((wpp_notmem_0055 y)) (h_eq ▸ hu))
                        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0052 A B)) (h_eq ▸ hu))
                          (fun h_eq => ((wpp_notmem_0053 x)) (h_eq ▸ hu))
                          (TAlphaVar.free (by simp) (by simp)))))))))))))

/-- Alpha certificate `splitAlpha0003` used by `nominalDfIma`. -/
@[expose]
noncomputable def splitAlpha0003 (x y : Var) (A B : Class) :
    TAlphaWff [((alphaDummy036 A B), (alphaDummy037 x y)), ((alphaDummy034 A B),
      (alphaDummy035 x y)), ((alphaDummy003 A B), (alphaDummy005 x y)), ((alphaDummy002 A B),
      (alphaDummy004 x y)), ((alphaDummy032 A B), (alphaDummy033 x y)), ((alphaDummy006 A B),
      (alphaDummy007 x y)), ((alphaDummy001 A B), y), ((alphaDummy000 A B), x)]
      (Wff.imp (Wff.classMem (Class.cv (alphaDummy036 A B))
      (synCphi (Class.cv (alphaDummy003 A B))))
      (Wff.neg (Wff.classMem (Class.cv (alphaDummy036 A B))
      (synCphi (Class.cv (alphaDummy003 A B))))))
      (Wff.imp (Wff.classMem (Class.cv (alphaDummy037 x y))
      (synCphi (Class.cv (alphaDummy005 x y))))
      (Wff.neg (Wff.classMem (Class.cv (alphaDummy037 x y))
      (synCphi (Class.cv (alphaDummy005 x y)))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0006 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0007 x y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0006 A B) 1))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0007 x y) 1)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0036 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0037 x y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0034 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0035 x y) 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy003 A B))).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy005 x y))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0010 A B) 1))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0011 x y) 1)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0010 A B) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0011 x y) 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0008 A B) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0009 x y) 0)) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <|
          TAlphaWff.neg (splitAlpha0002 x y A B)) <| TAlphaWff.classMem
        (TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0008 A B) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0009 x y) 0)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0008 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0009 x y) 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0008 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0009 x y) 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])

theorem wpp_notmem_0088 (A B : Class) : (alphaDummy000 A B) ∉ ((synCcompl (synCsn (synC0c)))).fv :=
  by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0089 (x : Var) : x ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0090 (A B : Class) : (alphaDummy001 A B) ∉ ((synCcompl (synCsn (synC0c)))).fv :=
  by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0091 (y : Var) : y ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0092 (A B : Class) : (alphaDummy006 A B) ∉ ((synCcompl (synCsn (synC0c)))).fv :=
  by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0093 (x y : Var) : (alphaDummy007 x y) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0094 (A B : Class) : (alphaDummy032 A B) ∉ ((synCcompl (synCsn (synC0c)))).fv :=
  by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0095 (x y : Var) : (alphaDummy033 x y) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0096 (A B : Class) : (alphaDummy002 A B) ∉ ((synCcompl (synCsn (synC0c)))).fv :=
  by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0097 (x y : Var) : (alphaDummy004 x y) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0098 (A B : Class) : (alphaDummy003 A B) ∉ ((synCcompl (synCsn (synC0c)))).fv :=
  by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0099 (x y : Var) : (alphaDummy005 x y) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0100 (A B : Class) : (alphaDummy034 A B) ∉ ((synCcompl (synCsn (synC0c)))).fv :=
  by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0101 (x y : Var) : (alphaDummy035 x y) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0007` used by `nominalDfIma`. -/
@[expose]
noncomputable def wppRefl0007 (x y : Var) (A B : Class) :
    TReflOn [((alphaDummy034 A B), (alphaDummy035 x y)), ((alphaDummy003 A B), (alphaDummy005 x y)),
      ((alphaDummy002 A B), (alphaDummy004 x y)), ((alphaDummy032 A B), (alphaDummy033 x y)),
      ((alphaDummy006 A B), (alphaDummy007 x y)), ((alphaDummy001 A B), y), ((alphaDummy000 A B),
      x)] ((synCcompl (synCsn (synC0c)))).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0100 A B)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0101 x y)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0098 A B)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0099 x y)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0096 A B)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0097 x y)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0094 A B)) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0095 x y)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0092 A B)) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0093 x y)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => ((wpp_notmem_0090 A B)) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0091 y)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => ((wpp_notmem_0088 A B)) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0089 x)) (h_eq ▸ hu))
                  (TAlphaVar.free (by simp) (by simp)))))))))

theorem focused_notmem_0002 (A B : Class) : (alphaDummy000 A B) ∉ A.fv := by
  change freshVar ((A).fv ∪ (B).fv) 0 ∉ A.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0
      (fun u hu => Finset.mem_union_left _ (hu))

theorem wpp_notmem_0102 (A B : Class) : (alphaDummy000 A B) ∉ (A).fv := by
  exact (focused_notmem_0002 A B)

theorem wpp_notmem_0103 (x : Var) (A : Class) (dv_A_x : x ∉ A.fv) : x ∉ (A).fv := by
  exact dv_A_x

theorem focused_notmem_0003 (A B : Class) : (alphaDummy001 A B) ∉ A.fv := by
  change freshVar ((A).fv ∪ (B).fv) 1 ∉ A.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 1
      (fun u hu => Finset.mem_union_left _ (hu))

theorem wpp_notmem_0104 (A B : Class) : (alphaDummy001 A B) ∉ (A).fv := by
  exact (focused_notmem_0003 A B)

theorem wpp_notmem_0105 (y : Var) (A : Class) (dv_A_y : y ∉ A.fv) : y ∉ (A).fv := by
  exact dv_A_y

/-- Reflexivity certificate `wpp_refl_0008` used by `nominalDfIma`. -/
@[expose]
noncomputable def wppRefl0008 (x y : Var) (A B : Class) (dv_A_x : x ∉ A.fv) (dv_A_y : y ∉ A.fv) :
    TReflOn [((alphaDummy001 A B), y), ((alphaDummy000 A B), x)] (A).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0104 A B)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0105 y A dv_A_y)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0102 A B)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0103 x A dv_A_x)) (h_eq ▸ hu)) (TAlphaVar.free (by simp) (by
            simp))))

/-- Alpha certificate `splitAlpha0004` used by `nominalDfIma`. -/
@[expose]
noncomputable def splitAlpha0004 (x y : Var) (A B : Class) (dv_A_x : x ∉ A.fv) (dv_A_y : y ∉ A.fv)
    (dv_x_y : x ≠ y) :
    TAlphaWff [((alphaDummy001 A B), y), ((alphaDummy000 A B), x)]
      (Wff.classMem (synCop (Class.cv (alphaDummy001 A B)) (Class.cv (alphaDummy000 A B))) A)
      (Wff.classMem (synCop (Class.cv y) (Class.cv x)) A) :=
  TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex (TAlphaWff.neg (splitAlpha0001 x y A B))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0028 A B) 1))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0030 x y) 1)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0028 A B) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0030 x y) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0032 A B) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0033 x y) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0029 A B) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0031 x y) 0)) <|
          TAlphaVar.there (freshVar_injective ((A).fv ∪ (B).fv) (by decide)) dv_x_y <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (alphaDummy001 A B))).fv ∪ ((Class.cv (alphaDummy000 A
                B))).fv) (by decide))
            (freshVar_injective (((Class.cv y)).fv ∪ ((Class.cv x)).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (splitAlpha0003 x y A B))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <|
  TAlphaClass.reflOfReflOn [((alphaDummy001 A B), y), ((alphaDummy000 A B), x)] A
    (wppRefl0008 x y A B dv_A_x dv_A_y)

end ImaAlpha

open ImaAlpha

/-- Checked nominal proof certificate identified upstream as `nominal_df_ima`. -/
@[expose]
noncomputable def nominalDfIma (x : Var) (y : Var) (A : Class) (B : Class)
    (dv_A_x : x ∉ A.fv) (dv_A_y : y ∉ A.fv) (dv_B_x : x ∉ B.fv) (dv_B_y : y ∉ B.fv)
    (dv_x_y : x ≠ y) :
    Nominal.NPrf
      (.classEq (synCima A B) (.cab x (synWrex y B (synWbr (.cv y) A (.cv x))))) :=
  by
  exact Nominal.alphaClassEq <| TAlphaClass.cab <| TAlphaWff.ex <|
    TAlphaWff.conj
      (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
        TAlphaClass.reflOfReflOn [((alphaDummy001 A B), y), ((alphaDummy000 A B), x)] B
          (wppRefl0000 x y A B dv_B_x dv_B_y))
      (splitAlpha0004 x y A B dv_A_x dv_A_y dv_x_y)

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
