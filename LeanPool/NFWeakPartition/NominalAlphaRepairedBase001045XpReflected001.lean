/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NominalAlphaTransport
public import LeanPool.NFWeakPartition.WPPCompactSyntaxFVExplicitPart010
public import LeanPool.NFWeakPartition.FocusedFVPaths

/-! NF weak partition development: NominalAlphaRepairedBase001045XpReflected001. -/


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

/-! Shared variables, support facts, and alpha certificates for `nominalDfXp`. -/


namespace XpAlpha

/-- Bound variable `alphaDummy000` used by `nominalDfXp`. -/
@[expose]
noncomputable def alphaDummy000 (A B : Class) : Var :=
  (freshVar ((A).fv ∪ (B).fv) 0)

/-- Bound variable `alphaDummy001` used by `nominalDfXp`. -/
@[expose]
noncomputable def alphaDummy001 (A B : Class) : Var :=
  (freshVar ((A).fv ∪ (B).fv) 1)

/-- Bound variable `alphaDummy002` used by `nominalDfXp`. -/
@[expose]
noncomputable def alphaDummy002 (A B : Class) : Var :=
  (freshVar (({ (alphaDummy000 A B) } : Finset Var) ∪ ({ (alphaDummy001 A B) } : Finset Var) ∪
    ((synWa (Wff.classMem (Class.cv (alphaDummy000 A B)) A)
    (Wff.classMem (Class.cv (alphaDummy001 A B)) B))).fv) 0)

/-- Bound variable `alphaDummy003` used by `nominalDfXp`. -/
@[expose]
noncomputable def alphaDummy003 (x y : Var) (A B : Class) : Var :=
  (freshVar (({ x } : Finset Var) ∪ ({ y } : Finset Var) ∪ ((synWa (Wff.classMem (Class.cv x) A)
    (Wff.classMem (Class.cv y) B))).fv) 0)

/-- Bound variable `alphaDummy004` used by `nominalDfXp`. -/
@[expose]
noncomputable def alphaDummy004 (A B : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy000 A B))).fv ∪ ((Class.cv (alphaDummy001 A B))).fv) 0)

/-- Bound variable `alphaDummy005` used by `nominalDfXp`. -/
@[expose]
noncomputable def alphaDummy005 (A B : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy000 A B))).fv ∪ ((Class.cv (alphaDummy001 A B))).fv) 1)

/-- Bound variable `alphaDummy006` used by `nominalDfXp`. -/
@[expose]
noncomputable def alphaDummy006 (x y : Var) : Var :=
  (freshVar (((Class.cv x)).fv ∪ ((Class.cv y)).fv) 0)

/-- Bound variable `alphaDummy007` used by `nominalDfXp`. -/
@[expose]
noncomputable def alphaDummy007 (x y : Var) : Var :=
  (freshVar (((Class.cv x)).fv ∪ ((Class.cv y)).fv) 1)

/-- Bound variable `alphaDummy008` used by `nominalDfXp`. -/
@[expose]
noncomputable def alphaDummy008 (A B : Class) : Var :=
  (freshVar (((synCcompl (Class.cab (alphaDummy004 A B) (synWrex (alphaDummy005 A B)
    (Class.cv (alphaDummy000 A B)) (Wff.classEq (Class.cv (alphaDummy004 A B))
    (synCphi (Class.cv (alphaDummy005 A B)))))))).fv ∪ ((synCcompl (Class.cab (alphaDummy004 A B)
    (synWrex (alphaDummy005 A B) (Class.cv (alphaDummy001 A B))
    (Wff.classEq (Class.cv (alphaDummy004 A B)) (synCun (synCphi (Class.cv (alphaDummy005 A B)))
    (synCsn (synC0c)))))))).fv) 0)

/-- Bound variable `alphaDummy009` used by `nominalDfXp`. -/
@[expose]
noncomputable def alphaDummy009 (x y : Var) : Var :=
  (freshVar (((synCcompl (Class.cab (alphaDummy006 x y) (synWrex (alphaDummy007 x y) (Class.cv x)
    (Wff.classEq (Class.cv (alphaDummy006 x y)) (synCphi (Class.cv (alphaDummy007 x y)))))))).fv ∪
    ((synCcompl (Class.cab (alphaDummy006 x y) (synWrex (alphaDummy007 x y) (Class.cv y)
    (Wff.classEq (Class.cv (alphaDummy006 x y)) (synCun (synCphi (Class.cv (alphaDummy007 x y)))
    (synCsn (synC0c)))))))).fv) 0)

/-- Bound variable `alphaDummy010` used by `nominalDfXp`. -/
@[expose]
noncomputable def alphaDummy010 (A B : Class) : Var :=
  (freshVar (((Class.cab (alphaDummy004 A B) (synWrex (alphaDummy005 A B)
    (Class.cv (alphaDummy000 A B)) (Wff.classEq (Class.cv (alphaDummy004 A B))
    (synCphi (Class.cv (alphaDummy005 A B))))))).fv ∪ ((Class.cab (alphaDummy004 A B)
    (synWrex (alphaDummy005 A B) (Class.cv (alphaDummy000 A B))
    (Wff.classEq (Class.cv (alphaDummy004 A B)) (synCphi (Class.cv (alphaDummy005 A B))))))).fv) 0)

/-- Bound variable `alphaDummy011` used by `nominalDfXp`. -/
@[expose]
noncomputable def alphaDummy011 (x y : Var) : Var :=
  (freshVar (((Class.cab (alphaDummy006 x y) (synWrex (alphaDummy007 x y) (Class.cv x)
    (Wff.classEq (Class.cv (alphaDummy006 x y)) (synCphi (Class.cv (alphaDummy007 x y))))))).fv ∪
    ((Class.cab (alphaDummy006 x y) (synWrex (alphaDummy007 x y) (Class.cv x)
    (Wff.classEq (Class.cv (alphaDummy006 x y)) (synCphi (Class.cv (alphaDummy007 x y))))))).fv) 0)

/-- Bound variable `alphaDummy012` used by `nominalDfXp`. -/
@[expose]
noncomputable def alphaDummy012 (A B : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy005 A B))).fv) 0)

/-- Bound variable `alphaDummy013` used by `nominalDfXp`. -/
@[expose]
noncomputable def alphaDummy013 (A B : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy005 A B))).fv) 1)

/-- Bound variable `alphaDummy014` used by `nominalDfXp`. -/
@[expose]
noncomputable def alphaDummy014 (x y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy007 x y))).fv) 0)

/-- Bound variable `alphaDummy015` used by `nominalDfXp`. -/
@[expose]
noncomputable def alphaDummy015 (x y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy007 x y))).fv) 1)

/-- Bound variable `alphaDummy016` used by `nominalDfXp`. -/
@[expose]
noncomputable def alphaDummy016 (A B : Class) : Var :=
  (freshVar (((Wff.classMem (Class.cv (alphaDummy012 A B)) (synCnnc))).fv ∪
    ((synCplc (Class.cv (alphaDummy012 A B)) (synC1c))).fv ∪ ((Class.cv (alphaDummy012 A B))).fv) 0)

/-- Bound variable `alphaDummy017` used by `nominalDfXp`. -/
@[expose]
noncomputable def alphaDummy017 (x y : Var) : Var :=
  (freshVar (((Wff.classMem (Class.cv (alphaDummy014 x y)) (synCnnc))).fv ∪
    ((synCplc (Class.cv (alphaDummy014 x y)) (synC1c))).fv ∪ ((Class.cv (alphaDummy014 x y))).fv) 0)

/-- Bound variable `alphaDummy018` used by `nominalDfXp`. -/
@[expose]
noncomputable def alphaDummy018 (A B : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy012 A B))).fv ∪ ((synC1c)).fv) 0)

/-- Bound variable `alphaDummy019` used by `nominalDfXp`. -/
@[expose]
noncomputable def alphaDummy019 (A B : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy012 A B))).fv ∪ ((synC1c)).fv) 1)

/-- Bound variable `alphaDummy020` used by `nominalDfXp`. -/
@[expose]
noncomputable def alphaDummy020 (A B : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy012 A B))).fv ∪ ((synC1c)).fv) 2)

/-- Bound variable `alphaDummy021` used by `nominalDfXp`. -/
@[expose]
noncomputable def alphaDummy021 (x y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy014 x y))).fv ∪ ((synC1c)).fv) 0)

/-- Bound variable `alphaDummy022` used by `nominalDfXp`. -/
@[expose]
noncomputable def alphaDummy022 (x y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy014 x y))).fv ∪ ((synC1c)).fv) 1)

/-- Bound variable `alphaDummy023` used by `nominalDfXp`. -/
@[expose]
noncomputable def alphaDummy023 (x y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy014 x y))).fv ∪ ((synC1c)).fv) 2)

/-- Bound variable `alphaDummy024` used by `nominalDfXp`. -/
@[expose]
noncomputable def alphaDummy024 (A B : Class) : Var :=
  (freshVar (((synCnin (Class.cv (alphaDummy019 A B)) (Class.cv (alphaDummy020 A B)))).fv ∪
    ((synCnin (Class.cv (alphaDummy019 A B)) (Class.cv (alphaDummy020 A B)))).fv) 0)

/-- Bound variable `alphaDummy025` used by `nominalDfXp`. -/
@[expose]
noncomputable def alphaDummy025 (x y : Var) : Var :=
  (freshVar (((synCnin (Class.cv (alphaDummy022 x y)) (Class.cv (alphaDummy023 x y)))).fv ∪
    ((synCnin (Class.cv (alphaDummy022 x y)) (Class.cv (alphaDummy023 x y)))).fv) 0)

/-- Bound variable `alphaDummy026` used by `nominalDfXp`. -/
@[expose]
noncomputable def alphaDummy026 (A B : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy019 A B))).fv ∪ ((Class.cv (alphaDummy020 A B))).fv) 0)

/-- Bound variable `alphaDummy027` used by `nominalDfXp`. -/
@[expose]
noncomputable def alphaDummy027 (x y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy022 x y))).fv ∪ ((Class.cv (alphaDummy023 x y))).fv) 0)

/-- Bound variable `alphaDummy028` used by `nominalDfXp`. -/
@[expose]
noncomputable def alphaDummy028 (A B : Class) : Var :=
  (freshVar (((synCcompl (Class.cv (alphaDummy019 A B)))).fv ∪
    ((synCcompl (Class.cv (alphaDummy020 A B)))).fv) 0)

/-- Bound variable `alphaDummy029` used by `nominalDfXp`. -/
@[expose]
noncomputable def alphaDummy029 (x y : Var) : Var :=
  (freshVar (((synCcompl (Class.cv (alphaDummy022 x y)))).fv ∪
    ((synCcompl (Class.cv (alphaDummy023 x y)))).fv) 0)

/-- Bound variable `alphaDummy030` used by `nominalDfXp`. -/
@[expose]
noncomputable def alphaDummy030 (A B : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy019 A B))).fv ∪ ((Class.cv (alphaDummy019 A B))).fv) 0)

/-- Bound variable `alphaDummy031` used by `nominalDfXp`. -/
@[expose]
noncomputable def alphaDummy031 (x y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy022 x y))).fv ∪ ((Class.cv (alphaDummy022 x y))).fv) 0)

/-- Bound variable `alphaDummy032` used by `nominalDfXp`. -/
@[expose]
noncomputable def alphaDummy032 (A B : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy020 A B))).fv ∪ ((Class.cv (alphaDummy020 A B))).fv) 0)

/-- Bound variable `alphaDummy033` used by `nominalDfXp`. -/
@[expose]
noncomputable def alphaDummy033 (x y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy023 x y))).fv ∪ ((Class.cv (alphaDummy023 x y))).fv) 0)

/-- Bound variable `alphaDummy034` used by `nominalDfXp`. -/
@[expose]
noncomputable def alphaDummy034 (A B : Class) : Var :=
  (freshVar (((Class.cab (alphaDummy004 A B) (synWrex (alphaDummy005 A B)
    (Class.cv (alphaDummy001 A B)) (Wff.classEq (Class.cv (alphaDummy004 A B))
    (synCun (synCphi (Class.cv (alphaDummy005 A B))) (synCsn (synC0c))))))).fv ∪
    ((Class.cab (alphaDummy004 A B) (synWrex (alphaDummy005 A B) (Class.cv (alphaDummy001 A B))
    (Wff.classEq (Class.cv (alphaDummy004 A B)) (synCun (synCphi (Class.cv (alphaDummy005 A B)))
    (synCsn (synC0c))))))).fv) 0)

/-- Bound variable `alphaDummy035` used by `nominalDfXp`. -/
@[expose]
noncomputable def alphaDummy035 (x y : Var) : Var :=
  (freshVar (((Class.cab (alphaDummy006 x y) (synWrex (alphaDummy007 x y) (Class.cv y)
    (Wff.classEq (Class.cv (alphaDummy006 x y)) (synCun (synCphi (Class.cv (alphaDummy007 x y)))
    (synCsn (synC0c))))))).fv ∪ ((Class.cab (alphaDummy006 x y) (synWrex (alphaDummy007 x y)
    (Class.cv y) (Wff.classEq (Class.cv (alphaDummy006 x y))
    (synCun (synCphi (Class.cv (alphaDummy007 x y))) (synCsn (synC0c))))))).fv) 0)

/-- Bound variable `alphaDummy036` used by `nominalDfXp`. -/
@[expose]
noncomputable def alphaDummy036 (A B : Class) : Var :=
  (freshVar (((synCcompl (synCphi (Class.cv (alphaDummy005 A B))))).fv ∪
    ((synCcompl (synCsn (synC0c)))).fv) 0)

/-- Bound variable `alphaDummy037` used by `nominalDfXp`. -/
@[expose]
noncomputable def alphaDummy037 (x y : Var) : Var :=
  (freshVar (((synCcompl (synCphi (Class.cv (alphaDummy007 x y))))).fv ∪
    ((synCcompl (synCsn (synC0c)))).fv) 0)

/-- Bound variable `alphaDummy038` used by `nominalDfXp`. -/
@[expose]
noncomputable def alphaDummy038 (A B : Class) : Var :=
  (freshVar (((synCphi (Class.cv (alphaDummy005 A B)))).fv ∪
    ((synCphi (Class.cv (alphaDummy005 A B)))).fv) 0)

/-- Bound variable `alphaDummy039` used by `nominalDfXp`. -/
@[expose]
noncomputable def alphaDummy039 (x y : Var) : Var :=
  (freshVar (((synCphi (Class.cv (alphaDummy007 x y)))).fv ∪
    ((synCphi (Class.cv (alphaDummy007 x y)))).fv) 0)

theorem fresh_046 (A B : Class) : (alphaDummy000 A B) ∉ ((A).fv ∪ (B).fv) := by
  exact freshVar_not_mem ((A).fv ∪ (B).fv) 0

theorem fresh_047 (A B : Class) : (alphaDummy001 A B) ∉ ((A).fv ∪ (B).fv) := by
  exact freshVar_not_mem ((A).fv ∪ (B).fv) 1

theorem fresh_049 (A B : Class) :
    (alphaDummy002 A B) ∉ (({ (alphaDummy000 A B) } : Finset Var) ∪ ({ (alphaDummy001 A B) } :
      Finset Var) ∪ ((synWa (Wff.classMem (Class.cv (alphaDummy000 A B)) A)
      (Wff.classMem (Class.cv (alphaDummy001 A B)) B))).fv) := by
  exact
    freshVar_not_mem
      (({ (alphaDummy000 A B) } : Finset Var) ∪ ({ (alphaDummy001 A B) } : Finset Var) ∪
        ((synWa (Wff.classMem (Class.cv (alphaDummy000 A B)) A)
            (Wff.classMem (Class.cv (alphaDummy001 A B)) B))).fv)
      0

theorem fresh_050 (x y : Var) (A B : Class) :
    (alphaDummy003 x y A B) ∉ (({ x } : Finset Var) ∪ ({ y } : Finset Var) ∪
      ((synWa (Wff.classMem (Class.cv x) A) (Wff.classMem (Class.cv y) B))).fv) := by
  exact
    freshVar_not_mem
      (({ x } : Finset Var) ∪ ({ y } : Finset Var) ∪
        ((synWa (Wff.classMem (Class.cv x) A) (Wff.classMem (Class.cv y) B))).fv)
      0

theorem support_mem_0000 (A B : Class) :
    (alphaDummy000 A B) ∈ (({ (alphaDummy000 A B) } : Finset Var) ∪ ({ (alphaDummy001 A B) } :
      Finset Var) ∪ ((synWa (Wff.classMem (Class.cv (alphaDummy000 A B)) A)
      (Wff.classMem (Class.cv (alphaDummy001 A B)) B))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  with_reducible rw [Finset.mem_union]
  left
  exact Finset.mem_singleton_self _

theorem support_mem_0001 (x y : Var) (A B : Class) :
    x ∈ (({ x } : Finset Var) ∪ ({ y } : Finset Var) ∪ ((synWa (Wff.classMem (Class.cv x) A)
      (Wff.classMem (Class.cv y) B))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  with_reducible rw [Finset.mem_union]
  left
  exact Finset.mem_singleton_self _

theorem support_mem_0002 (A B : Class) :
    (alphaDummy001 A B) ∈ (({ (alphaDummy000 A B) } : Finset Var) ∪ ({ (alphaDummy001 A B) } :
      Finset Var) ∪ ((synWa (Wff.classMem (Class.cv (alphaDummy000 A B)) A)
      (Wff.classMem (Class.cv (alphaDummy001 A B)) B))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  with_reducible rw [Finset.mem_union]
  right
  exact Finset.mem_singleton_self _

theorem support_mem_0003 (x y : Var) (A B : Class) :
    y ∈ (({ x } : Finset Var) ∪ ({ y } : Finset Var) ∪ ((synWa (Wff.classMem (Class.cv x) A)
      (Wff.classMem (Class.cv y) B))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  with_reducible rw [Finset.mem_union]
  right
  exact Finset.mem_singleton_self _

theorem support_mem_0004 (A B : Class) :
    (alphaDummy000 A B) ∈ (((Class.cv (alphaDummy000 A B))).fv ∪
      ((Class.cv (alphaDummy001 A B))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0005 (A B : Class) :
    (alphaDummy000 A B) ∈ (((synCcompl (Class.cab (alphaDummy004 A B) (synWrex (alphaDummy005 A B)
      (Class.cv (alphaDummy000 A B)) (Wff.classEq (Class.cv (alphaDummy004 A B))
      (synCphi (Class.cv (alphaDummy005 A B)))))))).fv ∪ ((synCcompl (Class.cab (alphaDummy004 A B)
      (synWrex (alphaDummy005 A B) (Class.cv (alphaDummy001 A B))
      (Wff.classEq (Class.cv (alphaDummy004 A B)) (synCun (synCphi (Class.cv (alphaDummy005 A B)))
      (synCsn (synC0c)))))))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_ccompl]
  rw [fv_class_cab]
  with_reducible rw [Finset.mem_erase]
  constructor
  · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0004 A B) 0))
  · rw [fv_syn_wrex]
    with_reducible rw [Finset.mem_union]
    left
    with_reducible rw [Finset.mem_erase]
    constructor
    · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0004 A B) 1))
    · rw [fv_class_cv]
      exact Finset.mem_singleton_self _

theorem support_mem_0006 (x y : Var) : x ∈ (((Class.cv x)).fv ∪ ((Class.cv y)).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0007 (x y : Var) :
    x ∈ (((synCcompl (Class.cab (alphaDummy006 x y) (synWrex (alphaDummy007 x y) (Class.cv x)
      (Wff.classEq (Class.cv (alphaDummy006 x y)) (synCphi (Class.cv (alphaDummy007 x y)))))))).fv ∪
      ((synCcompl (Class.cab (alphaDummy006 x y) (synWrex (alphaDummy007 x y) (Class.cv y)
      (Wff.classEq (Class.cv (alphaDummy006 x y)) (synCun (synCphi (Class.cv (alphaDummy007 x y)))
      (synCsn (synC0c)))))))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_ccompl]
  rw [fv_class_cab]
  with_reducible rw [Finset.mem_erase]
  constructor
  · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0006 x y) 0))
  · rw [fv_syn_wrex]
    with_reducible rw [Finset.mem_union]
    left
    with_reducible rw [Finset.mem_erase]
    constructor
    · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0006 x y) 1))
    · rw [fv_class_cv]
      exact Finset.mem_singleton_self _

theorem support_mem_0008 (A B : Class) :
    (alphaDummy000 A B) ∈ (((Class.cab (alphaDummy004 A B) (synWrex (alphaDummy005 A B)
      (Class.cv (alphaDummy000 A B)) (Wff.classEq (Class.cv (alphaDummy004 A B))
      (synCphi (Class.cv (alphaDummy005 A B))))))).fv ∪ ((Class.cab (alphaDummy004 A B)
      (synWrex (alphaDummy005 A B) (Class.cv (alphaDummy000 A B))
      (Wff.classEq (Class.cv (alphaDummy004 A B)) (synCphi (Class.cv (alphaDummy005 A B))))))).fv)
      := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cab]
  with_reducible rw [Finset.mem_erase]
  constructor
  · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0004 A B) 0))
  · rw [fv_syn_wrex]
    with_reducible rw [Finset.mem_union]
    left
    with_reducible rw [Finset.mem_erase]
    constructor
    · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0004 A B) 1))
    · rw [fv_class_cv]
      exact Finset.mem_singleton_self _

theorem support_mem_0009 (x y : Var) :
    x ∈ (((Class.cab (alphaDummy006 x y) (synWrex (alphaDummy007 x y) (Class.cv x)
      (Wff.classEq (Class.cv (alphaDummy006 x y)) (synCphi (Class.cv (alphaDummy007 x y))))))).fv ∪
      ((Class.cab (alphaDummy006 x y) (synWrex (alphaDummy007 x y) (Class.cv x)
      (Wff.classEq (Class.cv (alphaDummy006 x y)) (synCphi (Class.cv (alphaDummy007 x y))))))).fv)
      := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cab]
  with_reducible rw [Finset.mem_erase]
  constructor
  · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0006 x y) 0))
  · rw [fv_syn_wrex]
    with_reducible rw [Finset.mem_union]
    left
    with_reducible rw [Finset.mem_erase]
    constructor
    · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0006 x y) 1))
    · rw [fv_class_cv]
      exact Finset.mem_singleton_self _

theorem support_mem_0010 (A B : Class) :
    (alphaDummy005 A B) ∈ (((Class.cv (alphaDummy005 A B))).fv) := by
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0011 (x y : Var) :
    (alphaDummy007 x y) ∈ (((Class.cv (alphaDummy007 x y))).fv) := by
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0012 (A B : Class) :
    (alphaDummy012 A B) ∈ (((Wff.classMem (Class.cv (alphaDummy012 A B)) (synCnnc))).fv ∪
      ((synCplc (Class.cv (alphaDummy012 A B)) (synC1c))).fv ∪ ((Class.cv (alphaDummy012 A B))).fv)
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

theorem support_mem_0013 (x y : Var) :
    (alphaDummy014 x y) ∈ (((Wff.classMem (Class.cv (alphaDummy014 x y)) (synCnnc))).fv ∪
      ((synCplc (Class.cv (alphaDummy014 x y)) (synC1c))).fv ∪ ((Class.cv (alphaDummy014 x y))).fv)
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

theorem support_mem_0014 (A B : Class) :
    (alphaDummy012 A B) ∈ (((Class.cv (alphaDummy012 A B))).fv ∪ ((synC1c)).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0015 (x y : Var) :
    (alphaDummy014 x y) ∈ (((Class.cv (alphaDummy014 x y))).fv ∪ ((synC1c)).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0016 (A B : Class) :
    (alphaDummy019 A B) ∈ (((synCnin (Class.cv (alphaDummy019 A B))
      (Class.cv (alphaDummy020 A B)))).fv ∪ ((synCnin (Class.cv (alphaDummy019 A B))
      (Class.cv (alphaDummy020 A B)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_cnin]
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0017 (x y : Var) :
    (alphaDummy022 x y) ∈ (((synCnin (Class.cv (alphaDummy022 x y))
      (Class.cv (alphaDummy023 x y)))).fv ∪ ((synCnin (Class.cv (alphaDummy022 x y))
      (Class.cv (alphaDummy023 x y)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_cnin]
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0018 (A B : Class) :
    (alphaDummy019 A B) ∈ (((Class.cv (alphaDummy019 A B))).fv ∪
      ((Class.cv (alphaDummy020 A B))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0019 (x y : Var) :
    (alphaDummy022 x y) ∈ (((Class.cv (alphaDummy022 x y))).fv ∪
      ((Class.cv (alphaDummy023 x y))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0020 (A B : Class) :
    (alphaDummy020 A B) ∈ (((synCnin (Class.cv (alphaDummy019 A B))
      (Class.cv (alphaDummy020 A B)))).fv ∪ ((synCnin (Class.cv (alphaDummy019 A B))
      (Class.cv (alphaDummy020 A B)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_cnin]
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0021 (x y : Var) :
    (alphaDummy023 x y) ∈ (((synCnin (Class.cv (alphaDummy022 x y))
      (Class.cv (alphaDummy023 x y)))).fv ∪ ((synCnin (Class.cv (alphaDummy022 x y))
      (Class.cv (alphaDummy023 x y)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_cnin]
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0022 (A B : Class) :
    (alphaDummy020 A B) ∈ (((Class.cv (alphaDummy019 A B))).fv ∪
      ((Class.cv (alphaDummy020 A B))).fv) := by
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0023 (x y : Var) :
    (alphaDummy023 x y) ∈ (((Class.cv (alphaDummy022 x y))).fv ∪
      ((Class.cv (alphaDummy023 x y))).fv) := by
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0024 (A B : Class) :
    (alphaDummy019 A B) ∈ (((synCcompl (Class.cv (alphaDummy019 A B)))).fv ∪
      ((synCcompl (Class.cv (alphaDummy020 A B)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_ccompl]
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0025 (x y : Var) :
    (alphaDummy022 x y) ∈ (((synCcompl (Class.cv (alphaDummy022 x y)))).fv ∪
      ((synCcompl (Class.cv (alphaDummy023 x y)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_ccompl]
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0026 (A B : Class) :
    (alphaDummy019 A B) ∈ (((Class.cv (alphaDummy019 A B))).fv ∪
      ((Class.cv (alphaDummy019 A B))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0027 (x y : Var) :
    (alphaDummy022 x y) ∈ (((Class.cv (alphaDummy022 x y))).fv ∪
      ((Class.cv (alphaDummy022 x y))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0028 (A B : Class) :
    (alphaDummy020 A B) ∈ (((synCcompl (Class.cv (alphaDummy019 A B)))).fv ∪
      ((synCcompl (Class.cv (alphaDummy020 A B)))).fv) := by
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_syn_ccompl]
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0029 (x y : Var) :
    (alphaDummy023 x y) ∈ (((synCcompl (Class.cv (alphaDummy022 x y)))).fv ∪
      ((synCcompl (Class.cv (alphaDummy023 x y)))).fv) := by
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_syn_ccompl]
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0030 (A B : Class) :
    (alphaDummy020 A B) ∈ (((Class.cv (alphaDummy020 A B))).fv ∪
      ((Class.cv (alphaDummy020 A B))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0031 (x y : Var) :
    (alphaDummy023 x y) ∈ (((Class.cv (alphaDummy023 x y))).fv ∪
      ((Class.cv (alphaDummy023 x y))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0032 (A B : Class) :
    (alphaDummy001 A B) ∈ (((Class.cv (alphaDummy000 A B))).fv ∪
      ((Class.cv (alphaDummy001 A B))).fv) := by
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0033 (A B : Class) :
    (alphaDummy001 A B) ∈ (((synCcompl (Class.cab (alphaDummy004 A B) (synWrex (alphaDummy005 A B)
      (Class.cv (alphaDummy000 A B)) (Wff.classEq (Class.cv (alphaDummy004 A B))
      (synCphi (Class.cv (alphaDummy005 A B)))))))).fv ∪ ((synCcompl (Class.cab (alphaDummy004 A B)
      (synWrex (alphaDummy005 A B) (Class.cv (alphaDummy001 A B))
      (Wff.classEq (Class.cv (alphaDummy004 A B)) (synCun (synCphi (Class.cv (alphaDummy005 A B)))
      (synCsn (synC0c)))))))).fv) := by
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_syn_ccompl]
  rw [fv_class_cab]
  with_reducible rw [Finset.mem_erase]
  constructor
  · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0032 A B) 0))
  · rw [fv_syn_wrex]
    with_reducible rw [Finset.mem_union]
    left
    with_reducible rw [Finset.mem_erase]
    constructor
    · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0032 A B) 1))
    · rw [fv_class_cv]
      exact Finset.mem_singleton_self _

theorem support_mem_0034 (x y : Var) : y ∈ (((Class.cv x)).fv ∪ ((Class.cv y)).fv) := by
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0035 (x y : Var) :
    y ∈ (((synCcompl (Class.cab (alphaDummy006 x y) (synWrex (alphaDummy007 x y) (Class.cv x)
      (Wff.classEq (Class.cv (alphaDummy006 x y)) (synCphi (Class.cv (alphaDummy007 x y)))))))).fv ∪
      ((synCcompl (Class.cab (alphaDummy006 x y) (synWrex (alphaDummy007 x y) (Class.cv y)
      (Wff.classEq (Class.cv (alphaDummy006 x y)) (synCun (synCphi (Class.cv (alphaDummy007 x y)))
      (synCsn (synC0c)))))))).fv) := by
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_syn_ccompl]
  rw [fv_class_cab]
  with_reducible rw [Finset.mem_erase]
  constructor
  · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0034 x y) 0))
  · rw [fv_syn_wrex]
    with_reducible rw [Finset.mem_union]
    left
    with_reducible rw [Finset.mem_erase]
    constructor
    · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0034 x y) 1))
    · rw [fv_class_cv]
      exact Finset.mem_singleton_self _

theorem support_mem_0036 (A B : Class) :
    (alphaDummy001 A B) ∈ (((Class.cab (alphaDummy004 A B) (synWrex (alphaDummy005 A B)
      (Class.cv (alphaDummy001 A B)) (Wff.classEq (Class.cv (alphaDummy004 A B))
      (synCun (synCphi (Class.cv (alphaDummy005 A B))) (synCsn (synC0c))))))).fv ∪
      ((Class.cab (alphaDummy004 A B) (synWrex (alphaDummy005 A B) (Class.cv (alphaDummy001 A B))
      (Wff.classEq (Class.cv (alphaDummy004 A B)) (synCun (synCphi (Class.cv (alphaDummy005 A B)))
      (synCsn (synC0c))))))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cab]
  with_reducible rw [Finset.mem_erase]
  constructor
  · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0032 A B) 0))
  · rw [fv_syn_wrex]
    with_reducible rw [Finset.mem_union]
    left
    with_reducible rw [Finset.mem_erase]
    constructor
    · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0032 A B) 1))
    · rw [fv_class_cv]
      exact Finset.mem_singleton_self _

theorem support_mem_0037 (x y : Var) :
    y ∈ (((Class.cab (alphaDummy006 x y) (synWrex (alphaDummy007 x y) (Class.cv y)
      (Wff.classEq (Class.cv (alphaDummy006 x y)) (synCun (synCphi (Class.cv (alphaDummy007 x y)))
      (synCsn (synC0c))))))).fv ∪ ((Class.cab (alphaDummy006 x y) (synWrex (alphaDummy007 x y)
      (Class.cv y) (Wff.classEq (Class.cv (alphaDummy006 x y))
      (synCun (synCphi (Class.cv (alphaDummy007 x y))) (synCsn (synC0c))))))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cab]
  with_reducible rw [Finset.mem_erase]
  constructor
  · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0034 x y) 0))
  · rw [fv_syn_wrex]
    with_reducible rw [Finset.mem_union]
    left
    with_reducible rw [Finset.mem_erase]
    constructor
    · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0034 x y) 1))
    · rw [fv_class_cv]
      exact Finset.mem_singleton_self _

theorem support_mem_0038 (A B : Class) :
    (alphaDummy005 A B) ∈ (((synCcompl (synCphi (Class.cv (alphaDummy005 A B))))).fv ∪
      ((synCcompl (synCsn (synC0c)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_ccompl]
  rw [fv_syn_cphi]
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0039 (x y : Var) :
    (alphaDummy007 x y) ∈ (((synCcompl (synCphi (Class.cv (alphaDummy007 x y))))).fv ∪
      ((synCcompl (synCsn (synC0c)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_ccompl]
  rw [fv_syn_cphi]
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0040 (A B : Class) :
    (alphaDummy005 A B) ∈ (((synCphi (Class.cv (alphaDummy005 A B)))).fv ∪
      ((synCphi (Class.cv (alphaDummy005 A B)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_cphi]
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0041 (x y : Var) :
    (alphaDummy007 x y) ∈ (((synCphi (Class.cv (alphaDummy007 x y)))).fv ∪
      ((synCphi (Class.cv (alphaDummy007 x y)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_cphi]
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem wpp_notmem_0000 (A B : Class) : (alphaDummy002 A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0001 (x y : Var) (A B : Class) : (alphaDummy003 x y A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0002 (A B : Class) : (alphaDummy000 A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0003 (x : Var) : x ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0004 (A B : Class) : (alphaDummy001 A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0005 (y : Var) : y ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0006 (A B : Class) : (alphaDummy008 A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0007 (x y : Var) : (alphaDummy009 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0008 (A B : Class) : (alphaDummy010 A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0009 (x y : Var) : (alphaDummy011 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0010 (A B : Class) : (alphaDummy004 A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0011 (x y : Var) : (alphaDummy006 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0012 (A B : Class) : (alphaDummy005 A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0013 (x y : Var) : (alphaDummy007 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0014 (A B : Class) : (alphaDummy013 A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0015 (x y : Var) : (alphaDummy015 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0016 (A B : Class) : (alphaDummy012 A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0017 (x y : Var) : (alphaDummy014 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0018 (A B : Class) : (alphaDummy016 A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0019 (x y : Var) : (alphaDummy017 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0020 (A B : Class) : (alphaDummy018 A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0021 (x y : Var) : (alphaDummy021 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0022 (A B : Class) : (alphaDummy019 A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0023 (x y : Var) : (alphaDummy022 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0024 (A B : Class) : (alphaDummy020 A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0025 (x y : Var) : (alphaDummy023 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0000` used by `nominalDfXp`. -/
@[expose]
noncomputable def wppRefl0000 (x y : Var) (A B : Class) :
    TReflOn [((alphaDummy020 A B), (alphaDummy023 x y)), ((alphaDummy019 A B), (alphaDummy022 x y)),
      ((alphaDummy018 A B), (alphaDummy021 x y)), ((alphaDummy016 A B), (alphaDummy017 x y)),
      ((alphaDummy012 A B), (alphaDummy014 x y)), ((alphaDummy013 A B), (alphaDummy015 x y)),
      ((alphaDummy005 A B), (alphaDummy007 x y)), ((alphaDummy004 A B), (alphaDummy006 x y)),
      ((alphaDummy010 A B), (alphaDummy011 x y)), ((alphaDummy008 A B), (alphaDummy009 x y)),
      ((alphaDummy001 A B), y), ((alphaDummy000 A B), x), ((alphaDummy002 A B),
      (alphaDummy003 x y A B))] ((synC1c)).fv := by
  intro u hu
  exact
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
                        (fun h_eq => ((wpp_notmem_0007 x y)) (h_eq ▸ hu))
                        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0004 A B)) (h_eq ▸ hu))
                          (fun h_eq => ((wpp_notmem_0005 y)) (h_eq ▸ hu))
                          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0002 A B)) (h_eq ▸ hu))
                            (fun h_eq => ((wpp_notmem_0003 x)) (h_eq ▸ hu))
                            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0000 A B)) (h_eq ▸ hu))
                              (fun h_eq => ((wpp_notmem_0001 x y A B)) (h_eq ▸ hu))
                              (TAlphaVar.free (by simp) (by simp)))))))))))))))

theorem wpp_notmem_0026 (A B : Class) : (alphaDummy002 A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0027 (x y : Var) (A B : Class) : (alphaDummy003 x y A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0028 (A B : Class) : (alphaDummy000 A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0029 (x : Var) : x ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0030 (A B : Class) : (alphaDummy001 A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0031 (y : Var) : y ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0032 (A B : Class) : (alphaDummy008 A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0033 (x y : Var) : (alphaDummy009 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0034 (A B : Class) : (alphaDummy010 A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0035 (x y : Var) : (alphaDummy011 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0036 (A B : Class) : (alphaDummy004 A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0037 (x y : Var) : (alphaDummy006 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0038 (A B : Class) : (alphaDummy005 A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0039 (x y : Var) : (alphaDummy007 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0040 (A B : Class) : (alphaDummy013 A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0041 (x y : Var) : (alphaDummy015 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0042 (A B : Class) : (alphaDummy012 A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0043 (x y : Var) : (alphaDummy014 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0044 (A B : Class) : (alphaDummy016 A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0045 (x y : Var) : (alphaDummy017 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0046 (A B : Class) : (alphaDummy018 A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0047 (x y : Var) : (alphaDummy021 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0048 (A B : Class) : (alphaDummy019 A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0049 (x y : Var) : (alphaDummy022 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0050 (A B : Class) : (alphaDummy020 A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0051 (x y : Var) : (alphaDummy023 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0001` used by `nominalDfXp`. -/
@[expose]
noncomputable def wppRefl0001 (x y : Var) (A B : Class) :
    TReflOn [((alphaDummy020 A B), (alphaDummy023 x y)), ((alphaDummy019 A B), (alphaDummy022 x y)),
      ((alphaDummy018 A B), (alphaDummy021 x y)), ((alphaDummy016 A B), (alphaDummy017 x y)),
      ((alphaDummy012 A B), (alphaDummy014 x y)), ((alphaDummy013 A B), (alphaDummy015 x y)),
      ((alphaDummy005 A B), (alphaDummy007 x y)), ((alphaDummy004 A B), (alphaDummy006 x y)),
      ((alphaDummy010 A B), (alphaDummy011 x y)), ((alphaDummy008 A B), (alphaDummy009 x y)),
      ((alphaDummy001 A B), y), ((alphaDummy000 A B), x), ((alphaDummy002 A B),
      (alphaDummy003 x y A B))] ((synC0)).fv := by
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
                            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0026 A B)) (h_eq ▸ hu))
                              (fun h_eq => ((wpp_notmem_0027 x y A B)) (h_eq ▸ hu))
                              (TAlphaVar.free (by simp) (by simp)))))))))))))))

/-- Alpha certificate `splitAlpha0000` used by `nominalDfXp`. -/
@[expose]
noncomputable def splitAlpha0000 (x y : Var) (A B : Class) :
    TAlphaWff [((alphaDummy020 A B), (alphaDummy023 x y)), ((alphaDummy019 A B),
      (alphaDummy022 x y)), ((alphaDummy018 A B), (alphaDummy021 x y)), ((alphaDummy016 A B),
      (alphaDummy017 x y)), ((alphaDummy012 A B), (alphaDummy014 x y)), ((alphaDummy013 A B),
      (alphaDummy015 x y)), ((alphaDummy005 A B), (alphaDummy007 x y)), ((alphaDummy004 A B),
      (alphaDummy006 x y)), ((alphaDummy010 A B), (alphaDummy011 x y)), ((alphaDummy008 A B),
      (alphaDummy009 x y)), ((alphaDummy001 A B), y), ((alphaDummy000 A B), x),
      ((alphaDummy002 A B), (alphaDummy003 x y A B))]
      (Wff.imp (Wff.classEq (synCin (Class.cv (alphaDummy019 A B)) (Class.cv (alphaDummy020 A B)))
      (synC0)) (Wff.neg (Wff.classEq (Class.cv (alphaDummy018 A B))
      (synCun (Class.cv (alphaDummy019 A B)) (Class.cv (alphaDummy020 A B))))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (alphaDummy022 x y)) (Class.cv (alphaDummy023 x y)))
      (synC0)) (Wff.neg (Wff.classEq (Class.cv (alphaDummy021 x y))
      (synCun (Class.cv (alphaDummy022 x y)) (Class.cv (alphaDummy023 x y)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0018 A B) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0019 x y) 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0016 A B) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0017 x y) 0)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (alphaDummy012 A B))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (alphaDummy014 x y))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0022 A B) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0023 x y) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0020 A B) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0021 x y) 0)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.neg <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy012 A B))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy014 x y))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy012 A B))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy014 x y))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0026 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0027 x y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0024 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0025 x y) 0)) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy012 A B))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy014 x y))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0030 A B) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0031 x y) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0028 A B) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0029 x y) 0)) <| TAlphaVar.here _ _ _

theorem wpp_notmem_0052 (A B : Class) : (alphaDummy002 A B) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0053 (x y : Var) (A B : Class) : (alphaDummy003 x y A B) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0054 (A B : Class) : (alphaDummy000 A B) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0055 (x : Var) : x ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0056 (A B : Class) : (alphaDummy001 A B) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0057 (y : Var) : y ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0058 (A B : Class) : (alphaDummy008 A B) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0059 (x y : Var) : (alphaDummy009 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0060 (A B : Class) : (alphaDummy010 A B) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0061 (x y : Var) : (alphaDummy011 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0062 (A B : Class) : (alphaDummy004 A B) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0063 (x y : Var) : (alphaDummy006 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0064 (A B : Class) : (alphaDummy005 A B) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0065 (x y : Var) : (alphaDummy007 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0066 (A B : Class) : (alphaDummy013 A B) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0067 (x y : Var) : (alphaDummy015 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0068 (A B : Class) : (alphaDummy012 A B) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0069 (x y : Var) : (alphaDummy014 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0070 (A B : Class) : (alphaDummy016 A B) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0071 (x y : Var) : (alphaDummy017 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0002` used by `nominalDfXp`. -/
@[expose]
noncomputable def wppRefl0002 (x y : Var) (A B : Class) :
    TReflOn [((alphaDummy016 A B), (alphaDummy017 x y)), ((alphaDummy012 A B), (alphaDummy014 x y)),
      ((alphaDummy013 A B), (alphaDummy015 x y)), ((alphaDummy005 A B), (alphaDummy007 x y)),
      ((alphaDummy004 A B), (alphaDummy006 x y)), ((alphaDummy010 A B), (alphaDummy011 x y)),
      ((alphaDummy008 A B), (alphaDummy009 x y)), ((alphaDummy001 A B), y), ((alphaDummy000 A B),
      x), ((alphaDummy002 A B), (alphaDummy003 x y A B))] ((synCnnc)).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0070 A B)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0071 x y)) (h_eq ▸ hu))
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
                    (fun h_eq => ((wpp_notmem_0057 y)) (h_eq ▸ hu))
                    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0054 A B)) (h_eq ▸ hu))
                      (fun h_eq => ((wpp_notmem_0055 x)) (h_eq ▸ hu))
                      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0052 A B)) (h_eq ▸ hu))
                        (fun h_eq => ((wpp_notmem_0053 x y A B)) (h_eq ▸ hu))
                        (TAlphaVar.free (by simp) (by simp))))))))))))

/-- Alpha certificate `splitAlpha0001` used by `nominalDfXp`. -/
@[expose]
noncomputable def splitAlpha0001 (x y : Var) (A B : Class) (dv_x_y : x ≠ y) :
    TAlphaWff [((alphaDummy005 A B), (alphaDummy007 x y)), ((alphaDummy004 A B),
      (alphaDummy006 x y)), ((alphaDummy010 A B), (alphaDummy011 x y)), ((alphaDummy008 A B),
      (alphaDummy009 x y)), ((alphaDummy001 A B), y), ((alphaDummy000 A B), x),
      ((alphaDummy002 A B), (alphaDummy003 x y A B))]
      (Wff.imp (Wff.classMem (Class.cv (alphaDummy005 A B)) (Class.cv (alphaDummy000 A B)))
      (Wff.neg (Wff.classEq (Class.cv (alphaDummy004 A B))
      (synCphi (Class.cv (alphaDummy005 A B))))))
      (Wff.imp (Wff.classMem (Class.cv (alphaDummy007 x y)) (Class.cv x))
      (Wff.neg (Wff.classEq (Class.cv (alphaDummy006 x y))
      (synCphi (Class.cv (alphaDummy007 x y)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0004 A B) 1))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0006 x y) 1)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0004 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0006 x y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0008 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0009 x y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0005 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0007 x y) 0)) <|
      TAlphaVar.there (freshVar_injective ((A).fv ∪ (B).fv) (by decide)) dv_x_y <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy000 A B))).fv ∪ ((Class.cv (alphaDummy001 A
            B))).fv) (by decide))
        (freshVar_injective (((Class.cv x)).fv ∪ ((Class.cv y)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0010 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0011 x y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0010 A B) 1))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0011 x y) 1)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy005 A B))).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy007 x y))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0014 A B) 1))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0015 x y) 1)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0014 A B) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0015 x y) 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0012 A B) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 x y) 0)) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <|
          TAlphaWff.neg (splitAlpha0000 x y A B)) <| TAlphaWff.classMem
        (TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0012 A B) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 x y) 0)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0012 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 x y) 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0012 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 x y) 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])

theorem wpp_notmem_0072 (A B : Class) : (alphaDummy034 A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0073 (x y : Var) : (alphaDummy035 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0074 (A B : Class) : (alphaDummy036 A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0075 (x y : Var) : (alphaDummy037 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0076 (A B : Class) : (alphaDummy038 A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0077 (x y : Var) : (alphaDummy039 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0003` used by `nominalDfXp`. -/
@[expose]
noncomputable def wppRefl0003 (x y : Var) (A B : Class) :
    TReflOn [((alphaDummy020 A B), (alphaDummy023 x y)), ((alphaDummy019 A B), (alphaDummy022 x y)),
      ((alphaDummy018 A B), (alphaDummy021 x y)), ((alphaDummy016 A B), (alphaDummy017 x y)),
      ((alphaDummy012 A B), (alphaDummy014 x y)), ((alphaDummy013 A B), (alphaDummy015 x y)),
      ((alphaDummy038 A B), (alphaDummy039 x y)), ((alphaDummy036 A B), (alphaDummy037 x y)),
      ((alphaDummy005 A B), (alphaDummy007 x y)), ((alphaDummy004 A B), (alphaDummy006 x y)),
      ((alphaDummy034 A B), (alphaDummy035 x y)), ((alphaDummy008 A B), (alphaDummy009 x y)),
      ((alphaDummy001 A B), y), ((alphaDummy000 A B), x), ((alphaDummy002 A B),
      (alphaDummy003 x y A B))] ((synC1c)).fv := by
  intro u hu
  exact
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
                (TAlphaVar.there (fun h_eq => ((wpp_notmem_0076 A B)) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0077 x y)) (h_eq ▸ hu))
                  (TAlphaVar.there (fun h_eq => ((wpp_notmem_0074 A B)) (h_eq ▸ hu))
                    (fun h_eq => ((wpp_notmem_0075 x y)) (h_eq ▸ hu))
                    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0012 A B)) (h_eq ▸ hu))
                      (fun h_eq => ((wpp_notmem_0013 x y)) (h_eq ▸ hu))
                      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0010 A B)) (h_eq ▸ hu))
                        (fun h_eq => ((wpp_notmem_0011 x y)) (h_eq ▸ hu))
                        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0072 A B)) (h_eq ▸ hu))
                          (fun h_eq => ((wpp_notmem_0073 x y)) (h_eq ▸ hu))
                          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0006 A B)) (h_eq ▸ hu))
                            (fun h_eq => ((wpp_notmem_0007 x y)) (h_eq ▸ hu))
                            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0004 A B)) (h_eq ▸ hu))
                              (fun h_eq => ((wpp_notmem_0005 y)) (h_eq ▸ hu)) (TAlphaVar.there
                                (fun h_eq => ((wpp_notmem_0002 A B)) (h_eq ▸ hu))
                                (fun h_eq => ((wpp_notmem_0003 x)) (h_eq ▸ hu)) (TAlphaVar.there
                                  (fun h_eq => ((wpp_notmem_0000 A B)) (h_eq ▸ hu))
                                  (fun h_eq => ((wpp_notmem_0001 x y A B)) (h_eq ▸ hu))
                                  (TAlphaVar.free (by simp) (by simp)))))))))))))))))

theorem wpp_notmem_0078 (A B : Class) : (alphaDummy034 A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0079 (x y : Var) : (alphaDummy035 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0080 (A B : Class) : (alphaDummy036 A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0081 (x y : Var) : (alphaDummy037 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0082 (A B : Class) : (alphaDummy038 A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0083 (x y : Var) : (alphaDummy039 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0004` used by `nominalDfXp`. -/
@[expose]
noncomputable def wppRefl0004 (x y : Var) (A B : Class) :
    TReflOn [((alphaDummy020 A B), (alphaDummy023 x y)), ((alphaDummy019 A B), (alphaDummy022 x y)),
      ((alphaDummy018 A B), (alphaDummy021 x y)), ((alphaDummy016 A B), (alphaDummy017 x y)),
      ((alphaDummy012 A B), (alphaDummy014 x y)), ((alphaDummy013 A B), (alphaDummy015 x y)),
      ((alphaDummy038 A B), (alphaDummy039 x y)), ((alphaDummy036 A B), (alphaDummy037 x y)),
      ((alphaDummy005 A B), (alphaDummy007 x y)), ((alphaDummy004 A B), (alphaDummy006 x y)),
      ((alphaDummy034 A B), (alphaDummy035 x y)), ((alphaDummy008 A B), (alphaDummy009 x y)),
      ((alphaDummy001 A B), y), ((alphaDummy000 A B), x), ((alphaDummy002 A B),
      (alphaDummy003 x y A B))] ((synC0)).fv := by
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
                (TAlphaVar.there (fun h_eq => ((wpp_notmem_0082 A B)) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0083 x y)) (h_eq ▸ hu))
                  (TAlphaVar.there (fun h_eq => ((wpp_notmem_0080 A B)) (h_eq ▸ hu))
                    (fun h_eq => ((wpp_notmem_0081 x y)) (h_eq ▸ hu))
                    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0038 A B)) (h_eq ▸ hu))
                      (fun h_eq => ((wpp_notmem_0039 x y)) (h_eq ▸ hu))
                      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0036 A B)) (h_eq ▸ hu))
                        (fun h_eq => ((wpp_notmem_0037 x y)) (h_eq ▸ hu))
                        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0078 A B)) (h_eq ▸ hu))
                          (fun h_eq => ((wpp_notmem_0079 x y)) (h_eq ▸ hu))
                          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0032 A B)) (h_eq ▸ hu))
                            (fun h_eq => ((wpp_notmem_0033 x y)) (h_eq ▸ hu))
                            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0030 A B)) (h_eq ▸ hu))
                              (fun h_eq => ((wpp_notmem_0031 y)) (h_eq ▸ hu)) (TAlphaVar.there
                                (fun h_eq => ((wpp_notmem_0028 A B)) (h_eq ▸ hu))
                                (fun h_eq => ((wpp_notmem_0029 x)) (h_eq ▸ hu)) (TAlphaVar.there
                                  (fun h_eq => ((wpp_notmem_0026 A B)) (h_eq ▸ hu))
                                  (fun h_eq => ((wpp_notmem_0027 x y A B)) (h_eq ▸ hu))
                                  (TAlphaVar.free (by simp) (by simp)))))))))))))))))

/-- Alpha certificate `splitAlpha0002` used by `nominalDfXp`. -/
@[expose]
noncomputable def splitAlpha0002 (x y : Var) (A B : Class) :
    TAlphaWff [((alphaDummy020 A B), (alphaDummy023 x y)), ((alphaDummy019 A B),
      (alphaDummy022 x y)), ((alphaDummy018 A B), (alphaDummy021 x y)), ((alphaDummy016 A B),
      (alphaDummy017 x y)), ((alphaDummy012 A B), (alphaDummy014 x y)), ((alphaDummy013 A B),
      (alphaDummy015 x y)), ((alphaDummy038 A B), (alphaDummy039 x y)), ((alphaDummy036 A B),
      (alphaDummy037 x y)), ((alphaDummy005 A B), (alphaDummy007 x y)), ((alphaDummy004 A B),
      (alphaDummy006 x y)), ((alphaDummy034 A B), (alphaDummy035 x y)), ((alphaDummy008 A B),
      (alphaDummy009 x y)), ((alphaDummy001 A B), y), ((alphaDummy000 A B), x),
      ((alphaDummy002 A B), (alphaDummy003 x y A B))]
      (Wff.imp (Wff.classEq (synCin (Class.cv (alphaDummy019 A B)) (Class.cv (alphaDummy020 A B)))
      (synC0)) (Wff.neg (Wff.classEq (Class.cv (alphaDummy018 A B))
      (synCun (Class.cv (alphaDummy019 A B)) (Class.cv (alphaDummy020 A B))))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (alphaDummy022 x y)) (Class.cv (alphaDummy023 x y)))
      (synC0)) (Wff.neg (Wff.classEq (Class.cv (alphaDummy021 x y))
      (synCun (Class.cv (alphaDummy022 x y)) (Class.cv (alphaDummy023 x y)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0018 A B) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0019 x y) 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0016 A B) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0017 x y) 0)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (alphaDummy012 A B))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (alphaDummy014 x y))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0022 A B) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0023 x y) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0020 A B) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0021 x y) 0)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.neg <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy012 A B))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy014 x y))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy012 A B))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy014 x y))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0026 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0027 x y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0024 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0025 x y) 0)) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy012 A B))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy014 x y))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0030 A B) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0031 x y) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0028 A B) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0029 x y) 0)) <| TAlphaVar.here _ _ _

theorem wpp_notmem_0084 (A B : Class) : (alphaDummy034 A B) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0085 (x y : Var) : (alphaDummy035 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0086 (A B : Class) : (alphaDummy036 A B) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0087 (x y : Var) : (alphaDummy037 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0088 (A B : Class) : (alphaDummy038 A B) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0089 (x y : Var) : (alphaDummy039 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0005` used by `nominalDfXp`. -/
@[expose]
noncomputable def wppRefl0005 (x y : Var) (A B : Class) :
    TReflOn [((alphaDummy016 A B), (alphaDummy017 x y)), ((alphaDummy012 A B), (alphaDummy014 x y)),
      ((alphaDummy013 A B), (alphaDummy015 x y)), ((alphaDummy038 A B), (alphaDummy039 x y)),
      ((alphaDummy036 A B), (alphaDummy037 x y)), ((alphaDummy005 A B), (alphaDummy007 x y)),
      ((alphaDummy004 A B), (alphaDummy006 x y)), ((alphaDummy034 A B), (alphaDummy035 x y)),
      ((alphaDummy008 A B), (alphaDummy009 x y)), ((alphaDummy001 A B), y), ((alphaDummy000 A B),
      x), ((alphaDummy002 A B), (alphaDummy003 x y A B))] ((synCnnc)).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0070 A B)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0071 x y)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0068 A B)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0069 x y)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0066 A B)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0067 x y)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0088 A B)) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0089 x y)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0086 A B)) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0087 x y)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => ((wpp_notmem_0064 A B)) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0065 x y)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => ((wpp_notmem_0062 A B)) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0063 x y)) (h_eq ▸ hu))
                  (TAlphaVar.there (fun h_eq => ((wpp_notmem_0084 A B)) (h_eq ▸ hu))
                    (fun h_eq => ((wpp_notmem_0085 x y)) (h_eq ▸ hu))
                    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0058 A B)) (h_eq ▸ hu))
                      (fun h_eq => ((wpp_notmem_0059 x y)) (h_eq ▸ hu))
                      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0056 A B)) (h_eq ▸ hu))
                        (fun h_eq => ((wpp_notmem_0057 y)) (h_eq ▸ hu))
                        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0054 A B)) (h_eq ▸ hu))
                          (fun h_eq => ((wpp_notmem_0055 x)) (h_eq ▸ hu))
                          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0052 A B)) (h_eq ▸ hu))
                            (fun h_eq => ((wpp_notmem_0053 x y A B)) (h_eq ▸ hu))
                            (TAlphaVar.free (by simp) (by simp))))))))))))))

/-- Alpha certificate `splitAlpha0003` used by `nominalDfXp`. -/
@[expose]
noncomputable def splitAlpha0003 (x y : Var) (A B : Class) :
    TAlphaWff [((alphaDummy038 A B), (alphaDummy039 x y)), ((alphaDummy036 A B),
      (alphaDummy037 x y)), ((alphaDummy005 A B), (alphaDummy007 x y)), ((alphaDummy004 A B),
      (alphaDummy006 x y)), ((alphaDummy034 A B), (alphaDummy035 x y)), ((alphaDummy008 A B),
      (alphaDummy009 x y)), ((alphaDummy001 A B), y), ((alphaDummy000 A B), x),
      ((alphaDummy002 A B), (alphaDummy003 x y A B))]
      (Wff.imp (Wff.classMem (Class.cv (alphaDummy038 A B))
      (synCphi (Class.cv (alphaDummy005 A B))))
      (Wff.neg (Wff.classMem (Class.cv (alphaDummy038 A B))
      (synCphi (Class.cv (alphaDummy005 A B))))))
      (Wff.imp (Wff.classMem (Class.cv (alphaDummy039 x y))
      (synCphi (Class.cv (alphaDummy007 x y))))
      (Wff.neg (Wff.classMem (Class.cv (alphaDummy039 x y))
      (synCphi (Class.cv (alphaDummy007 x y)))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0010 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0011 x y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0010 A B) 1))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0011 x y) 1)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0040 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0041 x y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0038 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0039 x y) 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy005 A B))).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy007 x y))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0014 A B) 1))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0015 x y) 1)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0014 A B) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0015 x y) 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0012 A B) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 x y) 0)) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <|
          TAlphaWff.neg (splitAlpha0002 x y A B)) <| TAlphaWff.classMem
        (TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0012 A B) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 x y) 0)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0012 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 x y) 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0012 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 x y) 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])

theorem wpp_notmem_0090 (A B : Class) : (alphaDummy002 A B) ∉ ((synCcompl (synCsn (synC0c)))).fv :=
  by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0091 (x y : Var) (A B : Class) :
    (alphaDummy003 x y A B) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0092 (A B : Class) : (alphaDummy000 A B) ∉ ((synCcompl (synCsn (synC0c)))).fv :=
  by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0093 (x : Var) : x ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0094 (A B : Class) : (alphaDummy001 A B) ∉ ((synCcompl (synCsn (synC0c)))).fv :=
  by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0095 (y : Var) : y ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0096 (A B : Class) : (alphaDummy008 A B) ∉ ((synCcompl (synCsn (synC0c)))).fv :=
  by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0097 (x y : Var) : (alphaDummy009 x y) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0098 (A B : Class) : (alphaDummy034 A B) ∉ ((synCcompl (synCsn (synC0c)))).fv :=
  by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0099 (x y : Var) : (alphaDummy035 x y) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0100 (A B : Class) : (alphaDummy004 A B) ∉ ((synCcompl (synCsn (synC0c)))).fv :=
  by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0101 (x y : Var) : (alphaDummy006 x y) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0102 (A B : Class) : (alphaDummy005 A B) ∉ ((synCcompl (synCsn (synC0c)))).fv :=
  by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0103 (x y : Var) : (alphaDummy007 x y) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0104 (A B : Class) : (alphaDummy036 A B) ∉ ((synCcompl (synCsn (synC0c)))).fv :=
  by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0105 (x y : Var) : (alphaDummy037 x y) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0006` used by `nominalDfXp`. -/
@[expose]
noncomputable def wppRefl0006 (x y : Var) (A B : Class) :
    TReflOn [((alphaDummy036 A B), (alphaDummy037 x y)), ((alphaDummy005 A B), (alphaDummy007 x y)),
      ((alphaDummy004 A B), (alphaDummy006 x y)), ((alphaDummy034 A B), (alphaDummy035 x y)),
      ((alphaDummy008 A B), (alphaDummy009 x y)), ((alphaDummy001 A B), y), ((alphaDummy000 A B),
      x), ((alphaDummy002 A B), (alphaDummy003 x y A B))] ((synCcompl (synCsn (synC0c)))).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0104 A B)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0105 x y)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0102 A B)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0103 x y)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0100 A B)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0101 x y)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0098 A B)) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0099 x y)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0096 A B)) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0097 x y)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => ((wpp_notmem_0094 A B)) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0095 y)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => ((wpp_notmem_0092 A B)) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0093 x)) (h_eq ▸ hu))
                  (TAlphaVar.there (fun h_eq => ((wpp_notmem_0090 A B)) (h_eq ▸ hu))
                    (fun h_eq => ((wpp_notmem_0091 x y A B)) (h_eq ▸ hu))
                    (TAlphaVar.free (by simp) (by simp))))))))))

/-- Alpha certificate `splitAlpha0004` used by `nominalDfXp`. -/
@[expose]
noncomputable def splitAlpha0004 (x y : Var) (A B : Class) (dv_x_y : x ≠ y) :
    TAlphaWff [((alphaDummy001 A B), y), ((alphaDummy000 A B), x), ((alphaDummy002 A B),
      (alphaDummy003 x y A B))] (Wff.classEq (Class.cv (alphaDummy002 A B))
      (synCop (Class.cv (alphaDummy000 A B)) (Class.cv (alphaDummy001 A B))))
      (Wff.classEq (Class.cv (alphaDummy003 x y A B)) (synCop (Class.cv x) (Class.cv y))) :=
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (Ne.symm (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0002 A B) 0)))
        (Ne.symm (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0003 x y A B) 0))) <| TAlphaVar.there
        (Ne.symm (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0000 A B) 0)))
        (Ne.symm (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0001 x y A B) 0))) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex (TAlphaWff.neg (splitAlpha0001 x y A B dv_x_y))) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conjSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0032 A B) 1))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0034 x y) 1)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0032 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0034 x y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0036 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0037 x y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0033 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0035 x y) 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy000 A B))).fv ∪ ((Class.cv (alphaDummy001 A
            B))).fv) (by decide))
        (freshVar_injective (((Class.cv x)).fv ∪ ((Class.cv y)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg (TAlphaWff.neg (splitAlpha0003 x y A B))) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])

theorem focused_notmem_0000 (A B : Class) : (alphaDummy002 A B) ∉ A.fv := by
  change
    freshVar
        (({ (alphaDummy000 A B) } : Finset Var) ∪ ({ (alphaDummy001 A B) } : Finset Var) ∪
          ((synWa (Wff.classMem (Class.cv (alphaDummy000 A B)) A)
              (Wff.classMem (Class.cv (alphaDummy001 A B)) B))).fv)
        0 ∉
      A.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0
      (fun u hu => Finset.mem_union_right _
          (((fv_syn_wa (Wff.classMem (Class.cv (alphaDummy000 A B)) A)
                (Wff.classMem (Class.cv (alphaDummy001 A B)) B)).symm ▸ (Finset.mem_union_left _
              (((fv_wff_classMem (Class.cv (alphaDummy000 A B)) A).symm ▸
                (Finset.mem_union_right _ (hu))))))))

theorem wpp_notmem_0106 (A B : Class) : (alphaDummy002 A B) ∉ (A).fv := by
  exact (focused_notmem_0000 A B)

theorem focused_notmem_0001 (x y : Var) (A B : Class) : (alphaDummy003 x y A B) ∉ A.fv := by
  change
    freshVar
        (({ x } : Finset Var) ∪ ({ y } : Finset Var) ∪
          ((synWa (Wff.classMem (Class.cv x) A) (Wff.classMem (Class.cv y) B))).fv)
        0 ∉
      A.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0
      (fun u hu => Finset.mem_union_right _ (((fv_syn_wa (Wff.classMem (Class.cv x) A)
                (Wff.classMem (Class.cv y) B)).symm ▸ (Finset.mem_union_left _
              (((fv_wff_classMem (Class.cv x) A).symm ▸ (Finset.mem_union_right _ (hu))))))))

theorem wpp_notmem_0107 (x y : Var) (A B : Class) : (alphaDummy003 x y A B) ∉ (A).fv := by
  exact (focused_notmem_0001 x y A B)

theorem focused_notmem_0002 (A B : Class) : (alphaDummy000 A B) ∉ A.fv := by
  change freshVar ((A).fv ∪ (B).fv) 0 ∉ A.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0
      (fun u hu => Finset.mem_union_left _ (hu))

theorem wpp_notmem_0108 (A B : Class) : (alphaDummy000 A B) ∉ (A).fv := by
  exact (focused_notmem_0002 A B)

theorem wpp_notmem_0109 (x : Var) (A : Class) (dv_A_x : x ∉ A.fv) : x ∉ (A).fv := by
  exact dv_A_x

theorem focused_notmem_0003 (A B : Class) : (alphaDummy001 A B) ∉ A.fv := by
  change freshVar ((A).fv ∪ (B).fv) 1 ∉ A.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 1
      (fun u hu => Finset.mem_union_left _ (hu))

theorem wpp_notmem_0110 (A B : Class) : (alphaDummy001 A B) ∉ (A).fv := by
  exact (focused_notmem_0003 A B)

theorem wpp_notmem_0111 (y : Var) (A : Class) (dv_A_y : y ∉ A.fv) : y ∉ (A).fv := by
  exact dv_A_y

/-- Reflexivity certificate `wpp_refl_0007` used by `nominalDfXp`. -/
@[expose]
noncomputable def wppRefl0007 (x y : Var) (A B : Class) (dv_A_x : x ∉ A.fv) (dv_A_y : y ∉ A.fv) :
    TReflOn [((alphaDummy001 A B), y), ((alphaDummy000 A B), x), ((alphaDummy002 A B),
      (alphaDummy003 x y A B))] (A).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0110 A B)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0111 y A dv_A_y)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0108 A B)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0109 x A dv_A_x)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0106 A B)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0107 x y A B)) (h_eq ▸ hu)) (TAlphaVar.free (by simp) (by
              simp)))))

theorem focused_notmem_0004 (A B : Class) : (alphaDummy002 A B) ∉ B.fv := by
  change
    freshVar
        (({ (alphaDummy000 A B) } : Finset Var) ∪ ({ (alphaDummy001 A B) } : Finset Var) ∪
          ((synWa (Wff.classMem (Class.cv (alphaDummy000 A B)) A)
              (Wff.classMem (Class.cv (alphaDummy001 A B)) B))).fv)
        0 ∉
      B.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0
      (fun u hu => Finset.mem_union_right _
          (((fv_syn_wa (Wff.classMem (Class.cv (alphaDummy000 A B)) A)
                (Wff.classMem (Class.cv (alphaDummy001 A B)) B)).symm ▸ (Finset.mem_union_right _
              (((fv_wff_classMem (Class.cv (alphaDummy001 A B)) B).symm ▸
                (Finset.mem_union_right _ (hu))))))))

theorem wpp_notmem_0112 (A B : Class) : (alphaDummy002 A B) ∉ (B).fv := by
  exact (focused_notmem_0004 A B)

theorem focused_notmem_0005 (x y : Var) (A B : Class) : (alphaDummy003 x y A B) ∉ B.fv := by
  change
    freshVar
        (({ x } : Finset Var) ∪ ({ y } : Finset Var) ∪
          ((synWa (Wff.classMem (Class.cv x) A) (Wff.classMem (Class.cv y) B))).fv)
        0 ∉
      B.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0
      (fun u hu => Finset.mem_union_right _ (((fv_syn_wa (Wff.classMem (Class.cv x) A)
                (Wff.classMem (Class.cv y) B)).symm ▸ (Finset.mem_union_right _
              (((fv_wff_classMem (Class.cv y) B).symm ▸ (Finset.mem_union_right _ (hu))))))))

theorem wpp_notmem_0113 (x y : Var) (A B : Class) : (alphaDummy003 x y A B) ∉ (B).fv := by
  exact (focused_notmem_0005 x y A B)

theorem focused_notmem_0006 (A B : Class) : (alphaDummy000 A B) ∉ B.fv := by
  change freshVar ((A).fv ∪ (B).fv) 0 ∉ B.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0
      (fun u hu => Finset.mem_union_right _ (hu))

theorem wpp_notmem_0114 (A B : Class) : (alphaDummy000 A B) ∉ (B).fv := by
  exact (focused_notmem_0006 A B)

theorem wpp_notmem_0115 (x : Var) (B : Class) (dv_B_x : x ∉ B.fv) : x ∉ (B).fv := by
  exact dv_B_x

theorem focused_notmem_0007 (A B : Class) : (alphaDummy001 A B) ∉ B.fv := by
  change freshVar ((A).fv ∪ (B).fv) 1 ∉ B.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 1
      (fun u hu => Finset.mem_union_right _ (hu))

theorem wpp_notmem_0116 (A B : Class) : (alphaDummy001 A B) ∉ (B).fv := by
  exact (focused_notmem_0007 A B)

theorem wpp_notmem_0117 (y : Var) (B : Class) (dv_B_y : y ∉ B.fv) : y ∉ (B).fv := by
  exact dv_B_y

/-- Reflexivity certificate `wpp_refl_0008` used by `nominalDfXp`. -/
@[expose]
noncomputable def wppRefl0008 (x y : Var) (A B : Class) (dv_B_x : x ∉ B.fv) (dv_B_y : y ∉ B.fv) :
    TReflOn [((alphaDummy001 A B), y), ((alphaDummy000 A B), x), ((alphaDummy002 A B),
      (alphaDummy003 x y A B))] (B).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0116 A B)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0117 y B dv_B_y)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0114 A B)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0115 x B dv_B_x)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0112 A B)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0113 x y A B)) (h_eq ▸ hu)) (TAlphaVar.free (by simp) (by
              simp)))))

end XpAlpha

open XpAlpha

/-- Checked nominal proof certificate identified upstream as `nominal_df_xp`. -/
@[expose]
noncomputable def nominalDfXp (x : Var) (y : Var) (A : Class) (B : Class)
    (dv_A_x : x ∉ A.fv) (dv_A_y : y ∉ A.fv) (dv_B_x : x ∉ B.fv) (dv_B_y : y ∉ B.fv)
    (dv_x_y : x ≠ y) :
    Nominal.NPrf
      (.classEq (synCxp A B)
        (synCopab x y (synWa (.classMem (.cv x) A) (.classMem (.cv y) B)))) :=
  by
  exact Nominal.alphaClassEq <| TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.ex <|
    TAlphaWff.conj (splitAlpha0004 x y A B dv_x_y) <| TAlphaWff.conj
      (TAlphaWff.classMem
          (TAlphaClass.cv <|
            TAlphaVar.there (freshVar_injective ((A).fv ∪ (B).fv) (by decide)) dv_x_y <|
            TAlphaVar.here _ _ _) <|
        TAlphaClass.reflOfReflOn
          ([((alphaDummy001 A B), y), ((alphaDummy000 A B), x), ((alphaDummy002 A B), (alphaDummy003
              x y A B))])
          A (wppRefl0007 x y A B dv_A_x dv_A_y)) <|
    TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
    TAlphaClass.reflOfReflOn
      ([((alphaDummy001 A B), y), ((alphaDummy000 A B), x), ((alphaDummy002 A B), (alphaDummy003 x y
          A B))])
      B (wppRefl0008 x y A B dv_B_x dv_B_y)

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
