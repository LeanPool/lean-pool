/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NominalAlphaTransport
public import LeanPool.NFWeakPartition.WPPCompactSyntaxFVExplicitPart010
public import LeanPool.NFWeakPartition.FocusedFVPaths

/-! NF weak partition development: NominalAlphaRepairedBase001034OpReflected001. -/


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

/-! Shared variables, support facts, and alpha certificates for `nominalDfOp`. -/


namespace OpAlpha

/-- Bound variable `alphaDummy000` used by `nominalDfOp`. -/
@[expose]
noncomputable def alphaDummy000 (A B : Class) : Var :=
  (freshVar ((A).fv ∪ (B).fv) 0)

/-- Bound variable `alphaDummy001` used by `nominalDfOp`. -/
@[expose]
noncomputable def alphaDummy001 (A B : Class) : Var :=
  (freshVar ((A).fv ∪ (B).fv) 1)

/-- Bound variable `alphaDummy002` used by `nominalDfOp`. -/
@[expose]
noncomputable def alphaDummy002 (A B : Class) : Var :=
  (freshVar (((synCcompl (Class.cab (alphaDummy000 A B) (synWrex (alphaDummy001 A B) A
    (Wff.classEq (Class.cv (alphaDummy000 A B)) (synCphi (Class.cv (alphaDummy001 A B)))))))).fv ∪
    ((synCcompl (Class.cab (alphaDummy000 A B) (synWrex (alphaDummy001 A B) B
    (Wff.classEq (Class.cv (alphaDummy000 A B)) (synCun (synCphi (Class.cv (alphaDummy001 A B)))
    (synCsn (synC0c)))))))).fv) 0)

/-- Bound variable `alphaDummy003` used by `nominalDfOp`. -/
@[expose]
noncomputable def alphaDummy003 (x y : Var) (A B : Class) : Var :=
  (freshVar (((synCcompl (Class.cab x (synWrex y A (Wff.classEq (Class.cv x)
    (synCphi (Class.cv y))))))).fv ∪ ((synCcompl (Class.cab x (synWrex y B (Wff.classEq (Class.cv x)
    (synCun (synCphi (Class.cv y)) (synCsn (synC0c)))))))).fv) 0)

/-- Bound variable `alphaDummy004` used by `nominalDfOp`. -/
@[expose]
noncomputable def alphaDummy004 (A B : Class) : Var :=
  (freshVar (((Class.cab (alphaDummy000 A B) (synWrex (alphaDummy001 A B) A
    (Wff.classEq (Class.cv (alphaDummy000 A B)) (synCphi (Class.cv (alphaDummy001 A B))))))).fv ∪
    ((Class.cab (alphaDummy000 A B) (synWrex (alphaDummy001 A B) A
    (Wff.classEq (Class.cv (alphaDummy000 A B)) (synCphi (Class.cv (alphaDummy001 A B))))))).fv) 0)

/-- Bound variable `alphaDummy005` used by `nominalDfOp`. -/
@[expose]
noncomputable def alphaDummy005 (x y : Var) (A : Class) : Var :=
  (freshVar (((Class.cab x (synWrex y A (Wff.classEq (Class.cv x) (synCphi (Class.cv y)))))).fv ∪
    ((Class.cab x (synWrex y A (Wff.classEq (Class.cv x) (synCphi (Class.cv y)))))).fv) 0)

/-- Bound variable `alphaDummy006` used by `nominalDfOp`. -/
@[expose]
noncomputable def alphaDummy006 (A B : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy001 A B))).fv) 0)

/-- Bound variable `alphaDummy007` used by `nominalDfOp`. -/
@[expose]
noncomputable def alphaDummy007 (A B : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy001 A B))).fv) 1)

/-- Bound variable `alphaDummy008` used by `nominalDfOp`. -/
@[expose]
noncomputable def alphaDummy008 (y : Var) : Var :=
  (freshVar (((Class.cv y)).fv) 0)

/-- Bound variable `alphaDummy009` used by `nominalDfOp`. -/
@[expose]
noncomputable def alphaDummy009 (y : Var) : Var :=
  (freshVar (((Class.cv y)).fv) 1)

/-- Bound variable `alphaDummy010` used by `nominalDfOp`. -/
@[expose]
noncomputable def alphaDummy010 (A B : Class) : Var :=
  (freshVar (((Wff.classMem (Class.cv (alphaDummy006 A B)) (synCnnc))).fv ∪
    ((synCplc (Class.cv (alphaDummy006 A B)) (synC1c))).fv ∪ ((Class.cv (alphaDummy006 A B))).fv) 0)

/-- Bound variable `alphaDummy011` used by `nominalDfOp`. -/
@[expose]
noncomputable def alphaDummy011 (y : Var) : Var :=
  (freshVar (((Wff.classMem (Class.cv (alphaDummy008 y)) (synCnnc))).fv ∪
    ((synCplc (Class.cv (alphaDummy008 y)) (synC1c))).fv ∪ ((Class.cv (alphaDummy008 y))).fv) 0)

/-- Bound variable `alphaDummy012` used by `nominalDfOp`. -/
@[expose]
noncomputable def alphaDummy012 (A B : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy006 A B))).fv ∪ ((synC1c)).fv) 0)

/-- Bound variable `alphaDummy013` used by `nominalDfOp`. -/
@[expose]
noncomputable def alphaDummy013 (A B : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy006 A B))).fv ∪ ((synC1c)).fv) 1)

/-- Bound variable `alphaDummy014` used by `nominalDfOp`. -/
@[expose]
noncomputable def alphaDummy014 (A B : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy006 A B))).fv ∪ ((synC1c)).fv) 2)

/-- Bound variable `alphaDummy015` used by `nominalDfOp`. -/
@[expose]
noncomputable def alphaDummy015 (y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy008 y))).fv ∪ ((synC1c)).fv) 0)

/-- Bound variable `alphaDummy016` used by `nominalDfOp`. -/
@[expose]
noncomputable def alphaDummy016 (y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy008 y))).fv ∪ ((synC1c)).fv) 1)

/-- Bound variable `alphaDummy017` used by `nominalDfOp`. -/
@[expose]
noncomputable def alphaDummy017 (y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy008 y))).fv ∪ ((synC1c)).fv) 2)

/-- Bound variable `alphaDummy018` used by `nominalDfOp`. -/
@[expose]
noncomputable def alphaDummy018 (A B : Class) : Var :=
  (freshVar (((synCnin (Class.cv (alphaDummy013 A B)) (Class.cv (alphaDummy014 A B)))).fv ∪
    ((synCnin (Class.cv (alphaDummy013 A B)) (Class.cv (alphaDummy014 A B)))).fv) 0)

/-- Bound variable `alphaDummy019` used by `nominalDfOp`. -/
@[expose]
noncomputable def alphaDummy019 (y : Var) : Var :=
  (freshVar (((synCnin (Class.cv (alphaDummy016 y)) (Class.cv (alphaDummy017 y)))).fv ∪
    ((synCnin (Class.cv (alphaDummy016 y)) (Class.cv (alphaDummy017 y)))).fv) 0)

/-- Bound variable `alphaDummy020` used by `nominalDfOp`. -/
@[expose]
noncomputable def alphaDummy020 (A B : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy013 A B))).fv ∪ ((Class.cv (alphaDummy014 A B))).fv) 0)

/-- Bound variable `alphaDummy021` used by `nominalDfOp`. -/
@[expose]
noncomputable def alphaDummy021 (y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy016 y))).fv ∪ ((Class.cv (alphaDummy017 y))).fv) 0)

/-- Bound variable `alphaDummy022` used by `nominalDfOp`. -/
@[expose]
noncomputable def alphaDummy022 (A B : Class) : Var :=
  (freshVar (((synCcompl (Class.cv (alphaDummy013 A B)))).fv ∪
    ((synCcompl (Class.cv (alphaDummy014 A B)))).fv) 0)

/-- Bound variable `alphaDummy023` used by `nominalDfOp`. -/
@[expose]
noncomputable def alphaDummy023 (y : Var) : Var :=
  (freshVar (((synCcompl (Class.cv (alphaDummy016 y)))).fv ∪
    ((synCcompl (Class.cv (alphaDummy017 y)))).fv) 0)

/-- Bound variable `alphaDummy024` used by `nominalDfOp`. -/
@[expose]
noncomputable def alphaDummy024 (A B : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy013 A B))).fv ∪ ((Class.cv (alphaDummy013 A B))).fv) 0)

/-- Bound variable `alphaDummy025` used by `nominalDfOp`. -/
@[expose]
noncomputable def alphaDummy025 (y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy016 y))).fv ∪ ((Class.cv (alphaDummy016 y))).fv) 0)

/-- Bound variable `alphaDummy026` used by `nominalDfOp`. -/
@[expose]
noncomputable def alphaDummy026 (A B : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy014 A B))).fv ∪ ((Class.cv (alphaDummy014 A B))).fv) 0)

/-- Bound variable `alphaDummy027` used by `nominalDfOp`. -/
@[expose]
noncomputable def alphaDummy027 (y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy017 y))).fv ∪ ((Class.cv (alphaDummy017 y))).fv) 0)

/-- Bound variable `alphaDummy028` used by `nominalDfOp`. -/
@[expose]
noncomputable def alphaDummy028 (A B : Class) : Var :=
  (freshVar (((Class.cab (alphaDummy000 A B) (synWrex (alphaDummy001 A B) B
    (Wff.classEq (Class.cv (alphaDummy000 A B)) (synCun (synCphi (Class.cv (alphaDummy001 A B)))
    (synCsn (synC0c))))))).fv ∪ ((Class.cab (alphaDummy000 A B) (synWrex (alphaDummy001 A B) B
    (Wff.classEq (Class.cv (alphaDummy000 A B)) (synCun (synCphi (Class.cv (alphaDummy001 A B)))
    (synCsn (synC0c))))))).fv) 0)

/-- Bound variable `alphaDummy029` used by `nominalDfOp`. -/
@[expose]
noncomputable def alphaDummy029 (x y : Var) (B : Class) : Var :=
  (freshVar (((Class.cab x (synWrex y B (Wff.classEq (Class.cv x) (synCun (synCphi (Class.cv y))
    (synCsn (synC0c))))))).fv ∪ ((Class.cab x (synWrex y B (Wff.classEq (Class.cv x)
    (synCun (synCphi (Class.cv y)) (synCsn (synC0c))))))).fv) 0)

/-- Bound variable `alphaDummy030` used by `nominalDfOp`. -/
@[expose]
noncomputable def alphaDummy030 (A B : Class) : Var :=
  (freshVar (((synCcompl (synCphi (Class.cv (alphaDummy001 A B))))).fv ∪
    ((synCcompl (synCsn (synC0c)))).fv) 0)

/-- Bound variable `alphaDummy031` used by `nominalDfOp`. -/
@[expose]
noncomputable def alphaDummy031 (y : Var) : Var :=
  (freshVar (((synCcompl (synCphi (Class.cv y)))).fv ∪ ((synCcompl (synCsn (synC0c)))).fv) 0)

/-- Bound variable `alphaDummy032` used by `nominalDfOp`. -/
@[expose]
noncomputable def alphaDummy032 (A B : Class) : Var :=
  (freshVar (((synCphi (Class.cv (alphaDummy001 A B)))).fv ∪
    ((synCphi (Class.cv (alphaDummy001 A B)))).fv) 0)

/-- Bound variable `alphaDummy033` used by `nominalDfOp`. -/
@[expose]
noncomputable def alphaDummy033 (y : Var) : Var :=
  (freshVar (((synCphi (Class.cv y))).fv ∪ ((synCphi (Class.cv y))).fv) 0)

theorem fresh_000 (A B : Class) :
    (alphaDummy004 A B) ∉ (((Class.cab (alphaDummy000 A B) (synWrex (alphaDummy001 A B) A
      (Wff.classEq (Class.cv (alphaDummy000 A B)) (synCphi (Class.cv (alphaDummy001 A B))))))).fv ∪
      ((Class.cab (alphaDummy000 A B) (synWrex (alphaDummy001 A B) A
      (Wff.classEq (Class.cv (alphaDummy000 A B)) (synCphi (Class.cv (alphaDummy001 A B))))))).fv)
      := by
  exact
    freshVar_not_mem
      (((Class.cab (alphaDummy000 A B) (synWrex (alphaDummy001 A B) A
              (Wff.classEq (Class.cv (alphaDummy000 A B))
                (synCphi (Class.cv (alphaDummy001 A B))))))).fv ∪ ((Class.cab (alphaDummy000 A B)
            (synWrex (alphaDummy001 A B) A (Wff.classEq (Class.cv (alphaDummy000 A B))
                (synCphi (Class.cv (alphaDummy001 A B))))))).fv)
      0

theorem fresh_001 (A B : Class) :
    (alphaDummy028 A B) ∉ (((Class.cab (alphaDummy000 A B) (synWrex (alphaDummy001 A B) B
      (Wff.classEq (Class.cv (alphaDummy000 A B)) (synCun (synCphi (Class.cv (alphaDummy001 A B)))
      (synCsn (synC0c))))))).fv ∪ ((Class.cab (alphaDummy000 A B) (synWrex (alphaDummy001 A B) B
      (Wff.classEq (Class.cv (alphaDummy000 A B)) (synCun (synCphi (Class.cv (alphaDummy001 A B)))
      (synCsn (synC0c))))))).fv) := by
  exact
    freshVar_not_mem
      (((Class.cab (alphaDummy000 A B) (synWrex (alphaDummy001 A B) B
              (Wff.classEq (Class.cv (alphaDummy000 A B))
                (synCun (synCphi (Class.cv (alphaDummy001 A B))) (synCsn (synC0c))))))).fv ∪
        ((Class.cab (alphaDummy000 A B) (synWrex (alphaDummy001 A B) B
              (Wff.classEq (Class.cv (alphaDummy000 A B))
                (synCun (synCphi (Class.cv (alphaDummy001 A B))) (synCsn (synC0c))))))).fv)
      0

theorem fresh_002 (x y : Var) (A : Class) :
    (alphaDummy005 x y A) ∉ (((Class.cab x (synWrex y A (Wff.classEq (Class.cv x)
      (synCphi (Class.cv y)))))).fv ∪ ((Class.cab x (synWrex y A (Wff.classEq (Class.cv x)
      (synCphi (Class.cv y)))))).fv) := by
  exact
    freshVar_not_mem
      (((Class.cab x (synWrex y A (Wff.classEq (Class.cv x) (synCphi (Class.cv y)))))).fv ∪
        ((Class.cab x (synWrex y A (Wff.classEq (Class.cv x) (synCphi (Class.cv y)))))).fv)
      0

theorem fresh_003 (x y : Var) (B : Class) :
    (alphaDummy029 x y B) ∉ (((Class.cab x (synWrex y B (Wff.classEq (Class.cv x)
      (synCun (synCphi (Class.cv y)) (synCsn (synC0c))))))).fv ∪
      ((Class.cab x (synWrex y B (Wff.classEq (Class.cv x) (synCun (synCphi (Class.cv y))
      (synCsn (synC0c))))))).fv) := by
  exact
    freshVar_not_mem
      (((Class.cab x (synWrex y B (Wff.classEq (Class.cv x)
                (synCun (synCphi (Class.cv y)) (synCsn (synC0c))))))).fv ∪ ((Class.cab x
            (synWrex y B (Wff.classEq (Class.cv x)
                (synCun (synCphi (Class.cv y)) (synCsn (synC0c))))))).fv)
      0

theorem fresh_030 (A B : Class) :
    (alphaDummy002 A B) ∉ (((synCcompl (Class.cab (alphaDummy000 A B) (synWrex (alphaDummy001 A B) A
      (Wff.classEq (Class.cv (alphaDummy000 A B)) (synCphi (Class.cv (alphaDummy001 A B)))))))).fv ∪
      ((synCcompl (Class.cab (alphaDummy000 A B) (synWrex (alphaDummy001 A B) B
      (Wff.classEq (Class.cv (alphaDummy000 A B)) (synCun (synCphi (Class.cv (alphaDummy001 A B)))
      (synCsn (synC0c)))))))).fv) := by
  exact
    freshVar_not_mem
      (((synCcompl (Class.cab (alphaDummy000 A B) (synWrex (alphaDummy001 A B) A
                (Wff.classEq (Class.cv (alphaDummy000 A B))
                  (synCphi (Class.cv (alphaDummy001 A B)))))))).fv ∪ ((synCcompl
            (Class.cab (alphaDummy000 A B) (synWrex (alphaDummy001 A B) B
                (Wff.classEq (Class.cv (alphaDummy000 A B))
                  (synCun (synCphi (Class.cv (alphaDummy001 A B))) (synCsn (synC0c)))))))).fv)
      0

theorem fresh_031 (x y : Var) (A B : Class) :
    (alphaDummy003 x y A B) ∉ (((synCcompl (Class.cab x (synWrex y A (Wff.classEq (Class.cv x)
      (synCphi (Class.cv y))))))).fv ∪
      ((synCcompl (Class.cab x (synWrex y B (Wff.classEq (Class.cv x) (synCun (synCphi (Class.cv y))
      (synCsn (synC0c)))))))).fv) := by
  exact
    freshVar_not_mem
      (((synCcompl (Class.cab x
              (synWrex y A (Wff.classEq (Class.cv x) (synCphi (Class.cv y))))))).fv ∪
        ((synCcompl (Class.cab x (synWrex y B (Wff.classEq (Class.cv x)
                  (synCun (synCphi (Class.cv y)) (synCsn (synC0c)))))))).fv)
      0

theorem fresh_040 (A B : Class) : (alphaDummy000 A B) ∉ ((A).fv ∪ (B).fv) := by
  exact freshVar_not_mem ((A).fv ∪ (B).fv) 0

theorem fresh_041 (A B : Class) : (alphaDummy001 A B) ∉ ((A).fv ∪ (B).fv) := by
  exact freshVar_not_mem ((A).fv ∪ (B).fv) 1

theorem support_mem_0000 (A B : Class) :
    (alphaDummy001 A B) ∈ (((Class.cv (alphaDummy001 A B))).fv) := by
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0001 (y : Var) : y ∈ (((Class.cv y)).fv) := by
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0002 (A B : Class) :
    (alphaDummy006 A B) ∈ (((Wff.classMem (Class.cv (alphaDummy006 A B)) (synCnnc))).fv ∪
      ((synCplc (Class.cv (alphaDummy006 A B)) (synC1c))).fv ∪ ((Class.cv (alphaDummy006 A B))).fv)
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

theorem support_mem_0003 (y : Var) :
    (alphaDummy008 y) ∈ (((Wff.classMem (Class.cv (alphaDummy008 y)) (synCnnc))).fv ∪
      ((synCplc (Class.cv (alphaDummy008 y)) (synC1c))).fv ∪ ((Class.cv (alphaDummy008 y))).fv) :=
  by
  with_reducible rw [Finset.mem_union]
  left
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_wff_classMem]
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0004 (A B : Class) :
    (alphaDummy006 A B) ∈ (((Class.cv (alphaDummy006 A B))).fv ∪ ((synC1c)).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0005 (y : Var) :
    (alphaDummy008 y) ∈ (((Class.cv (alphaDummy008 y))).fv ∪ ((synC1c)).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0006 (A B : Class) :
    (alphaDummy013 A B) ∈ (((synCnin (Class.cv (alphaDummy013 A B))
      (Class.cv (alphaDummy014 A B)))).fv ∪ ((synCnin (Class.cv (alphaDummy013 A B))
      (Class.cv (alphaDummy014 A B)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_cnin]
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0007 (y : Var) :
    (alphaDummy016 y) ∈ (((synCnin (Class.cv (alphaDummy016 y)) (Class.cv (alphaDummy017 y)))).fv ∪
      ((synCnin (Class.cv (alphaDummy016 y)) (Class.cv (alphaDummy017 y)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_cnin]
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0008 (A B : Class) :
    (alphaDummy013 A B) ∈ (((Class.cv (alphaDummy013 A B))).fv ∪
      ((Class.cv (alphaDummy014 A B))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0009 (y : Var) :
    (alphaDummy016 y) ∈ (((Class.cv (alphaDummy016 y))).fv ∪ ((Class.cv (alphaDummy017 y))).fv) :=
  by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0010 (A B : Class) :
    (alphaDummy014 A B) ∈ (((synCnin (Class.cv (alphaDummy013 A B))
      (Class.cv (alphaDummy014 A B)))).fv ∪ ((synCnin (Class.cv (alphaDummy013 A B))
      (Class.cv (alphaDummy014 A B)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_cnin]
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0011 (y : Var) :
    (alphaDummy017 y) ∈ (((synCnin (Class.cv (alphaDummy016 y)) (Class.cv (alphaDummy017 y)))).fv ∪
      ((synCnin (Class.cv (alphaDummy016 y)) (Class.cv (alphaDummy017 y)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_cnin]
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0012 (A B : Class) :
    (alphaDummy014 A B) ∈ (((Class.cv (alphaDummy013 A B))).fv ∪
      ((Class.cv (alphaDummy014 A B))).fv) := by
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0013 (y : Var) :
    (alphaDummy017 y) ∈ (((Class.cv (alphaDummy016 y))).fv ∪ ((Class.cv (alphaDummy017 y))).fv) :=
  by
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0014 (A B : Class) :
    (alphaDummy013 A B) ∈ (((synCcompl (Class.cv (alphaDummy013 A B)))).fv ∪
      ((synCcompl (Class.cv (alphaDummy014 A B)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_ccompl]
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0015 (y : Var) :
    (alphaDummy016 y) ∈ (((synCcompl (Class.cv (alphaDummy016 y)))).fv ∪
      ((synCcompl (Class.cv (alphaDummy017 y)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_ccompl]
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0016 (A B : Class) :
    (alphaDummy013 A B) ∈ (((Class.cv (alphaDummy013 A B))).fv ∪
      ((Class.cv (alphaDummy013 A B))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0017 (y : Var) :
    (alphaDummy016 y) ∈ (((Class.cv (alphaDummy016 y))).fv ∪ ((Class.cv (alphaDummy016 y))).fv) :=
  by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0018 (A B : Class) :
    (alphaDummy014 A B) ∈ (((synCcompl (Class.cv (alphaDummy013 A B)))).fv ∪
      ((synCcompl (Class.cv (alphaDummy014 A B)))).fv) := by
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_syn_ccompl]
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0019 (y : Var) :
    (alphaDummy017 y) ∈ (((synCcompl (Class.cv (alphaDummy016 y)))).fv ∪
      ((synCcompl (Class.cv (alphaDummy017 y)))).fv) := by
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_syn_ccompl]
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0020 (A B : Class) :
    (alphaDummy014 A B) ∈ (((Class.cv (alphaDummy014 A B))).fv ∪
      ((Class.cv (alphaDummy014 A B))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0021 (y : Var) :
    (alphaDummy017 y) ∈ (((Class.cv (alphaDummy017 y))).fv ∪ ((Class.cv (alphaDummy017 y))).fv) :=
  by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0022 (A B : Class) :
    (alphaDummy001 A B) ∈ (((synCcompl (synCphi (Class.cv (alphaDummy001 A B))))).fv ∪
      ((synCcompl (synCsn (synC0c)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_ccompl]
  rw [fv_syn_cphi]
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0023 (y : Var) :
    y ∈ (((synCcompl (synCphi (Class.cv y)))).fv ∪ ((synCcompl (synCsn (synC0c)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_ccompl]
  rw [fv_syn_cphi]
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0024 (A B : Class) :
    (alphaDummy001 A B) ∈ (((synCphi (Class.cv (alphaDummy001 A B)))).fv ∪
      ((synCphi (Class.cv (alphaDummy001 A B)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_cphi]
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0025 (y : Var) :
    y ∈ (((synCphi (Class.cv y))).fv ∪ ((synCphi (Class.cv y))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_cphi]
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem focused_notmem_0000 (A B : Class) : (alphaDummy001 A B) ∉ A.fv := by
  change freshVar ((A).fv ∪ (B).fv) 1 ∉ A.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 1
      (fun u hu => Finset.mem_union_left _ (hu))

theorem focused_notmem_0001 (A B : Class) : (alphaDummy000 A B) ∉ A.fv := by
  change freshVar ((A).fv ∪ (B).fv) 0 ∉ A.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0
      (fun u hu => Finset.mem_union_left _ (hu))

theorem focused_notmem_0002 (A B : Class) : (alphaDummy002 A B) ∉ A.fv := by
  change
    freshVar
        (((synCcompl (Class.cab (alphaDummy000 A B) (synWrex (alphaDummy001 A B) A
                  (Wff.classEq (Class.cv (alphaDummy000 A B))
                    (synCphi (Class.cv (alphaDummy001 A B)))))))).fv ∪ ((synCcompl
              (Class.cab (alphaDummy000 A B) (synWrex (alphaDummy001 A B) B
                  (Wff.classEq (Class.cv (alphaDummy000 A B))
                    (synCun (synCphi (Class.cv (alphaDummy001 A B)))
                      (synCsn (synC0c)))))))).fv)
        0 ∉
      A.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0
      (fun u hu => Finset.mem_union_left _ (((fv_syn_ccompl (Class.cab (alphaDummy000 A B)
                  (synWrex (alphaDummy001 A B) A (Wff.classEq (Class.cv (alphaDummy000 A B))
                      (synCphi (Class.cv (alphaDummy001 A B))))))).symm ▸
            (((fv_class_cab (alphaDummy000 A B) (synWrex (alphaDummy001 A B) A
                    (Wff.classEq (Class.cv (alphaDummy000 A B))
                      (synCphi (Class.cv (alphaDummy001 A B)))))).symm ▸ (Finset.mem_erase.mpr
                ⟨(fun h_eq => ((focused_notmem_0001 A B)) (h_eq ▸ hu)),
                  (((fv_syn_wrex (alphaDummy001 A B) A (Wff.classEq (Class.cv (alphaDummy000 A B))
                          (synCphi (Class.cv (alphaDummy001 A B))))).symm ▸
                    (Finset.mem_union_left _ (Finset.mem_erase.mpr
                        ⟨(fun h_eq => ((focused_notmem_0000 A B)) (h_eq ▸ hu)), (hu)⟩))))⟩))))))

theorem wpp_notmem_0000 (A B : Class) : (alphaDummy002 A B) ∉ (A).fv := by
  exact (focused_notmem_0002 A B)

theorem focused_notmem_0003 (x y : Var) (A B : Class) (dv_A_x : x ∉ A.fv) (dv_A_y : y ∉ A.fv) :
    (alphaDummy003 x y A B) ∉ A.fv := by
  change
    freshVar
        (((synCcompl (Class.cab x (synWrex y A
                  (Wff.classEq (Class.cv x) (synCphi (Class.cv y))))))).fv ∪ ((synCcompl
              (Class.cab x (synWrex y B (Wff.classEq (Class.cv x)
                    (synCun (synCphi (Class.cv y)) (synCsn (synC0c)))))))).fv)
        0 ∉
      A.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0
      (fun u hu => Finset.mem_union_left _ (((fv_syn_ccompl (Class.cab x (synWrex y A
                    (Wff.classEq (Class.cv x) (synCphi (Class.cv y)))))).symm ▸
            (((fv_class_cab x (synWrex y A
                    (Wff.classEq (Class.cv x) (synCphi (Class.cv y))))).symm ▸
              (Finset.mem_erase.mpr ⟨(fun h_eq => (dv_A_x) (h_eq ▸ hu)), (((fv_syn_wrex y A
                        (Wff.classEq (Class.cv x) (synCphi (Class.cv y)))).symm ▸
                    (Finset.mem_union_left _ (Finset.mem_erase.mpr
                        ⟨(fun h_eq => (dv_A_y) (h_eq ▸ hu)), (hu)⟩))))⟩))))))

theorem wpp_notmem_0001 (x y : Var) (A B : Class) (dv_A_x : x ∉ A.fv) (dv_A_y : y ∉ A.fv) :
    (alphaDummy003 x y A B) ∉ (A).fv := by
  exact (focused_notmem_0003 x y A B dv_A_x dv_A_y)

theorem focused_notmem_0004 (A B : Class) : (alphaDummy004 A B) ∉ A.fv := by
  change
    freshVar
        (((Class.cab (alphaDummy000 A B) (synWrex (alphaDummy001 A B) A
                (Wff.classEq (Class.cv (alphaDummy000 A B))
                  (synCphi (Class.cv (alphaDummy001 A B))))))).fv ∪ ((Class.cab (alphaDummy000 A B)
              (synWrex (alphaDummy001 A B) A (Wff.classEq (Class.cv (alphaDummy000 A B))
                  (synCphi (Class.cv (alphaDummy001 A B))))))).fv)
        0 ∉
      A.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0
      (fun u hu => Finset.mem_union_left _ (((fv_class_cab (alphaDummy000 A B)
                (synWrex (alphaDummy001 A B) A (Wff.classEq (Class.cv (alphaDummy000 A B))
                    (synCphi (Class.cv (alphaDummy001 A B)))))).symm ▸ (Finset.mem_erase.mpr
              ⟨(fun h_eq => ((focused_notmem_0001 A B)) (h_eq ▸ hu)),
                (((fv_syn_wrex (alphaDummy001 A B) A (Wff.classEq (Class.cv (alphaDummy000 A B))
                        (synCphi (Class.cv (alphaDummy001 A B))))).symm ▸
                  (Finset.mem_union_left _ (Finset.mem_erase.mpr
                      ⟨(fun h_eq => ((focused_notmem_0000 A B)) (h_eq ▸ hu)), (hu)⟩))))⟩))))

theorem wpp_notmem_0002 (A B : Class) : (alphaDummy004 A B) ∉ (A).fv := by
  exact (focused_notmem_0004 A B)

theorem focused_notmem_0005 (x y : Var) (A : Class) (dv_A_x : x ∉ A.fv) (dv_A_y : y ∉ A.fv) :
    (alphaDummy005 x y A) ∉ A.fv := by
  change
    freshVar
        (((Class.cab x
              (synWrex y A (Wff.classEq (Class.cv x) (synCphi (Class.cv y)))))).fv ∪
          ((Class.cab x
              (synWrex y A (Wff.classEq (Class.cv x) (synCphi (Class.cv y)))))).fv)
        0 ∉
      A.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0
      (fun u hu => Finset.mem_union_left _ (((fv_class_cab x (synWrex y A
                  (Wff.classEq (Class.cv x) (synCphi (Class.cv y))))).symm ▸
            (Finset.mem_erase.mpr ⟨(fun h_eq => (dv_A_x) (h_eq ▸ hu)), (((fv_syn_wrex y A
                      (Wff.classEq (Class.cv x) (synCphi (Class.cv y)))).symm ▸
                  (Finset.mem_union_left _ (Finset.mem_erase.mpr
                      ⟨(fun h_eq => (dv_A_y) (h_eq ▸ hu)), (hu)⟩))))⟩))))

theorem wpp_notmem_0003 (x y : Var) (A : Class) (dv_A_x : x ∉ A.fv) (dv_A_y : y ∉ A.fv) :
    (alphaDummy005 x y A) ∉ (A).fv := by
  exact (focused_notmem_0005 x y A dv_A_x dv_A_y)

theorem wpp_notmem_0004 (A B : Class) : (alphaDummy000 A B) ∉ (A).fv := by
  exact (focused_notmem_0001 A B)

theorem wpp_notmem_0005 (x : Var) (A : Class) (dv_A_x : x ∉ A.fv) : x ∉ (A).fv := by
  exact dv_A_x

theorem wpp_notmem_0006 (A B : Class) : (alphaDummy001 A B) ∉ (A).fv := by
  exact (focused_notmem_0000 A B)

theorem wpp_notmem_0007 (y : Var) (A : Class) (dv_A_y : y ∉ A.fv) : y ∉ (A).fv := by
  exact dv_A_y

/-- Reflexivity certificate `wpp_refl_0000` used by `nominalDfOp`. -/
@[expose]
noncomputable def wppRefl0000 (x y : Var) (A B : Class) (dv_A_x : x ∉ A.fv) (dv_A_y : y ∉ A.fv) :
    TReflOn [((alphaDummy001 A B), y), ((alphaDummy000 A B), x), ((alphaDummy004 A B),
      (alphaDummy005 x y A)), ((alphaDummy002 A B), (alphaDummy003 x y A B))] (A).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0006 A B)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0007 y A dv_A_y)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0004 A B)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0005 x A dv_A_x)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0002 A B)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0003 x y A dv_A_x dv_A_y)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0000 A B)) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0001 x y A B dv_A_x dv_A_y)) (h_eq ▸ hu))
            (TAlphaVar.free (by simp) (by simp))))))

theorem wpp_notmem_0008 (A B : Class) : (alphaDummy002 A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0009 (x y : Var) (A B : Class) : (alphaDummy003 x y A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0010 (A B : Class) : (alphaDummy004 A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0011 (x y : Var) (A : Class) : (alphaDummy005 x y A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0012 (A B : Class) : (alphaDummy000 A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0013 (x : Var) : x ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0014 (A B : Class) : (alphaDummy001 A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0015 (y : Var) : y ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0016 (A B : Class) : (alphaDummy007 A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0017 (y : Var) : (alphaDummy009 y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0018 (A B : Class) : (alphaDummy006 A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0019 (y : Var) : (alphaDummy008 y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0020 (A B : Class) : (alphaDummy010 A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0021 (y : Var) : (alphaDummy011 y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0022 (A B : Class) : (alphaDummy012 A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0023 (y : Var) : (alphaDummy015 y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0024 (A B : Class) : (alphaDummy013 A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0025 (y : Var) : (alphaDummy016 y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0026 (A B : Class) : (alphaDummy014 A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0027 (y : Var) : (alphaDummy017 y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0001` used by `nominalDfOp`. -/
@[expose]
noncomputable def wppRefl0001 (x y : Var) (A B : Class) :
    TReflOn [((alphaDummy014 A B), (alphaDummy017 y)), ((alphaDummy013 A B), (alphaDummy016 y)),
      ((alphaDummy012 A B), (alphaDummy015 y)), ((alphaDummy010 A B), (alphaDummy011 y)),
      ((alphaDummy006 A B), (alphaDummy008 y)), ((alphaDummy007 A B), (alphaDummy009 y)),
      ((alphaDummy001 A B), y), ((alphaDummy000 A B), x), ((alphaDummy004 A B),
      (alphaDummy005 x y A)), ((alphaDummy002 A B), (alphaDummy003 x y A B))] ((synC1c)).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0026 A B)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0027 y)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0024 A B)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0025 y)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0022 A B)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0023 y)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0020 A B)) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0021 y)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0018 A B)) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0019 y)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => ((wpp_notmem_0016 A B)) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0017 y)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => ((wpp_notmem_0014 A B)) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0015 y)) (h_eq ▸ hu))
                  (TAlphaVar.there (fun h_eq => ((wpp_notmem_0012 A B)) (h_eq ▸ hu))
                    (fun h_eq => ((wpp_notmem_0013 x)) (h_eq ▸ hu))
                    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0010 A B)) (h_eq ▸ hu))
                      (fun h_eq => ((wpp_notmem_0011 x y A)) (h_eq ▸ hu))
                      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0008 A B)) (h_eq ▸ hu))
                        (fun h_eq => ((wpp_notmem_0009 x y A B)) (h_eq ▸ hu))
                        (TAlphaVar.free (by simp) (by simp))))))))))))

theorem wpp_notmem_0028 (A B : Class) : (alphaDummy002 A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0029 (x y : Var) (A B : Class) : (alphaDummy003 x y A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0030 (A B : Class) : (alphaDummy004 A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0031 (x y : Var) (A : Class) : (alphaDummy005 x y A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0032 (A B : Class) : (alphaDummy000 A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0033 (x : Var) : x ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0034 (A B : Class) : (alphaDummy001 A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0035 (y : Var) : y ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0036 (A B : Class) : (alphaDummy007 A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0037 (y : Var) : (alphaDummy009 y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0038 (A B : Class) : (alphaDummy006 A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0039 (y : Var) : (alphaDummy008 y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0040 (A B : Class) : (alphaDummy010 A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0041 (y : Var) : (alphaDummy011 y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0042 (A B : Class) : (alphaDummy012 A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0043 (y : Var) : (alphaDummy015 y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0044 (A B : Class) : (alphaDummy013 A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0045 (y : Var) : (alphaDummy016 y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0046 (A B : Class) : (alphaDummy014 A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0047 (y : Var) : (alphaDummy017 y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0002` used by `nominalDfOp`. -/
@[expose]
noncomputable def wppRefl0002 (x y : Var) (A B : Class) :
    TReflOn [((alphaDummy014 A B), (alphaDummy017 y)), ((alphaDummy013 A B), (alphaDummy016 y)),
      ((alphaDummy012 A B), (alphaDummy015 y)), ((alphaDummy010 A B), (alphaDummy011 y)),
      ((alphaDummy006 A B), (alphaDummy008 y)), ((alphaDummy007 A B), (alphaDummy009 y)),
      ((alphaDummy001 A B), y), ((alphaDummy000 A B), x), ((alphaDummy004 A B),
      (alphaDummy005 x y A)), ((alphaDummy002 A B), (alphaDummy003 x y A B))] ((synC0)).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0046 A B)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0047 y)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0044 A B)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0045 y)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0042 A B)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0043 y)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0040 A B)) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0041 y)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0038 A B)) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0039 y)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => ((wpp_notmem_0036 A B)) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0037 y)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => ((wpp_notmem_0034 A B)) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0035 y)) (h_eq ▸ hu))
                  (TAlphaVar.there (fun h_eq => ((wpp_notmem_0032 A B)) (h_eq ▸ hu))
                    (fun h_eq => ((wpp_notmem_0033 x)) (h_eq ▸ hu))
                    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0030 A B)) (h_eq ▸ hu))
                      (fun h_eq => ((wpp_notmem_0031 x y A)) (h_eq ▸ hu))
                      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0028 A B)) (h_eq ▸ hu))
                        (fun h_eq => ((wpp_notmem_0029 x y A B)) (h_eq ▸ hu))
                        (TAlphaVar.free (by simp) (by simp))))))))))))

/-- Alpha certificate `splitAlpha0000` used by `nominalDfOp`. -/
@[expose]
noncomputable def splitAlpha0000 (x y : Var) (A B : Class) :
    TAlphaWff [((alphaDummy014 A B), (alphaDummy017 y)), ((alphaDummy013 A B), (alphaDummy016 y)),
      ((alphaDummy012 A B), (alphaDummy015 y)), ((alphaDummy010 A B), (alphaDummy011 y)),
      ((alphaDummy006 A B), (alphaDummy008 y)), ((alphaDummy007 A B), (alphaDummy009 y)),
      ((alphaDummy001 A B), y), ((alphaDummy000 A B), x), ((alphaDummy004 A B),
      (alphaDummy005 x y A)), ((alphaDummy002 A B), (alphaDummy003 x y A B))]
      (Wff.imp (Wff.classEq (synCin (Class.cv (alphaDummy013 A B)) (Class.cv (alphaDummy014 A B)))
      (synC0)) (Wff.neg (Wff.classEq (Class.cv (alphaDummy012 A B))
      (synCun (Class.cv (alphaDummy013 A B)) (Class.cv (alphaDummy014 A B))))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (alphaDummy016 y)) (Class.cv (alphaDummy017 y)))
      (synC0)) (Wff.neg (Wff.classEq (Class.cv (alphaDummy015 y))
      (synCun (Class.cv (alphaDummy016 y)) (Class.cv (alphaDummy017 y)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0008 A B) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0009 y) 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0006 A B) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0007 y) 0)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (alphaDummy006 A B))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (alphaDummy008 y))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0012 A B) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 y) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0010 A B) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0011 y) 0)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.neg <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy006 A B))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy008 y))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy006 A B))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy008 y))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0016 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0017 y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0014 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0015 y) 0)) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy006 A B))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy008 y))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0020 A B) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0021 y) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0018 A B) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0019 y) 0)) <| TAlphaVar.here _ _ _

theorem wpp_notmem_0048 (A B : Class) : (alphaDummy002 A B) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0049 (x y : Var) (A B : Class) : (alphaDummy003 x y A B) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0050 (A B : Class) : (alphaDummy004 A B) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0051 (x y : Var) (A : Class) : (alphaDummy005 x y A) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0052 (A B : Class) : (alphaDummy000 A B) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0053 (x : Var) : x ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0054 (A B : Class) : (alphaDummy001 A B) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0055 (y : Var) : y ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0056 (A B : Class) : (alphaDummy007 A B) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0057 (y : Var) : (alphaDummy009 y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0058 (A B : Class) : (alphaDummy006 A B) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0059 (y : Var) : (alphaDummy008 y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0060 (A B : Class) : (alphaDummy010 A B) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0061 (y : Var) : (alphaDummy011 y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0003` used by `nominalDfOp`. -/
@[expose]
noncomputable def wppRefl0003 (x y : Var) (A B : Class) :
    TReflOn [((alphaDummy010 A B), (alphaDummy011 y)), ((alphaDummy006 A B), (alphaDummy008 y)),
      ((alphaDummy007 A B), (alphaDummy009 y)), ((alphaDummy001 A B), y), ((alphaDummy000 A B), x),
      ((alphaDummy004 A B), (alphaDummy005 x y A)), ((alphaDummy002 A B), (alphaDummy003 x y A B))]
      ((synCnnc)).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0060 A B)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0061 y)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0058 A B)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0059 y)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0056 A B)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0057 y)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0054 A B)) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0055 y)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0052 A B)) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0053 x)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => ((wpp_notmem_0050 A B)) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0051 x y A)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => ((wpp_notmem_0048 A B)) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0049 x y A B)) (h_eq ▸ hu))
                  (TAlphaVar.free (by simp) (by simp)))))))))

/-- Alpha certificate `splitAlpha0001` used by `nominalDfOp`. -/
@[expose]
noncomputable def splitAlpha0001 (x y : Var) (A B : Class) (dv_A_x : x ∉ A.fv) (dv_A_y : y ∉ A.fv)
    (dv_x_y : x ≠ y) :
    TAlphaWff [((alphaDummy004 A B), (alphaDummy005 x y A)), ((alphaDummy002 A B),
      (alphaDummy003 x y A B))] (Wff.imp (Wff.classMem (Class.cv (alphaDummy004 A B))
      (Class.cab (alphaDummy000 A B) (synWrex (alphaDummy001 A B) A
      (Wff.classEq (Class.cv (alphaDummy000 A B)) (synCphi (Class.cv (alphaDummy001 A B)))))))
      (Wff.neg (Wff.classMem (Class.cv (alphaDummy004 A B)) (Class.cab (alphaDummy000 A B)
      (synWrex (alphaDummy001 A B) A (Wff.classEq (Class.cv (alphaDummy000 A B))
      (synCphi (Class.cv (alphaDummy001 A B)))))))))
      (Wff.imp (Wff.classMem (Class.cv (alphaDummy005 x y A))
      (Class.cab x (synWrex y A (Wff.classEq (Class.cv x) (synCphi (Class.cv y))))))
      (Wff.neg (Wff.classMem (Class.cv (alphaDummy005 x y A))
      (Class.cab x (synWrex y A (Wff.classEq (Class.cv x) (synCphi (Class.cv y)))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfReflOn
        ([((alphaDummy001 A B), y), ((alphaDummy000 A B), x), ((alphaDummy004 A B), (alphaDummy005 x
            y A)), ((alphaDummy002 A B), (alphaDummy003 x y A B))])
        A (wppRefl0000 x y A B dv_A_x dv_A_y)) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective ((A).fv ∪ (B).fv) (by decide)) dv_x_y <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0000 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0001 y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0000 A B) 1))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0001 y) 1)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy001 A B))).fv) (by decide))
        (freshVar_injective (((Class.cv y)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0004 A B) 1))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0005 y) 1)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0004 A B) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0005 y) 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0002 A B) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0003 y) 0)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <|
          TAlphaWff.neg (splitAlpha0000 x y A B)) <| TAlphaWff.classMem
        (TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0002 A B) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0003 y) 0)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0002 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0003 y) 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0002 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0003 y) 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])

theorem focused_notmem_0006 (A B : Class) : (alphaDummy001 A B) ∉ B.fv := by
  change freshVar ((A).fv ∪ (B).fv) 1 ∉ B.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 1
      (fun u hu => Finset.mem_union_right _ (hu))

theorem focused_notmem_0007 (A B : Class) : (alphaDummy000 A B) ∉ B.fv := by
  change freshVar ((A).fv ∪ (B).fv) 0 ∉ B.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0
      (fun u hu => Finset.mem_union_right _ (hu))

theorem focused_notmem_0008 (A B : Class) : (alphaDummy002 A B) ∉ B.fv := by
  change
    freshVar
        (((synCcompl (Class.cab (alphaDummy000 A B) (synWrex (alphaDummy001 A B) A
                  (Wff.classEq (Class.cv (alphaDummy000 A B))
                    (synCphi (Class.cv (alphaDummy001 A B)))))))).fv ∪ ((synCcompl
              (Class.cab (alphaDummy000 A B) (synWrex (alphaDummy001 A B) B
                  (Wff.classEq (Class.cv (alphaDummy000 A B))
                    (synCun (synCphi (Class.cv (alphaDummy001 A B)))
                      (synCsn (synC0c)))))))).fv)
        0 ∉
      B.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0
      (fun u hu => Finset.mem_union_right _ (((fv_syn_ccompl (Class.cab (alphaDummy000 A B)
                  (synWrex (alphaDummy001 A B) B (Wff.classEq (Class.cv (alphaDummy000 A B))
                      (synCun (synCphi (Class.cv (alphaDummy001 A B)))
                        (synCsn (synC0c))))))).symm ▸ (((fv_class_cab (alphaDummy000 A B)
                  (synWrex (alphaDummy001 A B) B (Wff.classEq (Class.cv (alphaDummy000 A B))
                      (synCun (synCphi (Class.cv (alphaDummy001 A B)))
                        (synCsn (synC0c)))))).symm ▸ (Finset.mem_erase.mpr
                ⟨(fun h_eq => ((focused_notmem_0007 A B)) (h_eq ▸ hu)),
                  (((fv_syn_wrex (alphaDummy001 A B) B (Wff.classEq (Class.cv (alphaDummy000 A B))
                          (synCun (synCphi (Class.cv (alphaDummy001 A B)))
                            (synCsn (synC0c))))).symm ▸ (Finset.mem_union_left _
                      (Finset.mem_erase.mpr ⟨(fun h_eq => ((focused_notmem_0006 A B)) (h_eq ▸ hu)),
                          (hu)⟩))))⟩))))))

theorem wpp_notmem_0062 (A B : Class) : (alphaDummy002 A B) ∉ (B).fv := by
  exact (focused_notmem_0008 A B)

theorem focused_notmem_0009 (x y : Var) (A B : Class) (dv_B_x : x ∉ B.fv) (dv_B_y : y ∉ B.fv) :
    (alphaDummy003 x y A B) ∉ B.fv := by
  change
    freshVar
        (((synCcompl (Class.cab x (synWrex y A
                  (Wff.classEq (Class.cv x) (synCphi (Class.cv y))))))).fv ∪ ((synCcompl
              (Class.cab x (synWrex y B (Wff.classEq (Class.cv x)
                    (synCun (synCphi (Class.cv y)) (synCsn (synC0c)))))))).fv)
        0 ∉
      B.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0
      (fun u hu => Finset.mem_union_right _ (((fv_syn_ccompl (Class.cab x (synWrex y B
                    (Wff.classEq (Class.cv x)
                      (synCun (synCphi (Class.cv y)) (synCsn (synC0c))))))).symm ▸
            (((fv_class_cab x (synWrex y B (Wff.classEq (Class.cv x)
                      (synCun (synCphi (Class.cv y)) (synCsn (synC0c)))))).symm ▸
              (Finset.mem_erase.mpr ⟨(fun h_eq => (dv_B_x) (h_eq ▸ hu)), (((fv_syn_wrex y B
                        (Wff.classEq (Class.cv x)
                          (synCun (synCphi (Class.cv y)) (synCsn (synC0c))))).symm ▸
                    (Finset.mem_union_left _ (Finset.mem_erase.mpr
                        ⟨(fun h_eq => (dv_B_y) (h_eq ▸ hu)), (hu)⟩))))⟩))))))

theorem wpp_notmem_0063 (x y : Var) (A B : Class) (dv_B_x : x ∉ B.fv) (dv_B_y : y ∉ B.fv) :
    (alphaDummy003 x y A B) ∉ (B).fv := by
  exact (focused_notmem_0009 x y A B dv_B_x dv_B_y)

theorem focused_notmem_0010 (A B : Class) : (alphaDummy028 A B) ∉ B.fv := by
  change
    freshVar
        (((Class.cab (alphaDummy000 A B) (synWrex (alphaDummy001 A B) B
                (Wff.classEq (Class.cv (alphaDummy000 A B))
                  (synCun (synCphi (Class.cv (alphaDummy001 A B))) (synCsn (synC0c))))))).fv ∪
          ((Class.cab (alphaDummy000 A B) (synWrex (alphaDummy001 A B) B
                (Wff.classEq (Class.cv (alphaDummy000 A B))
                  (synCun (synCphi (Class.cv (alphaDummy001 A B))) (synCsn (synC0c))))))).fv)
        0 ∉
      B.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0
      (fun u hu => Finset.mem_union_left _ (((fv_class_cab (alphaDummy000 A B)
                (synWrex (alphaDummy001 A B) B (Wff.classEq (Class.cv (alphaDummy000 A B))
                    (synCun (synCphi (Class.cv (alphaDummy001 A B)))
                      (synCsn (synC0c)))))).symm ▸ (Finset.mem_erase.mpr
              ⟨(fun h_eq => ((focused_notmem_0007 A B)) (h_eq ▸ hu)),
                (((fv_syn_wrex (alphaDummy001 A B) B (Wff.classEq (Class.cv (alphaDummy000 A B))
                        (synCun (synCphi (Class.cv (alphaDummy001 A B)))
                          (synCsn (synC0c))))).symm ▸ (Finset.mem_union_left _
                    (Finset.mem_erase.mpr
                      ⟨(fun h_eq => ((focused_notmem_0006 A B)) (h_eq ▸ hu)), (hu)⟩))))⟩))))

theorem wpp_notmem_0064 (A B : Class) : (alphaDummy028 A B) ∉ (B).fv := by
  exact (focused_notmem_0010 A B)

theorem focused_notmem_0011 (x y : Var) (B : Class) (dv_B_x : x ∉ B.fv) (dv_B_y : y ∉ B.fv) :
    (alphaDummy029 x y B) ∉ B.fv := by
  change
    freshVar
        (((Class.cab x (synWrex y B (Wff.classEq (Class.cv x)
                  (synCun (synCphi (Class.cv y)) (synCsn (synC0c))))))).fv ∪ ((Class.cab x
              (synWrex y B (Wff.classEq (Class.cv x)
                  (synCun (synCphi (Class.cv y)) (synCsn (synC0c))))))).fv)
        0 ∉
      B.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0
      (fun u hu => Finset.mem_union_left _ (((fv_class_cab x (synWrex y B
                  (Wff.classEq (Class.cv x)
                    (synCun (synCphi (Class.cv y)) (synCsn (synC0c)))))).symm ▸
            (Finset.mem_erase.mpr ⟨(fun h_eq => (dv_B_x) (h_eq ▸ hu)), (((fv_syn_wrex y B
                      (Wff.classEq (Class.cv x)
                        (synCun (synCphi (Class.cv y)) (synCsn (synC0c))))).symm ▸
                  (Finset.mem_union_left _ (Finset.mem_erase.mpr
                      ⟨(fun h_eq => (dv_B_y) (h_eq ▸ hu)), (hu)⟩))))⟩))))

theorem wpp_notmem_0065 (x y : Var) (B : Class) (dv_B_x : x ∉ B.fv) (dv_B_y : y ∉ B.fv) :
    (alphaDummy029 x y B) ∉ (B).fv := by
  exact (focused_notmem_0011 x y B dv_B_x dv_B_y)

theorem wpp_notmem_0066 (A B : Class) : (alphaDummy000 A B) ∉ (B).fv := by
  exact (focused_notmem_0007 A B)

theorem wpp_notmem_0067 (x : Var) (B : Class) (dv_B_x : x ∉ B.fv) : x ∉ (B).fv := by
  exact dv_B_x

theorem wpp_notmem_0068 (A B : Class) : (alphaDummy001 A B) ∉ (B).fv := by
  exact (focused_notmem_0006 A B)

theorem wpp_notmem_0069 (y : Var) (B : Class) (dv_B_y : y ∉ B.fv) : y ∉ (B).fv := by
  exact dv_B_y

/-- Reflexivity certificate `wpp_refl_0004` used by `nominalDfOp`. -/
@[expose]
noncomputable def wppRefl0004 (x y : Var) (A B : Class) (dv_B_x : x ∉ B.fv) (dv_B_y : y ∉ B.fv) :
    TReflOn [((alphaDummy001 A B), y), ((alphaDummy000 A B), x), ((alphaDummy028 A B),
      (alphaDummy029 x y B)), ((alphaDummy002 A B), (alphaDummy003 x y A B))] (B).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0068 A B)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0069 y B dv_B_y)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0066 A B)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0067 x B dv_B_x)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0064 A B)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0065 x y B dv_B_x dv_B_y)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0062 A B)) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0063 x y A B dv_B_x dv_B_y)) (h_eq ▸ hu))
            (TAlphaVar.free (by simp) (by simp))))))

theorem wpp_notmem_0070 (A B : Class) : (alphaDummy028 A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0071 (x y : Var) (B : Class) : (alphaDummy029 x y B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0072 (A B : Class) : (alphaDummy030 A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0073 (y : Var) : (alphaDummy031 y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0074 (A B : Class) : (alphaDummy032 A B) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0075 (y : Var) : (alphaDummy033 y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0005` used by `nominalDfOp`. -/
@[expose]
noncomputable def wppRefl0005 (x y : Var) (A B : Class) :
    TReflOn [((alphaDummy014 A B), (alphaDummy017 y)), ((alphaDummy013 A B), (alphaDummy016 y)),
      ((alphaDummy012 A B), (alphaDummy015 y)), ((alphaDummy010 A B), (alphaDummy011 y)),
      ((alphaDummy006 A B), (alphaDummy008 y)), ((alphaDummy007 A B), (alphaDummy009 y)),
      ((alphaDummy032 A B), (alphaDummy033 y)), ((alphaDummy030 A B), (alphaDummy031 y)),
      ((alphaDummy001 A B), y), ((alphaDummy000 A B), x), ((alphaDummy028 A B),
      (alphaDummy029 x y B)), ((alphaDummy002 A B), (alphaDummy003 x y A B))] ((synC1c)).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0026 A B)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0027 y)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0024 A B)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0025 y)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0022 A B)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0023 y)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0020 A B)) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0021 y)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0018 A B)) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0019 y)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => ((wpp_notmem_0016 A B)) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0017 y)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => ((wpp_notmem_0074 A B)) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0075 y)) (h_eq ▸ hu))
                  (TAlphaVar.there (fun h_eq => ((wpp_notmem_0072 A B)) (h_eq ▸ hu))
                    (fun h_eq => ((wpp_notmem_0073 y)) (h_eq ▸ hu))
                    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0014 A B)) (h_eq ▸ hu))
                      (fun h_eq => ((wpp_notmem_0015 y)) (h_eq ▸ hu))
                      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0012 A B)) (h_eq ▸ hu))
                        (fun h_eq => ((wpp_notmem_0013 x)) (h_eq ▸ hu))
                        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0070 A B)) (h_eq ▸ hu))
                          (fun h_eq => ((wpp_notmem_0071 x y B)) (h_eq ▸ hu))
                          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0008 A B)) (h_eq ▸ hu))
                            (fun h_eq => ((wpp_notmem_0009 x y A B)) (h_eq ▸ hu))
                            (TAlphaVar.free (by simp) (by simp))))))))))))))

theorem wpp_notmem_0076 (A B : Class) : (alphaDummy028 A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0077 (x y : Var) (B : Class) : (alphaDummy029 x y B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0078 (A B : Class) : (alphaDummy030 A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0079 (y : Var) : (alphaDummy031 y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0080 (A B : Class) : (alphaDummy032 A B) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0081 (y : Var) : (alphaDummy033 y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0006` used by `nominalDfOp`. -/
@[expose]
noncomputable def wppRefl0006 (x y : Var) (A B : Class) :
    TReflOn [((alphaDummy014 A B), (alphaDummy017 y)), ((alphaDummy013 A B), (alphaDummy016 y)),
      ((alphaDummy012 A B), (alphaDummy015 y)), ((alphaDummy010 A B), (alphaDummy011 y)),
      ((alphaDummy006 A B), (alphaDummy008 y)), ((alphaDummy007 A B), (alphaDummy009 y)),
      ((alphaDummy032 A B), (alphaDummy033 y)), ((alphaDummy030 A B), (alphaDummy031 y)),
      ((alphaDummy001 A B), y), ((alphaDummy000 A B), x), ((alphaDummy028 A B),
      (alphaDummy029 x y B)), ((alphaDummy002 A B), (alphaDummy003 x y A B))] ((synC0)).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0046 A B)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0047 y)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0044 A B)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0045 y)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0042 A B)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0043 y)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0040 A B)) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0041 y)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0038 A B)) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0039 y)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => ((wpp_notmem_0036 A B)) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0037 y)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => ((wpp_notmem_0080 A B)) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0081 y)) (h_eq ▸ hu))
                  (TAlphaVar.there (fun h_eq => ((wpp_notmem_0078 A B)) (h_eq ▸ hu))
                    (fun h_eq => ((wpp_notmem_0079 y)) (h_eq ▸ hu))
                    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0034 A B)) (h_eq ▸ hu))
                      (fun h_eq => ((wpp_notmem_0035 y)) (h_eq ▸ hu))
                      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0032 A B)) (h_eq ▸ hu))
                        (fun h_eq => ((wpp_notmem_0033 x)) (h_eq ▸ hu))
                        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0076 A B)) (h_eq ▸ hu))
                          (fun h_eq => ((wpp_notmem_0077 x y B)) (h_eq ▸ hu))
                          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0028 A B)) (h_eq ▸ hu))
                            (fun h_eq => ((wpp_notmem_0029 x y A B)) (h_eq ▸ hu))
                            (TAlphaVar.free (by simp) (by simp))))))))))))))

/-- Alpha certificate `splitAlpha0002` used by `nominalDfOp`. -/
@[expose]
noncomputable def splitAlpha0002 (x y : Var) (A B : Class) :
    TAlphaWff [((alphaDummy014 A B), (alphaDummy017 y)), ((alphaDummy013 A B), (alphaDummy016 y)),
      ((alphaDummy012 A B), (alphaDummy015 y)), ((alphaDummy010 A B), (alphaDummy011 y)),
      ((alphaDummy006 A B), (alphaDummy008 y)), ((alphaDummy007 A B), (alphaDummy009 y)),
      ((alphaDummy032 A B), (alphaDummy033 y)), ((alphaDummy030 A B), (alphaDummy031 y)),
      ((alphaDummy001 A B), y), ((alphaDummy000 A B), x), ((alphaDummy028 A B),
      (alphaDummy029 x y B)), ((alphaDummy002 A B), (alphaDummy003 x y A B))]
      (Wff.imp (Wff.classEq (synCin (Class.cv (alphaDummy013 A B)) (Class.cv (alphaDummy014 A B)))
      (synC0)) (Wff.neg (Wff.classEq (Class.cv (alphaDummy012 A B))
      (synCun (Class.cv (alphaDummy013 A B)) (Class.cv (alphaDummy014 A B))))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (alphaDummy016 y)) (Class.cv (alphaDummy017 y)))
      (synC0)) (Wff.neg (Wff.classEq (Class.cv (alphaDummy015 y))
      (synCun (Class.cv (alphaDummy016 y)) (Class.cv (alphaDummy017 y)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0008 A B) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0009 y) 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0006 A B) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0007 y) 0)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (alphaDummy006 A B))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (alphaDummy008 y))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0012 A B) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 y) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0010 A B) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0011 y) 0)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.neg <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy006 A B))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy008 y))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy006 A B))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy008 y))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0016 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0017 y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0014 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0015 y) 0)) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy006 A B))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy008 y))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0020 A B) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0021 y) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0018 A B) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0019 y) 0)) <| TAlphaVar.here _ _ _

theorem wpp_notmem_0082 (A B : Class) : (alphaDummy028 A B) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0083 (x y : Var) (B : Class) : (alphaDummy029 x y B) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0084 (A B : Class) : (alphaDummy030 A B) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0085 (y : Var) : (alphaDummy031 y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0086 (A B : Class) : (alphaDummy032 A B) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0087 (y : Var) : (alphaDummy033 y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0007` used by `nominalDfOp`. -/
@[expose]
noncomputable def wppRefl0007 (x y : Var) (A B : Class) :
    TReflOn [((alphaDummy010 A B), (alphaDummy011 y)), ((alphaDummy006 A B), (alphaDummy008 y)),
      ((alphaDummy007 A B), (alphaDummy009 y)), ((alphaDummy032 A B), (alphaDummy033 y)),
      ((alphaDummy030 A B), (alphaDummy031 y)), ((alphaDummy001 A B), y), ((alphaDummy000 A B), x),
      ((alphaDummy028 A B), (alphaDummy029 x y B)), ((alphaDummy002 A B), (alphaDummy003 x y A B))]
      ((synCnnc)).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0060 A B)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0061 y)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0058 A B)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0059 y)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0056 A B)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0057 y)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0086 A B)) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0087 y)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0084 A B)) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0085 y)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => ((wpp_notmem_0054 A B)) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0055 y)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => ((wpp_notmem_0052 A B)) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0053 x)) (h_eq ▸ hu))
                  (TAlphaVar.there (fun h_eq => ((wpp_notmem_0082 A B)) (h_eq ▸ hu))
                    (fun h_eq => ((wpp_notmem_0083 x y B)) (h_eq ▸ hu))
                    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0048 A B)) (h_eq ▸ hu))
                      (fun h_eq => ((wpp_notmem_0049 x y A B)) (h_eq ▸ hu))
                      (TAlphaVar.free (by simp) (by simp)))))))))))

/-- Alpha certificate `splitAlpha0003` used by `nominalDfOp`. -/
@[expose]
noncomputable def splitAlpha0003 (x y : Var) (A B : Class) :
    TAlphaWff [((alphaDummy032 A B), (alphaDummy033 y)), ((alphaDummy030 A B), (alphaDummy031 y)),
      ((alphaDummy001 A B), y), ((alphaDummy000 A B), x), ((alphaDummy028 A B),
      (alphaDummy029 x y B)), ((alphaDummy002 A B), (alphaDummy003 x y A B))]
      (Wff.imp (Wff.classMem (Class.cv (alphaDummy032 A B))
      (synCphi (Class.cv (alphaDummy001 A B))))
      (Wff.neg (Wff.classMem (Class.cv (alphaDummy032 A B))
      (synCphi (Class.cv (alphaDummy001 A B))))))
      (Wff.imp (Wff.classMem (Class.cv (alphaDummy033 y)) (synCphi (Class.cv y)))
      (Wff.neg (Wff.classMem (Class.cv (alphaDummy033 y)) (synCphi (Class.cv y))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0000 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0001 y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0000 A B) 1))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0001 y) 1)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0024 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0025 y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0022 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0023 y) 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy001 A B))).fv) (by decide))
        (freshVar_injective (((Class.cv y)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0004 A B) 1))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0005 y) 1)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0004 A B) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0005 y) 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0002 A B) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0003 y) 0)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <|
          TAlphaWff.neg (splitAlpha0002 x y A B)) <| TAlphaWff.classMem
        (TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0002 A B) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0003 y) 0)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0002 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0003 y) 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0002 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0003 y) 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])

theorem wpp_notmem_0088 (A B : Class) : (alphaDummy002 A B) ∉ ((synCcompl (synCsn (synC0c)))).fv :=
  by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0089 (x y : Var) (A B : Class) :
    (alphaDummy003 x y A B) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0090 (A B : Class) : (alphaDummy028 A B) ∉ ((synCcompl (synCsn (synC0c)))).fv :=
  by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0091 (x y : Var) (B : Class) :
    (alphaDummy029 x y B) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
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

theorem wpp_notmem_0096 (A B : Class) : (alphaDummy030 A B) ∉ ((synCcompl (synCsn (synC0c)))).fv :=
  by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0097 (y : Var) : (alphaDummy031 y) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0008` used by `nominalDfOp`. -/
@[expose]
noncomputable def wppRefl0008 (x y : Var) (A B : Class) :
    TReflOn [((alphaDummy030 A B), (alphaDummy031 y)), ((alphaDummy001 A B), y),
      ((alphaDummy000 A B), x), ((alphaDummy028 A B), (alphaDummy029 x y B)), ((alphaDummy002 A B),
      (alphaDummy003 x y A B))] ((synCcompl (synCsn (synC0c)))).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0096 A B)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0097 y)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0094 A B)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0095 y)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0092 A B)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0093 x)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0090 A B)) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0091 x y B)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0088 A B)) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0089 x y A B)) (h_eq ▸ hu))
              (TAlphaVar.free (by simp) (by simp)))))))

end OpAlpha

open OpAlpha

/-- Checked nominal proof certificate identified upstream as `nominal_df_op`. -/
@[expose]
noncomputable def nominalDfOp (x : Var) (y : Var) (A : Class) (B : Class)
    (dv_A_x : x ∉ A.fv) (dv_A_y : y ∉ A.fv) (dv_B_x : x ∉ B.fv) (dv_B_y : y ∉ B.fv)
    (dv_x_y : x ≠ y) :
    Nominal.NPrf
      (.classEq (synCop A B)
        (synCun (.cab x (synWrex y A (.classEq (.cv x) (synCphi (.cv y))))) (.cab x
            (synWrex y B
              (.classEq (.cv x) (synCun (synCphi (.cv y)) (synCsn (synC0c)))))))) :=
  by
  exact Nominal.alphaClassEq <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
      (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
        TAlphaWff.neg (TAlphaWff.neg (splitAlpha0001 x y A B dv_A_x dv_A_y dv_x_y))) <|
    TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
    TAlphaWff.neg <| TAlphaWff.conjSelf <|
    TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.ex <|
    TAlphaWff.conj
      (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
        TAlphaClass.reflOfReflOn
          ([((alphaDummy001 A B), y), ((alphaDummy000 A B), x), ((alphaDummy028 A B), (alphaDummy029
              x y B)), ((alphaDummy002 A B), (alphaDummy003 x y A B))])
          B (wppRefl0004 x y A B dv_B_x dv_B_y)) <| TAlphaWff.classEq
      (TAlphaClass.cv <|
        TAlphaVar.there (freshVar_injective ((A).fv ∪ (B).fv) (by decide)) dv_x_y <|
        TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
      (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
        TAlphaWff.neg (TAlphaWff.neg (splitAlpha0003 x y A B))) <|
    TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
    TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
      (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
