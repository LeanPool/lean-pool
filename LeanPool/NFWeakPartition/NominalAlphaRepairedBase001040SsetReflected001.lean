/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NominalAlphaTransport
public import LeanPool.NFWeakPartition.WPPCompactSyntaxFVExplicitPart010
public import LeanPool.NFWeakPartition.FocusedFVPaths

/-! NF weak partition development: NominalAlphaRepairedBase001040SsetReflected001. -/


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

/-! Shared variables, support facts, and alpha certificates for `nominalDfSset`. -/


namespace SsetAlpha

/-- Bound variable `alphaDummy000` used by `nominalDfSset`. -/
@[expose]
noncomputable def alphaDummy000 : Var :=
  (freshVar ((∅ : Finset Var)) 0)

/-- Bound variable `alphaDummy001` used by `nominalDfSset`. -/
@[expose]
noncomputable def alphaDummy001 : Var :=
  (freshVar ((∅ : Finset Var)) 1)

/-- Bound variable `alphaDummy002` used by `nominalDfSset`. -/
@[expose]
noncomputable def alphaDummy002 : Var :=
  (freshVar (({ alphaDummy000 } : Finset Var) ∪ ({ alphaDummy001 } : Finset Var) ∪
    ((synWss (Class.cv alphaDummy000) (Class.cv alphaDummy001))).fv) 0)

/-- Bound variable `alphaDummy003` used by `nominalDfSset`. -/
@[expose]
noncomputable def alphaDummy003 (x y : Var) : Var :=
  (freshVar (({ x } : Finset Var) ∪ ({ y } : Finset Var) ∪ ((synWss (Class.cv x) (Class.cv y))).fv)
    0)

/-- Bound variable `alphaDummy004` used by `nominalDfSset`. -/
@[expose]
noncomputable def alphaDummy004 : Var :=
  (freshVar (((Class.cv alphaDummy000)).fv ∪ ((Class.cv alphaDummy001)).fv) 0)

/-- Bound variable `alphaDummy005` used by `nominalDfSset`. -/
@[expose]
noncomputable def alphaDummy005 : Var :=
  (freshVar (((Class.cv alphaDummy000)).fv ∪ ((Class.cv alphaDummy001)).fv) 1)

/-- Bound variable `alphaDummy006` used by `nominalDfSset`. -/
@[expose]
noncomputable def alphaDummy006 (x y : Var) : Var :=
  (freshVar (((Class.cv x)).fv ∪ ((Class.cv y)).fv) 0)

/-- Bound variable `alphaDummy007` used by `nominalDfSset`. -/
@[expose]
noncomputable def alphaDummy007 (x y : Var) : Var :=
  (freshVar (((Class.cv x)).fv ∪ ((Class.cv y)).fv) 1)

/-- Bound variable `alphaDummy008` used by `nominalDfSset`. -/
@[expose]
noncomputable def alphaDummy008 : Var :=
  (freshVar (((synCcompl (Class.cab alphaDummy004 (synWrex alphaDummy005 (Class.cv alphaDummy000)
    (Wff.classEq (Class.cv alphaDummy004) (synCphi (Class.cv alphaDummy005))))))).fv ∪
    ((synCcompl (Class.cab alphaDummy004 (synWrex alphaDummy005 (Class.cv alphaDummy001)
    (Wff.classEq (Class.cv alphaDummy004) (synCun (synCphi (Class.cv alphaDummy005))
    (synCsn (synC0c)))))))).fv) 0)

/-- Bound variable `alphaDummy009` used by `nominalDfSset`. -/
@[expose]
noncomputable def alphaDummy009 (x y : Var) : Var :=
  (freshVar (((synCcompl (Class.cab (alphaDummy006 x y) (synWrex (alphaDummy007 x y) (Class.cv x)
    (Wff.classEq (Class.cv (alphaDummy006 x y)) (synCphi (Class.cv (alphaDummy007 x y)))))))).fv ∪
    ((synCcompl (Class.cab (alphaDummy006 x y) (synWrex (alphaDummy007 x y) (Class.cv y)
    (Wff.classEq (Class.cv (alphaDummy006 x y)) (synCun (synCphi (Class.cv (alphaDummy007 x y)))
    (synCsn (synC0c)))))))).fv) 0)

/-- Bound variable `alphaDummy010` used by `nominalDfSset`. -/
@[expose]
noncomputable def alphaDummy010 : Var :=
  (freshVar (((Class.cab alphaDummy004 (synWrex alphaDummy005 (Class.cv alphaDummy000)
    (Wff.classEq (Class.cv alphaDummy004) (synCphi (Class.cv alphaDummy005)))))).fv ∪
    ((Class.cab alphaDummy004 (synWrex alphaDummy005 (Class.cv alphaDummy000)
    (Wff.classEq (Class.cv alphaDummy004) (synCphi (Class.cv alphaDummy005)))))).fv) 0)

/-- Bound variable `alphaDummy011` used by `nominalDfSset`. -/
@[expose]
noncomputable def alphaDummy011 (x y : Var) : Var :=
  (freshVar (((Class.cab (alphaDummy006 x y) (synWrex (alphaDummy007 x y) (Class.cv x)
    (Wff.classEq (Class.cv (alphaDummy006 x y)) (synCphi (Class.cv (alphaDummy007 x y))))))).fv ∪
    ((Class.cab (alphaDummy006 x y) (synWrex (alphaDummy007 x y) (Class.cv x)
    (Wff.classEq (Class.cv (alphaDummy006 x y)) (synCphi (Class.cv (alphaDummy007 x y))))))).fv) 0)

/-- Bound variable `alphaDummy012` used by `nominalDfSset`. -/
@[expose]
noncomputable def alphaDummy012 : Var :=
  (freshVar (((Class.cv alphaDummy005)).fv) 0)

/-- Bound variable `alphaDummy013` used by `nominalDfSset`. -/
@[expose]
noncomputable def alphaDummy013 : Var :=
  (freshVar (((Class.cv alphaDummy005)).fv) 1)

/-- Bound variable `alphaDummy014` used by `nominalDfSset`. -/
@[expose]
noncomputable def alphaDummy014 (x y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy007 x y))).fv) 0)

/-- Bound variable `alphaDummy015` used by `nominalDfSset`. -/
@[expose]
noncomputable def alphaDummy015 (x y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy007 x y))).fv) 1)

/-- Bound variable `alphaDummy016` used by `nominalDfSset`. -/
@[expose]
noncomputable def alphaDummy016 : Var :=
  (freshVar (((Wff.classMem (Class.cv alphaDummy012) (synCnnc))).fv ∪
    ((synCplc (Class.cv alphaDummy012) (synC1c))).fv ∪ ((Class.cv alphaDummy012)).fv) 0)

/-- Bound variable `alphaDummy017` used by `nominalDfSset`. -/
@[expose]
noncomputable def alphaDummy017 (x y : Var) : Var :=
  (freshVar (((Wff.classMem (Class.cv (alphaDummy014 x y)) (synCnnc))).fv ∪
    ((synCplc (Class.cv (alphaDummy014 x y)) (synC1c))).fv ∪ ((Class.cv (alphaDummy014 x y))).fv) 0)

/-- Bound variable `alphaDummy018` used by `nominalDfSset`. -/
@[expose]
noncomputable def alphaDummy018 : Var :=
  (freshVar (((Class.cv alphaDummy012)).fv ∪ ((synC1c)).fv) 0)

/-- Bound variable `alphaDummy019` used by `nominalDfSset`. -/
@[expose]
noncomputable def alphaDummy019 : Var :=
  (freshVar (((Class.cv alphaDummy012)).fv ∪ ((synC1c)).fv) 1)

/-- Bound variable `alphaDummy020` used by `nominalDfSset`. -/
@[expose]
noncomputable def alphaDummy020 : Var :=
  (freshVar (((Class.cv alphaDummy012)).fv ∪ ((synC1c)).fv) 2)

/-- Bound variable `alphaDummy021` used by `nominalDfSset`. -/
@[expose]
noncomputable def alphaDummy021 (x y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy014 x y))).fv ∪ ((synC1c)).fv) 0)

/-- Bound variable `alphaDummy022` used by `nominalDfSset`. -/
@[expose]
noncomputable def alphaDummy022 (x y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy014 x y))).fv ∪ ((synC1c)).fv) 1)

/-- Bound variable `alphaDummy023` used by `nominalDfSset`. -/
@[expose]
noncomputable def alphaDummy023 (x y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy014 x y))).fv ∪ ((synC1c)).fv) 2)

/-- Bound variable `alphaDummy024` used by `nominalDfSset`. -/
@[expose]
noncomputable def alphaDummy024 : Var :=
  (freshVar (((synCnin (Class.cv alphaDummy019) (Class.cv alphaDummy020))).fv ∪
    ((synCnin (Class.cv alphaDummy019) (Class.cv alphaDummy020))).fv) 0)

/-- Bound variable `alphaDummy025` used by `nominalDfSset`. -/
@[expose]
noncomputable def alphaDummy025 (x y : Var) : Var :=
  (freshVar (((synCnin (Class.cv (alphaDummy022 x y)) (Class.cv (alphaDummy023 x y)))).fv ∪
    ((synCnin (Class.cv (alphaDummy022 x y)) (Class.cv (alphaDummy023 x y)))).fv) 0)

/-- Bound variable `alphaDummy026` used by `nominalDfSset`. -/
@[expose]
noncomputable def alphaDummy026 : Var :=
  (freshVar (((Class.cv alphaDummy019)).fv ∪ ((Class.cv alphaDummy020)).fv) 0)

/-- Bound variable `alphaDummy027` used by `nominalDfSset`. -/
@[expose]
noncomputable def alphaDummy027 (x y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy022 x y))).fv ∪ ((Class.cv (alphaDummy023 x y))).fv) 0)

/-- Bound variable `alphaDummy028` used by `nominalDfSset`. -/
@[expose]
noncomputable def alphaDummy028 : Var :=
  (freshVar (((synCcompl (Class.cv alphaDummy019))).fv ∪ ((synCcompl (Class.cv alphaDummy020))).fv)
    0)

/-- Bound variable `alphaDummy029` used by `nominalDfSset`. -/
@[expose]
noncomputable def alphaDummy029 (x y : Var) : Var :=
  (freshVar (((synCcompl (Class.cv (alphaDummy022 x y)))).fv ∪
    ((synCcompl (Class.cv (alphaDummy023 x y)))).fv) 0)

/-- Bound variable `alphaDummy030` used by `nominalDfSset`. -/
@[expose]
noncomputable def alphaDummy030 : Var :=
  (freshVar (((Class.cv alphaDummy019)).fv ∪ ((Class.cv alphaDummy019)).fv) 0)

/-- Bound variable `alphaDummy031` used by `nominalDfSset`. -/
@[expose]
noncomputable def alphaDummy031 (x y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy022 x y))).fv ∪ ((Class.cv (alphaDummy022 x y))).fv) 0)

/-- Bound variable `alphaDummy032` used by `nominalDfSset`. -/
@[expose]
noncomputable def alphaDummy032 : Var :=
  (freshVar (((Class.cv alphaDummy020)).fv ∪ ((Class.cv alphaDummy020)).fv) 0)

/-- Bound variable `alphaDummy033` used by `nominalDfSset`. -/
@[expose]
noncomputable def alphaDummy033 (x y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy023 x y))).fv ∪ ((Class.cv (alphaDummy023 x y))).fv) 0)

/-- Bound variable `alphaDummy034` used by `nominalDfSset`. -/
@[expose]
noncomputable def alphaDummy034 : Var :=
  (freshVar (((Class.cab alphaDummy004 (synWrex alphaDummy005 (Class.cv alphaDummy001)
    (Wff.classEq (Class.cv alphaDummy004) (synCun (synCphi (Class.cv alphaDummy005))
    (synCsn (synC0c))))))).fv ∪
    ((Class.cab alphaDummy004 (synWrex alphaDummy005 (Class.cv alphaDummy001)
    (Wff.classEq (Class.cv alphaDummy004) (synCun (synCphi (Class.cv alphaDummy005))
    (synCsn (synC0c))))))).fv) 0)

/-- Bound variable `alphaDummy035` used by `nominalDfSset`. -/
@[expose]
noncomputable def alphaDummy035 (x y : Var) : Var :=
  (freshVar (((Class.cab (alphaDummy006 x y) (synWrex (alphaDummy007 x y) (Class.cv y)
    (Wff.classEq (Class.cv (alphaDummy006 x y)) (synCun (synCphi (Class.cv (alphaDummy007 x y)))
    (synCsn (synC0c))))))).fv ∪ ((Class.cab (alphaDummy006 x y) (synWrex (alphaDummy007 x y)
    (Class.cv y) (Wff.classEq (Class.cv (alphaDummy006 x y))
    (synCun (synCphi (Class.cv (alphaDummy007 x y))) (synCsn (synC0c))))))).fv) 0)

/-- Bound variable `alphaDummy036` used by `nominalDfSset`. -/
@[expose]
noncomputable def alphaDummy036 : Var :=
  (freshVar (((synCcompl (synCphi (Class.cv alphaDummy005)))).fv ∪
    ((synCcompl (synCsn (synC0c)))).fv) 0)

/-- Bound variable `alphaDummy037` used by `nominalDfSset`. -/
@[expose]
noncomputable def alphaDummy037 (x y : Var) : Var :=
  (freshVar (((synCcompl (synCphi (Class.cv (alphaDummy007 x y))))).fv ∪
    ((synCcompl (synCsn (synC0c)))).fv) 0)

/-- Bound variable `alphaDummy038` used by `nominalDfSset`. -/
@[expose]
noncomputable def alphaDummy038 : Var :=
  (freshVar (((synCphi (Class.cv alphaDummy005))).fv ∪ ((synCphi (Class.cv alphaDummy005))).fv) 0)

/-- Bound variable `alphaDummy039` used by `nominalDfSset`. -/
@[expose]
noncomputable def alphaDummy039 (x y : Var) : Var :=
  (freshVar (((synCphi (Class.cv (alphaDummy007 x y)))).fv ∪
    ((synCphi (Class.cv (alphaDummy007 x y)))).fv) 0)

/-- Bound variable `alphaDummy040` used by `nominalDfSset`. -/
@[expose]
noncomputable def alphaDummy040 : Var :=
  (freshVar (((synCnin (Class.cv alphaDummy000) (Class.cv alphaDummy001))).fv ∪
    ((synCnin (Class.cv alphaDummy000) (Class.cv alphaDummy001))).fv) 0)

/-- Bound variable `alphaDummy041` used by `nominalDfSset`. -/
@[expose]
noncomputable def alphaDummy041 (x y : Var) : Var :=
  (freshVar (((synCnin (Class.cv x) (Class.cv y))).fv ∪ ((synCnin (Class.cv x) (Class.cv y))).fv) 0)

theorem support_mem_0000 :
    alphaDummy000 ∈ (({ alphaDummy000 } : Finset Var) ∪ ({ alphaDummy001 } : Finset Var) ∪
      ((synWss (Class.cv alphaDummy000) (Class.cv alphaDummy001))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  with_reducible rw [Finset.mem_union]
  left
  exact Finset.mem_singleton_self _

theorem support_mem_0001 (x y : Var) :
    x ∈ (({ x } : Finset Var) ∪ ({ y } : Finset Var) ∪ ((synWss (Class.cv x) (Class.cv y))).fv) :=
  by
  with_reducible rw [Finset.mem_union]
  left
  with_reducible rw [Finset.mem_union]
  left
  exact Finset.mem_singleton_self _

theorem support_mem_0002 :
    alphaDummy001 ∈ (({ alphaDummy000 } : Finset Var) ∪ ({ alphaDummy001 } : Finset Var) ∪
      ((synWss (Class.cv alphaDummy000) (Class.cv alphaDummy001))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  with_reducible rw [Finset.mem_union]
  right
  exact Finset.mem_singleton_self _

theorem support_mem_0003 (x y : Var) :
    y ∈ (({ x } : Finset Var) ∪ ({ y } : Finset Var) ∪ ((synWss (Class.cv x) (Class.cv y))).fv) :=
  by
  with_reducible rw [Finset.mem_union]
  left
  with_reducible rw [Finset.mem_union]
  right
  exact Finset.mem_singleton_self _

theorem support_mem_0004 :
    alphaDummy000 ∈ (((Class.cv alphaDummy000)).fv ∪ ((Class.cv alphaDummy001)).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0005 :
    alphaDummy000 ∈ (((synCcompl (Class.cab alphaDummy004 (synWrex alphaDummy005 (Class.cv
      alphaDummy000) (Wff.classEq (Class.cv alphaDummy004)
      (synCphi (Class.cv alphaDummy005))))))).fv ∪
      ((synCcompl (Class.cab alphaDummy004 (synWrex alphaDummy005 (Class.cv alphaDummy001)
      (Wff.classEq (Class.cv alphaDummy004) (synCun (synCphi (Class.cv alphaDummy005))
      (synCsn (synC0c)))))))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_ccompl]
  rw [fv_class_cab]
  with_reducible rw [Finset.mem_erase]
  constructor
  · exact (Nat.ne_of_lt (mem_lt_freshVar support_mem_0004 0))
  · rw [fv_syn_wrex]
    with_reducible rw [Finset.mem_union]
    left
    with_reducible rw [Finset.mem_erase]
    constructor
    · exact (Nat.ne_of_lt (mem_lt_freshVar support_mem_0004 1))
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

theorem support_mem_0008 :
    alphaDummy000 ∈ (((Class.cab alphaDummy004 (synWrex alphaDummy005 (Class.cv alphaDummy000)
      (Wff.classEq (Class.cv alphaDummy004) (synCphi (Class.cv alphaDummy005)))))).fv ∪
      ((Class.cab alphaDummy004 (synWrex alphaDummy005 (Class.cv alphaDummy000)
      (Wff.classEq (Class.cv alphaDummy004) (synCphi (Class.cv alphaDummy005)))))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cab]
  with_reducible rw [Finset.mem_erase]
  constructor
  · exact (Nat.ne_of_lt (mem_lt_freshVar support_mem_0004 0))
  · rw [fv_syn_wrex]
    with_reducible rw [Finset.mem_union]
    left
    with_reducible rw [Finset.mem_erase]
    constructor
    · exact (Nat.ne_of_lt (mem_lt_freshVar support_mem_0004 1))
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

theorem support_mem_0010 : alphaDummy005 ∈ (((Class.cv alphaDummy005)).fv) := by
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0011 (x y : Var) :
    (alphaDummy007 x y) ∈ (((Class.cv (alphaDummy007 x y))).fv) := by
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0012 :
    alphaDummy012 ∈ (((Wff.classMem (Class.cv alphaDummy012) (synCnnc))).fv ∪
      ((synCplc (Class.cv alphaDummy012) (synC1c))).fv ∪ ((Class.cv alphaDummy012)).fv) := by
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

theorem support_mem_0014 : alphaDummy012 ∈ (((Class.cv alphaDummy012)).fv ∪ ((synC1c)).fv) := by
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

theorem support_mem_0016 :
    alphaDummy019 ∈ (((synCnin (Class.cv alphaDummy019) (Class.cv alphaDummy020))).fv ∪
      ((synCnin (Class.cv alphaDummy019) (Class.cv alphaDummy020))).fv) := by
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

theorem support_mem_0018 :
    alphaDummy019 ∈ (((Class.cv alphaDummy019)).fv ∪ ((Class.cv alphaDummy020)).fv) := by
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

theorem support_mem_0020 :
    alphaDummy020 ∈ (((synCnin (Class.cv alphaDummy019) (Class.cv alphaDummy020))).fv ∪
      ((synCnin (Class.cv alphaDummy019) (Class.cv alphaDummy020))).fv) := by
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

theorem support_mem_0022 :
    alphaDummy020 ∈ (((Class.cv alphaDummy019)).fv ∪ ((Class.cv alphaDummy020)).fv) := by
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

theorem support_mem_0024 :
    alphaDummy019 ∈ (((synCcompl (Class.cv alphaDummy019))).fv ∪
      ((synCcompl (Class.cv alphaDummy020))).fv) := by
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

theorem support_mem_0026 :
    alphaDummy019 ∈ (((Class.cv alphaDummy019)).fv ∪ ((Class.cv alphaDummy019)).fv) := by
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

theorem support_mem_0028 :
    alphaDummy020 ∈ (((synCcompl (Class.cv alphaDummy019))).fv ∪
      ((synCcompl (Class.cv alphaDummy020))).fv) := by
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

theorem support_mem_0030 :
    alphaDummy020 ∈ (((Class.cv alphaDummy020)).fv ∪ ((Class.cv alphaDummy020)).fv) := by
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

theorem support_mem_0032 :
    alphaDummy001 ∈ (((Class.cv alphaDummy000)).fv ∪ ((Class.cv alphaDummy001)).fv) := by
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0033 :
    alphaDummy001 ∈ (((synCcompl (Class.cab alphaDummy004 (synWrex alphaDummy005 (Class.cv
      alphaDummy000) (Wff.classEq (Class.cv alphaDummy004)
      (synCphi (Class.cv alphaDummy005))))))).fv ∪
      ((synCcompl (Class.cab alphaDummy004 (synWrex alphaDummy005 (Class.cv alphaDummy001)
      (Wff.classEq (Class.cv alphaDummy004) (synCun (synCphi (Class.cv alphaDummy005))
      (synCsn (synC0c)))))))).fv) := by
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_syn_ccompl]
  rw [fv_class_cab]
  with_reducible rw [Finset.mem_erase]
  constructor
  · exact (Nat.ne_of_lt (mem_lt_freshVar support_mem_0032 0))
  · rw [fv_syn_wrex]
    with_reducible rw [Finset.mem_union]
    left
    with_reducible rw [Finset.mem_erase]
    constructor
    · exact (Nat.ne_of_lt (mem_lt_freshVar support_mem_0032 1))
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

theorem support_mem_0036 :
    alphaDummy001 ∈ (((Class.cab alphaDummy004 (synWrex alphaDummy005 (Class.cv alphaDummy001)
      (Wff.classEq (Class.cv alphaDummy004) (synCun (synCphi (Class.cv alphaDummy005))
      (synCsn (synC0c))))))).fv ∪
      ((Class.cab alphaDummy004 (synWrex alphaDummy005 (Class.cv alphaDummy001)
      (Wff.classEq (Class.cv alphaDummy004) (synCun (synCphi (Class.cv alphaDummy005))
      (synCsn (synC0c))))))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cab]
  with_reducible rw [Finset.mem_erase]
  constructor
  · exact (Nat.ne_of_lt (mem_lt_freshVar support_mem_0032 0))
  · rw [fv_syn_wrex]
    with_reducible rw [Finset.mem_union]
    left
    with_reducible rw [Finset.mem_erase]
    constructor
    · exact (Nat.ne_of_lt (mem_lt_freshVar support_mem_0032 1))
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

theorem support_mem_0038 :
    alphaDummy005 ∈ (((synCcompl (synCphi (Class.cv alphaDummy005)))).fv ∪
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

theorem support_mem_0040 :
    alphaDummy005 ∈ (((synCphi (Class.cv alphaDummy005))).fv ∪
      ((synCphi (Class.cv alphaDummy005))).fv) := by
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

theorem support_mem_0042 :
    alphaDummy000 ∈ (((synCnin (Class.cv alphaDummy000) (Class.cv alphaDummy001))).fv ∪
      ((synCnin (Class.cv alphaDummy000) (Class.cv alphaDummy001))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_cnin]
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0043 (x y : Var) :
    x ∈ (((synCnin (Class.cv x) (Class.cv y))).fv ∪ ((synCnin (Class.cv x) (Class.cv y))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_cnin]
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0044 :
    alphaDummy001 ∈ (((synCnin (Class.cv alphaDummy000) (Class.cv alphaDummy001))).fv ∪
      ((synCnin (Class.cv alphaDummy000) (Class.cv alphaDummy001))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_cnin]
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0045 (x y : Var) :
    y ∈ (((synCnin (Class.cv x) (Class.cv y))).fv ∪ ((synCnin (Class.cv x) (Class.cv y))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_cnin]
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem wpp_notmem_0000 : alphaDummy002 ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0001 (x y : Var) : (alphaDummy003 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0002 : alphaDummy000 ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0003 (x : Var) : x ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0004 : alphaDummy001 ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0005 (y : Var) : y ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0006 : alphaDummy008 ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0007 (x y : Var) : (alphaDummy009 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0008 : alphaDummy010 ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0009 (x y : Var) : (alphaDummy011 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0010 : alphaDummy004 ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0011 (x y : Var) : (alphaDummy006 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0012 : alphaDummy005 ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0013 (x y : Var) : (alphaDummy007 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0014 : alphaDummy013 ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0015 (x y : Var) : (alphaDummy015 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0016 : alphaDummy012 ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0017 (x y : Var) : (alphaDummy014 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0018 : alphaDummy016 ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0019 (x y : Var) : (alphaDummy017 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0020 : alphaDummy018 ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0021 (x y : Var) : (alphaDummy021 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0022 : alphaDummy019 ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0023 (x y : Var) : (alphaDummy022 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0024 : alphaDummy020 ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0025 (x y : Var) : (alphaDummy023 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0000` used by `nominalDfSset`. -/
@[expose]
noncomputable def wppRefl0000 (x y : Var) :
    TReflOn [(alphaDummy020, (alphaDummy023 x y)), (alphaDummy019, (alphaDummy022 x y)),
      (alphaDummy018, (alphaDummy021 x y)), (alphaDummy016, (alphaDummy017 x y)),
      (alphaDummy012, (alphaDummy014 x y)), (alphaDummy013, (alphaDummy015 x y)),
      (alphaDummy005, (alphaDummy007 x y)), (alphaDummy004, (alphaDummy006 x y)),
      (alphaDummy010, (alphaDummy011 x y)), (alphaDummy008, (alphaDummy009 x y)),
      (alphaDummy001, y), (alphaDummy000, x), (alphaDummy002, (alphaDummy003 x y))] ((synC1c)).fv :=
  by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => (wpp_notmem_0024) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0025 x y)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => (wpp_notmem_0022) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0023 x y)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => (wpp_notmem_0020) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0021 x y)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => (wpp_notmem_0018) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0019 x y)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => (wpp_notmem_0016) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0017 x y)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => (wpp_notmem_0014) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0015 x y)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => (wpp_notmem_0012) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0013 x y)) (h_eq ▸ hu))
                  (TAlphaVar.there (fun h_eq => (wpp_notmem_0010) (h_eq ▸ hu))
                    (fun h_eq => ((wpp_notmem_0011 x y)) (h_eq ▸ hu))
                    (TAlphaVar.there (fun h_eq => (wpp_notmem_0008) (h_eq ▸ hu))
                      (fun h_eq => ((wpp_notmem_0009 x y)) (h_eq ▸ hu))
                      (TAlphaVar.there (fun h_eq => (wpp_notmem_0006) (h_eq ▸ hu))
                        (fun h_eq => ((wpp_notmem_0007 x y)) (h_eq ▸ hu))
                        (TAlphaVar.there (fun h_eq => (wpp_notmem_0004) (h_eq ▸ hu))
                          (fun h_eq => ((wpp_notmem_0005 y)) (h_eq ▸ hu))
                          (TAlphaVar.there (fun h_eq => (wpp_notmem_0002) (h_eq ▸ hu))
                            (fun h_eq => ((wpp_notmem_0003 x)) (h_eq ▸ hu))
                            (TAlphaVar.there (fun h_eq => (wpp_notmem_0000) (h_eq ▸ hu))
                              (fun h_eq => ((wpp_notmem_0001 x y)) (h_eq ▸ hu))
                              (TAlphaVar.free (by simp) (by simp)))))))))))))))

theorem wpp_notmem_0026 : alphaDummy002 ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0027 (x y : Var) : (alphaDummy003 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0028 : alphaDummy000 ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0029 (x : Var) : x ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0030 : alphaDummy001 ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0031 (y : Var) : y ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0032 : alphaDummy008 ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0033 (x y : Var) : (alphaDummy009 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0034 : alphaDummy010 ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0035 (x y : Var) : (alphaDummy011 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0036 : alphaDummy004 ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0037 (x y : Var) : (alphaDummy006 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0038 : alphaDummy005 ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0039 (x y : Var) : (alphaDummy007 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0040 : alphaDummy013 ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0041 (x y : Var) : (alphaDummy015 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0042 : alphaDummy012 ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0043 (x y : Var) : (alphaDummy014 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0044 : alphaDummy016 ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0045 (x y : Var) : (alphaDummy017 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0046 : alphaDummy018 ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0047 (x y : Var) : (alphaDummy021 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0048 : alphaDummy019 ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0049 (x y : Var) : (alphaDummy022 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0050 : alphaDummy020 ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0051 (x y : Var) : (alphaDummy023 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0001` used by `nominalDfSset`. -/
@[expose]
noncomputable def wppRefl0001 (x y : Var) :
    TReflOn [(alphaDummy020, (alphaDummy023 x y)), (alphaDummy019, (alphaDummy022 x y)),
      (alphaDummy018, (alphaDummy021 x y)), (alphaDummy016, (alphaDummy017 x y)),
      (alphaDummy012, (alphaDummy014 x y)), (alphaDummy013, (alphaDummy015 x y)),
      (alphaDummy005, (alphaDummy007 x y)), (alphaDummy004, (alphaDummy006 x y)),
      (alphaDummy010, (alphaDummy011 x y)), (alphaDummy008, (alphaDummy009 x y)),
      (alphaDummy001, y), (alphaDummy000, x), (alphaDummy002, (alphaDummy003 x y))] ((synC0)).fv :=
  by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => (wpp_notmem_0050) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0051 x y)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => (wpp_notmem_0048) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0049 x y)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => (wpp_notmem_0046) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0047 x y)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => (wpp_notmem_0044) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0045 x y)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => (wpp_notmem_0042) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0043 x y)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => (wpp_notmem_0040) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0041 x y)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => (wpp_notmem_0038) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0039 x y)) (h_eq ▸ hu))
                  (TAlphaVar.there (fun h_eq => (wpp_notmem_0036) (h_eq ▸ hu))
                    (fun h_eq => ((wpp_notmem_0037 x y)) (h_eq ▸ hu))
                    (TAlphaVar.there (fun h_eq => (wpp_notmem_0034) (h_eq ▸ hu))
                      (fun h_eq => ((wpp_notmem_0035 x y)) (h_eq ▸ hu))
                      (TAlphaVar.there (fun h_eq => (wpp_notmem_0032) (h_eq ▸ hu))
                        (fun h_eq => ((wpp_notmem_0033 x y)) (h_eq ▸ hu))
                        (TAlphaVar.there (fun h_eq => (wpp_notmem_0030) (h_eq ▸ hu))
                          (fun h_eq => ((wpp_notmem_0031 y)) (h_eq ▸ hu))
                          (TAlphaVar.there (fun h_eq => (wpp_notmem_0028) (h_eq ▸ hu))
                            (fun h_eq => ((wpp_notmem_0029 x)) (h_eq ▸ hu))
                            (TAlphaVar.there (fun h_eq => (wpp_notmem_0026) (h_eq ▸ hu))
                              (fun h_eq => ((wpp_notmem_0027 x y)) (h_eq ▸ hu))
                              (TAlphaVar.free (by simp) (by simp)))))))))))))))

/-- Alpha certificate `splitAlpha0000` used by `nominalDfSset`. -/
@[expose]
noncomputable def splitAlpha0000 (x y : Var) :
    TAlphaWff [(alphaDummy020, (alphaDummy023 x y)), (alphaDummy019, (alphaDummy022 x y)),
      (alphaDummy018, (alphaDummy021 x y)), (alphaDummy016, (alphaDummy017 x y)),
      (alphaDummy012, (alphaDummy014 x y)), (alphaDummy013, (alphaDummy015 x y)),
      (alphaDummy005, (alphaDummy007 x y)), (alphaDummy004, (alphaDummy006 x y)),
      (alphaDummy010, (alphaDummy011 x y)), (alphaDummy008, (alphaDummy009 x y)),
      (alphaDummy001, y), (alphaDummy000, x), (alphaDummy002, (alphaDummy003 x y))]
      (Wff.imp (Wff.classEq (synCin (Class.cv alphaDummy019) (Class.cv alphaDummy020)) (synC0))
      (Wff.neg (Wff.classEq (Class.cv alphaDummy018) (synCun (Class.cv alphaDummy019)
      (Class.cv alphaDummy020))))) (Wff.imp (Wff.classEq (synCin (Class.cv (alphaDummy022 x y))
      (Class.cv (alphaDummy023 x y))) (synC0)) (Wff.neg (Wff.classEq (Class.cv (alphaDummy021 x y))
      (synCun (Class.cv (alphaDummy022 x y)) (Class.cv (alphaDummy023 x y)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0018 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0019 x y) 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar support_mem_0016 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0017 x y) 0)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv alphaDummy012)).fv ∪ ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (alphaDummy014 x y))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0022 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0023 x y) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0020 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0021 x y) 0)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.neg <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv alphaDummy012)).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy014 x y))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv alphaDummy012)).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy014 x y))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0026 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0027 x y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0024 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0025 x y) 0)) <| TAlphaVar.there
        (freshVar_injective (((Class.cv alphaDummy012)).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy014 x y))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0030 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0031 x y) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0028 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0029 x y) 0)) <| TAlphaVar.here _ _ _

theorem wpp_notmem_0052 : alphaDummy002 ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0053 (x y : Var) : (alphaDummy003 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0054 : alphaDummy000 ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0055 (x : Var) : x ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0056 : alphaDummy001 ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0057 (y : Var) : y ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0058 : alphaDummy008 ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0059 (x y : Var) : (alphaDummy009 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0060 : alphaDummy010 ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0061 (x y : Var) : (alphaDummy011 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0062 : alphaDummy004 ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0063 (x y : Var) : (alphaDummy006 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0064 : alphaDummy005 ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0065 (x y : Var) : (alphaDummy007 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0066 : alphaDummy013 ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0067 (x y : Var) : (alphaDummy015 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0068 : alphaDummy012 ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0069 (x y : Var) : (alphaDummy014 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0070 : alphaDummy016 ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0071 (x y : Var) : (alphaDummy017 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0002` used by `nominalDfSset`. -/
@[expose]
noncomputable def wppRefl0002 (x y : Var) :
    TReflOn [(alphaDummy016, (alphaDummy017 x y)), (alphaDummy012, (alphaDummy014 x y)),
      (alphaDummy013, (alphaDummy015 x y)), (alphaDummy005, (alphaDummy007 x y)),
      (alphaDummy004, (alphaDummy006 x y)), (alphaDummy010, (alphaDummy011 x y)),
      (alphaDummy008, (alphaDummy009 x y)), (alphaDummy001, y), (alphaDummy000, x),
      (alphaDummy002, (alphaDummy003 x y))] ((synCnnc)).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => (wpp_notmem_0070) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0071 x y)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => (wpp_notmem_0068) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0069 x y)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => (wpp_notmem_0066) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0067 x y)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => (wpp_notmem_0064) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0065 x y)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => (wpp_notmem_0062) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0063 x y)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => (wpp_notmem_0060) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0061 x y)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => (wpp_notmem_0058) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0059 x y)) (h_eq ▸ hu))
                  (TAlphaVar.there (fun h_eq => (wpp_notmem_0056) (h_eq ▸ hu))
                    (fun h_eq => ((wpp_notmem_0057 y)) (h_eq ▸ hu))
                    (TAlphaVar.there (fun h_eq => (wpp_notmem_0054) (h_eq ▸ hu))
                      (fun h_eq => ((wpp_notmem_0055 x)) (h_eq ▸ hu))
                      (TAlphaVar.there (fun h_eq => (wpp_notmem_0052) (h_eq ▸ hu))
                        (fun h_eq => ((wpp_notmem_0053 x y)) (h_eq ▸ hu))
                        (TAlphaVar.free (by simp) (by simp))))))))))))

/-- Alpha certificate `splitAlpha0001` used by `nominalDfSset`. -/
@[expose]
noncomputable def splitAlpha0001 (x y : Var) (dv_x_y : x ≠ y) :
    TAlphaWff [(alphaDummy005, (alphaDummy007 x y)), (alphaDummy004, (alphaDummy006 x y)),
      (alphaDummy010, (alphaDummy011 x y)), (alphaDummy008, (alphaDummy009 x y)),
      (alphaDummy001, y), (alphaDummy000, x), (alphaDummy002, (alphaDummy003 x y))]
      (Wff.imp (Wff.classMem (Class.cv alphaDummy005) (Class.cv alphaDummy000))
      (Wff.neg (Wff.classEq (Class.cv alphaDummy004) (synCphi (Class.cv alphaDummy005)))))
      (Wff.imp (Wff.classMem (Class.cv (alphaDummy007 x y)) (Class.cv x))
      (Wff.neg (Wff.classEq (Class.cv (alphaDummy006 x y))
      (synCphi (Class.cv (alphaDummy007 x y)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0004 1))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0006 x y) 1)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0004 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0006 x y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0008 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0009 x y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0005 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0007 x y) 0)) <|
      TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide)) dv_x_y <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv alphaDummy000)).fv ∪ ((Class.cv alphaDummy001)).fv) (by
            decide))
        (freshVar_injective (((Class.cv x)).fv ∪ ((Class.cv y)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0010 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0011 x y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0010 1))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0011 x y) 1)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv alphaDummy005)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy007 x y))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0014 1))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0015 x y) 1)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar support_mem_0014 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0015 x y) 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar support_mem_0012 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 x y) 0)) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <|
          TAlphaWff.neg (splitAlpha0000 x y)) <| TAlphaWff.classMem
        (TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0012 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 x y) 0)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0012 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 x y) 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0012 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 x y) 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])

theorem wpp_notmem_0072 : alphaDummy034 ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0073 (x y : Var) : (alphaDummy035 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0074 : alphaDummy036 ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0075 (x y : Var) : (alphaDummy037 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0076 : alphaDummy038 ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0077 (x y : Var) : (alphaDummy039 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0003` used by `nominalDfSset`. -/
@[expose]
noncomputable def wppRefl0003 (x y : Var) :
    TReflOn [(alphaDummy020, (alphaDummy023 x y)), (alphaDummy019, (alphaDummy022 x y)),
      (alphaDummy018, (alphaDummy021 x y)), (alphaDummy016, (alphaDummy017 x y)),
      (alphaDummy012, (alphaDummy014 x y)), (alphaDummy013, (alphaDummy015 x y)),
      (alphaDummy038, (alphaDummy039 x y)), (alphaDummy036, (alphaDummy037 x y)),
      (alphaDummy005, (alphaDummy007 x y)), (alphaDummy004, (alphaDummy006 x y)),
      (alphaDummy034, (alphaDummy035 x y)), (alphaDummy008, (alphaDummy009 x y)),
      (alphaDummy001, y), (alphaDummy000, x), (alphaDummy002, (alphaDummy003 x y))] ((synC1c)).fv :=
  by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => (wpp_notmem_0024) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0025 x y)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => (wpp_notmem_0022) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0023 x y)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => (wpp_notmem_0020) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0021 x y)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => (wpp_notmem_0018) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0019 x y)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => (wpp_notmem_0016) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0017 x y)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => (wpp_notmem_0014) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0015 x y)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => (wpp_notmem_0076) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0077 x y)) (h_eq ▸ hu))
                  (TAlphaVar.there (fun h_eq => (wpp_notmem_0074) (h_eq ▸ hu))
                    (fun h_eq => ((wpp_notmem_0075 x y)) (h_eq ▸ hu))
                    (TAlphaVar.there (fun h_eq => (wpp_notmem_0012) (h_eq ▸ hu))
                      (fun h_eq => ((wpp_notmem_0013 x y)) (h_eq ▸ hu))
                      (TAlphaVar.there (fun h_eq => (wpp_notmem_0010) (h_eq ▸ hu))
                        (fun h_eq => ((wpp_notmem_0011 x y)) (h_eq ▸ hu))
                        (TAlphaVar.there (fun h_eq => (wpp_notmem_0072) (h_eq ▸ hu))
                          (fun h_eq => ((wpp_notmem_0073 x y)) (h_eq ▸ hu))
                          (TAlphaVar.there (fun h_eq => (wpp_notmem_0006) (h_eq ▸ hu))
                            (fun h_eq => ((wpp_notmem_0007 x y)) (h_eq ▸ hu))
                            (TAlphaVar.there (fun h_eq => (wpp_notmem_0004) (h_eq ▸ hu))
                              (fun h_eq => ((wpp_notmem_0005 y)) (h_eq ▸ hu)) (TAlphaVar.there
                                (fun h_eq => (wpp_notmem_0002) (h_eq ▸ hu))
                                (fun h_eq => ((wpp_notmem_0003 x)) (h_eq ▸ hu)) (TAlphaVar.there
                                  (fun h_eq => (wpp_notmem_0000) (h_eq ▸ hu))
                                  (fun h_eq => ((wpp_notmem_0001 x y)) (h_eq ▸ hu))
                                  (TAlphaVar.free (by simp) (by simp)))))))))))))))))

theorem wpp_notmem_0078 : alphaDummy034 ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0079 (x y : Var) : (alphaDummy035 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0080 : alphaDummy036 ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0081 (x y : Var) : (alphaDummy037 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0082 : alphaDummy038 ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0083 (x y : Var) : (alphaDummy039 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0004` used by `nominalDfSset`. -/
@[expose]
noncomputable def wppRefl0004 (x y : Var) :
    TReflOn [(alphaDummy020, (alphaDummy023 x y)), (alphaDummy019, (alphaDummy022 x y)),
      (alphaDummy018, (alphaDummy021 x y)), (alphaDummy016, (alphaDummy017 x y)),
      (alphaDummy012, (alphaDummy014 x y)), (alphaDummy013, (alphaDummy015 x y)),
      (alphaDummy038, (alphaDummy039 x y)), (alphaDummy036, (alphaDummy037 x y)),
      (alphaDummy005, (alphaDummy007 x y)), (alphaDummy004, (alphaDummy006 x y)),
      (alphaDummy034, (alphaDummy035 x y)), (alphaDummy008, (alphaDummy009 x y)),
      (alphaDummy001, y), (alphaDummy000, x), (alphaDummy002, (alphaDummy003 x y))] ((synC0)).fv :=
  by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => (wpp_notmem_0050) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0051 x y)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => (wpp_notmem_0048) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0049 x y)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => (wpp_notmem_0046) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0047 x y)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => (wpp_notmem_0044) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0045 x y)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => (wpp_notmem_0042) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0043 x y)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => (wpp_notmem_0040) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0041 x y)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => (wpp_notmem_0082) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0083 x y)) (h_eq ▸ hu))
                  (TAlphaVar.there (fun h_eq => (wpp_notmem_0080) (h_eq ▸ hu))
                    (fun h_eq => ((wpp_notmem_0081 x y)) (h_eq ▸ hu))
                    (TAlphaVar.there (fun h_eq => (wpp_notmem_0038) (h_eq ▸ hu))
                      (fun h_eq => ((wpp_notmem_0039 x y)) (h_eq ▸ hu))
                      (TAlphaVar.there (fun h_eq => (wpp_notmem_0036) (h_eq ▸ hu))
                        (fun h_eq => ((wpp_notmem_0037 x y)) (h_eq ▸ hu))
                        (TAlphaVar.there (fun h_eq => (wpp_notmem_0078) (h_eq ▸ hu))
                          (fun h_eq => ((wpp_notmem_0079 x y)) (h_eq ▸ hu))
                          (TAlphaVar.there (fun h_eq => (wpp_notmem_0032) (h_eq ▸ hu))
                            (fun h_eq => ((wpp_notmem_0033 x y)) (h_eq ▸ hu))
                            (TAlphaVar.there (fun h_eq => (wpp_notmem_0030) (h_eq ▸ hu))
                              (fun h_eq => ((wpp_notmem_0031 y)) (h_eq ▸ hu)) (TAlphaVar.there
                                (fun h_eq => (wpp_notmem_0028) (h_eq ▸ hu))
                                (fun h_eq => ((wpp_notmem_0029 x)) (h_eq ▸ hu)) (TAlphaVar.there
                                  (fun h_eq => (wpp_notmem_0026) (h_eq ▸ hu))
                                  (fun h_eq => ((wpp_notmem_0027 x y)) (h_eq ▸ hu))
                                  (TAlphaVar.free (by simp) (by simp)))))))))))))))))

/-- Alpha certificate `splitAlpha0002` used by `nominalDfSset`. -/
@[expose]
noncomputable def splitAlpha0002 (x y : Var) :
    TAlphaWff [(alphaDummy020, (alphaDummy023 x y)), (alphaDummy019, (alphaDummy022 x y)),
      (alphaDummy018, (alphaDummy021 x y)), (alphaDummy016, (alphaDummy017 x y)),
      (alphaDummy012, (alphaDummy014 x y)), (alphaDummy013, (alphaDummy015 x y)),
      (alphaDummy038, (alphaDummy039 x y)), (alphaDummy036, (alphaDummy037 x y)),
      (alphaDummy005, (alphaDummy007 x y)), (alphaDummy004, (alphaDummy006 x y)),
      (alphaDummy034, (alphaDummy035 x y)), (alphaDummy008, (alphaDummy009 x y)),
      (alphaDummy001, y), (alphaDummy000, x), (alphaDummy002, (alphaDummy003 x y))]
      (Wff.imp (Wff.classEq (synCin (Class.cv alphaDummy019) (Class.cv alphaDummy020)) (synC0))
      (Wff.neg (Wff.classEq (Class.cv alphaDummy018) (synCun (Class.cv alphaDummy019)
      (Class.cv alphaDummy020))))) (Wff.imp (Wff.classEq (synCin (Class.cv (alphaDummy022 x y))
      (Class.cv (alphaDummy023 x y))) (synC0)) (Wff.neg (Wff.classEq (Class.cv (alphaDummy021 x y))
      (synCun (Class.cv (alphaDummy022 x y)) (Class.cv (alphaDummy023 x y)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0018 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0019 x y) 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar support_mem_0016 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0017 x y) 0)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv alphaDummy012)).fv ∪ ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (alphaDummy014 x y))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0022 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0023 x y) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0020 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0021 x y) 0)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.neg <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv alphaDummy012)).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy014 x y))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv alphaDummy012)).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy014 x y))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0026 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0027 x y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0024 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0025 x y) 0)) <| TAlphaVar.there
        (freshVar_injective (((Class.cv alphaDummy012)).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy014 x y))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0030 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0031 x y) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0028 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0029 x y) 0)) <| TAlphaVar.here _ _ _

theorem wpp_notmem_0084 : alphaDummy034 ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0085 (x y : Var) : (alphaDummy035 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0086 : alphaDummy036 ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0087 (x y : Var) : (alphaDummy037 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0088 : alphaDummy038 ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0089 (x y : Var) : (alphaDummy039 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0005` used by `nominalDfSset`. -/
@[expose]
noncomputable def wppRefl0005 (x y : Var) :
    TReflOn [(alphaDummy016, (alphaDummy017 x y)), (alphaDummy012, (alphaDummy014 x y)),
      (alphaDummy013, (alphaDummy015 x y)), (alphaDummy038, (alphaDummy039 x y)),
      (alphaDummy036, (alphaDummy037 x y)), (alphaDummy005, (alphaDummy007 x y)),
      (alphaDummy004, (alphaDummy006 x y)), (alphaDummy034, (alphaDummy035 x y)),
      (alphaDummy008, (alphaDummy009 x y)), (alphaDummy001, y), (alphaDummy000, x),
      (alphaDummy002, (alphaDummy003 x y))] ((synCnnc)).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => (wpp_notmem_0070) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0071 x y)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => (wpp_notmem_0068) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0069 x y)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => (wpp_notmem_0066) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0067 x y)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => (wpp_notmem_0088) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0089 x y)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => (wpp_notmem_0086) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0087 x y)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => (wpp_notmem_0064) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0065 x y)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => (wpp_notmem_0062) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0063 x y)) (h_eq ▸ hu))
                  (TAlphaVar.there (fun h_eq => (wpp_notmem_0084) (h_eq ▸ hu))
                    (fun h_eq => ((wpp_notmem_0085 x y)) (h_eq ▸ hu))
                    (TAlphaVar.there (fun h_eq => (wpp_notmem_0058) (h_eq ▸ hu))
                      (fun h_eq => ((wpp_notmem_0059 x y)) (h_eq ▸ hu))
                      (TAlphaVar.there (fun h_eq => (wpp_notmem_0056) (h_eq ▸ hu))
                        (fun h_eq => ((wpp_notmem_0057 y)) (h_eq ▸ hu))
                        (TAlphaVar.there (fun h_eq => (wpp_notmem_0054) (h_eq ▸ hu))
                          (fun h_eq => ((wpp_notmem_0055 x)) (h_eq ▸ hu))
                          (TAlphaVar.there (fun h_eq => (wpp_notmem_0052) (h_eq ▸ hu))
                            (fun h_eq => ((wpp_notmem_0053 x y)) (h_eq ▸ hu))
                            (TAlphaVar.free (by simp) (by simp))))))))))))))

/-- Alpha certificate `splitAlpha0003` used by `nominalDfSset`. -/
@[expose]
noncomputable def splitAlpha0003 (x y : Var) :
    TAlphaWff [(alphaDummy038, (alphaDummy039 x y)), (alphaDummy036, (alphaDummy037 x y)),
      (alphaDummy005, (alphaDummy007 x y)), (alphaDummy004, (alphaDummy006 x y)),
      (alphaDummy034, (alphaDummy035 x y)), (alphaDummy008, (alphaDummy009 x y)),
      (alphaDummy001, y), (alphaDummy000, x), (alphaDummy002, (alphaDummy003 x y))]
      (Wff.imp (Wff.classMem (Class.cv alphaDummy038) (synCphi (Class.cv alphaDummy005)))
      (Wff.neg (Wff.classMem (Class.cv alphaDummy038) (synCphi (Class.cv alphaDummy005)))))
      (Wff.imp (Wff.classMem (Class.cv (alphaDummy039 x y))
      (synCphi (Class.cv (alphaDummy007 x y))))
      (Wff.neg (Wff.classMem (Class.cv (alphaDummy039 x y))
      (synCphi (Class.cv (alphaDummy007 x y)))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0010 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0011 x y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0010 1))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0011 x y) 1)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0040 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0041 x y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0038 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0039 x y) 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv alphaDummy005)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy007 x y))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0014 1))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0015 x y) 1)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar support_mem_0014 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0015 x y) 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar support_mem_0012 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 x y) 0)) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <|
          TAlphaWff.neg (splitAlpha0002 x y)) <| TAlphaWff.classMem
        (TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0012 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 x y) 0)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0012 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 x y) 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0012 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 x y) 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])

theorem wpp_notmem_0090 : alphaDummy002 ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0091 (x y : Var) : (alphaDummy003 x y) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0092 : alphaDummy000 ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0093 (x : Var) : x ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0094 : alphaDummy001 ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0095 (y : Var) : y ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0096 : alphaDummy008 ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0097 (x y : Var) : (alphaDummy009 x y) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0098 : alphaDummy034 ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0099 (x y : Var) : (alphaDummy035 x y) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0100 : alphaDummy004 ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0101 (x y : Var) : (alphaDummy006 x y) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0102 : alphaDummy005 ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0103 (x y : Var) : (alphaDummy007 x y) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0104 : alphaDummy036 ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0105 (x y : Var) : (alphaDummy037 x y) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0006` used by `nominalDfSset`. -/
@[expose]
noncomputable def wppRefl0006 (x y : Var) :
    TReflOn [(alphaDummy036, (alphaDummy037 x y)), (alphaDummy005, (alphaDummy007 x y)),
      (alphaDummy004, (alphaDummy006 x y)), (alphaDummy034, (alphaDummy035 x y)),
      (alphaDummy008, (alphaDummy009 x y)), (alphaDummy001, y), (alphaDummy000, x),
      (alphaDummy002, (alphaDummy003 x y))] ((synCcompl (synCsn (synC0c)))).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => (wpp_notmem_0104) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0105 x y)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => (wpp_notmem_0102) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0103 x y)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => (wpp_notmem_0100) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0101 x y)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => (wpp_notmem_0098) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0099 x y)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => (wpp_notmem_0096) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0097 x y)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => (wpp_notmem_0094) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0095 y)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => (wpp_notmem_0092) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0093 x)) (h_eq ▸ hu))
                  (TAlphaVar.there (fun h_eq => (wpp_notmem_0090) (h_eq ▸ hu))
                    (fun h_eq => ((wpp_notmem_0091 x y)) (h_eq ▸ hu))
                    (TAlphaVar.free (by simp) (by simp))))))))))

/-- Alpha certificate `splitAlpha0004` used by `nominalDfSset`. -/
@[expose]
noncomputable def splitAlpha0004 (x y : Var) (dv_x_y : x ≠ y) :
    TAlphaWff [(alphaDummy001, y), (alphaDummy000, x), (alphaDummy002, (alphaDummy003 x y))]
      (Wff.classEq (Class.cv alphaDummy002) (synCop (Class.cv alphaDummy000)
      (Class.cv alphaDummy001))) (Wff.classEq (Class.cv (alphaDummy003 x y)) (synCop (Class.cv x)
      (Class.cv y))) :=
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there (Ne.symm (Nat.ne_of_lt (mem_lt_freshVar support_mem_0002 0)))
        (Ne.symm (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0003 x y) 0))) <| TAlphaVar.there
        (Ne.symm (Nat.ne_of_lt (mem_lt_freshVar support_mem_0000 0)))
        (Ne.symm (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0001 x y) 0))) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex (TAlphaWff.neg (splitAlpha0001 x y dv_x_y))) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conjSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0032 1))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0034 x y) 1)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0032 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0034 x y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0036 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0037 x y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0033 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0035 x y) 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv alphaDummy000)).fv ∪ ((Class.cv alphaDummy001)).fv) (by
            decide))
        (freshVar_injective (((Class.cv x)).fv ∪ ((Class.cv y)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg (TAlphaWff.neg (splitAlpha0003 x y))) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])

end SsetAlpha

open SsetAlpha

/-- Checked nominal proof certificate identified upstream as `nominal_df_sset`. -/
@[expose]
noncomputable def nominalDfSset (x : Var) (y : Var) (dv_x_y : x ≠ y) :
    Nominal.NPrf (.classEq (synCsset) (synCopab x y (synWss (.cv x) (.cv y)))) :=
  by
  exact Nominal.alphaClassEq <| TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.ex <|
    TAlphaWff.conj (splitAlpha0004 x y dv_x_y) <| TAlphaWff.classEq
      (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
        TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
        TAlphaWff.neg <| TAlphaWff.conj
          (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
            TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0004 0))
              (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0006 x y) 0)) <| TAlphaVar.there
              (Nat.ne_of_lt (mem_lt_freshVar support_mem_0042 0))
              (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0043 x y) 0)) <|
            TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide)) dv_x_y <|
            TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
        TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0032 0))
          (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0034 x y) 0)) <| TAlphaVar.there
          (Nat.ne_of_lt (mem_lt_freshVar support_mem_0044 0))
          (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0045 x y) 0)) <| TAlphaVar.here _ _ _) <|
    TAlphaClass.cv <| TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide)) dv_x_y <|
    TAlphaVar.here _ _ _

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
