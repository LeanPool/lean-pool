/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NominalAlphaTransport
public import LeanPool.NFWeakPartition.WPPCompactSyntaxFVExplicitPart010
public import LeanPool.NFWeakPartition.FocusedFVPaths

/-! NF weak partition development: NominalAlphaRepairedBase001047FvReflected001. -/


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

/-! Shared variables, support facts, and alpha certificates for `nominalDfFv`. -/


namespace FvAlpha

/-- Bound variable `alphaDummy000` used by `nominalDfFv`. -/
@[expose]
noncomputable def alphaDummy000 (A F : Class) : Var :=
  (freshVar ((F).fv ∪ (A).fv) 0)

/-- Bound variable `alphaDummy001` used by `nominalDfFv`. -/
@[expose]
noncomputable def alphaDummy001 (A F : Class) : Var :=
  (freshVar (({ (alphaDummy000 A F) } : Finset Var) ∪
    ((synWbr A F (Class.cv (alphaDummy000 A F)))).fv) 0)

/-- Bound variable `alphaDummy002` used by `nominalDfFv`. -/
@[expose]
noncomputable def alphaDummy002 (x : Var) (A F : Class) : Var :=
  (freshVar (({ x } : Finset Var) ∪ ((synWbr A F (Class.cv x))).fv) 0)

/-- Bound variable `alphaDummy003` used by `nominalDfFv`. -/
@[expose]
noncomputable def alphaDummy003 (A F : Class) : Var :=
  (freshVar (((Class.cab (alphaDummy001 A F) (Wff.classEq (Class.cab (alphaDummy000 A F)
    (synWbr A F (Class.cv (alphaDummy000 A F)))) (synCsn (Class.cv (alphaDummy001 A F)))))).fv) 0)

/-- Bound variable `alphaDummy004` used by `nominalDfFv`. -/
@[expose]
noncomputable def alphaDummy004 (A F : Class) : Var :=
  (freshVar (((Class.cab (alphaDummy001 A F) (Wff.classEq (Class.cab (alphaDummy000 A F)
    (synWbr A F (Class.cv (alphaDummy000 A F)))) (synCsn (Class.cv (alphaDummy001 A F)))))).fv) 1)

/-- Bound variable `alphaDummy005` used by `nominalDfFv`. -/
@[expose]
noncomputable def alphaDummy005 (x : Var) (A F : Class) : Var :=
  (freshVar (((Class.cab (alphaDummy002 x A F) (Wff.classEq (Class.cab x (synWbr A F (Class.cv x)))
    (synCsn (Class.cv (alphaDummy002 x A F)))))).fv) 0)

/-- Bound variable `alphaDummy006` used by `nominalDfFv`. -/
@[expose]
noncomputable def alphaDummy006 (x : Var) (A F : Class) : Var :=
  (freshVar (((Class.cab (alphaDummy002 x A F) (Wff.classEq (Class.cab x (synWbr A F (Class.cv x)))
    (synCsn (Class.cv (alphaDummy002 x A F)))))).fv) 1)

/-- Bound variable `alphaDummy007` used by `nominalDfFv`. -/
@[expose]
noncomputable def alphaDummy007 (A F : Class) : Var :=
  (freshVar ((A).fv ∪ ((Class.cv (alphaDummy000 A F))).fv) 0)

/-- Bound variable `alphaDummy008` used by `nominalDfFv`. -/
@[expose]
noncomputable def alphaDummy008 (A F : Class) : Var :=
  (freshVar ((A).fv ∪ ((Class.cv (alphaDummy000 A F))).fv) 1)

/-- Bound variable `alphaDummy009` used by `nominalDfFv`. -/
@[expose]
noncomputable def alphaDummy009 (x : Var) (A : Class) : Var :=
  (freshVar ((A).fv ∪ ((Class.cv x)).fv) 0)

/-- Bound variable `alphaDummy010` used by `nominalDfFv`. -/
@[expose]
noncomputable def alphaDummy010 (x : Var) (A : Class) : Var :=
  (freshVar ((A).fv ∪ ((Class.cv x)).fv) 1)

/-- Bound variable `alphaDummy011` used by `nominalDfFv`. -/
@[expose]
noncomputable def alphaDummy011 (A F : Class) : Var :=
  (freshVar (((synCcompl (Class.cab (alphaDummy007 A F) (synWrex (alphaDummy008 A F) A
    (Wff.classEq (Class.cv (alphaDummy007 A F)) (synCphi (Class.cv (alphaDummy008 A F)))))))).fv ∪
    ((synCcompl (Class.cab (alphaDummy007 A F) (synWrex (alphaDummy008 A F)
    (Class.cv (alphaDummy000 A F)) (Wff.classEq (Class.cv (alphaDummy007 A F))
    (synCun (synCphi (Class.cv (alphaDummy008 A F))) (synCsn (synC0c)))))))).fv) 0)

/-- Bound variable `alphaDummy012` used by `nominalDfFv`. -/
@[expose]
noncomputable def alphaDummy012 (x : Var) (A : Class) : Var :=
  (freshVar (((synCcompl (Class.cab (alphaDummy009 x A) (synWrex (alphaDummy010 x A) A
    (Wff.classEq (Class.cv (alphaDummy009 x A)) (synCphi (Class.cv (alphaDummy010 x A)))))))).fv ∪
    ((synCcompl (Class.cab (alphaDummy009 x A) (synWrex (alphaDummy010 x A) (Class.cv x)
    (Wff.classEq (Class.cv (alphaDummy009 x A)) (synCun (synCphi (Class.cv (alphaDummy010 x A)))
    (synCsn (synC0c)))))))).fv) 0)

/-- Bound variable `alphaDummy013` used by `nominalDfFv`. -/
@[expose]
noncomputable def alphaDummy013 (A F : Class) : Var :=
  (freshVar (((Class.cab (alphaDummy007 A F) (synWrex (alphaDummy008 A F) A
    (Wff.classEq (Class.cv (alphaDummy007 A F)) (synCphi (Class.cv (alphaDummy008 A F))))))).fv ∪
    ((Class.cab (alphaDummy007 A F) (synWrex (alphaDummy008 A F) A
    (Wff.classEq (Class.cv (alphaDummy007 A F)) (synCphi (Class.cv (alphaDummy008 A F))))))).fv) 0)

/-- Bound variable `alphaDummy014` used by `nominalDfFv`. -/
@[expose]
noncomputable def alphaDummy014 (x : Var) (A : Class) : Var :=
  (freshVar (((Class.cab (alphaDummy009 x A) (synWrex (alphaDummy010 x A) A
    (Wff.classEq (Class.cv (alphaDummy009 x A)) (synCphi (Class.cv (alphaDummy010 x A))))))).fv ∪
    ((Class.cab (alphaDummy009 x A) (synWrex (alphaDummy010 x A) A
    (Wff.classEq (Class.cv (alphaDummy009 x A)) (synCphi (Class.cv (alphaDummy010 x A))))))).fv) 0)

/-- Bound variable `alphaDummy015` used by `nominalDfFv`. -/
@[expose]
noncomputable def alphaDummy015 (A F : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy008 A F))).fv) 0)

/-- Bound variable `alphaDummy016` used by `nominalDfFv`. -/
@[expose]
noncomputable def alphaDummy016 (A F : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy008 A F))).fv) 1)

/-- Bound variable `alphaDummy017` used by `nominalDfFv`. -/
@[expose]
noncomputable def alphaDummy017 (x : Var) (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy010 x A))).fv) 0)

/-- Bound variable `alphaDummy018` used by `nominalDfFv`. -/
@[expose]
noncomputable def alphaDummy018 (x : Var) (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy010 x A))).fv) 1)

/-- Bound variable `alphaDummy019` used by `nominalDfFv`. -/
@[expose]
noncomputable def alphaDummy019 (A F : Class) : Var :=
  (freshVar (((Wff.classMem (Class.cv (alphaDummy015 A F)) (synCnnc))).fv ∪
    ((synCplc (Class.cv (alphaDummy015 A F)) (synC1c))).fv ∪ ((Class.cv (alphaDummy015 A F))).fv) 0)

/-- Bound variable `alphaDummy020` used by `nominalDfFv`. -/
@[expose]
noncomputable def alphaDummy020 (x : Var) (A : Class) : Var :=
  (freshVar (((Wff.classMem (Class.cv (alphaDummy017 x A)) (synCnnc))).fv ∪
    ((synCplc (Class.cv (alphaDummy017 x A)) (synC1c))).fv ∪ ((Class.cv (alphaDummy017 x A))).fv) 0)

/-- Bound variable `alphaDummy021` used by `nominalDfFv`. -/
@[expose]
noncomputable def alphaDummy021 (A F : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy015 A F))).fv ∪ ((synC1c)).fv) 0)

/-- Bound variable `alphaDummy022` used by `nominalDfFv`. -/
@[expose]
noncomputable def alphaDummy022 (A F : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy015 A F))).fv ∪ ((synC1c)).fv) 1)

/-- Bound variable `alphaDummy023` used by `nominalDfFv`. -/
@[expose]
noncomputable def alphaDummy023 (A F : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy015 A F))).fv ∪ ((synC1c)).fv) 2)

/-- Bound variable `alphaDummy024` used by `nominalDfFv`. -/
@[expose]
noncomputable def alphaDummy024 (x : Var) (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy017 x A))).fv ∪ ((synC1c)).fv) 0)

/-- Bound variable `alphaDummy025` used by `nominalDfFv`. -/
@[expose]
noncomputable def alphaDummy025 (x : Var) (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy017 x A))).fv ∪ ((synC1c)).fv) 1)

/-- Bound variable `alphaDummy026` used by `nominalDfFv`. -/
@[expose]
noncomputable def alphaDummy026 (x : Var) (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy017 x A))).fv ∪ ((synC1c)).fv) 2)

/-- Bound variable `alphaDummy027` used by `nominalDfFv`. -/
@[expose]
noncomputable def alphaDummy027 (A F : Class) : Var :=
  (freshVar (((synCnin (Class.cv (alphaDummy022 A F)) (Class.cv (alphaDummy023 A F)))).fv ∪
    ((synCnin (Class.cv (alphaDummy022 A F)) (Class.cv (alphaDummy023 A F)))).fv) 0)

/-- Bound variable `alphaDummy028` used by `nominalDfFv`. -/
@[expose]
noncomputable def alphaDummy028 (x : Var) (A : Class) : Var :=
  (freshVar (((synCnin (Class.cv (alphaDummy025 x A)) (Class.cv (alphaDummy026 x A)))).fv ∪
    ((synCnin (Class.cv (alphaDummy025 x A)) (Class.cv (alphaDummy026 x A)))).fv) 0)

/-- Bound variable `alphaDummy029` used by `nominalDfFv`. -/
@[expose]
noncomputable def alphaDummy029 (A F : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy022 A F))).fv ∪ ((Class.cv (alphaDummy023 A F))).fv) 0)

/-- Bound variable `alphaDummy030` used by `nominalDfFv`. -/
@[expose]
noncomputable def alphaDummy030 (x : Var) (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy025 x A))).fv ∪ ((Class.cv (alphaDummy026 x A))).fv) 0)

/-- Bound variable `alphaDummy031` used by `nominalDfFv`. -/
@[expose]
noncomputable def alphaDummy031 (A F : Class) : Var :=
  (freshVar (((synCcompl (Class.cv (alphaDummy022 A F)))).fv ∪
    ((synCcompl (Class.cv (alphaDummy023 A F)))).fv) 0)

/-- Bound variable `alphaDummy032` used by `nominalDfFv`. -/
@[expose]
noncomputable def alphaDummy032 (x : Var) (A : Class) : Var :=
  (freshVar (((synCcompl (Class.cv (alphaDummy025 x A)))).fv ∪
    ((synCcompl (Class.cv (alphaDummy026 x A)))).fv) 0)

/-- Bound variable `alphaDummy033` used by `nominalDfFv`. -/
@[expose]
noncomputable def alphaDummy033 (A F : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy022 A F))).fv ∪ ((Class.cv (alphaDummy022 A F))).fv) 0)

/-- Bound variable `alphaDummy034` used by `nominalDfFv`. -/
@[expose]
noncomputable def alphaDummy034 (x : Var) (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy025 x A))).fv ∪ ((Class.cv (alphaDummy025 x A))).fv) 0)

/-- Bound variable `alphaDummy035` used by `nominalDfFv`. -/
@[expose]
noncomputable def alphaDummy035 (A F : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy023 A F))).fv ∪ ((Class.cv (alphaDummy023 A F))).fv) 0)

/-- Bound variable `alphaDummy036` used by `nominalDfFv`. -/
@[expose]
noncomputable def alphaDummy036 (x : Var) (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy026 x A))).fv ∪ ((Class.cv (alphaDummy026 x A))).fv) 0)

/-- Bound variable `alphaDummy037` used by `nominalDfFv`. -/
@[expose]
noncomputable def alphaDummy037 (A F : Class) : Var :=
  (freshVar (((Class.cab (alphaDummy007 A F) (synWrex (alphaDummy008 A F)
    (Class.cv (alphaDummy000 A F)) (Wff.classEq (Class.cv (alphaDummy007 A F))
    (synCun (synCphi (Class.cv (alphaDummy008 A F))) (synCsn (synC0c))))))).fv ∪
    ((Class.cab (alphaDummy007 A F) (synWrex (alphaDummy008 A F) (Class.cv (alphaDummy000 A F))
    (Wff.classEq (Class.cv (alphaDummy007 A F)) (synCun (synCphi (Class.cv (alphaDummy008 A F)))
    (synCsn (synC0c))))))).fv) 0)

/-- Bound variable `alphaDummy038` used by `nominalDfFv`. -/
@[expose]
noncomputable def alphaDummy038 (x : Var) (A : Class) : Var :=
  (freshVar (((Class.cab (alphaDummy009 x A) (synWrex (alphaDummy010 x A) (Class.cv x)
    (Wff.classEq (Class.cv (alphaDummy009 x A)) (synCun (synCphi (Class.cv (alphaDummy010 x A)))
    (synCsn (synC0c))))))).fv ∪ ((Class.cab (alphaDummy009 x A) (synWrex (alphaDummy010 x A)
    (Class.cv x) (Wff.classEq (Class.cv (alphaDummy009 x A))
    (synCun (synCphi (Class.cv (alphaDummy010 x A))) (synCsn (synC0c))))))).fv) 0)

/-- Bound variable `alphaDummy039` used by `nominalDfFv`. -/
@[expose]
noncomputable def alphaDummy039 (A F : Class) : Var :=
  (freshVar (((synCcompl (synCphi (Class.cv (alphaDummy008 A F))))).fv ∪
    ((synCcompl (synCsn (synC0c)))).fv) 0)

/-- Bound variable `alphaDummy040` used by `nominalDfFv`. -/
@[expose]
noncomputable def alphaDummy040 (x : Var) (A : Class) : Var :=
  (freshVar (((synCcompl (synCphi (Class.cv (alphaDummy010 x A))))).fv ∪
    ((synCcompl (synCsn (synC0c)))).fv) 0)

/-- Bound variable `alphaDummy041` used by `nominalDfFv`. -/
@[expose]
noncomputable def alphaDummy041 (A F : Class) : Var :=
  (freshVar (((synCphi (Class.cv (alphaDummy008 A F)))).fv ∪
    ((synCphi (Class.cv (alphaDummy008 A F)))).fv) 0)

/-- Bound variable `alphaDummy042` used by `nominalDfFv`. -/
@[expose]
noncomputable def alphaDummy042 (x : Var) (A : Class) : Var :=
  (freshVar (((synCphi (Class.cv (alphaDummy010 x A)))).fv ∪
    ((synCphi (Class.cv (alphaDummy010 x A)))).fv) 0)

/-- Bound variable `alphaDummy043` used by `nominalDfFv`. -/
@[expose]
noncomputable def alphaDummy043 (A F : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy001 A F))).fv) 0)

/-- Bound variable `alphaDummy044` used by `nominalDfFv`. -/
@[expose]
noncomputable def alphaDummy044 (x : Var) (A F : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy002 x A F))).fv) 0)

theorem fresh_000 (A F : Class) :
    (alphaDummy003 A F) ∉ (((Class.cab (alphaDummy001 A F)
      (Wff.classEq (Class.cab (alphaDummy000 A F) (synWbr A F (Class.cv (alphaDummy000 A F))))
      (synCsn (Class.cv (alphaDummy001 A F)))))).fv) := by
  exact
    freshVar_not_mem
      (((Class.cab (alphaDummy001 A F) (Wff.classEq
            (Class.cab (alphaDummy000 A F) (synWbr A F (Class.cv (alphaDummy000 A F))))
            (synCsn (Class.cv (alphaDummy001 A F)))))).fv)
      0

theorem fresh_001 (A F : Class) :
    (alphaDummy004 A F) ∉ (((Class.cab (alphaDummy001 A F)
      (Wff.classEq (Class.cab (alphaDummy000 A F) (synWbr A F (Class.cv (alphaDummy000 A F))))
      (synCsn (Class.cv (alphaDummy001 A F)))))).fv) := by
  exact
    freshVar_not_mem
      (((Class.cab (alphaDummy001 A F) (Wff.classEq
            (Class.cab (alphaDummy000 A F) (synWbr A F (Class.cv (alphaDummy000 A F))))
            (synCsn (Class.cv (alphaDummy001 A F)))))).fv)
      1

theorem fresh_003 (x : Var) (A F : Class) :
    (alphaDummy005 x A F) ∉ (((Class.cab (alphaDummy002 x A F)
      (Wff.classEq (Class.cab x (synWbr A F (Class.cv x)))
      (synCsn (Class.cv (alphaDummy002 x A F)))))).fv) := by
  exact
    freshVar_not_mem
      (((Class.cab (alphaDummy002 x A F) (Wff.classEq (Class.cab x (synWbr A F (Class.cv x)))
            (synCsn (Class.cv (alphaDummy002 x A F)))))).fv)
      0

theorem fresh_004 (x : Var) (A F : Class) :
    (alphaDummy006 x A F) ∉ (((Class.cab (alphaDummy002 x A F)
      (Wff.classEq (Class.cab x (synWbr A F (Class.cv x)))
      (synCsn (Class.cv (alphaDummy002 x A F)))))).fv) := by
  exact
    freshVar_not_mem
      (((Class.cab (alphaDummy002 x A F) (Wff.classEq (Class.cab x (synWbr A F (Class.cv x)))
            (synCsn (Class.cv (alphaDummy002 x A F)))))).fv)
      1

theorem fresh_007 (A F : Class) :
    (alphaDummy013 A F) ∉ (((Class.cab (alphaDummy007 A F) (synWrex (alphaDummy008 A F) A
      (Wff.classEq (Class.cv (alphaDummy007 A F)) (synCphi (Class.cv (alphaDummy008 A F))))))).fv ∪
      ((Class.cab (alphaDummy007 A F) (synWrex (alphaDummy008 A F) A
      (Wff.classEq (Class.cv (alphaDummy007 A F)) (synCphi (Class.cv (alphaDummy008 A F))))))).fv)
      := by
  exact
    freshVar_not_mem
      (((Class.cab (alphaDummy007 A F) (synWrex (alphaDummy008 A F) A
              (Wff.classEq (Class.cv (alphaDummy007 A F))
                (synCphi (Class.cv (alphaDummy008 A F))))))).fv ∪ ((Class.cab (alphaDummy007 A F)
            (synWrex (alphaDummy008 A F) A (Wff.classEq (Class.cv (alphaDummy007 A F))
                (synCphi (Class.cv (alphaDummy008 A F))))))).fv)
      0

theorem fresh_009 (x : Var) (A : Class) :
    (alphaDummy014 x A) ∉ (((Class.cab (alphaDummy009 x A) (synWrex (alphaDummy010 x A) A
      (Wff.classEq (Class.cv (alphaDummy009 x A)) (synCphi (Class.cv (alphaDummy010 x A))))))).fv ∪
      ((Class.cab (alphaDummy009 x A) (synWrex (alphaDummy010 x A) A
      (Wff.classEq (Class.cv (alphaDummy009 x A)) (synCphi (Class.cv (alphaDummy010 x A))))))).fv)
      := by
  exact
    freshVar_not_mem
      (((Class.cab (alphaDummy009 x A) (synWrex (alphaDummy010 x A) A
              (Wff.classEq (Class.cv (alphaDummy009 x A))
                (synCphi (Class.cv (alphaDummy010 x A))))))).fv ∪ ((Class.cab (alphaDummy009 x A)
            (synWrex (alphaDummy010 x A) A (Wff.classEq (Class.cv (alphaDummy009 x A))
                (synCphi (Class.cv (alphaDummy010 x A))))))).fv)
      0

theorem fresh_038 (A F : Class) :
    (alphaDummy011 A F) ∉ (((synCcompl (Class.cab (alphaDummy007 A F) (synWrex (alphaDummy008 A F) A
      (Wff.classEq (Class.cv (alphaDummy007 A F)) (synCphi (Class.cv (alphaDummy008 A F)))))))).fv ∪
      ((synCcompl (Class.cab (alphaDummy007 A F) (synWrex (alphaDummy008 A F)
      (Class.cv (alphaDummy000 A F)) (Wff.classEq (Class.cv (alphaDummy007 A F))
      (synCun (synCphi (Class.cv (alphaDummy008 A F))) (synCsn (synC0c)))))))).fv) := by
  exact
    freshVar_not_mem
      (((synCcompl (Class.cab (alphaDummy007 A F) (synWrex (alphaDummy008 A F) A
                (Wff.classEq (Class.cv (alphaDummy007 A F))
                  (synCphi (Class.cv (alphaDummy008 A F)))))))).fv ∪ ((synCcompl
            (Class.cab (alphaDummy007 A F) (synWrex (alphaDummy008 A F) (Class.cv (alphaDummy000 A
                F))
                (Wff.classEq (Class.cv (alphaDummy007 A F))
                  (synCun (synCphi (Class.cv (alphaDummy008 A F))) (synCsn (synC0c)))))))).fv)
      0

theorem fresh_039 (x : Var) (A : Class) :
    (alphaDummy012 x A) ∉ (((synCcompl (Class.cab (alphaDummy009 x A) (synWrex (alphaDummy010 x A) A
      (Wff.classEq (Class.cv (alphaDummy009 x A)) (synCphi (Class.cv (alphaDummy010 x A)))))))).fv ∪
      ((synCcompl (Class.cab (alphaDummy009 x A) (synWrex (alphaDummy010 x A) (Class.cv x)
      (Wff.classEq (Class.cv (alphaDummy009 x A)) (synCun (synCphi (Class.cv (alphaDummy010 x A)))
      (synCsn (synC0c)))))))).fv) := by
  exact
    freshVar_not_mem
      (((synCcompl (Class.cab (alphaDummy009 x A) (synWrex (alphaDummy010 x A) A
                (Wff.classEq (Class.cv (alphaDummy009 x A))
                  (synCphi (Class.cv (alphaDummy010 x A)))))))).fv ∪ ((synCcompl
            (Class.cab (alphaDummy009 x A) (synWrex (alphaDummy010 x A) (Class.cv x)
                (Wff.classEq (Class.cv (alphaDummy009 x A))
                  (synCun (synCphi (Class.cv (alphaDummy010 x A))) (synCsn (synC0c)))))))).fv)
      0

theorem fresh_048 (A F : Class) :
    (alphaDummy007 A F) ∉ ((A).fv ∪ ((Class.cv (alphaDummy000 A F))).fv) := by
  exact freshVar_not_mem ((A).fv ∪ ((Class.cv (alphaDummy000 A F))).fv) 0

theorem fresh_049 (A F : Class) :
    (alphaDummy008 A F) ∉ ((A).fv ∪ ((Class.cv (alphaDummy000 A F))).fv) := by
  exact freshVar_not_mem ((A).fv ∪ ((Class.cv (alphaDummy000 A F))).fv) 1

theorem fresh_051 (x : Var) (A : Class) : (alphaDummy009 x A) ∉ ((A).fv ∪ ((Class.cv x)).fv) := by
  exact freshVar_not_mem ((A).fv ∪ ((Class.cv x)).fv) 0

theorem fresh_052 (x : Var) (A : Class) : (alphaDummy010 x A) ∉ ((A).fv ∪ ((Class.cv x)).fv) := by
  exact freshVar_not_mem ((A).fv ∪ ((Class.cv x)).fv) 1

theorem fresh_054 (A F : Class) : (alphaDummy000 A F) ∉ ((F).fv ∪ (A).fv) := by
  exact freshVar_not_mem ((F).fv ∪ (A).fv) 0

theorem fresh_055 (A F : Class) :
    (alphaDummy001 A F) ∉ (({ (alphaDummy000 A F) } : Finset Var) ∪
      ((synWbr A F (Class.cv (alphaDummy000 A F)))).fv) := by
  exact
    freshVar_not_mem
      (({ (alphaDummy000 A F) } : Finset Var) ∪ ((synWbr A F (Class.cv (alphaDummy000 A F)))).fv)
      0

theorem fresh_056 (x : Var) (A F : Class) :
    (alphaDummy002 x A F) ∉ (({ x } : Finset Var) ∪ ((synWbr A F (Class.cv x))).fv) := by
  exact freshVar_not_mem (({ x } : Finset Var) ∪ ((synWbr A F (Class.cv x))).fv) 0

theorem support_mem_0000 (A F : Class) :
    (alphaDummy008 A F) ∈ (((Class.cv (alphaDummy008 A F))).fv) := by
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0001 (x : Var) (A : Class) :
    (alphaDummy010 x A) ∈ (((Class.cv (alphaDummy010 x A))).fv) := by
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0002 (A F : Class) :
    (alphaDummy015 A F) ∈ (((Wff.classMem (Class.cv (alphaDummy015 A F)) (synCnnc))).fv ∪
      ((synCplc (Class.cv (alphaDummy015 A F)) (synC1c))).fv ∪ ((Class.cv (alphaDummy015 A F))).fv)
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

theorem support_mem_0003 (x : Var) (A : Class) :
    (alphaDummy017 x A) ∈ (((Wff.classMem (Class.cv (alphaDummy017 x A)) (synCnnc))).fv ∪
      ((synCplc (Class.cv (alphaDummy017 x A)) (synC1c))).fv ∪ ((Class.cv (alphaDummy017 x A))).fv)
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

theorem support_mem_0004 (A F : Class) :
    (alphaDummy015 A F) ∈ (((Class.cv (alphaDummy015 A F))).fv ∪ ((synC1c)).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0005 (x : Var) (A : Class) :
    (alphaDummy017 x A) ∈ (((Class.cv (alphaDummy017 x A))).fv ∪ ((synC1c)).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0006 (A F : Class) :
    (alphaDummy022 A F) ∈ (((synCnin (Class.cv (alphaDummy022 A F))
      (Class.cv (alphaDummy023 A F)))).fv ∪ ((synCnin (Class.cv (alphaDummy022 A F))
      (Class.cv (alphaDummy023 A F)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_cnin]
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0007 (x : Var) (A : Class) :
    (alphaDummy025 x A) ∈ (((synCnin (Class.cv (alphaDummy025 x A))
      (Class.cv (alphaDummy026 x A)))).fv ∪ ((synCnin (Class.cv (alphaDummy025 x A))
      (Class.cv (alphaDummy026 x A)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_cnin]
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0008 (A F : Class) :
    (alphaDummy022 A F) ∈ (((Class.cv (alphaDummy022 A F))).fv ∪
      ((Class.cv (alphaDummy023 A F))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0009 (x : Var) (A : Class) :
    (alphaDummy025 x A) ∈ (((Class.cv (alphaDummy025 x A))).fv ∪
      ((Class.cv (alphaDummy026 x A))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0010 (A F : Class) :
    (alphaDummy023 A F) ∈ (((synCnin (Class.cv (alphaDummy022 A F))
      (Class.cv (alphaDummy023 A F)))).fv ∪ ((synCnin (Class.cv (alphaDummy022 A F))
      (Class.cv (alphaDummy023 A F)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_cnin]
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0011 (x : Var) (A : Class) :
    (alphaDummy026 x A) ∈ (((synCnin (Class.cv (alphaDummy025 x A))
      (Class.cv (alphaDummy026 x A)))).fv ∪ ((synCnin (Class.cv (alphaDummy025 x A))
      (Class.cv (alphaDummy026 x A)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_cnin]
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0012 (A F : Class) :
    (alphaDummy023 A F) ∈ (((Class.cv (alphaDummy022 A F))).fv ∪
      ((Class.cv (alphaDummy023 A F))).fv) := by
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0013 (x : Var) (A : Class) :
    (alphaDummy026 x A) ∈ (((Class.cv (alphaDummy025 x A))).fv ∪
      ((Class.cv (alphaDummy026 x A))).fv) := by
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0014 (A F : Class) :
    (alphaDummy022 A F) ∈ (((synCcompl (Class.cv (alphaDummy022 A F)))).fv ∪
      ((synCcompl (Class.cv (alphaDummy023 A F)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_ccompl]
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0015 (x : Var) (A : Class) :
    (alphaDummy025 x A) ∈ (((synCcompl (Class.cv (alphaDummy025 x A)))).fv ∪
      ((synCcompl (Class.cv (alphaDummy026 x A)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_ccompl]
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0016 (A F : Class) :
    (alphaDummy022 A F) ∈ (((Class.cv (alphaDummy022 A F))).fv ∪
      ((Class.cv (alphaDummy022 A F))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0017 (x : Var) (A : Class) :
    (alphaDummy025 x A) ∈ (((Class.cv (alphaDummy025 x A))).fv ∪
      ((Class.cv (alphaDummy025 x A))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0018 (A F : Class) :
    (alphaDummy023 A F) ∈ (((synCcompl (Class.cv (alphaDummy022 A F)))).fv ∪
      ((synCcompl (Class.cv (alphaDummy023 A F)))).fv) := by
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_syn_ccompl]
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0019 (x : Var) (A : Class) :
    (alphaDummy026 x A) ∈ (((synCcompl (Class.cv (alphaDummy025 x A)))).fv ∪
      ((synCcompl (Class.cv (alphaDummy026 x A)))).fv) := by
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_syn_ccompl]
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0020 (A F : Class) :
    (alphaDummy023 A F) ∈ (((Class.cv (alphaDummy023 A F))).fv ∪
      ((Class.cv (alphaDummy023 A F))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0021 (x : Var) (A : Class) :
    (alphaDummy026 x A) ∈ (((Class.cv (alphaDummy026 x A))).fv ∪
      ((Class.cv (alphaDummy026 x A))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0022 (A F : Class) :
    (alphaDummy000 A F) ∈ ((A).fv ∪ ((Class.cv (alphaDummy000 A F))).fv) := by
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0023 (A F : Class) :
    (alphaDummy000 A F) ∈ (((synCcompl (Class.cab (alphaDummy007 A F) (synWrex (alphaDummy008 A F) A
      (Wff.classEq (Class.cv (alphaDummy007 A F)) (synCphi (Class.cv (alphaDummy008 A F)))))))).fv ∪
      ((synCcompl (Class.cab (alphaDummy007 A F) (synWrex (alphaDummy008 A F)
      (Class.cv (alphaDummy000 A F)) (Wff.classEq (Class.cv (alphaDummy007 A F))
      (synCun (synCphi (Class.cv (alphaDummy008 A F))) (synCsn (synC0c)))))))).fv) := by
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_syn_ccompl]
  rw [fv_class_cab]
  with_reducible rw [Finset.mem_erase]
  constructor
  · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0022 A F) 0))
  · rw [fv_syn_wrex]
    with_reducible rw [Finset.mem_union]
    left
    with_reducible rw [Finset.mem_erase]
    constructor
    · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0022 A F) 1))
    · rw [fv_class_cv]
      exact Finset.mem_singleton_self _

theorem support_mem_0024 (x : Var) (A : Class) : x ∈ ((A).fv ∪ ((Class.cv x)).fv) := by
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0025 (x : Var) (A : Class) :
    x ∈ (((synCcompl (Class.cab (alphaDummy009 x A) (synWrex (alphaDummy010 x A) A
      (Wff.classEq (Class.cv (alphaDummy009 x A)) (synCphi (Class.cv (alphaDummy010 x A)))))))).fv ∪
      ((synCcompl (Class.cab (alphaDummy009 x A) (synWrex (alphaDummy010 x A) (Class.cv x)
      (Wff.classEq (Class.cv (alphaDummy009 x A)) (synCun (synCphi (Class.cv (alphaDummy010 x A)))
      (synCsn (synC0c)))))))).fv) := by
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_syn_ccompl]
  rw [fv_class_cab]
  with_reducible rw [Finset.mem_erase]
  constructor
  · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0024 x A) 0))
  · rw [fv_syn_wrex]
    with_reducible rw [Finset.mem_union]
    left
    with_reducible rw [Finset.mem_erase]
    constructor
    · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0024 x A) 1))
    · rw [fv_class_cv]
      exact Finset.mem_singleton_self _

theorem support_mem_0026 (A F : Class) :
    (alphaDummy000 A F) ∈ (((Class.cab (alphaDummy007 A F) (synWrex (alphaDummy008 A F)
      (Class.cv (alphaDummy000 A F)) (Wff.classEq (Class.cv (alphaDummy007 A F))
      (synCun (synCphi (Class.cv (alphaDummy008 A F))) (synCsn (synC0c))))))).fv ∪
      ((Class.cab (alphaDummy007 A F) (synWrex (alphaDummy008 A F) (Class.cv (alphaDummy000 A F))
      (Wff.classEq (Class.cv (alphaDummy007 A F)) (synCun (synCphi (Class.cv (alphaDummy008 A F)))
      (synCsn (synC0c))))))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cab]
  with_reducible rw [Finset.mem_erase]
  constructor
  · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0022 A F) 0))
  · rw [fv_syn_wrex]
    with_reducible rw [Finset.mem_union]
    left
    with_reducible rw [Finset.mem_erase]
    constructor
    · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0022 A F) 1))
    · rw [fv_class_cv]
      exact Finset.mem_singleton_self _

theorem support_mem_0027 (x : Var) (A : Class) :
    x ∈ (((Class.cab (alphaDummy009 x A) (synWrex (alphaDummy010 x A) (Class.cv x)
      (Wff.classEq (Class.cv (alphaDummy009 x A)) (synCun (synCphi (Class.cv (alphaDummy010 x A)))
      (synCsn (synC0c))))))).fv ∪ ((Class.cab (alphaDummy009 x A) (synWrex (alphaDummy010 x A)
      (Class.cv x) (Wff.classEq (Class.cv (alphaDummy009 x A))
      (synCun (synCphi (Class.cv (alphaDummy010 x A))) (synCsn (synC0c))))))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cab]
  with_reducible rw [Finset.mem_erase]
  constructor
  · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0024 x A) 0))
  · rw [fv_syn_wrex]
    with_reducible rw [Finset.mem_union]
    left
    with_reducible rw [Finset.mem_erase]
    constructor
    · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0024 x A) 1))
    · rw [fv_class_cv]
      exact Finset.mem_singleton_self _

theorem support_mem_0028 (A F : Class) :
    (alphaDummy008 A F) ∈ (((synCcompl (synCphi (Class.cv (alphaDummy008 A F))))).fv ∪
      ((synCcompl (synCsn (synC0c)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_ccompl]
  rw [fv_syn_cphi]
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0029 (x : Var) (A : Class) :
    (alphaDummy010 x A) ∈ (((synCcompl (synCphi (Class.cv (alphaDummy010 x A))))).fv ∪
      ((synCcompl (synCsn (synC0c)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_ccompl]
  rw [fv_syn_cphi]
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0030 (A F : Class) :
    (alphaDummy008 A F) ∈ (((synCphi (Class.cv (alphaDummy008 A F)))).fv ∪
      ((synCphi (Class.cv (alphaDummy008 A F)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_cphi]
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0031 (x : Var) (A : Class) :
    (alphaDummy010 x A) ∈ (((synCphi (Class.cv (alphaDummy010 x A)))).fv ∪
      ((synCphi (Class.cv (alphaDummy010 x A)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_cphi]
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0032 (A F : Class) :
    (alphaDummy001 A F) ∈ (((Class.cv (alphaDummy001 A F))).fv) := by
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0033 (x : Var) (A F : Class) :
    (alphaDummy002 x A F) ∈ (((Class.cv (alphaDummy002 x A F))).fv) := by
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem focused_notmem_0000 (A F : Class) : (alphaDummy000 A F) ∉ A.fv := by
  change freshVar ((F).fv ∪ (A).fv) 0 ∉ A.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0
      (fun u hu => Finset.mem_union_right _ (hu))

theorem focused_notmem_0001 (A F : Class) : (alphaDummy001 A F) ∉ A.fv := by
  change
    freshVar
        (({ (alphaDummy000 A F) } : Finset Var) ∪ ((synWbr A F (Class.cv (alphaDummy000 A F)))).fv)
        0 ∉
      A.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0
      (fun u hu => Finset.mem_union_right _
          (((fv_syn_wbr A F (Class.cv (alphaDummy000 A F))).symm ▸
            (Finset.mem_union_left _ (Finset.mem_union_left _ (hu))))))

theorem focused_notmem_0002 (A F : Class) : (alphaDummy003 A F) ∉ A.fv := by
  change
    freshVar
        (((Class.cab (alphaDummy001 A F) (Wff.classEq
              (Class.cab (alphaDummy000 A F) (synWbr A F (Class.cv (alphaDummy000 A F))))
              (synCsn (Class.cv (alphaDummy001 A F)))))).fv)
        0 ∉
      A.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0
      (fun u hu => ((fv_class_cab (alphaDummy001 A F) (Wff.classEq
                (Class.cab (alphaDummy000 A F) (synWbr A F (Class.cv (alphaDummy000 A F))))
                (synCsn (Class.cv (alphaDummy001 A F))))).symm ▸ (Finset.mem_erase.mpr
            ⟨(fun h_eq => ((focused_notmem_0001 A F)) (h_eq ▸ hu)), (((fv_wff_classEq
                    (Class.cab (alphaDummy000 A F) (synWbr A F (Class.cv (alphaDummy000 A F))))
                    (synCsn (Class.cv (alphaDummy001 A F)))).symm ▸ (Finset.mem_union_left _
                  (((fv_class_cab (alphaDummy000 A F)
                        (synWbr A F (Class.cv (alphaDummy000 A F)))).symm ▸ (Finset.mem_erase.mpr
                      ⟨(fun h_eq => ((focused_notmem_0000 A F)) (h_eq ▸ hu)),
                        (((fv_syn_wbr A F (Class.cv (alphaDummy000 A F))).symm ▸
                          (Finset.mem_union_left _
                            (Finset.mem_union_left _ (hu)))))⟩))))))⟩)))

theorem wpp_notmem_0000 (A F : Class) : (alphaDummy003 A F) ∉ (A).fv := by
  exact (focused_notmem_0002 A F)

theorem focused_notmem_0003 (x : Var) (A F : Class) : (alphaDummy002 x A F) ∉ A.fv := by
  change freshVar (({ x } : Finset Var) ∪ ((synWbr A F (Class.cv x))).fv) 0 ∉ A.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0
      (fun u hu => Finset.mem_union_right _ (((fv_syn_wbr A F (Class.cv x)).symm ▸
            (Finset.mem_union_left _ (Finset.mem_union_left _ (hu))))))

theorem focused_notmem_0004 (x : Var) (A F : Class) (dv_A_x : x ∉ A.fv) :
    (alphaDummy005 x A F) ∉ A.fv := by
  change
    freshVar
        (((Class.cab (alphaDummy002 x A F) (Wff.classEq (Class.cab x (synWbr A F (Class.cv x)))
              (synCsn (Class.cv (alphaDummy002 x A F)))))).fv)
        0 ∉
      A.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0
      (fun u hu => ((fv_class_cab (alphaDummy002 x A F)
              (Wff.classEq (Class.cab x (synWbr A F (Class.cv x)))
                (synCsn (Class.cv (alphaDummy002 x A F))))).symm ▸ (Finset.mem_erase.mpr
            ⟨(fun h_eq => ((focused_notmem_0003 x A F)) (h_eq ▸ hu)),
              (((fv_wff_classEq (Class.cab x (synWbr A F (Class.cv x)))
                    (synCsn (Class.cv (alphaDummy002 x A F)))).symm ▸ (Finset.mem_union_left _
                  (((fv_class_cab x (synWbr A F (Class.cv x))).symm ▸ (Finset.mem_erase.mpr
                      ⟨(fun h_eq => (dv_A_x) (h_eq ▸ hu)),
                        (((fv_syn_wbr A F (Class.cv x)).symm ▸ (Finset.mem_union_left _
                            (Finset.mem_union_left _ (hu)))))⟩))))))⟩)))

theorem wpp_notmem_0001 (x : Var) (A F : Class) (dv_A_x : x ∉ A.fv) :
    (alphaDummy005 x A F) ∉ (A).fv := by
  exact (focused_notmem_0004 x A F dv_A_x)

theorem focused_notmem_0005 (A F : Class) : (alphaDummy004 A F) ∉ A.fv := by
  change
    freshVar
        (((Class.cab (alphaDummy001 A F) (Wff.classEq
              (Class.cab (alphaDummy000 A F) (synWbr A F (Class.cv (alphaDummy000 A F))))
              (synCsn (Class.cv (alphaDummy001 A F)))))).fv)
        1 ∉
      A.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 1
      (fun u hu => ((fv_class_cab (alphaDummy001 A F) (Wff.classEq
                (Class.cab (alphaDummy000 A F) (synWbr A F (Class.cv (alphaDummy000 A F))))
                (synCsn (Class.cv (alphaDummy001 A F))))).symm ▸ (Finset.mem_erase.mpr
            ⟨(fun h_eq => ((focused_notmem_0001 A F)) (h_eq ▸ hu)), (((fv_wff_classEq
                    (Class.cab (alphaDummy000 A F) (synWbr A F (Class.cv (alphaDummy000 A F))))
                    (synCsn (Class.cv (alphaDummy001 A F)))).symm ▸ (Finset.mem_union_left _
                  (((fv_class_cab (alphaDummy000 A F)
                        (synWbr A F (Class.cv (alphaDummy000 A F)))).symm ▸ (Finset.mem_erase.mpr
                      ⟨(fun h_eq => ((focused_notmem_0000 A F)) (h_eq ▸ hu)),
                        (((fv_syn_wbr A F (Class.cv (alphaDummy000 A F))).symm ▸
                          (Finset.mem_union_left _
                            (Finset.mem_union_left _ (hu)))))⟩))))))⟩)))

theorem wpp_notmem_0002 (A F : Class) : (alphaDummy004 A F) ∉ (A).fv := by
  exact (focused_notmem_0005 A F)

theorem focused_notmem_0006 (x : Var) (A F : Class) (dv_A_x : x ∉ A.fv) :
    (alphaDummy006 x A F) ∉ A.fv := by
  change
    freshVar
        (((Class.cab (alphaDummy002 x A F) (Wff.classEq (Class.cab x (synWbr A F (Class.cv x)))
              (synCsn (Class.cv (alphaDummy002 x A F)))))).fv)
        1 ∉
      A.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 1
      (fun u hu => ((fv_class_cab (alphaDummy002 x A F)
              (Wff.classEq (Class.cab x (synWbr A F (Class.cv x)))
                (synCsn (Class.cv (alphaDummy002 x A F))))).symm ▸ (Finset.mem_erase.mpr
            ⟨(fun h_eq => ((focused_notmem_0003 x A F)) (h_eq ▸ hu)),
              (((fv_wff_classEq (Class.cab x (synWbr A F (Class.cv x)))
                    (synCsn (Class.cv (alphaDummy002 x A F)))).symm ▸ (Finset.mem_union_left _
                  (((fv_class_cab x (synWbr A F (Class.cv x))).symm ▸ (Finset.mem_erase.mpr
                      ⟨(fun h_eq => (dv_A_x) (h_eq ▸ hu)),
                        (((fv_syn_wbr A F (Class.cv x)).symm ▸ (Finset.mem_union_left _
                            (Finset.mem_union_left _ (hu)))))⟩))))))⟩)))

theorem wpp_notmem_0003 (x : Var) (A F : Class) (dv_A_x : x ∉ A.fv) :
    (alphaDummy006 x A F) ∉ (A).fv := by
  exact (focused_notmem_0006 x A F dv_A_x)

theorem wpp_notmem_0004 (A F : Class) : (alphaDummy001 A F) ∉ (A).fv := by
  exact (focused_notmem_0001 A F)

theorem wpp_notmem_0005 (x : Var) (A F : Class) : (alphaDummy002 x A F) ∉ (A).fv := by
  exact (focused_notmem_0003 x A F)

theorem wpp_notmem_0006 (A F : Class) : (alphaDummy000 A F) ∉ (A).fv := by
  exact (focused_notmem_0000 A F)

theorem wpp_notmem_0007 (x : Var) (A : Class) (dv_A_x : x ∉ A.fv) : x ∉ (A).fv := by
  exact dv_A_x

theorem focused_notmem_0007 (A F : Class) : (alphaDummy008 A F) ∉ A.fv := by
  change freshVar ((A).fv ∪ ((Class.cv (alphaDummy000 A F))).fv) 1 ∉ A.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 1
      (fun u hu => Finset.mem_union_left _ (hu))

theorem focused_notmem_0008 (A F : Class) : (alphaDummy007 A F) ∉ A.fv := by
  change freshVar ((A).fv ∪ ((Class.cv (alphaDummy000 A F))).fv) 0 ∉ A.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0
      (fun u hu => Finset.mem_union_left _ (hu))

theorem focused_notmem_0009 (A F : Class) : (alphaDummy011 A F) ∉ A.fv := by
  change
    freshVar
        (((synCcompl (Class.cab (alphaDummy007 A F) (synWrex (alphaDummy008 A F) A
                  (Wff.classEq (Class.cv (alphaDummy007 A F))
                    (synCphi (Class.cv (alphaDummy008 A F)))))))).fv ∪ ((synCcompl
              (Class.cab (alphaDummy007 A F) (synWrex (alphaDummy008 A F) (Class.cv (alphaDummy000 A
                  F))
                  (Wff.classEq (Class.cv (alphaDummy007 A F))
                    (synCun (synCphi (Class.cv (alphaDummy008 A F)))
                      (synCsn (synC0c)))))))).fv)
        0 ∉
      A.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0
      (fun u hu => Finset.mem_union_left _ (((fv_syn_ccompl (Class.cab (alphaDummy007 A F)
                  (synWrex (alphaDummy008 A F) A (Wff.classEq (Class.cv (alphaDummy007 A F))
                      (synCphi (Class.cv (alphaDummy008 A F))))))).symm ▸
            (((fv_class_cab (alphaDummy007 A F) (synWrex (alphaDummy008 A F) A
                    (Wff.classEq (Class.cv (alphaDummy007 A F))
                      (synCphi (Class.cv (alphaDummy008 A F)))))).symm ▸ (Finset.mem_erase.mpr
                ⟨(fun h_eq => ((focused_notmem_0008 A F)) (h_eq ▸ hu)),
                  (((fv_syn_wrex (alphaDummy008 A F) A (Wff.classEq (Class.cv (alphaDummy007 A F))
                          (synCphi (Class.cv (alphaDummy008 A F))))).symm ▸
                    (Finset.mem_union_left _ (Finset.mem_erase.mpr
                        ⟨(fun h_eq => ((focused_notmem_0007 A F)) (h_eq ▸ hu)), (hu)⟩))))⟩))))))

theorem wpp_notmem_0008 (A F : Class) : (alphaDummy011 A F) ∉ (A).fv := by
  exact (focused_notmem_0009 A F)

theorem focused_notmem_0010 (x : Var) (A : Class) : (alphaDummy010 x A) ∉ A.fv := by
  change freshVar ((A).fv ∪ ((Class.cv x)).fv) 1 ∉ A.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 1
      (fun u hu => Finset.mem_union_left _ (hu))

theorem focused_notmem_0011 (x : Var) (A : Class) : (alphaDummy009 x A) ∉ A.fv := by
  change freshVar ((A).fv ∪ ((Class.cv x)).fv) 0 ∉ A.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0
      (fun u hu => Finset.mem_union_left _ (hu))

theorem focused_notmem_0012 (x : Var) (A : Class) : (alphaDummy012 x A) ∉ A.fv := by
  change
    freshVar
        (((synCcompl (Class.cab (alphaDummy009 x A) (synWrex (alphaDummy010 x A) A
                  (Wff.classEq (Class.cv (alphaDummy009 x A))
                    (synCphi (Class.cv (alphaDummy010 x A)))))))).fv ∪ ((synCcompl
              (Class.cab (alphaDummy009 x A) (synWrex (alphaDummy010 x A) (Class.cv x)
                  (Wff.classEq (Class.cv (alphaDummy009 x A))
                    (synCun (synCphi (Class.cv (alphaDummy010 x A)))
                      (synCsn (synC0c)))))))).fv)
        0 ∉
      A.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0
      (fun u hu => Finset.mem_union_left _ (((fv_syn_ccompl (Class.cab (alphaDummy009 x A)
                  (synWrex (alphaDummy010 x A) A (Wff.classEq (Class.cv (alphaDummy009 x A))
                      (synCphi (Class.cv (alphaDummy010 x A))))))).symm ▸
            (((fv_class_cab (alphaDummy009 x A) (synWrex (alphaDummy010 x A) A
                    (Wff.classEq (Class.cv (alphaDummy009 x A))
                      (synCphi (Class.cv (alphaDummy010 x A)))))).symm ▸ (Finset.mem_erase.mpr
                ⟨(fun h_eq => ((focused_notmem_0011 x A)) (h_eq ▸ hu)),
                  (((fv_syn_wrex (alphaDummy010 x A) A (Wff.classEq (Class.cv (alphaDummy009 x A))
                          (synCphi (Class.cv (alphaDummy010 x A))))).symm ▸
                    (Finset.mem_union_left _ (Finset.mem_erase.mpr
                        ⟨(fun h_eq => ((focused_notmem_0010 x A)) (h_eq ▸ hu)), (hu)⟩))))⟩))))))

theorem wpp_notmem_0009 (x : Var) (A : Class) : (alphaDummy012 x A) ∉ (A).fv := by
  exact (focused_notmem_0012 x A)

theorem focused_notmem_0013 (A F : Class) : (alphaDummy013 A F) ∉ A.fv := by
  change
    freshVar
        (((Class.cab (alphaDummy007 A F) (synWrex (alphaDummy008 A F) A
                (Wff.classEq (Class.cv (alphaDummy007 A F))
                  (synCphi (Class.cv (alphaDummy008 A F))))))).fv ∪ ((Class.cab (alphaDummy007 A F)
              (synWrex (alphaDummy008 A F) A (Wff.classEq (Class.cv (alphaDummy007 A F))
                  (synCphi (Class.cv (alphaDummy008 A F))))))).fv)
        0 ∉
      A.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0
      (fun u hu => Finset.mem_union_left _ (((fv_class_cab (alphaDummy007 A F)
                (synWrex (alphaDummy008 A F) A (Wff.classEq (Class.cv (alphaDummy007 A F))
                    (synCphi (Class.cv (alphaDummy008 A F)))))).symm ▸ (Finset.mem_erase.mpr
              ⟨(fun h_eq => ((focused_notmem_0008 A F)) (h_eq ▸ hu)),
                (((fv_syn_wrex (alphaDummy008 A F) A (Wff.classEq (Class.cv (alphaDummy007 A F))
                        (synCphi (Class.cv (alphaDummy008 A F))))).symm ▸
                  (Finset.mem_union_left _ (Finset.mem_erase.mpr
                      ⟨(fun h_eq => ((focused_notmem_0007 A F)) (h_eq ▸ hu)), (hu)⟩))))⟩))))

theorem wpp_notmem_0010 (A F : Class) : (alphaDummy013 A F) ∉ (A).fv := by
  exact (focused_notmem_0013 A F)

theorem focused_notmem_0014 (x : Var) (A : Class) : (alphaDummy014 x A) ∉ A.fv := by
  change
    freshVar
        (((Class.cab (alphaDummy009 x A) (synWrex (alphaDummy010 x A) A
                (Wff.classEq (Class.cv (alphaDummy009 x A))
                  (synCphi (Class.cv (alphaDummy010 x A))))))).fv ∪ ((Class.cab (alphaDummy009 x A)
              (synWrex (alphaDummy010 x A) A (Wff.classEq (Class.cv (alphaDummy009 x A))
                  (synCphi (Class.cv (alphaDummy010 x A))))))).fv)
        0 ∉
      A.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0
      (fun u hu => Finset.mem_union_left _ (((fv_class_cab (alphaDummy009 x A)
                (synWrex (alphaDummy010 x A) A (Wff.classEq (Class.cv (alphaDummy009 x A))
                    (synCphi (Class.cv (alphaDummy010 x A)))))).symm ▸ (Finset.mem_erase.mpr
              ⟨(fun h_eq => ((focused_notmem_0011 x A)) (h_eq ▸ hu)),
                (((fv_syn_wrex (alphaDummy010 x A) A (Wff.classEq (Class.cv (alphaDummy009 x A))
                        (synCphi (Class.cv (alphaDummy010 x A))))).symm ▸
                  (Finset.mem_union_left _ (Finset.mem_erase.mpr
                      ⟨(fun h_eq => ((focused_notmem_0010 x A)) (h_eq ▸ hu)), (hu)⟩))))⟩))))

theorem wpp_notmem_0011 (x : Var) (A : Class) : (alphaDummy014 x A) ∉ (A).fv := by
  exact (focused_notmem_0014 x A)

theorem wpp_notmem_0012 (A F : Class) : (alphaDummy007 A F) ∉ (A).fv := by
  exact (focused_notmem_0008 A F)

theorem wpp_notmem_0013 (x : Var) (A : Class) : (alphaDummy009 x A) ∉ (A).fv := by
  exact (focused_notmem_0011 x A)

theorem wpp_notmem_0014 (A F : Class) : (alphaDummy008 A F) ∉ (A).fv := by
  exact (focused_notmem_0007 A F)

theorem wpp_notmem_0015 (x : Var) (A : Class) : (alphaDummy010 x A) ∉ (A).fv := by
  exact (focused_notmem_0010 x A)

/-- Reflexivity certificate `wpp_refl_0000` used by `nominalDfFv`. -/
@[expose]
noncomputable def wppRefl0000 (x : Var) (A F : Class) (dv_A_x : x ∉ A.fv) :
    TReflOn [((alphaDummy008 A F), (alphaDummy010 x A)), ((alphaDummy007 A F), (alphaDummy009 x A)),
      ((alphaDummy013 A F), (alphaDummy014 x A)), ((alphaDummy011 A F), (alphaDummy012 x A)),
      ((alphaDummy000 A F), x), ((alphaDummy001 A F), (alphaDummy002 x A F)), ((alphaDummy004 A F),
      (alphaDummy006 x A F)), ((alphaDummy003 A F), (alphaDummy005 x A F))] (A).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0014 A F)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0015 x A)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0012 A F)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0013 x A)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0010 A F)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0011 x A)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0008 A F)) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0009 x A)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0006 A F)) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0007 x A dv_A_x)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => ((wpp_notmem_0004 A F)) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0005 x A F)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => ((wpp_notmem_0002 A F)) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0003 x A F dv_A_x)) (h_eq ▸ hu))
                  (TAlphaVar.there (fun h_eq => ((wpp_notmem_0000 A F)) (h_eq ▸ hu))
                    (fun h_eq => ((wpp_notmem_0001 x A F dv_A_x)) (h_eq ▸ hu))
                    (TAlphaVar.free (by simp) (by simp))))))))))

theorem wpp_notmem_0016 (A F : Class) : (alphaDummy003 A F) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0017 (x : Var) (A F : Class) : (alphaDummy005 x A F) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0018 (A F : Class) : (alphaDummy004 A F) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0019 (x : Var) (A F : Class) : (alphaDummy006 x A F) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0020 (A F : Class) : (alphaDummy001 A F) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0021 (x : Var) (A F : Class) : (alphaDummy002 x A F) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0022 (A F : Class) : (alphaDummy000 A F) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0023 (x : Var) : x ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0024 (A F : Class) : (alphaDummy011 A F) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0025 (x : Var) (A : Class) : (alphaDummy012 x A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0026 (A F : Class) : (alphaDummy013 A F) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0027 (x : Var) (A : Class) : (alphaDummy014 x A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0028 (A F : Class) : (alphaDummy007 A F) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0029 (x : Var) (A : Class) : (alphaDummy009 x A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0030 (A F : Class) : (alphaDummy008 A F) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0031 (x : Var) (A : Class) : (alphaDummy010 x A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0032 (A F : Class) : (alphaDummy016 A F) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0033 (x : Var) (A : Class) : (alphaDummy018 x A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0034 (A F : Class) : (alphaDummy015 A F) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0035 (x : Var) (A : Class) : (alphaDummy017 x A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0036 (A F : Class) : (alphaDummy019 A F) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0037 (x : Var) (A : Class) : (alphaDummy020 x A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0038 (A F : Class) : (alphaDummy021 A F) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0039 (x : Var) (A : Class) : (alphaDummy024 x A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0040 (A F : Class) : (alphaDummy022 A F) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0041 (x : Var) (A : Class) : (alphaDummy025 x A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0042 (A F : Class) : (alphaDummy023 A F) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0043 (x : Var) (A : Class) : (alphaDummy026 x A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0001` used by `nominalDfFv`. -/
@[expose]
noncomputable def wppRefl0001 (x : Var) (A F : Class) :
    TReflOn [((alphaDummy023 A F), (alphaDummy026 x A)), ((alphaDummy022 A F), (alphaDummy025 x A)),
      ((alphaDummy021 A F), (alphaDummy024 x A)), ((alphaDummy019 A F), (alphaDummy020 x A)),
      ((alphaDummy015 A F), (alphaDummy017 x A)), ((alphaDummy016 A F), (alphaDummy018 x A)),
      ((alphaDummy008 A F), (alphaDummy010 x A)), ((alphaDummy007 A F), (alphaDummy009 x A)),
      ((alphaDummy013 A F), (alphaDummy014 x A)), ((alphaDummy011 A F), (alphaDummy012 x A)),
      ((alphaDummy000 A F), x), ((alphaDummy001 A F), (alphaDummy002 x A F)), ((alphaDummy004 A F),
      (alphaDummy006 x A F)), ((alphaDummy003 A F), (alphaDummy005 x A F))] ((synC1c)).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0042 A F)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0043 x A)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0040 A F)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0041 x A)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0038 A F)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0039 x A)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0036 A F)) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0037 x A)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0034 A F)) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0035 x A)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => ((wpp_notmem_0032 A F)) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0033 x A)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => ((wpp_notmem_0030 A F)) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0031 x A)) (h_eq ▸ hu))
                  (TAlphaVar.there (fun h_eq => ((wpp_notmem_0028 A F)) (h_eq ▸ hu))
                    (fun h_eq => ((wpp_notmem_0029 x A)) (h_eq ▸ hu))
                    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0026 A F)) (h_eq ▸ hu))
                      (fun h_eq => ((wpp_notmem_0027 x A)) (h_eq ▸ hu))
                      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0024 A F)) (h_eq ▸ hu))
                        (fun h_eq => ((wpp_notmem_0025 x A)) (h_eq ▸ hu))
                        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0022 A F)) (h_eq ▸ hu))
                          (fun h_eq => ((wpp_notmem_0023 x)) (h_eq ▸ hu))
                          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0020 A F)) (h_eq ▸ hu))
                            (fun h_eq => ((wpp_notmem_0021 x A F)) (h_eq ▸ hu))
                            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0018 A F)) (h_eq ▸ hu))
                              (fun h_eq => ((wpp_notmem_0019 x A F)) (h_eq ▸ hu)) (TAlphaVar.there
                                (fun h_eq => ((wpp_notmem_0016 A F)) (h_eq ▸ hu))
                                (fun h_eq => ((wpp_notmem_0017 x A F)) (h_eq ▸ hu))
                                (TAlphaVar.free (by simp) (by simp))))))))))))))))

theorem wpp_notmem_0044 (A F : Class) : (alphaDummy003 A F) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0045 (x : Var) (A F : Class) : (alphaDummy005 x A F) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0046 (A F : Class) : (alphaDummy004 A F) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0047 (x : Var) (A F : Class) : (alphaDummy006 x A F) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0048 (A F : Class) : (alphaDummy001 A F) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0049 (x : Var) (A F : Class) : (alphaDummy002 x A F) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0050 (A F : Class) : (alphaDummy000 A F) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0051 (x : Var) : x ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0052 (A F : Class) : (alphaDummy011 A F) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0053 (x : Var) (A : Class) : (alphaDummy012 x A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0054 (A F : Class) : (alphaDummy013 A F) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0055 (x : Var) (A : Class) : (alphaDummy014 x A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0056 (A F : Class) : (alphaDummy007 A F) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0057 (x : Var) (A : Class) : (alphaDummy009 x A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0058 (A F : Class) : (alphaDummy008 A F) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0059 (x : Var) (A : Class) : (alphaDummy010 x A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0060 (A F : Class) : (alphaDummy016 A F) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0061 (x : Var) (A : Class) : (alphaDummy018 x A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0062 (A F : Class) : (alphaDummy015 A F) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0063 (x : Var) (A : Class) : (alphaDummy017 x A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0064 (A F : Class) : (alphaDummy019 A F) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0065 (x : Var) (A : Class) : (alphaDummy020 x A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0066 (A F : Class) : (alphaDummy021 A F) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0067 (x : Var) (A : Class) : (alphaDummy024 x A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0068 (A F : Class) : (alphaDummy022 A F) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0069 (x : Var) (A : Class) : (alphaDummy025 x A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0070 (A F : Class) : (alphaDummy023 A F) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0071 (x : Var) (A : Class) : (alphaDummy026 x A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0002` used by `nominalDfFv`. -/
@[expose]
noncomputable def wppRefl0002 (x : Var) (A F : Class) :
    TReflOn [((alphaDummy023 A F), (alphaDummy026 x A)), ((alphaDummy022 A F), (alphaDummy025 x A)),
      ((alphaDummy021 A F), (alphaDummy024 x A)), ((alphaDummy019 A F), (alphaDummy020 x A)),
      ((alphaDummy015 A F), (alphaDummy017 x A)), ((alphaDummy016 A F), (alphaDummy018 x A)),
      ((alphaDummy008 A F), (alphaDummy010 x A)), ((alphaDummy007 A F), (alphaDummy009 x A)),
      ((alphaDummy013 A F), (alphaDummy014 x A)), ((alphaDummy011 A F), (alphaDummy012 x A)),
      ((alphaDummy000 A F), x), ((alphaDummy001 A F), (alphaDummy002 x A F)), ((alphaDummy004 A F),
      (alphaDummy006 x A F)), ((alphaDummy003 A F), (alphaDummy005 x A F))] ((synC0)).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0070 A F)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0071 x A)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0068 A F)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0069 x A)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0066 A F)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0067 x A)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0064 A F)) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0065 x A)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0062 A F)) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0063 x A)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => ((wpp_notmem_0060 A F)) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0061 x A)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => ((wpp_notmem_0058 A F)) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0059 x A)) (h_eq ▸ hu))
                  (TAlphaVar.there (fun h_eq => ((wpp_notmem_0056 A F)) (h_eq ▸ hu))
                    (fun h_eq => ((wpp_notmem_0057 x A)) (h_eq ▸ hu))
                    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0054 A F)) (h_eq ▸ hu))
                      (fun h_eq => ((wpp_notmem_0055 x A)) (h_eq ▸ hu))
                      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0052 A F)) (h_eq ▸ hu))
                        (fun h_eq => ((wpp_notmem_0053 x A)) (h_eq ▸ hu))
                        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0050 A F)) (h_eq ▸ hu))
                          (fun h_eq => ((wpp_notmem_0051 x)) (h_eq ▸ hu))
                          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0048 A F)) (h_eq ▸ hu))
                            (fun h_eq => ((wpp_notmem_0049 x A F)) (h_eq ▸ hu))
                            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0046 A F)) (h_eq ▸ hu))
                              (fun h_eq => ((wpp_notmem_0047 x A F)) (h_eq ▸ hu)) (TAlphaVar.there
                                (fun h_eq => ((wpp_notmem_0044 A F)) (h_eq ▸ hu))
                                (fun h_eq => ((wpp_notmem_0045 x A F)) (h_eq ▸ hu))
                                (TAlphaVar.free (by simp) (by simp))))))))))))))))

/-- Alpha certificate `splitAlpha0000` used by `nominalDfFv`. -/
@[expose]
noncomputable def splitAlpha0000 (x : Var) (A F : Class) :
    TAlphaWff [((alphaDummy023 A F), (alphaDummy026 x A)), ((alphaDummy022 A F),
      (alphaDummy025 x A)), ((alphaDummy021 A F), (alphaDummy024 x A)), ((alphaDummy019 A F),
      (alphaDummy020 x A)), ((alphaDummy015 A F), (alphaDummy017 x A)), ((alphaDummy016 A F),
      (alphaDummy018 x A)), ((alphaDummy008 A F), (alphaDummy010 x A)), ((alphaDummy007 A F),
      (alphaDummy009 x A)), ((alphaDummy013 A F), (alphaDummy014 x A)), ((alphaDummy011 A F),
      (alphaDummy012 x A)), ((alphaDummy000 A F), x), ((alphaDummy001 A F), (alphaDummy002 x A F)),
      ((alphaDummy004 A F), (alphaDummy006 x A F)), ((alphaDummy003 A F), (alphaDummy005 x A F))]
      (Wff.imp (Wff.classEq (synCin (Class.cv (alphaDummy022 A F)) (Class.cv (alphaDummy023 A F)))
      (synC0)) (Wff.neg (Wff.classEq (Class.cv (alphaDummy021 A F))
      (synCun (Class.cv (alphaDummy022 A F)) (Class.cv (alphaDummy023 A F))))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (alphaDummy025 x A)) (Class.cv (alphaDummy026 x A)))
      (synC0)) (Wff.neg (Wff.classEq (Class.cv (alphaDummy024 x A))
      (synCun (Class.cv (alphaDummy025 x A)) (Class.cv (alphaDummy026 x A)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0008 A F) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0009 x A) 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0006 A F) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0007 x A) 0)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (alphaDummy015 A F))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (alphaDummy017 x A))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0012 A F) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 x A) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0010 A F) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0011 x A) 0)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.neg <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy015 A F))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy017 x A))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy015 A F))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy017 x A))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0016 A F) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0017 x A) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0014 A F) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0015 x A) 0)) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy015 A F))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy017 x A))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0020 A F) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0021 x A) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0018 A F) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0019 x A) 0)) <| TAlphaVar.here _ _ _

theorem wpp_notmem_0072 (A F : Class) : (alphaDummy003 A F) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0073 (x : Var) (A F : Class) : (alphaDummy005 x A F) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0074 (A F : Class) : (alphaDummy004 A F) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0075 (x : Var) (A F : Class) : (alphaDummy006 x A F) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0076 (A F : Class) : (alphaDummy001 A F) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0077 (x : Var) (A F : Class) : (alphaDummy002 x A F) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0078 (A F : Class) : (alphaDummy000 A F) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0079 (x : Var) : x ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0080 (A F : Class) : (alphaDummy011 A F) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0081 (x : Var) (A : Class) : (alphaDummy012 x A) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0082 (A F : Class) : (alphaDummy013 A F) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0083 (x : Var) (A : Class) : (alphaDummy014 x A) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0084 (A F : Class) : (alphaDummy007 A F) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0085 (x : Var) (A : Class) : (alphaDummy009 x A) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0086 (A F : Class) : (alphaDummy008 A F) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0087 (x : Var) (A : Class) : (alphaDummy010 x A) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0088 (A F : Class) : (alphaDummy016 A F) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0089 (x : Var) (A : Class) : (alphaDummy018 x A) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0090 (A F : Class) : (alphaDummy015 A F) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0091 (x : Var) (A : Class) : (alphaDummy017 x A) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0092 (A F : Class) : (alphaDummy019 A F) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0093 (x : Var) (A : Class) : (alphaDummy020 x A) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0003` used by `nominalDfFv`. -/
@[expose]
noncomputable def wppRefl0003 (x : Var) (A F : Class) :
    TReflOn [((alphaDummy019 A F), (alphaDummy020 x A)), ((alphaDummy015 A F), (alphaDummy017 x A)),
      ((alphaDummy016 A F), (alphaDummy018 x A)), ((alphaDummy008 A F), (alphaDummy010 x A)),
      ((alphaDummy007 A F), (alphaDummy009 x A)), ((alphaDummy013 A F), (alphaDummy014 x A)),
      ((alphaDummy011 A F), (alphaDummy012 x A)), ((alphaDummy000 A F), x), ((alphaDummy001 A F),
      (alphaDummy002 x A F)), ((alphaDummy004 A F), (alphaDummy006 x A F)), ((alphaDummy003 A F),
      (alphaDummy005 x A F))] ((synCnnc)).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0092 A F)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0093 x A)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0090 A F)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0091 x A)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0088 A F)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0089 x A)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0086 A F)) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0087 x A)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0084 A F)) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0085 x A)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => ((wpp_notmem_0082 A F)) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0083 x A)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => ((wpp_notmem_0080 A F)) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0081 x A)) (h_eq ▸ hu))
                  (TAlphaVar.there (fun h_eq => ((wpp_notmem_0078 A F)) (h_eq ▸ hu))
                    (fun h_eq => ((wpp_notmem_0079 x)) (h_eq ▸ hu))
                    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0076 A F)) (h_eq ▸ hu))
                      (fun h_eq => ((wpp_notmem_0077 x A F)) (h_eq ▸ hu))
                      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0074 A F)) (h_eq ▸ hu))
                        (fun h_eq => ((wpp_notmem_0075 x A F)) (h_eq ▸ hu))
                        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0072 A F)) (h_eq ▸ hu))
                          (fun h_eq => ((wpp_notmem_0073 x A F)) (h_eq ▸ hu))
                          (TAlphaVar.free (by simp) (by simp)))))))))))))

/-- Alpha certificate `splitAlpha0001` used by `nominalDfFv`. -/
@[expose]
noncomputable def splitAlpha0001 (x : Var) (A F : Class) (dv_A_x : x ∉ A.fv) :
    TAlphaWff [((alphaDummy008 A F), (alphaDummy010 x A)), ((alphaDummy007 A F),
      (alphaDummy009 x A)), ((alphaDummy013 A F), (alphaDummy014 x A)), ((alphaDummy011 A F),
      (alphaDummy012 x A)), ((alphaDummy000 A F), x), ((alphaDummy001 A F), (alphaDummy002 x A F)),
      ((alphaDummy004 A F), (alphaDummy006 x A F)), ((alphaDummy003 A F), (alphaDummy005 x A F))]
      (Wff.imp (Wff.classMem (Class.cv (alphaDummy008 A F)) A)
      (Wff.neg (Wff.classEq (Class.cv (alphaDummy007 A F))
      (synCphi (Class.cv (alphaDummy008 A F))))))
      (Wff.imp (Wff.classMem (Class.cv (alphaDummy010 x A)) A)
      (Wff.neg (Wff.classEq (Class.cv (alphaDummy009 x A))
      (synCphi (Class.cv (alphaDummy010 x A)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfReflOn
        ([((alphaDummy008 A F), (alphaDummy010 x A)), ((alphaDummy007 A F), (alphaDummy009 x A)),
            ((alphaDummy013 A F), (alphaDummy014 x A)), ((alphaDummy011 A F), (alphaDummy012 x A)),
            ((alphaDummy000 A F), x), ((alphaDummy001 A F), (alphaDummy002 x A F)), ((alphaDummy004
            A F), (alphaDummy006 x A F)), ((alphaDummy003 A F), (alphaDummy005 x A F))])
        A (wppRefl0000 x A F dv_A_x)) <| TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective ((A).fv ∪ ((Class.cv (alphaDummy000 A F))).fv) (by decide))
        (freshVar_injective ((A).fv ∪ ((Class.cv x)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0000 A F) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0001 x A) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0000 A F) 1))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0001 x A) 1)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy008 A F))).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy010 x A))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0004 A F) 1))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0005 x A) 1)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0004 A F) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0005 x A) 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0002 A F) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0003 x A) 0)) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <|
          TAlphaWff.neg (splitAlpha0000 x A F)) <| TAlphaWff.classMem
        (TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0002 A F) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0003 x A) 0)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0002 A F) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0003 x A) 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0002 A F) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0003 x A) 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])

theorem wpp_notmem_0094 (A F : Class) : (alphaDummy037 A F) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0095 (x : Var) (A : Class) : (alphaDummy038 x A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0096 (A F : Class) : (alphaDummy039 A F) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0097 (x : Var) (A : Class) : (alphaDummy040 x A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0098 (A F : Class) : (alphaDummy041 A F) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0099 (x : Var) (A : Class) : (alphaDummy042 x A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0004` used by `nominalDfFv`. -/
@[expose]
noncomputable def wppRefl0004 (x : Var) (A F : Class) :
    TReflOn [((alphaDummy023 A F), (alphaDummy026 x A)), ((alphaDummy022 A F), (alphaDummy025 x A)),
      ((alphaDummy021 A F), (alphaDummy024 x A)), ((alphaDummy019 A F), (alphaDummy020 x A)),
      ((alphaDummy015 A F), (alphaDummy017 x A)), ((alphaDummy016 A F), (alphaDummy018 x A)),
      ((alphaDummy041 A F), (alphaDummy042 x A)), ((alphaDummy039 A F), (alphaDummy040 x A)),
      ((alphaDummy008 A F), (alphaDummy010 x A)), ((alphaDummy007 A F), (alphaDummy009 x A)),
      ((alphaDummy037 A F), (alphaDummy038 x A)), ((alphaDummy011 A F), (alphaDummy012 x A)),
      ((alphaDummy000 A F), x), ((alphaDummy001 A F), (alphaDummy002 x A F)), ((alphaDummy004 A F),
      (alphaDummy006 x A F)), ((alphaDummy003 A F), (alphaDummy005 x A F))] ((synC1c)).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0042 A F)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0043 x A)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0040 A F)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0041 x A)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0038 A F)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0039 x A)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0036 A F)) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0037 x A)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0034 A F)) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0035 x A)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => ((wpp_notmem_0032 A F)) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0033 x A)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => ((wpp_notmem_0098 A F)) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0099 x A)) (h_eq ▸ hu))
                  (TAlphaVar.there (fun h_eq => ((wpp_notmem_0096 A F)) (h_eq ▸ hu))
                    (fun h_eq => ((wpp_notmem_0097 x A)) (h_eq ▸ hu))
                    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0030 A F)) (h_eq ▸ hu))
                      (fun h_eq => ((wpp_notmem_0031 x A)) (h_eq ▸ hu))
                      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0028 A F)) (h_eq ▸ hu))
                        (fun h_eq => ((wpp_notmem_0029 x A)) (h_eq ▸ hu))
                        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0094 A F)) (h_eq ▸ hu))
                          (fun h_eq => ((wpp_notmem_0095 x A)) (h_eq ▸ hu))
                          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0024 A F)) (h_eq ▸ hu))
                            (fun h_eq => ((wpp_notmem_0025 x A)) (h_eq ▸ hu))
                            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0022 A F)) (h_eq ▸ hu))
                              (fun h_eq => ((wpp_notmem_0023 x)) (h_eq ▸ hu)) (TAlphaVar.there
                                (fun h_eq => ((wpp_notmem_0020 A F)) (h_eq ▸ hu))
                                (fun h_eq => ((wpp_notmem_0021 x A F)) (h_eq ▸ hu)) (TAlphaVar.there
                                  (fun h_eq => ((wpp_notmem_0018 A F)) (h_eq ▸ hu))
                                  (fun h_eq => ((wpp_notmem_0019 x A F)) (h_eq ▸ hu))
                                      (TAlphaVar.there
                                    (fun h_eq => ((wpp_notmem_0016 A F)) (h_eq ▸ hu))
                                    (fun h_eq => ((wpp_notmem_0017 x A F)) (h_eq ▸ hu))
                                    (TAlphaVar.free (by simp) (by simp))))))))))))))))))

theorem wpp_notmem_0100 (A F : Class) : (alphaDummy037 A F) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0101 (x : Var) (A : Class) : (alphaDummy038 x A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0102 (A F : Class) : (alphaDummy039 A F) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0103 (x : Var) (A : Class) : (alphaDummy040 x A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0104 (A F : Class) : (alphaDummy041 A F) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0105 (x : Var) (A : Class) : (alphaDummy042 x A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0005` used by `nominalDfFv`. -/
@[expose]
noncomputable def wppRefl0005 (x : Var) (A F : Class) :
    TReflOn [((alphaDummy023 A F), (alphaDummy026 x A)), ((alphaDummy022 A F), (alphaDummy025 x A)),
      ((alphaDummy021 A F), (alphaDummy024 x A)), ((alphaDummy019 A F), (alphaDummy020 x A)),
      ((alphaDummy015 A F), (alphaDummy017 x A)), ((alphaDummy016 A F), (alphaDummy018 x A)),
      ((alphaDummy041 A F), (alphaDummy042 x A)), ((alphaDummy039 A F), (alphaDummy040 x A)),
      ((alphaDummy008 A F), (alphaDummy010 x A)), ((alphaDummy007 A F), (alphaDummy009 x A)),
      ((alphaDummy037 A F), (alphaDummy038 x A)), ((alphaDummy011 A F), (alphaDummy012 x A)),
      ((alphaDummy000 A F), x), ((alphaDummy001 A F), (alphaDummy002 x A F)), ((alphaDummy004 A F),
      (alphaDummy006 x A F)), ((alphaDummy003 A F), (alphaDummy005 x A F))] ((synC0)).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0070 A F)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0071 x A)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0068 A F)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0069 x A)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0066 A F)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0067 x A)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0064 A F)) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0065 x A)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0062 A F)) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0063 x A)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => ((wpp_notmem_0060 A F)) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0061 x A)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => ((wpp_notmem_0104 A F)) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0105 x A)) (h_eq ▸ hu))
                  (TAlphaVar.there (fun h_eq => ((wpp_notmem_0102 A F)) (h_eq ▸ hu))
                    (fun h_eq => ((wpp_notmem_0103 x A)) (h_eq ▸ hu))
                    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0058 A F)) (h_eq ▸ hu))
                      (fun h_eq => ((wpp_notmem_0059 x A)) (h_eq ▸ hu))
                      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0056 A F)) (h_eq ▸ hu))
                        (fun h_eq => ((wpp_notmem_0057 x A)) (h_eq ▸ hu))
                        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0100 A F)) (h_eq ▸ hu))
                          (fun h_eq => ((wpp_notmem_0101 x A)) (h_eq ▸ hu))
                          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0052 A F)) (h_eq ▸ hu))
                            (fun h_eq => ((wpp_notmem_0053 x A)) (h_eq ▸ hu))
                            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0050 A F)) (h_eq ▸ hu))
                              (fun h_eq => ((wpp_notmem_0051 x)) (h_eq ▸ hu)) (TAlphaVar.there
                                (fun h_eq => ((wpp_notmem_0048 A F)) (h_eq ▸ hu))
                                (fun h_eq => ((wpp_notmem_0049 x A F)) (h_eq ▸ hu)) (TAlphaVar.there
                                  (fun h_eq => ((wpp_notmem_0046 A F)) (h_eq ▸ hu))
                                  (fun h_eq => ((wpp_notmem_0047 x A F)) (h_eq ▸ hu))
                                      (TAlphaVar.there
                                    (fun h_eq => ((wpp_notmem_0044 A F)) (h_eq ▸ hu))
                                    (fun h_eq => ((wpp_notmem_0045 x A F)) (h_eq ▸ hu))
                                    (TAlphaVar.free (by simp) (by simp))))))))))))))))))

/-- Alpha certificate `splitAlpha0002` used by `nominalDfFv`. -/
@[expose]
noncomputable def splitAlpha0002 (x : Var) (A F : Class) :
    TAlphaWff [((alphaDummy023 A F), (alphaDummy026 x A)), ((alphaDummy022 A F),
      (alphaDummy025 x A)), ((alphaDummy021 A F), (alphaDummy024 x A)), ((alphaDummy019 A F),
      (alphaDummy020 x A)), ((alphaDummy015 A F), (alphaDummy017 x A)), ((alphaDummy016 A F),
      (alphaDummy018 x A)), ((alphaDummy041 A F), (alphaDummy042 x A)), ((alphaDummy039 A F),
      (alphaDummy040 x A)), ((alphaDummy008 A F), (alphaDummy010 x A)), ((alphaDummy007 A F),
      (alphaDummy009 x A)), ((alphaDummy037 A F), (alphaDummy038 x A)), ((alphaDummy011 A F),
      (alphaDummy012 x A)), ((alphaDummy000 A F), x), ((alphaDummy001 A F), (alphaDummy002 x A F)),
      ((alphaDummy004 A F), (alphaDummy006 x A F)), ((alphaDummy003 A F), (alphaDummy005 x A F))]
      (Wff.imp (Wff.classEq (synCin (Class.cv (alphaDummy022 A F)) (Class.cv (alphaDummy023 A F)))
      (synC0)) (Wff.neg (Wff.classEq (Class.cv (alphaDummy021 A F))
      (synCun (Class.cv (alphaDummy022 A F)) (Class.cv (alphaDummy023 A F))))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (alphaDummy025 x A)) (Class.cv (alphaDummy026 x A)))
      (synC0)) (Wff.neg (Wff.classEq (Class.cv (alphaDummy024 x A))
      (synCun (Class.cv (alphaDummy025 x A)) (Class.cv (alphaDummy026 x A)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0008 A F) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0009 x A) 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0006 A F) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0007 x A) 0)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (alphaDummy015 A F))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (alphaDummy017 x A))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0012 A F) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 x A) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0010 A F) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0011 x A) 0)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.neg <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy015 A F))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy017 x A))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy015 A F))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy017 x A))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0016 A F) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0017 x A) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0014 A F) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0015 x A) 0)) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy015 A F))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy017 x A))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0020 A F) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0021 x A) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0018 A F) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0019 x A) 0)) <| TAlphaVar.here _ _ _

theorem wpp_notmem_0106 (A F : Class) : (alphaDummy037 A F) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0107 (x : Var) (A : Class) : (alphaDummy038 x A) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0108 (A F : Class) : (alphaDummy039 A F) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0109 (x : Var) (A : Class) : (alphaDummy040 x A) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0110 (A F : Class) : (alphaDummy041 A F) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0111 (x : Var) (A : Class) : (alphaDummy042 x A) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0006` used by `nominalDfFv`. -/
@[expose]
noncomputable def wppRefl0006 (x : Var) (A F : Class) :
    TReflOn [((alphaDummy019 A F), (alphaDummy020 x A)), ((alphaDummy015 A F), (alphaDummy017 x A)),
      ((alphaDummy016 A F), (alphaDummy018 x A)), ((alphaDummy041 A F), (alphaDummy042 x A)),
      ((alphaDummy039 A F), (alphaDummy040 x A)), ((alphaDummy008 A F), (alphaDummy010 x A)),
      ((alphaDummy007 A F), (alphaDummy009 x A)), ((alphaDummy037 A F), (alphaDummy038 x A)),
      ((alphaDummy011 A F), (alphaDummy012 x A)), ((alphaDummy000 A F), x), ((alphaDummy001 A F),
      (alphaDummy002 x A F)), ((alphaDummy004 A F), (alphaDummy006 x A F)), ((alphaDummy003 A F),
      (alphaDummy005 x A F))] ((synCnnc)).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0092 A F)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0093 x A)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0090 A F)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0091 x A)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0088 A F)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0089 x A)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0110 A F)) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0111 x A)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0108 A F)) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0109 x A)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => ((wpp_notmem_0086 A F)) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0087 x A)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => ((wpp_notmem_0084 A F)) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0085 x A)) (h_eq ▸ hu))
                  (TAlphaVar.there (fun h_eq => ((wpp_notmem_0106 A F)) (h_eq ▸ hu))
                    (fun h_eq => ((wpp_notmem_0107 x A)) (h_eq ▸ hu))
                    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0080 A F)) (h_eq ▸ hu))
                      (fun h_eq => ((wpp_notmem_0081 x A)) (h_eq ▸ hu))
                      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0078 A F)) (h_eq ▸ hu))
                        (fun h_eq => ((wpp_notmem_0079 x)) (h_eq ▸ hu))
                        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0076 A F)) (h_eq ▸ hu))
                          (fun h_eq => ((wpp_notmem_0077 x A F)) (h_eq ▸ hu))
                          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0074 A F)) (h_eq ▸ hu))
                            (fun h_eq => ((wpp_notmem_0075 x A F)) (h_eq ▸ hu))
                            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0072 A F)) (h_eq ▸ hu))
                              (fun h_eq => ((wpp_notmem_0073 x A F)) (h_eq ▸ hu))
                              (TAlphaVar.free (by simp) (by simp)))))))))))))))

/-- Alpha certificate `splitAlpha0003` used by `nominalDfFv`. -/
@[expose]
noncomputable def splitAlpha0003 (x : Var) (A F : Class) :
    TAlphaWff [((alphaDummy015 A F), (alphaDummy017 x A)), ((alphaDummy016 A F),
      (alphaDummy018 x A)), ((alphaDummy041 A F), (alphaDummy042 x A)), ((alphaDummy039 A F),
      (alphaDummy040 x A)), ((alphaDummy008 A F), (alphaDummy010 x A)), ((alphaDummy007 A F),
      (alphaDummy009 x A)), ((alphaDummy037 A F), (alphaDummy038 x A)), ((alphaDummy011 A F),
      (alphaDummy012 x A)), ((alphaDummy000 A F), x), ((alphaDummy001 A F), (alphaDummy002 x A F)),
      ((alphaDummy004 A F), (alphaDummy006 x A F)), ((alphaDummy003 A F), (alphaDummy005 x A F))]
      (Wff.neg (synWa (Wff.classMem (Class.cv (alphaDummy015 A F)) (Class.cv (alphaDummy008 A F)))
      (Wff.classEq (Class.cv (alphaDummy016 A F))
      (synCif (Wff.classMem (Class.cv (alphaDummy015 A F)) (synCnnc))
      (synCplc (Class.cv (alphaDummy015 A F)) (synC1c)) (Class.cv (alphaDummy015 A F))))))
      (Wff.neg (synWa (Wff.classMem (Class.cv (alphaDummy017 x A)) (Class.cv (alphaDummy010 x A)))
      (Wff.classEq (Class.cv (alphaDummy018 x A))
      (synCif (Wff.classMem (Class.cv (alphaDummy017 x A)) (synCnnc))
      (synCplc (Class.cv (alphaDummy017 x A)) (synC1c)) (Class.cv (alphaDummy017 x A)))))) :=
  TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0000 A F) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0001 x A) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0000 A F) 1))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0001 x A) 1)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0030 A F) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0031 x A) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0028 A F) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0029 x A) 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy008 A F))).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy010 x A))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0004 A F) 1))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0005 x A) 1)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0004 A F) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0005 x A) 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0002 A F) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0003 x A) 0)) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <|
          TAlphaWff.neg (splitAlpha0002 x A F)) <| TAlphaWff.classMem
        (TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0002 A F) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0003 x A) 0)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0002 A F) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0003 x A) 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0002 A F) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0003 x A) 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])

theorem wpp_notmem_0112 (A F : Class) : (alphaDummy003 A F) ∉ ((synCcompl (synCsn (synC0c)))).fv :=
  by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0113 (x : Var) (A F : Class) :
    (alphaDummy005 x A F) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0114 (A F : Class) : (alphaDummy004 A F) ∉ ((synCcompl (synCsn (synC0c)))).fv :=
  by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0115 (x : Var) (A F : Class) :
    (alphaDummy006 x A F) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0116 (A F : Class) : (alphaDummy001 A F) ∉ ((synCcompl (synCsn (synC0c)))).fv :=
  by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0117 (x : Var) (A F : Class) :
    (alphaDummy002 x A F) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0118 (A F : Class) : (alphaDummy000 A F) ∉ ((synCcompl (synCsn (synC0c)))).fv :=
  by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0119 (x : Var) : x ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0120 (A F : Class) : (alphaDummy011 A F) ∉ ((synCcompl (synCsn (synC0c)))).fv :=
  by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0121 (x : Var) (A : Class) :
    (alphaDummy012 x A) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0122 (A F : Class) : (alphaDummy037 A F) ∉ ((synCcompl (synCsn (synC0c)))).fv :=
  by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0123 (x : Var) (A : Class) :
    (alphaDummy038 x A) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0124 (A F : Class) : (alphaDummy007 A F) ∉ ((synCcompl (synCsn (synC0c)))).fv :=
  by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0125 (x : Var) (A : Class) :
    (alphaDummy009 x A) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0126 (A F : Class) : (alphaDummy008 A F) ∉ ((synCcompl (synCsn (synC0c)))).fv :=
  by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0127 (x : Var) (A : Class) :
    (alphaDummy010 x A) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0128 (A F : Class) : (alphaDummy039 A F) ∉ ((synCcompl (synCsn (synC0c)))).fv :=
  by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0129 (x : Var) (A : Class) :
    (alphaDummy040 x A) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0007` used by `nominalDfFv`. -/
@[expose]
noncomputable def wppRefl0007 (x : Var) (A F : Class) :
    TReflOn [((alphaDummy039 A F), (alphaDummy040 x A)), ((alphaDummy008 A F), (alphaDummy010 x A)),
      ((alphaDummy007 A F), (alphaDummy009 x A)), ((alphaDummy037 A F), (alphaDummy038 x A)),
      ((alphaDummy011 A F), (alphaDummy012 x A)), ((alphaDummy000 A F), x), ((alphaDummy001 A F),
      (alphaDummy002 x A F)), ((alphaDummy004 A F), (alphaDummy006 x A F)), ((alphaDummy003 A F),
      (alphaDummy005 x A F))] ((synCcompl (synCsn (synC0c)))).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0128 A F)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0129 x A)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0126 A F)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0127 x A)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0124 A F)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0125 x A)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0122 A F)) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0123 x A)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0120 A F)) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0121 x A)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => ((wpp_notmem_0118 A F)) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0119 x)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => ((wpp_notmem_0116 A F)) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0117 x A F)) (h_eq ▸ hu))
                  (TAlphaVar.there (fun h_eq => ((wpp_notmem_0114 A F)) (h_eq ▸ hu))
                    (fun h_eq => ((wpp_notmem_0115 x A F)) (h_eq ▸ hu))
                    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0112 A F)) (h_eq ▸ hu))
                      (fun h_eq => ((wpp_notmem_0113 x A F)) (h_eq ▸ hu))
                      (TAlphaVar.free (by simp) (by simp)))))))))))

/-- Alpha certificate `splitAlpha0004` used by `nominalDfFv`. -/
@[expose]
noncomputable def splitAlpha0004 (x : Var) (A F : Class) (dv_A_x : x ∉ A.fv) :
    TAlphaWff [((alphaDummy011 A F), (alphaDummy012 x A)), ((alphaDummy000 A F), x),
      ((alphaDummy001 A F), (alphaDummy002 x A F)), ((alphaDummy004 A F), (alphaDummy006 x A F)),
      ((alphaDummy003 A F), (alphaDummy005 x A F))]
      (Wff.imp (Wff.classMem (Class.cv (alphaDummy011 A F))
      (synCcompl (Class.cab (alphaDummy007 A F) (synWrex (alphaDummy008 A F) A
      (Wff.classEq (Class.cv (alphaDummy007 A F)) (synCphi (Class.cv (alphaDummy008 A F))))))))
      (Wff.neg (Wff.classMem (Class.cv (alphaDummy011 A F))
      (synCcompl (Class.cab (alphaDummy007 A F) (synWrex (alphaDummy008 A F)
      (Class.cv (alphaDummy000 A F)) (Wff.classEq (Class.cv (alphaDummy007 A F))
      (synCun (synCphi (Class.cv (alphaDummy008 A F))) (synCsn (synC0c))))))))))
      (Wff.imp (Wff.classMem (Class.cv (alphaDummy012 x A))
      (synCcompl (Class.cab (alphaDummy009 x A) (synWrex (alphaDummy010 x A) A
      (Wff.classEq (Class.cv (alphaDummy009 x A)) (synCphi (Class.cv (alphaDummy010 x A))))))))
      (Wff.neg (Wff.classMem (Class.cv (alphaDummy012 x A))
      (synCcompl (Class.cab (alphaDummy009 x A) (synWrex (alphaDummy010 x A) (Class.cv x)
      (Wff.classEq (Class.cv (alphaDummy009 x A)) (synCun (synCphi (Class.cv (alphaDummy010 x A)))
      (synCsn (synC0c)))))))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex (TAlphaWff.neg (splitAlpha0001 x A F dv_A_x))) <| TAlphaWff.neg <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conjSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0022 A F) 1))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0024 x A) 1)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0022 A F) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0024 x A) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0026 A F) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0027 x A) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0023 A F) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0025 x A) 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective ((A).fv ∪ ((Class.cv (alphaDummy000 A F))).fv) (by decide))
        (freshVar_injective ((A).fv ∪ ((Class.cv x)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg (TAlphaWff.all (splitAlpha0003 x A F))) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])

theorem focused_notmem_0015 (A F : Class) : (alphaDummy000 A F) ∉ F.fv := by
  change freshVar ((F).fv ∪ (A).fv) 0 ∉ F.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0
      (fun u hu => Finset.mem_union_left _ (hu))

theorem focused_notmem_0016 (A F : Class) : (alphaDummy001 A F) ∉ F.fv := by
  change
    freshVar
        (({ (alphaDummy000 A F) } : Finset Var) ∪ ((synWbr A F (Class.cv (alphaDummy000 A F)))).fv)
        0 ∉
      F.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0
      (fun u hu => Finset.mem_union_right _
          (((fv_syn_wbr A F (Class.cv (alphaDummy000 A F))).symm ▸
            (Finset.mem_union_right _ (hu)))))

theorem focused_notmem_0017 (A F : Class) : (alphaDummy003 A F) ∉ F.fv := by
  change
    freshVar
        (((Class.cab (alphaDummy001 A F) (Wff.classEq
              (Class.cab (alphaDummy000 A F) (synWbr A F (Class.cv (alphaDummy000 A F))))
              (synCsn (Class.cv (alphaDummy001 A F)))))).fv)
        0 ∉
      F.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0
      (fun u hu => ((fv_class_cab (alphaDummy001 A F) (Wff.classEq
                (Class.cab (alphaDummy000 A F) (synWbr A F (Class.cv (alphaDummy000 A F))))
                (synCsn (Class.cv (alphaDummy001 A F))))).symm ▸ (Finset.mem_erase.mpr
            ⟨(fun h_eq => ((focused_notmem_0016 A F)) (h_eq ▸ hu)), (((fv_wff_classEq
                    (Class.cab (alphaDummy000 A F) (synWbr A F (Class.cv (alphaDummy000 A F))))
                    (synCsn (Class.cv (alphaDummy001 A F)))).symm ▸ (Finset.mem_union_left _
                  (((fv_class_cab (alphaDummy000 A F)
                        (synWbr A F (Class.cv (alphaDummy000 A F)))).symm ▸ (Finset.mem_erase.mpr
                      ⟨(fun h_eq => ((focused_notmem_0015 A F)) (h_eq ▸ hu)),
                        (((fv_syn_wbr A F (Class.cv (alphaDummy000 A F))).symm ▸
                          (Finset.mem_union_right _ (hu))))⟩))))))⟩)))

theorem wpp_notmem_0130 (A F : Class) : (alphaDummy003 A F) ∉ (F).fv := by
  exact (focused_notmem_0017 A F)

theorem focused_notmem_0018 (x : Var) (A F : Class) : (alphaDummy002 x A F) ∉ F.fv := by
  change freshVar (({ x } : Finset Var) ∪ ((synWbr A F (Class.cv x))).fv) 0 ∉ F.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0
      (fun u hu => Finset.mem_union_right _
          (((fv_syn_wbr A F (Class.cv x)).symm ▸ (Finset.mem_union_right _ (hu)))))

theorem focused_notmem_0019 (x : Var) (A F : Class) (dv_F_x : x ∉ F.fv) :
    (alphaDummy005 x A F) ∉ F.fv := by
  change
    freshVar
        (((Class.cab (alphaDummy002 x A F) (Wff.classEq (Class.cab x (synWbr A F (Class.cv x)))
              (synCsn (Class.cv (alphaDummy002 x A F)))))).fv)
        0 ∉
      F.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0
      (fun u hu => ((fv_class_cab (alphaDummy002 x A F)
              (Wff.classEq (Class.cab x (synWbr A F (Class.cv x)))
                (synCsn (Class.cv (alphaDummy002 x A F))))).symm ▸ (Finset.mem_erase.mpr
            ⟨(fun h_eq => ((focused_notmem_0018 x A F)) (h_eq ▸ hu)),
              (((fv_wff_classEq (Class.cab x (synWbr A F (Class.cv x)))
                    (synCsn (Class.cv (alphaDummy002 x A F)))).symm ▸ (Finset.mem_union_left _
                  (((fv_class_cab x (synWbr A F (Class.cv x))).symm ▸ (Finset.mem_erase.mpr
                      ⟨(fun h_eq => (dv_F_x) (h_eq ▸ hu)),
                        (((fv_syn_wbr A F (Class.cv x)).symm ▸
                          (Finset.mem_union_right _ (hu))))⟩))))))⟩)))

theorem wpp_notmem_0131 (x : Var) (A F : Class) (dv_F_x : x ∉ F.fv) :
    (alphaDummy005 x A F) ∉ (F).fv := by
  exact (focused_notmem_0019 x A F dv_F_x)

theorem focused_notmem_0020 (A F : Class) : (alphaDummy004 A F) ∉ F.fv := by
  change
    freshVar
        (((Class.cab (alphaDummy001 A F) (Wff.classEq
              (Class.cab (alphaDummy000 A F) (synWbr A F (Class.cv (alphaDummy000 A F))))
              (synCsn (Class.cv (alphaDummy001 A F)))))).fv)
        1 ∉
      F.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 1
      (fun u hu => ((fv_class_cab (alphaDummy001 A F) (Wff.classEq
                (Class.cab (alphaDummy000 A F) (synWbr A F (Class.cv (alphaDummy000 A F))))
                (synCsn (Class.cv (alphaDummy001 A F))))).symm ▸ (Finset.mem_erase.mpr
            ⟨(fun h_eq => ((focused_notmem_0016 A F)) (h_eq ▸ hu)), (((fv_wff_classEq
                    (Class.cab (alphaDummy000 A F) (synWbr A F (Class.cv (alphaDummy000 A F))))
                    (synCsn (Class.cv (alphaDummy001 A F)))).symm ▸ (Finset.mem_union_left _
                  (((fv_class_cab (alphaDummy000 A F)
                        (synWbr A F (Class.cv (alphaDummy000 A F)))).symm ▸ (Finset.mem_erase.mpr
                      ⟨(fun h_eq => ((focused_notmem_0015 A F)) (h_eq ▸ hu)),
                        (((fv_syn_wbr A F (Class.cv (alphaDummy000 A F))).symm ▸
                          (Finset.mem_union_right _ (hu))))⟩))))))⟩)))

theorem wpp_notmem_0132 (A F : Class) : (alphaDummy004 A F) ∉ (F).fv := by
  exact (focused_notmem_0020 A F)

theorem focused_notmem_0021 (x : Var) (A F : Class) (dv_F_x : x ∉ F.fv) :
    (alphaDummy006 x A F) ∉ F.fv := by
  change
    freshVar
        (((Class.cab (alphaDummy002 x A F) (Wff.classEq (Class.cab x (synWbr A F (Class.cv x)))
              (synCsn (Class.cv (alphaDummy002 x A F)))))).fv)
        1 ∉
      F.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 1
      (fun u hu => ((fv_class_cab (alphaDummy002 x A F)
              (Wff.classEq (Class.cab x (synWbr A F (Class.cv x)))
                (synCsn (Class.cv (alphaDummy002 x A F))))).symm ▸ (Finset.mem_erase.mpr
            ⟨(fun h_eq => ((focused_notmem_0018 x A F)) (h_eq ▸ hu)),
              (((fv_wff_classEq (Class.cab x (synWbr A F (Class.cv x)))
                    (synCsn (Class.cv (alphaDummy002 x A F)))).symm ▸ (Finset.mem_union_left _
                  (((fv_class_cab x (synWbr A F (Class.cv x))).symm ▸ (Finset.mem_erase.mpr
                      ⟨(fun h_eq => (dv_F_x) (h_eq ▸ hu)),
                        (((fv_syn_wbr A F (Class.cv x)).symm ▸
                          (Finset.mem_union_right _ (hu))))⟩))))))⟩)))

theorem wpp_notmem_0133 (x : Var) (A F : Class) (dv_F_x : x ∉ F.fv) :
    (alphaDummy006 x A F) ∉ (F).fv := by
  exact (focused_notmem_0021 x A F dv_F_x)

theorem wpp_notmem_0134 (A F : Class) : (alphaDummy001 A F) ∉ (F).fv := by
  exact (focused_notmem_0016 A F)

theorem wpp_notmem_0135 (x : Var) (A F : Class) : (alphaDummy002 x A F) ∉ (F).fv := by
  exact (focused_notmem_0018 x A F)

theorem wpp_notmem_0136 (A F : Class) : (alphaDummy000 A F) ∉ (F).fv := by
  exact (focused_notmem_0015 A F)

theorem wpp_notmem_0137 (x : Var) (F : Class) (dv_F_x : x ∉ F.fv) : x ∉ (F).fv := by
  exact dv_F_x

/-- Reflexivity certificate `wpp_refl_0008` used by `nominalDfFv`. -/
@[expose]
noncomputable def wppRefl0008 (x : Var) (A F : Class) (dv_F_x : x ∉ F.fv) :
    TReflOn [((alphaDummy000 A F), x), ((alphaDummy001 A F), (alphaDummy002 x A F)),
      ((alphaDummy004 A F), (alphaDummy006 x A F)), ((alphaDummy003 A F), (alphaDummy005 x A F))]
      (F).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0136 A F)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0137 x F dv_F_x)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0134 A F)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0135 x A F)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0132 A F)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0133 x A F dv_F_x)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0130 A F)) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0131 x A F dv_F_x)) (h_eq ▸ hu))
            (TAlphaVar.free (by simp) (by simp))))))

end FvAlpha

open FvAlpha

/-- Checked nominal proof certificate identified upstream as `nominal_df_fv`. -/
@[expose]
noncomputable def nominalDfFv (x : Var) (A : Class) (F : Class) (dv_A_x : x ∉ A.fv)
    (dv_F_x : x ∉ F.fv) :
    Nominal.NPrf (.classEq (synCfv F A) (synCio x (synWbr A F (.cv x)))) :=
  by
  exact Nominal.alphaClassEq <| TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
      (TAlphaWff.objMem
          (TAlphaVar.there
              (freshVar_injective (((Class.cab (alphaDummy001 A F) (Wff.classEq (Class.cab
                  (alphaDummy000 A F) (synWbr A F (Class.cv (alphaDummy000 A F)))) (synCsn (Class.cv
                  (alphaDummy001 A F)))))).fv) (by decide))
              (freshVar_injective (((Class.cab (alphaDummy002 x A F) (Wff.classEq (Class.cab x
                  (synWbr A F (Class.cv x))) (synCsn (Class.cv (alphaDummy002 x A F)))))).fv) (by
                  decide)) <| TAlphaVar.here _ _ _) <| TAlphaVar.here _ _ _) <|
    TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
    TAlphaWff.classEq
      (TAlphaClass.cab <| TAlphaWff.classMem
          (TAlphaClass.cab (TAlphaWff.neg (TAlphaWff.neg (splitAlpha0004 x A F dv_A_x)))) <|
        TAlphaClass.reflOfReflOn
          ([((alphaDummy000 A F), x), ((alphaDummy001 A F), (alphaDummy002 x A F)), ((alphaDummy004
              A F), (alphaDummy006 x A F)), ((alphaDummy003 A F), (alphaDummy005 x A F))])
          F (wppRefl0008 x A F dv_F_x)) <| TAlphaClass.cab <|
    TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
      (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0032 A F) 0))
      (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0033 x A F) 0)) <| TAlphaVar.here _ _ _

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
