/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NominalAlphaTransport
public import LeanPool.NFWeakPartition.WPPCompactSyntaxFVExplicitPart010
public import LeanPool.NFWeakPartition.FocusedFVPaths

/-! NF weak partition development: NominalAlphaRepairedBase001046CnvReflected001. -/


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

/-! Shared variables, support facts, and alpha certificates for `nominalDfCnv`. -/


namespace CnvAlpha

/-- Bound variable `alphaDummy000` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy000 (A : Class) : Var :=
  (freshVar ((A).fv) 0)

/-- Bound variable `alphaDummy001` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy001 (A : Class) : Var :=
  (freshVar ((A).fv) 1)

/-- Bound variable `alphaDummy002` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy002 (A : Class) : Var :=
  (freshVar (({ (alphaDummy000 A) } : Finset Var) ∪ ({ (alphaDummy001 A) } : Finset Var) ∪
    ((synWbr (Class.cv (alphaDummy001 A)) A (Class.cv (alphaDummy000 A)))).fv) 0)

/-- Bound variable `alphaDummy003` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy003 (x y : Var) (A : Class) : Var :=
  (freshVar (({ x } : Finset Var) ∪ ({ y } : Finset Var) ∪ ((synWbr (Class.cv y) A
    (Class.cv x))).fv) 0)

/-- Bound variable `alphaDummy004` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy004 (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy000 A))).fv ∪ ((Class.cv (alphaDummy001 A))).fv) 0)

/-- Bound variable `alphaDummy005` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy005 (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy000 A))).fv ∪ ((Class.cv (alphaDummy001 A))).fv) 1)

/-- Bound variable `alphaDummy006` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy006 (x y : Var) : Var :=
  (freshVar (((Class.cv x)).fv ∪ ((Class.cv y)).fv) 0)

/-- Bound variable `alphaDummy007` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy007 (x y : Var) : Var :=
  (freshVar (((Class.cv x)).fv ∪ ((Class.cv y)).fv) 1)

/-- Bound variable `alphaDummy008` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy008 (A : Class) : Var :=
  (freshVar (((synCcompl (Class.cab (alphaDummy004 A) (synWrex (alphaDummy005 A)
    (Class.cv (alphaDummy000 A)) (Wff.classEq (Class.cv (alphaDummy004 A))
    (synCphi (Class.cv (alphaDummy005 A)))))))).fv ∪ ((synCcompl (Class.cab (alphaDummy004 A)
    (synWrex (alphaDummy005 A) (Class.cv (alphaDummy001 A))
    (Wff.classEq (Class.cv (alphaDummy004 A)) (synCun (synCphi (Class.cv (alphaDummy005 A)))
    (synCsn (synC0c)))))))).fv) 0)

/-- Bound variable `alphaDummy009` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy009 (x y : Var) : Var :=
  (freshVar (((synCcompl (Class.cab (alphaDummy006 x y) (synWrex (alphaDummy007 x y) (Class.cv x)
    (Wff.classEq (Class.cv (alphaDummy006 x y)) (synCphi (Class.cv (alphaDummy007 x y)))))))).fv ∪
    ((synCcompl (Class.cab (alphaDummy006 x y) (synWrex (alphaDummy007 x y) (Class.cv y)
    (Wff.classEq (Class.cv (alphaDummy006 x y)) (synCun (synCphi (Class.cv (alphaDummy007 x y)))
    (synCsn (synC0c)))))))).fv) 0)

/-- Bound variable `alphaDummy010` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy010 (A : Class) : Var :=
  (freshVar (((Class.cab (alphaDummy004 A) (synWrex (alphaDummy005 A) (Class.cv (alphaDummy000 A))
    (Wff.classEq (Class.cv (alphaDummy004 A)) (synCphi (Class.cv (alphaDummy005 A))))))).fv ∪
    ((Class.cab (alphaDummy004 A) (synWrex (alphaDummy005 A) (Class.cv (alphaDummy000 A))
    (Wff.classEq (Class.cv (alphaDummy004 A)) (synCphi (Class.cv (alphaDummy005 A))))))).fv) 0)

/-- Bound variable `alphaDummy011` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy011 (x y : Var) : Var :=
  (freshVar (((Class.cab (alphaDummy006 x y) (synWrex (alphaDummy007 x y) (Class.cv x)
    (Wff.classEq (Class.cv (alphaDummy006 x y)) (synCphi (Class.cv (alphaDummy007 x y))))))).fv ∪
    ((Class.cab (alphaDummy006 x y) (synWrex (alphaDummy007 x y) (Class.cv x)
    (Wff.classEq (Class.cv (alphaDummy006 x y)) (synCphi (Class.cv (alphaDummy007 x y))))))).fv) 0)

/-- Bound variable `alphaDummy012` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy012 (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy005 A))).fv) 0)

/-- Bound variable `alphaDummy013` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy013 (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy005 A))).fv) 1)

/-- Bound variable `alphaDummy014` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy014 (x y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy007 x y))).fv) 0)

/-- Bound variable `alphaDummy015` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy015 (x y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy007 x y))).fv) 1)

/-- Bound variable `alphaDummy016` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy016 (A : Class) : Var :=
  (freshVar (((Wff.classMem (Class.cv (alphaDummy012 A)) (synCnnc))).fv ∪
    ((synCplc (Class.cv (alphaDummy012 A)) (synC1c))).fv ∪ ((Class.cv (alphaDummy012 A))).fv) 0)

/-- Bound variable `alphaDummy017` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy017 (x y : Var) : Var :=
  (freshVar (((Wff.classMem (Class.cv (alphaDummy014 x y)) (synCnnc))).fv ∪
    ((synCplc (Class.cv (alphaDummy014 x y)) (synC1c))).fv ∪ ((Class.cv (alphaDummy014 x y))).fv) 0)

/-- Bound variable `alphaDummy018` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy018 (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy012 A))).fv ∪ ((synC1c)).fv) 0)

/-- Bound variable `alphaDummy019` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy019 (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy012 A))).fv ∪ ((synC1c)).fv) 1)

/-- Bound variable `alphaDummy020` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy020 (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy012 A))).fv ∪ ((synC1c)).fv) 2)

/-- Bound variable `alphaDummy021` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy021 (x y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy014 x y))).fv ∪ ((synC1c)).fv) 0)

/-- Bound variable `alphaDummy022` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy022 (x y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy014 x y))).fv ∪ ((synC1c)).fv) 1)

/-- Bound variable `alphaDummy023` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy023 (x y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy014 x y))).fv ∪ ((synC1c)).fv) 2)

/-- Bound variable `alphaDummy024` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy024 (A : Class) : Var :=
  (freshVar (((synCnin (Class.cv (alphaDummy019 A)) (Class.cv (alphaDummy020 A)))).fv ∪
    ((synCnin (Class.cv (alphaDummy019 A)) (Class.cv (alphaDummy020 A)))).fv) 0)

/-- Bound variable `alphaDummy025` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy025 (x y : Var) : Var :=
  (freshVar (((synCnin (Class.cv (alphaDummy022 x y)) (Class.cv (alphaDummy023 x y)))).fv ∪
    ((synCnin (Class.cv (alphaDummy022 x y)) (Class.cv (alphaDummy023 x y)))).fv) 0)

/-- Bound variable `alphaDummy026` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy026 (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy019 A))).fv ∪ ((Class.cv (alphaDummy020 A))).fv) 0)

/-- Bound variable `alphaDummy027` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy027 (x y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy022 x y))).fv ∪ ((Class.cv (alphaDummy023 x y))).fv) 0)

/-- Bound variable `alphaDummy028` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy028 (A : Class) : Var :=
  (freshVar (((synCcompl (Class.cv (alphaDummy019 A)))).fv ∪
    ((synCcompl (Class.cv (alphaDummy020 A)))).fv) 0)

/-- Bound variable `alphaDummy029` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy029 (x y : Var) : Var :=
  (freshVar (((synCcompl (Class.cv (alphaDummy022 x y)))).fv ∪
    ((synCcompl (Class.cv (alphaDummy023 x y)))).fv) 0)

/-- Bound variable `alphaDummy030` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy030 (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy019 A))).fv ∪ ((Class.cv (alphaDummy019 A))).fv) 0)

/-- Bound variable `alphaDummy031` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy031 (x y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy022 x y))).fv ∪ ((Class.cv (alphaDummy022 x y))).fv) 0)

/-- Bound variable `alphaDummy032` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy032 (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy020 A))).fv ∪ ((Class.cv (alphaDummy020 A))).fv) 0)

/-- Bound variable `alphaDummy033` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy033 (x y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy023 x y))).fv ∪ ((Class.cv (alphaDummy023 x y))).fv) 0)

/-- Bound variable `alphaDummy034` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy034 (A : Class) : Var :=
  (freshVar (((Class.cab (alphaDummy004 A) (synWrex (alphaDummy005 A) (Class.cv (alphaDummy001 A))
    (Wff.classEq (Class.cv (alphaDummy004 A)) (synCun (synCphi (Class.cv (alphaDummy005 A)))
    (synCsn (synC0c))))))).fv ∪ ((Class.cab (alphaDummy004 A) (synWrex (alphaDummy005 A)
    (Class.cv (alphaDummy001 A)) (Wff.classEq (Class.cv (alphaDummy004 A))
    (synCun (synCphi (Class.cv (alphaDummy005 A))) (synCsn (synC0c))))))).fv) 0)

/-- Bound variable `alphaDummy035` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy035 (x y : Var) : Var :=
  (freshVar (((Class.cab (alphaDummy006 x y) (synWrex (alphaDummy007 x y) (Class.cv y)
    (Wff.classEq (Class.cv (alphaDummy006 x y)) (synCun (synCphi (Class.cv (alphaDummy007 x y)))
    (synCsn (synC0c))))))).fv ∪ ((Class.cab (alphaDummy006 x y) (synWrex (alphaDummy007 x y)
    (Class.cv y) (Wff.classEq (Class.cv (alphaDummy006 x y))
    (synCun (synCphi (Class.cv (alphaDummy007 x y))) (synCsn (synC0c))))))).fv) 0)

/-- Bound variable `alphaDummy036` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy036 (A : Class) : Var :=
  (freshVar (((synCcompl (synCphi (Class.cv (alphaDummy005 A))))).fv ∪
    ((synCcompl (synCsn (synC0c)))).fv) 0)

/-- Bound variable `alphaDummy037` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy037 (x y : Var) : Var :=
  (freshVar (((synCcompl (synCphi (Class.cv (alphaDummy007 x y))))).fv ∪
    ((synCcompl (synCsn (synC0c)))).fv) 0)

/-- Bound variable `alphaDummy038` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy038 (A : Class) : Var :=
  (freshVar (((synCphi (Class.cv (alphaDummy005 A)))).fv ∪
    ((synCphi (Class.cv (alphaDummy005 A)))).fv) 0)

/-- Bound variable `alphaDummy039` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy039 (x y : Var) : Var :=
  (freshVar (((synCphi (Class.cv (alphaDummy007 x y)))).fv ∪
    ((synCphi (Class.cv (alphaDummy007 x y)))).fv) 0)

/-- Bound variable `alphaDummy040` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy040 (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy001 A))).fv ∪ ((Class.cv (alphaDummy000 A))).fv) 0)

/-- Bound variable `alphaDummy041` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy041 (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy001 A))).fv ∪ ((Class.cv (alphaDummy000 A))).fv) 1)

/-- Bound variable `alphaDummy042` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy042 (x y : Var) : Var :=
  (freshVar (((Class.cv y)).fv ∪ ((Class.cv x)).fv) 0)

/-- Bound variable `alphaDummy043` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy043 (x y : Var) : Var :=
  (freshVar (((Class.cv y)).fv ∪ ((Class.cv x)).fv) 1)

/-- Bound variable `alphaDummy044` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy044 (A : Class) : Var :=
  (freshVar (((synCcompl (Class.cab (alphaDummy040 A) (synWrex (alphaDummy041 A)
    (Class.cv (alphaDummy001 A)) (Wff.classEq (Class.cv (alphaDummy040 A))
    (synCphi (Class.cv (alphaDummy041 A)))))))).fv ∪ ((synCcompl (Class.cab (alphaDummy040 A)
    (synWrex (alphaDummy041 A) (Class.cv (alphaDummy000 A))
    (Wff.classEq (Class.cv (alphaDummy040 A)) (synCun (synCphi (Class.cv (alphaDummy041 A)))
    (synCsn (synC0c)))))))).fv) 0)

/-- Bound variable `alphaDummy045` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy045 (x y : Var) : Var :=
  (freshVar (((synCcompl (Class.cab (alphaDummy042 x y) (synWrex (alphaDummy043 x y) (Class.cv y)
    (Wff.classEq (Class.cv (alphaDummy042 x y)) (synCphi (Class.cv (alphaDummy043 x y)))))))).fv ∪
    ((synCcompl (Class.cab (alphaDummy042 x y) (synWrex (alphaDummy043 x y) (Class.cv x)
    (Wff.classEq (Class.cv (alphaDummy042 x y)) (synCun (synCphi (Class.cv (alphaDummy043 x y)))
    (synCsn (synC0c)))))))).fv) 0)

/-- Bound variable `alphaDummy046` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy046 (A : Class) : Var :=
  (freshVar (((Class.cab (alphaDummy040 A) (synWrex (alphaDummy041 A) (Class.cv (alphaDummy001 A))
    (Wff.classEq (Class.cv (alphaDummy040 A)) (synCphi (Class.cv (alphaDummy041 A))))))).fv ∪
    ((Class.cab (alphaDummy040 A) (synWrex (alphaDummy041 A) (Class.cv (alphaDummy001 A))
    (Wff.classEq (Class.cv (alphaDummy040 A)) (synCphi (Class.cv (alphaDummy041 A))))))).fv) 0)

/-- Bound variable `alphaDummy047` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy047 (x y : Var) : Var :=
  (freshVar (((Class.cab (alphaDummy042 x y) (synWrex (alphaDummy043 x y) (Class.cv y)
    (Wff.classEq (Class.cv (alphaDummy042 x y)) (synCphi (Class.cv (alphaDummy043 x y))))))).fv ∪
    ((Class.cab (alphaDummy042 x y) (synWrex (alphaDummy043 x y) (Class.cv y)
    (Wff.classEq (Class.cv (alphaDummy042 x y)) (synCphi (Class.cv (alphaDummy043 x y))))))).fv) 0)

/-- Bound variable `alphaDummy048` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy048 (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy041 A))).fv) 0)

/-- Bound variable `alphaDummy049` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy049 (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy041 A))).fv) 1)

/-- Bound variable `alphaDummy050` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy050 (x y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy043 x y))).fv) 0)

/-- Bound variable `alphaDummy051` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy051 (x y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy043 x y))).fv) 1)

/-- Bound variable `alphaDummy052` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy052 (A : Class) : Var :=
  (freshVar (((Wff.classMem (Class.cv (alphaDummy048 A)) (synCnnc))).fv ∪
    ((synCplc (Class.cv (alphaDummy048 A)) (synC1c))).fv ∪ ((Class.cv (alphaDummy048 A))).fv) 0)

/-- Bound variable `alphaDummy053` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy053 (x y : Var) : Var :=
  (freshVar (((Wff.classMem (Class.cv (alphaDummy050 x y)) (synCnnc))).fv ∪
    ((synCplc (Class.cv (alphaDummy050 x y)) (synC1c))).fv ∪ ((Class.cv (alphaDummy050 x y))).fv) 0)

/-- Bound variable `alphaDummy054` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy054 (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy048 A))).fv ∪ ((synC1c)).fv) 0)

/-- Bound variable `alphaDummy055` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy055 (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy048 A))).fv ∪ ((synC1c)).fv) 1)

/-- Bound variable `alphaDummy056` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy056 (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy048 A))).fv ∪ ((synC1c)).fv) 2)

/-- Bound variable `alphaDummy057` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy057 (x y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy050 x y))).fv ∪ ((synC1c)).fv) 0)

/-- Bound variable `alphaDummy058` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy058 (x y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy050 x y))).fv ∪ ((synC1c)).fv) 1)

/-- Bound variable `alphaDummy059` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy059 (x y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy050 x y))).fv ∪ ((synC1c)).fv) 2)

/-- Bound variable `alphaDummy060` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy060 (A : Class) : Var :=
  (freshVar (((synCnin (Class.cv (alphaDummy055 A)) (Class.cv (alphaDummy056 A)))).fv ∪
    ((synCnin (Class.cv (alphaDummy055 A)) (Class.cv (alphaDummy056 A)))).fv) 0)

/-- Bound variable `alphaDummy061` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy061 (x y : Var) : Var :=
  (freshVar (((synCnin (Class.cv (alphaDummy058 x y)) (Class.cv (alphaDummy059 x y)))).fv ∪
    ((synCnin (Class.cv (alphaDummy058 x y)) (Class.cv (alphaDummy059 x y)))).fv) 0)

/-- Bound variable `alphaDummy062` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy062 (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy055 A))).fv ∪ ((Class.cv (alphaDummy056 A))).fv) 0)

/-- Bound variable `alphaDummy063` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy063 (x y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy058 x y))).fv ∪ ((Class.cv (alphaDummy059 x y))).fv) 0)

/-- Bound variable `alphaDummy064` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy064 (A : Class) : Var :=
  (freshVar (((synCcompl (Class.cv (alphaDummy055 A)))).fv ∪
    ((synCcompl (Class.cv (alphaDummy056 A)))).fv) 0)

/-- Bound variable `alphaDummy065` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy065 (x y : Var) : Var :=
  (freshVar (((synCcompl (Class.cv (alphaDummy058 x y)))).fv ∪
    ((synCcompl (Class.cv (alphaDummy059 x y)))).fv) 0)

/-- Bound variable `alpha_dummy_066` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy066 (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy055 A))).fv ∪ ((Class.cv (alphaDummy055 A))).fv) 0)

/-- Bound variable `alpha_dummy_067` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy067 (x y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy058 x y))).fv ∪ ((Class.cv (alphaDummy058 x y))).fv) 0)

/-- Bound variable `alpha_dummy_068` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy068 (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy056 A))).fv ∪ ((Class.cv (alphaDummy056 A))).fv) 0)

/-- Bound variable `alpha_dummy_069` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy069 (x y : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy059 x y))).fv ∪ ((Class.cv (alphaDummy059 x y))).fv) 0)

/-- Bound variable `alpha_dummy_070` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy070 (A : Class) : Var :=
  (freshVar (((Class.cab (alphaDummy040 A) (synWrex (alphaDummy041 A) (Class.cv (alphaDummy000 A))
    (Wff.classEq (Class.cv (alphaDummy040 A)) (synCun (synCphi (Class.cv (alphaDummy041 A)))
    (synCsn (synC0c))))))).fv ∪ ((Class.cab (alphaDummy040 A) (synWrex (alphaDummy041 A)
    (Class.cv (alphaDummy000 A)) (Wff.classEq (Class.cv (alphaDummy040 A))
    (synCun (synCphi (Class.cv (alphaDummy041 A))) (synCsn (synC0c))))))).fv) 0)

/-- Bound variable `alphaDummy071` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy071 (x y : Var) : Var :=
  (freshVar (((Class.cab (alphaDummy042 x y) (synWrex (alphaDummy043 x y) (Class.cv x)
    (Wff.classEq (Class.cv (alphaDummy042 x y)) (synCun (synCphi (Class.cv (alphaDummy043 x y)))
    (synCsn (synC0c))))))).fv ∪ ((Class.cab (alphaDummy042 x y) (synWrex (alphaDummy043 x y)
    (Class.cv x) (Wff.classEq (Class.cv (alphaDummy042 x y))
    (synCun (synCphi (Class.cv (alphaDummy043 x y))) (synCsn (synC0c))))))).fv) 0)

/-- Bound variable `alphaDummy072` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy072 (A : Class) : Var :=
  (freshVar (((synCcompl (synCphi (Class.cv (alphaDummy041 A))))).fv ∪
    ((synCcompl (synCsn (synC0c)))).fv) 0)

/-- Bound variable `alphaDummy073` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy073 (x y : Var) : Var :=
  (freshVar (((synCcompl (synCphi (Class.cv (alphaDummy043 x y))))).fv ∪
    ((synCcompl (synCsn (synC0c)))).fv) 0)

/-- Bound variable `alphaDummy074` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy074 (A : Class) : Var :=
  (freshVar (((synCphi (Class.cv (alphaDummy041 A)))).fv ∪
    ((synCphi (Class.cv (alphaDummy041 A)))).fv) 0)

/-- Bound variable `alphaDummy075` used by `nominalDfCnv`. -/
@[expose]
noncomputable def alphaDummy075 (x y : Var) : Var :=
  (freshVar (((synCphi (Class.cv (alphaDummy043 x y)))).fv ∪
    ((synCphi (Class.cv (alphaDummy043 x y)))).fv) 0)

theorem fresh_092 (A : Class) : (alphaDummy000 A) ∉ ((A).fv) := by
  exact freshVar_not_mem ((A).fv) 0

theorem fresh_093 (A : Class) : (alphaDummy001 A) ∉ ((A).fv) := by
  exact freshVar_not_mem ((A).fv) 1

theorem fresh_095 (A : Class) :
    (alphaDummy002 A) ∉ (({ (alphaDummy000 A) } : Finset Var) ∪ ({ (alphaDummy001 A) } : Finset Var)
      ∪ ((synWbr (Class.cv (alphaDummy001 A)) A (Class.cv (alphaDummy000 A)))).fv) := by
  exact
    freshVar_not_mem
      (({ (alphaDummy000 A) } : Finset Var) ∪ ({ (alphaDummy001 A) } : Finset Var) ∪
        ((synWbr (Class.cv (alphaDummy001 A)) A (Class.cv (alphaDummy000 A)))).fv)
      0

theorem fresh_096 (x y : Var) (A : Class) :
    (alphaDummy003 x y A) ∉ (({ x } : Finset Var) ∪ ({ y } : Finset Var) ∪ ((synWbr (Class.cv y) A
      (Class.cv x))).fv) := by
  exact
    freshVar_not_mem
      (({ x } : Finset Var) ∪ ({ y } : Finset Var) ∪
        ((synWbr (Class.cv y) A (Class.cv x))).fv)
      0

theorem support_mem_0000 (A : Class) :
    (alphaDummy000 A) ∈ (({ (alphaDummy000 A) } : Finset Var) ∪ ({ (alphaDummy001 A) } : Finset Var)
      ∪ ((synWbr (Class.cv (alphaDummy001 A)) A (Class.cv (alphaDummy000 A)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  with_reducible rw [Finset.mem_union]
  left
  exact Finset.mem_singleton_self _

theorem support_mem_0001 (x y : Var) (A : Class) :
    x ∈ (({ x } : Finset Var) ∪ ({ y } : Finset Var) ∪ ((synWbr (Class.cv y) A (Class.cv x))).fv) :=
  by
  with_reducible rw [Finset.mem_union]
  left
  with_reducible rw [Finset.mem_union]
  left
  exact Finset.mem_singleton_self _

theorem support_mem_0002 (A : Class) :
    (alphaDummy001 A) ∈ (({ (alphaDummy000 A) } : Finset Var) ∪ ({ (alphaDummy001 A) } : Finset Var)
      ∪ ((synWbr (Class.cv (alphaDummy001 A)) A (Class.cv (alphaDummy000 A)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  with_reducible rw [Finset.mem_union]
  right
  exact Finset.mem_singleton_self _

theorem support_mem_0003 (x y : Var) (A : Class) :
    y ∈ (({ x } : Finset Var) ∪ ({ y } : Finset Var) ∪ ((synWbr (Class.cv y) A (Class.cv x))).fv) :=
  by
  with_reducible rw [Finset.mem_union]
  left
  with_reducible rw [Finset.mem_union]
  right
  exact Finset.mem_singleton_self _

theorem support_mem_0004 (A : Class) :
    (alphaDummy000 A) ∈ (((Class.cv (alphaDummy000 A))).fv ∪ ((Class.cv (alphaDummy001 A))).fv) :=
  by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0005 (A : Class) :
    (alphaDummy000 A) ∈ (((synCcompl (Class.cab (alphaDummy004 A) (synWrex (alphaDummy005 A)
      (Class.cv (alphaDummy000 A)) (Wff.classEq (Class.cv (alphaDummy004 A))
      (synCphi (Class.cv (alphaDummy005 A)))))))).fv ∪ ((synCcompl (Class.cab (alphaDummy004 A)
      (synWrex (alphaDummy005 A) (Class.cv (alphaDummy001 A))
      (Wff.classEq (Class.cv (alphaDummy004 A)) (synCun (synCphi (Class.cv (alphaDummy005 A)))
      (synCsn (synC0c)))))))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_ccompl]
  rw [fv_class_cab]
  with_reducible rw [Finset.mem_erase]
  constructor
  · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0004 A) 0))
  · rw [fv_syn_wrex]
    with_reducible rw [Finset.mem_union]
    left
    with_reducible rw [Finset.mem_erase]
    constructor
    · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0004 A) 1))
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

theorem support_mem_0008 (A : Class) :
    (alphaDummy000 A) ∈ (((Class.cab (alphaDummy004 A) (synWrex (alphaDummy005 A)
      (Class.cv (alphaDummy000 A)) (Wff.classEq (Class.cv (alphaDummy004 A))
      (synCphi (Class.cv (alphaDummy005 A))))))).fv ∪ ((Class.cab (alphaDummy004 A)
      (synWrex (alphaDummy005 A) (Class.cv (alphaDummy000 A))
      (Wff.classEq (Class.cv (alphaDummy004 A)) (synCphi (Class.cv (alphaDummy005 A))))))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cab]
  with_reducible rw [Finset.mem_erase]
  constructor
  · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0004 A) 0))
  · rw [fv_syn_wrex]
    with_reducible rw [Finset.mem_union]
    left
    with_reducible rw [Finset.mem_erase]
    constructor
    · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0004 A) 1))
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

theorem support_mem_0010 (A : Class) : (alphaDummy005 A) ∈ (((Class.cv (alphaDummy005 A))).fv) := by
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0011 (x y : Var) :
    (alphaDummy007 x y) ∈ (((Class.cv (alphaDummy007 x y))).fv) := by
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0012 (A : Class) :
    (alphaDummy012 A) ∈ (((Wff.classMem (Class.cv (alphaDummy012 A)) (synCnnc))).fv ∪
      ((synCplc (Class.cv (alphaDummy012 A)) (synC1c))).fv ∪ ((Class.cv (alphaDummy012 A))).fv) :=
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

theorem support_mem_0014 (A : Class) :
    (alphaDummy012 A) ∈ (((Class.cv (alphaDummy012 A))).fv ∪ ((synC1c)).fv) := by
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

theorem support_mem_0016 (A : Class) :
    (alphaDummy019 A) ∈ (((synCnin (Class.cv (alphaDummy019 A)) (Class.cv (alphaDummy020 A)))).fv ∪
      ((synCnin (Class.cv (alphaDummy019 A)) (Class.cv (alphaDummy020 A)))).fv) := by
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

theorem support_mem_0018 (A : Class) :
    (alphaDummy019 A) ∈ (((Class.cv (alphaDummy019 A))).fv ∪ ((Class.cv (alphaDummy020 A))).fv) :=
  by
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

theorem support_mem_0020 (A : Class) :
    (alphaDummy020 A) ∈ (((synCnin (Class.cv (alphaDummy019 A)) (Class.cv (alphaDummy020 A)))).fv ∪
      ((synCnin (Class.cv (alphaDummy019 A)) (Class.cv (alphaDummy020 A)))).fv) := by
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

theorem support_mem_0022 (A : Class) :
    (alphaDummy020 A) ∈ (((Class.cv (alphaDummy019 A))).fv ∪ ((Class.cv (alphaDummy020 A))).fv) :=
  by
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

theorem support_mem_0024 (A : Class) :
    (alphaDummy019 A) ∈ (((synCcompl (Class.cv (alphaDummy019 A)))).fv ∪
      ((synCcompl (Class.cv (alphaDummy020 A)))).fv) := by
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

theorem support_mem_0026 (A : Class) :
    (alphaDummy019 A) ∈ (((Class.cv (alphaDummy019 A))).fv ∪ ((Class.cv (alphaDummy019 A))).fv) :=
  by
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

theorem support_mem_0028 (A : Class) :
    (alphaDummy020 A) ∈ (((synCcompl (Class.cv (alphaDummy019 A)))).fv ∪
      ((synCcompl (Class.cv (alphaDummy020 A)))).fv) := by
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

theorem support_mem_0030 (A : Class) :
    (alphaDummy020 A) ∈ (((Class.cv (alphaDummy020 A))).fv ∪ ((Class.cv (alphaDummy020 A))).fv) :=
  by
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

theorem support_mem_0032 (A : Class) :
    (alphaDummy001 A) ∈ (((Class.cv (alphaDummy000 A))).fv ∪ ((Class.cv (alphaDummy001 A))).fv) :=
  by
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0033 (A : Class) :
    (alphaDummy001 A) ∈ (((synCcompl (Class.cab (alphaDummy004 A) (synWrex (alphaDummy005 A)
      (Class.cv (alphaDummy000 A)) (Wff.classEq (Class.cv (alphaDummy004 A))
      (synCphi (Class.cv (alphaDummy005 A)))))))).fv ∪ ((synCcompl (Class.cab (alphaDummy004 A)
      (synWrex (alphaDummy005 A) (Class.cv (alphaDummy001 A))
      (Wff.classEq (Class.cv (alphaDummy004 A)) (synCun (synCphi (Class.cv (alphaDummy005 A)))
      (synCsn (synC0c)))))))).fv) := by
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_syn_ccompl]
  rw [fv_class_cab]
  with_reducible rw [Finset.mem_erase]
  constructor
  · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0032 A) 0))
  · rw [fv_syn_wrex]
    with_reducible rw [Finset.mem_union]
    left
    with_reducible rw [Finset.mem_erase]
    constructor
    · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0032 A) 1))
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

theorem support_mem_0036 (A : Class) :
    (alphaDummy001 A) ∈ (((Class.cab (alphaDummy004 A) (synWrex (alphaDummy005 A)
      (Class.cv (alphaDummy001 A)) (Wff.classEq (Class.cv (alphaDummy004 A))
      (synCun (synCphi (Class.cv (alphaDummy005 A))) (synCsn (synC0c))))))).fv ∪
      ((Class.cab (alphaDummy004 A) (synWrex (alphaDummy005 A) (Class.cv (alphaDummy001 A))
      (Wff.classEq (Class.cv (alphaDummy004 A)) (synCun (synCphi (Class.cv (alphaDummy005 A)))
      (synCsn (synC0c))))))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cab]
  with_reducible rw [Finset.mem_erase]
  constructor
  · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0032 A) 0))
  · rw [fv_syn_wrex]
    with_reducible rw [Finset.mem_union]
    left
    with_reducible rw [Finset.mem_erase]
    constructor
    · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0032 A) 1))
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

theorem support_mem_0038 (A : Class) :
    (alphaDummy005 A) ∈ (((synCcompl (synCphi (Class.cv (alphaDummy005 A))))).fv ∪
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

theorem support_mem_0040 (A : Class) :
    (alphaDummy005 A) ∈ (((synCphi (Class.cv (alphaDummy005 A)))).fv ∪
      ((synCphi (Class.cv (alphaDummy005 A)))).fv) := by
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

theorem support_mem_0042 (A : Class) :
    (alphaDummy001 A) ∈ (((Class.cv (alphaDummy001 A))).fv ∪ ((Class.cv (alphaDummy000 A))).fv) :=
  by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0043 (A : Class) :
    (alphaDummy001 A) ∈ (((synCcompl (Class.cab (alphaDummy040 A) (synWrex (alphaDummy041 A)
      (Class.cv (alphaDummy001 A)) (Wff.classEq (Class.cv (alphaDummy040 A))
      (synCphi (Class.cv (alphaDummy041 A)))))))).fv ∪ ((synCcompl (Class.cab (alphaDummy040 A)
      (synWrex (alphaDummy041 A) (Class.cv (alphaDummy000 A))
      (Wff.classEq (Class.cv (alphaDummy040 A)) (synCun (synCphi (Class.cv (alphaDummy041 A)))
      (synCsn (synC0c)))))))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_ccompl]
  rw [fv_class_cab]
  with_reducible rw [Finset.mem_erase]
  constructor
  · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0042 A) 0))
  · rw [fv_syn_wrex]
    with_reducible rw [Finset.mem_union]
    left
    with_reducible rw [Finset.mem_erase]
    constructor
    · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0042 A) 1))
    · rw [fv_class_cv]
      exact Finset.mem_singleton_self _

theorem support_mem_0044 (x y : Var) : y ∈ (((Class.cv y)).fv ∪ ((Class.cv x)).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0045 (x y : Var) :
    y ∈ (((synCcompl (Class.cab (alphaDummy042 x y) (synWrex (alphaDummy043 x y) (Class.cv y)
      (Wff.classEq (Class.cv (alphaDummy042 x y)) (synCphi (Class.cv (alphaDummy043 x y)))))))).fv ∪
      ((synCcompl (Class.cab (alphaDummy042 x y) (synWrex (alphaDummy043 x y) (Class.cv x)
      (Wff.classEq (Class.cv (alphaDummy042 x y)) (synCun (synCphi (Class.cv (alphaDummy043 x y)))
      (synCsn (synC0c)))))))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_ccompl]
  rw [fv_class_cab]
  with_reducible rw [Finset.mem_erase]
  constructor
  · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0044 x y) 0))
  · rw [fv_syn_wrex]
    with_reducible rw [Finset.mem_union]
    left
    with_reducible rw [Finset.mem_erase]
    constructor
    · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0044 x y) 1))
    · rw [fv_class_cv]
      exact Finset.mem_singleton_self _

theorem support_mem_0046 (A : Class) :
    (alphaDummy001 A) ∈ (((Class.cab (alphaDummy040 A) (synWrex (alphaDummy041 A)
      (Class.cv (alphaDummy001 A)) (Wff.classEq (Class.cv (alphaDummy040 A))
      (synCphi (Class.cv (alphaDummy041 A))))))).fv ∪ ((Class.cab (alphaDummy040 A)
      (synWrex (alphaDummy041 A) (Class.cv (alphaDummy001 A))
      (Wff.classEq (Class.cv (alphaDummy040 A)) (synCphi (Class.cv (alphaDummy041 A))))))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cab]
  with_reducible rw [Finset.mem_erase]
  constructor
  · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0042 A) 0))
  · rw [fv_syn_wrex]
    with_reducible rw [Finset.mem_union]
    left
    with_reducible rw [Finset.mem_erase]
    constructor
    · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0042 A) 1))
    · rw [fv_class_cv]
      exact Finset.mem_singleton_self _

theorem support_mem_0047 (x y : Var) :
    y ∈ (((Class.cab (alphaDummy042 x y) (synWrex (alphaDummy043 x y) (Class.cv y)
      (Wff.classEq (Class.cv (alphaDummy042 x y)) (synCphi (Class.cv (alphaDummy043 x y))))))).fv ∪
      ((Class.cab (alphaDummy042 x y) (synWrex (alphaDummy043 x y) (Class.cv y)
      (Wff.classEq (Class.cv (alphaDummy042 x y)) (synCphi (Class.cv (alphaDummy043 x y))))))).fv)
      := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cab]
  with_reducible rw [Finset.mem_erase]
  constructor
  · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0044 x y) 0))
  · rw [fv_syn_wrex]
    with_reducible rw [Finset.mem_union]
    left
    with_reducible rw [Finset.mem_erase]
    constructor
    · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0044 x y) 1))
    · rw [fv_class_cv]
      exact Finset.mem_singleton_self _

theorem support_mem_0048 (A : Class) : (alphaDummy041 A) ∈ (((Class.cv (alphaDummy041 A))).fv) := by
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0049 (x y : Var) :
    (alphaDummy043 x y) ∈ (((Class.cv (alphaDummy043 x y))).fv) := by
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0050 (A : Class) :
    (alphaDummy048 A) ∈ (((Wff.classMem (Class.cv (alphaDummy048 A)) (synCnnc))).fv ∪
      ((synCplc (Class.cv (alphaDummy048 A)) (synC1c))).fv ∪ ((Class.cv (alphaDummy048 A))).fv) :=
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

theorem support_mem_0051 (x y : Var) :
    (alphaDummy050 x y) ∈ (((Wff.classMem (Class.cv (alphaDummy050 x y)) (synCnnc))).fv ∪
      ((synCplc (Class.cv (alphaDummy050 x y)) (synC1c))).fv ∪ ((Class.cv (alphaDummy050 x y))).fv)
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

theorem support_mem_0052 (A : Class) :
    (alphaDummy048 A) ∈ (((Class.cv (alphaDummy048 A))).fv ∪ ((synC1c)).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0053 (x y : Var) :
    (alphaDummy050 x y) ∈ (((Class.cv (alphaDummy050 x y))).fv ∪ ((synC1c)).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0054 (A : Class) :
    (alphaDummy055 A) ∈ (((synCnin (Class.cv (alphaDummy055 A)) (Class.cv (alphaDummy056 A)))).fv ∪
      ((synCnin (Class.cv (alphaDummy055 A)) (Class.cv (alphaDummy056 A)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_cnin]
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0055 (x y : Var) :
    (alphaDummy058 x y) ∈ (((synCnin (Class.cv (alphaDummy058 x y))
      (Class.cv (alphaDummy059 x y)))).fv ∪ ((synCnin (Class.cv (alphaDummy058 x y))
      (Class.cv (alphaDummy059 x y)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_cnin]
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0056 (A : Class) :
    (alphaDummy055 A) ∈ (((Class.cv (alphaDummy055 A))).fv ∪ ((Class.cv (alphaDummy056 A))).fv) :=
  by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0057 (x y : Var) :
    (alphaDummy058 x y) ∈ (((Class.cv (alphaDummy058 x y))).fv ∪
      ((Class.cv (alphaDummy059 x y))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0058 (A : Class) :
    (alphaDummy056 A) ∈ (((synCnin (Class.cv (alphaDummy055 A)) (Class.cv (alphaDummy056 A)))).fv ∪
      ((synCnin (Class.cv (alphaDummy055 A)) (Class.cv (alphaDummy056 A)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_cnin]
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0059 (x y : Var) :
    (alphaDummy059 x y) ∈ (((synCnin (Class.cv (alphaDummy058 x y))
      (Class.cv (alphaDummy059 x y)))).fv ∪ ((synCnin (Class.cv (alphaDummy058 x y))
      (Class.cv (alphaDummy059 x y)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_cnin]
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0060 (A : Class) :
    (alphaDummy056 A) ∈ (((Class.cv (alphaDummy055 A))).fv ∪ ((Class.cv (alphaDummy056 A))).fv) :=
  by
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0061 (x y : Var) :
    (alphaDummy059 x y) ∈ (((Class.cv (alphaDummy058 x y))).fv ∪
      ((Class.cv (alphaDummy059 x y))).fv) := by
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0062 (A : Class) :
    (alphaDummy055 A) ∈ (((synCcompl (Class.cv (alphaDummy055 A)))).fv ∪
      ((synCcompl (Class.cv (alphaDummy056 A)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_ccompl]
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0063 (x y : Var) :
    (alphaDummy058 x y) ∈ (((synCcompl (Class.cv (alphaDummy058 x y)))).fv ∪
      ((synCcompl (Class.cv (alphaDummy059 x y)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_ccompl]
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0064 (A : Class) :
    (alphaDummy055 A) ∈ (((Class.cv (alphaDummy055 A))).fv ∪ ((Class.cv (alphaDummy055 A))).fv) :=
  by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0065 (x y : Var) :
    (alphaDummy058 x y) ∈ (((Class.cv (alphaDummy058 x y))).fv ∪
      ((Class.cv (alphaDummy058 x y))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0066 (A : Class) :
    (alphaDummy056 A) ∈ (((synCcompl (Class.cv (alphaDummy055 A)))).fv ∪
      ((synCcompl (Class.cv (alphaDummy056 A)))).fv) := by
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_syn_ccompl]
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0067 (x y : Var) :
    (alphaDummy059 x y) ∈ (((synCcompl (Class.cv (alphaDummy058 x y)))).fv ∪
      ((synCcompl (Class.cv (alphaDummy059 x y)))).fv) := by
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_syn_ccompl]
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0068 (A : Class) :
    (alphaDummy056 A) ∈ (((Class.cv (alphaDummy056 A))).fv ∪ ((Class.cv (alphaDummy056 A))).fv) :=
  by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0069 (x y : Var) :
    (alphaDummy059 x y) ∈ (((Class.cv (alphaDummy059 x y))).fv ∪
      ((Class.cv (alphaDummy059 x y))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0070 (A : Class) :
    (alphaDummy000 A) ∈ (((Class.cv (alphaDummy001 A))).fv ∪ ((Class.cv (alphaDummy000 A))).fv) :=
  by
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0071 (A : Class) :
    (alphaDummy000 A) ∈ (((synCcompl (Class.cab (alphaDummy040 A) (synWrex (alphaDummy041 A)
      (Class.cv (alphaDummy001 A)) (Wff.classEq (Class.cv (alphaDummy040 A))
      (synCphi (Class.cv (alphaDummy041 A)))))))).fv ∪ ((synCcompl (Class.cab (alphaDummy040 A)
      (synWrex (alphaDummy041 A) (Class.cv (alphaDummy000 A))
      (Wff.classEq (Class.cv (alphaDummy040 A)) (synCun (synCphi (Class.cv (alphaDummy041 A)))
      (synCsn (synC0c)))))))).fv) := by
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_syn_ccompl]
  rw [fv_class_cab]
  with_reducible rw [Finset.mem_erase]
  constructor
  · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0070 A) 0))
  · rw [fv_syn_wrex]
    with_reducible rw [Finset.mem_union]
    left
    with_reducible rw [Finset.mem_erase]
    constructor
    · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0070 A) 1))
    · rw [fv_class_cv]
      exact Finset.mem_singleton_self _

theorem support_mem_0072 (x y : Var) : x ∈ (((Class.cv y)).fv ∪ ((Class.cv x)).fv) := by
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0073 (x y : Var) :
    x ∈ (((synCcompl (Class.cab (alphaDummy042 x y) (synWrex (alphaDummy043 x y) (Class.cv y)
      (Wff.classEq (Class.cv (alphaDummy042 x y)) (synCphi (Class.cv (alphaDummy043 x y)))))))).fv ∪
      ((synCcompl (Class.cab (alphaDummy042 x y) (synWrex (alphaDummy043 x y) (Class.cv x)
      (Wff.classEq (Class.cv (alphaDummy042 x y)) (synCun (synCphi (Class.cv (alphaDummy043 x y)))
      (synCsn (synC0c)))))))).fv) := by
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_syn_ccompl]
  rw [fv_class_cab]
  with_reducible rw [Finset.mem_erase]
  constructor
  · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0072 x y) 0))
  · rw [fv_syn_wrex]
    with_reducible rw [Finset.mem_union]
    left
    with_reducible rw [Finset.mem_erase]
    constructor
    · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0072 x y) 1))
    · rw [fv_class_cv]
      exact Finset.mem_singleton_self _

theorem support_mem_0074 (A : Class) :
    (alphaDummy000 A) ∈ (((Class.cab (alphaDummy040 A) (synWrex (alphaDummy041 A)
      (Class.cv (alphaDummy000 A)) (Wff.classEq (Class.cv (alphaDummy040 A))
      (synCun (synCphi (Class.cv (alphaDummy041 A))) (synCsn (synC0c))))))).fv ∪
      ((Class.cab (alphaDummy040 A) (synWrex (alphaDummy041 A) (Class.cv (alphaDummy000 A))
      (Wff.classEq (Class.cv (alphaDummy040 A)) (synCun (synCphi (Class.cv (alphaDummy041 A)))
      (synCsn (synC0c))))))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cab]
  with_reducible rw [Finset.mem_erase]
  constructor
  · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0070 A) 0))
  · rw [fv_syn_wrex]
    with_reducible rw [Finset.mem_union]
    left
    with_reducible rw [Finset.mem_erase]
    constructor
    · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0070 A) 1))
    · rw [fv_class_cv]
      exact Finset.mem_singleton_self _

theorem support_mem_0075 (x y : Var) :
    x ∈ (((Class.cab (alphaDummy042 x y) (synWrex (alphaDummy043 x y) (Class.cv x)
      (Wff.classEq (Class.cv (alphaDummy042 x y)) (synCun (synCphi (Class.cv (alphaDummy043 x y)))
      (synCsn (synC0c))))))).fv ∪ ((Class.cab (alphaDummy042 x y) (synWrex (alphaDummy043 x y)
      (Class.cv x) (Wff.classEq (Class.cv (alphaDummy042 x y))
      (synCun (synCphi (Class.cv (alphaDummy043 x y))) (synCsn (synC0c))))))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cab]
  with_reducible rw [Finset.mem_erase]
  constructor
  · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0072 x y) 0))
  · rw [fv_syn_wrex]
    with_reducible rw [Finset.mem_union]
    left
    with_reducible rw [Finset.mem_erase]
    constructor
    · exact (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0072 x y) 1))
    · rw [fv_class_cv]
      exact Finset.mem_singleton_self _

theorem support_mem_0076 (A : Class) :
    (alphaDummy041 A) ∈ (((synCcompl (synCphi (Class.cv (alphaDummy041 A))))).fv ∪
      ((synCcompl (synCsn (synC0c)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_ccompl]
  rw [fv_syn_cphi]
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0077 (x y : Var) :
    (alphaDummy043 x y) ∈ (((synCcompl (synCphi (Class.cv (alphaDummy043 x y))))).fv ∪
      ((synCcompl (synCsn (synC0c)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_ccompl]
  rw [fv_syn_cphi]
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0078 (A : Class) :
    (alphaDummy041 A) ∈ (((synCphi (Class.cv (alphaDummy041 A)))).fv ∪
      ((synCphi (Class.cv (alphaDummy041 A)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_cphi]
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0079 (x y : Var) :
    (alphaDummy043 x y) ∈ (((synCphi (Class.cv (alphaDummy043 x y)))).fv ∪
      ((synCphi (Class.cv (alphaDummy043 x y)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_cphi]
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem wpp_notmem_0000 (A : Class) : (alphaDummy002 A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0001 (x y : Var) (A : Class) : (alphaDummy003 x y A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0002 (A : Class) : (alphaDummy000 A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0003 (x : Var) : x ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0004 (A : Class) : (alphaDummy001 A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0005 (y : Var) : y ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0006 (A : Class) : (alphaDummy008 A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0007 (x y : Var) : (alphaDummy009 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0008 (A : Class) : (alphaDummy010 A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0009 (x y : Var) : (alphaDummy011 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0010 (A : Class) : (alphaDummy004 A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0011 (x y : Var) : (alphaDummy006 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0012 (A : Class) : (alphaDummy005 A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0013 (x y : Var) : (alphaDummy007 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0014 (A : Class) : (alphaDummy013 A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0015 (x y : Var) : (alphaDummy015 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0016 (A : Class) : (alphaDummy012 A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0017 (x y : Var) : (alphaDummy014 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0018 (A : Class) : (alphaDummy016 A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0019 (x y : Var) : (alphaDummy017 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0020 (A : Class) : (alphaDummy018 A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0021 (x y : Var) : (alphaDummy021 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0022 (A : Class) : (alphaDummy019 A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0023 (x y : Var) : (alphaDummy022 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0024 (A : Class) : (alphaDummy020 A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0025 (x y : Var) : (alphaDummy023 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0000` used by `nominalDfCnv`. -/
@[expose]
noncomputable def wppRefl0000 (x y : Var) (A : Class) :
    TReflOn [((alphaDummy020 A), (alphaDummy023 x y)), ((alphaDummy019 A), (alphaDummy022 x y)),
      ((alphaDummy018 A), (alphaDummy021 x y)), ((alphaDummy016 A), (alphaDummy017 x y)),
      ((alphaDummy012 A), (alphaDummy014 x y)), ((alphaDummy013 A), (alphaDummy015 x y)),
      ((alphaDummy005 A), (alphaDummy007 x y)), ((alphaDummy004 A), (alphaDummy006 x y)),
      ((alphaDummy010 A), (alphaDummy011 x y)), ((alphaDummy008 A), (alphaDummy009 x y)),
      ((alphaDummy001 A), y), ((alphaDummy000 A), x), ((alphaDummy002 A), (alphaDummy003 x y A))]
      ((synC1c)).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0024 A)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0025 x y)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0022 A)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0023 x y)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0020 A)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0021 x y)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0018 A)) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0019 x y)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0016 A)) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0017 x y)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => ((wpp_notmem_0014 A)) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0015 x y)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => ((wpp_notmem_0012 A)) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0013 x y)) (h_eq ▸ hu))
                  (TAlphaVar.there (fun h_eq => ((wpp_notmem_0010 A)) (h_eq ▸ hu))
                    (fun h_eq => ((wpp_notmem_0011 x y)) (h_eq ▸ hu))
                    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0008 A)) (h_eq ▸ hu))
                      (fun h_eq => ((wpp_notmem_0009 x y)) (h_eq ▸ hu))
                      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0006 A)) (h_eq ▸ hu))
                        (fun h_eq => ((wpp_notmem_0007 x y)) (h_eq ▸ hu))
                        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0004 A)) (h_eq ▸ hu))
                          (fun h_eq => ((wpp_notmem_0005 y)) (h_eq ▸ hu))
                          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0002 A)) (h_eq ▸ hu))
                            (fun h_eq => ((wpp_notmem_0003 x)) (h_eq ▸ hu))
                            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0000 A)) (h_eq ▸ hu))
                              (fun h_eq => ((wpp_notmem_0001 x y A)) (h_eq ▸ hu))
                              (TAlphaVar.free (by simp) (by simp)))))))))))))))

theorem wpp_notmem_0026 (A : Class) : (alphaDummy002 A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0027 (x y : Var) (A : Class) : (alphaDummy003 x y A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0028 (A : Class) : (alphaDummy000 A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0029 (x : Var) : x ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0030 (A : Class) : (alphaDummy001 A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0031 (y : Var) : y ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0032 (A : Class) : (alphaDummy008 A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0033 (x y : Var) : (alphaDummy009 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0034 (A : Class) : (alphaDummy010 A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0035 (x y : Var) : (alphaDummy011 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0036 (A : Class) : (alphaDummy004 A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0037 (x y : Var) : (alphaDummy006 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0038 (A : Class) : (alphaDummy005 A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0039 (x y : Var) : (alphaDummy007 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0040 (A : Class) : (alphaDummy013 A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0041 (x y : Var) : (alphaDummy015 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0042 (A : Class) : (alphaDummy012 A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0043 (x y : Var) : (alphaDummy014 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0044 (A : Class) : (alphaDummy016 A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0045 (x y : Var) : (alphaDummy017 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0046 (A : Class) : (alphaDummy018 A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0047 (x y : Var) : (alphaDummy021 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0048 (A : Class) : (alphaDummy019 A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0049 (x y : Var) : (alphaDummy022 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0050 (A : Class) : (alphaDummy020 A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0051 (x y : Var) : (alphaDummy023 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0001` used by `nominalDfCnv`. -/
@[expose]
noncomputable def wppRefl0001 (x y : Var) (A : Class) :
    TReflOn [((alphaDummy020 A), (alphaDummy023 x y)), ((alphaDummy019 A), (alphaDummy022 x y)),
      ((alphaDummy018 A), (alphaDummy021 x y)), ((alphaDummy016 A), (alphaDummy017 x y)),
      ((alphaDummy012 A), (alphaDummy014 x y)), ((alphaDummy013 A), (alphaDummy015 x y)),
      ((alphaDummy005 A), (alphaDummy007 x y)), ((alphaDummy004 A), (alphaDummy006 x y)),
      ((alphaDummy010 A), (alphaDummy011 x y)), ((alphaDummy008 A), (alphaDummy009 x y)),
      ((alphaDummy001 A), y), ((alphaDummy000 A), x), ((alphaDummy002 A), (alphaDummy003 x y A))]
      ((synC0)).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0050 A)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0051 x y)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0048 A)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0049 x y)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0046 A)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0047 x y)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0044 A)) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0045 x y)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0042 A)) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0043 x y)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => ((wpp_notmem_0040 A)) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0041 x y)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => ((wpp_notmem_0038 A)) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0039 x y)) (h_eq ▸ hu))
                  (TAlphaVar.there (fun h_eq => ((wpp_notmem_0036 A)) (h_eq ▸ hu))
                    (fun h_eq => ((wpp_notmem_0037 x y)) (h_eq ▸ hu))
                    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0034 A)) (h_eq ▸ hu))
                      (fun h_eq => ((wpp_notmem_0035 x y)) (h_eq ▸ hu))
                      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0032 A)) (h_eq ▸ hu))
                        (fun h_eq => ((wpp_notmem_0033 x y)) (h_eq ▸ hu))
                        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0030 A)) (h_eq ▸ hu))
                          (fun h_eq => ((wpp_notmem_0031 y)) (h_eq ▸ hu))
                          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0028 A)) (h_eq ▸ hu))
                            (fun h_eq => ((wpp_notmem_0029 x)) (h_eq ▸ hu))
                            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0026 A)) (h_eq ▸ hu))
                              (fun h_eq => ((wpp_notmem_0027 x y A)) (h_eq ▸ hu))
                              (TAlphaVar.free (by simp) (by simp)))))))))))))))

/-- Alpha certificate `splitAlpha0000` used by `nominalDfCnv`. -/
@[expose]
noncomputable def splitAlpha0000 (x y : Var) (A : Class) :
    TAlphaWff [((alphaDummy020 A), (alphaDummy023 x y)), ((alphaDummy019 A), (alphaDummy022 x y)),
      ((alphaDummy018 A), (alphaDummy021 x y)), ((alphaDummy016 A), (alphaDummy017 x y)),
      ((alphaDummy012 A), (alphaDummy014 x y)), ((alphaDummy013 A), (alphaDummy015 x y)),
      ((alphaDummy005 A), (alphaDummy007 x y)), ((alphaDummy004 A), (alphaDummy006 x y)),
      ((alphaDummy010 A), (alphaDummy011 x y)), ((alphaDummy008 A), (alphaDummy009 x y)),
      ((alphaDummy001 A), y), ((alphaDummy000 A), x), ((alphaDummy002 A), (alphaDummy003 x y A))]
      (Wff.imp (Wff.classEq (synCin (Class.cv (alphaDummy019 A)) (Class.cv (alphaDummy020 A)))
      (synC0)) (Wff.neg (Wff.classEq (Class.cv (alphaDummy018 A))
      (synCun (Class.cv (alphaDummy019 A)) (Class.cv (alphaDummy020 A))))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (alphaDummy022 x y)) (Class.cv (alphaDummy023 x y)))
      (synC0)) (Wff.neg (Wff.classEq (Class.cv (alphaDummy021 x y))
      (synCun (Class.cv (alphaDummy022 x y)) (Class.cv (alphaDummy023 x y)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0018 A) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0019 x y) 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0016 A) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0017 x y) 0)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (alphaDummy012 A))).fv ∪ ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (alphaDummy014 x y))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0022 A) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0023 x y) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0020 A) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0021 x y) 0)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.neg <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy012 A))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy014 x y))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy012 A))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy014 x y))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0026 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0027 x y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0024 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0025 x y) 0)) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy012 A))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy014 x y))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0030 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0031 x y) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0028 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0029 x y) 0)) <| TAlphaVar.here _ _ _

theorem wpp_notmem_0052 (A : Class) : (alphaDummy002 A) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0053 (x y : Var) (A : Class) : (alphaDummy003 x y A) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0054 (A : Class) : (alphaDummy000 A) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0055 (x : Var) : x ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0056 (A : Class) : (alphaDummy001 A) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0057 (y : Var) : y ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0058 (A : Class) : (alphaDummy008 A) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0059 (x y : Var) : (alphaDummy009 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0060 (A : Class) : (alphaDummy010 A) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0061 (x y : Var) : (alphaDummy011 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0062 (A : Class) : (alphaDummy004 A) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0063 (x y : Var) : (alphaDummy006 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0064 (A : Class) : (alphaDummy005 A) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0065 (x y : Var) : (alphaDummy007 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0066 (A : Class) : (alphaDummy013 A) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0067 (x y : Var) : (alphaDummy015 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0068 (A : Class) : (alphaDummy012 A) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0069 (x y : Var) : (alphaDummy014 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0070 (A : Class) : (alphaDummy016 A) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0071 (x y : Var) : (alphaDummy017 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0002` used by `nominalDfCnv`. -/
@[expose]
noncomputable def wppRefl0002 (x y : Var) (A : Class) :
    TReflOn [((alphaDummy016 A), (alphaDummy017 x y)), ((alphaDummy012 A), (alphaDummy014 x y)),
      ((alphaDummy013 A), (alphaDummy015 x y)), ((alphaDummy005 A), (alphaDummy007 x y)),
      ((alphaDummy004 A), (alphaDummy006 x y)), ((alphaDummy010 A), (alphaDummy011 x y)),
      ((alphaDummy008 A), (alphaDummy009 x y)), ((alphaDummy001 A), y), ((alphaDummy000 A), x),
      ((alphaDummy002 A), (alphaDummy003 x y A))] ((synCnnc)).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0070 A)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0071 x y)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0068 A)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0069 x y)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0066 A)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0067 x y)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0064 A)) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0065 x y)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0062 A)) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0063 x y)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => ((wpp_notmem_0060 A)) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0061 x y)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => ((wpp_notmem_0058 A)) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0059 x y)) (h_eq ▸ hu))
                  (TAlphaVar.there (fun h_eq => ((wpp_notmem_0056 A)) (h_eq ▸ hu))
                    (fun h_eq => ((wpp_notmem_0057 y)) (h_eq ▸ hu))
                    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0054 A)) (h_eq ▸ hu))
                      (fun h_eq => ((wpp_notmem_0055 x)) (h_eq ▸ hu))
                      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0052 A)) (h_eq ▸ hu))
                        (fun h_eq => ((wpp_notmem_0053 x y A)) (h_eq ▸ hu))
                        (TAlphaVar.free (by simp) (by simp))))))))))))

/-- Alpha certificate `splitAlpha0001` used by `nominalDfCnv`. -/
@[expose]
noncomputable def splitAlpha0001 (x y : Var) (A : Class) (dv_x_y : x ≠ y) :
    TAlphaWff [((alphaDummy005 A), (alphaDummy007 x y)), ((alphaDummy004 A), (alphaDummy006 x y)),
      ((alphaDummy010 A), (alphaDummy011 x y)), ((alphaDummy008 A), (alphaDummy009 x y)),
      ((alphaDummy001 A), y), ((alphaDummy000 A), x), ((alphaDummy002 A), (alphaDummy003 x y A))]
      (Wff.imp (Wff.classMem (Class.cv (alphaDummy005 A)) (Class.cv (alphaDummy000 A)))
      (Wff.neg (Wff.classEq (Class.cv (alphaDummy004 A)) (synCphi (Class.cv (alphaDummy005 A))))))
      (Wff.imp (Wff.classMem (Class.cv (alphaDummy007 x y)) (Class.cv x))
      (Wff.neg (Wff.classEq (Class.cv (alphaDummy006 x y))
      (synCphi (Class.cv (alphaDummy007 x y)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0004 A) 1))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0006 x y) 1)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0004 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0006 x y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0008 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0009 x y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0005 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0007 x y) 0)) <|
      TAlphaVar.there (freshVar_injective ((A).fv) (by decide)) dv_x_y (TAlphaVar.here _ _ _)) <|
  TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy000 A))).fv ∪ ((Class.cv (alphaDummy001 A))).fv)
            (by decide))
        (freshVar_injective (((Class.cv x)).fv ∪ ((Class.cv y)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0010 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0011 x y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0010 A) 1))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0011 x y) 1)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy005 A))).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy007 x y))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0014 A) 1))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0015 x y) 1)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0014 A) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0015 x y) 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0012 A) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 x y) 0)) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <|
          TAlphaWff.neg (splitAlpha0000 x y A)) <| TAlphaWff.classMem
        (TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0012 A) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 x y) 0)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0012 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 x y) 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0012 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 x y) 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])

theorem wpp_notmem_0072 (A : Class) : (alphaDummy034 A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0073 (x y : Var) : (alphaDummy035 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0074 (A : Class) : (alphaDummy036 A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0075 (x y : Var) : (alphaDummy037 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0076 (A : Class) : (alphaDummy038 A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0077 (x y : Var) : (alphaDummy039 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0003` used by `nominalDfCnv`. -/
@[expose]
noncomputable def wppRefl0003 (x y : Var) (A : Class) :
    TReflOn [((alphaDummy020 A), (alphaDummy023 x y)), ((alphaDummy019 A), (alphaDummy022 x y)),
      ((alphaDummy018 A), (alphaDummy021 x y)), ((alphaDummy016 A), (alphaDummy017 x y)),
      ((alphaDummy012 A), (alphaDummy014 x y)), ((alphaDummy013 A), (alphaDummy015 x y)),
      ((alphaDummy038 A), (alphaDummy039 x y)), ((alphaDummy036 A), (alphaDummy037 x y)),
      ((alphaDummy005 A), (alphaDummy007 x y)), ((alphaDummy004 A), (alphaDummy006 x y)),
      ((alphaDummy034 A), (alphaDummy035 x y)), ((alphaDummy008 A), (alphaDummy009 x y)),
      ((alphaDummy001 A), y), ((alphaDummy000 A), x), ((alphaDummy002 A), (alphaDummy003 x y A))]
      ((synC1c)).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0024 A)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0025 x y)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0022 A)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0023 x y)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0020 A)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0021 x y)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0018 A)) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0019 x y)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0016 A)) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0017 x y)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => ((wpp_notmem_0014 A)) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0015 x y)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => ((wpp_notmem_0076 A)) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0077 x y)) (h_eq ▸ hu))
                  (TAlphaVar.there (fun h_eq => ((wpp_notmem_0074 A)) (h_eq ▸ hu))
                    (fun h_eq => ((wpp_notmem_0075 x y)) (h_eq ▸ hu))
                    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0012 A)) (h_eq ▸ hu))
                      (fun h_eq => ((wpp_notmem_0013 x y)) (h_eq ▸ hu))
                      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0010 A)) (h_eq ▸ hu))
                        (fun h_eq => ((wpp_notmem_0011 x y)) (h_eq ▸ hu))
                        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0072 A)) (h_eq ▸ hu))
                          (fun h_eq => ((wpp_notmem_0073 x y)) (h_eq ▸ hu))
                          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0006 A)) (h_eq ▸ hu))
                            (fun h_eq => ((wpp_notmem_0007 x y)) (h_eq ▸ hu))
                            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0004 A)) (h_eq ▸ hu))
                              (fun h_eq => ((wpp_notmem_0005 y)) (h_eq ▸ hu)) (TAlphaVar.there
                                (fun h_eq => ((wpp_notmem_0002 A)) (h_eq ▸ hu))
                                (fun h_eq => ((wpp_notmem_0003 x)) (h_eq ▸ hu)) (TAlphaVar.there
                                  (fun h_eq => ((wpp_notmem_0000 A)) (h_eq ▸ hu))
                                  (fun h_eq => ((wpp_notmem_0001 x y A)) (h_eq ▸ hu))
                                  (TAlphaVar.free (by simp) (by simp)))))))))))))))))

theorem wpp_notmem_0078 (A : Class) : (alphaDummy034 A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0079 (x y : Var) : (alphaDummy035 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0080 (A : Class) : (alphaDummy036 A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0081 (x y : Var) : (alphaDummy037 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0082 (A : Class) : (alphaDummy038 A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0083 (x y : Var) : (alphaDummy039 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0004` used by `nominalDfCnv`. -/
@[expose]
noncomputable def wppRefl0004 (x y : Var) (A : Class) :
    TReflOn [((alphaDummy020 A), (alphaDummy023 x y)), ((alphaDummy019 A), (alphaDummy022 x y)),
      ((alphaDummy018 A), (alphaDummy021 x y)), ((alphaDummy016 A), (alphaDummy017 x y)),
      ((alphaDummy012 A), (alphaDummy014 x y)), ((alphaDummy013 A), (alphaDummy015 x y)),
      ((alphaDummy038 A), (alphaDummy039 x y)), ((alphaDummy036 A), (alphaDummy037 x y)),
      ((alphaDummy005 A), (alphaDummy007 x y)), ((alphaDummy004 A), (alphaDummy006 x y)),
      ((alphaDummy034 A), (alphaDummy035 x y)), ((alphaDummy008 A), (alphaDummy009 x y)),
      ((alphaDummy001 A), y), ((alphaDummy000 A), x), ((alphaDummy002 A), (alphaDummy003 x y A))]
      ((synC0)).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0050 A)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0051 x y)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0048 A)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0049 x y)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0046 A)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0047 x y)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0044 A)) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0045 x y)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0042 A)) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0043 x y)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => ((wpp_notmem_0040 A)) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0041 x y)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => ((wpp_notmem_0082 A)) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0083 x y)) (h_eq ▸ hu))
                  (TAlphaVar.there (fun h_eq => ((wpp_notmem_0080 A)) (h_eq ▸ hu))
                    (fun h_eq => ((wpp_notmem_0081 x y)) (h_eq ▸ hu))
                    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0038 A)) (h_eq ▸ hu))
                      (fun h_eq => ((wpp_notmem_0039 x y)) (h_eq ▸ hu))
                      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0036 A)) (h_eq ▸ hu))
                        (fun h_eq => ((wpp_notmem_0037 x y)) (h_eq ▸ hu))
                        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0078 A)) (h_eq ▸ hu))
                          (fun h_eq => ((wpp_notmem_0079 x y)) (h_eq ▸ hu))
                          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0032 A)) (h_eq ▸ hu))
                            (fun h_eq => ((wpp_notmem_0033 x y)) (h_eq ▸ hu))
                            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0030 A)) (h_eq ▸ hu))
                              (fun h_eq => ((wpp_notmem_0031 y)) (h_eq ▸ hu)) (TAlphaVar.there
                                (fun h_eq => ((wpp_notmem_0028 A)) (h_eq ▸ hu))
                                (fun h_eq => ((wpp_notmem_0029 x)) (h_eq ▸ hu)) (TAlphaVar.there
                                  (fun h_eq => ((wpp_notmem_0026 A)) (h_eq ▸ hu))
                                  (fun h_eq => ((wpp_notmem_0027 x y A)) (h_eq ▸ hu))
                                  (TAlphaVar.free (by simp) (by simp)))))))))))))))))

/-- Alpha certificate `splitAlpha0002` used by `nominalDfCnv`. -/
@[expose]
noncomputable def splitAlpha0002 (x y : Var) (A : Class) :
    TAlphaWff [((alphaDummy020 A), (alphaDummy023 x y)), ((alphaDummy019 A), (alphaDummy022 x y)),
      ((alphaDummy018 A), (alphaDummy021 x y)), ((alphaDummy016 A), (alphaDummy017 x y)),
      ((alphaDummy012 A), (alphaDummy014 x y)), ((alphaDummy013 A), (alphaDummy015 x y)),
      ((alphaDummy038 A), (alphaDummy039 x y)), ((alphaDummy036 A), (alphaDummy037 x y)),
      ((alphaDummy005 A), (alphaDummy007 x y)), ((alphaDummy004 A), (alphaDummy006 x y)),
      ((alphaDummy034 A), (alphaDummy035 x y)), ((alphaDummy008 A), (alphaDummy009 x y)),
      ((alphaDummy001 A), y), ((alphaDummy000 A), x), ((alphaDummy002 A), (alphaDummy003 x y A))]
      (Wff.imp (Wff.classEq (synCin (Class.cv (alphaDummy019 A)) (Class.cv (alphaDummy020 A)))
      (synC0)) (Wff.neg (Wff.classEq (Class.cv (alphaDummy018 A))
      (synCun (Class.cv (alphaDummy019 A)) (Class.cv (alphaDummy020 A))))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (alphaDummy022 x y)) (Class.cv (alphaDummy023 x y)))
      (synC0)) (Wff.neg (Wff.classEq (Class.cv (alphaDummy021 x y))
      (synCun (Class.cv (alphaDummy022 x y)) (Class.cv (alphaDummy023 x y)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0018 A) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0019 x y) 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0016 A) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0017 x y) 0)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (alphaDummy012 A))).fv ∪ ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (alphaDummy014 x y))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0022 A) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0023 x y) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0020 A) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0021 x y) 0)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.neg <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy012 A))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy014 x y))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy012 A))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy014 x y))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0026 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0027 x y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0024 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0025 x y) 0)) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy012 A))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy014 x y))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0030 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0031 x y) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0028 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0029 x y) 0)) <| TAlphaVar.here _ _ _

theorem wpp_notmem_0084 (A : Class) : (alphaDummy034 A) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0085 (x y : Var) : (alphaDummy035 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0086 (A : Class) : (alphaDummy036 A) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0087 (x y : Var) : (alphaDummy037 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0088 (A : Class) : (alphaDummy038 A) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0089 (x y : Var) : (alphaDummy039 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0005` used by `nominalDfCnv`. -/
@[expose]
noncomputable def wppRefl0005 (x y : Var) (A : Class) :
    TReflOn [((alphaDummy016 A), (alphaDummy017 x y)), ((alphaDummy012 A), (alphaDummy014 x y)),
      ((alphaDummy013 A), (alphaDummy015 x y)), ((alphaDummy038 A), (alphaDummy039 x y)),
      ((alphaDummy036 A), (alphaDummy037 x y)), ((alphaDummy005 A), (alphaDummy007 x y)),
      ((alphaDummy004 A), (alphaDummy006 x y)), ((alphaDummy034 A), (alphaDummy035 x y)),
      ((alphaDummy008 A), (alphaDummy009 x y)), ((alphaDummy001 A), y), ((alphaDummy000 A), x),
      ((alphaDummy002 A), (alphaDummy003 x y A))] ((synCnnc)).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0070 A)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0071 x y)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0068 A)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0069 x y)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0066 A)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0067 x y)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0088 A)) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0089 x y)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0086 A)) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0087 x y)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => ((wpp_notmem_0064 A)) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0065 x y)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => ((wpp_notmem_0062 A)) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0063 x y)) (h_eq ▸ hu))
                  (TAlphaVar.there (fun h_eq => ((wpp_notmem_0084 A)) (h_eq ▸ hu))
                    (fun h_eq => ((wpp_notmem_0085 x y)) (h_eq ▸ hu))
                    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0058 A)) (h_eq ▸ hu))
                      (fun h_eq => ((wpp_notmem_0059 x y)) (h_eq ▸ hu))
                      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0056 A)) (h_eq ▸ hu))
                        (fun h_eq => ((wpp_notmem_0057 y)) (h_eq ▸ hu))
                        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0054 A)) (h_eq ▸ hu))
                          (fun h_eq => ((wpp_notmem_0055 x)) (h_eq ▸ hu))
                          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0052 A)) (h_eq ▸ hu))
                            (fun h_eq => ((wpp_notmem_0053 x y A)) (h_eq ▸ hu))
                            (TAlphaVar.free (by simp) (by simp))))))))))))))

/-- Alpha certificate `splitAlpha0003` used by `nominalDfCnv`. -/
@[expose]
noncomputable def splitAlpha0003 (x y : Var) (A : Class) :
    TAlphaWff [((alphaDummy038 A), (alphaDummy039 x y)), ((alphaDummy036 A), (alphaDummy037 x y)),
      ((alphaDummy005 A), (alphaDummy007 x y)), ((alphaDummy004 A), (alphaDummy006 x y)),
      ((alphaDummy034 A), (alphaDummy035 x y)), ((alphaDummy008 A), (alphaDummy009 x y)),
      ((alphaDummy001 A), y), ((alphaDummy000 A), x), ((alphaDummy002 A), (alphaDummy003 x y A))]
      (Wff.imp (Wff.classMem (Class.cv (alphaDummy038 A)) (synCphi (Class.cv (alphaDummy005 A))))
      (Wff.neg (Wff.classMem (Class.cv (alphaDummy038 A)) (synCphi (Class.cv (alphaDummy005 A))))))
      (Wff.imp (Wff.classMem (Class.cv (alphaDummy039 x y))
      (synCphi (Class.cv (alphaDummy007 x y))))
      (Wff.neg (Wff.classMem (Class.cv (alphaDummy039 x y))
      (synCphi (Class.cv (alphaDummy007 x y)))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0010 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0011 x y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0010 A) 1))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0011 x y) 1)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0040 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0041 x y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0038 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0039 x y) 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy005 A))).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy007 x y))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0014 A) 1))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0015 x y) 1)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0014 A) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0015 x y) 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0012 A) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 x y) 0)) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <|
          TAlphaWff.neg (splitAlpha0002 x y A)) <| TAlphaWff.classMem
        (TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0012 A) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 x y) 0)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0012 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 x y) 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0012 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 x y) 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])

theorem wpp_notmem_0090 (A : Class) : (alphaDummy002 A) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0091 (x y : Var) (A : Class) :
    (alphaDummy003 x y A) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0092 (A : Class) : (alphaDummy000 A) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0093 (x : Var) : x ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0094 (A : Class) : (alphaDummy001 A) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0095 (y : Var) : y ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0096 (A : Class) : (alphaDummy008 A) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0097 (x y : Var) : (alphaDummy009 x y) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0098 (A : Class) : (alphaDummy034 A) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0099 (x y : Var) : (alphaDummy035 x y) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0100 (A : Class) : (alphaDummy004 A) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0101 (x y : Var) : (alphaDummy006 x y) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0102 (A : Class) : (alphaDummy005 A) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0103 (x y : Var) : (alphaDummy007 x y) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0104 (A : Class) : (alphaDummy036 A) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0105 (x y : Var) : (alphaDummy037 x y) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0006` used by `nominalDfCnv`. -/
@[expose]
noncomputable def wppRefl0006 (x y : Var) (A : Class) :
    TReflOn [((alphaDummy036 A), (alphaDummy037 x y)), ((alphaDummy005 A), (alphaDummy007 x y)),
      ((alphaDummy004 A), (alphaDummy006 x y)), ((alphaDummy034 A), (alphaDummy035 x y)),
      ((alphaDummy008 A), (alphaDummy009 x y)), ((alphaDummy001 A), y), ((alphaDummy000 A), x),
      ((alphaDummy002 A), (alphaDummy003 x y A))] ((synCcompl (synCsn (synC0c)))).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0104 A)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0105 x y)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0102 A)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0103 x y)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0100 A)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0101 x y)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0098 A)) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0099 x y)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0096 A)) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0097 x y)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => ((wpp_notmem_0094 A)) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0095 y)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => ((wpp_notmem_0092 A)) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0093 x)) (h_eq ▸ hu))
                  (TAlphaVar.there (fun h_eq => ((wpp_notmem_0090 A)) (h_eq ▸ hu))
                    (fun h_eq => ((wpp_notmem_0091 x y A)) (h_eq ▸ hu))
                    (TAlphaVar.free (by simp) (by simp))))))))))

/-- Alpha certificate `splitAlpha0004` used by `nominalDfCnv`. -/
@[expose]
noncomputable def splitAlpha0004 (x y : Var) (A : Class) (dv_x_y : x ≠ y) :
    TAlphaWff [((alphaDummy001 A), y), ((alphaDummy000 A), x), ((alphaDummy002 A),
      (alphaDummy003 x y A))] (Wff.classEq (Class.cv (alphaDummy002 A))
      (synCop (Class.cv (alphaDummy000 A)) (Class.cv (alphaDummy001 A))))
      (Wff.classEq (Class.cv (alphaDummy003 x y A)) (synCop (Class.cv x) (Class.cv y))) :=
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (Ne.symm (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0002 A) 0)))
        (Ne.symm (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0003 x y A) 0))) <| TAlphaVar.there
        (Ne.symm (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0000 A) 0)))
        (Ne.symm (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0001 x y A) 0))) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex (TAlphaWff.neg (splitAlpha0001 x y A dv_x_y))) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conjSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0032 A) 1))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0034 x y) 1)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0032 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0034 x y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0036 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0037 x y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0033 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0035 x y) 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy000 A))).fv ∪ ((Class.cv (alphaDummy001 A))).fv)
            (by decide))
        (freshVar_injective (((Class.cv x)).fv ∪ ((Class.cv y)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg (TAlphaWff.neg (splitAlpha0003 x y A))) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])

theorem wpp_notmem_0106 (A : Class) : (alphaDummy044 A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0107 (x y : Var) : (alphaDummy045 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0108 (A : Class) : (alphaDummy046 A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0109 (x y : Var) : (alphaDummy047 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0110 (A : Class) : (alphaDummy040 A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0111 (x y : Var) : (alphaDummy042 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0112 (A : Class) : (alphaDummy041 A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0113 (x y : Var) : (alphaDummy043 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0114 (A : Class) : (alphaDummy049 A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0115 (x y : Var) : (alphaDummy051 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0116 (A : Class) : (alphaDummy048 A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0117 (x y : Var) : (alphaDummy050 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0118 (A : Class) : (alphaDummy052 A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0119 (x y : Var) : (alphaDummy053 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0120 (A : Class) : (alphaDummy054 A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0121 (x y : Var) : (alphaDummy057 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0122 (A : Class) : (alphaDummy055 A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0123 (x y : Var) : (alphaDummy058 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0124 (A : Class) : (alphaDummy056 A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0125 (x y : Var) : (alphaDummy059 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0007` used by `nominalDfCnv`. -/
@[expose]
noncomputable def wppRefl0007 (x y : Var) (A : Class) :
    TReflOn [((alphaDummy056 A), (alphaDummy059 x y)), ((alphaDummy055 A), (alphaDummy058 x y)),
      ((alphaDummy054 A), (alphaDummy057 x y)), ((alphaDummy052 A), (alphaDummy053 x y)),
      ((alphaDummy048 A), (alphaDummy050 x y)), ((alphaDummy049 A), (alphaDummy051 x y)),
      ((alphaDummy041 A), (alphaDummy043 x y)), ((alphaDummy040 A), (alphaDummy042 x y)),
      ((alphaDummy046 A), (alphaDummy047 x y)), ((alphaDummy044 A), (alphaDummy045 x y)),
      ((alphaDummy001 A), y), ((alphaDummy000 A), x), ((alphaDummy002 A), (alphaDummy003 x y A))]
      ((synC1c)).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0124 A)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0125 x y)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0122 A)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0123 x y)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0120 A)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0121 x y)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0118 A)) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0119 x y)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0116 A)) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0117 x y)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => ((wpp_notmem_0114 A)) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0115 x y)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => ((wpp_notmem_0112 A)) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0113 x y)) (h_eq ▸ hu))
                  (TAlphaVar.there (fun h_eq => ((wpp_notmem_0110 A)) (h_eq ▸ hu))
                    (fun h_eq => ((wpp_notmem_0111 x y)) (h_eq ▸ hu))
                    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0108 A)) (h_eq ▸ hu))
                      (fun h_eq => ((wpp_notmem_0109 x y)) (h_eq ▸ hu))
                      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0106 A)) (h_eq ▸ hu))
                        (fun h_eq => ((wpp_notmem_0107 x y)) (h_eq ▸ hu))
                        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0004 A)) (h_eq ▸ hu))
                          (fun h_eq => ((wpp_notmem_0005 y)) (h_eq ▸ hu))
                          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0002 A)) (h_eq ▸ hu))
                            (fun h_eq => ((wpp_notmem_0003 x)) (h_eq ▸ hu))
                            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0000 A)) (h_eq ▸ hu))
                              (fun h_eq => ((wpp_notmem_0001 x y A)) (h_eq ▸ hu))
                              (TAlphaVar.free (by simp) (by simp)))))))))))))))

theorem wpp_notmem_0126 (A : Class) : (alphaDummy044 A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0127 (x y : Var) : (alphaDummy045 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0128 (A : Class) : (alphaDummy046 A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0129 (x y : Var) : (alphaDummy047 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0130 (A : Class) : (alphaDummy040 A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0131 (x y : Var) : (alphaDummy042 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0132 (A : Class) : (alphaDummy041 A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0133 (x y : Var) : (alphaDummy043 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0134 (A : Class) : (alphaDummy049 A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0135 (x y : Var) : (alphaDummy051 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0136 (A : Class) : (alphaDummy048 A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0137 (x y : Var) : (alphaDummy050 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0138 (A : Class) : (alphaDummy052 A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0139 (x y : Var) : (alphaDummy053 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0140 (A : Class) : (alphaDummy054 A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0141 (x y : Var) : (alphaDummy057 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0142 (A : Class) : (alphaDummy055 A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0143 (x y : Var) : (alphaDummy058 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0144 (A : Class) : (alphaDummy056 A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0145 (x y : Var) : (alphaDummy059 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0008` used by `nominalDfCnv`. -/
@[expose]
noncomputable def wppRefl0008 (x y : Var) (A : Class) :
    TReflOn [((alphaDummy056 A), (alphaDummy059 x y)), ((alphaDummy055 A), (alphaDummy058 x y)),
      ((alphaDummy054 A), (alphaDummy057 x y)), ((alphaDummy052 A), (alphaDummy053 x y)),
      ((alphaDummy048 A), (alphaDummy050 x y)), ((alphaDummy049 A), (alphaDummy051 x y)),
      ((alphaDummy041 A), (alphaDummy043 x y)), ((alphaDummy040 A), (alphaDummy042 x y)),
      ((alphaDummy046 A), (alphaDummy047 x y)), ((alphaDummy044 A), (alphaDummy045 x y)),
      ((alphaDummy001 A), y), ((alphaDummy000 A), x), ((alphaDummy002 A), (alphaDummy003 x y A))]
      ((synC0)).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0144 A)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0145 x y)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0142 A)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0143 x y)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0140 A)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0141 x y)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0138 A)) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0139 x y)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0136 A)) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0137 x y)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => ((wpp_notmem_0134 A)) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0135 x y)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => ((wpp_notmem_0132 A)) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0133 x y)) (h_eq ▸ hu))
                  (TAlphaVar.there (fun h_eq => ((wpp_notmem_0130 A)) (h_eq ▸ hu))
                    (fun h_eq => ((wpp_notmem_0131 x y)) (h_eq ▸ hu))
                    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0128 A)) (h_eq ▸ hu))
                      (fun h_eq => ((wpp_notmem_0129 x y)) (h_eq ▸ hu))
                      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0126 A)) (h_eq ▸ hu))
                        (fun h_eq => ((wpp_notmem_0127 x y)) (h_eq ▸ hu))
                        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0030 A)) (h_eq ▸ hu))
                          (fun h_eq => ((wpp_notmem_0031 y)) (h_eq ▸ hu))
                          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0028 A)) (h_eq ▸ hu))
                            (fun h_eq => ((wpp_notmem_0029 x)) (h_eq ▸ hu))
                            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0026 A)) (h_eq ▸ hu))
                              (fun h_eq => ((wpp_notmem_0027 x y A)) (h_eq ▸ hu))
                              (TAlphaVar.free (by simp) (by simp)))))))))))))))

/-- Alpha certificate `splitAlpha0005` used by `nominalDfCnv`. -/
@[expose]
noncomputable def splitAlpha0005 (x y : Var) (A : Class) :
    TAlphaWff [((alphaDummy056 A), (alphaDummy059 x y)), ((alphaDummy055 A), (alphaDummy058 x y)),
      ((alphaDummy054 A), (alphaDummy057 x y)), ((alphaDummy052 A), (alphaDummy053 x y)),
      ((alphaDummy048 A), (alphaDummy050 x y)), ((alphaDummy049 A), (alphaDummy051 x y)),
      ((alphaDummy041 A), (alphaDummy043 x y)), ((alphaDummy040 A), (alphaDummy042 x y)),
      ((alphaDummy046 A), (alphaDummy047 x y)), ((alphaDummy044 A), (alphaDummy045 x y)),
      ((alphaDummy001 A), y), ((alphaDummy000 A), x), ((alphaDummy002 A), (alphaDummy003 x y A))]
      (Wff.imp (Wff.classEq (synCin (Class.cv (alphaDummy055 A)) (Class.cv (alphaDummy056 A)))
      (synC0)) (Wff.neg (Wff.classEq (Class.cv (alphaDummy054 A))
      (synCun (Class.cv (alphaDummy055 A)) (Class.cv (alphaDummy056 A))))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (alphaDummy058 x y)) (Class.cv (alphaDummy059 x y)))
      (synC0)) (Wff.neg (Wff.classEq (Class.cv (alphaDummy057 x y))
      (synCun (Class.cv (alphaDummy058 x y)) (Class.cv (alphaDummy059 x y)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0056 A) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0057 x y) 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0054 A) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0055 x y) 0)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (alphaDummy048 A))).fv ∪ ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (alphaDummy050 x y))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0060 A) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0061 x y) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0058 A) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0059 x y) 0)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.neg <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy048 A))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy050 x y))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy048 A))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy050 x y))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0064 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0065 x y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0062 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0063 x y) 0)) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy048 A))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy050 x y))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0068 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0069 x y) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0066 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0067 x y) 0)) <| TAlphaVar.here _ _ _

theorem wpp_notmem_0146 (A : Class) : (alphaDummy044 A) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0147 (x y : Var) : (alphaDummy045 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0148 (A : Class) : (alphaDummy046 A) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0149 (x y : Var) : (alphaDummy047 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0150 (A : Class) : (alphaDummy040 A) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0151 (x y : Var) : (alphaDummy042 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0152 (A : Class) : (alphaDummy041 A) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0153 (x y : Var) : (alphaDummy043 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0154 (A : Class) : (alphaDummy049 A) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0155 (x y : Var) : (alphaDummy051 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0156 (A : Class) : (alphaDummy048 A) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0157 (x y : Var) : (alphaDummy050 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0158 (A : Class) : (alphaDummy052 A) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0159 (x y : Var) : (alphaDummy053 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0009` used by `nominalDfCnv`. -/
@[expose]
noncomputable def wppRefl0009 (x y : Var) (A : Class) :
    TReflOn [((alphaDummy052 A), (alphaDummy053 x y)), ((alphaDummy048 A), (alphaDummy050 x y)),
      ((alphaDummy049 A), (alphaDummy051 x y)), ((alphaDummy041 A), (alphaDummy043 x y)),
      ((alphaDummy040 A), (alphaDummy042 x y)), ((alphaDummy046 A), (alphaDummy047 x y)),
      ((alphaDummy044 A), (alphaDummy045 x y)), ((alphaDummy001 A), y), ((alphaDummy000 A), x),
      ((alphaDummy002 A), (alphaDummy003 x y A))] ((synCnnc)).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0158 A)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0159 x y)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0156 A)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0157 x y)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0154 A)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0155 x y)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0152 A)) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0153 x y)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0150 A)) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0151 x y)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => ((wpp_notmem_0148 A)) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0149 x y)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => ((wpp_notmem_0146 A)) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0147 x y)) (h_eq ▸ hu))
                  (TAlphaVar.there (fun h_eq => ((wpp_notmem_0056 A)) (h_eq ▸ hu))
                    (fun h_eq => ((wpp_notmem_0057 y)) (h_eq ▸ hu))
                    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0054 A)) (h_eq ▸ hu))
                      (fun h_eq => ((wpp_notmem_0055 x)) (h_eq ▸ hu))
                      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0052 A)) (h_eq ▸ hu))
                        (fun h_eq => ((wpp_notmem_0053 x y A)) (h_eq ▸ hu))
                        (TAlphaVar.free (by simp) (by simp))))))))))))

/-- Alpha certificate `splitAlpha0006` used by `nominalDfCnv`. -/
@[expose]
noncomputable def splitAlpha0006 (x y : Var) (A : Class) :
    TAlphaWff [((alphaDummy041 A), (alphaDummy043 x y)), ((alphaDummy040 A), (alphaDummy042 x y)),
      ((alphaDummy046 A), (alphaDummy047 x y)), ((alphaDummy044 A), (alphaDummy045 x y)),
      ((alphaDummy001 A), y), ((alphaDummy000 A), x), ((alphaDummy002 A), (alphaDummy003 x y A))]
      (Wff.imp (Wff.classMem (Class.cv (alphaDummy041 A)) (Class.cv (alphaDummy001 A)))
      (Wff.neg (Wff.classEq (Class.cv (alphaDummy040 A)) (synCphi (Class.cv (alphaDummy041 A))))))
      (Wff.imp (Wff.classMem (Class.cv (alphaDummy043 x y)) (Class.cv y))
      (Wff.neg (Wff.classEq (Class.cv (alphaDummy042 x y))
      (synCphi (Class.cv (alphaDummy043 x y)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0042 A) 1))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0044 x y) 1)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0042 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0044 x y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0046 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0047 x y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0043 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0045 x y) 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy001 A))).fv ∪ ((Class.cv (alphaDummy000 A))).fv)
            (by decide))
        (freshVar_injective (((Class.cv y)).fv ∪ ((Class.cv x)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0048 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0049 x y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0048 A) 1))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0049 x y) 1)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy041 A))).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy043 x y))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0052 A) 1))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0053 x y) 1)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0052 A) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0053 x y) 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0050 A) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0051 x y) 0)) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <|
          TAlphaWff.neg (splitAlpha0005 x y A)) <| TAlphaWff.classMem
        (TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0050 A) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0051 x y) 0)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0050 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0051 x y) 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0050 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0051 x y) 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])

theorem wpp_notmem_0160 (A : Class) : (alphaDummy070 A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0161 (x y : Var) : (alphaDummy071 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0162 (A : Class) : (alphaDummy072 A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0163 (x y : Var) : (alphaDummy073 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0164 (A : Class) : (alphaDummy074 A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0165 (x y : Var) : (alphaDummy075 x y) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0010` used by `nominalDfCnv`. -/
@[expose]
noncomputable def wppRefl0010 (x y : Var) (A : Class) :
    TReflOn [((alphaDummy056 A), (alphaDummy059 x y)), ((alphaDummy055 A), (alphaDummy058 x y)),
      ((alphaDummy054 A), (alphaDummy057 x y)), ((alphaDummy052 A), (alphaDummy053 x y)),
      ((alphaDummy048 A), (alphaDummy050 x y)), ((alphaDummy049 A), (alphaDummy051 x y)),
      ((alphaDummy074 A), (alphaDummy075 x y)), ((alphaDummy072 A), (alphaDummy073 x y)),
      ((alphaDummy041 A), (alphaDummy043 x y)), ((alphaDummy040 A), (alphaDummy042 x y)),
      ((alphaDummy070 A), (alphaDummy071 x y)), ((alphaDummy044 A), (alphaDummy045 x y)),
      ((alphaDummy001 A), y), ((alphaDummy000 A), x), ((alphaDummy002 A), (alphaDummy003 x y A))]
      ((synC1c)).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0124 A)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0125 x y)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0122 A)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0123 x y)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0120 A)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0121 x y)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0118 A)) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0119 x y)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0116 A)) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0117 x y)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => ((wpp_notmem_0114 A)) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0115 x y)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => ((wpp_notmem_0164 A)) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0165 x y)) (h_eq ▸ hu))
                  (TAlphaVar.there (fun h_eq => ((wpp_notmem_0162 A)) (h_eq ▸ hu))
                    (fun h_eq => ((wpp_notmem_0163 x y)) (h_eq ▸ hu))
                    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0112 A)) (h_eq ▸ hu))
                      (fun h_eq => ((wpp_notmem_0113 x y)) (h_eq ▸ hu))
                      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0110 A)) (h_eq ▸ hu))
                        (fun h_eq => ((wpp_notmem_0111 x y)) (h_eq ▸ hu))
                        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0160 A)) (h_eq ▸ hu))
                          (fun h_eq => ((wpp_notmem_0161 x y)) (h_eq ▸ hu))
                          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0106 A)) (h_eq ▸ hu))
                            (fun h_eq => ((wpp_notmem_0107 x y)) (h_eq ▸ hu))
                            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0004 A)) (h_eq ▸ hu))
                              (fun h_eq => ((wpp_notmem_0005 y)) (h_eq ▸ hu)) (TAlphaVar.there
                                (fun h_eq => ((wpp_notmem_0002 A)) (h_eq ▸ hu))
                                (fun h_eq => ((wpp_notmem_0003 x)) (h_eq ▸ hu)) (TAlphaVar.there
                                  (fun h_eq => ((wpp_notmem_0000 A)) (h_eq ▸ hu))
                                  (fun h_eq => ((wpp_notmem_0001 x y A)) (h_eq ▸ hu))
                                  (TAlphaVar.free (by simp) (by simp)))))))))))))))))

theorem wpp_notmem_0166 (A : Class) : (alphaDummy070 A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0167 (x y : Var) : (alphaDummy071 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0168 (A : Class) : (alphaDummy072 A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0169 (x y : Var) : (alphaDummy073 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0170 (A : Class) : (alphaDummy074 A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0171 (x y : Var) : (alphaDummy075 x y) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0011` used by `nominalDfCnv`. -/
@[expose]
noncomputable def wppRefl0011 (x y : Var) (A : Class) :
    TReflOn [((alphaDummy056 A), (alphaDummy059 x y)), ((alphaDummy055 A), (alphaDummy058 x y)),
      ((alphaDummy054 A), (alphaDummy057 x y)), ((alphaDummy052 A), (alphaDummy053 x y)),
      ((alphaDummy048 A), (alphaDummy050 x y)), ((alphaDummy049 A), (alphaDummy051 x y)),
      ((alphaDummy074 A), (alphaDummy075 x y)), ((alphaDummy072 A), (alphaDummy073 x y)),
      ((alphaDummy041 A), (alphaDummy043 x y)), ((alphaDummy040 A), (alphaDummy042 x y)),
      ((alphaDummy070 A), (alphaDummy071 x y)), ((alphaDummy044 A), (alphaDummy045 x y)),
      ((alphaDummy001 A), y), ((alphaDummy000 A), x), ((alphaDummy002 A), (alphaDummy003 x y A))]
      ((synC0)).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0144 A)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0145 x y)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0142 A)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0143 x y)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0140 A)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0141 x y)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0138 A)) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0139 x y)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0136 A)) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0137 x y)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => ((wpp_notmem_0134 A)) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0135 x y)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => ((wpp_notmem_0170 A)) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0171 x y)) (h_eq ▸ hu))
                  (TAlphaVar.there (fun h_eq => ((wpp_notmem_0168 A)) (h_eq ▸ hu))
                    (fun h_eq => ((wpp_notmem_0169 x y)) (h_eq ▸ hu))
                    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0132 A)) (h_eq ▸ hu))
                      (fun h_eq => ((wpp_notmem_0133 x y)) (h_eq ▸ hu))
                      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0130 A)) (h_eq ▸ hu))
                        (fun h_eq => ((wpp_notmem_0131 x y)) (h_eq ▸ hu))
                        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0166 A)) (h_eq ▸ hu))
                          (fun h_eq => ((wpp_notmem_0167 x y)) (h_eq ▸ hu))
                          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0126 A)) (h_eq ▸ hu))
                            (fun h_eq => ((wpp_notmem_0127 x y)) (h_eq ▸ hu))
                            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0030 A)) (h_eq ▸ hu))
                              (fun h_eq => ((wpp_notmem_0031 y)) (h_eq ▸ hu)) (TAlphaVar.there
                                (fun h_eq => ((wpp_notmem_0028 A)) (h_eq ▸ hu))
                                (fun h_eq => ((wpp_notmem_0029 x)) (h_eq ▸ hu)) (TAlphaVar.there
                                  (fun h_eq => ((wpp_notmem_0026 A)) (h_eq ▸ hu))
                                  (fun h_eq => ((wpp_notmem_0027 x y A)) (h_eq ▸ hu))
                                  (TAlphaVar.free (by simp) (by simp)))))))))))))))))

/-- Alpha certificate `splitAlpha0007` used by `nominalDfCnv`. -/
@[expose]
noncomputable def splitAlpha0007 (x y : Var) (A : Class) :
    TAlphaWff [((alphaDummy056 A), (alphaDummy059 x y)), ((alphaDummy055 A), (alphaDummy058 x y)),
      ((alphaDummy054 A), (alphaDummy057 x y)), ((alphaDummy052 A), (alphaDummy053 x y)),
      ((alphaDummy048 A), (alphaDummy050 x y)), ((alphaDummy049 A), (alphaDummy051 x y)),
      ((alphaDummy074 A), (alphaDummy075 x y)), ((alphaDummy072 A), (alphaDummy073 x y)),
      ((alphaDummy041 A), (alphaDummy043 x y)), ((alphaDummy040 A), (alphaDummy042 x y)),
      ((alphaDummy070 A), (alphaDummy071 x y)), ((alphaDummy044 A), (alphaDummy045 x y)),
      ((alphaDummy001 A), y), ((alphaDummy000 A), x), ((alphaDummy002 A), (alphaDummy003 x y A))]
      (Wff.imp (Wff.classEq (synCin (Class.cv (alphaDummy055 A)) (Class.cv (alphaDummy056 A)))
      (synC0)) (Wff.neg (Wff.classEq (Class.cv (alphaDummy054 A))
      (synCun (Class.cv (alphaDummy055 A)) (Class.cv (alphaDummy056 A))))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (alphaDummy058 x y)) (Class.cv (alphaDummy059 x y)))
      (synC0)) (Wff.neg (Wff.classEq (Class.cv (alphaDummy057 x y))
      (synCun (Class.cv (alphaDummy058 x y)) (Class.cv (alphaDummy059 x y)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0056 A) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0057 x y) 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0054 A) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0055 x y) 0)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (alphaDummy048 A))).fv ∪ ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (alphaDummy050 x y))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0060 A) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0061 x y) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0058 A) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0059 x y) 0)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.neg <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy048 A))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy050 x y))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy048 A))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy050 x y))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0064 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0065 x y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0062 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0063 x y) 0)) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy048 A))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy050 x y))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0068 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0069 x y) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0066 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0067 x y) 0)) <| TAlphaVar.here _ _ _

theorem wpp_notmem_0172 (A : Class) : (alphaDummy070 A) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0173 (x y : Var) : (alphaDummy071 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0174 (A : Class) : (alphaDummy072 A) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0175 (x y : Var) : (alphaDummy073 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0176 (A : Class) : (alphaDummy074 A) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0177 (x y : Var) : (alphaDummy075 x y) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0012` used by `nominalDfCnv`. -/
@[expose]
noncomputable def wppRefl0012 (x y : Var) (A : Class) :
    TReflOn [((alphaDummy052 A), (alphaDummy053 x y)), ((alphaDummy048 A), (alphaDummy050 x y)),
      ((alphaDummy049 A), (alphaDummy051 x y)), ((alphaDummy074 A), (alphaDummy075 x y)),
      ((alphaDummy072 A), (alphaDummy073 x y)), ((alphaDummy041 A), (alphaDummy043 x y)),
      ((alphaDummy040 A), (alphaDummy042 x y)), ((alphaDummy070 A), (alphaDummy071 x y)),
      ((alphaDummy044 A), (alphaDummy045 x y)), ((alphaDummy001 A), y), ((alphaDummy000 A), x),
      ((alphaDummy002 A), (alphaDummy003 x y A))] ((synCnnc)).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0158 A)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0159 x y)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0156 A)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0157 x y)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0154 A)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0155 x y)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0176 A)) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0177 x y)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0174 A)) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0175 x y)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => ((wpp_notmem_0152 A)) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0153 x y)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => ((wpp_notmem_0150 A)) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0151 x y)) (h_eq ▸ hu))
                  (TAlphaVar.there (fun h_eq => ((wpp_notmem_0172 A)) (h_eq ▸ hu))
                    (fun h_eq => ((wpp_notmem_0173 x y)) (h_eq ▸ hu))
                    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0146 A)) (h_eq ▸ hu))
                      (fun h_eq => ((wpp_notmem_0147 x y)) (h_eq ▸ hu))
                      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0056 A)) (h_eq ▸ hu))
                        (fun h_eq => ((wpp_notmem_0057 y)) (h_eq ▸ hu))
                        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0054 A)) (h_eq ▸ hu))
                          (fun h_eq => ((wpp_notmem_0055 x)) (h_eq ▸ hu))
                          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0052 A)) (h_eq ▸ hu))
                            (fun h_eq => ((wpp_notmem_0053 x y A)) (h_eq ▸ hu))
                            (TAlphaVar.free (by simp) (by simp))))))))))))))

/-- Alpha certificate `splitAlpha0008` used by `nominalDfCnv`. -/
@[expose]
noncomputable def splitAlpha0008 (x y : Var) (A : Class) :
    TAlphaWff [((alphaDummy074 A), (alphaDummy075 x y)), ((alphaDummy072 A), (alphaDummy073 x y)),
      ((alphaDummy041 A), (alphaDummy043 x y)), ((alphaDummy040 A), (alphaDummy042 x y)),
      ((alphaDummy070 A), (alphaDummy071 x y)), ((alphaDummy044 A), (alphaDummy045 x y)),
      ((alphaDummy001 A), y), ((alphaDummy000 A), x), ((alphaDummy002 A), (alphaDummy003 x y A))]
      (Wff.imp (Wff.classMem (Class.cv (alphaDummy074 A)) (synCphi (Class.cv (alphaDummy041 A))))
      (Wff.neg (Wff.classMem (Class.cv (alphaDummy074 A)) (synCphi (Class.cv (alphaDummy041 A))))))
      (Wff.imp (Wff.classMem (Class.cv (alphaDummy075 x y))
      (synCphi (Class.cv (alphaDummy043 x y))))
      (Wff.neg (Wff.classMem (Class.cv (alphaDummy075 x y))
      (synCphi (Class.cv (alphaDummy043 x y)))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0048 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0049 x y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0048 A) 1))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0049 x y) 1)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0078 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0079 x y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0076 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0077 x y) 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy041 A))).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy043 x y))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0052 A) 1))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0053 x y) 1)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0052 A) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0053 x y) 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0050 A) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0051 x y) 0)) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <|
          TAlphaWff.neg (splitAlpha0007 x y A)) <| TAlphaWff.classMem
        (TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0050 A) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0051 x y) 0)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0050 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0051 x y) 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0050 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0051 x y) 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])

theorem wpp_notmem_0178 (A : Class) : (alphaDummy044 A) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0179 (x y : Var) : (alphaDummy045 x y) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0180 (A : Class) : (alphaDummy070 A) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0181 (x y : Var) : (alphaDummy071 x y) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0182 (A : Class) : (alphaDummy040 A) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0183 (x y : Var) : (alphaDummy042 x y) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0184 (A : Class) : (alphaDummy041 A) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0185 (x y : Var) : (alphaDummy043 x y) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0186 (A : Class) : (alphaDummy072 A) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

theorem wpp_notmem_0187 (x y : Var) : (alphaDummy073 x y) ∉ ((synCcompl (synCsn (synC0c)))).fv := by
  exact
    (fun h_mem => ((fun h_mem =>
          ((fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0c) ▸ h_mem)))
            ((fv_syn_csn (synC0c)) ▸ h_mem))) ((fv_syn_ccompl (synCsn (synC0c))) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0013` used by `nominalDfCnv`. -/
@[expose]
noncomputable def wppRefl0013 (x y : Var) (A : Class) :
    TReflOn [((alphaDummy072 A), (alphaDummy073 x y)), ((alphaDummy041 A), (alphaDummy043 x y)),
      ((alphaDummy040 A), (alphaDummy042 x y)), ((alphaDummy070 A), (alphaDummy071 x y)),
      ((alphaDummy044 A), (alphaDummy045 x y)), ((alphaDummy001 A), y), ((alphaDummy000 A), x),
      ((alphaDummy002 A), (alphaDummy003 x y A))] ((synCcompl (synCsn (synC0c)))).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0186 A)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0187 x y)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0184 A)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0185 x y)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0182 A)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0183 x y)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0180 A)) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0181 x y)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0178 A)) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0179 x y)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => ((wpp_notmem_0094 A)) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0095 y)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => ((wpp_notmem_0092 A)) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0093 x)) (h_eq ▸ hu))
                  (TAlphaVar.there (fun h_eq => ((wpp_notmem_0090 A)) (h_eq ▸ hu))
                    (fun h_eq => ((wpp_notmem_0091 x y A)) (h_eq ▸ hu))
                    (TAlphaVar.free (by simp) (by simp))))))))))

theorem focused_notmem_0000 (A : Class) : (alphaDummy002 A) ∉ A.fv := by
  change
    freshVar
        (({ (alphaDummy000 A) } : Finset Var) ∪ ({ (alphaDummy001 A) } : Finset Var) ∪
          ((synWbr (Class.cv (alphaDummy001 A)) A (Class.cv (alphaDummy000 A)))).fv)
        0 ∉
      A.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0
      (fun u hu => Finset.mem_union_right _
          (((fv_syn_wbr (Class.cv (alphaDummy001 A)) A (Class.cv (alphaDummy000 A))).symm ▸
            (Finset.mem_union_right _ (hu)))))

theorem wpp_notmem_0188 (A : Class) : (alphaDummy002 A) ∉ (A).fv := by
  exact (focused_notmem_0000 A)

theorem focused_notmem_0001 (x y : Var) (A : Class) : (alphaDummy003 x y A) ∉ A.fv := by
  change
    freshVar
        (({ x } : Finset Var) ∪ ({ y } : Finset Var) ∪
          ((synWbr (Class.cv y) A (Class.cv x))).fv)
        0 ∉
      A.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0
      (fun u hu => Finset.mem_union_right _ (((fv_syn_wbr (Class.cv y) A (Class.cv x)).symm ▸
            (Finset.mem_union_right _ (hu)))))

theorem wpp_notmem_0189 (x y : Var) (A : Class) : (alphaDummy003 x y A) ∉ (A).fv := by
  exact (focused_notmem_0001 x y A)

theorem focused_notmem_0002 (A : Class) : (alphaDummy000 A) ∉ A.fv := by
  change freshVar ((A).fv) 0 ∉ A.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0
      (fun u hu => hu)

theorem wpp_notmem_0190 (A : Class) : (alphaDummy000 A) ∉ (A).fv := by
  exact (focused_notmem_0002 A)

theorem wpp_notmem_0191 (x : Var) (A : Class) (dv_A_x : x ∉ A.fv) : x ∉ (A).fv := by
  exact dv_A_x

theorem focused_notmem_0003 (A : Class) : (alphaDummy001 A) ∉ A.fv := by
  change freshVar ((A).fv) 1 ∉ A.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 1
      (fun u hu => hu)

theorem wpp_notmem_0192 (A : Class) : (alphaDummy001 A) ∉ (A).fv := by
  exact (focused_notmem_0003 A)

theorem wpp_notmem_0193 (y : Var) (A : Class) (dv_A_y : y ∉ A.fv) : y ∉ (A).fv := by
  exact dv_A_y

/-- Reflexivity certificate `wppRefl0014` used by `nominalDfCnv`. -/
@[expose]
noncomputable def wppRefl0014 (x y : Var) (A : Class) (dv_A_x : x ∉ A.fv) (dv_A_y : y ∉ A.fv) :
    TReflOn [((alphaDummy001 A), y), ((alphaDummy000 A), x), ((alphaDummy002 A),
      (alphaDummy003 x y A))] (A).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0192 A)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0193 y A dv_A_y)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0190 A)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0191 x A dv_A_x)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0188 A)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0189 x y A)) (h_eq ▸ hu)) (TAlphaVar.free (by simp) (by
              simp)))))

/-- Alpha certificate `splitAlpha0009` used by `nominalDfCnv`. -/
@[expose]
noncomputable def splitAlpha0009 (x y : Var) (A : Class) (dv_A_x : x ∉ A.fv) (dv_A_y : y ∉ A.fv)
    (dv_x_y : x ≠ y) :
    TAlphaWff [((alphaDummy001 A), y), ((alphaDummy000 A), x), ((alphaDummy002 A),
      (alphaDummy003 x y A))] (Wff.classMem (synCop (Class.cv (alphaDummy001 A))
      (Class.cv (alphaDummy000 A))) A) (Wff.classMem (synCop (Class.cv y) (Class.cv x)) A) :=
  TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex (TAlphaWff.neg (splitAlpha0006 x y A))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0070 A) 1))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0072 x y) 1)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0070 A) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0072 x y) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0074 A) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0075 x y) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0071 A) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0073 x y) 0)) <|
          TAlphaVar.there (freshVar_injective ((A).fv) (by decide)) dv_x_y <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (alphaDummy001 A))).fv ∪ ((Class.cv (alphaDummy000
                A))).fv) (by decide))
            (freshVar_injective (((Class.cv y)).fv ∪ ((Class.cv x)).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (splitAlpha0008 x y A))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <|
  TAlphaClass.reflOfReflOn
    [((alphaDummy001 A), y), ((alphaDummy000 A), x), ((alphaDummy002 A), (alphaDummy003 x y A))] A
    (wppRefl0014 x y A dv_A_x dv_A_y)

end CnvAlpha

open CnvAlpha

/-- Checked nominal proof certificate identified upstream as `nominal_df_cnv`. -/
@[expose]
noncomputable def nominalDfCnv (x : Var) (y : Var) (A : Class) (dv_A_x : x ∉ A.fv)
    (dv_A_y : y ∉ A.fv) (dv_x_y : x ≠ y) :
    Nominal.NPrf (.classEq (synCcnv A) (synCopab x y (synWbr (.cv y) A (.cv x)))) :=
  by
  exact Nominal.alphaClassEq <| TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.ex <|
    TAlphaWff.conj (splitAlpha0004 x y A dv_x_y) (splitAlpha0009 x y A dv_A_x dv_A_y dv_x_y)

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
