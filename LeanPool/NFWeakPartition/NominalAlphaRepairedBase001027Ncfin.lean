/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NominalAlphaTransport
public import LeanPool.NFWeakPartition.WPPCompactSyntaxFVExplicitPart010
public import LeanPool.NFWeakPartition.FocusedFVPaths

/-! NF weak partition development: NominalAlphaRepairedBase001027Ncfin. -/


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

/-! Shared variables, support facts, and alpha certificates for `nominalDfNcfin`. -/


namespace NcfinAlpha

/-- Bound variable `alphaDummy000` used by `nominalDfNcfin`. -/
@[expose]
noncomputable def alphaDummy000 (A : Class) : Var :=
  (freshVar ((A).fv) 0)

/-- Bound variable `alphaDummy001` used by `nominalDfNcfin`. -/
@[expose]
noncomputable def alphaDummy001 (A : Class) : Var :=
  (freshVar (({ (alphaDummy000 A) } : Finset Var) ∪
    ((synWa (Wff.classMem (Class.cv (alphaDummy000 A)) (synCnnc))
    (Wff.classMem A (Class.cv (alphaDummy000 A))))).fv) 0)

/-- Bound variable `alphaDummy002` used by `nominalDfNcfin`. -/
@[expose]
noncomputable def alphaDummy002 (x : Var) (A : Class) : Var :=
  (freshVar (({ x } : Finset Var) ∪ ((synWa (Wff.classMem (Class.cv x) (synCnnc))
    (Wff.classMem A (Class.cv x)))).fv) 0)

/-- Bound variable `alphaDummy003` used by `nominalDfNcfin`. -/
@[expose]
noncomputable def alphaDummy003 (A : Class) : Var :=
  (freshVar (((Class.cab (alphaDummy001 A) (Wff.classEq (Class.cab (alphaDummy000 A)
    (synWa (Wff.classMem (Class.cv (alphaDummy000 A)) (synCnnc))
    (Wff.classMem A (Class.cv (alphaDummy000 A))))) (synCsn (Class.cv (alphaDummy001 A)))))).fv) 0)

/-- Bound variable `alphaDummy004` used by `nominalDfNcfin`. -/
@[expose]
noncomputable def alphaDummy004 (A : Class) : Var :=
  (freshVar (((Class.cab (alphaDummy001 A) (Wff.classEq (Class.cab (alphaDummy000 A)
    (synWa (Wff.classMem (Class.cv (alphaDummy000 A)) (synCnnc))
    (Wff.classMem A (Class.cv (alphaDummy000 A))))) (synCsn (Class.cv (alphaDummy001 A)))))).fv) 1)

/-- Bound variable `alphaDummy005` used by `nominalDfNcfin`. -/
@[expose]
noncomputable def alphaDummy005 (x : Var) (A : Class) : Var :=
  (freshVar (((Class.cab (alphaDummy002 x A)
    (Wff.classEq (Class.cab x (synWa (Wff.classMem (Class.cv x) (synCnnc))
    (Wff.classMem A (Class.cv x)))) (synCsn (Class.cv (alphaDummy002 x A)))))).fv) 0)

/-- Bound variable `alphaDummy006` used by `nominalDfNcfin`. -/
@[expose]
noncomputable def alphaDummy006 (x : Var) (A : Class) : Var :=
  (freshVar (((Class.cab (alphaDummy002 x A)
    (Wff.classEq (Class.cab x (synWa (Wff.classMem (Class.cv x) (synCnnc))
    (Wff.classMem A (Class.cv x)))) (synCsn (Class.cv (alphaDummy002 x A)))))).fv) 1)

/-- Bound variable `alphaDummy007` used by `nominalDfNcfin`. -/
@[expose]
noncomputable def alphaDummy007 : Var :=
  (freshVar ((∅ : Finset Var)) 0)

/-- Bound variable `alphaDummy008` used by `nominalDfNcfin`. -/
@[expose]
noncomputable def alphaDummy008 : Var :=
  (freshVar ((∅ : Finset Var)) 1)

/-- Bound variable `alphaDummy009` used by `nominalDfNcfin`. -/
@[expose]
noncomputable def alphaDummy009 : Var :=
  (freshVar (((Class.cab alphaDummy007 (synWa (Wff.classMem (synC0c) (Class.cv alphaDummy007))
    (synWral alphaDummy008 (Class.cv alphaDummy007) (Wff.classMem (synCplc (Class.cv alphaDummy008)
    (synC1c)) (Class.cv alphaDummy007)))))).fv) 0)

/-- Bound variable `alphaDummy010` used by `nominalDfNcfin`. -/
@[expose]
noncomputable def alphaDummy010 : Var :=
  (freshVar (((Class.cab alphaDummy007 (synWa (Wff.classMem (synC0c) (Class.cv alphaDummy007))
    (synWral alphaDummy008 (Class.cv alphaDummy007) (Wff.classMem (synCplc (Class.cv alphaDummy008)
    (synC1c)) (Class.cv alphaDummy007)))))).fv) 1)

/-- Bound variable `alphaDummy011` used by `nominalDfNcfin`. -/
@[expose]
noncomputable def alphaDummy011 : Var :=
  (freshVar (((synC0)).fv) 0)

/-- Bound variable `alphaDummy012` used by `nominalDfNcfin`. -/
@[expose]
noncomputable def alphaDummy012 : Var :=
  (freshVar (((synCnin (synCvv) (synCcompl (synCvv)))).fv ∪ ((synCnin (synCvv)
    (synCcompl (synCvv)))).fv) 0)

/-- Bound variable `alphaDummy013` used by `nominalDfNcfin`. -/
@[expose]
noncomputable def alphaDummy013 : Var :=
  (freshVar (((synCvv)).fv ∪ ((synCcompl (synCvv))).fv) 0)

/-- Bound variable `alphaDummy014` used by `nominalDfNcfin`. -/
@[expose]
noncomputable def alphaDummy014 : Var :=
  (freshVar (((synCvv)).fv ∪ ((synCvv)).fv) 0)

/-- Bound variable `alphaDummy015` used by `nominalDfNcfin`. -/
@[expose]
noncomputable def alphaDummy015 : Var :=
  (freshVar (((Class.cv alphaDummy008)).fv ∪ ((synC1c)).fv) 0)

/-- Bound variable `alphaDummy016` used by `nominalDfNcfin`. -/
@[expose]
noncomputable def alphaDummy016 : Var :=
  (freshVar (((Class.cv alphaDummy008)).fv ∪ ((synC1c)).fv) 1)

/-- Bound variable `alphaDummy017` used by `nominalDfNcfin`. -/
@[expose]
noncomputable def alphaDummy017 : Var :=
  (freshVar (((Class.cv alphaDummy008)).fv ∪ ((synC1c)).fv) 2)

/-- Bound variable `alphaDummy018` used by `nominalDfNcfin`. -/
@[expose]
noncomputable def alphaDummy018 : Var :=
  (freshVar (((Class.cv alphaDummy008)).fv) 0)

/-- Bound variable `alphaDummy019` used by `nominalDfNcfin`. -/
@[expose]
noncomputable def alphaDummy019 : Var :=
  (freshVar (((synCnin (Class.cv alphaDummy016) (Class.cv alphaDummy017))).fv ∪
    ((synCnin (Class.cv alphaDummy016) (Class.cv alphaDummy017))).fv) 0)

/-- Bound variable `alphaDummy020` used by `nominalDfNcfin`. -/
@[expose]
noncomputable def alphaDummy020 : Var :=
  (freshVar (((Class.cv alphaDummy016)).fv ∪ ((Class.cv alphaDummy017)).fv) 0)

/-- Bound variable `alphaDummy021` used by `nominalDfNcfin`. -/
@[expose]
noncomputable def alphaDummy021 : Var :=
  (freshVar (((synCcompl (Class.cv alphaDummy016))).fv ∪ ((synCcompl (Class.cv alphaDummy017))).fv)
    0)

/-- Bound variable `alphaDummy022` used by `nominalDfNcfin`. -/
@[expose]
noncomputable def alphaDummy022 : Var :=
  (freshVar (((Class.cv alphaDummy016)).fv ∪ ((Class.cv alphaDummy016)).fv) 0)

/-- Bound variable `alphaDummy023` used by `nominalDfNcfin`. -/
@[expose]
noncomputable def alphaDummy023 : Var :=
  (freshVar (((Class.cv alphaDummy017)).fv ∪ ((Class.cv alphaDummy017)).fv) 0)

/-- Bound variable `alphaDummy024` used by `nominalDfNcfin`. -/
@[expose]
noncomputable def alphaDummy024 (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy001 A))).fv) 0)

/-- Bound variable `alphaDummy025` used by `nominalDfNcfin`. -/
@[expose]
noncomputable def alphaDummy025 (x : Var) (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy002 x A))).fv) 0)

theorem fresh_000 (A : Class) :
    (alphaDummy003 A) ∉ (((Class.cab (alphaDummy001 A) (Wff.classEq (Class.cab (alphaDummy000 A)
      (synWa (Wff.classMem (Class.cv (alphaDummy000 A)) (synCnnc))
      (Wff.classMem A (Class.cv (alphaDummy000 A))))) (synCsn (Class.cv (alphaDummy001 A)))))).fv)
      := by
  exact
    freshVar_not_mem
      (((Class.cab (alphaDummy001 A) (Wff.classEq (Class.cab (alphaDummy000 A)
              (synWa (Wff.classMem (Class.cv (alphaDummy000 A)) (synCnnc))
                (Wff.classMem A (Class.cv (alphaDummy000 A)))))
            (synCsn (Class.cv (alphaDummy001 A)))))).fv)
      0

theorem fresh_001 (A : Class) :
    (alphaDummy004 A) ∉ (((Class.cab (alphaDummy001 A) (Wff.classEq (Class.cab (alphaDummy000 A)
      (synWa (Wff.classMem (Class.cv (alphaDummy000 A)) (synCnnc))
      (Wff.classMem A (Class.cv (alphaDummy000 A))))) (synCsn (Class.cv (alphaDummy001 A)))))).fv)
      := by
  exact
    freshVar_not_mem
      (((Class.cab (alphaDummy001 A) (Wff.classEq (Class.cab (alphaDummy000 A)
              (synWa (Wff.classMem (Class.cv (alphaDummy000 A)) (synCnnc))
                (Wff.classMem A (Class.cv (alphaDummy000 A)))))
            (synCsn (Class.cv (alphaDummy001 A)))))).fv)
      1

theorem fresh_003 (x : Var) (A : Class) :
    (alphaDummy005 x A) ∉ (((Class.cab (alphaDummy002 x A)
      (Wff.classEq (Class.cab x (synWa (Wff.classMem (Class.cv x) (synCnnc))
      (Wff.classMem A (Class.cv x)))) (synCsn (Class.cv (alphaDummy002 x A)))))).fv) := by
  exact
    freshVar_not_mem
      (((Class.cab (alphaDummy002 x A) (Wff.classEq (Class.cab x
              (synWa (Wff.classMem (Class.cv x) (synCnnc)) (Wff.classMem A (Class.cv x))))
            (synCsn (Class.cv (alphaDummy002 x A)))))).fv)
      0

theorem fresh_004 (x : Var) (A : Class) :
    (alphaDummy006 x A) ∉ (((Class.cab (alphaDummy002 x A)
      (Wff.classEq (Class.cab x (synWa (Wff.classMem (Class.cv x) (synCnnc))
      (Wff.classMem A (Class.cv x)))) (synCsn (Class.cv (alphaDummy002 x A)))))).fv) := by
  exact
    freshVar_not_mem
      (((Class.cab (alphaDummy002 x A) (Wff.classEq (Class.cab x
              (synWa (Wff.classMem (Class.cv x) (synCnnc)) (Wff.classMem A (Class.cv x))))
            (synCsn (Class.cv (alphaDummy002 x A)))))).fv)
      1

theorem fresh_027 (A : Class) : (alphaDummy000 A) ∉ ((A).fv) := by
  exact freshVar_not_mem ((A).fv) 0

theorem fresh_028 (A : Class) :
    (alphaDummy001 A) ∉ (({ (alphaDummy000 A) } : Finset Var) ∪
      ((synWa (Wff.classMem (Class.cv (alphaDummy000 A)) (synCnnc))
      (Wff.classMem A (Class.cv (alphaDummy000 A))))).fv) := by
  exact
    freshVar_not_mem
      (({ (alphaDummy000 A) } : Finset Var) ∪
        ((synWa (Wff.classMem (Class.cv (alphaDummy000 A)) (synCnnc))
            (Wff.classMem A (Class.cv (alphaDummy000 A))))).fv)
      0

theorem fresh_029 (x : Var) (A : Class) :
    (alphaDummy002 x A) ∉ (({ x } : Finset Var) ∪ ((synWa (Wff.classMem (Class.cv x) (synCnnc))
      (Wff.classMem A (Class.cv x)))).fv) := by
  exact
    freshVar_not_mem
      (({ x } : Finset Var) ∪ ((synWa (Wff.classMem (Class.cv x) (synCnnc))
            (Wff.classMem A (Class.cv x)))).fv)
      0

theorem support_part_0000 : alphaDummy008 ∈ (((Class.cv alphaDummy008)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0000 : alphaDummy008 ∈ (((Class.cv alphaDummy008)).fv ∪ ((synC1c)).fv) := by
  exact (Finset.mem_union_left (((synC1c)).fv) support_part_0000)

theorem support_part_0001 : alphaDummy008 ∈ (((Class.cv alphaDummy008)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0001 : alphaDummy008 ∈ (((Class.cv alphaDummy008)).fv) := by
  exact support_part_0001

theorem support_part_0002 :
    alphaDummy016 ∈ (((synCnin (Class.cv alphaDummy016) (Class.cv alphaDummy017))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    true_or]

theorem support_mem_0002 :
    alphaDummy016 ∈ (((synCnin (Class.cv alphaDummy016) (Class.cv alphaDummy017))).fv ∪
      ((synCnin (Class.cv alphaDummy016) (Class.cv alphaDummy017))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv alphaDummy016) (Class.cv alphaDummy017))).fv)
      support_part_0002)

theorem support_part_0003 : alphaDummy016 ∈ (((Class.cv alphaDummy016)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0003 :
    alphaDummy016 ∈ (((Class.cv alphaDummy016)).fv ∪ ((Class.cv alphaDummy017)).fv) := by
  exact (Finset.mem_union_left (((Class.cv alphaDummy017)).fv) support_part_0003)

theorem support_part_0004 :
    alphaDummy017 ∈ (((synCnin (Class.cv alphaDummy016) (Class.cv alphaDummy017))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    or_true]

theorem support_mem_0004 :
    alphaDummy017 ∈ (((synCnin (Class.cv alphaDummy016) (Class.cv alphaDummy017))).fv ∪
      ((synCnin (Class.cv alphaDummy016) (Class.cv alphaDummy017))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv alphaDummy016) (Class.cv alphaDummy017))).fv)
      support_part_0004)

theorem support_part_0005 : alphaDummy017 ∈ (((Class.cv alphaDummy017)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0005 :
    alphaDummy017 ∈ (((Class.cv alphaDummy016)).fv ∪ ((Class.cv alphaDummy017)).fv) := by
  exact (Finset.mem_union_right (((Class.cv alphaDummy016)).fv) support_part_0005)

theorem support_part_0006 : alphaDummy016 ∈ (((synCcompl (Class.cv alphaDummy016))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0006 :
    alphaDummy016 ∈ (((synCcompl (Class.cv alphaDummy016))).fv ∪
      ((synCcompl (Class.cv alphaDummy017))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (Class.cv alphaDummy017))).fv) support_part_0006)

theorem support_part_0007 : alphaDummy016 ∈ (((Class.cv alphaDummy016)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0007 :
    alphaDummy016 ∈ (((Class.cv alphaDummy016)).fv ∪ ((Class.cv alphaDummy016)).fv) := by
  exact (Finset.mem_union_left (((Class.cv alphaDummy016)).fv) support_part_0007)

theorem support_part_0008 : alphaDummy017 ∈ (((synCcompl (Class.cv alphaDummy017))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0008 :
    alphaDummy017 ∈ (((synCcompl (Class.cv alphaDummy016))).fv ∪
      ((synCcompl (Class.cv alphaDummy017))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (Class.cv alphaDummy016))).fv) support_part_0008)

theorem support_part_0009 : alphaDummy017 ∈ (((Class.cv alphaDummy017)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0009 :
    alphaDummy017 ∈ (((Class.cv alphaDummy017)).fv ∪ ((Class.cv alphaDummy017)).fv) := by
  exact (Finset.mem_union_left (((Class.cv alphaDummy017)).fv) support_part_0009)

theorem support_part_0010 (A : Class) : (alphaDummy001 A) ∈ (((Class.cv (alphaDummy001 A))).fv) :=
  by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0010 (A : Class) : (alphaDummy001 A) ∈ (((Class.cv (alphaDummy001 A))).fv) := by
  exact (support_part_0010 A)

theorem support_part_0011 (x : Var) (A : Class) :
    (alphaDummy002 x A) ∈ (((Class.cv (alphaDummy002 x A))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0011 (x : Var) (A : Class) :
    (alphaDummy002 x A) ∈ (((Class.cv (alphaDummy002 x A))).fv) := by
  exact (support_part_0011 x A)

/-- Alpha certificate `splitAlpha0000` used by `nominalDfNcfin`. -/
@[expose]
noncomputable def splitAlpha0000 (x : Var) (A : Class) :
    TAlphaWff [(alphaDummy017, alphaDummy017), (alphaDummy016, alphaDummy016),
      (alphaDummy015, alphaDummy015), (alphaDummy008, alphaDummy008),
      (alphaDummy007, alphaDummy007), (alphaDummy010, alphaDummy010),
      (alphaDummy009, alphaDummy009), ((alphaDummy000 A), x), ((alphaDummy001 A),
      (alphaDummy002 x A)), ((alphaDummy004 A), (alphaDummy006 x A)), ((alphaDummy003 A),
      (alphaDummy005 x A))] (Wff.imp (Wff.classEq (synCin (Class.cv alphaDummy016)
      (Class.cv alphaDummy017)) (synC0)) (Wff.neg (Wff.classEq (Class.cv alphaDummy015)
      (synCun (Class.cv alphaDummy016) (Class.cv alphaDummy017)))))
      (Wff.imp (Wff.classEq (synCin (Class.cv alphaDummy016) (Class.cv alphaDummy017)) (synC0))
      (Wff.neg (Wff.classEq (Class.cv alphaDummy015) (synCun (Class.cv alphaDummy016)
      (Class.cv alphaDummy017))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0003 0))
                (Nat.ne_of_lt (mem_lt_freshVar support_mem_0003 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar support_mem_0002 0))
                (Nat.ne_of_lt (mem_lt_freshVar support_mem_0002 0)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv alphaDummy008)).fv ∪ ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv alphaDummy008)).fv ∪ ((synC1c)).fv) (by decide)) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0005 0))
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0005 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0004 0))
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0004 0)) <| TAlphaVar.here _ _ _) <|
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
        (freshVar_injective (((Class.cv alphaDummy008)).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv alphaDummy008)).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv alphaDummy008)).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv alphaDummy008)).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0007 0))
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0007 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0006 0))
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0006 0)) <| TAlphaVar.there
        (freshVar_injective (((Class.cv alphaDummy008)).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv alphaDummy008)).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0009 0))
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0009 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0008 0))
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0008 0)) <| TAlphaVar.here _ _ _

/-- Alpha certificate `splitAlpha0001` used by `nominalDfNcfin`. -/
@[expose]
noncomputable def splitAlpha0001 (x : Var) (A : Class) (dv_A_x : x ∉ A.fv) :
    TAlphaWff [((alphaDummy000 A), x), ((alphaDummy001 A), (alphaDummy002 x A)), ((alphaDummy004 A),
      (alphaDummy006 x A)), ((alphaDummy003 A), (alphaDummy005 x A))]
      (Wff.imp (Wff.classMem (Class.cv (alphaDummy000 A)) (synCnnc))
      (Wff.neg (Wff.classMem A (Class.cv (alphaDummy000 A))))) (Wff.imp (Wff.classMem (Class.cv x)
      (synCnnc)) (Wff.neg (Wff.classMem A (Class.cv x)))) :=
  by
  have fresh_000 := fresh_000 A
  have fresh_001 := fresh_001 A
  have fresh_003 := fresh_003 x A
  have fresh_004 := fresh_004 x A
  have fresh_027 := fresh_027 A
  have fresh_028 := fresh_028 A
  have fresh_029 := fresh_029 x A
  exact TAlphaWff.imp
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
                    TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0000 1))
                      (Nat.ne_of_lt (mem_lt_freshVar support_mem_0000 1)) <| TAlphaVar.there
                      (Nat.ne_of_lt (mem_lt_freshVar support_mem_0000 0))
                      (Nat.ne_of_lt (mem_lt_freshVar support_mem_0000 0)) <|
                    TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
                  (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                    TAlphaWff.ex <| TAlphaWff.classEq
                      (TAlphaClass.cv <| TAlphaVar.there
                          (freshVar_injective ((∅ : Finset Var)) (by decide))
                          (freshVar_injective ((∅ : Finset Var)) (by decide)) <|
                        TAlphaVar.here _ _ _) <| TAlphaClass.cab <|
                    TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                    TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0001 0))
                      (Nat.ne_of_lt (mem_lt_freshVar support_mem_0001 0)) <|
                    TAlphaVar.here _ _ _) <| TAlphaWff.neg (splitAlpha0000 x A)) <|
            TAlphaClass.cv <| TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide))
              (freshVar_injective ((∅ : Finset Var)) (by decide)) <| TAlphaVar.here _ _ _) <|
        TAlphaWff.objMem
          (TAlphaVar.there
              (freshVar_injective (((Class.cab alphaDummy007 (synWa (Wff.classMem (synC0c) (Class.cv
                  alphaDummy007)) (synWral alphaDummy008 (Class.cv alphaDummy007) (Wff.classMem
                  (synCplc (Class.cv alphaDummy008) (synC1c)) (Class.cv alphaDummy007)))))).fv) (by
                  decide))
              (freshVar_injective (((Class.cab alphaDummy007 (synWa (Wff.classMem (synC0c) (Class.cv
                  alphaDummy007)) (synWral alphaDummy008 (Class.cv alphaDummy007) (Wff.classMem
                  (synCplc (Class.cv alphaDummy008) (synC1c)) (Class.cv alphaDummy007)))))).fv) (by
                  decide)) <| TAlphaVar.here _ _ _) <| TAlphaVar.here _ _ _) <| TAlphaWff.neg <|
    TAlphaWff.classMem
      (TAlphaClass.reflOfFvFresh _ _
          (by
            intro a b h hne
            simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
            repeat' ((rcases h with ⟨rfl, rfl⟩))
            all_goals aesop)) <| TAlphaClass.cv (TAlphaVar.here _ _ _)

end NcfinAlpha

open NcfinAlpha

/-- Checked nominal proof certificate identified upstream as `nominal_df_ncfin`. -/
@[expose]
noncomputable def nominalDfNcfin (x : Var) (A : Class) (dv_A_x : x ∉ A.fv) :
    Nominal.NPrf
      (.classEq (synCncfin A)
        (synCio x (synWa (.classMem (.cv x) (synCnnc)) (.classMem A (.cv x))))) :=
  by
  exact Nominal.alphaClassEq <| TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
      (TAlphaWff.objMem
          (TAlphaVar.there
              (freshVar_injective (((Class.cab (alphaDummy001 A) (Wff.classEq (Class.cab
                  (alphaDummy000 A) (synWa (Wff.classMem (Class.cv (alphaDummy000 A)) (synCnnc))
                  (Wff.classMem A (Class.cv (alphaDummy000 A))))) (synCsn (Class.cv (alphaDummy001
                  A)))))).fv) (by decide))
              (freshVar_injective (((Class.cab (alphaDummy002 x A) (Wff.classEq (Class.cab x (synWa
                  (Wff.classMem (Class.cv x) (synCnnc)) (Wff.classMem A (Class.cv x)))) (synCsn
                  (Class.cv (alphaDummy002 x A)))))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
        TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
    TAlphaClass.cab <|
    TAlphaWff.classEq (TAlphaClass.cab (TAlphaWff.neg (splitAlpha0001 x A dv_A_x))) <|
    TAlphaClass.cab <| TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
    TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0010 A) 0))
      (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0011 x A) 0)) <| TAlphaVar.here _ _ _

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
