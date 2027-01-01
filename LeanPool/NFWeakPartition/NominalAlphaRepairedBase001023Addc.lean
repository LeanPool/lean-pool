/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NominalAlphaTransport
public import LeanPool.NFWeakPartition.WPPCompactSyntaxFVExplicitPart010
public import LeanPool.NFWeakPartition.FocusedFVPaths

/-! NF weak partition development: NominalAlphaRepairedBase001023Addc. -/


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

/-! Shared variables, support facts, and alpha certificates for `nominalDfAddc`. -/


namespace AddcAlpha

/-- Bound variable `alphaDummy000` used by `nominalDfAddc`. -/
@[expose]
noncomputable def alphaDummy000 (A B : Class) : Var :=
  (freshVar ((A).fv ∪ (B).fv) 0)

/-- Bound variable `alphaDummy001` used by `nominalDfAddc`. -/
@[expose]
noncomputable def alphaDummy001 (A B : Class) : Var :=
  (freshVar ((A).fv ∪ (B).fv) 1)

/-- Bound variable `alphaDummy002` used by `nominalDfAddc`. -/
@[expose]
noncomputable def alphaDummy002 (A B : Class) : Var :=
  (freshVar ((A).fv ∪ (B).fv) 2)

/-- Bound variable `alphaDummy003` used by `nominalDfAddc`. -/
@[expose]
noncomputable def alphaDummy003 (A B : Class) : Var :=
  (freshVar (((synCnin (Class.cv (alphaDummy001 A B)) (Class.cv (alphaDummy002 A B)))).fv ∪
    ((synCnin (Class.cv (alphaDummy001 A B)) (Class.cv (alphaDummy002 A B)))).fv) 0)

/-- Bound variable `alphaDummy004` used by `nominalDfAddc`. -/
@[expose]
noncomputable def alphaDummy004 (y z : Var) : Var :=
  (freshVar (((synCnin (Class.cv y) (Class.cv z))).fv ∪ ((synCnin (Class.cv y) (Class.cv z))).fv) 0)

/-- Bound variable `alphaDummy005` used by `nominalDfAddc`. -/
@[expose]
noncomputable def alphaDummy005 (A B : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy001 A B))).fv ∪ ((Class.cv (alphaDummy002 A B))).fv) 0)

/-- Bound variable `alphaDummy006` used by `nominalDfAddc`. -/
@[expose]
noncomputable def alphaDummy006 (y z : Var) : Var :=
  (freshVar (((Class.cv y)).fv ∪ ((Class.cv z)).fv) 0)

/-- Bound variable `alphaDummy007` used by `nominalDfAddc`. -/
@[expose]
noncomputable def alphaDummy007 : Var :=
  (freshVar (((synCnin (synCvv) (synCcompl (synCvv)))).fv ∪ ((synCnin (synCvv)
    (synCcompl (synCvv)))).fv) 0)

/-- Bound variable `alphaDummy008` used by `nominalDfAddc`. -/
@[expose]
noncomputable def alphaDummy008 : Var :=
  (freshVar (((synCvv)).fv ∪ ((synCcompl (synCvv))).fv) 0)

/-- Bound variable `alphaDummy009` used by `nominalDfAddc`. -/
@[expose]
noncomputable def alphaDummy009 : Var :=
  (freshVar ((∅ : Finset Var)) 0)

/-- Bound variable `alphaDummy010` used by `nominalDfAddc`. -/
@[expose]
noncomputable def alphaDummy010 : Var :=
  (freshVar (((synCvv)).fv ∪ ((synCvv)).fv) 0)

/-- Bound variable `alphaDummy011` used by `nominalDfAddc`. -/
@[expose]
noncomputable def alphaDummy011 (A B : Class) : Var :=
  (freshVar (((synCcompl (Class.cv (alphaDummy001 A B)))).fv ∪
    ((synCcompl (Class.cv (alphaDummy002 A B)))).fv) 0)

/-- Bound variable `alphaDummy012` used by `nominalDfAddc`. -/
@[expose]
noncomputable def alphaDummy012 (y z : Var) : Var :=
  (freshVar (((synCcompl (Class.cv y))).fv ∪ ((synCcompl (Class.cv z))).fv) 0)

/-- Bound variable `alphaDummy013` used by `nominalDfAddc`. -/
@[expose]
noncomputable def alphaDummy013 (A B : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy001 A B))).fv ∪ ((Class.cv (alphaDummy001 A B))).fv) 0)

/-- Bound variable `alphaDummy014` used by `nominalDfAddc`. -/
@[expose]
noncomputable def alphaDummy014 (y : Var) : Var :=
  (freshVar (((Class.cv y)).fv ∪ ((Class.cv y)).fv) 0)

/-- Bound variable `alphaDummy015` used by `nominalDfAddc`. -/
@[expose]
noncomputable def alphaDummy015 (A B : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy002 A B))).fv ∪ ((Class.cv (alphaDummy002 A B))).fv) 0)

/-- Bound variable `alphaDummy016` used by `nominalDfAddc`. -/
@[expose]
noncomputable def alphaDummy016 (z : Var) : Var :=
  (freshVar (((Class.cv z)).fv ∪ ((Class.cv z)).fv) 0)

theorem fresh_013 (A B : Class) : (alphaDummy000 A B) ∉ ((A).fv ∪ (B).fv) := by
  exact freshVar_not_mem ((A).fv ∪ (B).fv) 0

theorem fresh_014 (A B : Class) : (alphaDummy001 A B) ∉ ((A).fv ∪ (B).fv) := by
  exact freshVar_not_mem ((A).fv ∪ (B).fv) 1

theorem fresh_015 (A B : Class) : (alphaDummy002 A B) ∉ ((A).fv ∪ (B).fv) := by
  exact freshVar_not_mem ((A).fv ∪ (B).fv) 2

theorem support_part_0000 (A B : Class) :
    (alphaDummy001 A B) ∈ (((synCnin (Class.cv (alphaDummy001 A B))
      (Class.cv (alphaDummy002 A B)))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    true_or]

theorem support_mem_0000 (A B : Class) :
    (alphaDummy001 A B) ∈ (((synCnin (Class.cv (alphaDummy001 A B))
      (Class.cv (alphaDummy002 A B)))).fv ∪ ((synCnin (Class.cv (alphaDummy001 A B))
      (Class.cv (alphaDummy002 A B)))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv (alphaDummy001 A B)) (Class.cv (alphaDummy002 A B)))).fv)
      (support_part_0000 A B))

theorem support_part_0001 (y z : Var) : y ∈ (((synCnin (Class.cv y) (Class.cv z))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    true_or]

theorem support_mem_0001 (y z : Var) :
    y ∈ (((synCnin (Class.cv y) (Class.cv z))).fv ∪ ((synCnin (Class.cv y) (Class.cv z))).fv) := by
  exact
    (Finset.mem_union_left (((synCnin (Class.cv y) (Class.cv z))).fv) (support_part_0001 y z))

theorem support_part_0002 (A B : Class) :
    (alphaDummy001 A B) ∈ (((Class.cv (alphaDummy001 A B))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0002 (A B : Class) :
    (alphaDummy001 A B) ∈ (((Class.cv (alphaDummy001 A B))).fv ∪
      ((Class.cv (alphaDummy002 A B))).fv) := by
  exact (Finset.mem_union_left (((Class.cv (alphaDummy002 A B))).fv) (support_part_0002 A B))

theorem support_part_0003 (y : Var) : y ∈ (((Class.cv y)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0003 (y z : Var) : y ∈ (((Class.cv y)).fv ∪ ((Class.cv z)).fv) := by
  exact (Finset.mem_union_left (((Class.cv z)).fv) (support_part_0003 y))

theorem support_part_0004 (A B : Class) :
    (alphaDummy002 A B) ∈ (((synCnin (Class.cv (alphaDummy001 A B))
      (Class.cv (alphaDummy002 A B)))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    or_true]

theorem support_mem_0004 (A B : Class) :
    (alphaDummy002 A B) ∈ (((synCnin (Class.cv (alphaDummy001 A B))
      (Class.cv (alphaDummy002 A B)))).fv ∪ ((synCnin (Class.cv (alphaDummy001 A B))
      (Class.cv (alphaDummy002 A B)))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv (alphaDummy001 A B)) (Class.cv (alphaDummy002 A B)))).fv)
      (support_part_0004 A B))

theorem support_part_0005 (y z : Var) : z ∈ (((synCnin (Class.cv y) (Class.cv z))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    or_true]

theorem support_mem_0005 (y z : Var) :
    z ∈ (((synCnin (Class.cv y) (Class.cv z))).fv ∪ ((synCnin (Class.cv y) (Class.cv z))).fv) := by
  exact
    (Finset.mem_union_left (((synCnin (Class.cv y) (Class.cv z))).fv) (support_part_0005 y z))

theorem support_part_0006 (A B : Class) :
    (alphaDummy002 A B) ∈ (((Class.cv (alphaDummy002 A B))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0006 (A B : Class) :
    (alphaDummy002 A B) ∈ (((Class.cv (alphaDummy001 A B))).fv ∪
      ((Class.cv (alphaDummy002 A B))).fv) := by
  exact (Finset.mem_union_right (((Class.cv (alphaDummy001 A B))).fv) (support_part_0006 A B))

theorem support_part_0007 (z : Var) : z ∈ (((Class.cv z)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0007 (y z : Var) : z ∈ (((Class.cv y)).fv ∪ ((Class.cv z)).fv) := by
  exact (Finset.mem_union_right (((Class.cv y)).fv) (support_part_0007 z))

theorem support_part_0008 (A B : Class) :
    (alphaDummy001 A B) ∈ (((synCcompl (Class.cv (alphaDummy001 A B)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0008 (A B : Class) :
    (alphaDummy001 A B) ∈ (((synCcompl (Class.cv (alphaDummy001 A B)))).fv ∪
      ((synCcompl (Class.cv (alphaDummy002 A B)))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (Class.cv (alphaDummy002 A B)))).fv) (support_part_0008 A
        B))

theorem support_part_0009 (y : Var) : y ∈ (((synCcompl (Class.cv y))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0009 (y z : Var) :
    y ∈ (((synCcompl (Class.cv y))).fv ∪ ((synCcompl (Class.cv z))).fv) := by
  exact (Finset.mem_union_left (((synCcompl (Class.cv z))).fv) (support_part_0009 y))

theorem support_part_0010 (A B : Class) :
    (alphaDummy001 A B) ∈ (((Class.cv (alphaDummy001 A B))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0010 (A B : Class) :
    (alphaDummy001 A B) ∈ (((Class.cv (alphaDummy001 A B))).fv ∪
      ((Class.cv (alphaDummy001 A B))).fv) := by
  exact (Finset.mem_union_left (((Class.cv (alphaDummy001 A B))).fv) (support_part_0010 A B))

theorem support_part_0011 (y : Var) : y ∈ (((Class.cv y)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0011 (y : Var) : y ∈ (((Class.cv y)).fv ∪ ((Class.cv y)).fv) := by
  exact (Finset.mem_union_left (((Class.cv y)).fv) (support_part_0011 y))

theorem support_part_0012 (A B : Class) :
    (alphaDummy002 A B) ∈ (((synCcompl (Class.cv (alphaDummy002 A B)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0012 (A B : Class) :
    (alphaDummy002 A B) ∈ (((synCcompl (Class.cv (alphaDummy001 A B)))).fv ∪
      ((synCcompl (Class.cv (alphaDummy002 A B)))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (Class.cv (alphaDummy001 A B)))).fv) (support_part_0012 A
        B))

theorem support_part_0013 (z : Var) : z ∈ (((synCcompl (Class.cv z))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0013 (y z : Var) :
    z ∈ (((synCcompl (Class.cv y))).fv ∪ ((synCcompl (Class.cv z))).fv) := by
  exact (Finset.mem_union_right (((synCcompl (Class.cv y))).fv) (support_part_0013 z))

theorem support_part_0014 (A B : Class) :
    (alphaDummy002 A B) ∈ (((Class.cv (alphaDummy002 A B))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0014 (A B : Class) :
    (alphaDummy002 A B) ∈ (((Class.cv (alphaDummy002 A B))).fv ∪
      ((Class.cv (alphaDummy002 A B))).fv) := by
  exact (Finset.mem_union_left (((Class.cv (alphaDummy002 A B))).fv) (support_part_0014 A B))

theorem support_part_0015 (z : Var) : z ∈ (((Class.cv z)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0015 (z : Var) : z ∈ (((Class.cv z)).fv ∪ ((Class.cv z)).fv) := by
  exact (Finset.mem_union_left (((Class.cv z)).fv) (support_part_0015 z))

/-- Alpha certificate `splitAlpha0000` used by `nominalDfAddc`. -/
@[expose]
noncomputable def splitAlpha0000 (x y z : Var) (A B : Class) (dv_x_y : x ≠ y) (dv_x_z : x ≠ z)
    (dv_y_z : y ≠ z) :
    TAlphaWff [((alphaDummy002 A B), z), ((alphaDummy001 A B), y), ((alphaDummy000 A B), x)]
      (Wff.imp (Wff.classEq (synCin (Class.cv (alphaDummy001 A B)) (Class.cv (alphaDummy002 A B)))
      (synC0)) (Wff.neg (Wff.classEq (Class.cv (alphaDummy000 A B))
      (synCun (Class.cv (alphaDummy001 A B)) (Class.cv (alphaDummy002 A B))))))
      (Wff.imp (Wff.classEq (synCin (Class.cv y) (Class.cv z)) (synC0))
      (Wff.neg (Wff.classEq (Class.cv x) (synCun (Class.cv y) (Class.cv z))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0002 A B) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0003 y z) 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0000 A B) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0001 y z) 0)) <|
              TAlphaVar.there (freshVar_injective ((A).fv ∪ (B).fv) (by decide)) dv_y_z <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.cv <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0006 A B) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0007 y z) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0004 A B) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0005 y z) 0)) <| TAlphaVar.here _ _ _) <|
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
    (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective ((A).fv ∪ (B).fv) (by decide)) dv_x_z <|
      TAlphaVar.there (freshVar_injective ((A).fv ∪ (B).fv) (by decide)) dv_x_y <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0010 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0011 y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0008 A B) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0009 y z) 0)) <|
      TAlphaVar.there (freshVar_injective ((A).fv ∪ (B).fv) (by decide)) dv_y_z <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0014 A B) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0015 z) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0012 A B) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 y z) 0)) <| TAlphaVar.here _ _ _

end AddcAlpha

open AddcAlpha

/-- Checked nominal proof certificate identified upstream as `nominal_df_addc`. -/
@[expose]
noncomputable def nominalDfAddc (x : Var) (y : Var) (z : Var) (A : Class) (B : Class)
    (dv_A_x : x ∉ A.fv) (dv_A_y : y ∉ A.fv) (dv_A_z : z ∉ A.fv) (dv_B_x : x ∉ B.fv)
    (dv_B_y : y ∉ B.fv) (dv_B_z : z ∉ B.fv) (dv_x_y : x ≠ y) (dv_x_z : x ≠ z)
    (dv_y_z : y ≠ z) :
    Nominal.NPrf
      (.classEq (synCplc A B) (.cab x (synWrex y A (synWrex z B
              (synWa (.classEq (synCin (.cv y) (.cv z)) (synC0))
                (.classEq (.cv x) (synCun (.cv y) (.cv z)))))))) :=
  by
  have fresh_013 := fresh_013 A B
  have fresh_014 := fresh_014 A B
  have fresh_015 := fresh_015 A B
  exact Nominal.alphaClassEq <| TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
      (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
        TAlphaClass.reflOfFvFresh _ _
          (by
            intro a b h hne
            simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
            repeat' ((rcases h with ⟨rfl, rfl⟩))
            all_goals aesop)) <| TAlphaWff.ex <| TAlphaWff.conj
      (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
        TAlphaClass.reflOfFvFresh _ _
          (by
            intro a b h hne
            simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
            repeat' ((rcases h with ⟨rfl, rfl⟩))
            all_goals aesop)) <| TAlphaWff.neg (splitAlpha0000 x y z A B dv_x_y dv_x_z dv_y_z)

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
