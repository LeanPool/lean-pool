/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.AlphaSupport.NAR4C068C001Part013Stage1

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C068C001Part013`. -/


section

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

theorem nb068_alphaDummy_020_ne_027 : nb068AlphaDummy020 ≠ nb068AlphaDummy027 := by
  unfold nb068AlphaDummy027
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0018 0)

theorem nb068_alphaDummy_023_ne_028 (x y : Var) :
    (nb068AlphaDummy023 x y) ≠ (nb068AlphaDummy028 x y) := by
  unfold nb068AlphaDummy028
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0019 x y) 0)

theorem nb068_alphaDummy_020_ne_025 : nb068AlphaDummy020 ≠ nb068AlphaDummy025 := by
  unfold nb068AlphaDummy025
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0016 0)

theorem nb068_alphaDummy_023_ne_026 (x y : Var) :
    (nb068AlphaDummy023 x y) ≠ (nb068AlphaDummy026 x y) := by
  unfold nb068AlphaDummy026
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0017 x y) 0)

theorem nb068_alphaDummy_021_ne_027 : nb068AlphaDummy021 ≠ nb068AlphaDummy027 := by
  unfold nb068AlphaDummy027
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0022 0)

theorem nb068_alphaDummy_024_ne_028 (x y : Var) :
    (nb068AlphaDummy024 x y) ≠ (nb068AlphaDummy028 x y) := by
  unfold nb068AlphaDummy028
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0023 x y) 0)

theorem nb068_alphaDummy_021_ne_025 : nb068AlphaDummy021 ≠ nb068AlphaDummy025 := by
  unfold nb068AlphaDummy025
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0020 0)

theorem nb068_alphaDummy_024_ne_026 (x y : Var) :
    (nb068AlphaDummy024 x y) ≠ (nb068AlphaDummy026 x y) := by
  unfold nb068AlphaDummy026
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0021 x y) 0)

theorem nb068_alphaDummy_020_ne_031 : nb068AlphaDummy020 ≠ nb068AlphaDummy031 := by
  unfold nb068AlphaDummy031
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0026 0)

theorem nb068_alphaDummy_023_ne_032 (x y : Var) :
    (nb068AlphaDummy023 x y) ≠ (nb068AlphaDummy032 x y) := by
  unfold nb068AlphaDummy032
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0027 x y) 0)

theorem nb068_alphaDummy_020_ne_029 : nb068AlphaDummy020 ≠ nb068AlphaDummy029 := by
  unfold nb068AlphaDummy029
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0024 0)

theorem nb068_alphaDummy_023_ne_030 (x y : Var) :
    (nb068AlphaDummy023 x y) ≠ (nb068AlphaDummy030 x y) := by
  unfold nb068AlphaDummy030
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0025 x y) 0)

theorem nb068_alphaDummy_021_ne_033 : nb068AlphaDummy021 ≠ nb068AlphaDummy033 := by
  unfold nb068AlphaDummy033
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0030 0)

theorem nb068_alphaDummy_024_ne_034 (x y : Var) :
    (nb068AlphaDummy024 x y) ≠ (nb068AlphaDummy034 x y) := by
  unfold nb068AlphaDummy034
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0031 x y) 0)

theorem nb068_alphaDummy_021_ne_029 : nb068AlphaDummy021 ≠ nb068AlphaDummy029 := by
  unfold nb068AlphaDummy029
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0028 0)

theorem nb068_alphaDummy_024_ne_030 (x y : Var) :
    (nb068AlphaDummy024 x y) ≠ (nb068AlphaDummy030 x y) := by
  unfold nb068AlphaDummy030
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0029 x y) 0)

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0000`. -/
@[expose]
noncomputable def nb068SplitAlpha0000 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy021), (nb068AlphaDummy024 x y)),
        ((nb068AlphaDummy020), (nb068AlphaDummy023 x y)),
        ((nb068AlphaDummy019), (nb068AlphaDummy022 x y)),
        ((nb068AlphaDummy017), (nb068AlphaDummy018 x y)),
        ((nb068AlphaDummy013), (nb068AlphaDummy015 x y)),
        ((nb068AlphaDummy014), (nb068AlphaDummy016 x y)),
        ((nb068AlphaDummy006), (nb068AlphaDummy008 x y)),
        ((nb068AlphaDummy005), (nb068AlphaDummy007 x y)),
        ((nb068AlphaDummy011), (nb068AlphaDummy012 x y)),
        ((nb068AlphaDummy009), (nb068AlphaDummy010 x y)),
        ((nb068AlphaDummy002), y), ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classEq
          (synCin (Class.cv (nb068AlphaDummy020)) (Class.cv (nb068AlphaDummy021)))
          (synC0)) (Wff.neg (Wff.classEq (Class.cv (nb068AlphaDummy019))
            (synCun (Class.cv (nb068AlphaDummy020)) (Class.cv (nb068AlphaDummy021))))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (nb068AlphaDummy023 x y))
            (Class.cv (nb068AlphaDummy024 x y))) (synC0)) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy022 x y))
            (synCun (Class.cv (nb068AlphaDummy023 x y))
              (Class.cv (nb068AlphaDummy024 x y)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb068_alphaDummy_020_ne_027 (nb068_alphaDummy_023_ne_028 x y) <|
              TAlphaVar.there nb068_alphaDummy_020_ne_025 (nb068_alphaDummy_023_ne_026 x y) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb068AlphaDummy013))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb068AlphaDummy015 x y))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb068_alphaDummy_021_ne_027 (nb068_alphaDummy_024_ne_028 x y) <|
          TAlphaVar.there nb068_alphaDummy_021_ne_025 (nb068_alphaDummy_024_ne_026 x y) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
  TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy013))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy015 x y))).fv ∪ ((synC1c)).fv) (by
            decide)) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy013))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy015 x y))).fv ∪ ((synC1c)).fv) (by
            decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_020_ne_031 (nb068_alphaDummy_023_ne_032 x y) <|
      TAlphaVar.there nb068_alphaDummy_020_ne_029 (nb068_alphaDummy_023_ne_030 x y) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy013))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy015 x y))).fv ∪ ((synC1c)).fv) (by
            decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conjSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cv <| TAlphaVar.there nb068_alphaDummy_021_ne_033 (nb068_alphaDummy_024_ne_034 x y) <|
  TAlphaVar.there nb068_alphaDummy_021_ne_029 (nb068_alphaDummy_024_ne_030 x y) <|
  TAlphaVar.here _ _ _


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C068C001Part014`. -/


section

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

theorem nb068_alphaDummy_001_ne_006 : nb068AlphaDummy001 ≠ nb068AlphaDummy006 := by
  unfold nb068AlphaDummy006
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0004 1)

theorem nb068_alphaDummy_x_ne_008 (x y : Var) : x ≠ (nb068AlphaDummy008 x y) := by
  unfold nb068AlphaDummy008
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0006 x y) 1)

theorem nb068_alphaDummy_001_ne_005 : nb068AlphaDummy001 ≠ nb068AlphaDummy005 := by
  unfold nb068AlphaDummy005
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0004 0)

theorem nb068_alphaDummy_x_ne_007 (x y : Var) : x ≠ (nb068AlphaDummy007 x y) := by
  unfold nb068AlphaDummy007
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0006 x y) 0)

theorem nb068_alphaDummy_001_ne_011 : nb068AlphaDummy001 ≠ nb068AlphaDummy011 := by
  unfold nb068AlphaDummy011
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0008 0)

theorem nb068_alphaDummy_x_ne_012 (x y : Var) : x ≠ (nb068AlphaDummy012 x y) := by
  unfold nb068AlphaDummy012
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0009 x y) 0)

theorem nb068_alphaDummy_001_ne_009 : nb068AlphaDummy001 ≠ nb068AlphaDummy009 := by
  unfold nb068AlphaDummy009
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0005 0)

theorem nb068_alphaDummy_x_ne_010 (x y : Var) : x ≠ (nb068AlphaDummy010 x y) := by
  unfold nb068AlphaDummy010
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0007 x y) 0)

theorem nb068_alphaDummy_006_ne_013 : nb068AlphaDummy006 ≠ nb068AlphaDummy013 := by
  unfold nb068AlphaDummy013
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0010 0)

theorem nb068_alphaDummy_008_ne_015 (x y : Var) :
    (nb068AlphaDummy008 x y) ≠ (nb068AlphaDummy015 x y) := by
  unfold nb068AlphaDummy015
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0011 x y) 0)

theorem nb068_alphaDummy_006_ne_014 : nb068AlphaDummy006 ≠ nb068AlphaDummy014 := by
  unfold nb068AlphaDummy014
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0010 1)

theorem nb068_alphaDummy_008_ne_016 (x y : Var) :
    (nb068AlphaDummy008 x y) ≠ (nb068AlphaDummy016 x y) := by
  unfold nb068AlphaDummy016
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0011 x y) 1)

theorem nb068_alphaDummy_013_ne_020 : nb068AlphaDummy013 ≠ nb068AlphaDummy020 := by
  unfold nb068AlphaDummy020
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0014 1)

theorem nb068_alphaDummy_015_ne_023 (x y : Var) :
    (nb068AlphaDummy015 x y) ≠ (nb068AlphaDummy023 x y) := by
  unfold nb068AlphaDummy023
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0015 x y) 1)

theorem nb068_alphaDummy_013_ne_019 : nb068AlphaDummy013 ≠ nb068AlphaDummy019 := by
  unfold nb068AlphaDummy019
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0014 0)

theorem nb068_alphaDummy_015_ne_022 (x y : Var) :
    (nb068AlphaDummy015 x y) ≠ (nb068AlphaDummy022 x y) := by
  unfold nb068AlphaDummy022
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0015 x y) 0)

theorem nb068_alphaDummy_013_ne_017 : nb068AlphaDummy013 ≠ nb068AlphaDummy017 := by
  unfold nb068AlphaDummy017
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0012 0)

theorem nb068_alphaDummy_015_ne_018 (x y : Var) :
    (nb068AlphaDummy015 x y) ≠ (nb068AlphaDummy018 x y) := by
  unfold nb068AlphaDummy018
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0013 x y) 0)

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0001`. -/
@[expose]
noncomputable def nb068SplitAlpha0001 (x : Var) (y : Var) (f : Var) (dv_x_y : x ≠ y) :
    TAlphaWff
      [((nb068AlphaDummy006), (nb068AlphaDummy008 x y)),
        ((nb068AlphaDummy005), (nb068AlphaDummy007 x y)),
        ((nb068AlphaDummy011), (nb068AlphaDummy012 x y)),
        ((nb068AlphaDummy009), (nb068AlphaDummy010 x y)),
        ((nb068AlphaDummy002), y), ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy006))
          (Class.cv (nb068AlphaDummy001))) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy005))
            (synCphi (Class.cv (nb068AlphaDummy006))))))
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy008 x y)) (Class.cv x)) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy007 x y))
            (synCphi (Class.cv (nb068AlphaDummy008 x y)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_001_ne_006 (nb068_alphaDummy_x_ne_008 x y) <|
      TAlphaVar.there nb068_alphaDummy_001_ne_005 (nb068_alphaDummy_x_ne_007 x y) <|
      TAlphaVar.there nb068_alphaDummy_001_ne_011 (nb068_alphaDummy_x_ne_012 x y) <|
      TAlphaVar.there nb068_alphaDummy_001_ne_009 (nb068_alphaDummy_x_ne_010 x y) <|
      TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide)) dv_x_y <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy001))).fv ∪ ((Class.cv
            (nb068AlphaDummy002))).fv) (by decide))
        (freshVar_injective (((Class.cv x)).fv ∪ ((Class.cv y)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_006_ne_013 (nb068_alphaDummy_008_ne_015 x y) <|
      TAlphaVar.there nb068_alphaDummy_006_ne_014 (nb068_alphaDummy_008_ne_016 x y) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy006))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy008 x y))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb068_alphaDummy_013_ne_020 (nb068_alphaDummy_015_ne_023 x y) <|
              TAlphaVar.there nb068_alphaDummy_013_ne_019 (nb068_alphaDummy_015_ne_022 x y) <|
              TAlphaVar.there nb068_alphaDummy_013_ne_017 (nb068_alphaDummy_015_ne_018 x y) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <|
          TAlphaWff.neg (nb068SplitAlpha0000 x y f)) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb068_alphaDummy_013_ne_017 (nb068_alphaDummy_015_ne_018 x y) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_013_ne_017 (nb068_alphaDummy_015_ne_018 x y) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_013_ne_017 (nb068_alphaDummy_015_ne_018 x y) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0002`. -/
@[expose]
noncomputable def nb068SplitAlpha0002 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy021), (nb068AlphaDummy024 x y)),
        ((nb068AlphaDummy020), (nb068AlphaDummy023 x y)),
        ((nb068AlphaDummy019), (nb068AlphaDummy022 x y)),
        ((nb068AlphaDummy017), (nb068AlphaDummy018 x y)),
        ((nb068AlphaDummy013), (nb068AlphaDummy015 x y)),
        ((nb068AlphaDummy014), (nb068AlphaDummy016 x y)),
        ((nb068AlphaDummy039), (nb068AlphaDummy040 x y)),
        ((nb068AlphaDummy037), (nb068AlphaDummy038 x y)),
        ((nb068AlphaDummy006), (nb068AlphaDummy008 x y)),
        ((nb068AlphaDummy005), (nb068AlphaDummy007 x y)),
        ((nb068AlphaDummy035), (nb068AlphaDummy036 x y)),
        ((nb068AlphaDummy009), (nb068AlphaDummy010 x y)),
        ((nb068AlphaDummy002), y), ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classEq
          (synCin (Class.cv (nb068AlphaDummy020)) (Class.cv (nb068AlphaDummy021)))
          (synC0)) (Wff.neg (Wff.classEq (Class.cv (nb068AlphaDummy019))
            (synCun (Class.cv (nb068AlphaDummy020)) (Class.cv (nb068AlphaDummy021))))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (nb068AlphaDummy023 x y))
            (Class.cv (nb068AlphaDummy024 x y))) (synC0)) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy022 x y))
            (synCun (Class.cv (nb068AlphaDummy023 x y))
              (Class.cv (nb068AlphaDummy024 x y)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb068_alphaDummy_020_ne_027 (nb068_alphaDummy_023_ne_028 x y) <|
              TAlphaVar.there nb068_alphaDummy_020_ne_025 (nb068_alphaDummy_023_ne_026 x y) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb068AlphaDummy013))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb068AlphaDummy015 x y))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb068_alphaDummy_021_ne_027 (nb068_alphaDummy_024_ne_028 x y) <|
          TAlphaVar.there nb068_alphaDummy_021_ne_025 (nb068_alphaDummy_024_ne_026 x y) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
  TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy013))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy015 x y))).fv ∪ ((synC1c)).fv) (by
            decide)) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy013))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy015 x y))).fv ∪ ((synC1c)).fv) (by
            decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_020_ne_031 (nb068_alphaDummy_023_ne_032 x y) <|
      TAlphaVar.there nb068_alphaDummy_020_ne_029 (nb068_alphaDummy_023_ne_030 x y) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy013))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy015 x y))).fv ∪ ((synC1c)).fv) (by
            decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conjSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cv <| TAlphaVar.there nb068_alphaDummy_021_ne_033 (nb068_alphaDummy_024_ne_034 x y) <|
  TAlphaVar.there nb068_alphaDummy_021_ne_029 (nb068_alphaDummy_024_ne_030 x y) <|
  TAlphaVar.here _ _ _

theorem nb068_alphaDummy_006_ne_039 : nb068AlphaDummy006 ≠ nb068AlphaDummy039 := by
  unfold nb068AlphaDummy039
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0040 0)

theorem nb068_alphaDummy_008_ne_040 (x y : Var) :
    (nb068AlphaDummy008 x y) ≠ (nb068AlphaDummy040 x y) := by
  unfold nb068AlphaDummy040
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0041 x y) 0)

theorem nb068_alphaDummy_006_ne_037 : nb068AlphaDummy006 ≠ nb068AlphaDummy037 := by
  unfold nb068AlphaDummy037
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0038 0)

theorem nb068_alphaDummy_008_ne_038 (x y : Var) :
    (nb068AlphaDummy008 x y) ≠ (nb068AlphaDummy038 x y) := by
  unfold nb068AlphaDummy038
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0039 x y) 0)

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0003`. -/
@[expose]
noncomputable def nb068SplitAlpha0003 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy039), (nb068AlphaDummy040 x y)),
        ((nb068AlphaDummy037), (nb068AlphaDummy038 x y)),
        ((nb068AlphaDummy006), (nb068AlphaDummy008 x y)),
        ((nb068AlphaDummy005), (nb068AlphaDummy007 x y)),
        ((nb068AlphaDummy035), (nb068AlphaDummy036 x y)),
        ((nb068AlphaDummy009), (nb068AlphaDummy010 x y)),
        ((nb068AlphaDummy002), y), ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy039))
          (synCphi (Class.cv (nb068AlphaDummy006)))) (Wff.neg
          (Wff.classMem (Class.cv (nb068AlphaDummy039))
            (synCphi (Class.cv (nb068AlphaDummy006))))))
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy040 x y))
          (synCphi (Class.cv (nb068AlphaDummy008 x y)))) (Wff.neg
          (Wff.classMem (Class.cv (nb068AlphaDummy040 x y))
            (synCphi (Class.cv (nb068AlphaDummy008 x y)))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_006_ne_013 (nb068_alphaDummy_008_ne_015 x y) <|
      TAlphaVar.there nb068_alphaDummy_006_ne_014 (nb068_alphaDummy_008_ne_016 x y) <|
      TAlphaVar.there nb068_alphaDummy_006_ne_039 (nb068_alphaDummy_008_ne_040 x y) <|
      TAlphaVar.there nb068_alphaDummy_006_ne_037 (nb068_alphaDummy_008_ne_038 x y) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy006))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy008 x y))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb068_alphaDummy_013_ne_020 (nb068_alphaDummy_015_ne_023 x y) <|
              TAlphaVar.there nb068_alphaDummy_013_ne_019 (nb068_alphaDummy_015_ne_022 x y) <|
              TAlphaVar.there nb068_alphaDummy_013_ne_017 (nb068_alphaDummy_015_ne_018 x y) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <|
          TAlphaWff.neg (nb068SplitAlpha0002 x y f)) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb068_alphaDummy_013_ne_017 (nb068_alphaDummy_015_ne_018 x y) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_013_ne_017 (nb068_alphaDummy_015_ne_018 x y) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_013_ne_017 (nb068_alphaDummy_015_ne_018 x y) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])

theorem nb068_alphaDummy_002_ne_003 : nb068AlphaDummy002 ≠ nb068AlphaDummy003 := by
  unfold nb068AlphaDummy003
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0002 0)

theorem nb068_alphaDummy_y_ne_004 (x y f : Var) : y ≠ (nb068AlphaDummy004 x y f) := by
  unfold nb068AlphaDummy004
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0003 x y f) 0)

theorem nb068_alphaDummy_001_ne_003 : nb068AlphaDummy001 ≠ nb068AlphaDummy003 := by
  unfold nb068AlphaDummy003
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0000 0)

theorem nb068_alphaDummy_x_ne_004 (x y f : Var) : x ≠ (nb068AlphaDummy004 x y f) := by
  unfold nb068AlphaDummy004
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0001 x y f) 0)

theorem nb068_alphaDummy_002_ne_006 : nb068AlphaDummy002 ≠ nb068AlphaDummy006 := by
  unfold nb068AlphaDummy006
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0032 1)

theorem nb068_alphaDummy_y_ne_008 (x y : Var) : y ≠ (nb068AlphaDummy008 x y) := by
  unfold nb068AlphaDummy008
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0034 x y) 1)

theorem nb068_alphaDummy_002_ne_005 : nb068AlphaDummy002 ≠ nb068AlphaDummy005 := by
  unfold nb068AlphaDummy005
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0032 0)

theorem nb068_alphaDummy_y_ne_007 (x y : Var) : y ≠ (nb068AlphaDummy007 x y) := by
  unfold nb068AlphaDummy007
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0034 x y) 0)

theorem nb068_alphaDummy_002_ne_035 : nb068AlphaDummy002 ≠ nb068AlphaDummy035 := by
  unfold nb068AlphaDummy035
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0036 0)

theorem nb068_alphaDummy_y_ne_036 (x y : Var) : y ≠ (nb068AlphaDummy036 x y) := by
  unfold nb068AlphaDummy036
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0037 x y) 0)

theorem nb068_alphaDummy_002_ne_009 : nb068AlphaDummy002 ≠ nb068AlphaDummy009 := by
  unfold nb068AlphaDummy009
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0033 0)

theorem nb068_alphaDummy_y_ne_010 (x y : Var) : y ≠ (nb068AlphaDummy010 x y) := by
  unfold nb068AlphaDummy010
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0035 x y) 0)

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0004`. -/
@[expose]
noncomputable def nb068SplitAlpha0004 (x : Var) (y : Var) (f : Var) (dv_x_y : x ≠ y) :
    TAlphaWff
      [((nb068AlphaDummy002), y), ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.classEq (Class.cv (nb068AlphaDummy003))
        (synCop (Class.cv (nb068AlphaDummy001)) (Class.cv (nb068AlphaDummy002))))
      (Wff.classEq (Class.cv (nb068AlphaDummy004 x y f))
        (synCop (Class.cv x) (Class.cv y))) :=
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there (Ne.symm nb068_alphaDummy_002_ne_003)
        (Ne.symm (nb068_alphaDummy_y_ne_004 x y f)) <| TAlphaVar.there
        (Ne.symm nb068_alphaDummy_001_ne_003) (Ne.symm (nb068_alphaDummy_x_ne_004 x y f)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex (TAlphaWff.neg (nb068SplitAlpha0001 x y f dv_x_y))) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conjSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_002_ne_006 (nb068_alphaDummy_y_ne_008 x y) <|
      TAlphaVar.there nb068_alphaDummy_002_ne_005 (nb068_alphaDummy_y_ne_007 x y) <|
      TAlphaVar.there nb068_alphaDummy_002_ne_035 (nb068_alphaDummy_y_ne_036 x y) <|
      TAlphaVar.there nb068_alphaDummy_002_ne_009 (nb068_alphaDummy_y_ne_010 x y) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy001))).fv ∪ ((Class.cv
            (nb068AlphaDummy002))).fv) (by decide))
        (freshVar_injective (((Class.cv x)).fv ∪ ((Class.cv y)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg (TAlphaWff.neg (nb068SplitAlpha0003 x y f))) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
