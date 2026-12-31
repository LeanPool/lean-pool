/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.AlphaSupport.NAR4C078C001Part042Stage1

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C078C001Part042`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb078_wpp_refl_0035`. -/
@[expose]
noncomputable def nb078WppRefl0035 (x : Var) (y : Var) (f : Var) :
    TReflOn
      [((nb078AlphaDummy007), (nb078AlphaDummy008 f)),
        ((nb078AlphaDummy005), (nb078AlphaDummy006 f)),
        ((nb078AlphaDummy000), f), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      ((synCid)).fv :=
  TEnvFresh.reflOn (nb078_compact_envfresh_0035 x y f)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0011`. -/
@[expose]
noncomputable def nb078SplitAlpha0011 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb078AlphaDummy023), (nb078AlphaDummy024 f)),
        ((nb078AlphaDummy021), (nb078AlphaDummy022 f)),
        ((nb078AlphaDummy010), (nb078AlphaDummy013 f)),
        ((nb078AlphaDummy009), (nb078AlphaDummy012 f)),
        ((nb078AlphaDummy015), (nb078AlphaDummy016 f)),
        ((nb078AlphaDummy000), f), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy023))
          (Class.cab (nb078AlphaDummy017)
            (synWrex (nb078AlphaDummy018) (Class.cv (nb078AlphaDummy009))
              (Wff.classEq (Class.cv (nb078AlphaDummy017))
                (synCphi (Class.cv (nb078AlphaDummy018))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy023)) (Class.cab (nb078AlphaDummy017)
              (synWrex (nb078AlphaDummy018) (Class.cv (nb078AlphaDummy009))
                (Wff.classEq (Class.cv (nb078AlphaDummy017))
                  (synCphi (Class.cv (nb078AlphaDummy018)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy024 f))
          (Class.cab (nb078AlphaDummy019 f)
            (synWrex (nb078AlphaDummy020 f) (Class.cv (nb078AlphaDummy012 f))
              (Wff.classEq (Class.cv (nb078AlphaDummy019 f))
                (synCphi (Class.cv (nb078AlphaDummy020 f))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy024 f))
            (Class.cab (nb078AlphaDummy019 f)
              (synWrex (nb078AlphaDummy020 f) (Class.cv (nb078AlphaDummy012 f))
                (Wff.classEq (Class.cv (nb078AlphaDummy019 f))
                  (synCphi (Class.cv (nb078AlphaDummy020 f))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_009_ne_018 (nb078_alphaDummy_012_ne_020 f) <|
      TAlphaVar.there nb078_alphaDummy_009_ne_017 (nb078_alphaDummy_012_ne_019 f) <|
      TAlphaVar.there nb078_alphaDummy_009_ne_023 (nb078_alphaDummy_012_ne_024 f) <|
      TAlphaVar.there nb078_alphaDummy_009_ne_021 (nb078_alphaDummy_012_ne_022 f) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy000))).fv ∪ ((synCcnv (Class.cv
            (nb078AlphaDummy000)))).fv) (by decide))
        (freshVar_injective (((Class.cv f)).fv ∪ ((synCcnv (Class.cv f))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy009))).fv ∪ ((Class.cv
            (nb078AlphaDummy010))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy012 f))).fv ∪ ((Class.cv (nb078AlphaDummy013
            f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_018_ne_025 (nb078_alphaDummy_020_ne_027 f) <|
      TAlphaVar.there nb078_alphaDummy_018_ne_026 (nb078_alphaDummy_020_ne_028 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy018))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy020 f))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_025_ne_032 (nb078_alphaDummy_027_ne_035 f) <|
              TAlphaVar.there nb078_alphaDummy_025_ne_031 (nb078_alphaDummy_027_ne_034 f) <|
              TAlphaVar.there nb078_alphaDummy_025_ne_029 (nb078_alphaDummy_027_ne_030 f) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_032_ne_039 (nb078_alphaDummy_035_ne_040 f) <|
                      TAlphaVar.there nb078_alphaDummy_032_ne_037 (nb078_alphaDummy_035_ne_038 f) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy025))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy027 f))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_033_ne_039 (nb078_alphaDummy_036_ne_040 f) <|
                  TAlphaVar.there nb078_alphaDummy_033_ne_037 (nb078_alphaDummy_036_ne_038 f) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy025))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy027 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy025))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy027 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_032_ne_043 (nb078_alphaDummy_035_ne_044 f) <|
              TAlphaVar.there nb078_alphaDummy_032_ne_041 (nb078_alphaDummy_035_ne_042 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy025))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy027 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_033_ne_045 (nb078_alphaDummy_036_ne_046 f) <|
          TAlphaVar.there nb078_alphaDummy_033_ne_041 (nb078_alphaDummy_036_ne_042 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_025_ne_029 (nb078_alphaDummy_027_ne_030 f) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_025_ne_029 (nb078_alphaDummy_027_ne_030 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_025_ne_029 (nb078_alphaDummy_027_ne_030 f) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C078C001Part043`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0012`. -/
@[expose]
noncomputable def nb078SplitAlpha0012 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb078AlphaDummy018), (nb078AlphaDummy020 f)),
        ((nb078AlphaDummy017), (nb078AlphaDummy019 f)),
        ((nb078AlphaDummy047), (nb078AlphaDummy048 f)),
        ((nb078AlphaDummy021), (nb078AlphaDummy022 f)),
        ((nb078AlphaDummy010), (nb078AlphaDummy013 f)),
        ((nb078AlphaDummy009), (nb078AlphaDummy012 f)),
        ((nb078AlphaDummy015), (nb078AlphaDummy016 f)),
        ((nb078AlphaDummy000), f), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy018))
          (Class.cv (nb078AlphaDummy010))) (Wff.neg
          (Wff.classEq (Class.cv (nb078AlphaDummy017))
            (synCun (synCphi (Class.cv (nb078AlphaDummy018))) (synCsn (synC0c))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy020 f))
          (Class.cv (nb078AlphaDummy013 f))) (Wff.neg
          (Wff.classEq (Class.cv (nb078AlphaDummy019 f))
            (synCun (synCphi (Class.cv (nb078AlphaDummy020 f))) (synCsn (synC0c)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_010_ne_018 (nb078_alphaDummy_013_ne_020 f) <|
      TAlphaVar.there nb078_alphaDummy_010_ne_017 (nb078_alphaDummy_013_ne_019 f) <|
      TAlphaVar.there nb078_alphaDummy_010_ne_047 (nb078_alphaDummy_013_ne_048 f) <|
      TAlphaVar.there nb078_alphaDummy_010_ne_021 (nb078_alphaDummy_013_ne_022 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy009))).fv ∪ ((Class.cv
            (nb078AlphaDummy010))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy012 f))).fv ∪ ((Class.cv (nb078AlphaDummy013
            f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_018_ne_025 (nb078_alphaDummy_020_ne_027 f) <|
          TAlphaVar.there nb078_alphaDummy_018_ne_026 (nb078_alphaDummy_020_ne_028 f) <|
          TAlphaVar.there nb078_alphaDummy_018_ne_051 (nb078_alphaDummy_020_ne_052 f) <|
          TAlphaVar.there nb078_alphaDummy_018_ne_049 (nb078_alphaDummy_020_ne_050 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb078AlphaDummy018))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb078AlphaDummy020 f))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
        (TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_025_ne_032 (nb078_alphaDummy_027_ne_035 f) <|
                  TAlphaVar.there nb078_alphaDummy_025_ne_031 (nb078_alphaDummy_027_ne_034 f) <|
                  TAlphaVar.there nb078_alphaDummy_025_ne_029 (nb078_alphaDummy_027_ne_030 f) <|
                  TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
                (TAlphaWff.classEq
                    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there nb078_alphaDummy_032_ne_039
                            (nb078_alphaDummy_035_ne_040 f) <| TAlphaVar.there
                            nb078_alphaDummy_032_ne_037 (nb078_alphaDummy_035_ne_038 f) <|
                          TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb078AlphaDummy025))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb078AlphaDummy027 f))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_033_ne_039 (nb078_alphaDummy_036_ne_040 f) <|
                      TAlphaVar.there nb078_alphaDummy_033_ne_037 (nb078_alphaDummy_036_ne_038 f) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy025))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy027 f))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy025))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy027 f))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_032_ne_043 (nb078_alphaDummy_035_ne_044 f) <|
                  TAlphaVar.there nb078_alphaDummy_032_ne_041 (nb078_alphaDummy_035_ne_042 f) <|
                  TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy025))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy027 f))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_033_ne_045 (nb078_alphaDummy_036_ne_046 f) <|
              TAlphaVar.there nb078_alphaDummy_033_ne_041 (nb078_alphaDummy_036_ne_042 f) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem
            (TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_025_ne_029 (nb078_alphaDummy_027_ne_030 f) <|
              TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_025_ne_029 (nb078_alphaDummy_027_ne_030 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_025_ne_029 (nb078_alphaDummy_027_ne_030 f) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C078C001Part044`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0013`. -/
@[expose]
noncomputable def nb078SplitAlpha0013 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb078AlphaDummy059), (nb078AlphaDummy060 f)),
        ((nb078AlphaDummy057), (nb078AlphaDummy058 f)),
        ((nb078AlphaDummy011), (nb078AlphaDummy014 f)),
        ((nb078AlphaDummy010), (nb078AlphaDummy013 f)),
        ((nb078AlphaDummy009), (nb078AlphaDummy012 f)),
        ((nb078AlphaDummy015), (nb078AlphaDummy016 f)),
        ((nb078AlphaDummy000), f), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy059))
          (Class.cab (nb078AlphaDummy053)
            (synWrex (nb078AlphaDummy054) (Class.cv (nb078AlphaDummy009))
              (Wff.classEq (Class.cv (nb078AlphaDummy053))
                (synCphi (Class.cv (nb078AlphaDummy054))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy059)) (Class.cab (nb078AlphaDummy053)
              (synWrex (nb078AlphaDummy054) (Class.cv (nb078AlphaDummy009))
                (Wff.classEq (Class.cv (nb078AlphaDummy053))
                  (synCphi (Class.cv (nb078AlphaDummy054)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy060 f))
          (Class.cab (nb078AlphaDummy055 f)
            (synWrex (nb078AlphaDummy056 f) (Class.cv (nb078AlphaDummy012 f))
              (Wff.classEq (Class.cv (nb078AlphaDummy055 f))
                (synCphi (Class.cv (nb078AlphaDummy056 f))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy060 f))
            (Class.cab (nb078AlphaDummy055 f)
              (synWrex (nb078AlphaDummy056 f) (Class.cv (nb078AlphaDummy012 f))
                (Wff.classEq (Class.cv (nb078AlphaDummy055 f))
                  (synCphi (Class.cv (nb078AlphaDummy056 f))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_009_ne_054 (nb078_alphaDummy_012_ne_056 f) <|
      TAlphaVar.there nb078_alphaDummy_009_ne_053 (nb078_alphaDummy_012_ne_055 f) <|
      TAlphaVar.there nb078_alphaDummy_009_ne_059 (nb078_alphaDummy_012_ne_060 f) <|
      TAlphaVar.there nb078_alphaDummy_009_ne_057 (nb078_alphaDummy_012_ne_058 f) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy000))).fv ∪ ((synCcnv (Class.cv
            (nb078AlphaDummy000)))).fv) (by decide))
        (freshVar_injective (((Class.cv f)).fv ∪ ((synCcnv (Class.cv f))).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy000))).fv ∪ ((synCcnv (Class.cv
            (nb078AlphaDummy000)))).fv) (by decide))
        (freshVar_injective (((Class.cv f)).fv ∪ ((synCcnv (Class.cv f))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy009))).fv ∪ ((Class.cv
            (nb078AlphaDummy011))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy012 f))).fv ∪ ((Class.cv (nb078AlphaDummy014
            f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_054_ne_061 (nb078_alphaDummy_056_ne_063 f) <|
      TAlphaVar.there nb078_alphaDummy_054_ne_062 (nb078_alphaDummy_056_ne_064 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy054))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy056 f))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_061_ne_068 (nb078_alphaDummy_063_ne_071 f) <|
              TAlphaVar.there nb078_alphaDummy_061_ne_067 (nb078_alphaDummy_063_ne_070 f) <|
              TAlphaVar.there nb078_alphaDummy_061_ne_065 (nb078_alphaDummy_063_ne_066 f) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_068_ne_075 (nb078_alphaDummy_071_ne_076 f) <|
                      TAlphaVar.there nb078_alphaDummy_068_ne_073 (nb078_alphaDummy_071_ne_074 f) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy061))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy063 f))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_069_ne_075 (nb078_alphaDummy_072_ne_076 f) <|
                  TAlphaVar.there nb078_alphaDummy_069_ne_073 (nb078_alphaDummy_072_ne_074 f) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy061))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy063 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy061))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy063 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_068_ne_079 (nb078_alphaDummy_071_ne_080 f) <|
              TAlphaVar.there nb078_alphaDummy_068_ne_077 (nb078_alphaDummy_071_ne_078 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy061))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy063 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_069_ne_081 (nb078_alphaDummy_072_ne_082 f) <|
          TAlphaVar.there nb078_alphaDummy_069_ne_077 (nb078_alphaDummy_072_ne_078 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_061_ne_065 (nb078_alphaDummy_063_ne_066 f) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_061_ne_065 (nb078_alphaDummy_063_ne_066 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_061_ne_065 (nb078_alphaDummy_063_ne_066 f) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
