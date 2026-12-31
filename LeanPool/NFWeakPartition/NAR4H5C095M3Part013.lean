/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NAR4H5C095M3Part012

/-! NF weak partition development: NAR4H5C095M3Part013. -/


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

/-- Checked nominal proof certificate identified upstream as `nb095_split_alpha_0011`. -/
@[expose]
noncomputable def nb095SplitAlpha0011 (x : Var) (u : Var) (D : Class) (R : Class)
    (S_cls : Class) (f : Var) (E : Class) :
    TAlphaWff
      [((nb095AlphaDummy025 D R S_cls E), (nb095AlphaDummy026 f)),
        ((nb095AlphaDummy023 D R S_cls E), (nb095AlphaDummy024 f)),
        ((nb095AlphaDummy012 D R S_cls E), (nb095AlphaDummy015 f)),
        ((nb095AlphaDummy011 D R S_cls E), (nb095AlphaDummy014 f)),
        ((nb095AlphaDummy017 D R S_cls E), (nb095AlphaDummy018 f)),
        ((nb095AlphaDummy001 D R S_cls E), u),
        ((nb095AlphaDummy002 D R S_cls E), x),
        ((nb095AlphaDummy000 D R S_cls E), f)]
      (Wff.imp (Wff.classMem (Class.cv (nb095AlphaDummy025 D R S_cls E))
          (Class.cab (nb095AlphaDummy019 D R S_cls E)
            (synWrex (nb095AlphaDummy020 D R S_cls E)
              (Class.cv (nb095AlphaDummy011 D R S_cls E))
              (Wff.classEq (Class.cv (nb095AlphaDummy019 D R S_cls E))
                (synCphi (Class.cv (nb095AlphaDummy020 D R S_cls E))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb095AlphaDummy025 D R S_cls E))
            (Class.cab (nb095AlphaDummy019 D R S_cls E)
              (synWrex (nb095AlphaDummy020 D R S_cls E)
                (Class.cv (nb095AlphaDummy011 D R S_cls E))
                (Wff.classEq (Class.cv (nb095AlphaDummy019 D R S_cls E))
                  (synCphi (Class.cv (nb095AlphaDummy020 D R S_cls E)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb095AlphaDummy026 f))
          (Class.cab (nb095AlphaDummy021 f)
            (synWrex (nb095AlphaDummy022 f) (Class.cv (nb095AlphaDummy014 f))
              (Wff.classEq (Class.cv (nb095AlphaDummy021 f))
                (synCphi (Class.cv (nb095AlphaDummy022 f))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb095AlphaDummy026 f))
            (Class.cab (nb095AlphaDummy021 f)
              (synWrex (nb095AlphaDummy022 f) (Class.cv (nb095AlphaDummy014 f))
                (Wff.classEq (Class.cv (nb095AlphaDummy021 f))
                  (synCphi (Class.cv (nb095AlphaDummy022 f))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_011_ne_020 D R S_cls E) (nb095_alphaDummy_014_ne_022 f) <|
      TAlphaVar.there (nb095_alphaDummy_011_ne_019 D R S_cls E) (nb095_alphaDummy_014_ne_021 f) <|
      TAlphaVar.there (nb095_alphaDummy_011_ne_025 D R S_cls E) (nb095_alphaDummy_014_ne_026 f) <|
      TAlphaVar.there (nb095_alphaDummy_011_ne_023 D R S_cls E) (nb095_alphaDummy_014_ne_024 f) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (nb095AlphaDummy000 D R S_cls E))).fv ∪ ((synCcnv (Class.cv
            (nb095AlphaDummy000 D R S_cls E)))).fv) (by decide))
        (freshVar_injective (((Class.cv f)).fv ∪ ((synCcnv (Class.cv f))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb095AlphaDummy011 D R S_cls E))).fv ∪ ((Class.cv
            (nb095AlphaDummy012 D R S_cls E))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb095AlphaDummy014 f))).fv ∪ ((Class.cv (nb095AlphaDummy015
            f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_020_ne_027 D R S_cls E) (nb095_alphaDummy_022_ne_029 f) <|
      TAlphaVar.there (nb095_alphaDummy_020_ne_028 D R S_cls E) (nb095_alphaDummy_022_ne_030 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb095AlphaDummy020 D R S_cls E))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb095AlphaDummy022 f))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb095_alphaDummy_027_ne_034 D R S_cls E)
                (nb095_alphaDummy_029_ne_037 f) <| TAlphaVar.there
                (nb095_alphaDummy_027_ne_033 D R S_cls E) (nb095_alphaDummy_029_ne_036 f) <|
              TAlphaVar.there (nb095_alphaDummy_027_ne_031 D R S_cls E)
                (nb095_alphaDummy_029_ne_032 f) <| TAlphaVar.here _ _ _) <| TAlphaWff.ex <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb095_alphaDummy_034_ne_041 D R S_cls E)
                        (nb095_alphaDummy_037_ne_042 f) <| TAlphaVar.there
                        (nb095_alphaDummy_034_ne_039 D R S_cls E) (nb095_alphaDummy_037_ne_040 f) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb095AlphaDummy027 D R S_cls E))).fv ∪
                            ((synC1c)).fv) (by decide))
                        (freshVar_injective (((Class.cv (nb095AlphaDummy029 f))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb095_alphaDummy_035_ne_041 D R S_cls E)
                    (nb095_alphaDummy_038_ne_042 f) <| TAlphaVar.there
                    (nb095_alphaDummy_035_ne_039 D R S_cls E) (nb095_alphaDummy_038_ne_040 f) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb095AlphaDummy027 D R S_cls E))).fv ∪
                    ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (nb095AlphaDummy029 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb095AlphaDummy027 D R S_cls E))).fv ∪
                    ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (nb095AlphaDummy029 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb095_alphaDummy_034_ne_045 D R S_cls E)
                (nb095_alphaDummy_037_ne_046 f) <| TAlphaVar.there
                (nb095_alphaDummy_034_ne_043 D R S_cls E) (nb095_alphaDummy_037_ne_044 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb095AlphaDummy027 D R S_cls E))).fv ∪
                    ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (nb095AlphaDummy029 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb095_alphaDummy_035_ne_047 D R S_cls E)
            (nb095_alphaDummy_038_ne_048 f) <| TAlphaVar.there
            (nb095_alphaDummy_035_ne_043 D R S_cls E) (nb095_alphaDummy_038_ne_044 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <| TAlphaVar.there (nb095_alphaDummy_027_ne_031 D R S_cls E)
            (nb095_alphaDummy_029_ne_032 f) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_027_ne_031 D R S_cls E) (nb095_alphaDummy_029_ne_032 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_027_ne_031 D R S_cls E) (nb095_alphaDummy_029_ne_032 f) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])

/-- Checked nominal proof certificate identified upstream as `nb095_split_alpha_0012`. -/
@[expose]
noncomputable def nb095SplitAlpha0012 (x : Var) (u : Var) (D : Class) (R : Class)
    (S_cls : Class) (f : Var) (E : Class) :
    TAlphaWff
      [((nb095AlphaDummy020 D R S_cls E), (nb095AlphaDummy022 f)),
        ((nb095AlphaDummy019 D R S_cls E), (nb095AlphaDummy021 f)),
        ((nb095AlphaDummy049 D R S_cls E), (nb095AlphaDummy050 f)),
        ((nb095AlphaDummy023 D R S_cls E), (nb095AlphaDummy024 f)),
        ((nb095AlphaDummy012 D R S_cls E), (nb095AlphaDummy015 f)),
        ((nb095AlphaDummy011 D R S_cls E), (nb095AlphaDummy014 f)),
        ((nb095AlphaDummy017 D R S_cls E), (nb095AlphaDummy018 f)),
        ((nb095AlphaDummy001 D R S_cls E), u),
        ((nb095AlphaDummy002 D R S_cls E), x),
        ((nb095AlphaDummy000 D R S_cls E), f)]
      (Wff.imp (Wff.classMem (Class.cv (nb095AlphaDummy020 D R S_cls E))
          (Class.cv (nb095AlphaDummy012 D R S_cls E))) (Wff.neg
          (Wff.classEq (Class.cv (nb095AlphaDummy019 D R S_cls E))
            (synCun (synCphi (Class.cv (nb095AlphaDummy020 D R S_cls E)))
              (synCsn (synC0c))))))
      (Wff.imp (Wff.classMem (Class.cv (nb095AlphaDummy022 f))
          (Class.cv (nb095AlphaDummy015 f))) (Wff.neg
          (Wff.classEq (Class.cv (nb095AlphaDummy021 f))
            (synCun (synCphi (Class.cv (nb095AlphaDummy022 f))) (synCsn (synC0c)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_012_ne_020 D R S_cls E) (nb095_alphaDummy_015_ne_022 f) <|
      TAlphaVar.there (nb095_alphaDummy_012_ne_019 D R S_cls E) (nb095_alphaDummy_015_ne_021 f) <|
      TAlphaVar.there (nb095_alphaDummy_012_ne_049 D R S_cls E) (nb095_alphaDummy_015_ne_050 f) <|
      TAlphaVar.there (nb095_alphaDummy_012_ne_023 D R S_cls E) (nb095_alphaDummy_015_ne_024 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb095AlphaDummy011 D R S_cls E))).fv ∪ ((Class.cv
            (nb095AlphaDummy012 D R S_cls E))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb095AlphaDummy014 f))).fv ∪ ((Class.cv (nb095AlphaDummy015
            f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb095_alphaDummy_020_ne_027 D R S_cls E)
            (nb095_alphaDummy_022_ne_029 f) <| TAlphaVar.there
            (nb095_alphaDummy_020_ne_028 D R S_cls E) (nb095_alphaDummy_022_ne_030 f) <|
          TAlphaVar.there (nb095_alphaDummy_020_ne_053 D R S_cls E)
            (nb095_alphaDummy_022_ne_054 f) <| TAlphaVar.there
            (nb095_alphaDummy_020_ne_051 D R S_cls E) (nb095_alphaDummy_022_ne_052 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb095AlphaDummy020 D R S_cls E))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb095AlphaDummy022 f))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
        (TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb095_alphaDummy_027_ne_034 D R S_cls E)
                    (nb095_alphaDummy_029_ne_037 f) <| TAlphaVar.there
                    (nb095_alphaDummy_027_ne_033 D R S_cls E) (nb095_alphaDummy_029_ne_036 f) <|
                  TAlphaVar.there (nb095_alphaDummy_027_ne_031 D R S_cls E)
                    (nb095_alphaDummy_029_ne_032 f) <| TAlphaVar.here _ _ _) <| TAlphaWff.ex <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
                (TAlphaWff.classEq
                    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there
                            (nb095_alphaDummy_034_ne_041 D R S_cls E)
                            (nb095_alphaDummy_037_ne_042 f) <| TAlphaVar.there
                            (nb095_alphaDummy_034_ne_039 D R S_cls E)
                            (nb095_alphaDummy_037_ne_040 f) <| TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb095AlphaDummy027 D R S_cls E))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb095AlphaDummy029 f))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <| TAlphaVar.there (nb095_alphaDummy_035_ne_041 D R S_cls E)
                        (nb095_alphaDummy_038_ne_042 f) <| TAlphaVar.there
                        (nb095_alphaDummy_035_ne_039 D R S_cls E) (nb095_alphaDummy_038_ne_040 f) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb095AlphaDummy027 D R S_cls E))).fv ∪
                        ((synC1c)).fv) (by decide))
                    (freshVar_injective (((Class.cv (nb095AlphaDummy029 f))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb095AlphaDummy027 D R S_cls E))).fv ∪
                        ((synC1c)).fv) (by decide))
                    (freshVar_injective (((Class.cv (nb095AlphaDummy029 f))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb095_alphaDummy_034_ne_045 D R S_cls E)
                    (nb095_alphaDummy_037_ne_046 f) <| TAlphaVar.there
                    (nb095_alphaDummy_034_ne_043 D R S_cls E) (nb095_alphaDummy_037_ne_044 f) <|
                  TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb095AlphaDummy027 D R S_cls E))).fv ∪
                        ((synC1c)).fv) (by decide))
                    (freshVar_injective (((Class.cv (nb095AlphaDummy029 f))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb095_alphaDummy_035_ne_047 D R S_cls E)
                (nb095_alphaDummy_038_ne_048 f) <| TAlphaVar.there
                (nb095_alphaDummy_035_ne_043 D R S_cls E) (nb095_alphaDummy_038_ne_044 f) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem
            (TAlphaClass.cv <| TAlphaVar.there (nb095_alphaDummy_027_ne_031 D R S_cls E)
                (nb095_alphaDummy_029_ne_032 f) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb095_alphaDummy_027_ne_031 D R S_cls E)
            (nb095_alphaDummy_029_ne_032 f) <| TAlphaVar.here _ _ _) <| TAlphaWff.neg <|
      TAlphaWff.classMem
        (TAlphaClass.cv <| TAlphaVar.there (nb095_alphaDummy_027_ne_031 D R S_cls E)
            (nb095_alphaDummy_029_ne_032 f) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])

/-- Checked nominal proof certificate identified upstream as `nb095_split_alpha_0013`. -/
@[expose]
noncomputable def nb095SplitAlpha0013 (x : Var) (u : Var) (D : Class) (R : Class)
    (S_cls : Class) (f : Var) (E : Class) :
    TAlphaWff
      [((nb095AlphaDummy061 D R S_cls E), (nb095AlphaDummy062 f)),
        ((nb095AlphaDummy059 D R S_cls E), (nb095AlphaDummy060 f)),
        ((nb095AlphaDummy013 D R S_cls E), (nb095AlphaDummy016 f)),
        ((nb095AlphaDummy012 D R S_cls E), (nb095AlphaDummy015 f)),
        ((nb095AlphaDummy011 D R S_cls E), (nb095AlphaDummy014 f)),
        ((nb095AlphaDummy017 D R S_cls E), (nb095AlphaDummy018 f)),
        ((nb095AlphaDummy001 D R S_cls E), u),
        ((nb095AlphaDummy002 D R S_cls E), x),
        ((nb095AlphaDummy000 D R S_cls E), f)]
      (Wff.imp (Wff.classMem (Class.cv (nb095AlphaDummy061 D R S_cls E))
          (Class.cab (nb095AlphaDummy055 D R S_cls E)
            (synWrex (nb095AlphaDummy056 D R S_cls E)
              (Class.cv (nb095AlphaDummy011 D R S_cls E))
              (Wff.classEq (Class.cv (nb095AlphaDummy055 D R S_cls E))
                (synCphi (Class.cv (nb095AlphaDummy056 D R S_cls E))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb095AlphaDummy061 D R S_cls E))
            (Class.cab (nb095AlphaDummy055 D R S_cls E)
              (synWrex (nb095AlphaDummy056 D R S_cls E)
                (Class.cv (nb095AlphaDummy011 D R S_cls E))
                (Wff.classEq (Class.cv (nb095AlphaDummy055 D R S_cls E))
                  (synCphi (Class.cv (nb095AlphaDummy056 D R S_cls E)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb095AlphaDummy062 f))
          (Class.cab (nb095AlphaDummy057 f)
            (synWrex (nb095AlphaDummy058 f) (Class.cv (nb095AlphaDummy014 f))
              (Wff.classEq (Class.cv (nb095AlphaDummy057 f))
                (synCphi (Class.cv (nb095AlphaDummy058 f))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb095AlphaDummy062 f))
            (Class.cab (nb095AlphaDummy057 f)
              (synWrex (nb095AlphaDummy058 f) (Class.cv (nb095AlphaDummy014 f))
                (Wff.classEq (Class.cv (nb095AlphaDummy057 f))
                  (synCphi (Class.cv (nb095AlphaDummy058 f))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_011_ne_056 D R S_cls E) (nb095_alphaDummy_014_ne_058 f) <|
      TAlphaVar.there (nb095_alphaDummy_011_ne_055 D R S_cls E) (nb095_alphaDummy_014_ne_057 f) <|
      TAlphaVar.there (nb095_alphaDummy_011_ne_061 D R S_cls E) (nb095_alphaDummy_014_ne_062 f) <|
      TAlphaVar.there (nb095_alphaDummy_011_ne_059 D R S_cls E) (nb095_alphaDummy_014_ne_060 f) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (nb095AlphaDummy000 D R S_cls E))).fv ∪ ((synCcnv (Class.cv
            (nb095AlphaDummy000 D R S_cls E)))).fv) (by decide))
        (freshVar_injective (((Class.cv f)).fv ∪ ((synCcnv (Class.cv f))).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (nb095AlphaDummy000 D R S_cls E))).fv ∪ ((synCcnv (Class.cv
            (nb095AlphaDummy000 D R S_cls E)))).fv) (by decide))
        (freshVar_injective (((Class.cv f)).fv ∪ ((synCcnv (Class.cv f))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb095AlphaDummy011 D R S_cls E))).fv ∪ ((Class.cv
            (nb095AlphaDummy013 D R S_cls E))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb095AlphaDummy014 f))).fv ∪ ((Class.cv (nb095AlphaDummy016
            f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_056_ne_063 D R S_cls E) (nb095_alphaDummy_058_ne_065 f) <|
      TAlphaVar.there (nb095_alphaDummy_056_ne_064 D R S_cls E) (nb095_alphaDummy_058_ne_066 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb095AlphaDummy056 D R S_cls E))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb095AlphaDummy058 f))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb095_alphaDummy_063_ne_070 D R S_cls E)
                (nb095_alphaDummy_065_ne_073 f) <| TAlphaVar.there
                (nb095_alphaDummy_063_ne_069 D R S_cls E) (nb095_alphaDummy_065_ne_072 f) <|
              TAlphaVar.there (nb095_alphaDummy_063_ne_067 D R S_cls E)
                (nb095_alphaDummy_065_ne_068 f) <| TAlphaVar.here _ _ _) <| TAlphaWff.ex <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb095_alphaDummy_070_ne_077 D R S_cls E)
                        (nb095_alphaDummy_073_ne_078 f) <| TAlphaVar.there
                        (nb095_alphaDummy_070_ne_075 D R S_cls E) (nb095_alphaDummy_073_ne_076 f) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb095AlphaDummy063 D R S_cls E))).fv ∪
                            ((synC1c)).fv) (by decide))
                        (freshVar_injective (((Class.cv (nb095AlphaDummy065 f))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb095_alphaDummy_071_ne_077 D R S_cls E)
                    (nb095_alphaDummy_074_ne_078 f) <| TAlphaVar.there
                    (nb095_alphaDummy_071_ne_075 D R S_cls E) (nb095_alphaDummy_074_ne_076 f) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb095AlphaDummy063 D R S_cls E))).fv ∪
                    ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (nb095AlphaDummy065 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb095AlphaDummy063 D R S_cls E))).fv ∪
                    ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (nb095AlphaDummy065 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb095_alphaDummy_070_ne_081 D R S_cls E)
                (nb095_alphaDummy_073_ne_082 f) <| TAlphaVar.there
                (nb095_alphaDummy_070_ne_079 D R S_cls E) (nb095_alphaDummy_073_ne_080 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb095AlphaDummy063 D R S_cls E))).fv ∪
                    ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (nb095AlphaDummy065 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb095_alphaDummy_071_ne_083 D R S_cls E)
            (nb095_alphaDummy_074_ne_084 f) <| TAlphaVar.there
            (nb095_alphaDummy_071_ne_079 D R S_cls E) (nb095_alphaDummy_074_ne_080 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <| TAlphaVar.there (nb095_alphaDummy_063_ne_067 D R S_cls E)
            (nb095_alphaDummy_065_ne_068 f) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_063_ne_067 D R S_cls E) (nb095_alphaDummy_065_ne_068 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_063_ne_067 D R S_cls E) (nb095_alphaDummy_065_ne_068 f) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
