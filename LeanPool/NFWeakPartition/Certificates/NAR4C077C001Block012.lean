/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C077C001Block011

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C077C001Part034`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb077_split_alpha_0020`. -/
@[expose]
noncomputable def nb077SplitAlpha0020 (x : Var) (F : Class) (I : Class) :
    TAlphaWff
      [((nb077AlphaDummy073 F I), (nb077AlphaDummy074 x)),
        ((nb077AlphaDummy071 F I), (nb077AlphaDummy072 x)),
        ((nb077AlphaDummy060 F I), (nb077AlphaDummy063 x)),
        ((nb077AlphaDummy059 F I), (nb077AlphaDummy062 x)),
        ((nb077AlphaDummy065 F I), (nb077AlphaDummy066 x)),
        ((nb077AlphaDummy057 F I), (nb077AlphaDummy058 x F)),
        ((nb077AlphaDummy055 F I), (nb077AlphaDummy056 x F)),
        ((nb077AlphaDummy016 F I), (nb077AlphaDummy018 x F I)),
        ((nb077AlphaDummy015 F I), (nb077AlphaDummy017 x F I)),
        ((nb077AlphaDummy001 F I), (nb077AlphaDummy002 x F I)),
        ((nb077AlphaDummy004 F I), (nb077AlphaDummy006 x F I)),
        ((nb077AlphaDummy003 F I), (nb077AlphaDummy005 x F I))]
      (Wff.imp (Wff.classMem (Class.cv (nb077AlphaDummy073 F I))
          (Class.cab (nb077AlphaDummy067 F I)
            (synWrex (nb077AlphaDummy068 F I) (Class.cv (nb077AlphaDummy059 F I))
              (Wff.classEq (Class.cv (nb077AlphaDummy067 F I))
                (synCphi (Class.cv (nb077AlphaDummy068 F I))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb077AlphaDummy073 F I))
            (Class.cab (nb077AlphaDummy067 F I)
              (synWrex (nb077AlphaDummy068 F I) (Class.cv (nb077AlphaDummy059 F I))
                (Wff.classEq (Class.cv (nb077AlphaDummy067 F I))
                  (synCphi (Class.cv (nb077AlphaDummy068 F I)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb077AlphaDummy074 x))
          (Class.cab (nb077AlphaDummy069 x)
            (synWrex (nb077AlphaDummy070 x) (Class.cv (nb077AlphaDummy062 x))
              (Wff.classEq (Class.cv (nb077AlphaDummy069 x))
                (synCphi (Class.cv (nb077AlphaDummy070 x))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb077AlphaDummy074 x))
            (Class.cab (nb077AlphaDummy069 x)
              (synWrex (nb077AlphaDummy070 x) (Class.cv (nb077AlphaDummy062 x))
                (Wff.classEq (Class.cv (nb077AlphaDummy069 x))
                  (synCphi (Class.cv (nb077AlphaDummy070 x))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_059_ne_068 F I) (nb077_alphaDummy_062_ne_070 x) <|
      TAlphaVar.there (nb077_alphaDummy_059_ne_067 F I) (nb077_alphaDummy_062_ne_069 x) <|
      TAlphaVar.there (nb077_alphaDummy_059_ne_073 F I) (nb077_alphaDummy_062_ne_074 x) <|
      TAlphaVar.there (nb077_alphaDummy_059_ne_071 F I) (nb077_alphaDummy_062_ne_072 x) <|
      TAlphaVar.there
        (freshVar_injective (((synCcnv (synC1st))).fv ∪ ((synCcom (synCmpt (nb077AlphaDummy000 F I)
            (synCvv) (synCplc (Class.cv (nb077AlphaDummy000 F I)) (synC1c))) (synC1st))).fv) (by
            decide))
        (freshVar_injective (((synCcnv (synC1st))).fv ∪ ((synCcom (synCmpt x (synCvv) (synCplc
            (Class.cv x) (synC1c))) (synC1st))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb077AlphaDummy059 F I))).fv ∪ ((Class.cv
            (nb077AlphaDummy060 F I))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb077AlphaDummy062 x))).fv ∪ ((Class.cv (nb077AlphaDummy063
            x))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_068_ne_075 F I) (nb077_alphaDummy_070_ne_077 x) <|
      TAlphaVar.there (nb077_alphaDummy_068_ne_076 F I) (nb077_alphaDummy_070_ne_078 x) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb077AlphaDummy068 F I))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb077AlphaDummy070 x))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb077_alphaDummy_075_ne_082 F I) (nb077_alphaDummy_077_ne_085 x) <|
              TAlphaVar.there (nb077_alphaDummy_075_ne_081 F I) (nb077_alphaDummy_077_ne_084 x) <|
              TAlphaVar.there (nb077_alphaDummy_075_ne_079 F I) (nb077_alphaDummy_077_ne_080 x) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb077_alphaDummy_082_ne_089 F I)
                        (nb077_alphaDummy_085_ne_090 x) <| TAlphaVar.there
                        (nb077_alphaDummy_082_ne_087 F I) (nb077_alphaDummy_085_ne_088 x) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb077AlphaDummy075 F I))).fv ∪
                            ((synC1c)).fv) (by decide))
                        (freshVar_injective (((Class.cv (nb077AlphaDummy077 x))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb077_alphaDummy_083_ne_089 F I)
                    (nb077_alphaDummy_086_ne_090 x) <| TAlphaVar.there
                    (nb077_alphaDummy_083_ne_087 F I) (nb077_alphaDummy_086_ne_088 x) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb077AlphaDummy075 F I))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb077AlphaDummy077 x))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb077AlphaDummy075 F I))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb077AlphaDummy077 x))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb077_alphaDummy_082_ne_093 F I) (nb077_alphaDummy_085_ne_094 x) <|
              TAlphaVar.there (nb077_alphaDummy_082_ne_091 F I) (nb077_alphaDummy_085_ne_092 x) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb077AlphaDummy075 F I))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb077AlphaDummy077 x))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb077_alphaDummy_083_ne_095 F I) (nb077_alphaDummy_086_ne_096 x) <|
          TAlphaVar.there (nb077_alphaDummy_083_ne_091 F I) (nb077_alphaDummy_086_ne_092 x) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb077_alphaDummy_075_ne_079 F I) (nb077_alphaDummy_077_ne_080 x) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_075_ne_079 F I) (nb077_alphaDummy_077_ne_080 x) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_075_ne_079 F I) (nb077_alphaDummy_077_ne_080 x) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C077C001Part035`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb077_split_alpha_0021`. -/
@[expose]
noncomputable def nb077SplitAlpha0021 (x : Var) (F : Class) (I : Class) :
    TAlphaWff
      [((nb077AlphaDummy101 F I), (nb077AlphaDummy102 x)),
        ((nb077AlphaDummy099 F I), (nb077AlphaDummy100 x)),
        ((nb077AlphaDummy068 F I), (nb077AlphaDummy070 x)),
        ((nb077AlphaDummy067 F I), (nb077AlphaDummy069 x)),
        ((nb077AlphaDummy097 F I), (nb077AlphaDummy098 x)),
        ((nb077AlphaDummy071 F I), (nb077AlphaDummy072 x)),
        ((nb077AlphaDummy060 F I), (nb077AlphaDummy063 x)),
        ((nb077AlphaDummy059 F I), (nb077AlphaDummy062 x)),
        ((nb077AlphaDummy065 F I), (nb077AlphaDummy066 x)),
        ((nb077AlphaDummy057 F I), (nb077AlphaDummy058 x F)),
        ((nb077AlphaDummy055 F I), (nb077AlphaDummy056 x F)),
        ((nb077AlphaDummy016 F I), (nb077AlphaDummy018 x F I)),
        ((nb077AlphaDummy015 F I), (nb077AlphaDummy017 x F I)),
        ((nb077AlphaDummy001 F I), (nb077AlphaDummy002 x F I)),
        ((nb077AlphaDummy004 F I), (nb077AlphaDummy006 x F I)),
        ((nb077AlphaDummy003 F I), (nb077AlphaDummy005 x F I))]
      (Wff.imp (Wff.classMem (Class.cv (nb077AlphaDummy101 F I))
          (synCphi (Class.cv (nb077AlphaDummy068 F I)))) (Wff.neg
          (Wff.classMem (Class.cv (nb077AlphaDummy101 F I))
            (synCphi (Class.cv (nb077AlphaDummy068 F I))))))
      (Wff.imp (Wff.classMem (Class.cv (nb077AlphaDummy102 x))
          (synCphi (Class.cv (nb077AlphaDummy070 x)))) (Wff.neg
          (Wff.classMem (Class.cv (nb077AlphaDummy102 x))
            (synCphi (Class.cv (nb077AlphaDummy070 x)))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_068_ne_075 F I) (nb077_alphaDummy_070_ne_077 x) <|
      TAlphaVar.there (nb077_alphaDummy_068_ne_076 F I) (nb077_alphaDummy_070_ne_078 x) <|
      TAlphaVar.there (nb077_alphaDummy_068_ne_101 F I) (nb077_alphaDummy_070_ne_102 x) <|
      TAlphaVar.there (nb077_alphaDummy_068_ne_099 F I) (nb077_alphaDummy_070_ne_100 x) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb077AlphaDummy068 F I))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb077AlphaDummy070 x))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb077_alphaDummy_075_ne_082 F I) (nb077_alphaDummy_077_ne_085 x) <|
              TAlphaVar.there (nb077_alphaDummy_075_ne_081 F I) (nb077_alphaDummy_077_ne_084 x) <|
              TAlphaVar.there (nb077_alphaDummy_075_ne_079 F I) (nb077_alphaDummy_077_ne_080 x) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb077_alphaDummy_082_ne_089 F I)
                        (nb077_alphaDummy_085_ne_090 x) <| TAlphaVar.there
                        (nb077_alphaDummy_082_ne_087 F I) (nb077_alphaDummy_085_ne_088 x) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb077AlphaDummy075 F I))).fv ∪
                            ((synC1c)).fv) (by decide))
                        (freshVar_injective (((Class.cv (nb077AlphaDummy077 x))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb077_alphaDummy_083_ne_089 F I)
                    (nb077_alphaDummy_086_ne_090 x) <| TAlphaVar.there
                    (nb077_alphaDummy_083_ne_087 F I) (nb077_alphaDummy_086_ne_088 x) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb077AlphaDummy075 F I))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb077AlphaDummy077 x))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb077AlphaDummy075 F I))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb077AlphaDummy077 x))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb077_alphaDummy_082_ne_093 F I) (nb077_alphaDummy_085_ne_094 x) <|
              TAlphaVar.there (nb077_alphaDummy_082_ne_091 F I) (nb077_alphaDummy_085_ne_092 x) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb077AlphaDummy075 F I))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb077AlphaDummy077 x))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb077_alphaDummy_083_ne_095 F I) (nb077_alphaDummy_086_ne_096 x) <|
          TAlphaVar.there (nb077_alphaDummy_083_ne_091 F I) (nb077_alphaDummy_086_ne_092 x) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb077_alphaDummy_075_ne_079 F I) (nb077_alphaDummy_077_ne_080 x) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_075_ne_079 F I) (nb077_alphaDummy_077_ne_080 x) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_075_ne_079 F I) (nb077_alphaDummy_077_ne_080 x) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C077C001Part036`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb077_split_alpha_0022`. -/
@[expose]
noncomputable def nb077SplitAlpha0022 (x : Var) (F : Class) (I : Class) :
    TAlphaWff
      [((nb077AlphaDummy109 F I), (nb077AlphaDummy110 x)),
        ((nb077AlphaDummy107 F I), (nb077AlphaDummy108 x)),
        ((nb077AlphaDummy061 F I), (nb077AlphaDummy064 x)),
        ((nb077AlphaDummy060 F I), (nb077AlphaDummy063 x)),
        ((nb077AlphaDummy059 F I), (nb077AlphaDummy062 x)),
        ((nb077AlphaDummy065 F I), (nb077AlphaDummy066 x)),
        ((nb077AlphaDummy057 F I), (nb077AlphaDummy058 x F)),
        ((nb077AlphaDummy055 F I), (nb077AlphaDummy056 x F)),
        ((nb077AlphaDummy016 F I), (nb077AlphaDummy018 x F I)),
        ((nb077AlphaDummy015 F I), (nb077AlphaDummy017 x F I)),
        ((nb077AlphaDummy001 F I), (nb077AlphaDummy002 x F I)),
        ((nb077AlphaDummy004 F I), (nb077AlphaDummy006 x F I)),
        ((nb077AlphaDummy003 F I), (nb077AlphaDummy005 x F I))]
      (Wff.imp (Wff.classMem (Class.cv (nb077AlphaDummy109 F I))
          (Class.cab (nb077AlphaDummy103 F I)
            (synWrex (nb077AlphaDummy104 F I) (Class.cv (nb077AlphaDummy059 F I))
              (Wff.classEq (Class.cv (nb077AlphaDummy103 F I))
                (synCphi (Class.cv (nb077AlphaDummy104 F I))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb077AlphaDummy109 F I))
            (Class.cab (nb077AlphaDummy103 F I)
              (synWrex (nb077AlphaDummy104 F I) (Class.cv (nb077AlphaDummy059 F I))
                (Wff.classEq (Class.cv (nb077AlphaDummy103 F I))
                  (synCphi (Class.cv (nb077AlphaDummy104 F I)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb077AlphaDummy110 x))
          (Class.cab (nb077AlphaDummy105 x)
            (synWrex (nb077AlphaDummy106 x) (Class.cv (nb077AlphaDummy062 x))
              (Wff.classEq (Class.cv (nb077AlphaDummy105 x))
                (synCphi (Class.cv (nb077AlphaDummy106 x))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb077AlphaDummy110 x))
            (Class.cab (nb077AlphaDummy105 x)
              (synWrex (nb077AlphaDummy106 x) (Class.cv (nb077AlphaDummy062 x))
                (Wff.classEq (Class.cv (nb077AlphaDummy105 x))
                  (synCphi (Class.cv (nb077AlphaDummy106 x))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_059_ne_104 F I) (nb077_alphaDummy_062_ne_106 x) <|
      TAlphaVar.there (nb077_alphaDummy_059_ne_103 F I) (nb077_alphaDummy_062_ne_105 x) <|
      TAlphaVar.there (nb077_alphaDummy_059_ne_109 F I) (nb077_alphaDummy_062_ne_110 x) <|
      TAlphaVar.there (nb077_alphaDummy_059_ne_107 F I) (nb077_alphaDummy_062_ne_108 x) <|
      TAlphaVar.there
        (freshVar_injective (((synCcnv (synC1st))).fv ∪ ((synCcom (synCmpt (nb077AlphaDummy000 F I)
            (synCvv) (synCplc (Class.cv (nb077AlphaDummy000 F I)) (synC1c))) (synC1st))).fv) (by
            decide))
        (freshVar_injective (((synCcnv (synC1st))).fv ∪ ((synCcom (synCmpt x (synCvv) (synCplc
            (Class.cv x) (synC1c))) (synC1st))).fv) (by decide)) <| TAlphaVar.there
        (freshVar_injective (((synCcnv (synC1st))).fv ∪ ((synCcom (synCmpt (nb077AlphaDummy000 F I)
            (synCvv) (synCplc (Class.cv (nb077AlphaDummy000 F I)) (synC1c))) (synC1st))).fv) (by
            decide))
        (freshVar_injective (((synCcnv (synC1st))).fv ∪ ((synCcom (synCmpt x (synCvv) (synCplc
            (Class.cv x) (synC1c))) (synC1st))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb077AlphaDummy059 F I))).fv ∪ ((Class.cv
            (nb077AlphaDummy061 F I))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb077AlphaDummy062 x))).fv ∪ ((Class.cv (nb077AlphaDummy064
            x))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_104_ne_111 F I) (nb077_alphaDummy_106_ne_113 x) <|
      TAlphaVar.there (nb077_alphaDummy_104_ne_112 F I) (nb077_alphaDummy_106_ne_114 x) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb077AlphaDummy104 F I))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb077AlphaDummy106 x))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb077_alphaDummy_111_ne_118 F I) (nb077_alphaDummy_113_ne_121 x) <|
              TAlphaVar.there (nb077_alphaDummy_111_ne_117 F I) (nb077_alphaDummy_113_ne_120 x) <|
              TAlphaVar.there (nb077_alphaDummy_111_ne_115 F I) (nb077_alphaDummy_113_ne_116 x) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb077_alphaDummy_118_ne_125 F I)
                        (nb077_alphaDummy_121_ne_126 x) <| TAlphaVar.there
                        (nb077_alphaDummy_118_ne_123 F I) (nb077_alphaDummy_121_ne_124 x) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb077AlphaDummy111 F I))).fv ∪
                            ((synC1c)).fv) (by decide))
                        (freshVar_injective (((Class.cv (nb077AlphaDummy113 x))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb077_alphaDummy_119_ne_125 F I)
                    (nb077_alphaDummy_122_ne_126 x) <| TAlphaVar.there
                    (nb077_alphaDummy_119_ne_123 F I) (nb077_alphaDummy_122_ne_124 x) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb077AlphaDummy111 F I))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb077AlphaDummy113 x))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb077AlphaDummy111 F I))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb077AlphaDummy113 x))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb077_alphaDummy_118_ne_129 F I) (nb077_alphaDummy_121_ne_130 x) <|
              TAlphaVar.there (nb077_alphaDummy_118_ne_127 F I) (nb077_alphaDummy_121_ne_128 x) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb077AlphaDummy111 F I))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb077AlphaDummy113 x))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb077_alphaDummy_119_ne_131 F I) (nb077_alphaDummy_122_ne_132 x) <|
          TAlphaVar.there (nb077_alphaDummy_119_ne_127 F I) (nb077_alphaDummy_122_ne_128 x) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb077_alphaDummy_111_ne_115 F I) (nb077_alphaDummy_113_ne_116 x) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_111_ne_115 F I) (nb077_alphaDummy_113_ne_116 x) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_111_ne_115 F I) (nb077_alphaDummy_113_ne_116 x) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
