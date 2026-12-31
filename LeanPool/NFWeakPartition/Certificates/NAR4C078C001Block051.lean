/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C078C001Block050

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C078C001Part152`. -/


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

theorem nb078_alphaDummy_1010_ne_1043 : nb078AlphaDummy1010 ≠ nb078AlphaDummy1043 := by
  unfold nb078AlphaDummy1043
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1084 0)

theorem nb078_alphaDummy_1012_ne_1044 (h : Var) :
    (nb078AlphaDummy1012 h) ≠ (nb078AlphaDummy1044 h) := by
  unfold nb078AlphaDummy1044
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1085 h) 0)

theorem nb078_alphaDummy_1010_ne_1041 : nb078AlphaDummy1010 ≠ nb078AlphaDummy1041 := by
  unfold nb078AlphaDummy1041
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1082 0)

theorem nb078_alphaDummy_1012_ne_1042 (h : Var) :
    (nb078AlphaDummy1012 h) ≠ (nb078AlphaDummy1042 h) := by
  unfold nb078AlphaDummy1042
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1083 h) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0131`. -/
@[expose]
noncomputable def nb078SplitAlpha0131 (x : Var) (y : Var) (h : Var) :
    TAlphaWff
      [((nb078AlphaDummy1041), (nb078AlphaDummy1042 h)),
        ((nb078AlphaDummy1010), (nb078AlphaDummy1012 h)),
        ((nb078AlphaDummy1009), (nb078AlphaDummy1011 h)),
        ((nb078AlphaDummy1039), (nb078AlphaDummy1040 h)),
        ((nb078AlphaDummy1013), (nb078AlphaDummy1014 h)),
        ((nb078AlphaDummy1006), (nb078AlphaDummy1008 h)),
        ((nb078AlphaDummy1005), (nb078AlphaDummy1007 h)),
        ((nb078AlphaDummy1003), (nb078AlphaDummy1004 y h)),
        ((nb078AlphaDummy1001), (nb078AlphaDummy1002 y h)),
        ((nb078AlphaDummy002), h), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy1041))
          (synCcompl (synCphi (Class.cv (nb078AlphaDummy1010))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy1041)) (synCcompl (synCsn (synC0c))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy1042 h))
          (synCcompl (synCphi (Class.cv (nb078AlphaDummy1012 h))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy1042 h))
            (synCcompl (synCsn (synC0c)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_1010_ne_1017 (nb078_alphaDummy_1012_ne_1019 h) <|
          TAlphaVar.there nb078_alphaDummy_1010_ne_1018 (nb078_alphaDummy_1012_ne_1020 h) <|
          TAlphaVar.there nb078_alphaDummy_1010_ne_1043 (nb078_alphaDummy_1012_ne_1044 h) <|
          TAlphaVar.there nb078_alphaDummy_1010_ne_1041 (nb078_alphaDummy_1012_ne_1042 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb078AlphaDummy1010))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb078AlphaDummy1012 h))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
        (TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_1017_ne_1024 (nb078_alphaDummy_1019_ne_1027 h) <|
                  TAlphaVar.there nb078_alphaDummy_1017_ne_1023 (nb078_alphaDummy_1019_ne_1026 h) <|
                  TAlphaVar.there nb078_alphaDummy_1017_ne_1021 (nb078_alphaDummy_1019_ne_1022 h) <|
                  TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
                (TAlphaWff.classEq
                    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there nb078_alphaDummy_1024_ne_1031
                            (nb078_alphaDummy_1027_ne_1032 h) <| TAlphaVar.there
                            nb078_alphaDummy_1024_ne_1029 (nb078_alphaDummy_1027_ne_1030 h) <|
                          TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb078AlphaDummy1017))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb078AlphaDummy1019 h))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <| TAlphaVar.there nb078_alphaDummy_1025_ne_1031
                        (nb078_alphaDummy_1028_ne_1032 h) <| TAlphaVar.there
                        nb078_alphaDummy_1025_ne_1029 (nb078_alphaDummy_1028_ne_1030 h) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy1017))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy1019 h))).fv ∪ ((synC1c)).fv)
                        (by decide)) <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy1017))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy1019 h))).fv ∪ ((synC1c)).fv)
                        (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_1024_ne_1035 (nb078_alphaDummy_1027_ne_1036 h) <|
                  TAlphaVar.there nb078_alphaDummy_1024_ne_1033 (nb078_alphaDummy_1027_ne_1034 h) <|
                  TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy1017))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy1019 h))).fv ∪ ((synC1c)).fv)
                        (by decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_1025_ne_1037 (nb078_alphaDummy_1028_ne_1038 h) <|
              TAlphaVar.there nb078_alphaDummy_1025_ne_1033 (nb078_alphaDummy_1028_ne_1034 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem
            (TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_1017_ne_1021 (nb078_alphaDummy_1019_ne_1022 h) <|
              TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_1017_ne_1021 (nb078_alphaDummy_1019_ne_1022 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_1017_ne_1021 (nb078_alphaDummy_1019_ne_1022 h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.neg <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C078C001Part153`. -/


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

theorem nb078_alphaDummy_1005_ne_1010 : nb078AlphaDummy1005 ≠ nb078AlphaDummy1010 := by
  unfold nb078AlphaDummy1010
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1076 1)

theorem nb078_alphaDummy_1007_ne_1012 (h : Var) :
    (nb078AlphaDummy1007 h) ≠ (nb078AlphaDummy1012 h) := by
  unfold nb078AlphaDummy1012
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1078 h) 1)

theorem nb078_alphaDummy_1005_ne_1009 : nb078AlphaDummy1005 ≠ nb078AlphaDummy1009 := by
  unfold nb078AlphaDummy1009
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1076 0)

theorem nb078_alphaDummy_1007_ne_1011 (h : Var) :
    (nb078AlphaDummy1007 h) ≠ (nb078AlphaDummy1011 h) := by
  unfold nb078AlphaDummy1011
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1078 h) 0)

theorem nb078_alphaDummy_1005_ne_1039 : nb078AlphaDummy1005 ≠ nb078AlphaDummy1039 := by
  unfold nb078AlphaDummy1039
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1080 0)

theorem nb078_alphaDummy_1007_ne_1040 (h : Var) :
    (nb078AlphaDummy1007 h) ≠ (nb078AlphaDummy1040 h) := by
  unfold nb078AlphaDummy1040
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1081 h) 0)

theorem nb078_alphaDummy_1005_ne_1013 : nb078AlphaDummy1005 ≠ nb078AlphaDummy1013 := by
  unfold nb078AlphaDummy1013
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1077 0)

theorem nb078_alphaDummy_1007_ne_1014 (h : Var) :
    (nb078AlphaDummy1007 h) ≠ (nb078AlphaDummy1014 h) := by
  unfold nb078AlphaDummy1014
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1079 h) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0132`. -/
@[expose]
noncomputable def nb078SplitAlpha0132 (x : Var) (y : Var) (h : Var) :
    TAlphaWff
      [((nb078AlphaDummy1010), (nb078AlphaDummy1012 h)),
        ((nb078AlphaDummy1009), (nb078AlphaDummy1011 h)),
        ((nb078AlphaDummy1039), (nb078AlphaDummy1040 h)),
        ((nb078AlphaDummy1013), (nb078AlphaDummy1014 h)),
        ((nb078AlphaDummy1006), (nb078AlphaDummy1008 h)),
        ((nb078AlphaDummy1005), (nb078AlphaDummy1007 h)),
        ((nb078AlphaDummy002), h), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy1010))
          (Class.cv (nb078AlphaDummy1005))) (Wff.neg
          (Wff.classEq (Class.cv (nb078AlphaDummy1009))
            (synCun (synCphi (Class.cv (nb078AlphaDummy1010))) (synCsn (synC0c))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy1012 h))
          (Class.cv (nb078AlphaDummy1007 h))) (Wff.neg
          (Wff.classEq (Class.cv (nb078AlphaDummy1011 h))
            (synCun (synCphi (Class.cv (nb078AlphaDummy1012 h))) (synCsn (synC0c)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_1005_ne_1010 (nb078_alphaDummy_1007_ne_1012 h) <|
      TAlphaVar.there nb078_alphaDummy_1005_ne_1009 (nb078_alphaDummy_1007_ne_1011 h) <|
      TAlphaVar.there nb078_alphaDummy_1005_ne_1039 (nb078_alphaDummy_1007_ne_1040 h) <|
      TAlphaVar.there nb078_alphaDummy_1005_ne_1013 (nb078_alphaDummy_1007_ne_1014 h) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy002))).fv ∪ ((synCvv)).fv) (by decide))
        (freshVar_injective (((Class.cv h)).fv ∪ ((synCvv)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy1006))).fv ∪ ((Class.cv
            (nb078AlphaDummy1005))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy1008 h))).fv ∪ ((Class.cv
            (nb078AlphaDummy1007 h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_1010_ne_1017 (nb078_alphaDummy_1012_ne_1019 h) <|
          TAlphaVar.there nb078_alphaDummy_1010_ne_1018 (nb078_alphaDummy_1012_ne_1020 h) <|
          TAlphaVar.there nb078_alphaDummy_1010_ne_1043 (nb078_alphaDummy_1012_ne_1044 h) <|
          TAlphaVar.there nb078_alphaDummy_1010_ne_1041 (nb078_alphaDummy_1012_ne_1042 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb078AlphaDummy1010))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb078AlphaDummy1012 h))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
        (TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_1017_ne_1024 (nb078_alphaDummy_1019_ne_1027 h) <|
                  TAlphaVar.there nb078_alphaDummy_1017_ne_1023 (nb078_alphaDummy_1019_ne_1026 h) <|
                  TAlphaVar.there nb078_alphaDummy_1017_ne_1021 (nb078_alphaDummy_1019_ne_1022 h) <|
                  TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
                (TAlphaWff.classEq
                    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there nb078_alphaDummy_1024_ne_1031
                            (nb078_alphaDummy_1027_ne_1032 h) <| TAlphaVar.there
                            nb078_alphaDummy_1024_ne_1029 (nb078_alphaDummy_1027_ne_1030 h) <|
                          TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb078AlphaDummy1017))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb078AlphaDummy1019 h))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <| TAlphaVar.there nb078_alphaDummy_1025_ne_1031
                        (nb078_alphaDummy_1028_ne_1032 h) <| TAlphaVar.there
                        nb078_alphaDummy_1025_ne_1029 (nb078_alphaDummy_1028_ne_1030 h) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy1017))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy1019 h))).fv ∪ ((synC1c)).fv)
                        (by decide)) <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy1017))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy1019 h))).fv ∪ ((synC1c)).fv)
                        (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_1024_ne_1035 (nb078_alphaDummy_1027_ne_1036 h) <|
                  TAlphaVar.there nb078_alphaDummy_1024_ne_1033 (nb078_alphaDummy_1027_ne_1034 h) <|
                  TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy1017))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy1019 h))).fv ∪ ((synC1c)).fv)
                        (by decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_1025_ne_1037 (nb078_alphaDummy_1028_ne_1038 h) <|
              TAlphaVar.there nb078_alphaDummy_1025_ne_1033 (nb078_alphaDummy_1028_ne_1034 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem
            (TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_1017_ne_1021 (nb078_alphaDummy_1019_ne_1022 h) <|
              TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_1017_ne_1021 (nb078_alphaDummy_1019_ne_1022 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_1017_ne_1021 (nb078_alphaDummy_1019_ne_1022 h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0133`. -/
@[expose]
noncomputable def nb078SplitAlpha0133 (x : Var) (y : Var) (h : Var) :
    TAlphaWff
      [((nb078AlphaDummy1013), (nb078AlphaDummy1014 h)),
        ((nb078AlphaDummy1006), (nb078AlphaDummy1008 h)),
        ((nb078AlphaDummy1005), (nb078AlphaDummy1007 h)),
        ((nb078AlphaDummy002), h), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy1013)) (synCcompl
            (Class.cab (nb078AlphaDummy1009)
              (synWrex (nb078AlphaDummy1010) (Class.cv (nb078AlphaDummy1006))
                (Wff.classEq (Class.cv (nb078AlphaDummy1009))
                  (synCphi (Class.cv (nb078AlphaDummy1010)))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy1013)) (synCcompl
              (Class.cab (nb078AlphaDummy1009)
                (synWrex (nb078AlphaDummy1010) (Class.cv (nb078AlphaDummy1005))
                  (Wff.classEq (Class.cv (nb078AlphaDummy1009))
                    (synCun (synCphi (Class.cv (nb078AlphaDummy1010)))
                      (synCsn (synC0c))))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy1014 h)) (synCcompl
            (Class.cab (nb078AlphaDummy1011 h)
              (synWrex (nb078AlphaDummy1012 h) (Class.cv (nb078AlphaDummy1008 h))
                (Wff.classEq (Class.cv (nb078AlphaDummy1011 h))
                  (synCphi (Class.cv (nb078AlphaDummy1012 h)))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy1014 h)) (synCcompl
              (Class.cab (nb078AlphaDummy1011 h)
                (synWrex (nb078AlphaDummy1012 h) (Class.cv (nb078AlphaDummy1007 h))
                  (Wff.classEq (Class.cv (nb078AlphaDummy1011 h))
                    (synCun (synCphi (Class.cv (nb078AlphaDummy1012 h)))
                      (synCsn (synC0c)))))))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_1006_ne_1010 (nb078_alphaDummy_1008_ne_1012 h) <|
          TAlphaVar.there nb078_alphaDummy_1006_ne_1009 (nb078_alphaDummy_1008_ne_1011 h) <|
          TAlphaVar.there nb078_alphaDummy_1006_ne_1015 (nb078_alphaDummy_1008_ne_1016 h) <|
          TAlphaVar.there nb078_alphaDummy_1006_ne_1013 (nb078_alphaDummy_1008_ne_1014 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb078AlphaDummy1006))).fv ∪ ((Class.cv
                (nb078AlphaDummy1005))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb078AlphaDummy1008 h))).fv ∪ ((Class.cv
                (nb078AlphaDummy1007 h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_1010_ne_1017 (nb078_alphaDummy_1012_ne_1019 h) <|
          TAlphaVar.there nb078_alphaDummy_1010_ne_1018 (nb078_alphaDummy_1012_ne_1020 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb078AlphaDummy1010))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb078AlphaDummy1012 h))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
        (TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_1017_ne_1024 (nb078_alphaDummy_1019_ne_1027 h) <|
                  TAlphaVar.there nb078_alphaDummy_1017_ne_1023 (nb078_alphaDummy_1019_ne_1026 h) <|
                  TAlphaVar.there nb078_alphaDummy_1017_ne_1021 (nb078_alphaDummy_1019_ne_1022 h) <|
                  TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
                (TAlphaWff.classEq
                    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there nb078_alphaDummy_1024_ne_1031
                            (nb078_alphaDummy_1027_ne_1032 h) <| TAlphaVar.there
                            nb078_alphaDummy_1024_ne_1029 (nb078_alphaDummy_1027_ne_1030 h) <|
                          TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb078AlphaDummy1017))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb078AlphaDummy1019 h))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <| TAlphaVar.there nb078_alphaDummy_1025_ne_1031
                        (nb078_alphaDummy_1028_ne_1032 h) <| TAlphaVar.there
                        nb078_alphaDummy_1025_ne_1029 (nb078_alphaDummy_1028_ne_1030 h) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy1017))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy1019 h))).fv ∪ ((synC1c)).fv)
                        (by decide)) <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy1017))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy1019 h))).fv ∪ ((synC1c)).fv)
                        (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_1024_ne_1035 (nb078_alphaDummy_1027_ne_1036 h) <|
                  TAlphaVar.there nb078_alphaDummy_1024_ne_1033 (nb078_alphaDummy_1027_ne_1034 h) <|
                  TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy1017))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy1019 h))).fv ∪ ((synC1c)).fv)
                        (by decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_1025_ne_1037 (nb078_alphaDummy_1028_ne_1038 h) <|
              TAlphaVar.there nb078_alphaDummy_1025_ne_1033 (nb078_alphaDummy_1028_ne_1034 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem
            (TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_1017_ne_1021 (nb078_alphaDummy_1019_ne_1022 h) <|
              TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_1017_ne_1021 (nb078_alphaDummy_1019_ne_1022 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_1017_ne_1021 (nb078_alphaDummy_1019_ne_1022 h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.neg <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conjSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab (TAlphaWff.ex (TAlphaWff.neg (nb078SplitAlpha0132 x y h)))


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
