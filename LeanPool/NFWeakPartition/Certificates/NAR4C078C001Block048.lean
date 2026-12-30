/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C078C001Block047

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C078C001Part144`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0122`. -/
@[expose]
noncomputable def nb078SplitAlpha0122 (x : Var) (y : Var) (h : Var) :
    TAlphaWff
      [((nb078AlphaDummy957), (nb078AlphaDummy958 h)),
        ((nb078AlphaDummy926), (nb078AlphaDummy928 h)),
        ((nb078AlphaDummy925), (nb078AlphaDummy927 h)),
        ((nb078AlphaDummy955), (nb078AlphaDummy956 h)),
        ((nb078AlphaDummy929), (nb078AlphaDummy930 h)),
        ((nb078AlphaDummy769), (nb078AlphaDummy772 h)),
        ((nb078AlphaDummy768), (nb078AlphaDummy771 h)),
        ((nb078AlphaDummy767), (nb078AlphaDummy770 h)),
        ((nb078AlphaDummy773), (nb078AlphaDummy774 h)),
        ((nb078AlphaDummy002), h), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.neg (synWa (Wff.classMem (Class.cv (nb078AlphaDummy957))
            (synCcompl (synCphi (Class.cv (nb078AlphaDummy926)))))
          (Wff.classMem (Class.cv (nb078AlphaDummy957)) (synCcompl (synCsn (synC0c))))))
      (Wff.neg (synWa (Wff.classMem (Class.cv (nb078AlphaDummy958 h))
            (synCcompl (synCphi (Class.cv (nb078AlphaDummy928 h)))))
          (Wff.classMem (Class.cv (nb078AlphaDummy958 h))
            (synCcompl (synCsn (synC0c)))))) :=
  TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_926_ne_933 (nb078_alphaDummy_928_ne_935 h) <|
          TAlphaVar.there nb078_alphaDummy_926_ne_934 (nb078_alphaDummy_928_ne_936 h) <|
          TAlphaVar.there nb078_alphaDummy_926_ne_959 (nb078_alphaDummy_928_ne_960 h) <|
          TAlphaVar.there nb078_alphaDummy_926_ne_957 (nb078_alphaDummy_928_ne_958 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb078AlphaDummy926))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb078AlphaDummy928 h))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
        (TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_933_ne_940 (nb078_alphaDummy_935_ne_943 h) <|
                  TAlphaVar.there nb078_alphaDummy_933_ne_939 (nb078_alphaDummy_935_ne_942 h) <|
                  TAlphaVar.there nb078_alphaDummy_933_ne_937 (nb078_alphaDummy_935_ne_938 h) <|
                  TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
                (TAlphaWff.classEq
                    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there nb078_alphaDummy_940_ne_947
                            (nb078_alphaDummy_943_ne_948 h) <| TAlphaVar.there
                            nb078_alphaDummy_940_ne_945 (nb078_alphaDummy_943_ne_946 h) <|
                          TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb078AlphaDummy933))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb078AlphaDummy935 h))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_941_ne_947 (nb078_alphaDummy_944_ne_948 h) <|
                      TAlphaVar.there nb078_alphaDummy_941_ne_945 (nb078_alphaDummy_944_ne_946 h) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy933))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy935 h))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy933))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy935 h))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_940_ne_951 (nb078_alphaDummy_943_ne_952 h) <|
                  TAlphaVar.there nb078_alphaDummy_940_ne_949 (nb078_alphaDummy_943_ne_950 h) <|
                  TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy933))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy935 h))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_941_ne_953 (nb078_alphaDummy_944_ne_954 h) <|
              TAlphaVar.there nb078_alphaDummy_941_ne_949 (nb078_alphaDummy_944_ne_950 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem
            (TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_933_ne_937 (nb078_alphaDummy_935_ne_938 h) <|
              TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_933_ne_937 (nb078_alphaDummy_935_ne_938 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_933_ne_937 (nb078_alphaDummy_935_ne_938 h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C078C001Part145`. -/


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

theorem nb078_alphaDummy_961_ne_966 : nb078AlphaDummy961 ≠ nb078AlphaDummy966 := by
  unfold nb078AlphaDummy966
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1036 1)

theorem nb078_alphaDummy_963_ne_968 (h : Var) :
    (nb078AlphaDummy963 h) ≠ (nb078AlphaDummy968 h) := by
  unfold nb078AlphaDummy968
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1038 h) 1)

theorem nb078_alphaDummy_961_ne_965 : nb078AlphaDummy961 ≠ nb078AlphaDummy965 := by
  unfold nb078AlphaDummy965
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1036 0)

theorem nb078_alphaDummy_963_ne_967 (h : Var) :
    (nb078AlphaDummy963 h) ≠ (nb078AlphaDummy967 h) := by
  unfold nb078AlphaDummy967
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1038 h) 0)

theorem nb078_alphaDummy_961_ne_995 : nb078AlphaDummy961 ≠ nb078AlphaDummy995 := by
  unfold nb078AlphaDummy995
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1040 0)

theorem nb078_alphaDummy_963_ne_996 (h : Var) :
    (nb078AlphaDummy963 h) ≠ (nb078AlphaDummy996 h) := by
  unfold nb078AlphaDummy996
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1041 h) 0)

theorem nb078_alphaDummy_961_ne_969 : nb078AlphaDummy961 ≠ nb078AlphaDummy969 := by
  unfold nb078AlphaDummy969
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1037 0)

theorem nb078_alphaDummy_963_ne_970 (h : Var) :
    (nb078AlphaDummy963 h) ≠ (nb078AlphaDummy970 h) := by
  unfold nb078AlphaDummy970
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1039 h) 0)

theorem nb078_alphaDummy_966_ne_973 : nb078AlphaDummy966 ≠ nb078AlphaDummy973 := by
  unfold nb078AlphaDummy973
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1014 0)

theorem nb078_alphaDummy_968_ne_975 (h : Var) :
    (nb078AlphaDummy968 h) ≠ (nb078AlphaDummy975 h) := by
  unfold nb078AlphaDummy975
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1015 h) 0)

theorem nb078_alphaDummy_966_ne_974 : nb078AlphaDummy966 ≠ nb078AlphaDummy974 := by
  unfold nb078AlphaDummy974
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1014 1)

theorem nb078_alphaDummy_968_ne_976 (h : Var) :
    (nb078AlphaDummy968 h) ≠ (nb078AlphaDummy976 h) := by
  unfold nb078AlphaDummy976
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1015 h) 1)

theorem nb078_alphaDummy_966_ne_999 : nb078AlphaDummy966 ≠ nb078AlphaDummy999 := by
  unfold nb078AlphaDummy999
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1044 0)

theorem nb078_alphaDummy_968_ne_1000 (h : Var) :
    (nb078AlphaDummy968 h) ≠ (nb078AlphaDummy1000 h) := by
  unfold nb078AlphaDummy1000
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1045 h) 0)

theorem nb078_alphaDummy_966_ne_997 : nb078AlphaDummy966 ≠ nb078AlphaDummy997 := by
  unfold nb078AlphaDummy997
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1042 0)

theorem nb078_alphaDummy_968_ne_998 (h : Var) :
    (nb078AlphaDummy968 h) ≠ (nb078AlphaDummy998 h) := by
  unfold nb078AlphaDummy998
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1043 h) 0)

theorem nb078_alphaDummy_973_ne_980 : nb078AlphaDummy973 ≠ nb078AlphaDummy980 := by
  unfold nb078AlphaDummy980
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1018 1)

theorem nb078_alphaDummy_975_ne_983 (h : Var) :
    (nb078AlphaDummy975 h) ≠ (nb078AlphaDummy983 h) := by
  unfold nb078AlphaDummy983
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1019 h) 1)

theorem nb078_alphaDummy_973_ne_979 : nb078AlphaDummy973 ≠ nb078AlphaDummy979 := by
  unfold nb078AlphaDummy979
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1018 0)

theorem nb078_alphaDummy_975_ne_982 (h : Var) :
    (nb078AlphaDummy975 h) ≠ (nb078AlphaDummy982 h) := by
  unfold nb078AlphaDummy982
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1019 h) 0)

theorem nb078_alphaDummy_973_ne_977 : nb078AlphaDummy973 ≠ nb078AlphaDummy977 := by
  unfold nb078AlphaDummy977
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1016 0)

theorem nb078_alphaDummy_975_ne_978 (h : Var) :
    (nb078AlphaDummy975 h) ≠ (nb078AlphaDummy978 h) := by
  unfold nb078AlphaDummy978
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1017 h) 0)

theorem nb078_alphaDummy_980_ne_987 : nb078AlphaDummy980 ≠ nb078AlphaDummy987 := by
  unfold nb078AlphaDummy987
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1022 0)

theorem nb078_alphaDummy_983_ne_988 (h : Var) :
    (nb078AlphaDummy983 h) ≠ (nb078AlphaDummy988 h) := by
  unfold nb078AlphaDummy988
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1023 h) 0)

theorem nb078_alphaDummy_980_ne_985 : nb078AlphaDummy980 ≠ nb078AlphaDummy985 := by
  unfold nb078AlphaDummy985
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1020 0)

theorem nb078_alphaDummy_983_ne_986 (h : Var) :
    (nb078AlphaDummy983 h) ≠ (nb078AlphaDummy986 h) := by
  unfold nb078AlphaDummy986
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1021 h) 0)

theorem nb078_alphaDummy_981_ne_987 : nb078AlphaDummy981 ≠ nb078AlphaDummy987 := by
  unfold nb078AlphaDummy987
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1026 0)

theorem nb078_alphaDummy_984_ne_988 (h : Var) :
    (nb078AlphaDummy984 h) ≠ (nb078AlphaDummy988 h) := by
  unfold nb078AlphaDummy988
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1027 h) 0)

theorem nb078_alphaDummy_981_ne_985 : nb078AlphaDummy981 ≠ nb078AlphaDummy985 := by
  unfold nb078AlphaDummy985
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1024 0)

theorem nb078_alphaDummy_984_ne_986 (h : Var) :
    (nb078AlphaDummy984 h) ≠ (nb078AlphaDummy986 h) := by
  unfold nb078AlphaDummy986
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1025 h) 0)

theorem nb078_alphaDummy_980_ne_991 : nb078AlphaDummy980 ≠ nb078AlphaDummy991 := by
  unfold nb078AlphaDummy991
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1030 0)

theorem nb078_alphaDummy_983_ne_992 (h : Var) :
    (nb078AlphaDummy983 h) ≠ (nb078AlphaDummy992 h) := by
  unfold nb078AlphaDummy992
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1031 h) 0)

theorem nb078_alphaDummy_980_ne_989 : nb078AlphaDummy980 ≠ nb078AlphaDummy989 := by
  unfold nb078AlphaDummy989
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1028 0)

theorem nb078_alphaDummy_983_ne_990 (h : Var) :
    (nb078AlphaDummy983 h) ≠ (nb078AlphaDummy990 h) := by
  unfold nb078AlphaDummy990
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1029 h) 0)

theorem nb078_alphaDummy_981_ne_993 : nb078AlphaDummy981 ≠ nb078AlphaDummy993 := by
  unfold nb078AlphaDummy993
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1034 0)

theorem nb078_alphaDummy_984_ne_994 (h : Var) :
    (nb078AlphaDummy984 h) ≠ (nb078AlphaDummy994 h) := by
  unfold nb078AlphaDummy994
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1035 h) 0)

theorem nb078_alphaDummy_981_ne_989 : nb078AlphaDummy981 ≠ nb078AlphaDummy989 := by
  unfold nb078AlphaDummy989
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1032 0)

theorem nb078_alphaDummy_984_ne_990 (h : Var) :
    (nb078AlphaDummy984 h) ≠ (nb078AlphaDummy990 h) := by
  unfold nb078AlphaDummy990
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1033 h) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0123`. -/
@[expose]
noncomputable def nb078SplitAlpha0123 (x : Var) (y : Var) (h : Var) :
    TAlphaWff
      [((nb078AlphaDummy966), (nb078AlphaDummy968 h)),
        ((nb078AlphaDummy965), (nb078AlphaDummy967 h)),
        ((nb078AlphaDummy995), (nb078AlphaDummy996 h)),
        ((nb078AlphaDummy969), (nb078AlphaDummy970 h)),
        ((nb078AlphaDummy962), (nb078AlphaDummy964 h)),
        ((nb078AlphaDummy961), (nb078AlphaDummy963 h)),
        ((nb078AlphaDummy002), h), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy966))
          (Class.cv (nb078AlphaDummy961))) (Wff.neg
          (Wff.classEq (Class.cv (nb078AlphaDummy965))
            (synCun (synCphi (Class.cv (nb078AlphaDummy966))) (synCsn (synC0c))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy968 h))
          (Class.cv (nb078AlphaDummy963 h))) (Wff.neg
          (Wff.classEq (Class.cv (nb078AlphaDummy967 h))
            (synCun (synCphi (Class.cv (nb078AlphaDummy968 h))) (synCsn (synC0c)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_961_ne_966 (nb078_alphaDummy_963_ne_968 h) <|
      TAlphaVar.there nb078_alphaDummy_961_ne_965 (nb078_alphaDummy_963_ne_967 h) <|
      TAlphaVar.there nb078_alphaDummy_961_ne_995 (nb078_alphaDummy_963_ne_996 h) <|
      TAlphaVar.there nb078_alphaDummy_961_ne_969 (nb078_alphaDummy_963_ne_970 h) <| TAlphaVar.there
        (freshVar_injective (((synCcnv (Class.cv (nb078AlphaDummy002)))).fv ∪ ((synCvv)).fv) (by
            decide))
        (freshVar_injective (((synCcnv (Class.cv h))).fv ∪ ((synCvv)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy962))).fv ∪ ((Class.cv
            (nb078AlphaDummy961))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy964 h))).fv ∪ ((Class.cv (nb078AlphaDummy963
            h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_966_ne_973 (nb078_alphaDummy_968_ne_975 h) <|
          TAlphaVar.there nb078_alphaDummy_966_ne_974 (nb078_alphaDummy_968_ne_976 h) <|
          TAlphaVar.there nb078_alphaDummy_966_ne_999 (nb078_alphaDummy_968_ne_1000 h) <|
          TAlphaVar.there nb078_alphaDummy_966_ne_997 (nb078_alphaDummy_968_ne_998 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb078AlphaDummy966))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb078AlphaDummy968 h))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
        (TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_973_ne_980 (nb078_alphaDummy_975_ne_983 h) <|
                  TAlphaVar.there nb078_alphaDummy_973_ne_979 (nb078_alphaDummy_975_ne_982 h) <|
                  TAlphaVar.there nb078_alphaDummy_973_ne_977 (nb078_alphaDummy_975_ne_978 h) <|
                  TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
                (TAlphaWff.classEq
                    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there nb078_alphaDummy_980_ne_987
                            (nb078_alphaDummy_983_ne_988 h) <| TAlphaVar.there
                            nb078_alphaDummy_980_ne_985 (nb078_alphaDummy_983_ne_986 h) <|
                          TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb078AlphaDummy973))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb078AlphaDummy975 h))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_981_ne_987 (nb078_alphaDummy_984_ne_988 h) <|
                      TAlphaVar.there nb078_alphaDummy_981_ne_985 (nb078_alphaDummy_984_ne_986 h) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy973))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy975 h))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy973))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy975 h))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_980_ne_991 (nb078_alphaDummy_983_ne_992 h) <|
                  TAlphaVar.there nb078_alphaDummy_980_ne_989 (nb078_alphaDummy_983_ne_990 h) <|
                  TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy973))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy975 h))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_981_ne_993 (nb078_alphaDummy_984_ne_994 h) <|
              TAlphaVar.there nb078_alphaDummy_981_ne_989 (nb078_alphaDummy_984_ne_990 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem
            (TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_973_ne_977 (nb078_alphaDummy_975_ne_978 h) <|
              TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_973_ne_977 (nb078_alphaDummy_975_ne_978 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_973_ne_977 (nb078_alphaDummy_975_ne_978 h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C078C001Part146`. -/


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

theorem nb078_alphaDummy_962_ne_966 : nb078AlphaDummy962 ≠ nb078AlphaDummy966 := by
  unfold nb078AlphaDummy966
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1008 1)

theorem nb078_alphaDummy_964_ne_968 (h : Var) :
    (nb078AlphaDummy964 h) ≠ (nb078AlphaDummy968 h) := by
  unfold nb078AlphaDummy968
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1010 h) 1)

theorem nb078_alphaDummy_962_ne_965 : nb078AlphaDummy962 ≠ nb078AlphaDummy965 := by
  unfold nb078AlphaDummy965
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1008 0)

theorem nb078_alphaDummy_964_ne_967 (h : Var) :
    (nb078AlphaDummy964 h) ≠ (nb078AlphaDummy967 h) := by
  unfold nb078AlphaDummy967
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1010 h) 0)

theorem nb078_alphaDummy_962_ne_971 : nb078AlphaDummy962 ≠ nb078AlphaDummy971 := by
  unfold nb078AlphaDummy971
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1012 0)

theorem nb078_alphaDummy_964_ne_972 (h : Var) :
    (nb078AlphaDummy964 h) ≠ (nb078AlphaDummy972 h) := by
  unfold nb078AlphaDummy972
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1013 h) 0)

theorem nb078_alphaDummy_962_ne_969 : nb078AlphaDummy962 ≠ nb078AlphaDummy969 := by
  unfold nb078AlphaDummy969
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1009 0)

theorem nb078_alphaDummy_964_ne_970 (h : Var) :
    (nb078AlphaDummy964 h) ≠ (nb078AlphaDummy970 h) := by
  unfold nb078AlphaDummy970
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1011 h) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0124`. -/
@[expose]
noncomputable def nb078SplitAlpha0124 (x : Var) (y : Var) (h : Var) :
    TAlphaWff
      [((nb078AlphaDummy969), (nb078AlphaDummy970 h)),
        ((nb078AlphaDummy962), (nb078AlphaDummy964 h)),
        ((nb078AlphaDummy961), (nb078AlphaDummy963 h)),
        ((nb078AlphaDummy002), h), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy969)) (synCcompl
            (Class.cab (nb078AlphaDummy965)
              (synWrex (nb078AlphaDummy966) (Class.cv (nb078AlphaDummy962))
                (Wff.classEq (Class.cv (nb078AlphaDummy965))
                  (synCphi (Class.cv (nb078AlphaDummy966)))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy969)) (synCcompl
              (Class.cab (nb078AlphaDummy965)
                (synWrex (nb078AlphaDummy966) (Class.cv (nb078AlphaDummy961))
                  (Wff.classEq (Class.cv (nb078AlphaDummy965))
                    (synCun (synCphi (Class.cv (nb078AlphaDummy966)))
                      (synCsn (synC0c))))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy970 h)) (synCcompl
            (Class.cab (nb078AlphaDummy967 h)
              (synWrex (nb078AlphaDummy968 h) (Class.cv (nb078AlphaDummy964 h))
                (Wff.classEq (Class.cv (nb078AlphaDummy967 h))
                  (synCphi (Class.cv (nb078AlphaDummy968 h)))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy970 h)) (synCcompl
              (Class.cab (nb078AlphaDummy967 h)
                (synWrex (nb078AlphaDummy968 h) (Class.cv (nb078AlphaDummy963 h))
                  (Wff.classEq (Class.cv (nb078AlphaDummy967 h))
                    (synCun (synCphi (Class.cv (nb078AlphaDummy968 h)))
                      (synCsn (synC0c)))))))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_962_ne_966 (nb078_alphaDummy_964_ne_968 h) <|
          TAlphaVar.there nb078_alphaDummy_962_ne_965 (nb078_alphaDummy_964_ne_967 h) <|
          TAlphaVar.there nb078_alphaDummy_962_ne_971 (nb078_alphaDummy_964_ne_972 h) <|
          TAlphaVar.there nb078_alphaDummy_962_ne_969 (nb078_alphaDummy_964_ne_970 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb078AlphaDummy962))).fv ∪ ((Class.cv
                (nb078AlphaDummy961))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb078AlphaDummy964 h))).fv ∪ ((Class.cv
                (nb078AlphaDummy963 h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_966_ne_973 (nb078_alphaDummy_968_ne_975 h) <|
          TAlphaVar.there nb078_alphaDummy_966_ne_974 (nb078_alphaDummy_968_ne_976 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb078AlphaDummy966))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb078AlphaDummy968 h))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
        (TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_973_ne_980 (nb078_alphaDummy_975_ne_983 h) <|
                  TAlphaVar.there nb078_alphaDummy_973_ne_979 (nb078_alphaDummy_975_ne_982 h) <|
                  TAlphaVar.there nb078_alphaDummy_973_ne_977 (nb078_alphaDummy_975_ne_978 h) <|
                  TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
                (TAlphaWff.classEq
                    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there nb078_alphaDummy_980_ne_987
                            (nb078_alphaDummy_983_ne_988 h) <| TAlphaVar.there
                            nb078_alphaDummy_980_ne_985 (nb078_alphaDummy_983_ne_986 h) <|
                          TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb078AlphaDummy973))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb078AlphaDummy975 h))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_981_ne_987 (nb078_alphaDummy_984_ne_988 h) <|
                      TAlphaVar.there nb078_alphaDummy_981_ne_985 (nb078_alphaDummy_984_ne_986 h) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy973))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy975 h))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy973))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy975 h))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_980_ne_991 (nb078_alphaDummy_983_ne_992 h) <|
                  TAlphaVar.there nb078_alphaDummy_980_ne_989 (nb078_alphaDummy_983_ne_990 h) <|
                  TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy973))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy975 h))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_981_ne_993 (nb078_alphaDummy_984_ne_994 h) <|
              TAlphaVar.there nb078_alphaDummy_981_ne_989 (nb078_alphaDummy_984_ne_990 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem
            (TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_973_ne_977 (nb078_alphaDummy_975_ne_978 h) <|
              TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_973_ne_977 (nb078_alphaDummy_975_ne_978 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_973_ne_977 (nb078_alphaDummy_975_ne_978 h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.neg <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conjSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab (TAlphaWff.ex (TAlphaWff.neg (nb078SplitAlpha0123 x y h)))


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
