/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C078C001Block064

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C078C001Part188`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0171`. -/
@[expose]
noncomputable def nb078SplitAlpha0171 (x : Var) (y : Var) (h : Var) :
    TAlphaWff
      [((nb078AlphaDummy895), (nb078AlphaDummy896 h)),
        ((nb078AlphaDummy893), (nb078AlphaDummy894 h)),
        ((nb078AlphaDummy848), (nb078AlphaDummy850 h)),
        ((nb078AlphaDummy847), (nb078AlphaDummy849 h)),
        ((nb078AlphaDummy851), (nb078AlphaDummy852 h)),
        ((nb078AlphaDummy1051), (nb078AlphaDummy1054 h)),
        ((nb078AlphaDummy1050), (nb078AlphaDummy1053 h)),
        ((nb078AlphaDummy1049), (nb078AlphaDummy1052 h)),
        ((nb078AlphaDummy1055), (nb078AlphaDummy1056 h)),
        ((nb078AlphaDummy002), h), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy895))
          (Class.cab (nb078AlphaDummy889)
            (synWrex (nb078AlphaDummy890) (Class.cv (nb078AlphaDummy848))
              (Wff.classEq (Class.cv (nb078AlphaDummy889))
                (synCphi (Class.cv (nb078AlphaDummy890))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy895)) (Class.cab (nb078AlphaDummy889)
              (synWrex (nb078AlphaDummy890) (Class.cv (nb078AlphaDummy848))
                (Wff.classEq (Class.cv (nb078AlphaDummy889))
                  (synCphi (Class.cv (nb078AlphaDummy890)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy896 h))
          (Class.cab (nb078AlphaDummy891 h)
            (synWrex (nb078AlphaDummy892 h) (Class.cv (nb078AlphaDummy850 h))
              (Wff.classEq (Class.cv (nb078AlphaDummy891 h))
                (synCphi (Class.cv (nb078AlphaDummy892 h))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy896 h))
            (Class.cab (nb078AlphaDummy891 h)
              (synWrex (nb078AlphaDummy892 h) (Class.cv (nb078AlphaDummy850 h))
                (Wff.classEq (Class.cv (nb078AlphaDummy891 h))
                  (synCphi (Class.cv (nb078AlphaDummy892 h))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_848_ne_890 (nb078_alphaDummy_850_ne_892 h) <|
      TAlphaVar.there nb078_alphaDummy_848_ne_889 (nb078_alphaDummy_850_ne_891 h) <|
      TAlphaVar.there nb078_alphaDummy_848_ne_895 (nb078_alphaDummy_850_ne_896 h) <|
      TAlphaVar.there nb078_alphaDummy_848_ne_893 (nb078_alphaDummy_850_ne_894 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy848))).fv ∪ ((Class.cv
            (nb078AlphaDummy847))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy850 h))).fv ∪ ((Class.cv (nb078AlphaDummy849
            h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_890_ne_897 (nb078_alphaDummy_892_ne_899 h) <|
      TAlphaVar.there nb078_alphaDummy_890_ne_898 (nb078_alphaDummy_892_ne_900 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy890))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy892 h))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_897_ne_904 (nb078_alphaDummy_899_ne_907 h) <|
              TAlphaVar.there nb078_alphaDummy_897_ne_903 (nb078_alphaDummy_899_ne_906 h) <|
              TAlphaVar.there nb078_alphaDummy_897_ne_901 (nb078_alphaDummy_899_ne_902 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_904_ne_911 (nb078_alphaDummy_907_ne_912 h) <|
                      TAlphaVar.there nb078_alphaDummy_904_ne_909 (nb078_alphaDummy_907_ne_910 h) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy897))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy899 h))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_905_ne_911 (nb078_alphaDummy_908_ne_912 h) <|
                  TAlphaVar.there nb078_alphaDummy_905_ne_909 (nb078_alphaDummy_908_ne_910 h) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy897))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy899 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy897))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy899 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_904_ne_915 (nb078_alphaDummy_907_ne_916 h) <|
              TAlphaVar.there nb078_alphaDummy_904_ne_913 (nb078_alphaDummy_907_ne_914 h) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy897))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy899 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_905_ne_917 (nb078_alphaDummy_908_ne_918 h) <|
          TAlphaVar.there nb078_alphaDummy_905_ne_913 (nb078_alphaDummy_908_ne_914 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_897_ne_901 (nb078_alphaDummy_899_ne_902 h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_897_ne_901 (nb078_alphaDummy_899_ne_902 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_897_ne_901 (nb078_alphaDummy_899_ne_902 h) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C078C001Part189`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0172`. -/
@[expose]
noncomputable def nb078SplitAlpha0172 (x : Var) (y : Var) (h : Var) :
    TAlphaWff
      [((nb078AlphaDummy923), (nb078AlphaDummy924 h)),
        ((nb078AlphaDummy921), (nb078AlphaDummy922 h)),
        ((nb078AlphaDummy890), (nb078AlphaDummy892 h)),
        ((nb078AlphaDummy889), (nb078AlphaDummy891 h)),
        ((nb078AlphaDummy919), (nb078AlphaDummy920 h)),
        ((nb078AlphaDummy893), (nb078AlphaDummy894 h)),
        ((nb078AlphaDummy848), (nb078AlphaDummy850 h)),
        ((nb078AlphaDummy847), (nb078AlphaDummy849 h)),
        ((nb078AlphaDummy851), (nb078AlphaDummy852 h)),
        ((nb078AlphaDummy1051), (nb078AlphaDummy1054 h)),
        ((nb078AlphaDummy1050), (nb078AlphaDummy1053 h)),
        ((nb078AlphaDummy1049), (nb078AlphaDummy1052 h)),
        ((nb078AlphaDummy1055), (nb078AlphaDummy1056 h)),
        ((nb078AlphaDummy002), h), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy923))
          (synCphi (Class.cv (nb078AlphaDummy890)))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy923))
            (synCphi (Class.cv (nb078AlphaDummy890))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy924 h))
          (synCphi (Class.cv (nb078AlphaDummy892 h)))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy924 h))
            (synCphi (Class.cv (nb078AlphaDummy892 h)))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_890_ne_897 (nb078_alphaDummy_892_ne_899 h) <|
      TAlphaVar.there nb078_alphaDummy_890_ne_898 (nb078_alphaDummy_892_ne_900 h) <|
      TAlphaVar.there nb078_alphaDummy_890_ne_923 (nb078_alphaDummy_892_ne_924 h) <|
      TAlphaVar.there nb078_alphaDummy_890_ne_921 (nb078_alphaDummy_892_ne_922 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy890))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy892 h))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_897_ne_904 (nb078_alphaDummy_899_ne_907 h) <|
              TAlphaVar.there nb078_alphaDummy_897_ne_903 (nb078_alphaDummy_899_ne_906 h) <|
              TAlphaVar.there nb078_alphaDummy_897_ne_901 (nb078_alphaDummy_899_ne_902 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_904_ne_911 (nb078_alphaDummy_907_ne_912 h) <|
                      TAlphaVar.there nb078_alphaDummy_904_ne_909 (nb078_alphaDummy_907_ne_910 h) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy897))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy899 h))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_905_ne_911 (nb078_alphaDummy_908_ne_912 h) <|
                  TAlphaVar.there nb078_alphaDummy_905_ne_909 (nb078_alphaDummy_908_ne_910 h) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy897))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy899 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy897))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy899 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_904_ne_915 (nb078_alphaDummy_907_ne_916 h) <|
              TAlphaVar.there nb078_alphaDummy_904_ne_913 (nb078_alphaDummy_907_ne_914 h) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy897))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy899 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_905_ne_917 (nb078_alphaDummy_908_ne_918 h) <|
          TAlphaVar.there nb078_alphaDummy_905_ne_913 (nb078_alphaDummy_908_ne_914 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_897_ne_901 (nb078_alphaDummy_899_ne_902 h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_897_ne_901 (nb078_alphaDummy_899_ne_902 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_897_ne_901 (nb078_alphaDummy_899_ne_902 h) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C078C001Part190`. -/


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

theorem nb078_alphaDummy_002_ne_1006 : nb078AlphaDummy002 ≠ nb078AlphaDummy1006 := by
  unfold nb078AlphaDummy1006
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1090 1)

theorem nb078_alphaDummy_h_ne_1008 (h : Var) : h ≠ (nb078AlphaDummy1008 h) := by
  unfold nb078AlphaDummy1008
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1091 h) 1)

theorem nb078_alphaDummy_002_ne_1005 : nb078AlphaDummy002 ≠ nb078AlphaDummy1005 := by
  unfold nb078AlphaDummy1005
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1090 0)

theorem nb078_alphaDummy_h_ne_1007 (h : Var) : h ≠ (nb078AlphaDummy1007 h) := by
  unfold nb078AlphaDummy1007
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1091 h) 0)

theorem nb078_alphaDummy_002_ne_1003 : nb078AlphaDummy002 ≠ nb078AlphaDummy1003 := by
  unfold nb078AlphaDummy1003
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1088 0)

theorem nb078_alphaDummy_h_ne_1004 (y h : Var) : h ≠ (nb078AlphaDummy1004 y h) := by
  unfold nb078AlphaDummy1004
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1089 y h) 0)

theorem nb078_alphaDummy_002_ne_1001 : nb078AlphaDummy002 ≠ nb078AlphaDummy1001 := by
  unfold nb078AlphaDummy1001
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1086 0)

theorem nb078_alphaDummy_h_ne_1002 (y h : Var) : h ≠ (nb078AlphaDummy1002 y h) := by
  unfold nb078AlphaDummy1002
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1087 y h) 0)

theorem nb078_alphaDummy_004_ne_1003 : nb078AlphaDummy004 ≠ nb078AlphaDummy1003 := by
  unfold nb078AlphaDummy1003
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1094 0)

theorem nb078_alphaDummy_y_ne_1004 (y h : Var) : y ≠ (nb078AlphaDummy1004 y h) := by
  unfold nb078AlphaDummy1004
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1095 y h) 0)

theorem nb078_alphaDummy_004_ne_1001 : nb078AlphaDummy004 ≠ nb078AlphaDummy1001 := by
  unfold nb078AlphaDummy1001
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1092 0)

theorem nb078_alphaDummy_y_ne_1002 (y h : Var) : y ≠ (nb078AlphaDummy1002 y h) := by
  unfold nb078AlphaDummy1002
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1093 y h) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0173`. -/
@[expose]
noncomputable def nb078SplitAlpha0173 (x : Var) (y : Var) (h : Var) (dv_h_x : h ≠ x)
    (dv_h_y : h ≠ y) (dv_x_y : x ≠ y) :
    TAlphaWff
      [((nb078AlphaDummy002), h), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (synWf (Class.cv (nb078AlphaDummy002)) (Class.cv (nb078AlphaDummy003))
          (Class.cv (nb078AlphaDummy004)))
        (Wff.neg (synWfun (synCcnv (Class.cv (nb078AlphaDummy002))))))
      (Wff.imp (synWf (Class.cv h) (Class.cv x) (Class.cv y))
        (Wff.neg (synWfun (synCcnv (Class.cv h))))) :=
  TAlphaWff.imp
    (TAlphaWff.conj (TAlphaWff.neg (nb078SplitAlpha0129 x y h dv_h_x dv_x_y)) <| TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.reflOfClosed _ (synCvv) (by simp only [fv_syn_cvv])) <|
              TAlphaWff.classMem
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <|
                      TAlphaWff.neg (nb078SplitAlpha0130 x y h)) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.ex <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_1005_ne_1010
                        (nb078_alphaDummy_1007_ne_1012 h) <| TAlphaVar.there
                        nb078_alphaDummy_1005_ne_1009 (nb078_alphaDummy_1007_ne_1011 h) <|
                      TAlphaVar.there nb078_alphaDummy_1005_ne_1039
                        (nb078_alphaDummy_1007_ne_1040 h) <| TAlphaVar.there
                        nb078_alphaDummy_1005_ne_1013 (nb078_alphaDummy_1007_ne_1014 h) <|
                      TAlphaVar.there (freshVar_injective _ (by decide))
                        (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classEq
                    (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective _ (by decide))
                        (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaClass.cab (TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0131 x y h)))) <|
              TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_002_ne_1006 (nb078_alphaDummy_h_ne_1008 h) <|
              TAlphaVar.there nb078_alphaDummy_002_ne_1005 (nb078_alphaDummy_h_ne_1007 h) <|
              TAlphaVar.there nb078_alphaDummy_002_ne_1003 (nb078_alphaDummy_h_ne_1004 y h) <|
              TAlphaVar.there nb078_alphaDummy_002_ne_1001 (nb078_alphaDummy_h_ne_1002 y h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_004_ne_1003 (nb078_alphaDummy_y_ne_1004 y h) <|
          TAlphaVar.there nb078_alphaDummy_004_ne_1001 (nb078_alphaDummy_y_ne_1002 y h) <|
          TAlphaVar.there (freshVar_injective _ (by decide)) (Ne.symm dv_h_y) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.reflOfClosed _ (synCvv) (by simp only [fv_syn_cvv])) <| TAlphaWff.classMem
        (TAlphaClass.cab (TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0133 x y h)))) <|
      TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_002_ne_1006 (nb078_alphaDummy_h_ne_1008 h) <|
      TAlphaVar.there nb078_alphaDummy_002_ne_1005 (nb078_alphaDummy_h_ne_1007 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex (TAlphaWff.ex (TAlphaWff.neg (nb078SplitAlpha0153 x y h)))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfReflOn _ (synCid) (nb078WppRefl0509 x y h)) <| TAlphaClass.cab <|
  TAlphaWff.ex <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there (Ne.symm nb078_alphaDummy_1050_ne_1055)
            (Ne.symm (nb078_alphaDummy_1053_ne_1056 h)) <| TAlphaVar.there
            (Ne.symm nb078_alphaDummy_1049_ne_1055) (Ne.symm (nb078_alphaDummy_1052_ne_1056 h)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0154 x y h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <|
      TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_1050_ne_1058 (nb078_alphaDummy_1053_ne_1060 h) <|
          TAlphaVar.there nb078_alphaDummy_1050_ne_1057 (nb078_alphaDummy_1053_ne_1059 h) <|
          TAlphaVar.there nb078_alphaDummy_1050_ne_1087 (nb078_alphaDummy_1053_ne_1088 h) <|
          TAlphaVar.there nb078_alphaDummy_1050_ne_1061 (nb078_alphaDummy_1053_ne_1062 h) <|
          TAlphaVar.here _ _ _)
        (nb078SplitAlpha0155 x y h)) <| TAlphaWff.ex <|
  TAlphaWff.conj (nb078SplitAlpha0166 x y h) <| TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0167 x y h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_1050_ne_1208 (nb078_alphaDummy_1053_ne_1210 h) <|
          TAlphaVar.there nb078_alphaDummy_1050_ne_1207 (nb078_alphaDummy_1053_ne_1209 h) <|
          TAlphaVar.there nb078_alphaDummy_1050_ne_1237 (nb078_alphaDummy_1053_ne_1238 h) <|
          TAlphaVar.there nb078_alphaDummy_1050_ne_1211 (nb078_alphaDummy_1053_ne_1212 h) <|
          TAlphaVar.there (freshVar_injective _ (by decide)) (freshVar_injective _ (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <|
          TAlphaVar.there (freshVar_injective _ (by decide)) (freshVar_injective _ (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
      TAlphaWff.neg (nb078SplitAlpha0168 x y h)) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there (Ne.symm nb078_alphaDummy_848_ne_851)
            (Ne.symm (nb078_alphaDummy_850_ne_852 h)) <| TAlphaVar.there
            (Ne.symm nb078_alphaDummy_847_ne_851) (Ne.symm (nb078_alphaDummy_849_ne_852 h)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0169 x y h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_848_ne_854 (nb078_alphaDummy_850_ne_856 h) <|
          TAlphaVar.there nb078_alphaDummy_848_ne_853 (nb078_alphaDummy_850_ne_855 h) <|
          TAlphaVar.there nb078_alphaDummy_848_ne_883 (nb078_alphaDummy_850_ne_884 h) <|
          TAlphaVar.there nb078_alphaDummy_848_ne_857 (nb078_alphaDummy_850_ne_858 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <|
          TAlphaVar.there (freshVar_injective _ (by decide)) (freshVar_injective _ (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0170 x y h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0171 x y h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_847_ne_890 (nb078_alphaDummy_849_ne_892 h) <|
          TAlphaVar.there nb078_alphaDummy_847_ne_889 (nb078_alphaDummy_849_ne_891 h) <|
          TAlphaVar.there nb078_alphaDummy_847_ne_919 (nb078_alphaDummy_849_ne_920 h) <|
          TAlphaVar.there nb078_alphaDummy_847_ne_893 (nb078_alphaDummy_849_ne_894 h) <|
          TAlphaVar.there (freshVar_injective _ (by decide)) (freshVar_injective _ (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <|
          TAlphaVar.there (freshVar_injective _ (by decide)) (freshVar_injective _ (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0172 x y h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaClass.cv <|
  TAlphaVar.there nb078_alphaDummy_002_ne_848 (nb078_alphaDummy_h_ne_850 h) <|
  TAlphaVar.there nb078_alphaDummy_002_ne_847 (nb078_alphaDummy_h_ne_849 h) <|
  TAlphaVar.there nb078_alphaDummy_002_ne_851 (nb078_alphaDummy_h_ne_852 h) <|
  TAlphaVar.there nb078_alphaDummy_002_ne_1051 (nb078_alphaDummy_h_ne_1054 h) <|
  TAlphaVar.there nb078_alphaDummy_002_ne_1050 (nb078_alphaDummy_h_ne_1053 h) <|
  TAlphaVar.there nb078_alphaDummy_002_ne_1049 (nb078_alphaDummy_h_ne_1052 h) <|
  TAlphaVar.there nb078_alphaDummy_002_ne_1055 (nb078_alphaDummy_h_ne_1056 h) (TAlphaVar.here _ _ _)

/-- Checked nominal proof certificate identified upstream as `nominal_df_wpp`. -/
@[expose]
noncomputable def nominalDfWpp (x : Var) (y : Var) (f : Var) (g : Var) (h : Var)
    (__dv_f_g : f ≠ g) (__dv_f_h : f ≠ h) (dv_f_x : f ≠ x) (dv_f_y : f ≠ y)
    (__dv_g_h : g ≠ h) (dv_g_x : g ≠ x) (dv_g_y : g ≠ y) (dv_h_x : h ≠ x) (dv_h_y : h ≠ y)
    (dv_x_y : x ≠ y) :
    Nominal.NPrf
      (synWb (synWwpp) (.all x (.all y (.imp
              (synWa (synWex f (synWfo (.cv f) (.cv y) (.cv x)))
                (synWex g (synWf1 (.cv g) (.cv y) (.cv x))))
              (synWex h (synWf1 (.cv h) (.cv x) (.cv y))))))) :=
  by
  change
    Nominal.NPrf
      (Wff.biimp (synWwpp) (Wff.all x (Wff.all y (Wff.imp
              (synWa (synWex f (synWfo (Class.cv f) (Class.cv y) (Class.cv x)))
                (synWex g (synWf1 (Class.cv g) (Class.cv y) (Class.cv x))))
              (synWex h (synWf1 (Class.cv h) (Class.cv x) (Class.cv y)))))))
  exact
    Nominal.alphaBiimp
      (TAlphaWff.all (TAlphaWff.all (TAlphaWff.imp (TAlphaWff.conj (TAlphaWff.ex
                (TAlphaWff.conj (TAlphaWff.neg (nb078SplitAlpha0027 x y f dv_f_y))
                  (TAlphaWff.classEq (TAlphaClass.cab (TAlphaWff.ex (TAlphaWff.conj
                          (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                            (TAlphaClass.reflOfClosed
                              [((nb078AlphaDummy244), (nb078AlphaDummy246 f)),
                                ((nb078AlphaDummy243), (nb078AlphaDummy245 f)),
                                ((nb078AlphaDummy000), f), ((nb078AlphaDummy004), y),
                                ((nb078AlphaDummy003), x)]
                              (synCvv) (by simp only [fv_syn_cvv]))) (TAlphaWff.classMem
                            (TAlphaClass.cab (TAlphaWff.neg
                                (TAlphaWff.neg (nb078SplitAlpha0029 x y f)))) (TAlphaClass.cv
                              (TAlphaVar.there
                                (show (nb078AlphaDummy000) ≠ (nb078AlphaDummy244) from (by
                                    unfold nb078AlphaDummy244;
                                    with_reducible
                                      exact
                                        (Nat.ne_of_lt
                                          (mem_lt_freshVar (nb078_support_mem_0288) 1))))
                                (show f ≠ (nb078AlphaDummy246 f) from (by
                                    unfold nb078AlphaDummy246;
                                    with_reducible
                                      exact
                                        (Nat.ne_of_lt
                                          (mem_lt_freshVar (nb078_support_mem_0289 f)
                                            1)))) (TAlphaVar.there
                                  (show (nb078AlphaDummy000) ≠ (nb078AlphaDummy243) from
                                    (by
                                      unfold nb078AlphaDummy243;
                                      with_reducible
                                        exact
                                          (Nat.ne_of_lt
                                            (mem_lt_freshVar (nb078_support_mem_0288)
                                              0)))) (show f ≠ (nb078AlphaDummy245 f) from (by
                                      unfold nb078AlphaDummy245;
                                      with_reducible
                                        exact
                                          (Nat.ne_of_lt
                                            (mem_lt_freshVar (nb078_support_mem_0289 f)
                                              0)))) (TAlphaVar.here _ _ _))))))))
                    (TAlphaClass.cv
                      (TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide))
                        (Ne.symm dv_f_x) (TAlphaVar.there
                          (freshVar_injective ((∅ : Finset Var)) (by decide)) dv_x_y
                          (TAlphaVar.here _ _ _))))))) (TAlphaWff.ex
                (TAlphaWff.neg (nb078SplitAlpha0101 x y g dv_g_x dv_g_y dv_x_y))))
            (TAlphaWff.ex
              (TAlphaWff.neg (nb078SplitAlpha0173 x y h dv_h_x dv_h_y dv_x_y))))))

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
