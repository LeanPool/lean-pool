/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C078C001Block043

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C078C001Part131`. -/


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

theorem nb078_alphaDummy_848_ne_890 : nb078AlphaDummy848 ≠ nb078AlphaDummy890 := by
  unfold nb078AlphaDummy890
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0920 1)

theorem nb078_alphaDummy_850_ne_892 (h : Var) :
    (nb078AlphaDummy850 h) ≠ (nb078AlphaDummy892 h) := by
  unfold nb078AlphaDummy892
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0922 h) 1)

theorem nb078_alphaDummy_848_ne_889 : nb078AlphaDummy848 ≠ nb078AlphaDummy889 := by
  unfold nb078AlphaDummy889
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0920 0)

theorem nb078_alphaDummy_850_ne_891 (h : Var) :
    (nb078AlphaDummy850 h) ≠ (nb078AlphaDummy891 h) := by
  unfold nb078AlphaDummy891
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0922 h) 0)

theorem nb078_alphaDummy_848_ne_895 : nb078AlphaDummy848 ≠ nb078AlphaDummy895 := by
  unfold nb078AlphaDummy895
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0924 0)

theorem nb078_alphaDummy_850_ne_896 (h : Var) :
    (nb078AlphaDummy850 h) ≠ (nb078AlphaDummy896 h) := by
  unfold nb078AlphaDummy896
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0925 h) 0)

theorem nb078_alphaDummy_848_ne_893 : nb078AlphaDummy848 ≠ nb078AlphaDummy893 := by
  unfold nb078AlphaDummy893
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0921 0)

theorem nb078_alphaDummy_850_ne_894 (h : Var) :
    (nb078AlphaDummy850 h) ≠ (nb078AlphaDummy894 h) := by
  unfold nb078AlphaDummy894
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0923 h) 0)

theorem nb078_alphaDummy_890_ne_897 : nb078AlphaDummy890 ≠ nb078AlphaDummy897 := by
  unfold nb078AlphaDummy897
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0926 0)

theorem nb078_alphaDummy_892_ne_899 (h : Var) :
    (nb078AlphaDummy892 h) ≠ (nb078AlphaDummy899 h) := by
  unfold nb078AlphaDummy899
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0927 h) 0)

theorem nb078_alphaDummy_890_ne_898 : nb078AlphaDummy890 ≠ nb078AlphaDummy898 := by
  unfold nb078AlphaDummy898
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0926 1)

theorem nb078_alphaDummy_892_ne_900 (h : Var) :
    (nb078AlphaDummy892 h) ≠ (nb078AlphaDummy900 h) := by
  unfold nb078AlphaDummy900
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0927 h) 1)

theorem nb078_alphaDummy_897_ne_904 : nb078AlphaDummy897 ≠ nb078AlphaDummy904 := by
  unfold nb078AlphaDummy904
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0930 1)

theorem nb078_alphaDummy_899_ne_907 (h : Var) :
    (nb078AlphaDummy899 h) ≠ (nb078AlphaDummy907 h) := by
  unfold nb078AlphaDummy907
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0931 h) 1)

theorem nb078_alphaDummy_897_ne_903 : nb078AlphaDummy897 ≠ nb078AlphaDummy903 := by
  unfold nb078AlphaDummy903
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0930 0)

theorem nb078_alphaDummy_899_ne_906 (h : Var) :
    (nb078AlphaDummy899 h) ≠ (nb078AlphaDummy906 h) := by
  unfold nb078AlphaDummy906
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0931 h) 0)

theorem nb078_alphaDummy_897_ne_901 : nb078AlphaDummy897 ≠ nb078AlphaDummy901 := by
  unfold nb078AlphaDummy901
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0928 0)

theorem nb078_alphaDummy_899_ne_902 (h : Var) :
    (nb078AlphaDummy899 h) ≠ (nb078AlphaDummy902 h) := by
  unfold nb078AlphaDummy902
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0929 h) 0)

theorem nb078_alphaDummy_904_ne_911 : nb078AlphaDummy904 ≠ nb078AlphaDummy911 := by
  unfold nb078AlphaDummy911
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0934 0)

theorem nb078_alphaDummy_907_ne_912 (h : Var) :
    (nb078AlphaDummy907 h) ≠ (nb078AlphaDummy912 h) := by
  unfold nb078AlphaDummy912
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0935 h) 0)

theorem nb078_alphaDummy_904_ne_909 : nb078AlphaDummy904 ≠ nb078AlphaDummy909 := by
  unfold nb078AlphaDummy909
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0932 0)

theorem nb078_alphaDummy_907_ne_910 (h : Var) :
    (nb078AlphaDummy907 h) ≠ (nb078AlphaDummy910 h) := by
  unfold nb078AlphaDummy910
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0933 h) 0)

theorem nb078_alphaDummy_905_ne_911 : nb078AlphaDummy905 ≠ nb078AlphaDummy911 := by
  unfold nb078AlphaDummy911
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0938 0)

theorem nb078_alphaDummy_908_ne_912 (h : Var) :
    (nb078AlphaDummy908 h) ≠ (nb078AlphaDummy912 h) := by
  unfold nb078AlphaDummy912
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0939 h) 0)

theorem nb078_alphaDummy_905_ne_909 : nb078AlphaDummy905 ≠ nb078AlphaDummy909 := by
  unfold nb078AlphaDummy909
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0936 0)

theorem nb078_alphaDummy_908_ne_910 (h : Var) :
    (nb078AlphaDummy908 h) ≠ (nb078AlphaDummy910 h) := by
  unfold nb078AlphaDummy910
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0937 h) 0)

theorem nb078_alphaDummy_904_ne_915 : nb078AlphaDummy904 ≠ nb078AlphaDummy915 := by
  unfold nb078AlphaDummy915
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0942 0)

theorem nb078_alphaDummy_907_ne_916 (h : Var) :
    (nb078AlphaDummy907 h) ≠ (nb078AlphaDummy916 h) := by
  unfold nb078AlphaDummy916
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0943 h) 0)

theorem nb078_alphaDummy_904_ne_913 : nb078AlphaDummy904 ≠ nb078AlphaDummy913 := by
  unfold nb078AlphaDummy913
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0940 0)

theorem nb078_alphaDummy_907_ne_914 (h : Var) :
    (nb078AlphaDummy907 h) ≠ (nb078AlphaDummy914 h) := by
  unfold nb078AlphaDummy914
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0941 h) 0)

theorem nb078_alphaDummy_905_ne_917 : nb078AlphaDummy905 ≠ nb078AlphaDummy917 := by
  unfold nb078AlphaDummy917
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0946 0)

theorem nb078_alphaDummy_908_ne_918 (h : Var) :
    (nb078AlphaDummy908 h) ≠ (nb078AlphaDummy918 h) := by
  unfold nb078AlphaDummy918
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0947 h) 0)

theorem nb078_alphaDummy_905_ne_913 : nb078AlphaDummy905 ≠ nb078AlphaDummy913 := by
  unfold nb078AlphaDummy913
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0944 0)

theorem nb078_alphaDummy_908_ne_914 (h : Var) :
    (nb078AlphaDummy908 h) ≠ (nb078AlphaDummy914 h) := by
  unfold nb078AlphaDummy914
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0945 h) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0108`. -/
@[expose]
noncomputable def nb078SplitAlpha0108 (x : Var) (y : Var) (h : Var) :
    TAlphaWff
      [((nb078AlphaDummy895), (nb078AlphaDummy896 h)),
        ((nb078AlphaDummy893), (nb078AlphaDummy894 h)),
        ((nb078AlphaDummy848), (nb078AlphaDummy850 h)),
        ((nb078AlphaDummy847), (nb078AlphaDummy849 h)),
        ((nb078AlphaDummy851), (nb078AlphaDummy852 h)),
        ((nb078AlphaDummy769), (nb078AlphaDummy772 h)),
        ((nb078AlphaDummy768), (nb078AlphaDummy771 h)),
        ((nb078AlphaDummy767), (nb078AlphaDummy770 h)),
        ((nb078AlphaDummy773), (nb078AlphaDummy774 h)),
        ((nb078AlphaDummy765), (nb078AlphaDummy766 h)),
        ((nb078AlphaDummy763), (nb078AlphaDummy764 h)),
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

/-! Certificates from `NAR4C078C001Part132`. -/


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

theorem nb078_alphaDummy_890_ne_923 : nb078AlphaDummy890 ≠ nb078AlphaDummy923 := by
  unfold nb078AlphaDummy923
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0956 0)

theorem nb078_alphaDummy_892_ne_924 (h : Var) :
    (nb078AlphaDummy892 h) ≠ (nb078AlphaDummy924 h) := by
  unfold nb078AlphaDummy924
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0957 h) 0)

theorem nb078_alphaDummy_890_ne_921 : nb078AlphaDummy890 ≠ nb078AlphaDummy921 := by
  unfold nb078AlphaDummy921
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0954 0)

theorem nb078_alphaDummy_892_ne_922 (h : Var) :
    (nb078AlphaDummy892 h) ≠ (nb078AlphaDummy922 h) := by
  unfold nb078AlphaDummy922
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0955 h) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0109`. -/
@[expose]
noncomputable def nb078SplitAlpha0109 (x : Var) (y : Var) (h : Var) :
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
        ((nb078AlphaDummy769), (nb078AlphaDummy772 h)),
        ((nb078AlphaDummy768), (nb078AlphaDummy771 h)),
        ((nb078AlphaDummy767), (nb078AlphaDummy770 h)),
        ((nb078AlphaDummy773), (nb078AlphaDummy774 h)),
        ((nb078AlphaDummy765), (nb078AlphaDummy766 h)),
        ((nb078AlphaDummy763), (nb078AlphaDummy764 h)),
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

/-! Certificates from `NAR4C078C001Part133`. -/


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

theorem nb078_alphaDummy_769_ne_926 : nb078AlphaDummy769 ≠ nb078AlphaDummy926 := by
  unfold nb078AlphaDummy926
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0970 1)

theorem nb078_alphaDummy_772_ne_928 (h : Var) :
    (nb078AlphaDummy772 h) ≠ (nb078AlphaDummy928 h) := by
  unfold nb078AlphaDummy928
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0972 h) 1)

theorem nb078_alphaDummy_769_ne_925 : nb078AlphaDummy769 ≠ nb078AlphaDummy925 := by
  unfold nb078AlphaDummy925
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0970 0)

theorem nb078_alphaDummy_772_ne_927 (h : Var) :
    (nb078AlphaDummy772 h) ≠ (nb078AlphaDummy927 h) := by
  unfold nb078AlphaDummy927
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0972 h) 0)

theorem nb078_alphaDummy_769_ne_931 : nb078AlphaDummy769 ≠ nb078AlphaDummy931 := by
  unfold nb078AlphaDummy931
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0974 0)

theorem nb078_alphaDummy_772_ne_932 (h : Var) :
    (nb078AlphaDummy772 h) ≠ (nb078AlphaDummy932 h) := by
  unfold nb078AlphaDummy932
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0975 h) 0)

theorem nb078_alphaDummy_769_ne_929 : nb078AlphaDummy769 ≠ nb078AlphaDummy929 := by
  unfold nb078AlphaDummy929
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0971 0)

theorem nb078_alphaDummy_772_ne_930 (h : Var) :
    (nb078AlphaDummy772 h) ≠ (nb078AlphaDummy930 h) := by
  unfold nb078AlphaDummy930
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0973 h) 0)

theorem nb078_alphaDummy_926_ne_933 : nb078AlphaDummy926 ≠ nb078AlphaDummy933 := by
  unfold nb078AlphaDummy933
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0976 0)

theorem nb078_alphaDummy_928_ne_935 (h : Var) :
    (nb078AlphaDummy928 h) ≠ (nb078AlphaDummy935 h) := by
  unfold nb078AlphaDummy935
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0977 h) 0)

theorem nb078_alphaDummy_926_ne_934 : nb078AlphaDummy926 ≠ nb078AlphaDummy934 := by
  unfold nb078AlphaDummy934
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0976 1)

theorem nb078_alphaDummy_928_ne_936 (h : Var) :
    (nb078AlphaDummy928 h) ≠ (nb078AlphaDummy936 h) := by
  unfold nb078AlphaDummy936
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0977 h) 1)

theorem nb078_alphaDummy_933_ne_940 : nb078AlphaDummy933 ≠ nb078AlphaDummy940 := by
  unfold nb078AlphaDummy940
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0980 1)

theorem nb078_alphaDummy_935_ne_943 (h : Var) :
    (nb078AlphaDummy935 h) ≠ (nb078AlphaDummy943 h) := by
  unfold nb078AlphaDummy943
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0981 h) 1)

theorem nb078_alphaDummy_933_ne_939 : nb078AlphaDummy933 ≠ nb078AlphaDummy939 := by
  unfold nb078AlphaDummy939
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0980 0)

theorem nb078_alphaDummy_935_ne_942 (h : Var) :
    (nb078AlphaDummy935 h) ≠ (nb078AlphaDummy942 h) := by
  unfold nb078AlphaDummy942
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0981 h) 0)

theorem nb078_alphaDummy_933_ne_937 : nb078AlphaDummy933 ≠ nb078AlphaDummy937 := by
  unfold nb078AlphaDummy937
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0978 0)

theorem nb078_alphaDummy_935_ne_938 (h : Var) :
    (nb078AlphaDummy935 h) ≠ (nb078AlphaDummy938 h) := by
  unfold nb078AlphaDummy938
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0979 h) 0)

theorem nb078_alphaDummy_940_ne_947 : nb078AlphaDummy940 ≠ nb078AlphaDummy947 := by
  unfold nb078AlphaDummy947
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0984 0)

theorem nb078_alphaDummy_943_ne_948 (h : Var) :
    (nb078AlphaDummy943 h) ≠ (nb078AlphaDummy948 h) := by
  unfold nb078AlphaDummy948
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0985 h) 0)

theorem nb078_alphaDummy_940_ne_945 : nb078AlphaDummy940 ≠ nb078AlphaDummy945 := by
  unfold nb078AlphaDummy945
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0982 0)

theorem nb078_alphaDummy_943_ne_946 (h : Var) :
    (nb078AlphaDummy943 h) ≠ (nb078AlphaDummy946 h) := by
  unfold nb078AlphaDummy946
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0983 h) 0)

theorem nb078_alphaDummy_941_ne_947 : nb078AlphaDummy941 ≠ nb078AlphaDummy947 := by
  unfold nb078AlphaDummy947
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0988 0)

theorem nb078_alphaDummy_944_ne_948 (h : Var) :
    (nb078AlphaDummy944 h) ≠ (nb078AlphaDummy948 h) := by
  unfold nb078AlphaDummy948
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0989 h) 0)

theorem nb078_alphaDummy_941_ne_945 : nb078AlphaDummy941 ≠ nb078AlphaDummy945 := by
  unfold nb078AlphaDummy945
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0986 0)

theorem nb078_alphaDummy_944_ne_946 (h : Var) :
    (nb078AlphaDummy944 h) ≠ (nb078AlphaDummy946 h) := by
  unfold nb078AlphaDummy946
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0987 h) 0)

theorem nb078_alphaDummy_940_ne_951 : nb078AlphaDummy940 ≠ nb078AlphaDummy951 := by
  unfold nb078AlphaDummy951
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0992 0)

theorem nb078_alphaDummy_943_ne_952 (h : Var) :
    (nb078AlphaDummy943 h) ≠ (nb078AlphaDummy952 h) := by
  unfold nb078AlphaDummy952
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0993 h) 0)

theorem nb078_alphaDummy_940_ne_949 : nb078AlphaDummy940 ≠ nb078AlphaDummy949 := by
  unfold nb078AlphaDummy949
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0990 0)

theorem nb078_alphaDummy_943_ne_950 (h : Var) :
    (nb078AlphaDummy943 h) ≠ (nb078AlphaDummy950 h) := by
  unfold nb078AlphaDummy950
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0991 h) 0)

theorem nb078_alphaDummy_941_ne_953 : nb078AlphaDummy941 ≠ nb078AlphaDummy953 := by
  unfold nb078AlphaDummy953
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0996 0)

theorem nb078_alphaDummy_944_ne_954 (h : Var) :
    (nb078AlphaDummy944 h) ≠ (nb078AlphaDummy954 h) := by
  unfold nb078AlphaDummy954
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0997 h) 0)

theorem nb078_alphaDummy_941_ne_949 : nb078AlphaDummy941 ≠ nb078AlphaDummy949 := by
  unfold nb078AlphaDummy949
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0994 0)

theorem nb078_alphaDummy_944_ne_950 (h : Var) :
    (nb078AlphaDummy944 h) ≠ (nb078AlphaDummy950 h) := by
  unfold nb078AlphaDummy950
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0995 h) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0110`. -/
@[expose]
noncomputable def nb078SplitAlpha0110 (x : Var) (y : Var) (h : Var) :
    TAlphaWff
      [((nb078AlphaDummy931), (nb078AlphaDummy932 h)),
        ((nb078AlphaDummy929), (nb078AlphaDummy930 h)),
        ((nb078AlphaDummy769), (nb078AlphaDummy772 h)),
        ((nb078AlphaDummy768), (nb078AlphaDummy771 h)),
        ((nb078AlphaDummy767), (nb078AlphaDummy770 h)),
        ((nb078AlphaDummy773), (nb078AlphaDummy774 h)),
        ((nb078AlphaDummy765), (nb078AlphaDummy766 h)),
        ((nb078AlphaDummy763), (nb078AlphaDummy764 h)),
        ((nb078AlphaDummy002), h), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy931))
          (Class.cab (nb078AlphaDummy925)
            (synWrex (nb078AlphaDummy926) (Class.cv (nb078AlphaDummy769))
              (Wff.classEq (Class.cv (nb078AlphaDummy925))
                (synCphi (Class.cv (nb078AlphaDummy926))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy931)) (Class.cab (nb078AlphaDummy925)
              (synWrex (nb078AlphaDummy926) (Class.cv (nb078AlphaDummy769))
                (Wff.classEq (Class.cv (nb078AlphaDummy925))
                  (synCphi (Class.cv (nb078AlphaDummy926)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy932 h))
          (Class.cab (nb078AlphaDummy927 h)
            (synWrex (nb078AlphaDummy928 h) (Class.cv (nb078AlphaDummy772 h))
              (Wff.classEq (Class.cv (nb078AlphaDummy927 h))
                (synCphi (Class.cv (nb078AlphaDummy928 h))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy932 h))
            (Class.cab (nb078AlphaDummy927 h)
              (synWrex (nb078AlphaDummy928 h) (Class.cv (nb078AlphaDummy772 h))
                (Wff.classEq (Class.cv (nb078AlphaDummy927 h))
                  (synCphi (Class.cv (nb078AlphaDummy928 h))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_769_ne_926 (nb078_alphaDummy_772_ne_928 h) <|
      TAlphaVar.there nb078_alphaDummy_769_ne_925 (nb078_alphaDummy_772_ne_927 h) <|
      TAlphaVar.there nb078_alphaDummy_769_ne_931 (nb078_alphaDummy_772_ne_932 h) <|
      TAlphaVar.there nb078_alphaDummy_769_ne_929 (nb078_alphaDummy_772_ne_930 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy769))).fv ∪ ((Class.cv
            (nb078AlphaDummy768))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy772 h))).fv ∪ ((Class.cv (nb078AlphaDummy771
            h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_926_ne_933 (nb078_alphaDummy_928_ne_935 h) <|
      TAlphaVar.there nb078_alphaDummy_926_ne_934 (nb078_alphaDummy_928_ne_936 h) <|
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
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_940_ne_947 (nb078_alphaDummy_943_ne_948 h) <|
                      TAlphaVar.there nb078_alphaDummy_940_ne_945 (nb078_alphaDummy_943_ne_946 h) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy933))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy935 h))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_941_ne_947 (nb078_alphaDummy_944_ne_948 h) <|
                  TAlphaVar.there nb078_alphaDummy_941_ne_945 (nb078_alphaDummy_944_ne_946 h) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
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
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
