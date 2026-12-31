/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C078C001Block044

/-! NF weak partition development: NAR4C078C001Part134. -/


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

theorem nb078_alphaDummy_926_ne_959 : nb078AlphaDummy926 ≠ nb078AlphaDummy959 := by
  unfold nb078AlphaDummy959
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1006 0)

theorem nb078_alphaDummy_928_ne_960 (h : Var) :
    (nb078AlphaDummy928 h) ≠ (nb078AlphaDummy960 h) := by
  unfold nb078AlphaDummy960
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1007 h) 0)

theorem nb078_alphaDummy_926_ne_957 : nb078AlphaDummy926 ≠ nb078AlphaDummy957 := by
  unfold nb078AlphaDummy957
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1004 0)

theorem nb078_alphaDummy_928_ne_958 (h : Var) :
    (nb078AlphaDummy928 h) ≠ (nb078AlphaDummy958 h) := by
  unfold nb078AlphaDummy958
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1005 h) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0111`. -/
@[expose]
noncomputable def nb078SplitAlpha0111 (x : Var) (y : Var) (h : Var) :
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
        ((nb078AlphaDummy765), (nb078AlphaDummy766 h)),
        ((nb078AlphaDummy763), (nb078AlphaDummy764 h)),
        ((nb078AlphaDummy002), h), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.classMem (Class.cv (nb078AlphaDummy957))
        (synCcompl (synCphi (Class.cv (nb078AlphaDummy926)))))
      (Wff.classMem (Class.cv (nb078AlphaDummy958 h))
        (synCcompl (synCphi (Class.cv (nb078AlphaDummy928 h))))) :=
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conjSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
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

theorem nb078_alphaDummy_768_ne_773 : nb078AlphaDummy768 ≠ nb078AlphaDummy773 := by
  unfold nb078AlphaDummy773
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0800 0)

theorem nb078_alphaDummy_771_ne_774 (h : Var) :
    (nb078AlphaDummy771 h) ≠ (nb078AlphaDummy774 h) := by
  unfold nb078AlphaDummy774
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0801 h) 0)

theorem nb078_alphaDummy_767_ne_773 : nb078AlphaDummy767 ≠ nb078AlphaDummy773 := by
  unfold nb078AlphaDummy773
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0798 0)

theorem nb078_alphaDummy_770_ne_774 (h : Var) :
    (nb078AlphaDummy770 h) ≠ (nb078AlphaDummy774 h) := by
  unfold nb078AlphaDummy774
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0799 h) 0)

theorem nb078_alphaDummy_768_ne_776 : nb078AlphaDummy768 ≠ nb078AlphaDummy776 := by
  unfold nb078AlphaDummy776
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0830 1)

theorem nb078_alphaDummy_771_ne_778 (h : Var) :
    (nb078AlphaDummy771 h) ≠ (nb078AlphaDummy778 h) := by
  unfold nb078AlphaDummy778
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0832 h) 1)

theorem nb078_alphaDummy_768_ne_775 : nb078AlphaDummy768 ≠ nb078AlphaDummy775 := by
  unfold nb078AlphaDummy775
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0830 0)

theorem nb078_alphaDummy_771_ne_777 (h : Var) :
    (nb078AlphaDummy771 h) ≠ (nb078AlphaDummy777 h) := by
  unfold nb078AlphaDummy777
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0832 h) 0)

theorem nb078_alphaDummy_768_ne_805 : nb078AlphaDummy768 ≠ nb078AlphaDummy805 := by
  unfold nb078AlphaDummy805
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0834 0)

theorem nb078_alphaDummy_771_ne_806 (h : Var) :
    (nb078AlphaDummy771 h) ≠ (nb078AlphaDummy806 h) := by
  unfold nb078AlphaDummy806
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0835 h) 0)

theorem nb078_alphaDummy_768_ne_779 : nb078AlphaDummy768 ≠ nb078AlphaDummy779 := by
  unfold nb078AlphaDummy779
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0831 0)

theorem nb078_alphaDummy_771_ne_780 (h : Var) :
    (nb078AlphaDummy771 h) ≠ (nb078AlphaDummy780 h) := by
  unfold nb078AlphaDummy780
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0833 h) 0)

theorem nb078_alphaDummy_769_ne_812 : nb078AlphaDummy769 ≠ nb078AlphaDummy812 := by
  unfold nb078AlphaDummy812
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0868 1)

theorem nb078_alphaDummy_772_ne_814 (h : Var) :
    (nb078AlphaDummy772 h) ≠ (nb078AlphaDummy814 h) := by
  unfold nb078AlphaDummy814
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0870 h) 1)

theorem nb078_alphaDummy_769_ne_811 : nb078AlphaDummy769 ≠ nb078AlphaDummy811 := by
  unfold nb078AlphaDummy811
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0868 0)

theorem nb078_alphaDummy_772_ne_813 (h : Var) :
    (nb078AlphaDummy772 h) ≠ (nb078AlphaDummy813 h) := by
  unfold nb078AlphaDummy813
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0870 h) 0)

theorem nb078_alphaDummy_769_ne_841 : nb078AlphaDummy769 ≠ nb078AlphaDummy841 := by
  unfold nb078AlphaDummy841
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0872 0)

theorem nb078_alphaDummy_772_ne_842 (h : Var) :
    (nb078AlphaDummy772 h) ≠ (nb078AlphaDummy842 h) := by
  unfold nb078AlphaDummy842
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0873 h) 0)

theorem nb078_alphaDummy_769_ne_815 : nb078AlphaDummy769 ≠ nb078AlphaDummy815 := by
  unfold nb078AlphaDummy815
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0869 0)

theorem nb078_alphaDummy_772_ne_816 (h : Var) :
    (nb078AlphaDummy772 h) ≠ (nb078AlphaDummy816 h) := by
  unfold nb078AlphaDummy816
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0871 h) 0)

theorem nb078_alphaDummy_848_ne_851 : nb078AlphaDummy848 ≠ nb078AlphaDummy851 := by
  unfold nb078AlphaDummy851
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0880 0)

theorem nb078_alphaDummy_850_ne_852 (h : Var) :
    (nb078AlphaDummy850 h) ≠ (nb078AlphaDummy852 h) := by
  unfold nb078AlphaDummy852
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0881 h) 0)

theorem nb078_alphaDummy_847_ne_851 : nb078AlphaDummy847 ≠ nb078AlphaDummy851 := by
  unfold nb078AlphaDummy851
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0878 0)

theorem nb078_alphaDummy_849_ne_852 (h : Var) :
    (nb078AlphaDummy849 h) ≠ (nb078AlphaDummy852 h) := by
  unfold nb078AlphaDummy852
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0879 h) 0)

theorem nb078_alphaDummy_848_ne_854 : nb078AlphaDummy848 ≠ nb078AlphaDummy854 := by
  unfold nb078AlphaDummy854
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0910 1)

theorem nb078_alphaDummy_850_ne_856 (h : Var) :
    (nb078AlphaDummy850 h) ≠ (nb078AlphaDummy856 h) := by
  unfold nb078AlphaDummy856
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0912 h) 1)

theorem nb078_alphaDummy_848_ne_853 : nb078AlphaDummy848 ≠ nb078AlphaDummy853 := by
  unfold nb078AlphaDummy853
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0910 0)

theorem nb078_alphaDummy_850_ne_855 (h : Var) :
    (nb078AlphaDummy850 h) ≠ (nb078AlphaDummy855 h) := by
  unfold nb078AlphaDummy855
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0912 h) 0)

theorem nb078_alphaDummy_848_ne_883 : nb078AlphaDummy848 ≠ nb078AlphaDummy883 := by
  unfold nb078AlphaDummy883
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0914 0)

theorem nb078_alphaDummy_850_ne_884 (h : Var) :
    (nb078AlphaDummy850 h) ≠ (nb078AlphaDummy884 h) := by
  unfold nb078AlphaDummy884
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0915 h) 0)

theorem nb078_alphaDummy_848_ne_857 : nb078AlphaDummy848 ≠ nb078AlphaDummy857 := by
  unfold nb078AlphaDummy857
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0911 0)

theorem nb078_alphaDummy_850_ne_858 (h : Var) :
    (nb078AlphaDummy850 h) ≠ (nb078AlphaDummy858 h) := by
  unfold nb078AlphaDummy858
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0913 h) 0)

theorem nb078_alphaDummy_847_ne_890 : nb078AlphaDummy847 ≠ nb078AlphaDummy890 := by
  unfold nb078AlphaDummy890
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0948 1)

theorem nb078_alphaDummy_849_ne_892 (h : Var) :
    (nb078AlphaDummy849 h) ≠ (nb078AlphaDummy892 h) := by
  unfold nb078AlphaDummy892
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0950 h) 1)

theorem nb078_alphaDummy_847_ne_889 : nb078AlphaDummy847 ≠ nb078AlphaDummy889 := by
  unfold nb078AlphaDummy889
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0948 0)

theorem nb078_alphaDummy_849_ne_891 (h : Var) :
    (nb078AlphaDummy849 h) ≠ (nb078AlphaDummy891 h) := by
  unfold nb078AlphaDummy891
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0950 h) 0)

theorem nb078_alphaDummy_847_ne_919 : nb078AlphaDummy847 ≠ nb078AlphaDummy919 := by
  unfold nb078AlphaDummy919
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0952 0)

theorem nb078_alphaDummy_849_ne_920 (h : Var) :
    (nb078AlphaDummy849 h) ≠ (nb078AlphaDummy920 h) := by
  unfold nb078AlphaDummy920
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0953 h) 0)

theorem nb078_alphaDummy_847_ne_893 : nb078AlphaDummy847 ≠ nb078AlphaDummy893 := by
  unfold nb078AlphaDummy893
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0949 0)

theorem nb078_alphaDummy_849_ne_894 (h : Var) :
    (nb078AlphaDummy849 h) ≠ (nb078AlphaDummy894 h) := by
  unfold nb078AlphaDummy894
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0951 h) 0)

theorem nb078_alphaDummy_002_ne_848 : nb078AlphaDummy002 ≠ nb078AlphaDummy848 := by
  unfold nb078AlphaDummy848
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0968 1)

theorem nb078_alphaDummy_h_ne_850 (h : Var) : h ≠ (nb078AlphaDummy850 h) := by
  unfold nb078AlphaDummy850
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0969 h) 1)

theorem nb078_alphaDummy_002_ne_847 : nb078AlphaDummy002 ≠ nb078AlphaDummy847 := by
  unfold nb078AlphaDummy847
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0968 0)

theorem nb078_alphaDummy_h_ne_849 (h : Var) : h ≠ (nb078AlphaDummy849 h) := by
  unfold nb078AlphaDummy849
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0969 h) 0)

theorem nb078_alphaDummy_002_ne_851 : nb078AlphaDummy002 ≠ nb078AlphaDummy851 := by
  unfold nb078AlphaDummy851
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0966 0)

theorem nb078_alphaDummy_h_ne_852 (h : Var) : h ≠ (nb078AlphaDummy852 h) := by
  unfold nb078AlphaDummy852
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0967 h) 0)

theorem nb078_alphaDummy_002_ne_769 : nb078AlphaDummy002 ≠ nb078AlphaDummy769 := by
  unfold nb078AlphaDummy769
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0962 2)

theorem nb078_alphaDummy_h_ne_772 (h : Var) : h ≠ (nb078AlphaDummy772 h) := by
  unfold nb078AlphaDummy772
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0964 h) 2)

theorem nb078_alphaDummy_002_ne_768 : nb078AlphaDummy002 ≠ nb078AlphaDummy768 := by
  unfold nb078AlphaDummy768
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0962 1)

theorem nb078_alphaDummy_h_ne_771 (h : Var) : h ≠ (nb078AlphaDummy771 h) := by
  unfold nb078AlphaDummy771
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0964 h) 1)

theorem nb078_alphaDummy_002_ne_767 : nb078AlphaDummy002 ≠ nb078AlphaDummy767 := by
  unfold nb078AlphaDummy767
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0962 0)

theorem nb078_alphaDummy_h_ne_770 (h : Var) : h ≠ (nb078AlphaDummy770 h) := by
  unfold nb078AlphaDummy770
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0964 h) 0)

theorem nb078_alphaDummy_002_ne_773 : nb078AlphaDummy002 ≠ nb078AlphaDummy773 := by
  unfold nb078AlphaDummy773
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0963 0)

theorem nb078_alphaDummy_h_ne_774 (h : Var) : h ≠ (nb078AlphaDummy774 h) := by
  unfold nb078AlphaDummy774
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0965 h) 0)

theorem nb078_alphaDummy_002_ne_765 : nb078AlphaDummy002 ≠ nb078AlphaDummy765 := by
  unfold nb078AlphaDummy765
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0960 0)

theorem nb078_alphaDummy_h_ne_766 (h : Var) : h ≠ (nb078AlphaDummy766 h) := by
  unfold nb078AlphaDummy766
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0961 h) 0)

theorem nb078_alphaDummy_002_ne_763 : nb078AlphaDummy002 ≠ nb078AlphaDummy763 := by
  unfold nb078AlphaDummy763
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0958 0)

theorem nb078_alphaDummy_h_ne_764 (h : Var) : h ≠ (nb078AlphaDummy764 h) := by
  unfold nb078AlphaDummy764
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0959 h) 0)

theorem nb078_alphaDummy_768_ne_926 : nb078AlphaDummy768 ≠ nb078AlphaDummy926 := by
  unfold nb078AlphaDummy926
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0998 1)

theorem nb078_alphaDummy_771_ne_928 (h : Var) :
    (nb078AlphaDummy771 h) ≠ (nb078AlphaDummy928 h) := by
  unfold nb078AlphaDummy928
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1000 h) 1)

theorem nb078_alphaDummy_768_ne_925 : nb078AlphaDummy768 ≠ nb078AlphaDummy925 := by
  unfold nb078AlphaDummy925
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0998 0)

theorem nb078_alphaDummy_771_ne_927 (h : Var) :
    (nb078AlphaDummy771 h) ≠ (nb078AlphaDummy927 h) := by
  unfold nb078AlphaDummy927
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1000 h) 0)

theorem nb078_alphaDummy_768_ne_955 : nb078AlphaDummy768 ≠ nb078AlphaDummy955 := by
  unfold nb078AlphaDummy955
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_1002 0)

theorem nb078_alphaDummy_771_ne_956 (h : Var) :
    (nb078AlphaDummy771 h) ≠ (nb078AlphaDummy956 h) := by
  unfold nb078AlphaDummy956
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1003 h) 0)

theorem nb078_alphaDummy_768_ne_929 : nb078AlphaDummy768 ≠ nb078AlphaDummy929 := by
  unfold nb078AlphaDummy929
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0999 0)

theorem nb078_alphaDummy_771_ne_930 (h : Var) :
    (nb078AlphaDummy771 h) ≠ (nb078AlphaDummy930 h) := by
  unfold nb078AlphaDummy930
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_1001 h) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0112`. -/
@[expose]
noncomputable def nb078SplitAlpha0112 (x : Var) (y : Var) (h : Var) :
    TAlphaWff
      [((nb078AlphaDummy768), (nb078AlphaDummy771 h)),
        ((nb078AlphaDummy767), (nb078AlphaDummy770 h)),
        ((nb078AlphaDummy773), (nb078AlphaDummy774 h)),
        ((nb078AlphaDummy765), (nb078AlphaDummy766 h)),
        ((nb078AlphaDummy763), (nb078AlphaDummy764 h)),
        ((nb078AlphaDummy002), h), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classEq (Class.cv (nb078AlphaDummy773))
          (synCop (Class.cv (nb078AlphaDummy767)) (Class.cv (nb078AlphaDummy768))))
        (Wff.neg (synWex (nb078AlphaDummy769) (synWa
              (synWbr (Class.cv (nb078AlphaDummy767))
                (synCcnv (Class.cv (nb078AlphaDummy002)))
                (Class.cv (nb078AlphaDummy769))) (synWbr (Class.cv (nb078AlphaDummy769))
                (Class.cv (nb078AlphaDummy002)) (Class.cv (nb078AlphaDummy768)))))))
      (Wff.imp (Wff.classEq (Class.cv (nb078AlphaDummy774 h))
          (synCop (Class.cv (nb078AlphaDummy770 h)) (Class.cv (nb078AlphaDummy771 h))))
        (Wff.neg (synWex (nb078AlphaDummy772 h) (synWa
              (synWbr (Class.cv (nb078AlphaDummy770 h)) (synCcnv (Class.cv h))
                (Class.cv (nb078AlphaDummy772 h)))
              (synWbr (Class.cv (nb078AlphaDummy772 h)) (Class.cv h)
                (Class.cv (nb078AlphaDummy771 h))))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there (Ne.symm nb078_alphaDummy_768_ne_773)
            (Ne.symm (nb078_alphaDummy_771_ne_774 h)) <| TAlphaVar.there
            (Ne.symm nb078_alphaDummy_767_ne_773) (Ne.symm (nb078_alphaDummy_770_ne_774 h)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0102 x y h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_768_ne_776 (nb078_alphaDummy_771_ne_778 h) <|
          TAlphaVar.there nb078_alphaDummy_768_ne_775 (nb078_alphaDummy_771_ne_777 h) <|
          TAlphaVar.there nb078_alphaDummy_768_ne_805 (nb078_alphaDummy_771_ne_806 h) <|
          TAlphaVar.there nb078_alphaDummy_768_ne_779 (nb078_alphaDummy_771_ne_780 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb078AlphaDummy767))).fv ∪ ((Class.cv
                (nb078AlphaDummy768))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb078AlphaDummy770 h))).fv ∪ ((Class.cv
                (nb078AlphaDummy771 h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab (TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0103 x y h)))) <|
  TAlphaWff.neg <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0104 x y h))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_769_ne_812 (nb078_alphaDummy_772_ne_814 h) <|
              TAlphaVar.there nb078_alphaDummy_769_ne_811 (nb078_alphaDummy_772_ne_813 h) <|
              TAlphaVar.there nb078_alphaDummy_769_ne_841 (nb078_alphaDummy_772_ne_842 h) <|
              TAlphaVar.there nb078_alphaDummy_769_ne_815 (nb078_alphaDummy_772_ne_816 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy767))).fv ∪ ((Class.cv
                    (nb078AlphaDummy769))).fv) (by decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy770 h))).fv ∪ ((Class.cv
                    (nb078AlphaDummy772 h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj (nb078SplitAlpha0105 x y h) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
            (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there (Ne.symm nb078_alphaDummy_848_ne_851)
                (Ne.symm (nb078_alphaDummy_850_ne_852 h)) <| TAlphaVar.there
                (Ne.symm nb078_alphaDummy_847_ne_851) (Ne.symm (nb078_alphaDummy_849_ne_852 h)) <|
              TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0106 x y h))) <|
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
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy847))).fv ∪ ((Class.cv
                    (nb078AlphaDummy848))).fv) (by decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy849 h))).fv ∪ ((Class.cv
                    (nb078AlphaDummy850 h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0107 x y h))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
            (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaWff.classMem
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0108 x y h))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_847_ne_890 (nb078_alphaDummy_849_ne_892 h) <|
              TAlphaVar.there nb078_alphaDummy_847_ne_889 (nb078_alphaDummy_849_ne_891 h) <|
              TAlphaVar.there nb078_alphaDummy_847_ne_919 (nb078_alphaDummy_849_ne_920 h) <|
              TAlphaVar.there nb078_alphaDummy_847_ne_893 (nb078_alphaDummy_849_ne_894 h) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy002))).fv) (by decide))
                (freshVar_injective (((Class.cv h)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy848))).fv ∪ ((Class.cv
                    (nb078AlphaDummy847))).fv) (by decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy850 h))).fv ∪ ((Class.cv
                    (nb078AlphaDummy849 h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0109 x y h))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
            (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_002_ne_848 (nb078_alphaDummy_h_ne_850 h) <|
      TAlphaVar.there nb078_alphaDummy_002_ne_847 (nb078_alphaDummy_h_ne_849 h) <|
      TAlphaVar.there nb078_alphaDummy_002_ne_851 (nb078_alphaDummy_h_ne_852 h) <|
      TAlphaVar.there nb078_alphaDummy_002_ne_769 (nb078_alphaDummy_h_ne_772 h) <|
      TAlphaVar.there nb078_alphaDummy_002_ne_768 (nb078_alphaDummy_h_ne_771 h) <|
      TAlphaVar.there nb078_alphaDummy_002_ne_767 (nb078_alphaDummy_h_ne_770 h) <|
      TAlphaVar.there nb078_alphaDummy_002_ne_773 (nb078_alphaDummy_h_ne_774 h) <|
      TAlphaVar.there nb078_alphaDummy_002_ne_765 (nb078_alphaDummy_h_ne_766 h) <|
      TAlphaVar.there nb078_alphaDummy_002_ne_763 (nb078_alphaDummy_h_ne_764 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb078SplitAlpha0110 x y h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_768_ne_926 (nb078_alphaDummy_771_ne_928 h) <|
          TAlphaVar.there nb078_alphaDummy_768_ne_925 (nb078_alphaDummy_771_ne_927 h) <|
          TAlphaVar.there nb078_alphaDummy_768_ne_955 (nb078_alphaDummy_771_ne_956 h) <|
          TAlphaVar.there nb078_alphaDummy_768_ne_929 (nb078_alphaDummy_771_ne_930 h) <|
          TAlphaVar.there
            (freshVar_injective (((Class.cv (nb078AlphaDummy002))).fv ∪ ((synCcnv (Class.cv
                (nb078AlphaDummy002)))).fv) (by decide))
            (freshVar_injective (((Class.cv h)).fv ∪ ((synCcnv (Class.cv h))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb078AlphaDummy769))).fv ∪ ((Class.cv
                (nb078AlphaDummy768))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb078AlphaDummy772 h))).fv ∪ ((Class.cv
                (nb078AlphaDummy771 h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj (nb078SplitAlpha0111 x y h) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaClass.cv <|
  TAlphaVar.there nb078_alphaDummy_002_ne_769 (nb078_alphaDummy_h_ne_772 h) <|
  TAlphaVar.there nb078_alphaDummy_002_ne_768 (nb078_alphaDummy_h_ne_771 h) <|
  TAlphaVar.there nb078_alphaDummy_002_ne_767 (nb078_alphaDummy_h_ne_770 h) <|
  TAlphaVar.there nb078_alphaDummy_002_ne_773 (nb078_alphaDummy_h_ne_774 h) <|
  TAlphaVar.there nb078_alphaDummy_002_ne_765 (nb078_alphaDummy_h_ne_766 h) <|
  TAlphaVar.there nb078_alphaDummy_002_ne_763 (nb078_alphaDummy_h_ne_764 h) (TAlphaVar.here _ _ _)

theorem nb078_wpp_notmem_2424 : (nb078AlphaDummy765) ∉ ((synCid)).fv := by
  simpa only [nb078AlphaDummy765, fv_syn_cid] using (nb078_compact_fv_empty_0602)

theorem nb078_wpp_notmem_2425 (h : Var) : (nb078AlphaDummy766 h) ∉ ((synCid)).fv := by
  simpa only [nb078AlphaDummy766, fv_syn_cid] using (nb078_compact_fv_empty_0603 h)

theorem nb078_wpp_notmem_2426 : (nb078AlphaDummy763) ∉ ((synCid)).fv := by
  simpa only [nb078AlphaDummy763, fv_syn_cid] using (nb078_compact_fv_empty_0604)

theorem nb078_wpp_notmem_2427 (h : Var) : (nb078AlphaDummy764 h) ∉ ((synCid)).fv := by
  simpa only [nb078AlphaDummy764, fv_syn_cid] using (nb078_compact_fv_empty_0605 h)

theorem nb078_wpp_notmem_2428 : (nb078AlphaDummy002) ∉ ((synCid)).fv := by
  simpa only [nb078AlphaDummy002, fv_syn_cid] using (nb078_compact_fv_empty_0606)

theorem nb078_wpp_notmem_2429 (h : Var) : h ∉ ((synCid)).fv := by
  simpa only [fv_syn_cid] using (nb078_compact_fv_empty_0607 h)

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
