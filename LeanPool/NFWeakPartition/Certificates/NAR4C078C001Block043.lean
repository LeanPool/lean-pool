/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C078C001Block042

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C078C001Part128`. -/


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

theorem nb078_alphaDummy_812_ne_845 : nb078AlphaDummy812 ≠ nb078AlphaDummy845 := by
  unfold nb078AlphaDummy845
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0876 0)

theorem nb078_alphaDummy_814_ne_846 (h : Var) :
    (nb078AlphaDummy814 h) ≠ (nb078AlphaDummy846 h) := by
  unfold nb078AlphaDummy846
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0877 h) 0)

theorem nb078_alphaDummy_812_ne_843 : nb078AlphaDummy812 ≠ nb078AlphaDummy843 := by
  unfold nb078AlphaDummy843
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0874 0)

theorem nb078_alphaDummy_814_ne_844 (h : Var) :
    (nb078AlphaDummy814 h) ≠ (nb078AlphaDummy844 h) := by
  unfold nb078AlphaDummy844
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0875 h) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0105`. -/
@[expose]
noncomputable def nb078SplitAlpha0105 (x : Var) (y : Var) (h : Var) :
    TAlphaWff
      [((nb078AlphaDummy843), (nb078AlphaDummy844 h)),
        ((nb078AlphaDummy812), (nb078AlphaDummy814 h)),
        ((nb078AlphaDummy811), (nb078AlphaDummy813 h)),
        ((nb078AlphaDummy841), (nb078AlphaDummy842 h)),
        ((nb078AlphaDummy815), (nb078AlphaDummy816 h)),
        ((nb078AlphaDummy769), (nb078AlphaDummy772 h)),
        ((nb078AlphaDummy768), (nb078AlphaDummy771 h)),
        ((nb078AlphaDummy767), (nb078AlphaDummy770 h)),
        ((nb078AlphaDummy773), (nb078AlphaDummy774 h)),
        ((nb078AlphaDummy765), (nb078AlphaDummy766 h)),
        ((nb078AlphaDummy763), (nb078AlphaDummy764 h)),
        ((nb078AlphaDummy002), h), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.classMem (Class.cv (nb078AlphaDummy843))
        (synCcompl (synCphi (Class.cv (nb078AlphaDummy812)))))
      (Wff.classMem (Class.cv (nb078AlphaDummy844 h))
        (synCcompl (synCphi (Class.cv (nb078AlphaDummy814 h))))) :=
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conjSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_812_ne_819 (nb078_alphaDummy_814_ne_821 h) <|
      TAlphaVar.there nb078_alphaDummy_812_ne_820 (nb078_alphaDummy_814_ne_822 h) <|
      TAlphaVar.there nb078_alphaDummy_812_ne_845 (nb078_alphaDummy_814_ne_846 h) <|
      TAlphaVar.there nb078_alphaDummy_812_ne_843 (nb078_alphaDummy_814_ne_844 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy812))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy814 h))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_819_ne_826 (nb078_alphaDummy_821_ne_829 h) <|
              TAlphaVar.there nb078_alphaDummy_819_ne_825 (nb078_alphaDummy_821_ne_828 h) <|
              TAlphaVar.there nb078_alphaDummy_819_ne_823 (nb078_alphaDummy_821_ne_824 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_826_ne_833 (nb078_alphaDummy_829_ne_834 h) <|
                      TAlphaVar.there nb078_alphaDummy_826_ne_831 (nb078_alphaDummy_829_ne_832 h) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy819))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy821 h))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_827_ne_833 (nb078_alphaDummy_830_ne_834 h) <|
                  TAlphaVar.there nb078_alphaDummy_827_ne_831 (nb078_alphaDummy_830_ne_832 h) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy819))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy821 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy819))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy821 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_826_ne_837 (nb078_alphaDummy_829_ne_838 h) <|
              TAlphaVar.there nb078_alphaDummy_826_ne_835 (nb078_alphaDummy_829_ne_836 h) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy819))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy821 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_827_ne_839 (nb078_alphaDummy_830_ne_840 h) <|
          TAlphaVar.there nb078_alphaDummy_827_ne_835 (nb078_alphaDummy_830_ne_836 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_819_ne_823 (nb078_alphaDummy_821_ne_824 h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_819_ne_823 (nb078_alphaDummy_821_ne_824 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_819_ne_823 (nb078_alphaDummy_821_ne_824 h) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C078C001Part129`. -/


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

theorem nb078_alphaDummy_847_ne_854 : nb078AlphaDummy847 ≠ nb078AlphaDummy854 := by
  unfold nb078AlphaDummy854
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0882 1)

theorem nb078_alphaDummy_849_ne_856 (h : Var) :
    (nb078AlphaDummy849 h) ≠ (nb078AlphaDummy856 h) := by
  unfold nb078AlphaDummy856
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0884 h) 1)

theorem nb078_alphaDummy_847_ne_853 : nb078AlphaDummy847 ≠ nb078AlphaDummy853 := by
  unfold nb078AlphaDummy853
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0882 0)

theorem nb078_alphaDummy_849_ne_855 (h : Var) :
    (nb078AlphaDummy849 h) ≠ (nb078AlphaDummy855 h) := by
  unfold nb078AlphaDummy855
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0884 h) 0)

theorem nb078_alphaDummy_847_ne_859 : nb078AlphaDummy847 ≠ nb078AlphaDummy859 := by
  unfold nb078AlphaDummy859
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0886 0)

theorem nb078_alphaDummy_849_ne_860 (h : Var) :
    (nb078AlphaDummy849 h) ≠ (nb078AlphaDummy860 h) := by
  unfold nb078AlphaDummy860
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0887 h) 0)

theorem nb078_alphaDummy_847_ne_857 : nb078AlphaDummy847 ≠ nb078AlphaDummy857 := by
  unfold nb078AlphaDummy857
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0883 0)

theorem nb078_alphaDummy_849_ne_858 (h : Var) :
    (nb078AlphaDummy849 h) ≠ (nb078AlphaDummy858 h) := by
  unfold nb078AlphaDummy858
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0885 h) 0)

theorem nb078_alphaDummy_854_ne_861 : nb078AlphaDummy854 ≠ nb078AlphaDummy861 := by
  unfold nb078AlphaDummy861
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0888 0)

theorem nb078_alphaDummy_856_ne_863 (h : Var) :
    (nb078AlphaDummy856 h) ≠ (nb078AlphaDummy863 h) := by
  unfold nb078AlphaDummy863
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0889 h) 0)

theorem nb078_alphaDummy_854_ne_862 : nb078AlphaDummy854 ≠ nb078AlphaDummy862 := by
  unfold nb078AlphaDummy862
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0888 1)

theorem nb078_alphaDummy_856_ne_864 (h : Var) :
    (nb078AlphaDummy856 h) ≠ (nb078AlphaDummy864 h) := by
  unfold nb078AlphaDummy864
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0889 h) 1)

theorem nb078_alphaDummy_861_ne_868 : nb078AlphaDummy861 ≠ nb078AlphaDummy868 := by
  unfold nb078AlphaDummy868
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0892 1)

theorem nb078_alphaDummy_863_ne_871 (h : Var) :
    (nb078AlphaDummy863 h) ≠ (nb078AlphaDummy871 h) := by
  unfold nb078AlphaDummy871
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0893 h) 1)

theorem nb078_alphaDummy_861_ne_867 : nb078AlphaDummy861 ≠ nb078AlphaDummy867 := by
  unfold nb078AlphaDummy867
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0892 0)

theorem nb078_alphaDummy_863_ne_870 (h : Var) :
    (nb078AlphaDummy863 h) ≠ (nb078AlphaDummy870 h) := by
  unfold nb078AlphaDummy870
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0893 h) 0)

theorem nb078_alphaDummy_861_ne_865 : nb078AlphaDummy861 ≠ nb078AlphaDummy865 := by
  unfold nb078AlphaDummy865
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0890 0)

theorem nb078_alphaDummy_863_ne_866 (h : Var) :
    (nb078AlphaDummy863 h) ≠ (nb078AlphaDummy866 h) := by
  unfold nb078AlphaDummy866
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0891 h) 0)

theorem nb078_alphaDummy_868_ne_875 : nb078AlphaDummy868 ≠ nb078AlphaDummy875 := by
  unfold nb078AlphaDummy875
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0896 0)

theorem nb078_alphaDummy_871_ne_876 (h : Var) :
    (nb078AlphaDummy871 h) ≠ (nb078AlphaDummy876 h) := by
  unfold nb078AlphaDummy876
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0897 h) 0)

theorem nb078_alphaDummy_868_ne_873 : nb078AlphaDummy868 ≠ nb078AlphaDummy873 := by
  unfold nb078AlphaDummy873
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0894 0)

theorem nb078_alphaDummy_871_ne_874 (h : Var) :
    (nb078AlphaDummy871 h) ≠ (nb078AlphaDummy874 h) := by
  unfold nb078AlphaDummy874
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0895 h) 0)

theorem nb078_alphaDummy_869_ne_875 : nb078AlphaDummy869 ≠ nb078AlphaDummy875 := by
  unfold nb078AlphaDummy875
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0900 0)

theorem nb078_alphaDummy_872_ne_876 (h : Var) :
    (nb078AlphaDummy872 h) ≠ (nb078AlphaDummy876 h) := by
  unfold nb078AlphaDummy876
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0901 h) 0)

theorem nb078_alphaDummy_869_ne_873 : nb078AlphaDummy869 ≠ nb078AlphaDummy873 := by
  unfold nb078AlphaDummy873
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0898 0)

theorem nb078_alphaDummy_872_ne_874 (h : Var) :
    (nb078AlphaDummy872 h) ≠ (nb078AlphaDummy874 h) := by
  unfold nb078AlphaDummy874
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0899 h) 0)

theorem nb078_alphaDummy_868_ne_879 : nb078AlphaDummy868 ≠ nb078AlphaDummy879 := by
  unfold nb078AlphaDummy879
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0904 0)

theorem nb078_alphaDummy_871_ne_880 (h : Var) :
    (nb078AlphaDummy871 h) ≠ (nb078AlphaDummy880 h) := by
  unfold nb078AlphaDummy880
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0905 h) 0)

theorem nb078_alphaDummy_868_ne_877 : nb078AlphaDummy868 ≠ nb078AlphaDummy877 := by
  unfold nb078AlphaDummy877
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0902 0)

theorem nb078_alphaDummy_871_ne_878 (h : Var) :
    (nb078AlphaDummy871 h) ≠ (nb078AlphaDummy878 h) := by
  unfold nb078AlphaDummy878
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0903 h) 0)

theorem nb078_alphaDummy_869_ne_881 : nb078AlphaDummy869 ≠ nb078AlphaDummy881 := by
  unfold nb078AlphaDummy881
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0908 0)

theorem nb078_alphaDummy_872_ne_882 (h : Var) :
    (nb078AlphaDummy872 h) ≠ (nb078AlphaDummy882 h) := by
  unfold nb078AlphaDummy882
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0909 h) 0)

theorem nb078_alphaDummy_869_ne_877 : nb078AlphaDummy869 ≠ nb078AlphaDummy877 := by
  unfold nb078AlphaDummy877
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0906 0)

theorem nb078_alphaDummy_872_ne_878 (h : Var) :
    (nb078AlphaDummy872 h) ≠ (nb078AlphaDummy878 h) := by
  unfold nb078AlphaDummy878
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0907 h) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0106`. -/
@[expose]
noncomputable def nb078SplitAlpha0106 (x : Var) (y : Var) (h : Var) :
    TAlphaWff
      [((nb078AlphaDummy859), (nb078AlphaDummy860 h)),
        ((nb078AlphaDummy857), (nb078AlphaDummy858 h)),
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
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy859))
          (Class.cab (nb078AlphaDummy853)
            (synWrex (nb078AlphaDummy854) (Class.cv (nb078AlphaDummy847))
              (Wff.classEq (Class.cv (nb078AlphaDummy853))
                (synCphi (Class.cv (nb078AlphaDummy854))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy859)) (Class.cab (nb078AlphaDummy853)
              (synWrex (nb078AlphaDummy854) (Class.cv (nb078AlphaDummy847))
                (Wff.classEq (Class.cv (nb078AlphaDummy853))
                  (synCphi (Class.cv (nb078AlphaDummy854)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy860 h))
          (Class.cab (nb078AlphaDummy855 h)
            (synWrex (nb078AlphaDummy856 h) (Class.cv (nb078AlphaDummy849 h))
              (Wff.classEq (Class.cv (nb078AlphaDummy855 h))
                (synCphi (Class.cv (nb078AlphaDummy856 h))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy860 h))
            (Class.cab (nb078AlphaDummy855 h)
              (synWrex (nb078AlphaDummy856 h) (Class.cv (nb078AlphaDummy849 h))
                (Wff.classEq (Class.cv (nb078AlphaDummy855 h))
                  (synCphi (Class.cv (nb078AlphaDummy856 h))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_847_ne_854 (nb078_alphaDummy_849_ne_856 h) <|
      TAlphaVar.there nb078_alphaDummy_847_ne_853 (nb078_alphaDummy_849_ne_855 h) <|
      TAlphaVar.there nb078_alphaDummy_847_ne_859 (nb078_alphaDummy_849_ne_860 h) <|
      TAlphaVar.there nb078_alphaDummy_847_ne_857 (nb078_alphaDummy_849_ne_858 h) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy002))).fv) (by decide))
        (freshVar_injective (((Class.cv h)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy847))).fv ∪ ((Class.cv
            (nb078AlphaDummy848))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy849 h))).fv ∪ ((Class.cv (nb078AlphaDummy850
            h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_854_ne_861 (nb078_alphaDummy_856_ne_863 h) <|
      TAlphaVar.there nb078_alphaDummy_854_ne_862 (nb078_alphaDummy_856_ne_864 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy854))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy856 h))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_861_ne_868 (nb078_alphaDummy_863_ne_871 h) <|
              TAlphaVar.there nb078_alphaDummy_861_ne_867 (nb078_alphaDummy_863_ne_870 h) <|
              TAlphaVar.there nb078_alphaDummy_861_ne_865 (nb078_alphaDummy_863_ne_866 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_868_ne_875 (nb078_alphaDummy_871_ne_876 h) <|
                      TAlphaVar.there nb078_alphaDummy_868_ne_873 (nb078_alphaDummy_871_ne_874 h) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy861))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy863 h))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_869_ne_875 (nb078_alphaDummy_872_ne_876 h) <|
                  TAlphaVar.there nb078_alphaDummy_869_ne_873 (nb078_alphaDummy_872_ne_874 h) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy861))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy863 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy861))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy863 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_868_ne_879 (nb078_alphaDummy_871_ne_880 h) <|
              TAlphaVar.there nb078_alphaDummy_868_ne_877 (nb078_alphaDummy_871_ne_878 h) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy861))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy863 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_869_ne_881 (nb078_alphaDummy_872_ne_882 h) <|
          TAlphaVar.there nb078_alphaDummy_869_ne_877 (nb078_alphaDummy_872_ne_878 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_861_ne_865 (nb078_alphaDummy_863_ne_866 h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_861_ne_865 (nb078_alphaDummy_863_ne_866 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_861_ne_865 (nb078_alphaDummy_863_ne_866 h) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C078C001Part130`. -/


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

theorem nb078_alphaDummy_854_ne_887 : nb078AlphaDummy854 ≠ nb078AlphaDummy887 := by
  unfold nb078AlphaDummy887
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0918 0)

theorem nb078_alphaDummy_856_ne_888 (h : Var) :
    (nb078AlphaDummy856 h) ≠ (nb078AlphaDummy888 h) := by
  unfold nb078AlphaDummy888
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0919 h) 0)

theorem nb078_alphaDummy_854_ne_885 : nb078AlphaDummy854 ≠ nb078AlphaDummy885 := by
  unfold nb078AlphaDummy885
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0916 0)

theorem nb078_alphaDummy_856_ne_886 (h : Var) :
    (nb078AlphaDummy856 h) ≠ (nb078AlphaDummy886 h) := by
  unfold nb078AlphaDummy886
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0917 h) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0107`. -/
@[expose]
noncomputable def nb078SplitAlpha0107 (x : Var) (y : Var) (h : Var) :
    TAlphaWff
      [((nb078AlphaDummy887), (nb078AlphaDummy888 h)),
        ((nb078AlphaDummy885), (nb078AlphaDummy886 h)),
        ((nb078AlphaDummy854), (nb078AlphaDummy856 h)),
        ((nb078AlphaDummy853), (nb078AlphaDummy855 h)),
        ((nb078AlphaDummy883), (nb078AlphaDummy884 h)),
        ((nb078AlphaDummy857), (nb078AlphaDummy858 h)),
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
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy887))
          (synCphi (Class.cv (nb078AlphaDummy854)))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy887))
            (synCphi (Class.cv (nb078AlphaDummy854))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy888 h))
          (synCphi (Class.cv (nb078AlphaDummy856 h)))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy888 h))
            (synCphi (Class.cv (nb078AlphaDummy856 h)))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_854_ne_861 (nb078_alphaDummy_856_ne_863 h) <|
      TAlphaVar.there nb078_alphaDummy_854_ne_862 (nb078_alphaDummy_856_ne_864 h) <|
      TAlphaVar.there nb078_alphaDummy_854_ne_887 (nb078_alphaDummy_856_ne_888 h) <|
      TAlphaVar.there nb078_alphaDummy_854_ne_885 (nb078_alphaDummy_856_ne_886 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy854))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy856 h))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_861_ne_868 (nb078_alphaDummy_863_ne_871 h) <|
              TAlphaVar.there nb078_alphaDummy_861_ne_867 (nb078_alphaDummy_863_ne_870 h) <|
              TAlphaVar.there nb078_alphaDummy_861_ne_865 (nb078_alphaDummy_863_ne_866 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_868_ne_875 (nb078_alphaDummy_871_ne_876 h) <|
                      TAlphaVar.there nb078_alphaDummy_868_ne_873 (nb078_alphaDummy_871_ne_874 h) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy861))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy863 h))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_869_ne_875 (nb078_alphaDummy_872_ne_876 h) <|
                  TAlphaVar.there nb078_alphaDummy_869_ne_873 (nb078_alphaDummy_872_ne_874 h) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy861))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy863 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy861))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy863 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_868_ne_879 (nb078_alphaDummy_871_ne_880 h) <|
              TAlphaVar.there nb078_alphaDummy_868_ne_877 (nb078_alphaDummy_871_ne_878 h) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy861))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy863 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_869_ne_881 (nb078_alphaDummy_872_ne_882 h) <|
          TAlphaVar.there nb078_alphaDummy_869_ne_877 (nb078_alphaDummy_872_ne_878 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_861_ne_865 (nb078_alphaDummy_863_ne_866 h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_861_ne_865 (nb078_alphaDummy_863_ne_866 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_861_ne_865 (nb078_alphaDummy_863_ne_866 h) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
