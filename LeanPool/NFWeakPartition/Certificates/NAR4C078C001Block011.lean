/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C078C001Block010

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C078C001Part035`. -/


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

theorem nb078_alphaDummy_054_ne_087 : nb078AlphaDummy054 ≠ nb078AlphaDummy087 := by
  unfold nb078AlphaDummy087
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0078 0)

theorem nb078_alphaDummy_056_ne_088 (f : Var) :
    (nb078AlphaDummy056 f) ≠ (nb078AlphaDummy088 f) := by
  unfold nb078AlphaDummy088
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0079 f) 0)

theorem nb078_alphaDummy_054_ne_085 : nb078AlphaDummy054 ≠ nb078AlphaDummy085 := by
  unfold nb078AlphaDummy085
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0076 0)

theorem nb078_alphaDummy_056_ne_086 (f : Var) :
    (nb078AlphaDummy056 f) ≠ (nb078AlphaDummy086 f) := by
  unfold nb078AlphaDummy086
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0077 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0003`. -/
@[expose]
noncomputable def nb078SplitAlpha0003 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb078AlphaDummy085), (nb078AlphaDummy086 f)),
        ((nb078AlphaDummy054), (nb078AlphaDummy056 f)),
        ((nb078AlphaDummy053), (nb078AlphaDummy055 f)),
        ((nb078AlphaDummy083), (nb078AlphaDummy084 f)),
        ((nb078AlphaDummy057), (nb078AlphaDummy058 f)),
        ((nb078AlphaDummy011), (nb078AlphaDummy014 f)),
        ((nb078AlphaDummy010), (nb078AlphaDummy013 f)),
        ((nb078AlphaDummy009), (nb078AlphaDummy012 f)),
        ((nb078AlphaDummy015), (nb078AlphaDummy016 f)),
        ((nb078AlphaDummy007), (nb078AlphaDummy008 f)),
        ((nb078AlphaDummy005), (nb078AlphaDummy006 f)),
        ((nb078AlphaDummy000), f), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.classMem (Class.cv (nb078AlphaDummy085))
        (synCcompl (synCphi (Class.cv (nb078AlphaDummy054)))))
      (Wff.classMem (Class.cv (nb078AlphaDummy086 f))
        (synCcompl (synCphi (Class.cv (nb078AlphaDummy056 f))))) :=
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conjSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_054_ne_061 (nb078_alphaDummy_056_ne_063 f) <|
      TAlphaVar.there nb078_alphaDummy_054_ne_062 (nb078_alphaDummy_056_ne_064 f) <|
      TAlphaVar.there nb078_alphaDummy_054_ne_087 (nb078_alphaDummy_056_ne_088 f) <|
      TAlphaVar.there nb078_alphaDummy_054_ne_085 (nb078_alphaDummy_056_ne_086 f) <|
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

/-! Certificates from `NAR4C078C001Part036`. -/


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

theorem nb078_alphaDummy_089_ne_096 : nb078AlphaDummy089 ≠ nb078AlphaDummy096 := by
  unfold nb078AlphaDummy096
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0084 1)

theorem nb078_alphaDummy_091_ne_098 (f : Var) :
    (nb078AlphaDummy091 f) ≠ (nb078AlphaDummy098 f) := by
  unfold nb078AlphaDummy098
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0086 f) 1)

theorem nb078_alphaDummy_089_ne_095 : nb078AlphaDummy089 ≠ nb078AlphaDummy095 := by
  unfold nb078AlphaDummy095
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0084 0)

theorem nb078_alphaDummy_091_ne_097 (f : Var) :
    (nb078AlphaDummy091 f) ≠ (nb078AlphaDummy097 f) := by
  unfold nb078AlphaDummy097
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0086 f) 0)

theorem nb078_alphaDummy_089_ne_101 : nb078AlphaDummy089 ≠ nb078AlphaDummy101 := by
  unfold nb078AlphaDummy101
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0088 0)

theorem nb078_alphaDummy_091_ne_102 (f : Var) :
    (nb078AlphaDummy091 f) ≠ (nb078AlphaDummy102 f) := by
  unfold nb078AlphaDummy102
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0089 f) 0)

theorem nb078_alphaDummy_089_ne_099 : nb078AlphaDummy089 ≠ nb078AlphaDummy099 := by
  unfold nb078AlphaDummy099
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0085 0)

theorem nb078_alphaDummy_091_ne_100 (f : Var) :
    (nb078AlphaDummy091 f) ≠ (nb078AlphaDummy100 f) := by
  unfold nb078AlphaDummy100
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0087 f) 0)

theorem nb078_alphaDummy_096_ne_103 : nb078AlphaDummy096 ≠ nb078AlphaDummy103 := by
  unfold nb078AlphaDummy103
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0090 0)

theorem nb078_alphaDummy_098_ne_105 (f : Var) :
    (nb078AlphaDummy098 f) ≠ (nb078AlphaDummy105 f) := by
  unfold nb078AlphaDummy105
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0091 f) 0)

theorem nb078_alphaDummy_096_ne_104 : nb078AlphaDummy096 ≠ nb078AlphaDummy104 := by
  unfold nb078AlphaDummy104
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0090 1)

theorem nb078_alphaDummy_098_ne_106 (f : Var) :
    (nb078AlphaDummy098 f) ≠ (nb078AlphaDummy106 f) := by
  unfold nb078AlphaDummy106
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0091 f) 1)

theorem nb078_alphaDummy_103_ne_110 : nb078AlphaDummy103 ≠ nb078AlphaDummy110 := by
  unfold nb078AlphaDummy110
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0094 1)

theorem nb078_alphaDummy_105_ne_113 (f : Var) :
    (nb078AlphaDummy105 f) ≠ (nb078AlphaDummy113 f) := by
  unfold nb078AlphaDummy113
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0095 f) 1)

theorem nb078_alphaDummy_103_ne_109 : nb078AlphaDummy103 ≠ nb078AlphaDummy109 := by
  unfold nb078AlphaDummy109
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0094 0)

theorem nb078_alphaDummy_105_ne_112 (f : Var) :
    (nb078AlphaDummy105 f) ≠ (nb078AlphaDummy112 f) := by
  unfold nb078AlphaDummy112
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0095 f) 0)

theorem nb078_alphaDummy_103_ne_107 : nb078AlphaDummy103 ≠ nb078AlphaDummy107 := by
  unfold nb078AlphaDummy107
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0092 0)

theorem nb078_alphaDummy_105_ne_108 (f : Var) :
    (nb078AlphaDummy105 f) ≠ (nb078AlphaDummy108 f) := by
  unfold nb078AlphaDummy108
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0093 f) 0)

theorem nb078_alphaDummy_110_ne_117 : nb078AlphaDummy110 ≠ nb078AlphaDummy117 := by
  unfold nb078AlphaDummy117
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0098 0)

theorem nb078_alphaDummy_113_ne_118 (f : Var) :
    (nb078AlphaDummy113 f) ≠ (nb078AlphaDummy118 f) := by
  unfold nb078AlphaDummy118
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0099 f) 0)

theorem nb078_alphaDummy_110_ne_115 : nb078AlphaDummy110 ≠ nb078AlphaDummy115 := by
  unfold nb078AlphaDummy115
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0096 0)

theorem nb078_alphaDummy_113_ne_116 (f : Var) :
    (nb078AlphaDummy113 f) ≠ (nb078AlphaDummy116 f) := by
  unfold nb078AlphaDummy116
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0097 f) 0)

theorem nb078_alphaDummy_111_ne_117 : nb078AlphaDummy111 ≠ nb078AlphaDummy117 := by
  unfold nb078AlphaDummy117
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0102 0)

theorem nb078_alphaDummy_114_ne_118 (f : Var) :
    (nb078AlphaDummy114 f) ≠ (nb078AlphaDummy118 f) := by
  unfold nb078AlphaDummy118
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0103 f) 0)

theorem nb078_alphaDummy_111_ne_115 : nb078AlphaDummy111 ≠ nb078AlphaDummy115 := by
  unfold nb078AlphaDummy115
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0100 0)

theorem nb078_alphaDummy_114_ne_116 (f : Var) :
    (nb078AlphaDummy114 f) ≠ (nb078AlphaDummy116 f) := by
  unfold nb078AlphaDummy116
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0101 f) 0)

theorem nb078_alphaDummy_110_ne_121 : nb078AlphaDummy110 ≠ nb078AlphaDummy121 := by
  unfold nb078AlphaDummy121
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0106 0)

theorem nb078_alphaDummy_113_ne_122 (f : Var) :
    (nb078AlphaDummy113 f) ≠ (nb078AlphaDummy122 f) := by
  unfold nb078AlphaDummy122
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0107 f) 0)

theorem nb078_alphaDummy_110_ne_119 : nb078AlphaDummy110 ≠ nb078AlphaDummy119 := by
  unfold nb078AlphaDummy119
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0104 0)

theorem nb078_alphaDummy_113_ne_120 (f : Var) :
    (nb078AlphaDummy113 f) ≠ (nb078AlphaDummy120 f) := by
  unfold nb078AlphaDummy120
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0105 f) 0)

theorem nb078_alphaDummy_111_ne_123 : nb078AlphaDummy111 ≠ nb078AlphaDummy123 := by
  unfold nb078AlphaDummy123
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0110 0)

theorem nb078_alphaDummy_114_ne_124 (f : Var) :
    (nb078AlphaDummy114 f) ≠ (nb078AlphaDummy124 f) := by
  unfold nb078AlphaDummy124
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0111 f) 0)

theorem nb078_alphaDummy_111_ne_119 : nb078AlphaDummy111 ≠ nb078AlphaDummy119 := by
  unfold nb078AlphaDummy119
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0108 0)

theorem nb078_alphaDummy_114_ne_120 (f : Var) :
    (nb078AlphaDummy114 f) ≠ (nb078AlphaDummy120 f) := by
  unfold nb078AlphaDummy120
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0109 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0004`. -/
@[expose]
noncomputable def nb078SplitAlpha0004 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb078AlphaDummy101), (nb078AlphaDummy102 f)),
        ((nb078AlphaDummy099), (nb078AlphaDummy100 f)),
        ((nb078AlphaDummy090), (nb078AlphaDummy092 f)),
        ((nb078AlphaDummy089), (nb078AlphaDummy091 f)),
        ((nb078AlphaDummy093), (nb078AlphaDummy094 f)),
        ((nb078AlphaDummy011), (nb078AlphaDummy014 f)),
        ((nb078AlphaDummy010), (nb078AlphaDummy013 f)),
        ((nb078AlphaDummy009), (nb078AlphaDummy012 f)),
        ((nb078AlphaDummy015), (nb078AlphaDummy016 f)),
        ((nb078AlphaDummy007), (nb078AlphaDummy008 f)),
        ((nb078AlphaDummy005), (nb078AlphaDummy006 f)),
        ((nb078AlphaDummy000), f), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy101))
          (Class.cab (nb078AlphaDummy095)
            (synWrex (nb078AlphaDummy096) (Class.cv (nb078AlphaDummy089))
              (Wff.classEq (Class.cv (nb078AlphaDummy095))
                (synCphi (Class.cv (nb078AlphaDummy096))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy101)) (Class.cab (nb078AlphaDummy095)
              (synWrex (nb078AlphaDummy096) (Class.cv (nb078AlphaDummy089))
                (Wff.classEq (Class.cv (nb078AlphaDummy095))
                  (synCphi (Class.cv (nb078AlphaDummy096)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy102 f))
          (Class.cab (nb078AlphaDummy097 f)
            (synWrex (nb078AlphaDummy098 f) (Class.cv (nb078AlphaDummy091 f))
              (Wff.classEq (Class.cv (nb078AlphaDummy097 f))
                (synCphi (Class.cv (nb078AlphaDummy098 f))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy102 f))
            (Class.cab (nb078AlphaDummy097 f)
              (synWrex (nb078AlphaDummy098 f) (Class.cv (nb078AlphaDummy091 f))
                (Wff.classEq (Class.cv (nb078AlphaDummy097 f))
                  (synCphi (Class.cv (nb078AlphaDummy098 f))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_089_ne_096 (nb078_alphaDummy_091_ne_098 f) <|
      TAlphaVar.there nb078_alphaDummy_089_ne_095 (nb078_alphaDummy_091_ne_097 f) <|
      TAlphaVar.there nb078_alphaDummy_089_ne_101 (nb078_alphaDummy_091_ne_102 f) <|
      TAlphaVar.there nb078_alphaDummy_089_ne_099 (nb078_alphaDummy_091_ne_100 f) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy000))).fv) (by decide))
        (freshVar_injective (((Class.cv f)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy089))).fv ∪ ((Class.cv
            (nb078AlphaDummy090))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy091 f))).fv ∪ ((Class.cv (nb078AlphaDummy092
            f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_096_ne_103 (nb078_alphaDummy_098_ne_105 f) <|
      TAlphaVar.there nb078_alphaDummy_096_ne_104 (nb078_alphaDummy_098_ne_106 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy096))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy098 f))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_103_ne_110 (nb078_alphaDummy_105_ne_113 f) <|
              TAlphaVar.there nb078_alphaDummy_103_ne_109 (nb078_alphaDummy_105_ne_112 f) <|
              TAlphaVar.there nb078_alphaDummy_103_ne_107 (nb078_alphaDummy_105_ne_108 f) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_110_ne_117 (nb078_alphaDummy_113_ne_118 f) <|
                      TAlphaVar.there nb078_alphaDummy_110_ne_115 (nb078_alphaDummy_113_ne_116 f) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy103))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy105 f))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_111_ne_117 (nb078_alphaDummy_114_ne_118 f) <|
                  TAlphaVar.there nb078_alphaDummy_111_ne_115 (nb078_alphaDummy_114_ne_116 f) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy103))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy105 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy103))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy105 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_110_ne_121 (nb078_alphaDummy_113_ne_122 f) <|
              TAlphaVar.there nb078_alphaDummy_110_ne_119 (nb078_alphaDummy_113_ne_120 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy103))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy105 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_111_ne_123 (nb078_alphaDummy_114_ne_124 f) <|
          TAlphaVar.there nb078_alphaDummy_111_ne_119 (nb078_alphaDummy_114_ne_120 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_103_ne_107 (nb078_alphaDummy_105_ne_108 f) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_103_ne_107 (nb078_alphaDummy_105_ne_108 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_103_ne_107 (nb078_alphaDummy_105_ne_108 f) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C078C001Part037`. -/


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

theorem nb078_alphaDummy_096_ne_129 : nb078AlphaDummy096 ≠ nb078AlphaDummy129 := by
  unfold nb078AlphaDummy129
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0120 0)

theorem nb078_alphaDummy_098_ne_130 (f : Var) :
    (nb078AlphaDummy098 f) ≠ (nb078AlphaDummy130 f) := by
  unfold nb078AlphaDummy130
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0121 f) 0)

theorem nb078_alphaDummy_096_ne_127 : nb078AlphaDummy096 ≠ nb078AlphaDummy127 := by
  unfold nb078AlphaDummy127
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0118 0)

theorem nb078_alphaDummy_098_ne_128 (f : Var) :
    (nb078AlphaDummy098 f) ≠ (nb078AlphaDummy128 f) := by
  unfold nb078AlphaDummy128
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0119 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0005`. -/
@[expose]
noncomputable def nb078SplitAlpha0005 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb078AlphaDummy129), (nb078AlphaDummy130 f)),
        ((nb078AlphaDummy127), (nb078AlphaDummy128 f)),
        ((nb078AlphaDummy096), (nb078AlphaDummy098 f)),
        ((nb078AlphaDummy095), (nb078AlphaDummy097 f)),
        ((nb078AlphaDummy125), (nb078AlphaDummy126 f)),
        ((nb078AlphaDummy099), (nb078AlphaDummy100 f)),
        ((nb078AlphaDummy090), (nb078AlphaDummy092 f)),
        ((nb078AlphaDummy089), (nb078AlphaDummy091 f)),
        ((nb078AlphaDummy093), (nb078AlphaDummy094 f)),
        ((nb078AlphaDummy011), (nb078AlphaDummy014 f)),
        ((nb078AlphaDummy010), (nb078AlphaDummy013 f)),
        ((nb078AlphaDummy009), (nb078AlphaDummy012 f)),
        ((nb078AlphaDummy015), (nb078AlphaDummy016 f)),
        ((nb078AlphaDummy007), (nb078AlphaDummy008 f)),
        ((nb078AlphaDummy005), (nb078AlphaDummy006 f)),
        ((nb078AlphaDummy000), f), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy129))
          (synCphi (Class.cv (nb078AlphaDummy096)))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy129))
            (synCphi (Class.cv (nb078AlphaDummy096))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy130 f))
          (synCphi (Class.cv (nb078AlphaDummy098 f)))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy130 f))
            (synCphi (Class.cv (nb078AlphaDummy098 f)))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_096_ne_103 (nb078_alphaDummy_098_ne_105 f) <|
      TAlphaVar.there nb078_alphaDummy_096_ne_104 (nb078_alphaDummy_098_ne_106 f) <|
      TAlphaVar.there nb078_alphaDummy_096_ne_129 (nb078_alphaDummy_098_ne_130 f) <|
      TAlphaVar.there nb078_alphaDummy_096_ne_127 (nb078_alphaDummy_098_ne_128 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy096))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy098 f))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_103_ne_110 (nb078_alphaDummy_105_ne_113 f) <|
              TAlphaVar.there nb078_alphaDummy_103_ne_109 (nb078_alphaDummy_105_ne_112 f) <|
              TAlphaVar.there nb078_alphaDummy_103_ne_107 (nb078_alphaDummy_105_ne_108 f) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_110_ne_117 (nb078_alphaDummy_113_ne_118 f) <|
                      TAlphaVar.there nb078_alphaDummy_110_ne_115 (nb078_alphaDummy_113_ne_116 f) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy103))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy105 f))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_111_ne_117 (nb078_alphaDummy_114_ne_118 f) <|
                  TAlphaVar.there nb078_alphaDummy_111_ne_115 (nb078_alphaDummy_114_ne_116 f) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy103))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy105 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy103))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy105 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_110_ne_121 (nb078_alphaDummy_113_ne_122 f) <|
              TAlphaVar.there nb078_alphaDummy_110_ne_119 (nb078_alphaDummy_113_ne_120 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy103))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy105 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_111_ne_123 (nb078_alphaDummy_114_ne_124 f) <|
          TAlphaVar.there nb078_alphaDummy_111_ne_119 (nb078_alphaDummy_114_ne_120 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_103_ne_107 (nb078_alphaDummy_105_ne_108 f) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_103_ne_107 (nb078_alphaDummy_105_ne_108 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_103_ne_107 (nb078_alphaDummy_105_ne_108 f) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
