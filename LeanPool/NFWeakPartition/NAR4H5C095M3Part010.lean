/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NAR4H5C095M3Part009

/-! NF weak partition development: NAR4H5C095M3Part010. -/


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

theorem nb095_alphaDummy_056_ne_089 (D R S_cls E : Class) :
    (nb095AlphaDummy056 D R S_cls E) ≠ (nb095AlphaDummy089 D R S_cls E) := by
  unfold nb095AlphaDummy089
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0078 D R S_cls E) 0)

theorem nb095_alphaDummy_058_ne_090 (f : Var) :
    (nb095AlphaDummy058 f) ≠ (nb095AlphaDummy090 f) := by
  unfold nb095AlphaDummy090
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0079 f) 0)

theorem nb095_alphaDummy_056_ne_087 (D R S_cls E : Class) :
    (nb095AlphaDummy056 D R S_cls E) ≠ (nb095AlphaDummy087 D R S_cls E) := by
  unfold nb095AlphaDummy087
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0076 D R S_cls E) 0)

theorem nb095_alphaDummy_058_ne_088 (f : Var) :
    (nb095AlphaDummy058 f) ≠ (nb095AlphaDummy088 f) := by
  unfold nb095AlphaDummy088
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0077 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb095_split_alpha_0003`. -/
@[expose]
noncomputable def nb095SplitAlpha0003 (x : Var) (u : Var) (D : Class) (R : Class)
    (S_cls : Class) (f : Var) (E : Class) :
    TAlphaWff
      [((nb095AlphaDummy087 D R S_cls E), (nb095AlphaDummy088 f)),
        ((nb095AlphaDummy056 D R S_cls E), (nb095AlphaDummy058 f)),
        ((nb095AlphaDummy055 D R S_cls E), (nb095AlphaDummy057 f)),
        ((nb095AlphaDummy085 D R S_cls E), (nb095AlphaDummy086 f)),
        ((nb095AlphaDummy059 D R S_cls E), (nb095AlphaDummy060 f)),
        ((nb095AlphaDummy013 D R S_cls E), (nb095AlphaDummy016 f)),
        ((nb095AlphaDummy012 D R S_cls E), (nb095AlphaDummy015 f)),
        ((nb095AlphaDummy011 D R S_cls E), (nb095AlphaDummy014 f)),
        ((nb095AlphaDummy017 D R S_cls E), (nb095AlphaDummy018 f)),
        ((nb095AlphaDummy009 D R S_cls E), (nb095AlphaDummy010 f)),
        ((nb095AlphaDummy007 D R S_cls E), (nb095AlphaDummy008 f)),
        ((nb095AlphaDummy001 D R S_cls E), u),
        ((nb095AlphaDummy002 D R S_cls E), x),
        ((nb095AlphaDummy000 D R S_cls E), f)]
      (Wff.classMem (Class.cv (nb095AlphaDummy087 D R S_cls E))
        (synCcompl (synCphi (Class.cv (nb095AlphaDummy056 D R S_cls E)))))
      (Wff.classMem (Class.cv (nb095AlphaDummy088 f))
        (synCcompl (synCphi (Class.cv (nb095AlphaDummy058 f))))) :=
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conjSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_056_ne_063 D R S_cls E) (nb095_alphaDummy_058_ne_065 f) <|
      TAlphaVar.there (nb095_alphaDummy_056_ne_064 D R S_cls E) (nb095_alphaDummy_058_ne_066 f) <|
      TAlphaVar.there (nb095_alphaDummy_056_ne_089 D R S_cls E) (nb095_alphaDummy_058_ne_090 f) <|
      TAlphaVar.there (nb095_alphaDummy_056_ne_087 D R S_cls E) (nb095_alphaDummy_058_ne_088 f) <|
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

theorem nb095_alphaDummy_091_ne_098 (D R S_cls E : Class) :
    (nb095AlphaDummy091 D R S_cls E) ≠ (nb095AlphaDummy098 D R S_cls E) := by
  unfold nb095AlphaDummy098
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0084 D R S_cls E) 1)

theorem nb095_alphaDummy_093_ne_100 (f : Var) :
    (nb095AlphaDummy093 f) ≠ (nb095AlphaDummy100 f) := by
  unfold nb095AlphaDummy100
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0086 f) 1)

theorem nb095_alphaDummy_091_ne_097 (D R S_cls E : Class) :
    (nb095AlphaDummy091 D R S_cls E) ≠ (nb095AlphaDummy097 D R S_cls E) := by
  unfold nb095AlphaDummy097
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0084 D R S_cls E) 0)

theorem nb095_alphaDummy_093_ne_099 (f : Var) :
    (nb095AlphaDummy093 f) ≠ (nb095AlphaDummy099 f) := by
  unfold nb095AlphaDummy099
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0086 f) 0)

theorem nb095_alphaDummy_091_ne_103 (D R S_cls E : Class) :
    (nb095AlphaDummy091 D R S_cls E) ≠ (nb095AlphaDummy103 D R S_cls E) := by
  unfold nb095AlphaDummy103
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0088 D R S_cls E) 0)

theorem nb095_alphaDummy_093_ne_104 (f : Var) :
    (nb095AlphaDummy093 f) ≠ (nb095AlphaDummy104 f) := by
  unfold nb095AlphaDummy104
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0089 f) 0)

theorem nb095_alphaDummy_091_ne_101 (D R S_cls E : Class) :
    (nb095AlphaDummy091 D R S_cls E) ≠ (nb095AlphaDummy101 D R S_cls E) := by
  unfold nb095AlphaDummy101
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0085 D R S_cls E) 0)

theorem nb095_alphaDummy_093_ne_102 (f : Var) :
    (nb095AlphaDummy093 f) ≠ (nb095AlphaDummy102 f) := by
  unfold nb095AlphaDummy102
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0087 f) 0)

theorem nb095_alphaDummy_098_ne_105 (D R S_cls E : Class) :
    (nb095AlphaDummy098 D R S_cls E) ≠ (nb095AlphaDummy105 D R S_cls E) := by
  unfold nb095AlphaDummy105
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0090 D R S_cls E) 0)

theorem nb095_alphaDummy_100_ne_107 (f : Var) :
    (nb095AlphaDummy100 f) ≠ (nb095AlphaDummy107 f) := by
  unfold nb095AlphaDummy107
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0091 f) 0)

theorem nb095_alphaDummy_098_ne_106 (D R S_cls E : Class) :
    (nb095AlphaDummy098 D R S_cls E) ≠ (nb095AlphaDummy106 D R S_cls E) := by
  unfold nb095AlphaDummy106
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0090 D R S_cls E) 1)

theorem nb095_alphaDummy_100_ne_108 (f : Var) :
    (nb095AlphaDummy100 f) ≠ (nb095AlphaDummy108 f) := by
  unfold nb095AlphaDummy108
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0091 f) 1)

theorem nb095_alphaDummy_105_ne_112 (D R S_cls E : Class) :
    (nb095AlphaDummy105 D R S_cls E) ≠ (nb095AlphaDummy112 D R S_cls E) := by
  unfold nb095AlphaDummy112
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0094 D R S_cls E) 1)

theorem nb095_alphaDummy_107_ne_115 (f : Var) :
    (nb095AlphaDummy107 f) ≠ (nb095AlphaDummy115 f) := by
  unfold nb095AlphaDummy115
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0095 f) 1)

theorem nb095_alphaDummy_105_ne_111 (D R S_cls E : Class) :
    (nb095AlphaDummy105 D R S_cls E) ≠ (nb095AlphaDummy111 D R S_cls E) := by
  unfold nb095AlphaDummy111
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0094 D R S_cls E) 0)

theorem nb095_alphaDummy_107_ne_114 (f : Var) :
    (nb095AlphaDummy107 f) ≠ (nb095AlphaDummy114 f) := by
  unfold nb095AlphaDummy114
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0095 f) 0)

theorem nb095_alphaDummy_105_ne_109 (D R S_cls E : Class) :
    (nb095AlphaDummy105 D R S_cls E) ≠ (nb095AlphaDummy109 D R S_cls E) := by
  unfold nb095AlphaDummy109
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0092 D R S_cls E) 0)

theorem nb095_alphaDummy_107_ne_110 (f : Var) :
    (nb095AlphaDummy107 f) ≠ (nb095AlphaDummy110 f) := by
  unfold nb095AlphaDummy110
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0093 f) 0)

theorem nb095_alphaDummy_112_ne_119 (D R S_cls E : Class) :
    (nb095AlphaDummy112 D R S_cls E) ≠ (nb095AlphaDummy119 D R S_cls E) := by
  unfold nb095AlphaDummy119
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0098 D R S_cls E) 0)

theorem nb095_alphaDummy_115_ne_120 (f : Var) :
    (nb095AlphaDummy115 f) ≠ (nb095AlphaDummy120 f) := by
  unfold nb095AlphaDummy120
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0099 f) 0)

theorem nb095_alphaDummy_112_ne_117 (D R S_cls E : Class) :
    (nb095AlphaDummy112 D R S_cls E) ≠ (nb095AlphaDummy117 D R S_cls E) := by
  unfold nb095AlphaDummy117
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0096 D R S_cls E) 0)

theorem nb095_alphaDummy_115_ne_118 (f : Var) :
    (nb095AlphaDummy115 f) ≠ (nb095AlphaDummy118 f) := by
  unfold nb095AlphaDummy118
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0097 f) 0)

theorem nb095_alphaDummy_113_ne_119 (D R S_cls E : Class) :
    (nb095AlphaDummy113 D R S_cls E) ≠ (nb095AlphaDummy119 D R S_cls E) := by
  unfold nb095AlphaDummy119
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0102 D R S_cls E) 0)

theorem nb095_alphaDummy_116_ne_120 (f : Var) :
    (nb095AlphaDummy116 f) ≠ (nb095AlphaDummy120 f) := by
  unfold nb095AlphaDummy120
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0103 f) 0)

theorem nb095_alphaDummy_113_ne_117 (D R S_cls E : Class) :
    (nb095AlphaDummy113 D R S_cls E) ≠ (nb095AlphaDummy117 D R S_cls E) := by
  unfold nb095AlphaDummy117
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0100 D R S_cls E) 0)

theorem nb095_alphaDummy_116_ne_118 (f : Var) :
    (nb095AlphaDummy116 f) ≠ (nb095AlphaDummy118 f) := by
  unfold nb095AlphaDummy118
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0101 f) 0)

theorem nb095_alphaDummy_112_ne_123 (D R S_cls E : Class) :
    (nb095AlphaDummy112 D R S_cls E) ≠ (nb095AlphaDummy123 D R S_cls E) := by
  unfold nb095AlphaDummy123
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0106 D R S_cls E) 0)

theorem nb095_alphaDummy_115_ne_124 (f : Var) :
    (nb095AlphaDummy115 f) ≠ (nb095AlphaDummy124 f) := by
  unfold nb095AlphaDummy124
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0107 f) 0)

theorem nb095_alphaDummy_112_ne_121 (D R S_cls E : Class) :
    (nb095AlphaDummy112 D R S_cls E) ≠ (nb095AlphaDummy121 D R S_cls E) := by
  unfold nb095AlphaDummy121
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0104 D R S_cls E) 0)

theorem nb095_alphaDummy_115_ne_122 (f : Var) :
    (nb095AlphaDummy115 f) ≠ (nb095AlphaDummy122 f) := by
  unfold nb095AlphaDummy122
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0105 f) 0)

theorem nb095_alphaDummy_113_ne_125 (D R S_cls E : Class) :
    (nb095AlphaDummy113 D R S_cls E) ≠ (nb095AlphaDummy125 D R S_cls E) := by
  unfold nb095AlphaDummy125
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0110 D R S_cls E) 0)

theorem nb095_alphaDummy_116_ne_126 (f : Var) :
    (nb095AlphaDummy116 f) ≠ (nb095AlphaDummy126 f) := by
  unfold nb095AlphaDummy126
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0111 f) 0)

theorem nb095_alphaDummy_113_ne_121 (D R S_cls E : Class) :
    (nb095AlphaDummy113 D R S_cls E) ≠ (nb095AlphaDummy121 D R S_cls E) := by
  unfold nb095AlphaDummy121
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0108 D R S_cls E) 0)

theorem nb095_alphaDummy_116_ne_122 (f : Var) :
    (nb095AlphaDummy116 f) ≠ (nb095AlphaDummy122 f) := by
  unfold nb095AlphaDummy122
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0109 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb095_split_alpha_0004`. -/
@[expose]
noncomputable def nb095SplitAlpha0004 (x : Var) (u : Var) (D : Class) (R : Class)
    (S_cls : Class) (f : Var) (E : Class) :
    TAlphaWff
      [((nb095AlphaDummy103 D R S_cls E), (nb095AlphaDummy104 f)),
        ((nb095AlphaDummy101 D R S_cls E), (nb095AlphaDummy102 f)),
        ((nb095AlphaDummy092 D R S_cls E), (nb095AlphaDummy094 f)),
        ((nb095AlphaDummy091 D R S_cls E), (nb095AlphaDummy093 f)),
        ((nb095AlphaDummy095 D R S_cls E), (nb095AlphaDummy096 f)),
        ((nb095AlphaDummy013 D R S_cls E), (nb095AlphaDummy016 f)),
        ((nb095AlphaDummy012 D R S_cls E), (nb095AlphaDummy015 f)),
        ((nb095AlphaDummy011 D R S_cls E), (nb095AlphaDummy014 f)),
        ((nb095AlphaDummy017 D R S_cls E), (nb095AlphaDummy018 f)),
        ((nb095AlphaDummy009 D R S_cls E), (nb095AlphaDummy010 f)),
        ((nb095AlphaDummy007 D R S_cls E), (nb095AlphaDummy008 f)),
        ((nb095AlphaDummy001 D R S_cls E), u),
        ((nb095AlphaDummy002 D R S_cls E), x),
        ((nb095AlphaDummy000 D R S_cls E), f)]
      (Wff.imp (Wff.classMem (Class.cv (nb095AlphaDummy103 D R S_cls E))
          (Class.cab (nb095AlphaDummy097 D R S_cls E)
            (synWrex (nb095AlphaDummy098 D R S_cls E)
              (Class.cv (nb095AlphaDummy091 D R S_cls E))
              (Wff.classEq (Class.cv (nb095AlphaDummy097 D R S_cls E))
                (synCphi (Class.cv (nb095AlphaDummy098 D R S_cls E))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb095AlphaDummy103 D R S_cls E))
            (Class.cab (nb095AlphaDummy097 D R S_cls E)
              (synWrex (nb095AlphaDummy098 D R S_cls E)
                (Class.cv (nb095AlphaDummy091 D R S_cls E))
                (Wff.classEq (Class.cv (nb095AlphaDummy097 D R S_cls E))
                  (synCphi (Class.cv (nb095AlphaDummy098 D R S_cls E)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb095AlphaDummy104 f))
          (Class.cab (nb095AlphaDummy099 f)
            (synWrex (nb095AlphaDummy100 f) (Class.cv (nb095AlphaDummy093 f))
              (Wff.classEq (Class.cv (nb095AlphaDummy099 f))
                (synCphi (Class.cv (nb095AlphaDummy100 f))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb095AlphaDummy104 f))
            (Class.cab (nb095AlphaDummy099 f)
              (synWrex (nb095AlphaDummy100 f) (Class.cv (nb095AlphaDummy093 f))
                (Wff.classEq (Class.cv (nb095AlphaDummy099 f))
                  (synCphi (Class.cv (nb095AlphaDummy100 f))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_091_ne_098 D R S_cls E) (nb095_alphaDummy_093_ne_100 f) <|
      TAlphaVar.there (nb095_alphaDummy_091_ne_097 D R S_cls E) (nb095_alphaDummy_093_ne_099 f) <|
      TAlphaVar.there (nb095_alphaDummy_091_ne_103 D R S_cls E) (nb095_alphaDummy_093_ne_104 f) <|
      TAlphaVar.there (nb095_alphaDummy_091_ne_101 D R S_cls E) (nb095_alphaDummy_093_ne_102 f) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (nb095AlphaDummy000 D R S_cls E))).fv) (by decide))
        (freshVar_injective (((Class.cv f)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb095AlphaDummy091 D R S_cls E))).fv ∪ ((Class.cv
            (nb095AlphaDummy092 D R S_cls E))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb095AlphaDummy093 f))).fv ∪ ((Class.cv (nb095AlphaDummy094
            f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_098_ne_105 D R S_cls E) (nb095_alphaDummy_100_ne_107 f) <|
      TAlphaVar.there (nb095_alphaDummy_098_ne_106 D R S_cls E) (nb095_alphaDummy_100_ne_108 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb095AlphaDummy098 D R S_cls E))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb095AlphaDummy100 f))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb095_alphaDummy_105_ne_112 D R S_cls E)
                (nb095_alphaDummy_107_ne_115 f) <| TAlphaVar.there
                (nb095_alphaDummy_105_ne_111 D R S_cls E) (nb095_alphaDummy_107_ne_114 f) <|
              TAlphaVar.there (nb095_alphaDummy_105_ne_109 D R S_cls E)
                (nb095_alphaDummy_107_ne_110 f) <| TAlphaVar.here _ _ _) <| TAlphaWff.ex <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb095_alphaDummy_112_ne_119 D R S_cls E)
                        (nb095_alphaDummy_115_ne_120 f) <| TAlphaVar.there
                        (nb095_alphaDummy_112_ne_117 D R S_cls E) (nb095_alphaDummy_115_ne_118 f) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb095AlphaDummy105 D R S_cls E))).fv ∪
                            ((synC1c)).fv) (by decide))
                        (freshVar_injective (((Class.cv (nb095AlphaDummy107 f))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb095_alphaDummy_113_ne_119 D R S_cls E)
                    (nb095_alphaDummy_116_ne_120 f) <| TAlphaVar.there
                    (nb095_alphaDummy_113_ne_117 D R S_cls E) (nb095_alphaDummy_116_ne_118 f) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb095AlphaDummy105 D R S_cls E))).fv ∪
                    ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (nb095AlphaDummy107 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb095AlphaDummy105 D R S_cls E))).fv ∪
                    ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (nb095AlphaDummy107 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb095_alphaDummy_112_ne_123 D R S_cls E)
                (nb095_alphaDummy_115_ne_124 f) <| TAlphaVar.there
                (nb095_alphaDummy_112_ne_121 D R S_cls E) (nb095_alphaDummy_115_ne_122 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb095AlphaDummy105 D R S_cls E))).fv ∪
                    ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (nb095AlphaDummy107 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb095_alphaDummy_113_ne_125 D R S_cls E)
            (nb095_alphaDummy_116_ne_126 f) <| TAlphaVar.there
            (nb095_alphaDummy_113_ne_121 D R S_cls E) (nb095_alphaDummy_116_ne_122 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <| TAlphaVar.there (nb095_alphaDummy_105_ne_109 D R S_cls E)
            (nb095_alphaDummy_107_ne_110 f) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_105_ne_109 D R S_cls E) (nb095_alphaDummy_107_ne_110 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_105_ne_109 D R S_cls E) (nb095_alphaDummy_107_ne_110 f) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])

theorem nb095_alphaDummy_098_ne_131 (D R S_cls E : Class) :
    (nb095AlphaDummy098 D R S_cls E) ≠ (nb095AlphaDummy131 D R S_cls E) := by
  unfold nb095AlphaDummy131
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0120 D R S_cls E) 0)

theorem nb095_alphaDummy_100_ne_132 (f : Var) :
    (nb095AlphaDummy100 f) ≠ (nb095AlphaDummy132 f) := by
  unfold nb095AlphaDummy132
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0121 f) 0)

theorem nb095_alphaDummy_098_ne_129 (D R S_cls E : Class) :
    (nb095AlphaDummy098 D R S_cls E) ≠ (nb095AlphaDummy129 D R S_cls E) := by
  unfold nb095AlphaDummy129
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0118 D R S_cls E) 0)

theorem nb095_alphaDummy_100_ne_130 (f : Var) :
    (nb095AlphaDummy100 f) ≠ (nb095AlphaDummy130 f) := by
  unfold nb095AlphaDummy130
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0119 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb095_split_alpha_0005`. -/
@[expose]
noncomputable def nb095SplitAlpha0005 (x : Var) (u : Var) (D : Class) (R : Class)
    (S_cls : Class) (f : Var) (E : Class) :
    TAlphaWff
      [((nb095AlphaDummy131 D R S_cls E), (nb095AlphaDummy132 f)),
        ((nb095AlphaDummy129 D R S_cls E), (nb095AlphaDummy130 f)),
        ((nb095AlphaDummy098 D R S_cls E), (nb095AlphaDummy100 f)),
        ((nb095AlphaDummy097 D R S_cls E), (nb095AlphaDummy099 f)),
        ((nb095AlphaDummy127 D R S_cls E), (nb095AlphaDummy128 f)),
        ((nb095AlphaDummy101 D R S_cls E), (nb095AlphaDummy102 f)),
        ((nb095AlphaDummy092 D R S_cls E), (nb095AlphaDummy094 f)),
        ((nb095AlphaDummy091 D R S_cls E), (nb095AlphaDummy093 f)),
        ((nb095AlphaDummy095 D R S_cls E), (nb095AlphaDummy096 f)),
        ((nb095AlphaDummy013 D R S_cls E), (nb095AlphaDummy016 f)),
        ((nb095AlphaDummy012 D R S_cls E), (nb095AlphaDummy015 f)),
        ((nb095AlphaDummy011 D R S_cls E), (nb095AlphaDummy014 f)),
        ((nb095AlphaDummy017 D R S_cls E), (nb095AlphaDummy018 f)),
        ((nb095AlphaDummy009 D R S_cls E), (nb095AlphaDummy010 f)),
        ((nb095AlphaDummy007 D R S_cls E), (nb095AlphaDummy008 f)),
        ((nb095AlphaDummy001 D R S_cls E), u),
        ((nb095AlphaDummy002 D R S_cls E), x),
        ((nb095AlphaDummy000 D R S_cls E), f)]
      (Wff.imp (Wff.classMem (Class.cv (nb095AlphaDummy131 D R S_cls E))
          (synCphi (Class.cv (nb095AlphaDummy098 D R S_cls E)))) (Wff.neg
          (Wff.classMem (Class.cv (nb095AlphaDummy131 D R S_cls E))
            (synCphi (Class.cv (nb095AlphaDummy098 D R S_cls E))))))
      (Wff.imp (Wff.classMem (Class.cv (nb095AlphaDummy132 f))
          (synCphi (Class.cv (nb095AlphaDummy100 f)))) (Wff.neg
          (Wff.classMem (Class.cv (nb095AlphaDummy132 f))
            (synCphi (Class.cv (nb095AlphaDummy100 f)))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_098_ne_105 D R S_cls E) (nb095_alphaDummy_100_ne_107 f) <|
      TAlphaVar.there (nb095_alphaDummy_098_ne_106 D R S_cls E) (nb095_alphaDummy_100_ne_108 f) <|
      TAlphaVar.there (nb095_alphaDummy_098_ne_131 D R S_cls E) (nb095_alphaDummy_100_ne_132 f) <|
      TAlphaVar.there (nb095_alphaDummy_098_ne_129 D R S_cls E) (nb095_alphaDummy_100_ne_130 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb095AlphaDummy098 D R S_cls E))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb095AlphaDummy100 f))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb095_alphaDummy_105_ne_112 D R S_cls E)
                (nb095_alphaDummy_107_ne_115 f) <| TAlphaVar.there
                (nb095_alphaDummy_105_ne_111 D R S_cls E) (nb095_alphaDummy_107_ne_114 f) <|
              TAlphaVar.there (nb095_alphaDummy_105_ne_109 D R S_cls E)
                (nb095_alphaDummy_107_ne_110 f) <| TAlphaVar.here _ _ _) <| TAlphaWff.ex <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb095_alphaDummy_112_ne_119 D R S_cls E)
                        (nb095_alphaDummy_115_ne_120 f) <| TAlphaVar.there
                        (nb095_alphaDummy_112_ne_117 D R S_cls E) (nb095_alphaDummy_115_ne_118 f) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb095AlphaDummy105 D R S_cls E))).fv ∪
                            ((synC1c)).fv) (by decide))
                        (freshVar_injective (((Class.cv (nb095AlphaDummy107 f))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb095_alphaDummy_113_ne_119 D R S_cls E)
                    (nb095_alphaDummy_116_ne_120 f) <| TAlphaVar.there
                    (nb095_alphaDummy_113_ne_117 D R S_cls E) (nb095_alphaDummy_116_ne_118 f) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb095AlphaDummy105 D R S_cls E))).fv ∪
                    ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (nb095AlphaDummy107 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb095AlphaDummy105 D R S_cls E))).fv ∪
                    ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (nb095AlphaDummy107 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb095_alphaDummy_112_ne_123 D R S_cls E)
                (nb095_alphaDummy_115_ne_124 f) <| TAlphaVar.there
                (nb095_alphaDummy_112_ne_121 D R S_cls E) (nb095_alphaDummy_115_ne_122 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb095AlphaDummy105 D R S_cls E))).fv ∪
                    ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (nb095AlphaDummy107 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb095_alphaDummy_113_ne_125 D R S_cls E)
            (nb095_alphaDummy_116_ne_126 f) <| TAlphaVar.there
            (nb095_alphaDummy_113_ne_121 D R S_cls E) (nb095_alphaDummy_116_ne_122 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <| TAlphaVar.there (nb095_alphaDummy_105_ne_109 D R S_cls E)
            (nb095_alphaDummy_107_ne_110 f) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_105_ne_109 D R S_cls E) (nb095_alphaDummy_107_ne_110 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_105_ne_109 D R S_cls E) (nb095_alphaDummy_107_ne_110 f) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
