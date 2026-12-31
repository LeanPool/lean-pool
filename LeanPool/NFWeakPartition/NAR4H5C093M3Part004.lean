/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NAR4H5C093M3Part003

/-! NF weak partition development: NAR4H5C093M3Part004. -/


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

theorem nb093_alphaDummy_059_ne_101 (A : Class) :
    (nb093AlphaDummy059 A) ≠ (nb093AlphaDummy101 A) := by
  unfold nb093AlphaDummy101
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0094 A) 1)

theorem nb093_alphaDummy_061_ne_103 (r : Var) :
    (nb093AlphaDummy061 r) ≠ (nb093AlphaDummy103 r) := by
  unfold nb093AlphaDummy103
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0096 r) 1)

theorem nb093_alphaDummy_059_ne_100 (A : Class) :
    (nb093AlphaDummy059 A) ≠ (nb093AlphaDummy100 A) := by
  unfold nb093AlphaDummy100
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0094 A) 0)

theorem nb093_alphaDummy_061_ne_102 (r : Var) :
    (nb093AlphaDummy061 r) ≠ (nb093AlphaDummy102 r) := by
  unfold nb093AlphaDummy102
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0096 r) 0)

theorem nb093_alphaDummy_059_ne_106 (A : Class) :
    (nb093AlphaDummy059 A) ≠ (nb093AlphaDummy106 A) := by
  unfold nb093AlphaDummy106
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0098 A) 0)

theorem nb093_alphaDummy_061_ne_107 (r : Var) :
    (nb093AlphaDummy061 r) ≠ (nb093AlphaDummy107 r) := by
  unfold nb093AlphaDummy107
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0099 r) 0)

theorem nb093_alphaDummy_059_ne_104 (A : Class) :
    (nb093AlphaDummy059 A) ≠ (nb093AlphaDummy104 A) := by
  unfold nb093AlphaDummy104
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0095 A) 0)

theorem nb093_alphaDummy_061_ne_105 (r : Var) :
    (nb093AlphaDummy061 r) ≠ (nb093AlphaDummy105 r) := by
  unfold nb093AlphaDummy105
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0097 r) 0)

theorem nb093_alphaDummy_101_ne_108 (A : Class) :
    (nb093AlphaDummy101 A) ≠ (nb093AlphaDummy108 A) := by
  unfold nb093AlphaDummy108
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0100 A) 0)

theorem nb093_alphaDummy_103_ne_110 (r : Var) :
    (nb093AlphaDummy103 r) ≠ (nb093AlphaDummy110 r) := by
  unfold nb093AlphaDummy110
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0101 r) 0)

theorem nb093_alphaDummy_101_ne_109 (A : Class) :
    (nb093AlphaDummy101 A) ≠ (nb093AlphaDummy109 A) := by
  unfold nb093AlphaDummy109
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0100 A) 1)

theorem nb093_alphaDummy_103_ne_111 (r : Var) :
    (nb093AlphaDummy103 r) ≠ (nb093AlphaDummy111 r) := by
  unfold nb093AlphaDummy111
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0101 r) 1)

theorem nb093_alphaDummy_108_ne_115 (A : Class) :
    (nb093AlphaDummy108 A) ≠ (nb093AlphaDummy115 A) := by
  unfold nb093AlphaDummy115
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0104 A) 1)

theorem nb093_alphaDummy_110_ne_118 (r : Var) :
    (nb093AlphaDummy110 r) ≠ (nb093AlphaDummy118 r) := by
  unfold nb093AlphaDummy118
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0105 r) 1)

theorem nb093_alphaDummy_108_ne_114 (A : Class) :
    (nb093AlphaDummy108 A) ≠ (nb093AlphaDummy114 A) := by
  unfold nb093AlphaDummy114
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0104 A) 0)

theorem nb093_alphaDummy_110_ne_117 (r : Var) :
    (nb093AlphaDummy110 r) ≠ (nb093AlphaDummy117 r) := by
  unfold nb093AlphaDummy117
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0105 r) 0)

theorem nb093_alphaDummy_108_ne_112 (A : Class) :
    (nb093AlphaDummy108 A) ≠ (nb093AlphaDummy112 A) := by
  unfold nb093AlphaDummy112
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0102 A) 0)

theorem nb093_alphaDummy_110_ne_113 (r : Var) :
    (nb093AlphaDummy110 r) ≠ (nb093AlphaDummy113 r) := by
  unfold nb093AlphaDummy113
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0103 r) 0)

theorem nb093_alphaDummy_115_ne_122 (A : Class) :
    (nb093AlphaDummy115 A) ≠ (nb093AlphaDummy122 A) := by
  unfold nb093AlphaDummy122
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0108 A) 0)

theorem nb093_alphaDummy_118_ne_123 (r : Var) :
    (nb093AlphaDummy118 r) ≠ (nb093AlphaDummy123 r) := by
  unfold nb093AlphaDummy123
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0109 r) 0)

theorem nb093_alphaDummy_115_ne_120 (A : Class) :
    (nb093AlphaDummy115 A) ≠ (nb093AlphaDummy120 A) := by
  unfold nb093AlphaDummy120
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0106 A) 0)

theorem nb093_alphaDummy_118_ne_121 (r : Var) :
    (nb093AlphaDummy118 r) ≠ (nb093AlphaDummy121 r) := by
  unfold nb093AlphaDummy121
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0107 r) 0)

theorem nb093_alphaDummy_116_ne_122 (A : Class) :
    (nb093AlphaDummy116 A) ≠ (nb093AlphaDummy122 A) := by
  unfold nb093AlphaDummy122
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0112 A) 0)

theorem nb093_alphaDummy_119_ne_123 (r : Var) :
    (nb093AlphaDummy119 r) ≠ (nb093AlphaDummy123 r) := by
  unfold nb093AlphaDummy123
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0113 r) 0)

theorem nb093_alphaDummy_116_ne_120 (A : Class) :
    (nb093AlphaDummy116 A) ≠ (nb093AlphaDummy120 A) := by
  unfold nb093AlphaDummy120
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0110 A) 0)

theorem nb093_alphaDummy_119_ne_121 (r : Var) :
    (nb093AlphaDummy119 r) ≠ (nb093AlphaDummy121 r) := by
  unfold nb093AlphaDummy121
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0111 r) 0)

theorem nb093_alphaDummy_115_ne_126 (A : Class) :
    (nb093AlphaDummy115 A) ≠ (nb093AlphaDummy126 A) := by
  unfold nb093AlphaDummy126
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0116 A) 0)

theorem nb093_alphaDummy_118_ne_127 (r : Var) :
    (nb093AlphaDummy118 r) ≠ (nb093AlphaDummy127 r) := by
  unfold nb093AlphaDummy127
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0117 r) 0)

theorem nb093_alphaDummy_115_ne_124 (A : Class) :
    (nb093AlphaDummy115 A) ≠ (nb093AlphaDummy124 A) := by
  unfold nb093AlphaDummy124
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0114 A) 0)

theorem nb093_alphaDummy_118_ne_125 (r : Var) :
    (nb093AlphaDummy118 r) ≠ (nb093AlphaDummy125 r) := by
  unfold nb093AlphaDummy125
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0115 r) 0)

theorem nb093_alphaDummy_116_ne_128 (A : Class) :
    (nb093AlphaDummy116 A) ≠ (nb093AlphaDummy128 A) := by
  unfold nb093AlphaDummy128
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0120 A) 0)

theorem nb093_alphaDummy_119_ne_129 (r : Var) :
    (nb093AlphaDummy119 r) ≠ (nb093AlphaDummy129 r) := by
  unfold nb093AlphaDummy129
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0121 r) 0)

theorem nb093_alphaDummy_116_ne_124 (A : Class) :
    (nb093AlphaDummy116 A) ≠ (nb093AlphaDummy124 A) := by
  unfold nb093AlphaDummy124
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0118 A) 0)

theorem nb093_alphaDummy_119_ne_125 (r : Var) :
    (nb093AlphaDummy119 r) ≠ (nb093AlphaDummy125 r) := by
  unfold nb093AlphaDummy125
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0119 r) 0)

/-- Checked nominal proof certificate identified upstream as `nb093_split_alpha_0004`. -/
@[expose]
noncomputable def nb093SplitAlpha0004 (A : Class) (r : Var) (d : Var) :
    TAlphaWff
      [((nb093AlphaDummy106 A), (nb093AlphaDummy107 r)),
        ((nb093AlphaDummy104 A), (nb093AlphaDummy105 r)),
        ((nb093AlphaDummy059 A), (nb093AlphaDummy061 r)),
        ((nb093AlphaDummy058 A), (nb093AlphaDummy060 r)),
        ((nb093AlphaDummy062 A), (nb093AlphaDummy063 r)),
        ((nb093AlphaDummy056 A), (nb093AlphaDummy057 r)),
        ((nb093AlphaDummy054 A), (nb093AlphaDummy055 r)),
        ((nb093AlphaDummy052 A), (nb093AlphaDummy053 r)),
        ((nb093AlphaDummy045 A), (nb093AlphaDummy047 r d)),
        ((nb093AlphaDummy044 A), (nb093AlphaDummy046 r d)),
        ((nb093AlphaDummy050 A), (nb093AlphaDummy051 r d)),
        ((nb093AlphaDummy048 A), (nb093AlphaDummy049 r d)),
        ((nb093AlphaDummy000 A), d), ((nb093AlphaDummy001 A), r),
        ((nb093AlphaDummy006 A), (nb093AlphaDummy007 r d)),
        ((nb093AlphaDummy004 A), (nb093AlphaDummy005 A r d)),
        ((nb093AlphaDummy002 A), (nb093AlphaDummy003 A r d))]
      (Wff.imp (Wff.classMem (Class.cv (nb093AlphaDummy106 A))
          (Class.cab (nb093AlphaDummy100 A)
            (synWrex (nb093AlphaDummy101 A) (Class.cv (nb093AlphaDummy059 A))
              (Wff.classEq (Class.cv (nb093AlphaDummy100 A))
                (synCphi (Class.cv (nb093AlphaDummy101 A))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb093AlphaDummy106 A))
            (Class.cab (nb093AlphaDummy100 A)
              (synWrex (nb093AlphaDummy101 A) (Class.cv (nb093AlphaDummy059 A))
                (Wff.classEq (Class.cv (nb093AlphaDummy100 A))
                  (synCphi (Class.cv (nb093AlphaDummy101 A)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb093AlphaDummy107 r))
          (Class.cab (nb093AlphaDummy102 r)
            (synWrex (nb093AlphaDummy103 r) (Class.cv (nb093AlphaDummy061 r))
              (Wff.classEq (Class.cv (nb093AlphaDummy102 r))
                (synCphi (Class.cv (nb093AlphaDummy103 r))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb093AlphaDummy107 r))
            (Class.cab (nb093AlphaDummy102 r)
              (synWrex (nb093AlphaDummy103 r) (Class.cv (nb093AlphaDummy061 r))
                (Wff.classEq (Class.cv (nb093AlphaDummy102 r))
                  (synCphi (Class.cv (nb093AlphaDummy103 r))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb093_alphaDummy_059_ne_101 A) (nb093_alphaDummy_061_ne_103 r) <|
      TAlphaVar.there (nb093_alphaDummy_059_ne_100 A) (nb093_alphaDummy_061_ne_102 r) <|
      TAlphaVar.there (nb093_alphaDummy_059_ne_106 A) (nb093_alphaDummy_061_ne_107 r) <|
      TAlphaVar.there (nb093_alphaDummy_059_ne_104 A) (nb093_alphaDummy_061_ne_105 r) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb093AlphaDummy059 A))).fv ∪ ((Class.cv (nb093AlphaDummy058
            A))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb093AlphaDummy061 r))).fv ∪ ((Class.cv (nb093AlphaDummy060
            r))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb093_alphaDummy_101_ne_108 A) (nb093_alphaDummy_103_ne_110 r) <|
      TAlphaVar.there (nb093_alphaDummy_101_ne_109 A) (nb093_alphaDummy_103_ne_111 r) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb093AlphaDummy101 A))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb093AlphaDummy103 r))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb093_alphaDummy_108_ne_115 A) (nb093_alphaDummy_110_ne_118 r) <|
              TAlphaVar.there (nb093_alphaDummy_108_ne_114 A) (nb093_alphaDummy_110_ne_117 r) <|
              TAlphaVar.there (nb093_alphaDummy_108_ne_112 A) (nb093_alphaDummy_110_ne_113 r) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb093_alphaDummy_115_ne_122 A)
                        (nb093_alphaDummy_118_ne_123 r) <| TAlphaVar.there
                        (nb093_alphaDummy_115_ne_120 A) (nb093_alphaDummy_118_ne_121 r) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb093AlphaDummy108 A))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb093AlphaDummy110 r))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb093_alphaDummy_116_ne_122 A) (nb093_alphaDummy_119_ne_123 r) <|
                  TAlphaVar.there (nb093_alphaDummy_116_ne_120 A) (nb093_alphaDummy_119_ne_121 r) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb093AlphaDummy108 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb093AlphaDummy110 r))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb093AlphaDummy108 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb093AlphaDummy110 r))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb093_alphaDummy_115_ne_126 A) (nb093_alphaDummy_118_ne_127 r) <|
              TAlphaVar.there (nb093_alphaDummy_115_ne_124 A) (nb093_alphaDummy_118_ne_125 r) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb093AlphaDummy108 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb093AlphaDummy110 r))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb093_alphaDummy_116_ne_128 A) (nb093_alphaDummy_119_ne_129 r) <|
          TAlphaVar.there (nb093_alphaDummy_116_ne_124 A) (nb093_alphaDummy_119_ne_125 r) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb093_alphaDummy_108_ne_112 A) (nb093_alphaDummy_110_ne_113 r) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb093_alphaDummy_108_ne_112 A) (nb093_alphaDummy_110_ne_113 r) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb093_alphaDummy_108_ne_112 A) (nb093_alphaDummy_110_ne_113 r) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])

theorem nb093_alphaDummy_101_ne_134 (A : Class) :
    (nb093AlphaDummy101 A) ≠ (nb093AlphaDummy134 A) := by
  unfold nb093AlphaDummy134
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0130 A) 0)

theorem nb093_alphaDummy_103_ne_135 (r : Var) :
    (nb093AlphaDummy103 r) ≠ (nb093AlphaDummy135 r) := by
  unfold nb093AlphaDummy135
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0131 r) 0)

theorem nb093_alphaDummy_101_ne_132 (A : Class) :
    (nb093AlphaDummy101 A) ≠ (nb093AlphaDummy132 A) := by
  unfold nb093AlphaDummy132
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0128 A) 0)

theorem nb093_alphaDummy_103_ne_133 (r : Var) :
    (nb093AlphaDummy103 r) ≠ (nb093AlphaDummy133 r) := by
  unfold nb093AlphaDummy133
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0129 r) 0)

/-- Checked nominal proof certificate identified upstream as `nb093_split_alpha_0005`. -/
@[expose]
noncomputable def nb093SplitAlpha0005 (A : Class) (r : Var) (d : Var) :
    TAlphaWff
      [((nb093AlphaDummy134 A), (nb093AlphaDummy135 r)),
        ((nb093AlphaDummy132 A), (nb093AlphaDummy133 r)),
        ((nb093AlphaDummy101 A), (nb093AlphaDummy103 r)),
        ((nb093AlphaDummy100 A), (nb093AlphaDummy102 r)),
        ((nb093AlphaDummy130 A), (nb093AlphaDummy131 r)),
        ((nb093AlphaDummy104 A), (nb093AlphaDummy105 r)),
        ((nb093AlphaDummy059 A), (nb093AlphaDummy061 r)),
        ((nb093AlphaDummy058 A), (nb093AlphaDummy060 r)),
        ((nb093AlphaDummy062 A), (nb093AlphaDummy063 r)),
        ((nb093AlphaDummy056 A), (nb093AlphaDummy057 r)),
        ((nb093AlphaDummy054 A), (nb093AlphaDummy055 r)),
        ((nb093AlphaDummy052 A), (nb093AlphaDummy053 r)),
        ((nb093AlphaDummy045 A), (nb093AlphaDummy047 r d)),
        ((nb093AlphaDummy044 A), (nb093AlphaDummy046 r d)),
        ((nb093AlphaDummy050 A), (nb093AlphaDummy051 r d)),
        ((nb093AlphaDummy048 A), (nb093AlphaDummy049 r d)),
        ((nb093AlphaDummy000 A), d), ((nb093AlphaDummy001 A), r),
        ((nb093AlphaDummy006 A), (nb093AlphaDummy007 r d)),
        ((nb093AlphaDummy004 A), (nb093AlphaDummy005 A r d)),
        ((nb093AlphaDummy002 A), (nb093AlphaDummy003 A r d))]
      (Wff.imp (Wff.classMem (Class.cv (nb093AlphaDummy134 A))
          (synCphi (Class.cv (nb093AlphaDummy101 A)))) (Wff.neg
          (Wff.classMem (Class.cv (nb093AlphaDummy134 A))
            (synCphi (Class.cv (nb093AlphaDummy101 A))))))
      (Wff.imp (Wff.classMem (Class.cv (nb093AlphaDummy135 r))
          (synCphi (Class.cv (nb093AlphaDummy103 r)))) (Wff.neg
          (Wff.classMem (Class.cv (nb093AlphaDummy135 r))
            (synCphi (Class.cv (nb093AlphaDummy103 r)))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb093_alphaDummy_101_ne_108 A) (nb093_alphaDummy_103_ne_110 r) <|
      TAlphaVar.there (nb093_alphaDummy_101_ne_109 A) (nb093_alphaDummy_103_ne_111 r) <|
      TAlphaVar.there (nb093_alphaDummy_101_ne_134 A) (nb093_alphaDummy_103_ne_135 r) <|
      TAlphaVar.there (nb093_alphaDummy_101_ne_132 A) (nb093_alphaDummy_103_ne_133 r) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb093AlphaDummy101 A))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb093AlphaDummy103 r))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb093_alphaDummy_108_ne_115 A) (nb093_alphaDummy_110_ne_118 r) <|
              TAlphaVar.there (nb093_alphaDummy_108_ne_114 A) (nb093_alphaDummy_110_ne_117 r) <|
              TAlphaVar.there (nb093_alphaDummy_108_ne_112 A) (nb093_alphaDummy_110_ne_113 r) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb093_alphaDummy_115_ne_122 A)
                        (nb093_alphaDummy_118_ne_123 r) <| TAlphaVar.there
                        (nb093_alphaDummy_115_ne_120 A) (nb093_alphaDummy_118_ne_121 r) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb093AlphaDummy108 A))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb093AlphaDummy110 r))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb093_alphaDummy_116_ne_122 A) (nb093_alphaDummy_119_ne_123 r) <|
                  TAlphaVar.there (nb093_alphaDummy_116_ne_120 A) (nb093_alphaDummy_119_ne_121 r) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb093AlphaDummy108 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb093AlphaDummy110 r))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb093AlphaDummy108 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb093AlphaDummy110 r))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb093_alphaDummy_115_ne_126 A) (nb093_alphaDummy_118_ne_127 r) <|
              TAlphaVar.there (nb093_alphaDummy_115_ne_124 A) (nb093_alphaDummy_118_ne_125 r) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb093AlphaDummy108 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb093AlphaDummy110 r))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb093_alphaDummy_116_ne_128 A) (nb093_alphaDummy_119_ne_129 r) <|
          TAlphaVar.there (nb093_alphaDummy_116_ne_124 A) (nb093_alphaDummy_119_ne_125 r) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb093_alphaDummy_108_ne_112 A) (nb093_alphaDummy_110_ne_113 r) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb093_alphaDummy_108_ne_112 A) (nb093_alphaDummy_110_ne_113 r) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb093_alphaDummy_108_ne_112 A) (nb093_alphaDummy_110_ne_113 r) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])

theorem nb093_alphaDummy_059_ne_062 (A : Class) :
    (nb093AlphaDummy059 A) ≠ (nb093AlphaDummy062 A) := by
  unfold nb093AlphaDummy062
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0054 A) 0)

theorem nb093_alphaDummy_061_ne_063 (r : Var) :
    (nb093AlphaDummy061 r) ≠ (nb093AlphaDummy063 r) := by
  unfold nb093AlphaDummy063
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0055 r) 0)

theorem nb093_alphaDummy_058_ne_062 (A : Class) :
    (nb093AlphaDummy058 A) ≠ (nb093AlphaDummy062 A) := by
  unfold nb093AlphaDummy062
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0052 A) 0)

theorem nb093_alphaDummy_060_ne_063 (r : Var) :
    (nb093AlphaDummy060 r) ≠ (nb093AlphaDummy063 r) := by
  unfold nb093AlphaDummy063
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0053 r) 0)

theorem nb093_alphaDummy_059_ne_065 (A : Class) :
    (nb093AlphaDummy059 A) ≠ (nb093AlphaDummy065 A) := by
  unfold nb093AlphaDummy065
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0084 A) 1)

theorem nb093_alphaDummy_061_ne_067 (r : Var) :
    (nb093AlphaDummy061 r) ≠ (nb093AlphaDummy067 r) := by
  unfold nb093AlphaDummy067
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0086 r) 1)

theorem nb093_alphaDummy_059_ne_064 (A : Class) :
    (nb093AlphaDummy059 A) ≠ (nb093AlphaDummy064 A) := by
  unfold nb093AlphaDummy064
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0084 A) 0)

theorem nb093_alphaDummy_061_ne_066 (r : Var) :
    (nb093AlphaDummy061 r) ≠ (nb093AlphaDummy066 r) := by
  unfold nb093AlphaDummy066
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0086 r) 0)

theorem nb093_alphaDummy_059_ne_094 (A : Class) :
    (nb093AlphaDummy059 A) ≠ (nb093AlphaDummy094 A) := by
  unfold nb093AlphaDummy094
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0088 A) 0)

theorem nb093_alphaDummy_061_ne_095 (r : Var) :
    (nb093AlphaDummy061 r) ≠ (nb093AlphaDummy095 r) := by
  unfold nb093AlphaDummy095
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0089 r) 0)

theorem nb093_alphaDummy_059_ne_068 (A : Class) :
    (nb093AlphaDummy059 A) ≠ (nb093AlphaDummy068 A) := by
  unfold nb093AlphaDummy068
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0085 A) 0)

theorem nb093_alphaDummy_061_ne_069 (r : Var) :
    (nb093AlphaDummy061 r) ≠ (nb093AlphaDummy069 r) := by
  unfold nb093AlphaDummy069
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0087 r) 0)

theorem nb093_alphaDummy_058_ne_101 (A : Class) :
    (nb093AlphaDummy058 A) ≠ (nb093AlphaDummy101 A) := by
  unfold nb093AlphaDummy101
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0122 A) 1)

theorem nb093_alphaDummy_060_ne_103 (r : Var) :
    (nb093AlphaDummy060 r) ≠ (nb093AlphaDummy103 r) := by
  unfold nb093AlphaDummy103
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0124 r) 1)

theorem nb093_alphaDummy_058_ne_100 (A : Class) :
    (nb093AlphaDummy058 A) ≠ (nb093AlphaDummy100 A) := by
  unfold nb093AlphaDummy100
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0122 A) 0)

theorem nb093_alphaDummy_060_ne_102 (r : Var) :
    (nb093AlphaDummy060 r) ≠ (nb093AlphaDummy102 r) := by
  unfold nb093AlphaDummy102
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0124 r) 0)

theorem nb093_alphaDummy_058_ne_130 (A : Class) :
    (nb093AlphaDummy058 A) ≠ (nb093AlphaDummy130 A) := by
  unfold nb093AlphaDummy130
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0126 A) 0)

theorem nb093_alphaDummy_060_ne_131 (r : Var) :
    (nb093AlphaDummy060 r) ≠ (nb093AlphaDummy131 r) := by
  unfold nb093AlphaDummy131
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0127 r) 0)

theorem nb093_alphaDummy_058_ne_104 (A : Class) :
    (nb093AlphaDummy058 A) ≠ (nb093AlphaDummy104 A) := by
  unfold nb093AlphaDummy104
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0123 A) 0)

theorem nb093_alphaDummy_060_ne_105 (r : Var) :
    (nb093AlphaDummy060 r) ≠ (nb093AlphaDummy105 r) := by
  unfold nb093AlphaDummy105
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0125 r) 0)

theorem nb093_alphaDummy_001_ne_059 (A : Class) :
    (nb093AlphaDummy001 A) ≠ (nb093AlphaDummy059 A) := by
  unfold nb093AlphaDummy059
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0136 A) 1)

theorem nb093_alphaDummy_r_ne_061 (r : Var) : r ≠ (nb093AlphaDummy061 r) := by
  unfold nb093AlphaDummy061
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0137 r) 1)

theorem nb093_alphaDummy_001_ne_058 (A : Class) :
    (nb093AlphaDummy001 A) ≠ (nb093AlphaDummy058 A) := by
  unfold nb093AlphaDummy058
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0136 A) 0)

theorem nb093_alphaDummy_r_ne_060 (r : Var) : r ≠ (nb093AlphaDummy060 r) := by
  unfold nb093AlphaDummy060
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0137 r) 0)

theorem nb093_alphaDummy_001_ne_062 (A : Class) :
    (nb093AlphaDummy001 A) ≠ (nb093AlphaDummy062 A) := by
  unfold nb093AlphaDummy062
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0134 A) 0)

theorem nb093_alphaDummy_r_ne_063 (r : Var) : r ≠ (nb093AlphaDummy063 r) := by
  unfold nb093AlphaDummy063
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0135 r) 0)

theorem nb093_alphaDummy_001_ne_056 (A : Class) :
    (nb093AlphaDummy001 A) ≠ (nb093AlphaDummy056 A) := by
  unfold nb093AlphaDummy056
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0132 A) 0)

theorem nb093_alphaDummy_r_ne_057 (r : Var) : r ≠ (nb093AlphaDummy057 r) := by
  unfold nb093AlphaDummy057
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0133 r) 0)

theorem nb093_alphaDummy_001_ne_054 (A : Class) :
    (nb093AlphaDummy001 A) ≠ (nb093AlphaDummy054 A) := by
  unfold nb093AlphaDummy054
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0050 A) 0)

theorem nb093_alphaDummy_r_ne_055 (r : Var) : r ≠ (nb093AlphaDummy055 r) := by
  unfold nb093AlphaDummy055
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0051 r) 0)

theorem nb093_alphaDummy_001_ne_052 (A : Class) :
    (nb093AlphaDummy001 A) ≠ (nb093AlphaDummy052 A) := by
  unfold nb093AlphaDummy052
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0048 A) 0)

theorem nb093_alphaDummy_r_ne_053 (r : Var) : r ≠ (nb093AlphaDummy053 r) := by
  unfold nb093AlphaDummy053
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0049 r) 0)

theorem nb093_alphaDummy_001_ne_045 (A : Class) :
    (nb093AlphaDummy001 A) ≠ (nb093AlphaDummy045 A) := by
  unfold nb093AlphaDummy045
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0042 A) 1)

theorem nb093_alphaDummy_r_ne_047 (r d : Var) : r ≠ (nb093AlphaDummy047 r d) := by
  unfold nb093AlphaDummy047
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0044 r d) 1)

theorem nb093_alphaDummy_001_ne_044 (A : Class) :
    (nb093AlphaDummy001 A) ≠ (nb093AlphaDummy044 A) := by
  unfold nb093AlphaDummy044
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0042 A) 0)

theorem nb093_alphaDummy_r_ne_046 (r d : Var) : r ≠ (nb093AlphaDummy046 r d) := by
  unfold nb093AlphaDummy046
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0044 r d) 0)

theorem nb093_alphaDummy_001_ne_050 (A : Class) :
    (nb093AlphaDummy001 A) ≠ (nb093AlphaDummy050 A) := by
  unfold nb093AlphaDummy050
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0046 A) 0)

theorem nb093_alphaDummy_r_ne_051 (r d : Var) : r ≠ (nb093AlphaDummy051 r d) := by
  unfold nb093AlphaDummy051
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0047 r d) 0)

theorem nb093_alphaDummy_001_ne_048 (A : Class) :
    (nb093AlphaDummy001 A) ≠ (nb093AlphaDummy048 A) := by
  unfold nb093AlphaDummy048
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0043 A) 0)

theorem nb093_alphaDummy_r_ne_049 (r d : Var) : r ≠ (nb093AlphaDummy049 r d) := by
  unfold nb093AlphaDummy049
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0045 r d) 0)

/-- Checked nominal proof certificate identified upstream as `nb093_split_alpha_0006`. -/
@[expose]
noncomputable def nb093SplitAlpha0006 (A : Class) (r : Var) (d : Var)
    (dv_d_r : d ≠ r) :
    TAlphaWff
      [((nb093AlphaDummy056 A), (nb093AlphaDummy057 r)),
        ((nb093AlphaDummy054 A), (nb093AlphaDummy055 r)),
        ((nb093AlphaDummy052 A), (nb093AlphaDummy053 r)),
        ((nb093AlphaDummy045 A), (nb093AlphaDummy047 r d)),
        ((nb093AlphaDummy044 A), (nb093AlphaDummy046 r d)),
        ((nb093AlphaDummy050 A), (nb093AlphaDummy051 r d)),
        ((nb093AlphaDummy048 A), (nb093AlphaDummy049 r d)),
        ((nb093AlphaDummy000 A), d), ((nb093AlphaDummy001 A), r),
        ((nb093AlphaDummy006 A), (nb093AlphaDummy007 r d)),
        ((nb093AlphaDummy004 A), (nb093AlphaDummy005 A r d)),
        ((nb093AlphaDummy002 A), (nb093AlphaDummy003 A r d))]
      (Wff.imp (Wff.classMem (Class.cv (nb093AlphaDummy056 A))
          (synCcnv (Class.cv (nb093AlphaDummy001 A)))) (Wff.neg
          (Wff.classMem (Class.cv (nb093AlphaDummy056 A))
            (synCcnv (Class.cv (nb093AlphaDummy001 A))))))
      (Wff.imp (Wff.classMem (Class.cv (nb093AlphaDummy057 r)) (synCcnv (Class.cv r)))
        (Wff.neg
          (Wff.classMem (Class.cv (nb093AlphaDummy057 r)) (synCcnv (Class.cv r))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there (Ne.symm (nb093_alphaDummy_059_ne_062 A))
            (Ne.symm (nb093_alphaDummy_061_ne_063 r)) <| TAlphaVar.there
            (Ne.symm (nb093_alphaDummy_058_ne_062 A)) (Ne.symm (nb093_alphaDummy_060_ne_063 r)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb093SplitAlpha0002 A r d))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb093_alphaDummy_059_ne_065 A) (nb093_alphaDummy_061_ne_067 r) <|
          TAlphaVar.there (nb093_alphaDummy_059_ne_064 A) (nb093_alphaDummy_061_ne_066 r) <|
          TAlphaVar.there (nb093_alphaDummy_059_ne_094 A) (nb093_alphaDummy_061_ne_095 r) <|
          TAlphaVar.there (nb093_alphaDummy_059_ne_068 A) (nb093_alphaDummy_061_ne_069 r) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb093AlphaDummy058 A))).fv ∪ ((Class.cv
                (nb093AlphaDummy059 A))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb093AlphaDummy060 r))).fv ∪ ((Class.cv
                (nb093AlphaDummy061 r))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb093SplitAlpha0003 A r d))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb093SplitAlpha0004 A r d))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb093_alphaDummy_058_ne_101 A) (nb093_alphaDummy_060_ne_103 r) <|
          TAlphaVar.there (nb093_alphaDummy_058_ne_100 A) (nb093_alphaDummy_060_ne_102 r) <|
          TAlphaVar.there (nb093_alphaDummy_058_ne_130 A) (nb093_alphaDummy_060_ne_131 r) <|
          TAlphaVar.there (nb093_alphaDummy_058_ne_104 A) (nb093_alphaDummy_060_ne_105 r) <|
          TAlphaVar.there (freshVar_injective (((Class.cv (nb093AlphaDummy001 A))).fv) (by decide))
            (freshVar_injective (((Class.cv r)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb093AlphaDummy059 A))).fv ∪ ((Class.cv
                (nb093AlphaDummy058 A))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb093AlphaDummy061 r))).fv ∪ ((Class.cv
                (nb093AlphaDummy060 r))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb093SplitAlpha0005 A r d))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaClass.cv <|
  TAlphaVar.there (nb093_alphaDummy_001_ne_059 A) (nb093_alphaDummy_r_ne_061 r) <|
  TAlphaVar.there (nb093_alphaDummy_001_ne_058 A) (nb093_alphaDummy_r_ne_060 r) <|
  TAlphaVar.there (nb093_alphaDummy_001_ne_062 A) (nb093_alphaDummy_r_ne_063 r) <|
  TAlphaVar.there (nb093_alphaDummy_001_ne_056 A) (nb093_alphaDummy_r_ne_057 r) <|
  TAlphaVar.there (nb093_alphaDummy_001_ne_054 A) (nb093_alphaDummy_r_ne_055 r) <|
  TAlphaVar.there (nb093_alphaDummy_001_ne_052 A) (nb093_alphaDummy_r_ne_053 r) <|
  TAlphaVar.there (nb093_alphaDummy_001_ne_045 A) (nb093_alphaDummy_r_ne_047 r d) <|
  TAlphaVar.there (nb093_alphaDummy_001_ne_044 A) (nb093_alphaDummy_r_ne_046 r d) <|
  TAlphaVar.there (nb093_alphaDummy_001_ne_050 A) (nb093_alphaDummy_r_ne_051 r d) <|
  TAlphaVar.there (nb093_alphaDummy_001_ne_048 A) (nb093_alphaDummy_r_ne_049 r d) <|
  TAlphaVar.there (freshVar_injective ((A).fv) (by decide)) (Ne.symm dv_d_r) (TAlphaVar.here _ _ _)


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
