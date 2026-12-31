/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C077C001Block010

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C077C001Part031`. -/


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

theorem nb077_alphaDummy_060_ne_065 (F I : Class) :
    (nb077AlphaDummy060 F I) ≠ (nb077AlphaDummy065 F I) := by
  unfold nb077AlphaDummy065
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0050 F I) 0)

theorem nb077_alphaDummy_063_ne_066 (x : Var) :
    (nb077AlphaDummy063 x) ≠ (nb077AlphaDummy066 x) := by
  unfold nb077AlphaDummy066
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0051 x) 0)

theorem nb077_alphaDummy_059_ne_065 (F I : Class) :
    (nb077AlphaDummy059 F I) ≠ (nb077AlphaDummy065 F I) := by
  unfold nb077AlphaDummy065
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0048 F I) 0)

theorem nb077_alphaDummy_062_ne_066 (x : Var) :
    (nb077AlphaDummy062 x) ≠ (nb077AlphaDummy066 x) := by
  unfold nb077AlphaDummy066
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0049 x) 0)

theorem nb077_alphaDummy_060_ne_068 (F I : Class) :
    (nb077AlphaDummy060 F I) ≠ (nb077AlphaDummy068 F I) := by
  unfold nb077AlphaDummy068
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0080 F I) 1)

theorem nb077_alphaDummy_063_ne_070 (x : Var) :
    (nb077AlphaDummy063 x) ≠ (nb077AlphaDummy070 x) := by
  unfold nb077AlphaDummy070
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0082 x) 1)

theorem nb077_alphaDummy_060_ne_067 (F I : Class) :
    (nb077AlphaDummy060 F I) ≠ (nb077AlphaDummy067 F I) := by
  unfold nb077AlphaDummy067
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0080 F I) 0)

theorem nb077_alphaDummy_063_ne_069 (x : Var) :
    (nb077AlphaDummy063 x) ≠ (nb077AlphaDummy069 x) := by
  unfold nb077AlphaDummy069
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0082 x) 0)

theorem nb077_alphaDummy_060_ne_097 (F I : Class) :
    (nb077AlphaDummy060 F I) ≠ (nb077AlphaDummy097 F I) := by
  unfold nb077AlphaDummy097
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0084 F I) 0)

theorem nb077_alphaDummy_063_ne_098 (x : Var) :
    (nb077AlphaDummy063 x) ≠ (nb077AlphaDummy098 x) := by
  unfold nb077AlphaDummy098
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0085 x) 0)

theorem nb077_alphaDummy_060_ne_071 (F I : Class) :
    (nb077AlphaDummy060 F I) ≠ (nb077AlphaDummy071 F I) := by
  unfold nb077AlphaDummy071
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0081 F I) 0)

theorem nb077_alphaDummy_063_ne_072 (x : Var) :
    (nb077AlphaDummy063 x) ≠ (nb077AlphaDummy072 x) := by
  unfold nb077AlphaDummy072
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0083 x) 0)

theorem nb077_alphaDummy_061_ne_104 (F I : Class) :
    (nb077AlphaDummy061 F I) ≠ (nb077AlphaDummy104 F I) := by
  unfold nb077AlphaDummy104
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0118 F I) 1)

theorem nb077_alphaDummy_064_ne_106 (x : Var) :
    (nb077AlphaDummy064 x) ≠ (nb077AlphaDummy106 x) := by
  unfold nb077AlphaDummy106
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0120 x) 1)

theorem nb077_alphaDummy_061_ne_103 (F I : Class) :
    (nb077AlphaDummy061 F I) ≠ (nb077AlphaDummy103 F I) := by
  unfold nb077AlphaDummy103
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0118 F I) 0)

theorem nb077_alphaDummy_064_ne_105 (x : Var) :
    (nb077AlphaDummy064 x) ≠ (nb077AlphaDummy105 x) := by
  unfold nb077AlphaDummy105
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0120 x) 0)

theorem nb077_alphaDummy_061_ne_133 (F I : Class) :
    (nb077AlphaDummy061 F I) ≠ (nb077AlphaDummy133 F I) := by
  unfold nb077AlphaDummy133
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0122 F I) 0)

theorem nb077_alphaDummy_064_ne_134 (x : Var) :
    (nb077AlphaDummy064 x) ≠ (nb077AlphaDummy134 x) := by
  unfold nb077AlphaDummy134
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0123 x) 0)

theorem nb077_alphaDummy_061_ne_107 (F I : Class) :
    (nb077AlphaDummy061 F I) ≠ (nb077AlphaDummy107 F I) := by
  unfold nb077AlphaDummy107
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0119 F I) 0)

theorem nb077_alphaDummy_064_ne_108 (x : Var) :
    (nb077AlphaDummy064 x) ≠ (nb077AlphaDummy108 x) := by
  unfold nb077AlphaDummy108
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0121 x) 0)

theorem nb077_alphaDummy_140_ne_145 (F I : Class) :
    (nb077AlphaDummy140 F I) ≠ (nb077AlphaDummy145 F I) := by
  unfold nb077AlphaDummy145
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0130 F I) 0)

theorem nb077_alphaDummy_143_ne_146 (x : Var) :
    (nb077AlphaDummy143 x) ≠ (nb077AlphaDummy146 x) := by
  unfold nb077AlphaDummy146
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0131 x) 0)

theorem nb077_alphaDummy_139_ne_145 (F I : Class) :
    (nb077AlphaDummy139 F I) ≠ (nb077AlphaDummy145 F I) := by
  unfold nb077AlphaDummy145
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0128 F I) 0)

theorem nb077_alphaDummy_142_ne_146 (x : Var) :
    (nb077AlphaDummy142 x) ≠ (nb077AlphaDummy146 x) := by
  unfold nb077AlphaDummy146
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0129 x) 0)

theorem nb077_alphaDummy_140_ne_148 (F I : Class) :
    (nb077AlphaDummy140 F I) ≠ (nb077AlphaDummy148 F I) := by
  unfold nb077AlphaDummy148
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0160 F I) 1)

theorem nb077_alphaDummy_143_ne_150 (x : Var) :
    (nb077AlphaDummy143 x) ≠ (nb077AlphaDummy150 x) := by
  unfold nb077AlphaDummy150
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0162 x) 1)

theorem nb077_alphaDummy_140_ne_147 (F I : Class) :
    (nb077AlphaDummy140 F I) ≠ (nb077AlphaDummy147 F I) := by
  unfold nb077AlphaDummy147
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0160 F I) 0)

theorem nb077_alphaDummy_143_ne_149 (x : Var) :
    (nb077AlphaDummy143 x) ≠ (nb077AlphaDummy149 x) := by
  unfold nb077AlphaDummy149
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0162 x) 0)

theorem nb077_alphaDummy_140_ne_177 (F I : Class) :
    (nb077AlphaDummy140 F I) ≠ (nb077AlphaDummy177 F I) := by
  unfold nb077AlphaDummy177
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0164 F I) 0)

theorem nb077_alphaDummy_143_ne_178 (x : Var) :
    (nb077AlphaDummy143 x) ≠ (nb077AlphaDummy178 x) := by
  unfold nb077AlphaDummy178
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0165 x) 0)

theorem nb077_alphaDummy_140_ne_151 (F I : Class) :
    (nb077AlphaDummy140 F I) ≠ (nb077AlphaDummy151 F I) := by
  unfold nb077AlphaDummy151
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0161 F I) 0)

theorem nb077_alphaDummy_143_ne_152 (x : Var) :
    (nb077AlphaDummy143 x) ≠ (nb077AlphaDummy152 x) := by
  unfold nb077AlphaDummy152
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0163 x) 0)

theorem nb077_alphaDummy_060_ne_312 (F I : Class) :
    (nb077AlphaDummy060 F I) ≠ (nb077AlphaDummy312 F I) := by
  unfold nb077AlphaDummy312
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0336 F I) 1)

theorem nb077_alphaDummy_063_ne_314 (x : Var) :
    (nb077AlphaDummy063 x) ≠ (nb077AlphaDummy314 x) := by
  unfold nb077AlphaDummy314
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0338 x) 1)

theorem nb077_alphaDummy_060_ne_311 (F I : Class) :
    (nb077AlphaDummy060 F I) ≠ (nb077AlphaDummy311 F I) := by
  unfold nb077AlphaDummy311
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0336 F I) 0)

theorem nb077_alphaDummy_063_ne_313 (x : Var) :
    (nb077AlphaDummy063 x) ≠ (nb077AlphaDummy313 x) := by
  unfold nb077AlphaDummy313
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0338 x) 0)

theorem nb077_alphaDummy_060_ne_341 (F I : Class) :
    (nb077AlphaDummy060 F I) ≠ (nb077AlphaDummy341 F I) := by
  unfold nb077AlphaDummy341
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0340 F I) 0)

theorem nb077_alphaDummy_063_ne_342 (x : Var) :
    (nb077AlphaDummy063 x) ≠ (nb077AlphaDummy342 x) := by
  unfold nb077AlphaDummy342
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0341 x) 0)

theorem nb077_alphaDummy_060_ne_315 (F I : Class) :
    (nb077AlphaDummy060 F I) ≠ (nb077AlphaDummy315 F I) := by
  unfold nb077AlphaDummy315
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0337 F I) 0)

theorem nb077_alphaDummy_063_ne_316 (x : Var) :
    (nb077AlphaDummy063 x) ≠ (nb077AlphaDummy316 x) := by
  unfold nb077AlphaDummy316
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0339 x) 0)

/-- Checked nominal proof certificate identified upstream as `nb077_split_alpha_0017`. -/
@[expose]
noncomputable def nb077SplitAlpha0017 (x : Var) (F : Class) (I : Class) :
    TAlphaWff
      [((nb077AlphaDummy057 F I), (nb077AlphaDummy058 x F)),
        ((nb077AlphaDummy055 F I), (nb077AlphaDummy056 x F)),
        ((nb077AlphaDummy016 F I), (nb077AlphaDummy018 x F I)),
        ((nb077AlphaDummy015 F I), (nb077AlphaDummy017 x F I)),
        ((nb077AlphaDummy013 F I), (nb077AlphaDummy014 x F I)),
        ((nb077AlphaDummy011 F I), (nb077AlphaDummy012 x F I)),
        ((nb077AlphaDummy001 F I), (nb077AlphaDummy002 x F I)),
        ((nb077AlphaDummy004 F I), (nb077AlphaDummy006 x F I)),
        ((nb077AlphaDummy003 F I), (nb077AlphaDummy005 x F I))]
      (Wff.imp (Wff.classMem (Class.cv (nb077AlphaDummy057 F I))
          (synCcom (synCcnv (synC1st)) (synCcom
              (synCmpt (nb077AlphaDummy000 F I) (synCvv)
                (synCplc (Class.cv (nb077AlphaDummy000 F I)) (synC1c))) (synC1st))))
        (Wff.neg (Wff.classMem (Class.cv (nb077AlphaDummy057 F I))
            (synCcom (synCcnv (synC2nd)) (synCcom F (synC2nd))))))
      (Wff.imp (Wff.classMem (Class.cv (nb077AlphaDummy058 x F))
          (synCcom (synCcnv (synC1st))
            (synCcom (synCmpt x (synCvv) (synCplc (Class.cv x) (synC1c))) (synC1st))))
        (Wff.neg (Wff.classMem (Class.cv (nb077AlphaDummy058 x F))
            (synCcom (synCcnv (synC2nd)) (synCcom F (synC2nd)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there (Ne.symm (nb077_alphaDummy_060_ne_065 F I))
                (Ne.symm (nb077_alphaDummy_063_ne_066 x)) <| TAlphaVar.there
                (Ne.symm (nb077_alphaDummy_059_ne_065 F I))
                (Ne.symm (nb077_alphaDummy_062_ne_066 x)) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb077SplitAlpha0002 x F I))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb077_alphaDummy_060_ne_068 F I) (nb077_alphaDummy_063_ne_070 x) <|
              TAlphaVar.there (nb077_alphaDummy_060_ne_067 F I) (nb077_alphaDummy_063_ne_069 x) <|
              TAlphaVar.there (nb077_alphaDummy_060_ne_097 F I) (nb077_alphaDummy_063_ne_098 x) <|
              TAlphaVar.there (nb077_alphaDummy_060_ne_071 F I) (nb077_alphaDummy_063_ne_072 x) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb077AlphaDummy059 F I))).fv ∪ ((Class.cv
                    (nb077AlphaDummy060 F I))).fv) (by decide))
                (freshVar_injective (((Class.cv (nb077AlphaDummy062 x))).fv ∪ ((Class.cv
                    (nb077AlphaDummy063 x))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb077SplitAlpha0003 x F I))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
            (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaWff.ex <|
      TAlphaWff.conj
        (TAlphaWff.classMem
            (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg (TAlphaWff.neg (nb077SplitAlpha0004 x F I))) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb077_alphaDummy_061_ne_104 F I)
                    (nb077_alphaDummy_064_ne_106 x) <| TAlphaVar.there
                    (nb077_alphaDummy_061_ne_103 F I) (nb077_alphaDummy_064_ne_105 x) <|
                  TAlphaVar.there (nb077_alphaDummy_061_ne_133 F I)
                    (nb077_alphaDummy_064_ne_134 x) <| TAlphaVar.there
                    (nb077_alphaDummy_061_ne_107 F I) (nb077_alphaDummy_064_ne_108 x) <|
                  TAlphaVar.here _ _ _) <| TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb077AlphaDummy059 F I))).fv ∪ ((Class.cv
                        (nb077AlphaDummy061 F I))).fv) (by decide))
                    (freshVar_injective (((Class.cv (nb077AlphaDummy062 x))).fv ∪ ((Class.cv
                        (nb077AlphaDummy064 x))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg (TAlphaWff.neg (nb077SplitAlpha0005 x F I))) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
                (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there (Ne.symm (nb077_alphaDummy_140_ne_145 F I))
                    (Ne.symm (nb077_alphaDummy_143_ne_146 x)) <| TAlphaVar.there
                    (Ne.symm (nb077_alphaDummy_139_ne_145 F I))
                    (Ne.symm (nb077_alphaDummy_142_ne_146 x)) <| TAlphaVar.here _ _ _) <|
              TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg (TAlphaWff.neg (nb077SplitAlpha0006 x F I))) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb077_alphaDummy_140_ne_148 F I)
                    (nb077_alphaDummy_143_ne_150 x) <| TAlphaVar.there
                    (nb077_alphaDummy_140_ne_147 F I) (nb077_alphaDummy_143_ne_149 x) <|
                  TAlphaVar.there (nb077_alphaDummy_140_ne_177 F I)
                    (nb077_alphaDummy_143_ne_178 x) <| TAlphaVar.there
                    (nb077_alphaDummy_140_ne_151 F I) (nb077_alphaDummy_143_ne_152 x) <|
                  TAlphaVar.here _ _ _) <| TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb077AlphaDummy139 F I))).fv ∪ ((Class.cv
                        (nb077AlphaDummy140 F I))).fv) (by decide))
                    (freshVar_injective (((Class.cv (nb077AlphaDummy142 x))).fv ∪ ((Class.cv
                        (nb077AlphaDummy143 x))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg (TAlphaWff.neg (nb077SplitAlpha0007 x F I))) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
                (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaWff.ex <|
          TAlphaWff.neg (nb077SplitAlpha0014 x F I)) <| TAlphaWff.classMem
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb077SplitAlpha0015 x F I))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb077_alphaDummy_060_ne_312 F I) (nb077_alphaDummy_063_ne_314 x) <|
              TAlphaVar.there (nb077_alphaDummy_060_ne_311 F I) (nb077_alphaDummy_063_ne_313 x) <|
              TAlphaVar.there (nb077_alphaDummy_060_ne_341 F I) (nb077_alphaDummy_063_ne_342 x) <|
              TAlphaVar.there (nb077_alphaDummy_060_ne_315 F I) (nb077_alphaDummy_063_ne_316 x) <|
              TAlphaVar.there
                (freshVar_injective (((synCcnv (synC1st))).fv ∪ ((synCcom (synCmpt
                    (nb077AlphaDummy000 F I) (synCvv) (synCplc (Class.cv (nb077AlphaDummy000 F I))
                    (synC1c))) (synC1st))).fv) (by decide))
                (freshVar_injective (((synCcnv (synC1st))).fv ∪ ((synCcom (synCmpt x (synCvv)
                    (synCplc (Class.cv x) (synC1c))) (synC1st))).fv) (by decide)) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb077AlphaDummy061 F I))).fv ∪ ((Class.cv
                    (nb077AlphaDummy060 F I))).fv) (by decide))
                (freshVar_injective (((Class.cv (nb077AlphaDummy064 x))).fv ∪ ((Class.cv
                    (nb077AlphaDummy063 x))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb077SplitAlpha0016 x F I))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
            (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <|
      TAlphaClass.reflOfReflOn
        ([((nb077AlphaDummy061 F I), (nb077AlphaDummy064 x)), ((nb077AlphaDummy060 F I),
            (nb077AlphaDummy063 x)), ((nb077AlphaDummy059 F I), (nb077AlphaDummy062 x)),
            ((nb077AlphaDummy065 F I), (nb077AlphaDummy066 x)), ((nb077AlphaDummy057 F I),
            (nb077AlphaDummy058 x F)), ((nb077AlphaDummy055 F I), (nb077AlphaDummy056 x F)),
            ((nb077AlphaDummy016 F I), (nb077AlphaDummy018 x F I)), ((nb077AlphaDummy015 F I),
            (nb077AlphaDummy017 x F I)), ((nb077AlphaDummy013 F I), (nb077AlphaDummy014 x F I)),
            ((nb077AlphaDummy011 F I), (nb077AlphaDummy012 x F I)), ((nb077AlphaDummy001 F I),
            (nb077AlphaDummy002 x F I)), ((nb077AlphaDummy004 F I), (nb077AlphaDummy006 x F I)),
            ((nb077AlphaDummy003 F I), (nb077AlphaDummy005 x F I))])
        (synCcnv (synC1st)) (nb077WppRefl0062 x F I)) <| TAlphaWff.neg <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfReflOn
    ([((nb077AlphaDummy057 F I), (nb077AlphaDummy058 x F)), ((nb077AlphaDummy055 F I),
        (nb077AlphaDummy056 x F)), ((nb077AlphaDummy016 F I), (nb077AlphaDummy018 x F I)),
        ((nb077AlphaDummy015 F I), (nb077AlphaDummy017 x F I)), ((nb077AlphaDummy013 F I),
        (nb077AlphaDummy014 x F I)), ((nb077AlphaDummy011 F I), (nb077AlphaDummy012 x F I)),
        ((nb077AlphaDummy001 F I), (nb077AlphaDummy002 x F I)), ((nb077AlphaDummy004 F I),
        (nb077AlphaDummy006 x F I)), ((nb077AlphaDummy003 F I), (nb077AlphaDummy005 x F I))])
    (synCcom (synCcnv (synC2nd)) (synCcom F (synC2nd))) (nb077WppRefl0063 x F I)


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C077C001Part032`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb077_split_alpha_0018`. -/
@[expose]
noncomputable def nb077SplitAlpha0018 (x : Var) (F : Class) (I : Class) :
    TAlphaWff
      [((nb077AlphaDummy023 F I), (nb077AlphaDummy024 x F I)),
        ((nb077AlphaDummy016 F I), (nb077AlphaDummy018 x F I)),
        ((nb077AlphaDummy015 F I), (nb077AlphaDummy017 x F I)),
        ((nb077AlphaDummy001 F I), (nb077AlphaDummy002 x F I)),
        ((nb077AlphaDummy004 F I), (nb077AlphaDummy006 x F I)),
        ((nb077AlphaDummy003 F I), (nb077AlphaDummy005 x F I))]
      (Wff.classMem (Class.cv (nb077AlphaDummy023 F I)) (synCcompl
          (Class.cab (nb077AlphaDummy019 F I)
            (synWrex (nb077AlphaDummy020 F I) (Class.cv (nb077AlphaDummy016 F I))
              (Wff.classEq (Class.cv (nb077AlphaDummy019 F I))
                (synCphi (Class.cv (nb077AlphaDummy020 F I))))))))
      (Wff.classMem (Class.cv (nb077AlphaDummy024 x F I)) (synCcompl
          (Class.cab (nb077AlphaDummy021 x F I) (synWrex (nb077AlphaDummy022 x F I)
              (Class.cv (nb077AlphaDummy018 x F I))
              (Wff.classEq (Class.cv (nb077AlphaDummy021 x F I))
                (synCphi (Class.cv (nb077AlphaDummy022 x F I)))))))) :=
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conjSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_016_ne_020 F I) (nb077_alphaDummy_018_ne_022 x F I) <|
      TAlphaVar.there (nb077_alphaDummy_016_ne_019 F I) (nb077_alphaDummy_018_ne_021 x F I) <|
      TAlphaVar.there (nb077_alphaDummy_016_ne_025 F I) (nb077_alphaDummy_018_ne_026 x F I) <|
      TAlphaVar.there (nb077_alphaDummy_016_ne_023 F I) (nb077_alphaDummy_018_ne_024 x F I) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb077AlphaDummy016 F I))).fv ∪ ((Class.cv
            (nb077AlphaDummy015 F I))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb077AlphaDummy018 x F I))).fv ∪ ((Class.cv
            (nb077AlphaDummy017 x F I))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_020_ne_027 F I) (nb077_alphaDummy_022_ne_029 x F I) <|
      TAlphaVar.there (nb077_alphaDummy_020_ne_028 F I) (nb077_alphaDummy_022_ne_030 x F I) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb077AlphaDummy020 F I))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb077AlphaDummy022 x F I))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb077_alphaDummy_027_ne_034 F I)
                (nb077_alphaDummy_029_ne_037 x F I) <| TAlphaVar.there
                (nb077_alphaDummy_027_ne_033 F I) (nb077_alphaDummy_029_ne_036 x F I) <|
              TAlphaVar.there (nb077_alphaDummy_027_ne_031 F I)
                (nb077_alphaDummy_029_ne_032 x F I) <| TAlphaVar.here _ _ _) <| TAlphaWff.ex <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb077_alphaDummy_034_ne_041 F I)
                        (nb077_alphaDummy_037_ne_042 x F I) <| TAlphaVar.there
                        (nb077_alphaDummy_034_ne_039 F I) (nb077_alphaDummy_037_ne_040 x F I) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb077AlphaDummy027 F I))).fv ∪
                            ((synC1c)).fv) (by decide))
                        (freshVar_injective (((Class.cv (nb077AlphaDummy029 x F I))).fv ∪
                            ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb077_alphaDummy_035_ne_041 F I)
                    (nb077_alphaDummy_038_ne_042 x F I) <| TAlphaVar.there
                    (nb077_alphaDummy_035_ne_039 F I) (nb077_alphaDummy_038_ne_040 x F I) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb077AlphaDummy027 F I))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb077AlphaDummy029 x F I))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb077AlphaDummy027 F I))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb077AlphaDummy029 x F I))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb077_alphaDummy_034_ne_045 F I)
                (nb077_alphaDummy_037_ne_046 x F I) <| TAlphaVar.there
                (nb077_alphaDummy_034_ne_043 F I) (nb077_alphaDummy_037_ne_044 x F I) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb077AlphaDummy027 F I))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb077AlphaDummy029 x F I))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb077_alphaDummy_035_ne_047 F I) (nb077_alphaDummy_038_ne_048 x F I) <|
          TAlphaVar.there (nb077_alphaDummy_035_ne_043 F I) (nb077_alphaDummy_038_ne_044 x F I) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb077_alphaDummy_027_ne_031 F I) (nb077_alphaDummy_029_ne_032 x F I) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_027_ne_031 F I) (nb077_alphaDummy_029_ne_032 x F I) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_027_ne_031 F I) (nb077_alphaDummy_029_ne_032 x F I) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C077C001Part033`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb077_split_alpha_0019`. -/
@[expose]
noncomputable def nb077SplitAlpha0019 (x : Var) (F : Class) (I : Class) :
    TAlphaWff
      [((nb077AlphaDummy020 F I), (nb077AlphaDummy022 x F I)),
        ((nb077AlphaDummy019 F I), (nb077AlphaDummy021 x F I)),
        ((nb077AlphaDummy049 F I), (nb077AlphaDummy050 x F I)),
        ((nb077AlphaDummy023 F I), (nb077AlphaDummy024 x F I)),
        ((nb077AlphaDummy016 F I), (nb077AlphaDummy018 x F I)),
        ((nb077AlphaDummy015 F I), (nb077AlphaDummy017 x F I)),
        ((nb077AlphaDummy001 F I), (nb077AlphaDummy002 x F I)),
        ((nb077AlphaDummy004 F I), (nb077AlphaDummy006 x F I)),
        ((nb077AlphaDummy003 F I), (nb077AlphaDummy005 x F I))]
      (Wff.classEq (Class.cv (nb077AlphaDummy019 F I))
        (synCun (synCphi (Class.cv (nb077AlphaDummy020 F I))) (synCsn (synC0c))))
      (Wff.classEq (Class.cv (nb077AlphaDummy021 x F I))
        (synCun (synCphi (Class.cv (nb077AlphaDummy022 x F I))) (synCsn (synC0c)))) :=
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb077AlphaDummy016 F I))).fv ∪ ((Class.cv
            (nb077AlphaDummy015 F I))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb077AlphaDummy018 x F I))).fv ∪ ((Class.cv
            (nb077AlphaDummy017 x F I))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb077_alphaDummy_020_ne_027 F I) (nb077_alphaDummy_022_ne_029 x F I) <|
          TAlphaVar.there (nb077_alphaDummy_020_ne_028 F I) (nb077_alphaDummy_022_ne_030 x F I) <|
          TAlphaVar.there (nb077_alphaDummy_020_ne_053 F I) (nb077_alphaDummy_022_ne_054 x F I) <|
          TAlphaVar.there (nb077_alphaDummy_020_ne_051 F I) (nb077_alphaDummy_022_ne_052 x F I) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb077AlphaDummy020 F I))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb077AlphaDummy022 x F I))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
        (TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb077_alphaDummy_027_ne_034 F I)
                    (nb077_alphaDummy_029_ne_037 x F I) <| TAlphaVar.there
                    (nb077_alphaDummy_027_ne_033 F I) (nb077_alphaDummy_029_ne_036 x F I) <|
                  TAlphaVar.there (nb077_alphaDummy_027_ne_031 F I)
                    (nb077_alphaDummy_029_ne_032 x F I) <| TAlphaVar.here _ _ _) <| TAlphaWff.ex <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
                (TAlphaWff.classEq
                    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there (nb077_alphaDummy_034_ne_041 F I)
                            (nb077_alphaDummy_037_ne_042 x F I) <| TAlphaVar.there
                            (nb077_alphaDummy_034_ne_039 F I) (nb077_alphaDummy_037_ne_040 x F I) <|
                          TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb077AlphaDummy027 F I))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb077AlphaDummy029 x F I))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <| TAlphaVar.there (nb077_alphaDummy_035_ne_041 F I)
                        (nb077_alphaDummy_038_ne_042 x F I) <| TAlphaVar.there
                        (nb077_alphaDummy_035_ne_039 F I) (nb077_alphaDummy_038_ne_040 x F I) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb077AlphaDummy027 F I))).fv ∪ ((synC1c)).fv)
                        (by decide))
                    (freshVar_injective (((Class.cv (nb077AlphaDummy029 x F I))).fv ∪ ((synC1c)).fv)
                        (by decide)) <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb077AlphaDummy027 F I))).fv ∪ ((synC1c)).fv)
                        (by decide))
                    (freshVar_injective (((Class.cv (nb077AlphaDummy029 x F I))).fv ∪ ((synC1c)).fv)
                        (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb077_alphaDummy_034_ne_045 F I)
                    (nb077_alphaDummy_037_ne_046 x F I) <| TAlphaVar.there
                    (nb077_alphaDummy_034_ne_043 F I) (nb077_alphaDummy_037_ne_044 x F I) <|
                  TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb077AlphaDummy027 F I))).fv ∪ ((synC1c)).fv)
                        (by decide))
                    (freshVar_injective (((Class.cv (nb077AlphaDummy029 x F I))).fv ∪ ((synC1c)).fv)
                        (by decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb077_alphaDummy_035_ne_047 F I)
                (nb077_alphaDummy_038_ne_048 x F I) <| TAlphaVar.there
                (nb077_alphaDummy_035_ne_043 F I) (nb077_alphaDummy_038_ne_044 x F I) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem
            (TAlphaClass.cv <| TAlphaVar.there (nb077_alphaDummy_027_ne_031 F I)
                (nb077_alphaDummy_029_ne_032 x F I) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb077_alphaDummy_027_ne_031 F I) (nb077_alphaDummy_029_ne_032 x F I) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb077_alphaDummy_027_ne_031 F I) (nb077_alphaDummy_029_ne_032 x F I) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
