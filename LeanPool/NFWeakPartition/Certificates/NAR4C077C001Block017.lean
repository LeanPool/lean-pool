/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NAR4C077C001Part048

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C077C001Part049`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb077_split_alpha_0035`. -/
@[expose]
noncomputable def nb077SplitAlpha0035 (x : Var) (F : Class) (I : Class) :
    TAlphaWff
      [((nb077AlphaDummy055 F I), (nb077AlphaDummy056 x F)),
        ((nb077AlphaDummy016 F I), (nb077AlphaDummy018 x F I)),
        ((nb077AlphaDummy015 F I), (nb077AlphaDummy017 x F I)),
        ((nb077AlphaDummy001 F I), (nb077AlphaDummy002 x F I)),
        ((nb077AlphaDummy004 F I), (nb077AlphaDummy006 x F I)),
        ((nb077AlphaDummy003 F I), (nb077AlphaDummy005 x F I))]
      (Wff.imp (Wff.classMem (Class.cv (nb077AlphaDummy055 F I)) (synCnin
            (synCcom (synCcnv (synC1st)) (synCcom
                (synCmpt (nb077AlphaDummy000 F I) (synCvv)
                  (synCplc (Class.cv (nb077AlphaDummy000 F I)) (synC1c))) (synC1st)))
            (synCcom (synCcnv (synC2nd)) (synCcom F (synC2nd))))) (Wff.neg
          (Wff.classMem (Class.cv (nb077AlphaDummy055 F I)) (synCnin
              (synCcom (synCcnv (synC1st)) (synCcom
                  (synCmpt (nb077AlphaDummy000 F I) (synCvv)
                    (synCplc (Class.cv (nb077AlphaDummy000 F I)) (synC1c))) (synC1st)))
              (synCcom (synCcnv (synC2nd)) (synCcom F (synC2nd)))))))
      (Wff.imp (Wff.classMem (Class.cv (nb077AlphaDummy056 x F)) (synCnin
            (synCcom (synCcnv (synC1st))
              (synCcom (synCmpt x (synCvv) (synCplc (Class.cv x) (synC1c))) (synC1st)))
            (synCcom (synCcnv (synC2nd)) (synCcom F (synC2nd))))) (Wff.neg
          (Wff.classMem (Class.cv (nb077AlphaDummy056 x F)) (synCnin
              (synCcom (synCcnv (synC1st))
                (synCcom (synCmpt x (synCvv) (synCplc (Class.cv x) (synC1c))) (synC1st)))
              (synCcom (synCcnv (synC2nd)) (synCcom F (synC2nd))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there (Ne.symm (nb077_alphaDummy_060_ne_065 F I))
                (Ne.symm (nb077_alphaDummy_063_ne_066 x)) <| TAlphaVar.there
                (Ne.symm (nb077_alphaDummy_059_ne_065 F I))
                (Ne.symm (nb077_alphaDummy_062_ne_066 x)) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb077SplitAlpha0020 x F I))) <|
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
              TAlphaWff.neg (TAlphaWff.neg (nb077SplitAlpha0021 x F I))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
            (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaWff.ex <|
      TAlphaWff.conj
        (TAlphaWff.classMem
            (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg (TAlphaWff.neg (nb077SplitAlpha0022 x F I))) <|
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
                  TAlphaWff.neg (TAlphaWff.neg (nb077SplitAlpha0023 x F I))) <|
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
                  TAlphaWff.neg (TAlphaWff.neg (nb077SplitAlpha0024 x F I))) <|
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
                  TAlphaWff.neg (TAlphaWff.neg (nb077SplitAlpha0025 x F I))) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
                (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaWff.ex <|
          TAlphaWff.neg (nb077SplitAlpha0032 x F I)) <| TAlphaWff.classMem
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb077SplitAlpha0033 x F I))) <|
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
              TAlphaWff.neg (TAlphaWff.neg (nb077SplitAlpha0034 x F I))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
            (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <|
      TAlphaClass.reflOfReflOn
        ([((nb077AlphaDummy061 F I), (nb077AlphaDummy064 x)), ((nb077AlphaDummy060 F I),
            (nb077AlphaDummy063 x)), ((nb077AlphaDummy059 F I), (nb077AlphaDummy062 x)),
            ((nb077AlphaDummy065 F I), (nb077AlphaDummy066 x)), ((nb077AlphaDummy057 F I),
            (nb077AlphaDummy058 x F)), ((nb077AlphaDummy055 F I), (nb077AlphaDummy056 x F)),
            ((nb077AlphaDummy016 F I), (nb077AlphaDummy018 x F I)), ((nb077AlphaDummy015 F I),
            (nb077AlphaDummy017 x F I)), ((nb077AlphaDummy001 F I), (nb077AlphaDummy002 x F I)),
            ((nb077AlphaDummy004 F I), (nb077AlphaDummy006 x F I)), ((nb077AlphaDummy003 F I),
            (nb077AlphaDummy005 x F I))])
        (synCcnv (synC1st)) (nb077WppRefl0124 x F I)) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfReflOn
    ([((nb077AlphaDummy057 F I), (nb077AlphaDummy058 x F)), ((nb077AlphaDummy055 F I),
        (nb077AlphaDummy056 x F)), ((nb077AlphaDummy016 F I), (nb077AlphaDummy018 x F I)),
        ((nb077AlphaDummy015 F I), (nb077AlphaDummy017 x F I)), ((nb077AlphaDummy001 F I),
        (nb077AlphaDummy002 x F I)), ((nb077AlphaDummy004 F I), (nb077AlphaDummy006 x F I)),
        ((nb077AlphaDummy003 F I), (nb077AlphaDummy005 x F I))])
    (synCcom (synCcnv (synC2nd)) (synCcom F (synC2nd))) (nb077WppRefl0125 x F I)

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C077C001Part050`. -/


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

theorem nb077_alphaDummy_001_ne_009 (F I : Class) :
    (nb077AlphaDummy001 F I) ≠ (nb077AlphaDummy009 F I) := by
  unfold nb077AlphaDummy009
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0002 F I) 0)

theorem nb077_alphaDummy_002_ne_010 (x : Var) (F I : Class) :
    (nb077AlphaDummy002 x F I) ≠ (nb077AlphaDummy010 x F I) := by
  unfold nb077AlphaDummy010
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0003 x F I) 0)

theorem nb077_alphaDummy_001_ne_007 (F I : Class) :
    (nb077AlphaDummy001 F I) ≠ (nb077AlphaDummy007 F I) := by
  unfold nb077AlphaDummy007
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0000 F I) 0)

theorem nb077_alphaDummy_002_ne_008 (x : Var) (F I : Class) :
    (nb077AlphaDummy002 x F I) ≠ (nb077AlphaDummy008 x F I) := by
  unfold nb077AlphaDummy008
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0001 x F I) 0)

theorem nb077_alphaDummy_001_ne_016 (F I : Class) :
    (nb077AlphaDummy001 F I) ≠ (nb077AlphaDummy016 F I) := by
  unfold nb077AlphaDummy016
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0008 F I) 1)

theorem nb077_alphaDummy_002_ne_018 (x : Var) (F I : Class) :
    (nb077AlphaDummy002 x F I) ≠ (nb077AlphaDummy018 x F I) := by
  unfold nb077AlphaDummy018
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0009 x F I) 1)

theorem nb077_alphaDummy_001_ne_015 (F I : Class) :
    (nb077AlphaDummy001 F I) ≠ (nb077AlphaDummy015 F I) := by
  unfold nb077AlphaDummy015
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0008 F I) 0)

theorem nb077_alphaDummy_002_ne_017 (x : Var) (F I : Class) :
    (nb077AlphaDummy002 x F I) ≠ (nb077AlphaDummy017 x F I) := by
  unfold nb077AlphaDummy017
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0009 x F I) 0)

theorem nb077_alphaDummy_001_ne_013 (F I : Class) :
    (nb077AlphaDummy001 F I) ≠ (nb077AlphaDummy013 F I) := by
  unfold nb077AlphaDummy013
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0006 F I) 0)

theorem nb077_alphaDummy_002_ne_014 (x : Var) (F I : Class) :
    (nb077AlphaDummy002 x F I) ≠ (nb077AlphaDummy014 x F I) := by
  unfold nb077AlphaDummy014
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0007 x F I) 0)

theorem nb077_alphaDummy_001_ne_011 (F I : Class) :
    (nb077AlphaDummy001 F I) ≠ (nb077AlphaDummy011 F I) := by
  unfold nb077AlphaDummy011
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0004 F I) 0)

theorem nb077_alphaDummy_002_ne_012 (x : Var) (F I : Class) :
    (nb077AlphaDummy002 x F I) ≠ (nb077AlphaDummy012 x F I) := by
  unfold nb077AlphaDummy012
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0005 x F I) 0)

theorem nb077_alphaDummy_015_ne_020 (F I : Class) :
    (nb077AlphaDummy015 F I) ≠ (nb077AlphaDummy020 F I) := by
  unfold nb077AlphaDummy020
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0038 F I) 1)

theorem nb077_alphaDummy_017_ne_022 (x : Var) (F I : Class) :
    (nb077AlphaDummy017 x F I) ≠ (nb077AlphaDummy022 x F I) := by
  unfold nb077AlphaDummy022
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0040 x F I) 1)

theorem nb077_alphaDummy_015_ne_019 (F I : Class) :
    (nb077AlphaDummy015 F I) ≠ (nb077AlphaDummy019 F I) := by
  unfold nb077AlphaDummy019
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0038 F I) 0)

theorem nb077_alphaDummy_017_ne_021 (x : Var) (F I : Class) :
    (nb077AlphaDummy017 x F I) ≠ (nb077AlphaDummy021 x F I) := by
  unfold nb077AlphaDummy021
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0040 x F I) 0)

theorem nb077_alphaDummy_015_ne_049 (F I : Class) :
    (nb077AlphaDummy015 F I) ≠ (nb077AlphaDummy049 F I) := by
  unfold nb077AlphaDummy049
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0042 F I) 0)

theorem nb077_alphaDummy_017_ne_050 (x : Var) (F I : Class) :
    (nb077AlphaDummy017 x F I) ≠ (nb077AlphaDummy050 x F I) := by
  unfold nb077AlphaDummy050
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0043 x F I) 0)

theorem nb077_alphaDummy_015_ne_023 (F I : Class) :
    (nb077AlphaDummy015 F I) ≠ (nb077AlphaDummy023 F I) := by
  unfold nb077AlphaDummy023
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0039 F I) 0)

theorem nb077_alphaDummy_017_ne_024 (x : Var) (F I : Class) :
    (nb077AlphaDummy017 x F I) ≠ (nb077AlphaDummy024 x F I) := by
  unfold nb077AlphaDummy024
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb077_support_mem_0041 x F I) 0)

/-- Checked nominal proof certificate identified upstream as `nominal_df_frec`. -/
@[expose]
noncomputable def nominalDfFrec (x : Var) (F : Class) (I : Class) (__dv_F_x : x ∉ F.fv)
    (__dv_I_x : x ∉ I.fv) :
    Nominal.NPrf
      (.classEq (synCfrec F I) (synCclos1 (synCsn (synCop (synC0c) I))
          (synCpprod (synCmpt x (synCvv) (synCplc (.cv x) (synC1c))) F))) :=
  by
  exact Nominal.alphaClassEq <| TAlphaClass.cab <| TAlphaWff.all <| TAlphaWff.imp
      (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
        TAlphaWff.conj
          (TAlphaWff.classEq
              (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                TAlphaWff.neg <| TAlphaWff.conj
                  (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                    TAlphaClass.reflOfReflOn
                      ([((nb077AlphaDummy009 F I), (nb077AlphaDummy010 x F I)), ((nb077AlphaDummy007
                          F I), (nb077AlphaDummy008 x F I)), ((nb077AlphaDummy001 F I),
                          (nb077AlphaDummy002 x F I)), ((nb077AlphaDummy004 F I),
                          (nb077AlphaDummy006 x F I)), ((nb077AlphaDummy003 F I),
                          (nb077AlphaDummy005 x F I))])
                      (synCsn (synCop (synC0c) I)) (nb077WppRefl0000 x F I)) <|
                TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                TAlphaVar.there (nb077_alphaDummy_001_ne_009 F I)
                  (nb077_alphaDummy_002_ne_010 x F I) <| TAlphaVar.there
                  (nb077_alphaDummy_001_ne_007 F I) (nb077_alphaDummy_002_ne_008 x F I) <|
                TAlphaVar.here _ _ _) <|
            TAlphaClass.reflOfReflOn
              ([((nb077AlphaDummy001 F I), (nb077AlphaDummy002 x F I)), ((nb077AlphaDummy004 F I),
                  (nb077AlphaDummy006 x F I)), ((nb077AlphaDummy003 F I), (nb077AlphaDummy005 x F
                  I))])
              (synCsn (synCop (synC0c) I)) (nb077WppRefl0001 x F I)) <| TAlphaWff.classEq
          (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
            TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
            TAlphaWff.neg <| TAlphaWff.conj
              (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                TAlphaWff.ex <| TAlphaWff.conj
                  (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                    TAlphaVar.there (nb077_alphaDummy_001_ne_016 F I)
                      (nb077_alphaDummy_002_ne_018 x F I) <| TAlphaVar.there
                      (nb077_alphaDummy_001_ne_015 F I) (nb077_alphaDummy_002_ne_017 x F I) <|
                    TAlphaVar.there (nb077_alphaDummy_001_ne_013 F I)
                      (nb077_alphaDummy_002_ne_014 x F I) <| TAlphaVar.there
                      (nb077_alphaDummy_001_ne_011 F I) (nb077_alphaDummy_002_ne_012 x F I) <|
                    TAlphaVar.here _ _ _) <| TAlphaWff.classMem
                  (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                      (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                        TAlphaClass.cab <| TAlphaWff.neg <|
                        TAlphaWff.neg (nb077SplitAlpha0000 x F I)) <|
                    TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                    TAlphaWff.neg <| TAlphaWff.conjSelf <|
                    TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                    TAlphaWff.ex <| TAlphaWff.conj
                      (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                        TAlphaClass.cv <| TAlphaVar.there (nb077_alphaDummy_015_ne_020 F I)
                          (nb077_alphaDummy_017_ne_022 x F I) <| TAlphaVar.there
                          (nb077_alphaDummy_015_ne_019 F I) (nb077_alphaDummy_017_ne_021 x F I) <|
                        TAlphaVar.there (nb077_alphaDummy_015_ne_049 F I)
                          (nb077_alphaDummy_017_ne_050 x F I) <| TAlphaVar.there
                          (nb077_alphaDummy_015_ne_023 F I) (nb077_alphaDummy_017_ne_024 x F I) <|
                        TAlphaVar.there
                          (freshVar_injective (((synCpprod (synCmpt (nb077AlphaDummy000 F I)
                              (synCvv) (synCplc (Class.cv (nb077AlphaDummy000 F I)) (synC1c)))
                              F)).fv ∪ ((Class.cv (nb077AlphaDummy001 F I))).fv) (by decide))
                          (freshVar_injective (((synCpprod (synCmpt x (synCvv) (synCplc (Class.cv x)
                              (synC1c))) F)).fv ∪ ((Class.cv (nb077AlphaDummy002 x F I))).fv) (by
                              decide)) <| TAlphaVar.here _ _ _) <| TAlphaWff.classEq
                      (TAlphaClass.cv <| TAlphaVar.there
                          (freshVar_injective (((Class.cv (nb077AlphaDummy016 F I))).fv ∪ ((Class.cv
                              (nb077AlphaDummy015 F I))).fv) (by decide))
                          (freshVar_injective (((Class.cv (nb077AlphaDummy018 x F I))).fv ∪
                              ((Class.cv (nb077AlphaDummy017 x F I))).fv) (by decide)) <|
                        TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
                    TAlphaWff.neg (nb077SplitAlpha0001 x F I)) <| TAlphaClass.cab <|
                TAlphaWff.neg <| TAlphaWff.conjSelf <|
                TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                TAlphaWff.neg (TAlphaWff.neg (nb077SplitAlpha0017 x F I))) <|
            TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
            TAlphaVar.there (nb077_alphaDummy_001_ne_013 F I) (nb077_alphaDummy_002_ne_014 x F I) <|
            TAlphaVar.there (nb077_alphaDummy_001_ne_011 F I) (nb077_alphaDummy_002_ne_012 x F I) <|
            TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
          (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
            TAlphaVar.there (nb077_alphaDummy_001_ne_016 F I) (nb077_alphaDummy_002_ne_018 x F I) <|
            TAlphaVar.there (nb077_alphaDummy_001_ne_015 F I) (nb077_alphaDummy_002_ne_017 x F I) <|
            TAlphaVar.here _ _ _) <| TAlphaWff.classMem
          (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj (nb077SplitAlpha0018 x F I) <|
            TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
            TAlphaWff.neg <| TAlphaWff.conjSelf <|
            TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
            TAlphaWff.ex <|
            TAlphaWff.conj
              (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                TAlphaVar.there (nb077_alphaDummy_015_ne_020 F I)
                  (nb077_alphaDummy_017_ne_022 x F I) <| TAlphaVar.there
                  (nb077_alphaDummy_015_ne_019 F I) (nb077_alphaDummy_017_ne_021 x F I) <|
                TAlphaVar.there (nb077_alphaDummy_015_ne_049 F I)
                  (nb077_alphaDummy_017_ne_050 x F I) <| TAlphaVar.there
                  (nb077_alphaDummy_015_ne_023 F I) (nb077_alphaDummy_017_ne_024 x F I) <|
                TAlphaVar.there
                  (freshVar_injective (((synCpprod (synCmpt (nb077AlphaDummy000 F I) (synCvv)
                      (synCplc (Class.cv (nb077AlphaDummy000 F I)) (synC1c))) F)).fv ∪ ((Class.cv
                      (nb077AlphaDummy001 F I))).fv) (by decide))
                  (freshVar_injective (((synCpprod (synCmpt x (synCvv) (synCplc (Class.cv x)
                      (synC1c))) F)).fv ∪ ((Class.cv (nb077AlphaDummy002 x F I))).fv) (by
                      decide)) <| TAlphaVar.here _ _ _)
              (nb077SplitAlpha0019 x F I)) <| TAlphaClass.cab <| TAlphaWff.neg <|
        TAlphaWff.neg (nb077SplitAlpha0035 x F I)) <| TAlphaWff.objMem
      (TAlphaVar.there
          (freshVar_injective (((Class.cab (nb077AlphaDummy001 F I) (synWa (synWss (synCsn (synCop
              (synC0c) I)) (Class.cv (nb077AlphaDummy001 F I))) (synWss (synCima (synCpprod (synCmpt
              (nb077AlphaDummy000 F I) (synCvv) (synCplc (Class.cv (nb077AlphaDummy000 F I))
              (synC1c))) F) (Class.cv (nb077AlphaDummy001 F I))) (Class.cv (nb077AlphaDummy001 F
              I)))))).fv) (by decide))
          (freshVar_injective (((Class.cab (nb077AlphaDummy002 x F I) (synWa (synWss (synCsn (synCop
              (synC0c) I)) (Class.cv (nb077AlphaDummy002 x F I))) (synWss (synCima (synCpprod
              (synCmpt x (synCvv) (synCplc (Class.cv x) (synC1c))) F) (Class.cv (nb077AlphaDummy002
              x F I))) (Class.cv (nb077AlphaDummy002 x F I)))))).fv) (by decide)) <|
        TAlphaVar.here _ _ _) <| TAlphaVar.here _ _ _

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
