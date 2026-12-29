/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NAR4H5C094M3Part002

/-! NF weak partition development: NAR4H5C094M3Part003. -/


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

theorem nb094_alphaDummy_002_ne_007 : nb094AlphaDummy002 ≠ nb094AlphaDummy007 := by
  unfold nb094AlphaDummy007
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0082 1)

theorem nb094_alphaDummy_003_ne_009 (x y : Var) :
    (nb094AlphaDummy003 x y) ≠ (nb094AlphaDummy009 x y) := by
  unfold nb094AlphaDummy009
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0084 x y) 1)

theorem nb094_alphaDummy_002_ne_006 : nb094AlphaDummy002 ≠ nb094AlphaDummy006 := by
  unfold nb094AlphaDummy006
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0082 0)

theorem nb094_alphaDummy_003_ne_008 (x y : Var) :
    (nb094AlphaDummy003 x y) ≠ (nb094AlphaDummy008 x y) := by
  unfold nb094AlphaDummy008
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0084 x y) 0)

theorem nb094_alphaDummy_002_ne_072 : nb094AlphaDummy002 ≠ nb094AlphaDummy072 := by
  unfold nb094AlphaDummy072
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0086 0)

theorem nb094_alphaDummy_003_ne_073 (x y : Var) :
    (nb094AlphaDummy003 x y) ≠ (nb094AlphaDummy073 x y) := by
  unfold nb094AlphaDummy073
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0087 x y) 0)

theorem nb094_alphaDummy_002_ne_010 : nb094AlphaDummy002 ≠ nb094AlphaDummy010 := by
  unfold nb094AlphaDummy010
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0083 0)

theorem nb094_alphaDummy_003_ne_011 (x y : Var) :
    (nb094AlphaDummy003 x y) ≠ (nb094AlphaDummy011 x y) := by
  unfold nb094AlphaDummy011
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0085 x y) 0)

theorem nb094_alphaDummy_007_ne_076 : nb094AlphaDummy007 ≠ nb094AlphaDummy076 := by
  unfold nb094AlphaDummy076
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0090 0)

theorem nb094_alphaDummy_009_ne_077 (x y : Var) :
    (nb094AlphaDummy009 x y) ≠ (nb094AlphaDummy077 x y) := by
  unfold nb094AlphaDummy077
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0091 x y) 0)

theorem nb094_alphaDummy_007_ne_074 : nb094AlphaDummy007 ≠ nb094AlphaDummy074 := by
  unfold nb094AlphaDummy074
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0088 0)

theorem nb094_alphaDummy_009_ne_075 (x y : Var) :
    (nb094AlphaDummy009 x y) ≠ (nb094AlphaDummy075 x y) := by
  unfold nb094AlphaDummy075
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0089 x y) 0)

/-- Checked nominal proof certificate identified upstream as `nb094_split_alpha_0003`. -/
@[expose]
noncomputable def nb094SplitAlpha0003 (x : Var) (y : Var) :
    TAlphaWff
      [((nb094AlphaDummy007), (nb094AlphaDummy009 x y)),
        ((nb094AlphaDummy006), (nb094AlphaDummy008 x y)),
        ((nb094AlphaDummy072), (nb094AlphaDummy073 x y)),
        ((nb094AlphaDummy010), (nb094AlphaDummy011 x y)),
        ((nb094AlphaDummy002), (nb094AlphaDummy003 x y)),
        ((nb094AlphaDummy001), y), ((nb094AlphaDummy000), x),
        ((nb094AlphaDummy004), (nb094AlphaDummy005 x y))]
      (Wff.imp (Wff.classMem (Class.cv (nb094AlphaDummy007))
          (Class.cv (nb094AlphaDummy002))) (Wff.neg
          (Wff.classEq (Class.cv (nb094AlphaDummy006))
            (synCun (synCphi (Class.cv (nb094AlphaDummy007))) (synCsn (synC0c))))))
      (Wff.imp (Wff.classMem (Class.cv (nb094AlphaDummy009 x y))
          (Class.cv (nb094AlphaDummy003 x y))) (Wff.neg
          (Wff.classEq (Class.cv (nb094AlphaDummy008 x y))
            (synCun (synCphi (Class.cv (nb094AlphaDummy009 x y)))
              (synCsn (synC0c)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb094_alphaDummy_002_ne_007 (nb094_alphaDummy_003_ne_009 x y) <|
      TAlphaVar.there nb094_alphaDummy_002_ne_006 (nb094_alphaDummy_003_ne_008 x y) <|
      TAlphaVar.there nb094_alphaDummy_002_ne_072 (nb094_alphaDummy_003_ne_073 x y) <|
      TAlphaVar.there nb094_alphaDummy_002_ne_010 (nb094_alphaDummy_003_ne_011 x y) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((synCop (Class.cv (nb094AlphaDummy000)) (Class.cv
            (nb094AlphaDummy001)))).fv ∪ ((Class.cv (nb094AlphaDummy002))).fv) (by decide))
        (freshVar_injective (((synCop (Class.cv x) (Class.cv y))).fv ∪ ((Class.cv
            (nb094AlphaDummy003 x y))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb094_alphaDummy_007_ne_050 (nb094_alphaDummy_009_ne_052 x y) <|
          TAlphaVar.there nb094_alphaDummy_007_ne_051 (nb094_alphaDummy_009_ne_053 x y) <|
          TAlphaVar.there nb094_alphaDummy_007_ne_076 (nb094_alphaDummy_009_ne_077 x y) <|
          TAlphaVar.there nb094_alphaDummy_007_ne_074 (nb094_alphaDummy_009_ne_075 x y) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb094AlphaDummy007))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb094AlphaDummy009 x y))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
        (TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb094_alphaDummy_050_ne_057 (nb094_alphaDummy_052_ne_060 x y) <|
                  TAlphaVar.there nb094_alphaDummy_050_ne_056 (nb094_alphaDummy_052_ne_059 x y) <|
                  TAlphaVar.there nb094_alphaDummy_050_ne_054 (nb094_alphaDummy_052_ne_055 x y) <|
                  TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
                (TAlphaWff.classEq
                    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there nb094_alphaDummy_057_ne_064
                            (nb094_alphaDummy_060_ne_065 x y) <| TAlphaVar.there
                            nb094_alphaDummy_057_ne_062 (nb094_alphaDummy_060_ne_063 x y) <|
                          TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb094AlphaDummy050))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb094AlphaDummy052 x y))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <| TAlphaVar.there nb094_alphaDummy_058_ne_064
                        (nb094_alphaDummy_061_ne_065 x y) <| TAlphaVar.there
                        nb094_alphaDummy_058_ne_062 (nb094_alphaDummy_061_ne_063 x y) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb094AlphaDummy050))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb094AlphaDummy052 x y))).fv ∪ ((synC1c)).fv)
                        (by decide)) <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb094AlphaDummy050))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb094AlphaDummy052 x y))).fv ∪ ((synC1c)).fv)
                        (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb094_alphaDummy_057_ne_068 (nb094_alphaDummy_060_ne_069 x y) <|
                  TAlphaVar.there nb094_alphaDummy_057_ne_066 (nb094_alphaDummy_060_ne_067 x y) <|
                  TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb094AlphaDummy050))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb094AlphaDummy052 x y))).fv ∪ ((synC1c)).fv)
                        (by decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb094_alphaDummy_058_ne_070 (nb094_alphaDummy_061_ne_071 x y) <|
              TAlphaVar.there nb094_alphaDummy_058_ne_066 (nb094_alphaDummy_061_ne_067 x y) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem
            (TAlphaClass.cv <|
              TAlphaVar.there nb094_alphaDummy_050_ne_054 (nb094_alphaDummy_052_ne_055 x y) <|
              TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb094_alphaDummy_050_ne_054 (nb094_alphaDummy_052_ne_055 x y) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb094_alphaDummy_050_ne_054 (nb094_alphaDummy_052_ne_055 x y) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])

theorem nb094_alphaDummy_002_ne_004 : nb094AlphaDummy002 ≠ nb094AlphaDummy004 := by
  unfold nb094AlphaDummy004
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0004 0)

theorem nb094_alphaDummy_003_ne_005 (x y : Var) :
    (nb094AlphaDummy003 x y) ≠ (nb094AlphaDummy005 x y) := by
  unfold nb094AlphaDummy005
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0005 x y) 0)

theorem nb094_alphaDummy_001_ne_004 : nb094AlphaDummy001 ≠ nb094AlphaDummy004 := by
  unfold nb094AlphaDummy004
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0002 0)

theorem nb094_alphaDummy_y_ne_005 (x y : Var) : y ≠ (nb094AlphaDummy005 x y) := by
  unfold nb094AlphaDummy005
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0003 x y) 0)

theorem nb094_alphaDummy_000_ne_004 : nb094AlphaDummy000 ≠ nb094AlphaDummy004 := by
  unfold nb094AlphaDummy004
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0000 0)

theorem nb094_alphaDummy_x_ne_005 (x y : Var) : x ≠ (nb094AlphaDummy005 x y) := by
  unfold nb094AlphaDummy005
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0001 x y) 0)

theorem nb094_alphaDummy_000_ne_080 : nb094AlphaDummy000 ≠ nb094AlphaDummy080 := by
  unfold nb094AlphaDummy080
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0094 0)

theorem nb094_alphaDummy_x_ne_081 (x y : Var) : x ≠ (nb094AlphaDummy081 x y) := by
  unfold nb094AlphaDummy081
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0095 x y) 0)

theorem nb094_alphaDummy_000_ne_078 : nb094AlphaDummy000 ≠ nb094AlphaDummy078 := by
  unfold nb094AlphaDummy078
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0092 0)

theorem nb094_alphaDummy_x_ne_079 (x y : Var) : x ≠ (nb094AlphaDummy079 x y) := by
  unfold nb094AlphaDummy079
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0093 x y) 0)

theorem nb094_alphaDummy_001_ne_082 : nb094AlphaDummy001 ≠ nb094AlphaDummy082 := by
  unfold nb094AlphaDummy082
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0100 0)

theorem nb094_alphaDummy_y_ne_083 (y : Var) : y ≠ (nb094AlphaDummy083 y) := by
  unfold nb094AlphaDummy083
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0101 y) 0)

theorem nb094_alphaDummy_001_ne_080 : nb094AlphaDummy001 ≠ nb094AlphaDummy080 := by
  unfold nb094AlphaDummy080
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0098 0)

theorem nb094_alphaDummy_y_ne_081 (x y : Var) : y ≠ (nb094AlphaDummy081 x y) := by
  unfold nb094AlphaDummy081
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0099 x y) 0)

theorem nb094_alphaDummy_001_ne_078 : nb094AlphaDummy001 ≠ nb094AlphaDummy078 := by
  unfold nb094AlphaDummy078
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0096 0)

theorem nb094_alphaDummy_y_ne_079 (x y : Var) : y ≠ (nb094AlphaDummy079 x y) := by
  unfold nb094AlphaDummy079
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0097 x y) 0)

/-- Checked nominal proof certificate identified upstream as `nominal_df_lndifop`. -/
@[expose]
noncomputable def nominalDfLndifop (x : Var) (y : Var) (dv_x_y : x ≠ y) :
    Nominal.NPrf
      (.classEq (synClndifop)
        (synCmpt2 x (synCvv) y (synCvv) (synCdif (.cv x) (.cv y)))) :=
  by
  exact Nominal.alphaClassEq <| TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.ex <| TAlphaWff.ex <|
    TAlphaWff.conj
      (TAlphaWff.classEq
          (TAlphaClass.cv <| TAlphaVar.there (Ne.symm nb094_alphaDummy_002_ne_004)
              (Ne.symm (nb094_alphaDummy_003_ne_005 x y)) <| TAlphaVar.there
              (Ne.symm nb094_alphaDummy_001_ne_004) (Ne.symm (nb094_alphaDummy_y_ne_005 x y)) <|
            TAlphaVar.there (Ne.symm nb094_alphaDummy_000_ne_004)
              (Ne.symm (nb094_alphaDummy_x_ne_005 x y)) <| TAlphaVar.here _ _ _) <|
        TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
          (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
            TAlphaWff.neg (TAlphaWff.neg (nb094SplitAlpha0002 x y dv_x_y))) <|
        TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
        TAlphaWff.neg <| TAlphaWff.conjSelf <|
        TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
        TAlphaWff.ex (TAlphaWff.neg (nb094SplitAlpha0003 x y))) <| TAlphaWff.conj
      (TAlphaWff.conj
          (TAlphaWff.classMem
              (TAlphaClass.cv <|
                TAlphaVar.there nb094_alphaDummy_000_ne_002 (nb094_alphaDummy_x_ne_003 x y) <|
                TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide)) dv_x_y <|
                TAlphaVar.here _ _ _) <|
            TAlphaClass.reflOfClosed _ (synCvv) (by simp only [fv_syn_cvv])) <| TAlphaWff.classMem
          (TAlphaClass.cv <|
            TAlphaVar.there nb094_alphaDummy_001_ne_002 (nb094_alphaDummy_y_ne_003 x y) <|
            TAlphaVar.here _ _ _) <|
        TAlphaClass.reflOfClosed _ (synCvv) (by simp only [fv_syn_cvv])) <|
    TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.neg <|
    TAlphaWff.conjSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
    TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
      (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
        TAlphaVar.there nb094_alphaDummy_000_ne_080 (nb094_alphaDummy_x_ne_081 x y) <|
        TAlphaVar.there nb094_alphaDummy_000_ne_078 (nb094_alphaDummy_x_ne_079 x y) <|
        TAlphaVar.there nb094_alphaDummy_000_ne_002 (nb094_alphaDummy_x_ne_003 x y) <|
        TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide)) dv_x_y <|
        TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
    TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
    TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
    TAlphaVar.there nb094_alphaDummy_001_ne_082 (nb094_alphaDummy_y_ne_083 y) <|
    TAlphaVar.there nb094_alphaDummy_001_ne_080 (nb094_alphaDummy_y_ne_081 x y) <|
    TAlphaVar.there nb094_alphaDummy_001_ne_078 (nb094_alphaDummy_y_ne_079 x y) <|
    TAlphaVar.there nb094_alphaDummy_001_ne_002 (nb094_alphaDummy_y_ne_003 x y) <|
    TAlphaVar.here _ _ _

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
