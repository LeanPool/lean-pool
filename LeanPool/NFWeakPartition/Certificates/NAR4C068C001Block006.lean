/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C068C001Block005

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C068C001Part021`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0023`. -/
@[expose]
noncomputable def nb068SplitAlpha0023 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy179), (nb068AlphaDummy180 f)),
        ((nb068AlphaDummy175), (nb068AlphaDummy177 f)),
        ((nb068AlphaDummy176), (nb068AlphaDummy178 f)),
        ((nb068AlphaDummy201), (nb068AlphaDummy202 f)),
        ((nb068AlphaDummy199), (nb068AlphaDummy200 f)),
        ((nb068AlphaDummy168), (nb068AlphaDummy170 f)),
        ((nb068AlphaDummy167), (nb068AlphaDummy169 f)),
        ((nb068AlphaDummy197), (nb068AlphaDummy198 f)),
        ((nb068AlphaDummy171), (nb068AlphaDummy172 f)),
        ((nb068AlphaDummy126), (nb068AlphaDummy128 f)),
        ((nb068AlphaDummy125), (nb068AlphaDummy127 f)),
        ((nb068AlphaDummy129), (nb068AlphaDummy130 f)),
        ((nb068AlphaDummy047), (nb068AlphaDummy050 f)),
        ((nb068AlphaDummy046), (nb068AlphaDummy049 f)),
        ((nb068AlphaDummy045), (nb068AlphaDummy048 f)),
        ((nb068AlphaDummy051), (nb068AlphaDummy052 f)),
        ((nb068AlphaDummy043), (nb068AlphaDummy044 f)),
        ((nb068AlphaDummy041), (nb068AlphaDummy042 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.neg (synWa (Wff.classMem (Class.cv (nb068AlphaDummy179))
              (synCplc (Class.cv (nb068AlphaDummy175)) (synC1c)))
            (Wff.classMem (Class.cv (nb068AlphaDummy175)) (synCnnc)))) (synWa
          (Wff.classMem (Class.cv (nb068AlphaDummy179)) (Class.cv (nb068AlphaDummy175)))
          (Wff.neg (Wff.classMem (Class.cv (nb068AlphaDummy175)) (synCnnc)))))
      (Wff.imp (Wff.neg (synWa (Wff.classMem (Class.cv (nb068AlphaDummy180 f))
              (synCplc (Class.cv (nb068AlphaDummy177 f)) (synC1c)))
            (Wff.classMem (Class.cv (nb068AlphaDummy177 f)) (synCnnc)))) (synWa
          (Wff.classMem (Class.cv (nb068AlphaDummy180 f))
            (Class.cv (nb068AlphaDummy177 f)))
          (Wff.neg (Wff.classMem (Class.cv (nb068AlphaDummy177 f)) (synCnnc))))) :=
  (TAlphaWff.imp (TAlphaWff.neg (TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cab
            (TAlphaWff.ex (TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cv
                    (TAlphaVar.there
                      (show (nb068AlphaDummy175) ≠ (nb068AlphaDummy182) from (by
                          unfold nb068AlphaDummy182;
                          with_reducible
                            exact
                              (Nat.ne_of_lt
                                (mem_lt_freshVar (nb068_support_mem_0174) 1))))
                      (show (nb068AlphaDummy177 f) ≠ (nb068AlphaDummy185 f) from (by
                          unfold nb068AlphaDummy185;
                          with_reducible
                            exact
                              (Nat.ne_of_lt
                                (mem_lt_freshVar (nb068_support_mem_0175 f) 1))))
                      (TAlphaVar.there
                        (show (nb068AlphaDummy175) ≠ (nb068AlphaDummy181) from (by
                            unfold nb068AlphaDummy181;
                            with_reducible
                              exact
                                (Nat.ne_of_lt
                                  (mem_lt_freshVar (nb068_support_mem_0174) 0))))
                        (show (nb068AlphaDummy177 f) ≠ (nb068AlphaDummy184 f) from (by
                            unfold nb068AlphaDummy184;
                            with_reducible
                              exact
                                (Nat.ne_of_lt
                                  (mem_lt_freshVar (nb068_support_mem_0175 f) 0))))
                        (TAlphaVar.there
                          (show (nb068AlphaDummy175) ≠ (nb068AlphaDummy179) from (by
                              unfold nb068AlphaDummy179;
                              with_reducible
                                exact
                                  (Nat.ne_of_lt
                                    (mem_lt_freshVar (nb068_support_mem_0172) 0))))
                          (show (nb068AlphaDummy177 f) ≠ (nb068AlphaDummy180 f) from (by
                              unfold nb068AlphaDummy180;
                              with_reducible
                                exact
                                  (Nat.ne_of_lt
                                    (mem_lt_freshVar (nb068_support_mem_0173 f) 0))))
                          (TAlphaVar.here _ _ _)))))) (TAlphaWff.ex (TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                      (TAlphaClass.reflOfClosed
                        [((nb068AlphaDummy183), (nb068AlphaDummy186 f)),
                          ((nb068AlphaDummy182), (nb068AlphaDummy185 f)),
                          ((nb068AlphaDummy181), (nb068AlphaDummy184 f)),
                          ((nb068AlphaDummy179), (nb068AlphaDummy180 f)),
                          ((nb068AlphaDummy175), (nb068AlphaDummy177 f)),
                          ((nb068AlphaDummy176), (nb068AlphaDummy178 f)),
                          ((nb068AlphaDummy201), (nb068AlphaDummy202 f)),
                          ((nb068AlphaDummy199), (nb068AlphaDummy200 f)),
                          ((nb068AlphaDummy168), (nb068AlphaDummy170 f)),
                          ((nb068AlphaDummy167), (nb068AlphaDummy169 f)),
                          ((nb068AlphaDummy197), (nb068AlphaDummy198 f)),
                          ((nb068AlphaDummy171), (nb068AlphaDummy172 f)),
                          ((nb068AlphaDummy126), (nb068AlphaDummy128 f)),
                          ((nb068AlphaDummy125), (nb068AlphaDummy127 f)),
                          ((nb068AlphaDummy129), (nb068AlphaDummy130 f)),
                          ((nb068AlphaDummy047), (nb068AlphaDummy050 f)),
                          ((nb068AlphaDummy046), (nb068AlphaDummy049 f)),
                          ((nb068AlphaDummy045), (nb068AlphaDummy048 f)),
                          ((nb068AlphaDummy051), (nb068AlphaDummy052 f)),
                          ((nb068AlphaDummy043), (nb068AlphaDummy044 f)),
                          ((nb068AlphaDummy041), (nb068AlphaDummy042 f)),
                          ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
                          ((nb068AlphaDummy001), x),
                          ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
                        (synC1c) (by simp only [fv_syn_c1c])))
                    (TAlphaWff.neg (nb068SplitAlpha0022 x y f)))))))) (TAlphaWff.classMem
          (TAlphaClass.cv (TAlphaVar.there
              (show (nb068AlphaDummy175) ≠ (nb068AlphaDummy179) from (by
                  unfold nb068AlphaDummy179;
                  with_reducible
                    exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0172) 0))))
              (show (nb068AlphaDummy177 f) ≠ (nb068AlphaDummy180 f) from (by
                  unfold nb068AlphaDummy180;
                  with_reducible
                    exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0173 f) 0))))
              (TAlphaVar.here _ _ _))) (TAlphaClass.reflOfClosed
            [((nb068AlphaDummy179), (nb068AlphaDummy180 f)),
              ((nb068AlphaDummy175), (nb068AlphaDummy177 f)),
              ((nb068AlphaDummy176), (nb068AlphaDummy178 f)),
              ((nb068AlphaDummy201), (nb068AlphaDummy202 f)),
              ((nb068AlphaDummy199), (nb068AlphaDummy200 f)),
              ((nb068AlphaDummy168), (nb068AlphaDummy170 f)),
              ((nb068AlphaDummy167), (nb068AlphaDummy169 f)),
              ((nb068AlphaDummy197), (nb068AlphaDummy198 f)),
              ((nb068AlphaDummy171), (nb068AlphaDummy172 f)),
              ((nb068AlphaDummy126), (nb068AlphaDummy128 f)),
              ((nb068AlphaDummy125), (nb068AlphaDummy127 f)),
              ((nb068AlphaDummy129), (nb068AlphaDummy130 f)),
              ((nb068AlphaDummy047), (nb068AlphaDummy050 f)),
              ((nb068AlphaDummy046), (nb068AlphaDummy049 f)),
              ((nb068AlphaDummy045), (nb068AlphaDummy048 f)),
              ((nb068AlphaDummy051), (nb068AlphaDummy052 f)),
              ((nb068AlphaDummy043), (nb068AlphaDummy044 f)),
              ((nb068AlphaDummy041), (nb068AlphaDummy042 f)),
              ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
              ((nb068AlphaDummy001), x),
              ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
            (synCnnc) (by simp only [fv_syn_cnnc]))))) (TAlphaWff.conj
      (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cv
          (TAlphaVar.there (show (nb068AlphaDummy175) ≠ (nb068AlphaDummy179) from (by
                unfold nb068AlphaDummy179;
                with_reducible
                  exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0172) 0))))
            (show (nb068AlphaDummy177 f) ≠ (nb068AlphaDummy180 f) from (by
                unfold nb068AlphaDummy180;
                with_reducible
                  exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0173 f) 0))))
            (TAlphaVar.here _ _ _)))) (TAlphaWff.neg (TAlphaWff.classMem (TAlphaClass.cv
            (TAlphaVar.there (show (nb068AlphaDummy175) ≠ (nb068AlphaDummy179) from (by
                  unfold nb068AlphaDummy179;
                  with_reducible
                    exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0172) 0))))
              (show (nb068AlphaDummy177 f) ≠ (nb068AlphaDummy180 f) from (by
                  unfold nb068AlphaDummy180;
                  with_reducible
                    exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0173 f) 0))))
              (TAlphaVar.here _ _ _))) (TAlphaClass.reflOfClosed
            [((nb068AlphaDummy179), (nb068AlphaDummy180 f)),
              ((nb068AlphaDummy175), (nb068AlphaDummy177 f)),
              ((nb068AlphaDummy176), (nb068AlphaDummy178 f)),
              ((nb068AlphaDummy201), (nb068AlphaDummy202 f)),
              ((nb068AlphaDummy199), (nb068AlphaDummy200 f)),
              ((nb068AlphaDummy168), (nb068AlphaDummy170 f)),
              ((nb068AlphaDummy167), (nb068AlphaDummy169 f)),
              ((nb068AlphaDummy197), (nb068AlphaDummy198 f)),
              ((nb068AlphaDummy171), (nb068AlphaDummy172 f)),
              ((nb068AlphaDummy126), (nb068AlphaDummy128 f)),
              ((nb068AlphaDummy125), (nb068AlphaDummy127 f)),
              ((nb068AlphaDummy129), (nb068AlphaDummy130 f)),
              ((nb068AlphaDummy047), (nb068AlphaDummy050 f)),
              ((nb068AlphaDummy046), (nb068AlphaDummy049 f)),
              ((nb068AlphaDummy045), (nb068AlphaDummy048 f)),
              ((nb068AlphaDummy051), (nb068AlphaDummy052 f)),
              ((nb068AlphaDummy043), (nb068AlphaDummy044 f)),
              ((nb068AlphaDummy041), (nb068AlphaDummy042 f)),
              ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
              ((nb068AlphaDummy001), x),
              ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
            (synCnnc) (by simp only [fv_syn_cnnc]))))))

theorem nb068_alphaDummy_125_ne_168 : nb068AlphaDummy125 ≠ nb068AlphaDummy168 := by
  unfold nb068AlphaDummy168
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0192 1)

theorem nb068_alphaDummy_127_ne_170 (f : Var) :
    (nb068AlphaDummy127 f) ≠ (nb068AlphaDummy170 f) := by
  unfold nb068AlphaDummy170
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0194 f) 1)

theorem nb068_alphaDummy_125_ne_167 : nb068AlphaDummy125 ≠ nb068AlphaDummy167 := by
  unfold nb068AlphaDummy167
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0192 0)

theorem nb068_alphaDummy_127_ne_169 (f : Var) :
    (nb068AlphaDummy127 f) ≠ (nb068AlphaDummy169 f) := by
  unfold nb068AlphaDummy169
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0194 f) 0)

theorem nb068_alphaDummy_125_ne_197 : nb068AlphaDummy125 ≠ nb068AlphaDummy197 := by
  unfold nb068AlphaDummy197
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0196 0)

theorem nb068_alphaDummy_127_ne_198 (f : Var) :
    (nb068AlphaDummy127 f) ≠ (nb068AlphaDummy198 f) := by
  unfold nb068AlphaDummy198
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0197 f) 0)

theorem nb068_alphaDummy_125_ne_171 : nb068AlphaDummy125 ≠ nb068AlphaDummy171 := by
  unfold nb068AlphaDummy171
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0193 0)

theorem nb068_alphaDummy_127_ne_172 (f : Var) :
    (nb068AlphaDummy127 f) ≠ (nb068AlphaDummy172 f) := by
  unfold nb068AlphaDummy172
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0195 f) 0)

theorem nb068_alphaDummy_168_ne_175 : nb068AlphaDummy168 ≠ nb068AlphaDummy175 := by
  unfold nb068AlphaDummy175
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0170 0)

theorem nb068_alphaDummy_170_ne_177 (f : Var) :
    (nb068AlphaDummy170 f) ≠ (nb068AlphaDummy177 f) := by
  unfold nb068AlphaDummy177
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0171 f) 0)

theorem nb068_alphaDummy_168_ne_176 : nb068AlphaDummy168 ≠ nb068AlphaDummy176 := by
  unfold nb068AlphaDummy176
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0170 1)

theorem nb068_alphaDummy_170_ne_178 (f : Var) :
    (nb068AlphaDummy170 f) ≠ (nb068AlphaDummy178 f) := by
  unfold nb068AlphaDummy178
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0171 f) 1)

theorem nb068_alphaDummy_168_ne_201 : nb068AlphaDummy168 ≠ nb068AlphaDummy201 := by
  unfold nb068AlphaDummy201
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0200 0)

theorem nb068_alphaDummy_170_ne_202 (f : Var) :
    (nb068AlphaDummy170 f) ≠ (nb068AlphaDummy202 f) := by
  unfold nb068AlphaDummy202
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0201 f) 0)

theorem nb068_alphaDummy_168_ne_199 : nb068AlphaDummy168 ≠ nb068AlphaDummy199 := by
  unfold nb068AlphaDummy199
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0198 0)

theorem nb068_alphaDummy_170_ne_200 (f : Var) :
    (nb068AlphaDummy170 f) ≠ (nb068AlphaDummy200 f) := by
  unfold nb068AlphaDummy200
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0199 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0024`. -/
@[expose]
noncomputable def nb068SplitAlpha0024 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy167), (nb068AlphaDummy169 f)),
        ((nb068AlphaDummy197), (nb068AlphaDummy198 f)),
        ((nb068AlphaDummy171), (nb068AlphaDummy172 f)),
        ((nb068AlphaDummy126), (nb068AlphaDummy128 f)),
        ((nb068AlphaDummy125), (nb068AlphaDummy127 f)),
        ((nb068AlphaDummy129), (nb068AlphaDummy130 f)),
        ((nb068AlphaDummy047), (nb068AlphaDummy050 f)),
        ((nb068AlphaDummy046), (nb068AlphaDummy049 f)),
        ((nb068AlphaDummy045), (nb068AlphaDummy048 f)),
        ((nb068AlphaDummy051), (nb068AlphaDummy052 f)),
        ((nb068AlphaDummy043), (nb068AlphaDummy044 f)),
        ((nb068AlphaDummy041), (nb068AlphaDummy042 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.neg (Wff.all (nb068AlphaDummy168) (Wff.neg (synWa
              (Wff.classMem (Class.cv (nb068AlphaDummy168))
                (Class.cv (nb068AlphaDummy125)))
              (Wff.classEq (Class.cv (nb068AlphaDummy167))
                (synCun (synCphi (Class.cv (nb068AlphaDummy168))) (synCsn (synC0c))))))))
      (Wff.neg (Wff.all (nb068AlphaDummy170 f) (Wff.neg (synWa
              (Wff.classMem (Class.cv (nb068AlphaDummy170 f))
                (Class.cv (nb068AlphaDummy127 f)))
              (Wff.classEq (Class.cv (nb068AlphaDummy169 f))
                (synCun (synCphi (Class.cv (nb068AlphaDummy170 f)))
                  (synCsn (synC0c)))))))) :=
  TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_125_ne_168 (nb068_alphaDummy_127_ne_170 f) <|
      TAlphaVar.there nb068_alphaDummy_125_ne_167 (nb068_alphaDummy_127_ne_169 f) <|
      TAlphaVar.there nb068_alphaDummy_125_ne_197 (nb068_alphaDummy_127_ne_198 f) <|
      TAlphaVar.there nb068_alphaDummy_125_ne_171 (nb068_alphaDummy_127_ne_172 f) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy000))).fv) (by decide))
        (freshVar_injective (((Class.cv f)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy126))).fv ∪ ((Class.cv
            (nb068AlphaDummy125))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy128 f))).fv ∪ ((Class.cv (nb068AlphaDummy127
            f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb068_alphaDummy_168_ne_175 (nb068_alphaDummy_170_ne_177 f) <|
          TAlphaVar.there nb068_alphaDummy_168_ne_176 (nb068_alphaDummy_170_ne_178 f) <|
          TAlphaVar.there nb068_alphaDummy_168_ne_201 (nb068_alphaDummy_170_ne_202 f) <|
          TAlphaVar.there nb068_alphaDummy_168_ne_199 (nb068_alphaDummy_170_ne_200 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb068AlphaDummy168))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb068AlphaDummy170 f))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab (nb068SplitAlpha0023 x y f)) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])

theorem nb068_alphaDummy_126_ne_168 : nb068AlphaDummy126 ≠ nb068AlphaDummy168 := by
  unfold nb068AlphaDummy168
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0164 1)

theorem nb068_alphaDummy_128_ne_170 (f : Var) :
    (nb068AlphaDummy128 f) ≠ (nb068AlphaDummy170 f) := by
  unfold nb068AlphaDummy170
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0166 f) 1)

theorem nb068_alphaDummy_126_ne_167 : nb068AlphaDummy126 ≠ nb068AlphaDummy167 := by
  unfold nb068AlphaDummy167
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0164 0)

theorem nb068_alphaDummy_128_ne_169 (f : Var) :
    (nb068AlphaDummy128 f) ≠ (nb068AlphaDummy169 f) := by
  unfold nb068AlphaDummy169
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0166 f) 0)

theorem nb068_alphaDummy_126_ne_173 : nb068AlphaDummy126 ≠ nb068AlphaDummy173 := by
  unfold nb068AlphaDummy173
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0168 0)

theorem nb068_alphaDummy_128_ne_174 (f : Var) :
    (nb068AlphaDummy128 f) ≠ (nb068AlphaDummy174 f) := by
  unfold nb068AlphaDummy174
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0169 f) 0)

theorem nb068_alphaDummy_126_ne_171 : nb068AlphaDummy126 ≠ nb068AlphaDummy171 := by
  unfold nb068AlphaDummy171
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0165 0)

theorem nb068_alphaDummy_128_ne_172 (f : Var) :
    (nb068AlphaDummy128 f) ≠ (nb068AlphaDummy172 f) := by
  unfold nb068AlphaDummy172
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0167 f) 0)

theorem nb068_alphaDummy_000_ne_126 : nb068AlphaDummy000 ≠ nb068AlphaDummy126 := by
  unfold nb068AlphaDummy126
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0212 1)

theorem nb068_alphaDummy_f_ne_128 (f : Var) : f ≠ (nb068AlphaDummy128 f) := by
  unfold nb068AlphaDummy128
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0213 f) 1)

theorem nb068_alphaDummy_000_ne_125 : nb068AlphaDummy000 ≠ nb068AlphaDummy125 := by
  unfold nb068AlphaDummy125
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0212 0)

theorem nb068_alphaDummy_f_ne_127 (f : Var) : f ≠ (nb068AlphaDummy127 f) := by
  unfold nb068AlphaDummy127
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0213 f) 0)

theorem nb068_alphaDummy_000_ne_129 : nb068AlphaDummy000 ≠ nb068AlphaDummy129 := by
  unfold nb068AlphaDummy129
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0210 0)

theorem nb068_alphaDummy_f_ne_130 (f : Var) : f ≠ (nb068AlphaDummy130 f) := by
  unfold nb068AlphaDummy130
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0211 f) 0)

theorem nb068_alphaDummy_000_ne_047 : nb068AlphaDummy000 ≠ nb068AlphaDummy047 := by
  unfold nb068AlphaDummy047
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0206 2)

theorem nb068_alphaDummy_f_ne_050 (f : Var) : f ≠ (nb068AlphaDummy050 f) := by
  unfold nb068AlphaDummy050
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0208 f) 2)

theorem nb068_alphaDummy_000_ne_046 : nb068AlphaDummy000 ≠ nb068AlphaDummy046 := by
  unfold nb068AlphaDummy046
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0206 1)

theorem nb068_alphaDummy_f_ne_049 (f : Var) : f ≠ (nb068AlphaDummy049 f) := by
  unfold nb068AlphaDummy049
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0208 f) 1)

theorem nb068_alphaDummy_000_ne_045 : nb068AlphaDummy000 ≠ nb068AlphaDummy045 := by
  unfold nb068AlphaDummy045
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0206 0)

theorem nb068_alphaDummy_f_ne_048 (f : Var) : f ≠ (nb068AlphaDummy048 f) := by
  unfold nb068AlphaDummy048
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0208 f) 0)

theorem nb068_alphaDummy_000_ne_051 : nb068AlphaDummy000 ≠ nb068AlphaDummy051 := by
  unfold nb068AlphaDummy051
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0207 0)

theorem nb068_alphaDummy_f_ne_052 (f : Var) : f ≠ (nb068AlphaDummy052 f) := by
  unfold nb068AlphaDummy052
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0209 f) 0)

theorem nb068_alphaDummy_000_ne_043 : nb068AlphaDummy000 ≠ nb068AlphaDummy043 := by
  unfold nb068AlphaDummy043
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0204 0)

theorem nb068_alphaDummy_f_ne_044 (f : Var) : f ≠ (nb068AlphaDummy044 f) := by
  unfold nb068AlphaDummy044
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0205 f) 0)

theorem nb068_alphaDummy_000_ne_041 : nb068AlphaDummy000 ≠ nb068AlphaDummy041 := by
  unfold nb068AlphaDummy041
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0202 0)

theorem nb068_alphaDummy_f_ne_042 (f : Var) : f ≠ (nb068AlphaDummy042 f) := by
  unfold nb068AlphaDummy042
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0203 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0025`. -/
@[expose]
noncomputable def nb068SplitAlpha0025 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy126), (nb068AlphaDummy128 f)),
        ((nb068AlphaDummy125), (nb068AlphaDummy127 f)),
        ((nb068AlphaDummy129), (nb068AlphaDummy130 f)),
        ((nb068AlphaDummy047), (nb068AlphaDummy050 f)),
        ((nb068AlphaDummy046), (nb068AlphaDummy049 f)),
        ((nb068AlphaDummy045), (nb068AlphaDummy048 f)),
        ((nb068AlphaDummy051), (nb068AlphaDummy052 f)),
        ((nb068AlphaDummy043), (nb068AlphaDummy044 f)),
        ((nb068AlphaDummy041), (nb068AlphaDummy042 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.classMem
        (synCop (Class.cv (nb068AlphaDummy126)) (Class.cv (nb068AlphaDummy125)))
        (Class.cv (nb068AlphaDummy000)))
      (Wff.classMem (synCop (Class.cv (nb068AlphaDummy128 f))
          (Class.cv (nb068AlphaDummy127 f))) (Class.cv f)) :=
  TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb068_alphaDummy_126_ne_168 (nb068_alphaDummy_128_ne_170 f) <|
              TAlphaVar.there nb068_alphaDummy_126_ne_167 (nb068_alphaDummy_128_ne_169 f) <|
              TAlphaVar.there nb068_alphaDummy_126_ne_173 (nb068_alphaDummy_128_ne_174 f) <|
              TAlphaVar.there nb068_alphaDummy_126_ne_171 (nb068_alphaDummy_128_ne_172 f) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb068AlphaDummy126))).fv ∪ ((Class.cv
                    (nb068AlphaDummy125))).fv) (by decide))
                (freshVar_injective (((Class.cv (nb068AlphaDummy128 f))).fv ∪ ((Class.cv
                    (nb068AlphaDummy127 f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.cab <| TAlphaWff.ex <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb068_alphaDummy_168_ne_175 (nb068_alphaDummy_170_ne_177 f) <|
              TAlphaVar.there nb068_alphaDummy_168_ne_176 (nb068_alphaDummy_170_ne_178 f) <|
              TAlphaVar.here _ _ _)
            (nb068SplitAlpha0021 x y f)) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.cab (nb068SplitAlpha0024 x y f)) <| TAlphaClass.cv <|
  TAlphaVar.there nb068_alphaDummy_000_ne_126 (nb068_alphaDummy_f_ne_128 f) <|
  TAlphaVar.there nb068_alphaDummy_000_ne_125 (nb068_alphaDummy_f_ne_127 f) <|
  TAlphaVar.there nb068_alphaDummy_000_ne_129 (nb068_alphaDummy_f_ne_130 f) <|
  TAlphaVar.there nb068_alphaDummy_000_ne_047 (nb068_alphaDummy_f_ne_050 f) <|
  TAlphaVar.there nb068_alphaDummy_000_ne_046 (nb068_alphaDummy_f_ne_049 f) <|
  TAlphaVar.there nb068_alphaDummy_000_ne_045 (nb068_alphaDummy_f_ne_048 f) <|
  TAlphaVar.there nb068_alphaDummy_000_ne_051 (nb068_alphaDummy_f_ne_052 f) <|
  TAlphaVar.there nb068_alphaDummy_000_ne_043 (nb068_alphaDummy_f_ne_044 f) <|
  TAlphaVar.there nb068_alphaDummy_000_ne_041 (nb068_alphaDummy_f_ne_042 f) (TAlphaVar.here _ _ _)

theorem nb068_alphaDummy_126_ne_129 : nb068AlphaDummy126 ≠ nb068AlphaDummy129 := by
  unfold nb068AlphaDummy129
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0124 0)

theorem nb068_alphaDummy_128_ne_130 (f : Var) :
    (nb068AlphaDummy128 f) ≠ (nb068AlphaDummy130 f) := by
  unfold nb068AlphaDummy130
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0125 f) 0)

theorem nb068_alphaDummy_125_ne_129 : nb068AlphaDummy125 ≠ nb068AlphaDummy129 := by
  unfold nb068AlphaDummy129
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0122 0)

theorem nb068_alphaDummy_127_ne_130 (f : Var) :
    (nb068AlphaDummy127 f) ≠ (nb068AlphaDummy130 f) := by
  unfold nb068AlphaDummy130
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0123 f) 0)

theorem nb068_alphaDummy_125_ne_132 : nb068AlphaDummy125 ≠ nb068AlphaDummy132 := by
  unfold nb068AlphaDummy132
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0126 1)

theorem nb068_alphaDummy_127_ne_134 (f : Var) :
    (nb068AlphaDummy127 f) ≠ (nb068AlphaDummy134 f) := by
  unfold nb068AlphaDummy134
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0128 f) 1)

theorem nb068_alphaDummy_125_ne_131 : nb068AlphaDummy125 ≠ nb068AlphaDummy131 := by
  unfold nb068AlphaDummy131
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0126 0)

theorem nb068_alphaDummy_127_ne_133 (f : Var) :
    (nb068AlphaDummy127 f) ≠ (nb068AlphaDummy133 f) := by
  unfold nb068AlphaDummy133
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0128 f) 0)

theorem nb068_alphaDummy_125_ne_137 : nb068AlphaDummy125 ≠ nb068AlphaDummy137 := by
  unfold nb068AlphaDummy137
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0130 0)

theorem nb068_alphaDummy_127_ne_138 (f : Var) :
    (nb068AlphaDummy127 f) ≠ (nb068AlphaDummy138 f) := by
  unfold nb068AlphaDummy138
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0131 f) 0)

theorem nb068_alphaDummy_125_ne_135 : nb068AlphaDummy125 ≠ nb068AlphaDummy135 := by
  unfold nb068AlphaDummy135
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0127 0)

theorem nb068_alphaDummy_127_ne_136 (f : Var) :
    (nb068AlphaDummy127 f) ≠ (nb068AlphaDummy136 f) := by
  unfold nb068AlphaDummy136
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0129 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0026`. -/
@[expose]
noncomputable def nb068SplitAlpha0026 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy125), (nb068AlphaDummy127 f)),
        ((nb068AlphaDummy129), (nb068AlphaDummy130 f)),
        ((nb068AlphaDummy047), (nb068AlphaDummy050 f)),
        ((nb068AlphaDummy046), (nb068AlphaDummy049 f)),
        ((nb068AlphaDummy045), (nb068AlphaDummy048 f)),
        ((nb068AlphaDummy051), (nb068AlphaDummy052 f)),
        ((nb068AlphaDummy043), (nb068AlphaDummy044 f)),
        ((nb068AlphaDummy041), (nb068AlphaDummy042 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.all (nb068AlphaDummy126) (Wff.neg (synWa
            (Wff.classEq (Class.cv (nb068AlphaDummy129))
              (synCop (Class.cv (nb068AlphaDummy125)) (Class.cv (nb068AlphaDummy126))))
            (synWbr (Class.cv (nb068AlphaDummy126)) (Class.cv (nb068AlphaDummy000))
              (Class.cv (nb068AlphaDummy125))))))
      (Wff.all (nb068AlphaDummy128 f) (Wff.neg (synWa
            (Wff.classEq (Class.cv (nb068AlphaDummy130 f))
              (synCop (Class.cv (nb068AlphaDummy127 f))
                (Class.cv (nb068AlphaDummy128 f))))
            (synWbr (Class.cv (nb068AlphaDummy128 f)) (Class.cv f)
              (Class.cv (nb068AlphaDummy127 f)))))) :=
  TAlphaWff.all <| TAlphaWff.neg <|
  TAlphaWff.conj
    (TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there (Ne.symm nb068_alphaDummy_126_ne_129)
            (Ne.symm (nb068_alphaDummy_128_ne_130 f)) <| TAlphaVar.there
            (Ne.symm nb068_alphaDummy_125_ne_129) (Ne.symm (nb068_alphaDummy_127_ne_130 f)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb068_alphaDummy_125_ne_132 (nb068_alphaDummy_127_ne_134 f) <|
              TAlphaVar.there nb068_alphaDummy_125_ne_131 (nb068_alphaDummy_127_ne_133 f) <|
              TAlphaVar.there nb068_alphaDummy_125_ne_137 (nb068_alphaDummy_127_ne_138 f) <|
              TAlphaVar.there nb068_alphaDummy_125_ne_135 (nb068_alphaDummy_127_ne_136 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb068AlphaDummy000))).fv) (by decide))
                (freshVar_injective (((Class.cv f)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb068AlphaDummy125))).fv ∪ ((Class.cv
                    (nb068AlphaDummy126))).fv) (by decide))
                (freshVar_injective (((Class.cv (nb068AlphaDummy127 f))).fv ∪ ((Class.cv
                    (nb068AlphaDummy128 f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.cab <| TAlphaWff.ex <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb068_alphaDummy_132_ne_139 (nb068_alphaDummy_134_ne_141 f) <|
              TAlphaVar.there nb068_alphaDummy_132_ne_140 (nb068_alphaDummy_134_ne_142 f) <|
              TAlphaVar.here _ _ _)
            (nb068SplitAlpha0016 x y f)) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg (TAlphaWff.neg (nb068SplitAlpha0019 x y f)))
    (nb068SplitAlpha0025 x y f)


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C068C001Part022`. -/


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

theorem nb068_alphaDummy_218_ne_225 : nb068AlphaDummy218 ≠ nb068AlphaDummy225 := by
  unfold nb068AlphaDummy225
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0228 0)

theorem nb068_alphaDummy_221_ne_226 (f : Var) :
    (nb068AlphaDummy221 f) ≠ (nb068AlphaDummy226 f) := by
  unfold nb068AlphaDummy226
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0229 f) 0)

theorem nb068_alphaDummy_218_ne_223 : nb068AlphaDummy218 ≠ nb068AlphaDummy223 := by
  unfold nb068AlphaDummy223
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0226 0)

theorem nb068_alphaDummy_221_ne_224 (f : Var) :
    (nb068AlphaDummy221 f) ≠ (nb068AlphaDummy224 f) := by
  unfold nb068AlphaDummy224
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0227 f) 0)

theorem nb068_alphaDummy_219_ne_225 : nb068AlphaDummy219 ≠ nb068AlphaDummy225 := by
  unfold nb068AlphaDummy225
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0232 0)

theorem nb068_alphaDummy_222_ne_226 (f : Var) :
    (nb068AlphaDummy222 f) ≠ (nb068AlphaDummy226 f) := by
  unfold nb068AlphaDummy226
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0233 f) 0)

theorem nb068_alphaDummy_219_ne_223 : nb068AlphaDummy219 ≠ nb068AlphaDummy223 := by
  unfold nb068AlphaDummy223
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0230 0)

theorem nb068_alphaDummy_222_ne_224 (f : Var) :
    (nb068AlphaDummy222 f) ≠ (nb068AlphaDummy224 f) := by
  unfold nb068AlphaDummy224
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0231 f) 0)

theorem nb068_alphaDummy_218_ne_229 : nb068AlphaDummy218 ≠ nb068AlphaDummy229 := by
  unfold nb068AlphaDummy229
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0236 0)

theorem nb068_alphaDummy_221_ne_230 (f : Var) :
    (nb068AlphaDummy221 f) ≠ (nb068AlphaDummy230 f) := by
  unfold nb068AlphaDummy230
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0237 f) 0)

theorem nb068_alphaDummy_218_ne_227 : nb068AlphaDummy218 ≠ nb068AlphaDummy227 := by
  unfold nb068AlphaDummy227
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0234 0)

theorem nb068_alphaDummy_221_ne_228 (f : Var) :
    (nb068AlphaDummy221 f) ≠ (nb068AlphaDummy228 f) := by
  unfold nb068AlphaDummy228
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0235 f) 0)

theorem nb068_alphaDummy_219_ne_231 : nb068AlphaDummy219 ≠ nb068AlphaDummy231 := by
  unfold nb068AlphaDummy231
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0240 0)

theorem nb068_alphaDummy_222_ne_232 (f : Var) :
    (nb068AlphaDummy222 f) ≠ (nb068AlphaDummy232 f) := by
  unfold nb068AlphaDummy232
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0241 f) 0)

theorem nb068_alphaDummy_219_ne_227 : nb068AlphaDummy219 ≠ nb068AlphaDummy227 := by
  unfold nb068AlphaDummy227
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0238 0)

theorem nb068_alphaDummy_222_ne_228 (f : Var) :
    (nb068AlphaDummy222 f) ≠ (nb068AlphaDummy228 f) := by
  unfold nb068AlphaDummy228
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0239 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0027`. -/
@[expose]
noncomputable def nb068SplitAlpha0027 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy219), (nb068AlphaDummy222 f)),
        ((nb068AlphaDummy218), (nb068AlphaDummy221 f)),
        ((nb068AlphaDummy217), (nb068AlphaDummy220 f)),
        ((nb068AlphaDummy215), (nb068AlphaDummy216 f)),
        ((nb068AlphaDummy211), (nb068AlphaDummy213 f)),
        ((nb068AlphaDummy212), (nb068AlphaDummy214 f)),
        ((nb068AlphaDummy204), (nb068AlphaDummy206 f)),
        ((nb068AlphaDummy203), (nb068AlphaDummy205 f)),
        ((nb068AlphaDummy209), (nb068AlphaDummy210 f)),
        ((nb068AlphaDummy207), (nb068AlphaDummy208 f)),
        ((nb068AlphaDummy047), (nb068AlphaDummy050 f)),
        ((nb068AlphaDummy046), (nb068AlphaDummy049 f)),
        ((nb068AlphaDummy045), (nb068AlphaDummy048 f)),
        ((nb068AlphaDummy051), (nb068AlphaDummy052 f)),
        ((nb068AlphaDummy043), (nb068AlphaDummy044 f)),
        ((nb068AlphaDummy041), (nb068AlphaDummy042 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classEq
          (synCin (Class.cv (nb068AlphaDummy218)) (Class.cv (nb068AlphaDummy219)))
          (synC0)) (Wff.neg (Wff.classEq (Class.cv (nb068AlphaDummy217))
            (synCun (Class.cv (nb068AlphaDummy218)) (Class.cv (nb068AlphaDummy219))))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (nb068AlphaDummy221 f))
            (Class.cv (nb068AlphaDummy222 f))) (synC0)) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy220 f))
            (synCun (Class.cv (nb068AlphaDummy221 f))
              (Class.cv (nb068AlphaDummy222 f)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb068_alphaDummy_218_ne_225 (nb068_alphaDummy_221_ne_226 f) <|
              TAlphaVar.there nb068_alphaDummy_218_ne_223 (nb068_alphaDummy_221_ne_224 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb068AlphaDummy211))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb068AlphaDummy213 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb068_alphaDummy_219_ne_225 (nb068_alphaDummy_222_ne_226 f) <|
          TAlphaVar.there nb068_alphaDummy_219_ne_223 (nb068_alphaDummy_222_ne_224 f) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
  TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy211))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy213 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy211))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy213 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_218_ne_229 (nb068_alphaDummy_221_ne_230 f) <|
      TAlphaVar.there nb068_alphaDummy_218_ne_227 (nb068_alphaDummy_221_ne_228 f) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy211))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy213 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
  TAlphaVar.there nb068_alphaDummy_219_ne_231 (nb068_alphaDummy_222_ne_232 f) <|
  TAlphaVar.there nb068_alphaDummy_219_ne_227 (nb068_alphaDummy_222_ne_228 f) (TAlphaVar.here _ _ _)

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0028`. -/
@[expose]
noncomputable def nb068SplitAlpha0028 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy211), (nb068AlphaDummy213 f)),
        ((nb068AlphaDummy212), (nb068AlphaDummy214 f)),
        ((nb068AlphaDummy204), (nb068AlphaDummy206 f)),
        ((nb068AlphaDummy203), (nb068AlphaDummy205 f)),
        ((nb068AlphaDummy209), (nb068AlphaDummy210 f)),
        ((nb068AlphaDummy207), (nb068AlphaDummy208 f)),
        ((nb068AlphaDummy047), (nb068AlphaDummy050 f)),
        ((nb068AlphaDummy046), (nb068AlphaDummy049 f)),
        ((nb068AlphaDummy045), (nb068AlphaDummy048 f)),
        ((nb068AlphaDummy051), (nb068AlphaDummy052 f)),
        ((nb068AlphaDummy043), (nb068AlphaDummy044 f)),
        ((nb068AlphaDummy041), (nb068AlphaDummy042 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy211))
          (Class.cv (nb068AlphaDummy204))) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy212))
            (synCif (Wff.classMem (Class.cv (nb068AlphaDummy211)) (synCnnc))
              (synCplc (Class.cv (nb068AlphaDummy211)) (synC1c))
              (Class.cv (nb068AlphaDummy211))))))
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy213 f))
          (Class.cv (nb068AlphaDummy206 f))) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy214 f))
            (synCif (Wff.classMem (Class.cv (nb068AlphaDummy213 f)) (synCnnc))
              (synCplc (Class.cv (nb068AlphaDummy213 f)) (synC1c))
              (Class.cv (nb068AlphaDummy213 f)))))) :=
  (TAlphaWff.imp (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cv
        (TAlphaVar.there (show (nb068AlphaDummy204) ≠ (nb068AlphaDummy211) from (by
              unfold nb068AlphaDummy211;
              with_reducible
                exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0220) 0))))
          (show (nb068AlphaDummy206 f) ≠ (nb068AlphaDummy213 f) from (by
              unfold nb068AlphaDummy213;
              with_reducible
                exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0221 f) 0))))
          (TAlphaVar.there (show (nb068AlphaDummy204) ≠ (nb068AlphaDummy212) from (by
                unfold nb068AlphaDummy212;
                with_reducible
                  exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0220) 1))))
            (show (nb068AlphaDummy206 f) ≠ (nb068AlphaDummy214 f) from (by
                unfold nb068AlphaDummy214;
                with_reducible
                  exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0221 f) 1))))
            (TAlphaVar.here _ _ _))))) (TAlphaWff.neg (TAlphaWff.classEq (TAlphaClass.cv
          (TAlphaVar.there
            (freshVar_injective (((Class.cv (nb068AlphaDummy204))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb068AlphaDummy206 f))).fv) (by decide))
            (TAlphaVar.here _ _ _))) (TAlphaClass.cab (TAlphaWff.imp (TAlphaWff.neg
              (TAlphaWff.conj (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                  (TAlphaClass.cab (TAlphaWff.ex (TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                          (TAlphaClass.cv (TAlphaVar.there
                              (show (nb068AlphaDummy211) ≠ (nb068AlphaDummy218) from (by
                                  unfold nb068AlphaDummy218;
                                  with_reducible
                                    exact
                                      (Nat.ne_of_lt
                                        (mem_lt_freshVar (nb068_support_mem_0224) 1))))
                              (show (nb068AlphaDummy213 f) ≠ (nb068AlphaDummy221 f) from
                                (by
                                  unfold nb068AlphaDummy221;
                                  with_reducible
                                    exact
                                      (Nat.ne_of_lt
                                        (mem_lt_freshVar (nb068_support_mem_0225 f) 1))))
                              (TAlphaVar.there
                                (show (nb068AlphaDummy211) ≠ (nb068AlphaDummy217) from (by
                                    unfold nb068AlphaDummy217;
                                    with_reducible
                                      exact
                                        (Nat.ne_of_lt
                                          (mem_lt_freshVar (nb068_support_mem_0224) 0)))) (show
                                  (nb068AlphaDummy213 f) ≠ (nb068AlphaDummy220 f) from (by
                                    unfold nb068AlphaDummy220;
                                    with_reducible
                                      exact
                                        (Nat.ne_of_lt
                                          (mem_lt_freshVar (nb068_support_mem_0225 f)
                                            0)))) (TAlphaVar.there
                                  (show (nb068AlphaDummy211) ≠ (nb068AlphaDummy215) from
                                    (by
                                      unfold nb068AlphaDummy215;
                                      with_reducible
                                        exact
                                          (Nat.ne_of_lt
                                            (mem_lt_freshVar (nb068_support_mem_0222)
                                              0)))) (show
                                    (nb068AlphaDummy213 f) ≠ (nb068AlphaDummy216 f) from
                                    (by
                                      unfold nb068AlphaDummy216;
                                      with_reducible
                                        exact
                                          (Nat.ne_of_lt
                                            (mem_lt_freshVar (nb068_support_mem_0223 f)
                                              0)))) (TAlphaVar.here _ _ _)))))) (TAlphaWff.ex
                          (TAlphaWff.conj
                            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                              (TAlphaClass.reflOfClosed
                                [((nb068AlphaDummy219), (nb068AlphaDummy222 f)),
                                  ((nb068AlphaDummy218), (nb068AlphaDummy221 f)),
                                  ((nb068AlphaDummy217), (nb068AlphaDummy220 f)),
                                  ((nb068AlphaDummy215), (nb068AlphaDummy216 f)),
                                  ((nb068AlphaDummy211), (nb068AlphaDummy213 f)),
                                  ((nb068AlphaDummy212), (nb068AlphaDummy214 f)),
                                  ((nb068AlphaDummy204), (nb068AlphaDummy206 f)),
                                  ((nb068AlphaDummy203), (nb068AlphaDummy205 f)),
                                  ((nb068AlphaDummy209), (nb068AlphaDummy210 f)),
                                  ((nb068AlphaDummy207), (nb068AlphaDummy208 f)),
                                  ((nb068AlphaDummy047), (nb068AlphaDummy050 f)),
                                  ((nb068AlphaDummy046), (nb068AlphaDummy049 f)),
                                  ((nb068AlphaDummy045), (nb068AlphaDummy048 f)),
                                  ((nb068AlphaDummy051), (nb068AlphaDummy052 f)),
                                  ((nb068AlphaDummy043), (nb068AlphaDummy044 f)),
                                  ((nb068AlphaDummy041), (nb068AlphaDummy042 f)),
                                  ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
                                  ((nb068AlphaDummy001), x), ((nb068AlphaDummy003),
                                    (nb068AlphaDummy004 x y f))]
                                (synC1c) (by simp only [fv_syn_c1c])))
                            (TAlphaWff.neg (nb068SplitAlpha0027 x y f))))))))
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.there
                      (show (nb068AlphaDummy211) ≠ (nb068AlphaDummy215) from (by
                          unfold nb068AlphaDummy215;
                          with_reducible
                            exact
                              (Nat.ne_of_lt
                                (mem_lt_freshVar (nb068_support_mem_0222) 0))))
                      (show (nb068AlphaDummy213 f) ≠ (nb068AlphaDummy216 f) from (by
                          unfold nb068AlphaDummy216;
                          with_reducible
                            exact
                              (Nat.ne_of_lt
                                (mem_lt_freshVar (nb068_support_mem_0223 f) 0))))
                      (TAlphaVar.here _ _ _))) (TAlphaClass.reflOfClosed
                    [((nb068AlphaDummy215), (nb068AlphaDummy216 f)),
                      ((nb068AlphaDummy211), (nb068AlphaDummy213 f)),
                      ((nb068AlphaDummy212), (nb068AlphaDummy214 f)),
                      ((nb068AlphaDummy204), (nb068AlphaDummy206 f)),
                      ((nb068AlphaDummy203), (nb068AlphaDummy205 f)),
                      ((nb068AlphaDummy209), (nb068AlphaDummy210 f)),
                      ((nb068AlphaDummy207), (nb068AlphaDummy208 f)),
                      ((nb068AlphaDummy047), (nb068AlphaDummy050 f)),
                      ((nb068AlphaDummy046), (nb068AlphaDummy049 f)),
                      ((nb068AlphaDummy045), (nb068AlphaDummy048 f)),
                      ((nb068AlphaDummy051), (nb068AlphaDummy052 f)),
                      ((nb068AlphaDummy043), (nb068AlphaDummy044 f)),
                      ((nb068AlphaDummy041), (nb068AlphaDummy042 f)),
                      ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
                      ((nb068AlphaDummy001), x),
                      ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
                    (synCnnc) (by simp only [fv_syn_cnnc]))))) (TAlphaWff.conj
              (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cv
                  (TAlphaVar.there (show (nb068AlphaDummy211) ≠ (nb068AlphaDummy215) from
                      (by
                        unfold nb068AlphaDummy215;
                        with_reducible
                          exact
                            (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0222) 0))))
                    (show (nb068AlphaDummy213 f) ≠ (nb068AlphaDummy216 f) from (by
                        unfold nb068AlphaDummy216;
                        with_reducible
                          exact
                            (Nat.ne_of_lt
                              (mem_lt_freshVar (nb068_support_mem_0223 f) 0))))
                    (TAlphaVar.here _ _ _)))) (TAlphaWff.neg (TAlphaWff.classMem (TAlphaClass.cv
                    (TAlphaVar.there
                      (show (nb068AlphaDummy211) ≠ (nb068AlphaDummy215) from (by
                          unfold nb068AlphaDummy215;
                          with_reducible
                            exact
                              (Nat.ne_of_lt
                                (mem_lt_freshVar (nb068_support_mem_0222) 0))))
                      (show (nb068AlphaDummy213 f) ≠ (nb068AlphaDummy216 f) from (by
                          unfold nb068AlphaDummy216;
                          with_reducible
                            exact
                              (Nat.ne_of_lt
                                (mem_lt_freshVar (nb068_support_mem_0223 f) 0))))
                      (TAlphaVar.here _ _ _))) (TAlphaClass.reflOfClosed
                    [((nb068AlphaDummy215), (nb068AlphaDummy216 f)),
                      ((nb068AlphaDummy211), (nb068AlphaDummy213 f)),
                      ((nb068AlphaDummy212), (nb068AlphaDummy214 f)),
                      ((nb068AlphaDummy204), (nb068AlphaDummy206 f)),
                      ((nb068AlphaDummy203), (nb068AlphaDummy205 f)),
                      ((nb068AlphaDummy209), (nb068AlphaDummy210 f)),
                      ((nb068AlphaDummy207), (nb068AlphaDummy208 f)),
                      ((nb068AlphaDummy047), (nb068AlphaDummy050 f)),
                      ((nb068AlphaDummy046), (nb068AlphaDummy049 f)),
                      ((nb068AlphaDummy045), (nb068AlphaDummy048 f)),
                      ((nb068AlphaDummy051), (nb068AlphaDummy052 f)),
                      ((nb068AlphaDummy043), (nb068AlphaDummy044 f)),
                      ((nb068AlphaDummy041), (nb068AlphaDummy042 f)),
                      ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
                      ((nb068AlphaDummy001), x),
                      ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
                    (synCnnc) (by simp only [fv_syn_cnnc]))))))))))

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0029`. -/
@[expose]
noncomputable def nb068SplitAlpha0029 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy219), (nb068AlphaDummy222 f)),
        ((nb068AlphaDummy218), (nb068AlphaDummy221 f)),
        ((nb068AlphaDummy217), (nb068AlphaDummy220 f)),
        ((nb068AlphaDummy215), (nb068AlphaDummy216 f)),
        ((nb068AlphaDummy211), (nb068AlphaDummy213 f)),
        ((nb068AlphaDummy212), (nb068AlphaDummy214 f)),
        ((nb068AlphaDummy237), (nb068AlphaDummy238 f)),
        ((nb068AlphaDummy235), (nb068AlphaDummy236 f)),
        ((nb068AlphaDummy204), (nb068AlphaDummy206 f)),
        ((nb068AlphaDummy203), (nb068AlphaDummy205 f)),
        ((nb068AlphaDummy233), (nb068AlphaDummy234 f)),
        ((nb068AlphaDummy207), (nb068AlphaDummy208 f)),
        ((nb068AlphaDummy047), (nb068AlphaDummy050 f)),
        ((nb068AlphaDummy046), (nb068AlphaDummy049 f)),
        ((nb068AlphaDummy045), (nb068AlphaDummy048 f)),
        ((nb068AlphaDummy051), (nb068AlphaDummy052 f)),
        ((nb068AlphaDummy043), (nb068AlphaDummy044 f)),
        ((nb068AlphaDummy041), (nb068AlphaDummy042 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classEq
          (synCin (Class.cv (nb068AlphaDummy218)) (Class.cv (nb068AlphaDummy219)))
          (synC0)) (Wff.neg (Wff.classEq (Class.cv (nb068AlphaDummy217))
            (synCun (Class.cv (nb068AlphaDummy218)) (Class.cv (nb068AlphaDummy219))))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (nb068AlphaDummy221 f))
            (Class.cv (nb068AlphaDummy222 f))) (synC0)) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy220 f))
            (synCun (Class.cv (nb068AlphaDummy221 f))
              (Class.cv (nb068AlphaDummy222 f)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb068_alphaDummy_218_ne_225 (nb068_alphaDummy_221_ne_226 f) <|
              TAlphaVar.there nb068_alphaDummy_218_ne_223 (nb068_alphaDummy_221_ne_224 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb068AlphaDummy211))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb068AlphaDummy213 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb068_alphaDummy_219_ne_225 (nb068_alphaDummy_222_ne_226 f) <|
          TAlphaVar.there nb068_alphaDummy_219_ne_223 (nb068_alphaDummy_222_ne_224 f) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
  TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy211))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy213 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy211))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy213 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_218_ne_229 (nb068_alphaDummy_221_ne_230 f) <|
      TAlphaVar.there nb068_alphaDummy_218_ne_227 (nb068_alphaDummy_221_ne_228 f) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy211))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy213 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
  TAlphaVar.there nb068_alphaDummy_219_ne_231 (nb068_alphaDummy_222_ne_232 f) <|
  TAlphaVar.there nb068_alphaDummy_219_ne_227 (nb068_alphaDummy_222_ne_228 f) (TAlphaVar.here _ _ _)

theorem nb068_alphaDummy_204_ne_211 : nb068AlphaDummy204 ≠ nb068AlphaDummy211 := by
  unfold nb068AlphaDummy211
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0220 0)

theorem nb068_alphaDummy_206_ne_213 (f : Var) :
    (nb068AlphaDummy206 f) ≠ (nb068AlphaDummy213 f) := by
  unfold nb068AlphaDummy213
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0221 f) 0)

theorem nb068_alphaDummy_204_ne_212 : nb068AlphaDummy204 ≠ nb068AlphaDummy212 := by
  unfold nb068AlphaDummy212
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0220 1)

theorem nb068_alphaDummy_206_ne_214 (f : Var) :
    (nb068AlphaDummy206 f) ≠ (nb068AlphaDummy214 f) := by
  unfold nb068AlphaDummy214
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0221 f) 1)

theorem nb068_alphaDummy_204_ne_237 : nb068AlphaDummy204 ≠ nb068AlphaDummy237 := by
  unfold nb068AlphaDummy237
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0250 0)

theorem nb068_alphaDummy_206_ne_238 (f : Var) :
    (nb068AlphaDummy206 f) ≠ (nb068AlphaDummy238 f) := by
  unfold nb068AlphaDummy238
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0251 f) 0)

theorem nb068_alphaDummy_204_ne_235 : nb068AlphaDummy204 ≠ nb068AlphaDummy235 := by
  unfold nb068AlphaDummy235
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0248 0)

theorem nb068_alphaDummy_206_ne_236 (f : Var) :
    (nb068AlphaDummy206 f) ≠ (nb068AlphaDummy236 f) := by
  unfold nb068AlphaDummy236
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0249 f) 0)

theorem nb068_alphaDummy_211_ne_218 : nb068AlphaDummy211 ≠ nb068AlphaDummy218 := by
  unfold nb068AlphaDummy218
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0224 1)

theorem nb068_alphaDummy_213_ne_221 (f : Var) :
    (nb068AlphaDummy213 f) ≠ (nb068AlphaDummy221 f) := by
  unfold nb068AlphaDummy221
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0225 f) 1)

theorem nb068_alphaDummy_211_ne_217 : nb068AlphaDummy211 ≠ nb068AlphaDummy217 := by
  unfold nb068AlphaDummy217
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0224 0)

theorem nb068_alphaDummy_213_ne_220 (f : Var) :
    (nb068AlphaDummy213 f) ≠ (nb068AlphaDummy220 f) := by
  unfold nb068AlphaDummy220
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0225 f) 0)

theorem nb068_alphaDummy_211_ne_215 : nb068AlphaDummy211 ≠ nb068AlphaDummy215 := by
  unfold nb068AlphaDummy215
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0222 0)

theorem nb068_alphaDummy_213_ne_216 (f : Var) :
    (nb068AlphaDummy213 f) ≠ (nb068AlphaDummy216 f) := by
  unfold nb068AlphaDummy216
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0223 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0030`. -/
@[expose]
noncomputable def nb068SplitAlpha0030 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy211), (nb068AlphaDummy213 f)),
        ((nb068AlphaDummy212), (nb068AlphaDummy214 f)),
        ((nb068AlphaDummy237), (nb068AlphaDummy238 f)),
        ((nb068AlphaDummy235), (nb068AlphaDummy236 f)),
        ((nb068AlphaDummy204), (nb068AlphaDummy206 f)),
        ((nb068AlphaDummy203), (nb068AlphaDummy205 f)),
        ((nb068AlphaDummy233), (nb068AlphaDummy234 f)),
        ((nb068AlphaDummy207), (nb068AlphaDummy208 f)),
        ((nb068AlphaDummy047), (nb068AlphaDummy050 f)),
        ((nb068AlphaDummy046), (nb068AlphaDummy049 f)),
        ((nb068AlphaDummy045), (nb068AlphaDummy048 f)),
        ((nb068AlphaDummy051), (nb068AlphaDummy052 f)),
        ((nb068AlphaDummy043), (nb068AlphaDummy044 f)),
        ((nb068AlphaDummy041), (nb068AlphaDummy042 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy211))
          (Class.cv (nb068AlphaDummy204))) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy212))
            (synCif (Wff.classMem (Class.cv (nb068AlphaDummy211)) (synCnnc))
              (synCplc (Class.cv (nb068AlphaDummy211)) (synC1c))
              (Class.cv (nb068AlphaDummy211))))))
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy213 f))
          (Class.cv (nb068AlphaDummy206 f))) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy214 f))
            (synCif (Wff.classMem (Class.cv (nb068AlphaDummy213 f)) (synCnnc))
              (synCplc (Class.cv (nb068AlphaDummy213 f)) (synC1c))
              (Class.cv (nb068AlphaDummy213 f)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_204_ne_211 (nb068_alphaDummy_206_ne_213 f) <|
      TAlphaVar.there nb068_alphaDummy_204_ne_212 (nb068_alphaDummy_206_ne_214 f) <|
      TAlphaVar.there nb068_alphaDummy_204_ne_237 (nb068_alphaDummy_206_ne_238 f) <|
      TAlphaVar.there nb068_alphaDummy_204_ne_235 (nb068_alphaDummy_206_ne_236 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy204))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy206 f))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb068_alphaDummy_211_ne_218 (nb068_alphaDummy_213_ne_221 f) <|
              TAlphaVar.there nb068_alphaDummy_211_ne_217 (nb068_alphaDummy_213_ne_220 f) <|
              TAlphaVar.there nb068_alphaDummy_211_ne_215 (nb068_alphaDummy_213_ne_216 f) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <|
          TAlphaWff.neg (nb068SplitAlpha0029 x y f)) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb068_alphaDummy_211_ne_215 (nb068_alphaDummy_213_ne_216 f) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_211_ne_215 (nb068_alphaDummy_213_ne_216 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_211_ne_215 (nb068_alphaDummy_213_ne_216 f) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
