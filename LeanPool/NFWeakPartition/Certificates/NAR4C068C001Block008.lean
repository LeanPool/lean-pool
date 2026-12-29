/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C068C001Block007

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C068C001Part028`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0052`. -/
@[expose]
noncomputable def nb068SplitAlpha0052 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy175), (nb068AlphaDummy177 f)),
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
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.classEq (Class.cv (nb068AlphaDummy176))
        (synCif (Wff.classMem (Class.cv (nb068AlphaDummy175)) (synCnnc))
          (synCplc (Class.cv (nb068AlphaDummy175)) (synC1c))
          (Class.cv (nb068AlphaDummy175))))
      (Wff.classEq (Class.cv (nb068AlphaDummy178 f))
        (synCif (Wff.classMem (Class.cv (nb068AlphaDummy177 f)) (synCnnc))
          (synCplc (Class.cv (nb068AlphaDummy177 f)) (synC1c))
          (Class.cv (nb068AlphaDummy177 f)))) :=
  (TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy168))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy170 f))).fv) (by decide))
        (TAlphaVar.here _ _ _))) (TAlphaClass.cab (TAlphaWff.imp (TAlphaWff.neg (TAlphaWff.conj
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
                              (show (nb068AlphaDummy177 f) ≠ (nb068AlphaDummy180 f) from
                                (by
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
                              ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
                              ((nb068AlphaDummy001), x),
                              ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
                            (synC1c) (by simp only [fv_syn_c1c])))
                        (TAlphaWff.neg (nb068SplitAlpha0051 x y f)))))))) (TAlphaWff.classMem
              (TAlphaClass.cv (TAlphaVar.there
                  (show (nb068AlphaDummy175) ≠ (nb068AlphaDummy179) from (by
                      unfold nb068AlphaDummy179;
                      with_reducible
                        exact
                          (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0172) 0))))
                  (show (nb068AlphaDummy177 f) ≠ (nb068AlphaDummy180 f) from (by
                      unfold nb068AlphaDummy180;
                      with_reducible
                        exact
                          (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0173 f) 0))))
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
                      exact
                        (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0173 f) 0))))
                (TAlphaVar.here _ _ _)))) (TAlphaWff.neg (TAlphaWff.classMem (TAlphaClass.cv
                (TAlphaVar.there (show (nb068AlphaDummy175) ≠ (nb068AlphaDummy179) from
                    (by
                      unfold nb068AlphaDummy179;
                      with_reducible
                        exact
                          (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0172) 0))))
                  (show (nb068AlphaDummy177 f) ≠ (nb068AlphaDummy180 f) from (by
                      unfold nb068AlphaDummy180;
                      with_reducible
                        exact
                          (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0173 f) 0))))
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
                  ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
                  ((nb068AlphaDummy001), x),
                  ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
                (synCnnc) (by simp only [fv_syn_cnnc]))))))))

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0053`. -/
@[expose]
noncomputable def nb068SplitAlpha0053 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy197), (nb068AlphaDummy198 f)),
        ((nb068AlphaDummy171), (nb068AlphaDummy172 f)),
        ((nb068AlphaDummy126), (nb068AlphaDummy128 f)),
        ((nb068AlphaDummy125), (nb068AlphaDummy127 f)),
        ((nb068AlphaDummy129), (nb068AlphaDummy130 f)),
        ((nb068AlphaDummy047), (nb068AlphaDummy050 f)),
        ((nb068AlphaDummy046), (nb068AlphaDummy049 f)),
        ((nb068AlphaDummy045), (nb068AlphaDummy048 f)),
        ((nb068AlphaDummy051), (nb068AlphaDummy052 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy197))
          (Class.cab (nb068AlphaDummy167)
            (synWrex (nb068AlphaDummy168) (Class.cv (nb068AlphaDummy125))
              (Wff.classEq (Class.cv (nb068AlphaDummy167))
                (synCun (synCphi (Class.cv (nb068AlphaDummy168))) (synCsn (synC0c)))))))
        (Wff.neg (Wff.classMem (Class.cv (nb068AlphaDummy197))
            (Class.cab (nb068AlphaDummy167)
              (synWrex (nb068AlphaDummy168) (Class.cv (nb068AlphaDummy125))
                (Wff.classEq (Class.cv (nb068AlphaDummy167))
                  (synCun (synCphi (Class.cv (nb068AlphaDummy168)))
                    (synCsn (synC0c)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy198 f))
          (Class.cab (nb068AlphaDummy169 f)
            (synWrex (nb068AlphaDummy170 f) (Class.cv (nb068AlphaDummy127 f))
              (Wff.classEq (Class.cv (nb068AlphaDummy169 f))
                (synCun (synCphi (Class.cv (nb068AlphaDummy170 f)))
                  (synCsn (synC0c))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb068AlphaDummy198 f))
            (Class.cab (nb068AlphaDummy169 f)
              (synWrex (nb068AlphaDummy170 f) (Class.cv (nb068AlphaDummy127 f))
                (Wff.classEq (Class.cv (nb068AlphaDummy169 f))
                  (synCun (synCphi (Class.cv (nb068AlphaDummy170 f)))
                    (synCsn (synC0c))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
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
      TAlphaWff.ex <|
      TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb068_alphaDummy_168_ne_175 (nb068_alphaDummy_170_ne_177 f) <|
          TAlphaVar.there nb068_alphaDummy_168_ne_176 (nb068_alphaDummy_170_ne_178 f) <|
          TAlphaVar.there nb068_alphaDummy_168_ne_201 (nb068_alphaDummy_170_ne_202 f) <|
          TAlphaVar.there nb068_alphaDummy_168_ne_199 (nb068_alphaDummy_170_ne_200 f) <|
          TAlphaVar.here _ _ _)
        (nb068SplitAlpha0052 x y f)) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0054`. -/
@[expose]
noncomputable def nb068SplitAlpha0054 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy126), (nb068AlphaDummy128 f)),
        ((nb068AlphaDummy125), (nb068AlphaDummy127 f)),
        ((nb068AlphaDummy129), (nb068AlphaDummy130 f)),
        ((nb068AlphaDummy047), (nb068AlphaDummy050 f)),
        ((nb068AlphaDummy046), (nb068AlphaDummy049 f)),
        ((nb068AlphaDummy045), (nb068AlphaDummy048 f)),
        ((nb068AlphaDummy051), (nb068AlphaDummy052 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classEq (Class.cv (nb068AlphaDummy129))
          (synCop (Class.cv (nb068AlphaDummy125)) (Class.cv (nb068AlphaDummy126))))
        (Wff.neg (synWbr (Class.cv (nb068AlphaDummy126)) (Class.cv (nb068AlphaDummy000))
            (Class.cv (nb068AlphaDummy125)))))
      (Wff.imp (Wff.classEq (Class.cv (nb068AlphaDummy130 f))
          (synCop (Class.cv (nb068AlphaDummy127 f)) (Class.cv (nb068AlphaDummy128 f))))
        (Wff.neg (synWbr (Class.cv (nb068AlphaDummy128 f)) (Class.cv f)
            (Class.cv (nb068AlphaDummy127 f))))) :=
  TAlphaWff.imp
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
          TAlphaClass.cab (TAlphaWff.ex (TAlphaWff.neg (nb068SplitAlpha0045 x y f)))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg (TAlphaWff.neg (nb068SplitAlpha0048 x y f))) <| TAlphaWff.neg <|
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
          TAlphaClass.cab (TAlphaWff.ex (TAlphaWff.neg (nb068SplitAlpha0050 x y f)))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg (TAlphaWff.neg (nb068SplitAlpha0053 x y f))) <| TAlphaClass.cv <|
  TAlphaVar.there nb068_alphaDummy_000_ne_126 (nb068_alphaDummy_f_ne_128 f) <|
  TAlphaVar.there nb068_alphaDummy_000_ne_125 (nb068_alphaDummy_f_ne_127 f) <|
  TAlphaVar.there nb068_alphaDummy_000_ne_129 (nb068_alphaDummy_f_ne_130 f) <|
  TAlphaVar.there nb068_alphaDummy_000_ne_047 (nb068_alphaDummy_f_ne_050 f) <|
  TAlphaVar.there nb068_alphaDummy_000_ne_046 (nb068_alphaDummy_f_ne_049 f) <|
  TAlphaVar.there nb068_alphaDummy_000_ne_045 (nb068_alphaDummy_f_ne_048 f) <|
  TAlphaVar.there nb068_alphaDummy_000_ne_051 (nb068_alphaDummy_f_ne_052 f) (TAlphaVar.here _ _ _)

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0055`. -/
@[expose]
noncomputable def nb068SplitAlpha0055 (x : Var) (y : Var) (f : Var) :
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


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C068C001Part029`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0056`. -/
@[expose]
noncomputable def nb068SplitAlpha0056 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy204), (nb068AlphaDummy206 f)),
        ((nb068AlphaDummy203), (nb068AlphaDummy205 f)),
        ((nb068AlphaDummy209), (nb068AlphaDummy210 f)),
        ((nb068AlphaDummy207), (nb068AlphaDummy208 f)),
        ((nb068AlphaDummy047), (nb068AlphaDummy050 f)),
        ((nb068AlphaDummy046), (nb068AlphaDummy049 f)),
        ((nb068AlphaDummy045), (nb068AlphaDummy048 f)),
        ((nb068AlphaDummy051), (nb068AlphaDummy052 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.classEq (Class.cv (nb068AlphaDummy203))
        (synCphi (Class.cv (nb068AlphaDummy204))))
      (Wff.classEq (Class.cv (nb068AlphaDummy205 f))
        (synCphi (Class.cv (nb068AlphaDummy206 f)))) :=
  (TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.there (freshVar_injective
          (((Class.cv (nb068AlphaDummy047))).fv ∪ ((Class.cv (nb068AlphaDummy046))).fv)
          (by decide)) (freshVar_injective (((Class.cv (nb068AlphaDummy050 f))).fv ∪
            ((Class.cv (nb068AlphaDummy049 f))).fv) (by decide)) (TAlphaVar.here _ _ _)))
    (TAlphaClass.cab (TAlphaWff.ex (TAlphaWff.conj
          (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cv
              (TAlphaVar.there (show (nb068AlphaDummy204) ≠ (nb068AlphaDummy211) from (by
                    unfold nb068AlphaDummy211;
                    with_reducible
                      exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0220) 0))))
                (show (nb068AlphaDummy206 f) ≠ (nb068AlphaDummy213 f) from (by
                    unfold nb068AlphaDummy213;
                    with_reducible
                      exact
                        (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0221 f) 0))))
                (TAlphaVar.there (show (nb068AlphaDummy204) ≠ (nb068AlphaDummy212) from
                    (by
                      unfold nb068AlphaDummy212;
                      with_reducible
                        exact
                          (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0220) 1))))
                  (show (nb068AlphaDummy206 f) ≠ (nb068AlphaDummy214 f) from (by
                      unfold nb068AlphaDummy214;
                      with_reducible
                        exact
                          (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0221 f) 1))))
                  (TAlphaVar.here _ _ _))))) (TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.there
                (freshVar_injective (((Class.cv (nb068AlphaDummy204))).fv) (by decide))
                (freshVar_injective (((Class.cv (nb068AlphaDummy206 f))).fv) (by decide))
                (TAlphaVar.here _ _ _))) (TAlphaClass.cab (TAlphaWff.imp (TAlphaWff.neg
                  (TAlphaWff.conj (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                      (TAlphaClass.cab (TAlphaWff.ex (TAlphaWff.conj
                            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                              (TAlphaClass.cv (TAlphaVar.there
                                  (show (nb068AlphaDummy211) ≠ (nb068AlphaDummy218) from
                                    (by
                                      unfold nb068AlphaDummy218;
                                      with_reducible
                                        exact
                                          (Nat.ne_of_lt
                                            (mem_lt_freshVar (nb068_support_mem_0224)
                                              1)))) (show
                                    (nb068AlphaDummy213 f) ≠ (nb068AlphaDummy221 f) from
                                    (by
                                      unfold nb068AlphaDummy221;
                                      with_reducible
                                        exact
                                          (Nat.ne_of_lt
                                            (mem_lt_freshVar (nb068_support_mem_0225 f)
                                              1)))) (TAlphaVar.there (show
                                      (nb068AlphaDummy211) ≠ (nb068AlphaDummy217) from (by
                                        unfold nb068AlphaDummy217;
                                        with_reducible
                                          exact
                                            (Nat.ne_of_lt
                                              (mem_lt_freshVar (nb068_support_mem_0224)
                                                0)))) (show (nb068AlphaDummy213 f) ≠
                                        (nb068AlphaDummy220 f) from (by
                                        unfold nb068AlphaDummy220;
                                        with_reducible
                                          exact
                                            (Nat.ne_of_lt
                                              (mem_lt_freshVar (nb068_support_mem_0225 f)
                                                0)))) (TAlphaVar.there (show
                                        (nb068AlphaDummy211) ≠ (nb068AlphaDummy215) from
                                        (by
                                          unfold nb068AlphaDummy215;
                                          with_reducible
                                            exact
                                              (Nat.ne_of_lt
                                                (mem_lt_freshVar (nb068_support_mem_0222)
                                                  0)))) (show (nb068AlphaDummy213 f) ≠
        (nb068AlphaDummy216 f) from (by
                                          unfold nb068AlphaDummy216;
                                          with_reducible
                                            exact
                                              (Nat.ne_of_lt
                                                (mem_lt_freshVar
                                                  (nb068_support_mem_0223 f) 0))))
                                      (TAlphaVar.here _ _ _)))))) (TAlphaWff.ex (TAlphaWff.conj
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
                                      ((nb068AlphaDummy000), f),
                                      ((nb068AlphaDummy002), y),
                                      ((nb068AlphaDummy001), x), ((nb068AlphaDummy003),
                                        (nb068AlphaDummy004 x y f))]
                                    (synC1c) (by simp only [fv_syn_c1c])))
                                (TAlphaWff.neg (nb068SplitAlpha0055 x y f))))))))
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
                          ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
                          ((nb068AlphaDummy001), x),
                          ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
                        (synCnnc) (by simp only [fv_syn_cnnc]))))) (TAlphaWff.conj
                  (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cv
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
                        (TAlphaVar.here _ _ _)))) (TAlphaWff.neg (TAlphaWff.classMem
                      (TAlphaClass.cv (TAlphaVar.there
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
                          ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
                          ((nb068AlphaDummy001), x),
                          ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
                        (synCnnc) (by simp only [fv_syn_cnnc]))))))))))))

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0057`. -/
@[expose]
noncomputable def nb068SplitAlpha0057 (x : Var) (y : Var) (f : Var) :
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

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0058`. -/
@[expose]
noncomputable def nb068SplitAlpha0058 (x : Var) (y : Var) (f : Var) :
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
          TAlphaWff.neg (nb068SplitAlpha0057 x y f)) <| TAlphaWff.classMem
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

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0059`. -/
@[expose]
noncomputable def nb068SplitAlpha0059 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy233), (nb068AlphaDummy234 f)),
        ((nb068AlphaDummy207), (nb068AlphaDummy208 f)),
        ((nb068AlphaDummy047), (nb068AlphaDummy050 f)),
        ((nb068AlphaDummy046), (nb068AlphaDummy049 f)),
        ((nb068AlphaDummy045), (nb068AlphaDummy048 f)),
        ((nb068AlphaDummy051), (nb068AlphaDummy052 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy233))
          (Class.cab (nb068AlphaDummy203)
            (synWrex (nb068AlphaDummy204) (Class.cv (nb068AlphaDummy046))
              (Wff.classEq (Class.cv (nb068AlphaDummy203))
                (synCun (synCphi (Class.cv (nb068AlphaDummy204))) (synCsn (synC0c)))))))
        (Wff.neg (Wff.classMem (Class.cv (nb068AlphaDummy233))
            (Class.cab (nb068AlphaDummy203)
              (synWrex (nb068AlphaDummy204) (Class.cv (nb068AlphaDummy046))
                (Wff.classEq (Class.cv (nb068AlphaDummy203))
                  (synCun (synCphi (Class.cv (nb068AlphaDummy204)))
                    (synCsn (synC0c)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy234 f))
          (Class.cab (nb068AlphaDummy205 f)
            (synWrex (nb068AlphaDummy206 f) (Class.cv (nb068AlphaDummy049 f))
              (Wff.classEq (Class.cv (nb068AlphaDummy205 f))
                (synCun (synCphi (Class.cv (nb068AlphaDummy206 f)))
                  (synCsn (synC0c))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb068AlphaDummy234 f))
            (Class.cab (nb068AlphaDummy205 f)
              (synWrex (nb068AlphaDummy206 f) (Class.cv (nb068AlphaDummy049 f))
                (Wff.classEq (Class.cv (nb068AlphaDummy205 f))
                  (synCun (synCphi (Class.cv (nb068AlphaDummy206 f)))
                    (synCsn (synC0c))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_046_ne_204 (nb068_alphaDummy_049_ne_206 f) <|
      TAlphaVar.there nb068_alphaDummy_046_ne_203 (nb068_alphaDummy_049_ne_205 f) <|
      TAlphaVar.there nb068_alphaDummy_046_ne_233 (nb068_alphaDummy_049_ne_234 f) <|
      TAlphaVar.there nb068_alphaDummy_046_ne_207 (nb068_alphaDummy_049_ne_208 f) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy000))).fv ∪ ((synCcnv (Class.cv
            (nb068AlphaDummy000)))).fv) (by decide))
        (freshVar_injective (((Class.cv f)).fv ∪ ((synCcnv (Class.cv f))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy047))).fv ∪ ((Class.cv
            (nb068AlphaDummy046))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy050 f))).fv ∪ ((Class.cv (nb068AlphaDummy049
            f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex (TAlphaWff.neg (nb068SplitAlpha0058 x y f))) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0060`. -/
@[expose]
noncomputable def nb068SplitAlpha0060 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy047), (nb068AlphaDummy050 f)),
        ((nb068AlphaDummy046), (nb068AlphaDummy049 f)),
        ((nb068AlphaDummy045), (nb068AlphaDummy048 f)),
        ((nb068AlphaDummy051), (nb068AlphaDummy052 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (synWbr (Class.cv (nb068AlphaDummy045))
          (synCcnv (Class.cv (nb068AlphaDummy000))) (Class.cv (nb068AlphaDummy047)))
        (Wff.neg (synWbr (Class.cv (nb068AlphaDummy047)) (Class.cv (nb068AlphaDummy000))
            (Class.cv (nb068AlphaDummy046)))))
      (Wff.imp (synWbr (Class.cv (nb068AlphaDummy048 f)) (synCcnv (Class.cv f))
          (Class.cv (nb068AlphaDummy050 f))) (Wff.neg
          (synWbr (Class.cv (nb068AlphaDummy050 f)) (Class.cv f)
            (Class.cv (nb068AlphaDummy049 f))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb068_alphaDummy_045_ne_090 (nb068_alphaDummy_048_ne_092 f) <|
                  TAlphaVar.there nb068_alphaDummy_045_ne_089 (nb068_alphaDummy_048_ne_091 f) <|
                  TAlphaVar.there nb068_alphaDummy_045_ne_095 (nb068_alphaDummy_048_ne_096 f) <|
                  TAlphaVar.there nb068_alphaDummy_045_ne_093 (nb068_alphaDummy_048_ne_094 f) <|
                  TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb068AlphaDummy000))).fv ∪ ((synCcnv (Class.cv
                        (nb068AlphaDummy000)))).fv) (by decide))
                    (freshVar_injective (((Class.cv f)).fv ∪ ((synCcnv (Class.cv f))).fv) (by
                        decide)) <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb068AlphaDummy000))).fv ∪ ((synCcnv (Class.cv
                        (nb068AlphaDummy000)))).fv) (by decide))
                    (freshVar_injective (((Class.cv f)).fv ∪ ((synCcnv (Class.cv f))).fv) (by
                        decide)) <| TAlphaVar.here _ _ _)
                (nb068SplitAlpha0040 x y f)) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb068SplitAlpha0043 x y f))) <| TAlphaClass.cab <|
      TAlphaWff.ex (TAlphaWff.ex (TAlphaWff.neg (nb068SplitAlpha0054 x y f)))) <| TAlphaWff.neg <|
  TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb068_alphaDummy_047_ne_204 (nb068_alphaDummy_050_ne_206 f) <|
              TAlphaVar.there nb068_alphaDummy_047_ne_203 (nb068_alphaDummy_050_ne_205 f) <|
              TAlphaVar.there nb068_alphaDummy_047_ne_209 (nb068_alphaDummy_050_ne_210 f) <|
              TAlphaVar.there nb068_alphaDummy_047_ne_207 (nb068_alphaDummy_050_ne_208 f) <|
              TAlphaVar.here _ _ _)
            (nb068SplitAlpha0056 x y f)) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg (TAlphaWff.neg (nb068SplitAlpha0059 x y f))) <| TAlphaClass.cv <|
  TAlphaVar.there nb068_alphaDummy_000_ne_047 (nb068_alphaDummy_f_ne_050 f) <|
  TAlphaVar.there nb068_alphaDummy_000_ne_046 (nb068_alphaDummy_f_ne_049 f) <|
  TAlphaVar.there nb068_alphaDummy_000_ne_045 (nb068_alphaDummy_f_ne_048 f) <|
  TAlphaVar.there nb068_alphaDummy_000_ne_051 (nb068_alphaDummy_f_ne_052 f) (TAlphaVar.here _ _ _)


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C068C001Part030`. -/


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

theorem nb068_alphaDummy_258_ne_265 : nb068AlphaDummy258 ≠ nb068AlphaDummy265 := by
  unfold nb068AlphaDummy265
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0266 0)

theorem nb068_alphaDummy_261_ne_266 (f : Var) :
    (nb068AlphaDummy261 f) ≠ (nb068AlphaDummy266 f) := by
  unfold nb068AlphaDummy266
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0267 f) 0)

theorem nb068_alphaDummy_258_ne_263 : nb068AlphaDummy258 ≠ nb068AlphaDummy263 := by
  unfold nb068AlphaDummy263
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0264 0)

theorem nb068_alphaDummy_261_ne_264 (f : Var) :
    (nb068AlphaDummy261 f) ≠ (nb068AlphaDummy264 f) := by
  unfold nb068AlphaDummy264
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0265 f) 0)

theorem nb068_alphaDummy_259_ne_265 : nb068AlphaDummy259 ≠ nb068AlphaDummy265 := by
  unfold nb068AlphaDummy265
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0270 0)

theorem nb068_alphaDummy_262_ne_266 (f : Var) :
    (nb068AlphaDummy262 f) ≠ (nb068AlphaDummy266 f) := by
  unfold nb068AlphaDummy266
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0271 f) 0)

theorem nb068_alphaDummy_259_ne_263 : nb068AlphaDummy259 ≠ nb068AlphaDummy263 := by
  unfold nb068AlphaDummy263
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0268 0)

theorem nb068_alphaDummy_262_ne_264 (f : Var) :
    (nb068AlphaDummy262 f) ≠ (nb068AlphaDummy264 f) := by
  unfold nb068AlphaDummy264
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0269 f) 0)

theorem nb068_alphaDummy_258_ne_269 : nb068AlphaDummy258 ≠ nb068AlphaDummy269 := by
  unfold nb068AlphaDummy269
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0274 0)

theorem nb068_alphaDummy_261_ne_270 (f : Var) :
    (nb068AlphaDummy261 f) ≠ (nb068AlphaDummy270 f) := by
  unfold nb068AlphaDummy270
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0275 f) 0)

theorem nb068_alphaDummy_258_ne_267 : nb068AlphaDummy258 ≠ nb068AlphaDummy267 := by
  unfold nb068AlphaDummy267
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0272 0)

theorem nb068_alphaDummy_261_ne_268 (f : Var) :
    (nb068AlphaDummy261 f) ≠ (nb068AlphaDummy268 f) := by
  unfold nb068AlphaDummy268
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0273 f) 0)

theorem nb068_alphaDummy_259_ne_271 : nb068AlphaDummy259 ≠ nb068AlphaDummy271 := by
  unfold nb068AlphaDummy271
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0278 0)

theorem nb068_alphaDummy_262_ne_272 (f : Var) :
    (nb068AlphaDummy262 f) ≠ (nb068AlphaDummy272 f) := by
  unfold nb068AlphaDummy272
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0279 f) 0)

theorem nb068_alphaDummy_259_ne_267 : nb068AlphaDummy259 ≠ nb068AlphaDummy267 := by
  unfold nb068AlphaDummy267
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0276 0)

theorem nb068_alphaDummy_262_ne_268 (f : Var) :
    (nb068AlphaDummy262 f) ≠ (nb068AlphaDummy268 f) := by
  unfold nb068AlphaDummy268
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0277 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0061`. -/
@[expose]
noncomputable def nb068SplitAlpha0061 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy259), (nb068AlphaDummy262 f)),
        ((nb068AlphaDummy258), (nb068AlphaDummy261 f)),
        ((nb068AlphaDummy257), (nb068AlphaDummy260 f)),
        ((nb068AlphaDummy255), (nb068AlphaDummy256 f)),
        ((nb068AlphaDummy251), (nb068AlphaDummy253 f)),
        ((nb068AlphaDummy252), (nb068AlphaDummy254 f)),
        ((nb068AlphaDummy244), (nb068AlphaDummy246 f)),
        ((nb068AlphaDummy243), (nb068AlphaDummy245 f)),
        ((nb068AlphaDummy249), (nb068AlphaDummy250 f)),
        ((nb068AlphaDummy247), (nb068AlphaDummy248 f)),
        ((nb068AlphaDummy240), (nb068AlphaDummy242 f)),
        ((nb068AlphaDummy239), (nb068AlphaDummy241 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classEq
          (synCin (Class.cv (nb068AlphaDummy258)) (Class.cv (nb068AlphaDummy259)))
          (synC0)) (Wff.neg (Wff.classEq (Class.cv (nb068AlphaDummy257))
            (synCun (Class.cv (nb068AlphaDummy258)) (Class.cv (nb068AlphaDummy259))))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (nb068AlphaDummy261 f))
            (Class.cv (nb068AlphaDummy262 f))) (synC0)) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy260 f))
            (synCun (Class.cv (nb068AlphaDummy261 f))
              (Class.cv (nb068AlphaDummy262 f)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb068_alphaDummy_258_ne_265 (nb068_alphaDummy_261_ne_266 f) <|
              TAlphaVar.there nb068_alphaDummy_258_ne_263 (nb068_alphaDummy_261_ne_264 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb068AlphaDummy251))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb068AlphaDummy253 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb068_alphaDummy_259_ne_265 (nb068_alphaDummy_262_ne_266 f) <|
          TAlphaVar.there nb068_alphaDummy_259_ne_263 (nb068_alphaDummy_262_ne_264 f) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
  TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy251))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy253 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy251))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy253 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_258_ne_269 (nb068_alphaDummy_261_ne_270 f) <|
      TAlphaVar.there nb068_alphaDummy_258_ne_267 (nb068_alphaDummy_261_ne_268 f) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy251))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy253 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
  TAlphaVar.there nb068_alphaDummy_259_ne_271 (nb068_alphaDummy_262_ne_272 f) <|
  TAlphaVar.there nb068_alphaDummy_259_ne_267 (nb068_alphaDummy_262_ne_268 f) (TAlphaVar.here _ _ _)

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0062`. -/
@[expose]
noncomputable def nb068SplitAlpha0062 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy244), (nb068AlphaDummy246 f)),
        ((nb068AlphaDummy243), (nb068AlphaDummy245 f)),
        ((nb068AlphaDummy249), (nb068AlphaDummy250 f)),
        ((nb068AlphaDummy247), (nb068AlphaDummy248 f)),
        ((nb068AlphaDummy240), (nb068AlphaDummy242 f)),
        ((nb068AlphaDummy239), (nb068AlphaDummy241 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.classEq (Class.cv (nb068AlphaDummy243))
        (synCphi (Class.cv (nb068AlphaDummy244))))
      (Wff.classEq (Class.cv (nb068AlphaDummy245 f))
        (synCphi (Class.cv (nb068AlphaDummy246 f)))) :=
  (TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.there (freshVar_injective
          (((Class.cv (nb068AlphaDummy240))).fv ∪ ((Class.cv (nb068AlphaDummy239))).fv)
          (by decide)) (freshVar_injective (((Class.cv (nb068AlphaDummy242 f))).fv ∪
            ((Class.cv (nb068AlphaDummy241 f))).fv) (by decide)) (TAlphaVar.here _ _ _)))
    (TAlphaClass.cab (TAlphaWff.ex (TAlphaWff.conj
          (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cv
              (TAlphaVar.there (show (nb068AlphaDummy244) ≠ (nb068AlphaDummy251) from (by
                    unfold nb068AlphaDummy251;
                    with_reducible
                      exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0258) 0))))
                (show (nb068AlphaDummy246 f) ≠ (nb068AlphaDummy253 f) from (by
                    unfold nb068AlphaDummy253;
                    with_reducible
                      exact
                        (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0259 f) 0))))
                (TAlphaVar.there (show (nb068AlphaDummy244) ≠ (nb068AlphaDummy252) from
                    (by
                      unfold nb068AlphaDummy252;
                      with_reducible
                        exact
                          (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0258) 1))))
                  (show (nb068AlphaDummy246 f) ≠ (nb068AlphaDummy254 f) from (by
                      unfold nb068AlphaDummy254;
                      with_reducible
                        exact
                          (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0259 f) 1))))
                  (TAlphaVar.here _ _ _))))) (TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.there
                (freshVar_injective (((Class.cv (nb068AlphaDummy244))).fv) (by decide))
                (freshVar_injective (((Class.cv (nb068AlphaDummy246 f))).fv) (by decide))
                (TAlphaVar.here _ _ _))) (TAlphaClass.cab (TAlphaWff.imp (TAlphaWff.neg
                  (TAlphaWff.conj (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                      (TAlphaClass.cab (TAlphaWff.ex (TAlphaWff.conj
                            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                              (TAlphaClass.cv (TAlphaVar.there
                                  (show (nb068AlphaDummy251) ≠ (nb068AlphaDummy258) from
                                    (by
                                      unfold nb068AlphaDummy258;
                                      with_reducible
                                        exact
                                          (Nat.ne_of_lt
                                            (mem_lt_freshVar (nb068_support_mem_0262)
                                              1)))) (show
                                    (nb068AlphaDummy253 f) ≠ (nb068AlphaDummy261 f) from
                                    (by
                                      unfold nb068AlphaDummy261;
                                      with_reducible
                                        exact
                                          (Nat.ne_of_lt
                                            (mem_lt_freshVar (nb068_support_mem_0263 f)
                                              1)))) (TAlphaVar.there (show
                                      (nb068AlphaDummy251) ≠ (nb068AlphaDummy257) from (by
                                        unfold nb068AlphaDummy257;
                                        with_reducible
                                          exact
                                            (Nat.ne_of_lt
                                              (mem_lt_freshVar (nb068_support_mem_0262)
                                                0)))) (show (nb068AlphaDummy253 f) ≠
                                        (nb068AlphaDummy260 f) from (by
                                        unfold nb068AlphaDummy260;
                                        with_reducible
                                          exact
                                            (Nat.ne_of_lt
                                              (mem_lt_freshVar (nb068_support_mem_0263 f)
                                                0)))) (TAlphaVar.there (show
                                        (nb068AlphaDummy251) ≠ (nb068AlphaDummy255) from
                                        (by
                                          unfold nb068AlphaDummy255;
                                          with_reducible
                                            exact
                                              (Nat.ne_of_lt
                                                (mem_lt_freshVar (nb068_support_mem_0260)
                                                  0)))) (show (nb068AlphaDummy253 f) ≠
        (nb068AlphaDummy256 f) from (by
                                          unfold nb068AlphaDummy256;
                                          with_reducible
                                            exact
                                              (Nat.ne_of_lt
                                                (mem_lt_freshVar
                                                  (nb068_support_mem_0261 f) 0))))
                                      (TAlphaVar.here _ _ _)))))) (TAlphaWff.ex (TAlphaWff.conj
                                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                                  (TAlphaClass.reflOfClosed
                                    [((nb068AlphaDummy259), (nb068AlphaDummy262 f)),
                                      ((nb068AlphaDummy258), (nb068AlphaDummy261 f)),
                                      ((nb068AlphaDummy257), (nb068AlphaDummy260 f)),
                                      ((nb068AlphaDummy255), (nb068AlphaDummy256 f)),
                                      ((nb068AlphaDummy251), (nb068AlphaDummy253 f)),
                                      ((nb068AlphaDummy252), (nb068AlphaDummy254 f)),
                                      ((nb068AlphaDummy244), (nb068AlphaDummy246 f)),
                                      ((nb068AlphaDummy243), (nb068AlphaDummy245 f)),
                                      ((nb068AlphaDummy249), (nb068AlphaDummy250 f)),
                                      ((nb068AlphaDummy247), (nb068AlphaDummy248 f)),
                                      ((nb068AlphaDummy240), (nb068AlphaDummy242 f)),
                                      ((nb068AlphaDummy239), (nb068AlphaDummy241 f)),
                                      ((nb068AlphaDummy000), f),
                                      ((nb068AlphaDummy002), y),
                                      ((nb068AlphaDummy001), x), ((nb068AlphaDummy003),
                                        (nb068AlphaDummy004 x y f))]
                                    (synC1c) (by simp only [fv_syn_c1c])))
                                (TAlphaWff.neg (nb068SplitAlpha0061 x y f))))))))
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.there
                          (show (nb068AlphaDummy251) ≠ (nb068AlphaDummy255) from (by
                              unfold nb068AlphaDummy255;
                              with_reducible
                                exact
                                  (Nat.ne_of_lt
                                    (mem_lt_freshVar (nb068_support_mem_0260) 0))))
                          (show (nb068AlphaDummy253 f) ≠ (nb068AlphaDummy256 f) from (by
                              unfold nb068AlphaDummy256;
                              with_reducible
                                exact
                                  (Nat.ne_of_lt
                                    (mem_lt_freshVar (nb068_support_mem_0261 f) 0))))
                          (TAlphaVar.here _ _ _))) (TAlphaClass.reflOfClosed
                        [((nb068AlphaDummy255), (nb068AlphaDummy256 f)),
                          ((nb068AlphaDummy251), (nb068AlphaDummy253 f)),
                          ((nb068AlphaDummy252), (nb068AlphaDummy254 f)),
                          ((nb068AlphaDummy244), (nb068AlphaDummy246 f)),
                          ((nb068AlphaDummy243), (nb068AlphaDummy245 f)),
                          ((nb068AlphaDummy249), (nb068AlphaDummy250 f)),
                          ((nb068AlphaDummy247), (nb068AlphaDummy248 f)),
                          ((nb068AlphaDummy240), (nb068AlphaDummy242 f)),
                          ((nb068AlphaDummy239), (nb068AlphaDummy241 f)),
                          ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
                          ((nb068AlphaDummy001), x),
                          ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
                        (synCnnc) (by simp only [fv_syn_cnnc]))))) (TAlphaWff.conj
                  (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cv
                      (TAlphaVar.there
                        (show (nb068AlphaDummy251) ≠ (nb068AlphaDummy255) from (by
                            unfold nb068AlphaDummy255;
                            with_reducible
                              exact
                                (Nat.ne_of_lt
                                  (mem_lt_freshVar (nb068_support_mem_0260) 0))))
                        (show (nb068AlphaDummy253 f) ≠ (nb068AlphaDummy256 f) from (by
                            unfold nb068AlphaDummy256;
                            with_reducible
                              exact
                                (Nat.ne_of_lt
                                  (mem_lt_freshVar (nb068_support_mem_0261 f) 0))))
                        (TAlphaVar.here _ _ _)))) (TAlphaWff.neg (TAlphaWff.classMem
                      (TAlphaClass.cv (TAlphaVar.there
                          (show (nb068AlphaDummy251) ≠ (nb068AlphaDummy255) from (by
                              unfold nb068AlphaDummy255;
                              with_reducible
                                exact
                                  (Nat.ne_of_lt
                                    (mem_lt_freshVar (nb068_support_mem_0260) 0))))
                          (show (nb068AlphaDummy253 f) ≠ (nb068AlphaDummy256 f) from (by
                              unfold nb068AlphaDummy256;
                              with_reducible
                                exact
                                  (Nat.ne_of_lt
                                    (mem_lt_freshVar (nb068_support_mem_0261 f) 0))))
                          (TAlphaVar.here _ _ _))) (TAlphaClass.reflOfClosed
                        [((nb068AlphaDummy255), (nb068AlphaDummy256 f)),
                          ((nb068AlphaDummy251), (nb068AlphaDummy253 f)),
                          ((nb068AlphaDummy252), (nb068AlphaDummy254 f)),
                          ((nb068AlphaDummy244), (nb068AlphaDummy246 f)),
                          ((nb068AlphaDummy243), (nb068AlphaDummy245 f)),
                          ((nb068AlphaDummy249), (nb068AlphaDummy250 f)),
                          ((nb068AlphaDummy247), (nb068AlphaDummy248 f)),
                          ((nb068AlphaDummy240), (nb068AlphaDummy242 f)),
                          ((nb068AlphaDummy239), (nb068AlphaDummy241 f)),
                          ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
                          ((nb068AlphaDummy001), x),
                          ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
                        (synCnnc) (by simp only [fv_syn_cnnc]))))))))))))

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0063`. -/
@[expose]
noncomputable def nb068SplitAlpha0063 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy259), (nb068AlphaDummy262 f)),
        ((nb068AlphaDummy258), (nb068AlphaDummy261 f)),
        ((nb068AlphaDummy257), (nb068AlphaDummy260 f)),
        ((nb068AlphaDummy255), (nb068AlphaDummy256 f)),
        ((nb068AlphaDummy251), (nb068AlphaDummy253 f)),
        ((nb068AlphaDummy252), (nb068AlphaDummy254 f)),
        ((nb068AlphaDummy277), (nb068AlphaDummy278 f)),
        ((nb068AlphaDummy275), (nb068AlphaDummy276 f)),
        ((nb068AlphaDummy244), (nb068AlphaDummy246 f)),
        ((nb068AlphaDummy243), (nb068AlphaDummy245 f)),
        ((nb068AlphaDummy273), (nb068AlphaDummy274 f)),
        ((nb068AlphaDummy247), (nb068AlphaDummy248 f)),
        ((nb068AlphaDummy240), (nb068AlphaDummy242 f)),
        ((nb068AlphaDummy239), (nb068AlphaDummy241 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classEq
          (synCin (Class.cv (nb068AlphaDummy258)) (Class.cv (nb068AlphaDummy259)))
          (synC0)) (Wff.neg (Wff.classEq (Class.cv (nb068AlphaDummy257))
            (synCun (Class.cv (nb068AlphaDummy258)) (Class.cv (nb068AlphaDummy259))))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (nb068AlphaDummy261 f))
            (Class.cv (nb068AlphaDummy262 f))) (synC0)) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy260 f))
            (synCun (Class.cv (nb068AlphaDummy261 f))
              (Class.cv (nb068AlphaDummy262 f)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb068_alphaDummy_258_ne_265 (nb068_alphaDummy_261_ne_266 f) <|
              TAlphaVar.there nb068_alphaDummy_258_ne_263 (nb068_alphaDummy_261_ne_264 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb068AlphaDummy251))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb068AlphaDummy253 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb068_alphaDummy_259_ne_265 (nb068_alphaDummy_262_ne_266 f) <|
          TAlphaVar.there nb068_alphaDummy_259_ne_263 (nb068_alphaDummy_262_ne_264 f) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
  TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy251))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy253 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy251))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy253 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_258_ne_269 (nb068_alphaDummy_261_ne_270 f) <|
      TAlphaVar.there nb068_alphaDummy_258_ne_267 (nb068_alphaDummy_261_ne_268 f) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy251))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy253 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
  TAlphaVar.there nb068_alphaDummy_259_ne_271 (nb068_alphaDummy_262_ne_272 f) <|
  TAlphaVar.there nb068_alphaDummy_259_ne_267 (nb068_alphaDummy_262_ne_268 f) (TAlphaVar.here _ _ _)


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C068C001Part031`. -/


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

theorem nb068_alphaDummy_244_ne_251 : nb068AlphaDummy244 ≠ nb068AlphaDummy251 := by
  unfold nb068AlphaDummy251
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0258 0)

theorem nb068_alphaDummy_246_ne_253 (f : Var) :
    (nb068AlphaDummy246 f) ≠ (nb068AlphaDummy253 f) := by
  unfold nb068AlphaDummy253
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0259 f) 0)

theorem nb068_alphaDummy_244_ne_252 : nb068AlphaDummy244 ≠ nb068AlphaDummy252 := by
  unfold nb068AlphaDummy252
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0258 1)

theorem nb068_alphaDummy_246_ne_254 (f : Var) :
    (nb068AlphaDummy246 f) ≠ (nb068AlphaDummy254 f) := by
  unfold nb068AlphaDummy254
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0259 f) 1)

theorem nb068_alphaDummy_244_ne_277 : nb068AlphaDummy244 ≠ nb068AlphaDummy277 := by
  unfold nb068AlphaDummy277
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0288 0)

theorem nb068_alphaDummy_246_ne_278 (f : Var) :
    (nb068AlphaDummy246 f) ≠ (nb068AlphaDummy278 f) := by
  unfold nb068AlphaDummy278
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0289 f) 0)

theorem nb068_alphaDummy_244_ne_275 : nb068AlphaDummy244 ≠ nb068AlphaDummy275 := by
  unfold nb068AlphaDummy275
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0286 0)

theorem nb068_alphaDummy_246_ne_276 (f : Var) :
    (nb068AlphaDummy246 f) ≠ (nb068AlphaDummy276 f) := by
  unfold nb068AlphaDummy276
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0287 f) 0)

theorem nb068_alphaDummy_251_ne_258 : nb068AlphaDummy251 ≠ nb068AlphaDummy258 := by
  unfold nb068AlphaDummy258
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0262 1)

theorem nb068_alphaDummy_253_ne_261 (f : Var) :
    (nb068AlphaDummy253 f) ≠ (nb068AlphaDummy261 f) := by
  unfold nb068AlphaDummy261
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0263 f) 1)

theorem nb068_alphaDummy_251_ne_257 : nb068AlphaDummy251 ≠ nb068AlphaDummy257 := by
  unfold nb068AlphaDummy257
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0262 0)

theorem nb068_alphaDummy_253_ne_260 (f : Var) :
    (nb068AlphaDummy253 f) ≠ (nb068AlphaDummy260 f) := by
  unfold nb068AlphaDummy260
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0263 f) 0)

theorem nb068_alphaDummy_251_ne_255 : nb068AlphaDummy251 ≠ nb068AlphaDummy255 := by
  unfold nb068AlphaDummy255
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0260 0)

theorem nb068_alphaDummy_253_ne_256 (f : Var) :
    (nb068AlphaDummy253 f) ≠ (nb068AlphaDummy256 f) := by
  unfold nb068AlphaDummy256
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0261 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0064`. -/
@[expose]
noncomputable def nb068SplitAlpha0064 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy251), (nb068AlphaDummy253 f)),
        ((nb068AlphaDummy252), (nb068AlphaDummy254 f)),
        ((nb068AlphaDummy277), (nb068AlphaDummy278 f)),
        ((nb068AlphaDummy275), (nb068AlphaDummy276 f)),
        ((nb068AlphaDummy244), (nb068AlphaDummy246 f)),
        ((nb068AlphaDummy243), (nb068AlphaDummy245 f)),
        ((nb068AlphaDummy273), (nb068AlphaDummy274 f)),
        ((nb068AlphaDummy247), (nb068AlphaDummy248 f)),
        ((nb068AlphaDummy240), (nb068AlphaDummy242 f)),
        ((nb068AlphaDummy239), (nb068AlphaDummy241 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy251))
          (Class.cv (nb068AlphaDummy244))) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy252))
            (synCif (Wff.classMem (Class.cv (nb068AlphaDummy251)) (synCnnc))
              (synCplc (Class.cv (nb068AlphaDummy251)) (synC1c))
              (Class.cv (nb068AlphaDummy251))))))
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy253 f))
          (Class.cv (nb068AlphaDummy246 f))) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy254 f))
            (synCif (Wff.classMem (Class.cv (nb068AlphaDummy253 f)) (synCnnc))
              (synCplc (Class.cv (nb068AlphaDummy253 f)) (synC1c))
              (Class.cv (nb068AlphaDummy253 f)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_244_ne_251 (nb068_alphaDummy_246_ne_253 f) <|
      TAlphaVar.there nb068_alphaDummy_244_ne_252 (nb068_alphaDummy_246_ne_254 f) <|
      TAlphaVar.there nb068_alphaDummy_244_ne_277 (nb068_alphaDummy_246_ne_278 f) <|
      TAlphaVar.there nb068_alphaDummy_244_ne_275 (nb068_alphaDummy_246_ne_276 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy244))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy246 f))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb068_alphaDummy_251_ne_258 (nb068_alphaDummy_253_ne_261 f) <|
              TAlphaVar.there nb068_alphaDummy_251_ne_257 (nb068_alphaDummy_253_ne_260 f) <|
              TAlphaVar.there nb068_alphaDummy_251_ne_255 (nb068_alphaDummy_253_ne_256 f) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <|
          TAlphaWff.neg (nb068SplitAlpha0063 x y f)) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb068_alphaDummy_251_ne_255 (nb068_alphaDummy_253_ne_256 f) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_251_ne_255 (nb068_alphaDummy_253_ne_256 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_251_ne_255 (nb068_alphaDummy_253_ne_256 f) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])

theorem nb068_alphaDummy_239_ne_244 : nb068AlphaDummy239 ≠ nb068AlphaDummy244 := by
  unfold nb068AlphaDummy244
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0280 1)

theorem nb068_alphaDummy_241_ne_246 (f : Var) :
    (nb068AlphaDummy241 f) ≠ (nb068AlphaDummy246 f) := by
  unfold nb068AlphaDummy246
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0282 f) 1)

theorem nb068_alphaDummy_239_ne_243 : nb068AlphaDummy239 ≠ nb068AlphaDummy243 := by
  unfold nb068AlphaDummy243
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0280 0)

theorem nb068_alphaDummy_241_ne_245 (f : Var) :
    (nb068AlphaDummy241 f) ≠ (nb068AlphaDummy245 f) := by
  unfold nb068AlphaDummy245
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0282 f) 0)

theorem nb068_alphaDummy_239_ne_273 : nb068AlphaDummy239 ≠ nb068AlphaDummy273 := by
  unfold nb068AlphaDummy273
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0284 0)

theorem nb068_alphaDummy_241_ne_274 (f : Var) :
    (nb068AlphaDummy241 f) ≠ (nb068AlphaDummy274 f) := by
  unfold nb068AlphaDummy274
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0285 f) 0)

theorem nb068_alphaDummy_239_ne_247 : nb068AlphaDummy239 ≠ nb068AlphaDummy247 := by
  unfold nb068AlphaDummy247
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0281 0)

theorem nb068_alphaDummy_241_ne_248 (f : Var) :
    (nb068AlphaDummy241 f) ≠ (nb068AlphaDummy248 f) := by
  unfold nb068AlphaDummy248
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0283 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0065`. -/
@[expose]
noncomputable def nb068SplitAlpha0065 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy273), (nb068AlphaDummy274 f)),
        ((nb068AlphaDummy247), (nb068AlphaDummy248 f)),
        ((nb068AlphaDummy240), (nb068AlphaDummy242 f)),
        ((nb068AlphaDummy239), (nb068AlphaDummy241 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy273))
          (Class.cab (nb068AlphaDummy243)
            (synWrex (nb068AlphaDummy244) (Class.cv (nb068AlphaDummy239))
              (Wff.classEq (Class.cv (nb068AlphaDummy243))
                (synCun (synCphi (Class.cv (nb068AlphaDummy244))) (synCsn (synC0c)))))))
        (Wff.neg (Wff.classMem (Class.cv (nb068AlphaDummy273))
            (Class.cab (nb068AlphaDummy243)
              (synWrex (nb068AlphaDummy244) (Class.cv (nb068AlphaDummy239))
                (Wff.classEq (Class.cv (nb068AlphaDummy243))
                  (synCun (synCphi (Class.cv (nb068AlphaDummy244)))
                    (synCsn (synC0c)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy274 f))
          (Class.cab (nb068AlphaDummy245 f)
            (synWrex (nb068AlphaDummy246 f) (Class.cv (nb068AlphaDummy241 f))
              (Wff.classEq (Class.cv (nb068AlphaDummy245 f))
                (synCun (synCphi (Class.cv (nb068AlphaDummy246 f)))
                  (synCsn (synC0c))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb068AlphaDummy274 f))
            (Class.cab (nb068AlphaDummy245 f)
              (synWrex (nb068AlphaDummy246 f) (Class.cv (nb068AlphaDummy241 f))
                (Wff.classEq (Class.cv (nb068AlphaDummy245 f))
                  (synCun (synCphi (Class.cv (nb068AlphaDummy246 f)))
                    (synCsn (synC0c))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_239_ne_244 (nb068_alphaDummy_241_ne_246 f) <|
      TAlphaVar.there nb068_alphaDummy_239_ne_243 (nb068_alphaDummy_241_ne_245 f) <|
      TAlphaVar.there nb068_alphaDummy_239_ne_273 (nb068_alphaDummy_241_ne_274 f) <|
      TAlphaVar.there nb068_alphaDummy_239_ne_247 (nb068_alphaDummy_241_ne_248 f) <| TAlphaVar.there
        (freshVar_injective (((synCcnv (Class.cv (nb068AlphaDummy000)))).fv ∪ ((synCvv)).fv) (by
            decide))
        (freshVar_injective (((synCcnv (Class.cv f))).fv ∪ ((synCvv)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy240))).fv ∪ ((Class.cv
            (nb068AlphaDummy239))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy242 f))).fv ∪ ((Class.cv (nb068AlphaDummy241
            f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex (TAlphaWff.neg (nb068SplitAlpha0064 x y f))) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0066`. -/
@[expose]
noncomputable def nb068SplitAlpha0066 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy147), (nb068AlphaDummy150 f)),
        ((nb068AlphaDummy146), (nb068AlphaDummy149 f)),
        ((nb068AlphaDummy145), (nb068AlphaDummy148 f)),
        ((nb068AlphaDummy143), (nb068AlphaDummy144 f)),
        ((nb068AlphaDummy139), (nb068AlphaDummy141 f)),
        ((nb068AlphaDummy140), (nb068AlphaDummy142 f)),
        ((nb068AlphaDummy132), (nb068AlphaDummy134 f)),
        ((nb068AlphaDummy131), (nb068AlphaDummy133 f)),
        ((nb068AlphaDummy137), (nb068AlphaDummy138 f)),
        ((nb068AlphaDummy135), (nb068AlphaDummy136 f)),
        ((nb068AlphaDummy126), (nb068AlphaDummy128 f)),
        ((nb068AlphaDummy125), (nb068AlphaDummy127 f)),
        ((nb068AlphaDummy129), (nb068AlphaDummy130 f)),
        ((nb068AlphaDummy240), (nb068AlphaDummy242 f)),
        ((nb068AlphaDummy239), (nb068AlphaDummy241 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classEq
          (synCin (Class.cv (nb068AlphaDummy146)) (Class.cv (nb068AlphaDummy147)))
          (synC0)) (Wff.neg (Wff.classEq (Class.cv (nb068AlphaDummy145))
            (synCun (Class.cv (nb068AlphaDummy146)) (Class.cv (nb068AlphaDummy147))))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (nb068AlphaDummy149 f))
            (Class.cv (nb068AlphaDummy150 f))) (synC0)) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy148 f))
            (synCun (Class.cv (nb068AlphaDummy149 f))
              (Class.cv (nb068AlphaDummy150 f)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb068_alphaDummy_146_ne_153 (nb068_alphaDummy_149_ne_154 f) <|
              TAlphaVar.there nb068_alphaDummy_146_ne_151 (nb068_alphaDummy_149_ne_152 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb068AlphaDummy139))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb068AlphaDummy141 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb068_alphaDummy_147_ne_153 (nb068_alphaDummy_150_ne_154 f) <|
          TAlphaVar.there nb068_alphaDummy_147_ne_151 (nb068_alphaDummy_150_ne_152 f) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
  TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy139))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy141 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy139))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy141 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_146_ne_157 (nb068_alphaDummy_149_ne_158 f) <|
      TAlphaVar.there nb068_alphaDummy_146_ne_155 (nb068_alphaDummy_149_ne_156 f) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy139))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy141 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
  TAlphaVar.there nb068_alphaDummy_147_ne_159 (nb068_alphaDummy_150_ne_160 f) <|
  TAlphaVar.there nb068_alphaDummy_147_ne_155 (nb068_alphaDummy_150_ne_156 f) (TAlphaVar.here _ _ _)

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0067`. -/
@[expose]
noncomputable def nb068SplitAlpha0067 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy139), (nb068AlphaDummy141 f)),
        ((nb068AlphaDummy140), (nb068AlphaDummy142 f)),
        ((nb068AlphaDummy132), (nb068AlphaDummy134 f)),
        ((nb068AlphaDummy131), (nb068AlphaDummy133 f)),
        ((nb068AlphaDummy137), (nb068AlphaDummy138 f)),
        ((nb068AlphaDummy135), (nb068AlphaDummy136 f)),
        ((nb068AlphaDummy126), (nb068AlphaDummy128 f)),
        ((nb068AlphaDummy125), (nb068AlphaDummy127 f)),
        ((nb068AlphaDummy129), (nb068AlphaDummy130 f)),
        ((nb068AlphaDummy240), (nb068AlphaDummy242 f)),
        ((nb068AlphaDummy239), (nb068AlphaDummy241 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.neg (synWa (Wff.classMem (Class.cv (nb068AlphaDummy139))
            (Class.cv (nb068AlphaDummy132))) (Wff.classEq (Class.cv (nb068AlphaDummy140))
            (synCif (Wff.classMem (Class.cv (nb068AlphaDummy139)) (synCnnc))
              (synCplc (Class.cv (nb068AlphaDummy139)) (synC1c))
              (Class.cv (nb068AlphaDummy139))))))
      (Wff.neg (synWa (Wff.classMem (Class.cv (nb068AlphaDummy141 f))
            (Class.cv (nb068AlphaDummy134 f)))
          (Wff.classEq (Class.cv (nb068AlphaDummy142 f))
            (synCif (Wff.classMem (Class.cv (nb068AlphaDummy141 f)) (synCnnc))
              (synCplc (Class.cv (nb068AlphaDummy141 f)) (synC1c))
              (Class.cv (nb068AlphaDummy141 f)))))) :=
  (TAlphaWff.neg (TAlphaWff.conj (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
        (TAlphaClass.cv (TAlphaVar.there
            (show (nb068AlphaDummy132) ≠ (nb068AlphaDummy139) from (by
                unfold nb068AlphaDummy139;
                with_reducible
                  exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0132) 0))))
            (show (nb068AlphaDummy134 f) ≠ (nb068AlphaDummy141 f) from (by
                unfold nb068AlphaDummy141;
                with_reducible
                  exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0133 f) 0))))
            (TAlphaVar.there (show (nb068AlphaDummy132) ≠ (nb068AlphaDummy140) from (by
                  unfold nb068AlphaDummy140;
                  with_reducible
                    exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0132) 1))))
              (show (nb068AlphaDummy134 f) ≠ (nb068AlphaDummy142 f) from (by
                  unfold nb068AlphaDummy142;
                  with_reducible
                    exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0133 f) 1))))
              (TAlphaVar.here _ _ _))))) (TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.there
            (freshVar_injective (((Class.cv (nb068AlphaDummy132))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb068AlphaDummy134 f))).fv) (by decide))
            (TAlphaVar.here _ _ _))) (TAlphaClass.cab (TAlphaWff.imp (TAlphaWff.neg
              (TAlphaWff.conj (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                  (TAlphaClass.cab (TAlphaWff.ex (TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                          (TAlphaClass.cv (TAlphaVar.there
                              (show (nb068AlphaDummy139) ≠ (nb068AlphaDummy146) from (by
                                  unfold nb068AlphaDummy146;
                                  with_reducible
                                    exact
                                      (Nat.ne_of_lt
                                        (mem_lt_freshVar (nb068_support_mem_0136) 1))))
                              (show (nb068AlphaDummy141 f) ≠ (nb068AlphaDummy149 f) from
                                (by
                                  unfold nb068AlphaDummy149;
                                  with_reducible
                                    exact
                                      (Nat.ne_of_lt
                                        (mem_lt_freshVar (nb068_support_mem_0137 f) 1))))
                              (TAlphaVar.there
                                (show (nb068AlphaDummy139) ≠ (nb068AlphaDummy145) from (by
                                    unfold nb068AlphaDummy145;
                                    with_reducible
                                      exact
                                        (Nat.ne_of_lt
                                          (mem_lt_freshVar (nb068_support_mem_0136) 0)))) (show
                                  (nb068AlphaDummy141 f) ≠ (nb068AlphaDummy148 f) from (by
                                    unfold nb068AlphaDummy148;
                                    with_reducible
                                      exact
                                        (Nat.ne_of_lt
                                          (mem_lt_freshVar (nb068_support_mem_0137 f)
                                            0)))) (TAlphaVar.there
                                  (show (nb068AlphaDummy139) ≠ (nb068AlphaDummy143) from
                                    (by
                                      unfold nb068AlphaDummy143;
                                      with_reducible
                                        exact
                                          (Nat.ne_of_lt
                                            (mem_lt_freshVar (nb068_support_mem_0134)
                                              0)))) (show
                                    (nb068AlphaDummy141 f) ≠ (nb068AlphaDummy144 f) from
                                    (by
                                      unfold nb068AlphaDummy144;
                                      with_reducible
                                        exact
                                          (Nat.ne_of_lt
                                            (mem_lt_freshVar (nb068_support_mem_0135 f)
                                              0)))) (TAlphaVar.here _ _ _)))))) (TAlphaWff.ex
                          (TAlphaWff.conj
                            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                              (TAlphaClass.reflOfClosed
                                [((nb068AlphaDummy147), (nb068AlphaDummy150 f)),
                                  ((nb068AlphaDummy146), (nb068AlphaDummy149 f)),
                                  ((nb068AlphaDummy145), (nb068AlphaDummy148 f)),
                                  ((nb068AlphaDummy143), (nb068AlphaDummy144 f)),
                                  ((nb068AlphaDummy139), (nb068AlphaDummy141 f)),
                                  ((nb068AlphaDummy140), (nb068AlphaDummy142 f)),
                                  ((nb068AlphaDummy132), (nb068AlphaDummy134 f)),
                                  ((nb068AlphaDummy131), (nb068AlphaDummy133 f)),
                                  ((nb068AlphaDummy137), (nb068AlphaDummy138 f)),
                                  ((nb068AlphaDummy135), (nb068AlphaDummy136 f)),
                                  ((nb068AlphaDummy126), (nb068AlphaDummy128 f)),
                                  ((nb068AlphaDummy125), (nb068AlphaDummy127 f)),
                                  ((nb068AlphaDummy129), (nb068AlphaDummy130 f)),
                                  ((nb068AlphaDummy240), (nb068AlphaDummy242 f)),
                                  ((nb068AlphaDummy239), (nb068AlphaDummy241 f)),
                                  ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
                                  ((nb068AlphaDummy001), x), ((nb068AlphaDummy003),
                                    (nb068AlphaDummy004 x y f))]
                                (synC1c) (by simp only [fv_syn_c1c])))
                            (TAlphaWff.neg (nb068SplitAlpha0066 x y f))))))))
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.there
                      (show (nb068AlphaDummy139) ≠ (nb068AlphaDummy143) from (by
                          unfold nb068AlphaDummy143;
                          with_reducible
                            exact
                              (Nat.ne_of_lt
                                (mem_lt_freshVar (nb068_support_mem_0134) 0))))
                      (show (nb068AlphaDummy141 f) ≠ (nb068AlphaDummy144 f) from (by
                          unfold nb068AlphaDummy144;
                          with_reducible
                            exact
                              (Nat.ne_of_lt
                                (mem_lt_freshVar (nb068_support_mem_0135 f) 0))))
                      (TAlphaVar.here _ _ _))) (TAlphaClass.reflOfClosed
                    [((nb068AlphaDummy143), (nb068AlphaDummy144 f)),
                      ((nb068AlphaDummy139), (nb068AlphaDummy141 f)),
                      ((nb068AlphaDummy140), (nb068AlphaDummy142 f)),
                      ((nb068AlphaDummy132), (nb068AlphaDummy134 f)),
                      ((nb068AlphaDummy131), (nb068AlphaDummy133 f)),
                      ((nb068AlphaDummy137), (nb068AlphaDummy138 f)),
                      ((nb068AlphaDummy135), (nb068AlphaDummy136 f)),
                      ((nb068AlphaDummy126), (nb068AlphaDummy128 f)),
                      ((nb068AlphaDummy125), (nb068AlphaDummy127 f)),
                      ((nb068AlphaDummy129), (nb068AlphaDummy130 f)),
                      ((nb068AlphaDummy240), (nb068AlphaDummy242 f)),
                      ((nb068AlphaDummy239), (nb068AlphaDummy241 f)),
                      ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
                      ((nb068AlphaDummy001), x),
                      ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
                    (synCnnc) (by simp only [fv_syn_cnnc]))))) (TAlphaWff.conj
              (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cv
                  (TAlphaVar.there (show (nb068AlphaDummy139) ≠ (nb068AlphaDummy143) from
                      (by
                        unfold nb068AlphaDummy143;
                        with_reducible
                          exact
                            (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0134) 0))))
                    (show (nb068AlphaDummy141 f) ≠ (nb068AlphaDummy144 f) from (by
                        unfold nb068AlphaDummy144;
                        with_reducible
                          exact
                            (Nat.ne_of_lt
                              (mem_lt_freshVar (nb068_support_mem_0135 f) 0))))
                    (TAlphaVar.here _ _ _)))) (TAlphaWff.neg (TAlphaWff.classMem (TAlphaClass.cv
                    (TAlphaVar.there
                      (show (nb068AlphaDummy139) ≠ (nb068AlphaDummy143) from (by
                          unfold nb068AlphaDummy143;
                          with_reducible
                            exact
                              (Nat.ne_of_lt
                                (mem_lt_freshVar (nb068_support_mem_0134) 0))))
                      (show (nb068AlphaDummy141 f) ≠ (nb068AlphaDummy144 f) from (by
                          unfold nb068AlphaDummy144;
                          with_reducible
                            exact
                              (Nat.ne_of_lt
                                (mem_lt_freshVar (nb068_support_mem_0135 f) 0))))
                      (TAlphaVar.here _ _ _))) (TAlphaClass.reflOfClosed
                    [((nb068AlphaDummy143), (nb068AlphaDummy144 f)),
                      ((nb068AlphaDummy139), (nb068AlphaDummy141 f)),
                      ((nb068AlphaDummy140), (nb068AlphaDummy142 f)),
                      ((nb068AlphaDummy132), (nb068AlphaDummy134 f)),
                      ((nb068AlphaDummy131), (nb068AlphaDummy133 f)),
                      ((nb068AlphaDummy137), (nb068AlphaDummy138 f)),
                      ((nb068AlphaDummy135), (nb068AlphaDummy136 f)),
                      ((nb068AlphaDummy126), (nb068AlphaDummy128 f)),
                      ((nb068AlphaDummy125), (nb068AlphaDummy127 f)),
                      ((nb068AlphaDummy129), (nb068AlphaDummy130 f)),
                      ((nb068AlphaDummy240), (nb068AlphaDummy242 f)),
                      ((nb068AlphaDummy239), (nb068AlphaDummy241 f)),
                      ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
                      ((nb068AlphaDummy001), x),
                      ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
                    (synCnnc) (by simp only [fv_syn_cnnc]))))))))))


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
