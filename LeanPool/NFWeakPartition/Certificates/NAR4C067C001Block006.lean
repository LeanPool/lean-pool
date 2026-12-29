/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C067C001Block005

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C067C001Part026`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb067_split_alpha_0057`. -/
@[expose]
noncomputable def nb067SplitAlpha0057 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb067AlphaDummy213), (nb067AlphaDummy215 f)),
        ((nb067AlphaDummy214), (nb067AlphaDummy216 f)),
        ((nb067AlphaDummy239), (nb067AlphaDummy240 f)),
        ((nb067AlphaDummy237), (nb067AlphaDummy238 f)),
        ((nb067AlphaDummy206), (nb067AlphaDummy208 f)),
        ((nb067AlphaDummy205), (nb067AlphaDummy207 f)),
        ((nb067AlphaDummy235), (nb067AlphaDummy236 f)),
        ((nb067AlphaDummy209), (nb067AlphaDummy210 f)),
        ((nb067AlphaDummy164), (nb067AlphaDummy166 f)),
        ((nb067AlphaDummy163), (nb067AlphaDummy165 f)),
        ((nb067AlphaDummy167), (nb067AlphaDummy168 f)),
        ((nb067AlphaDummy085), (nb067AlphaDummy088 f)),
        ((nb067AlphaDummy084), (nb067AlphaDummy087 f)),
        ((nb067AlphaDummy083), (nb067AlphaDummy086 f)),
        ((nb067AlphaDummy089), (nb067AlphaDummy090 f)),
        ((nb067AlphaDummy000), f),
        ((nb067AlphaDummy003), (nb067AlphaDummy004 x y f)),
        ((nb067AlphaDummy002), y), ((nb067AlphaDummy001), x),
        ((nb067AlphaDummy005), (nb067AlphaDummy006 x y f))]
      (Wff.classEq (Class.cv (nb067AlphaDummy214))
        (synCif (Wff.classMem (Class.cv (nb067AlphaDummy213)) (synCnnc))
          (synCplc (Class.cv (nb067AlphaDummy213)) (synC1c))
          (Class.cv (nb067AlphaDummy213))))
      (Wff.classEq (Class.cv (nb067AlphaDummy216 f))
        (synCif (Wff.classMem (Class.cv (nb067AlphaDummy215 f)) (synCnnc))
          (synCplc (Class.cv (nb067AlphaDummy215 f)) (synC1c))
          (Class.cv (nb067AlphaDummy215 f)))) :=
  (TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.there
        (freshVar_injective (((Class.cv (nb067AlphaDummy206))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb067AlphaDummy208 f))).fv) (by decide))
        (TAlphaVar.here _ _ _))) (TAlphaClass.cab (TAlphaWff.imp (TAlphaWff.neg (TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cab
                (TAlphaWff.ex (TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cv
                        (TAlphaVar.there
                          (show (nb067AlphaDummy213) ≠ (nb067AlphaDummy220) from (by
                              unfold nb067AlphaDummy220;
                              with_reducible
                                exact
                                  (Nat.ne_of_lt
                                    (mem_lt_freshVar (nb067_support_mem_0224) 1))))
                          (show (nb067AlphaDummy215 f) ≠ (nb067AlphaDummy223 f) from (by
                              unfold nb067AlphaDummy223;
                              with_reducible
                                exact
                                  (Nat.ne_of_lt
                                    (mem_lt_freshVar (nb067_support_mem_0225 f) 1))))
                          (TAlphaVar.there
                            (show (nb067AlphaDummy213) ≠ (nb067AlphaDummy219) from (by
                                unfold nb067AlphaDummy219;
                                with_reducible
                                  exact
                                    (Nat.ne_of_lt
                                      (mem_lt_freshVar (nb067_support_mem_0224) 0))))
                            (show (nb067AlphaDummy215 f) ≠ (nb067AlphaDummy222 f) from (by
                                unfold nb067AlphaDummy222;
                                with_reducible
                                  exact
                                    (Nat.ne_of_lt
                                      (mem_lt_freshVar (nb067_support_mem_0225 f) 0))))
                            (TAlphaVar.there
                              (show (nb067AlphaDummy213) ≠ (nb067AlphaDummy217) from (by
                                  unfold nb067AlphaDummy217;
                                  with_reducible
                                    exact
                                      (Nat.ne_of_lt
                                        (mem_lt_freshVar (nb067_support_mem_0222) 0))))
                              (show (nb067AlphaDummy215 f) ≠ (nb067AlphaDummy218 f) from
                                (by
                                  unfold nb067AlphaDummy218;
                                  with_reducible
                                    exact
                                      (Nat.ne_of_lt
                                        (mem_lt_freshVar (nb067_support_mem_0223 f) 0))))
                              (TAlphaVar.here _ _ _)))))) (TAlphaWff.ex (TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                          (TAlphaClass.reflOfClosed
                            [((nb067AlphaDummy221), (nb067AlphaDummy224 f)),
                              ((nb067AlphaDummy220), (nb067AlphaDummy223 f)),
                              ((nb067AlphaDummy219), (nb067AlphaDummy222 f)),
                              ((nb067AlphaDummy217), (nb067AlphaDummy218 f)),
                              ((nb067AlphaDummy213), (nb067AlphaDummy215 f)),
                              ((nb067AlphaDummy214), (nb067AlphaDummy216 f)),
                              ((nb067AlphaDummy239), (nb067AlphaDummy240 f)),
                              ((nb067AlphaDummy237), (nb067AlphaDummy238 f)),
                              ((nb067AlphaDummy206), (nb067AlphaDummy208 f)),
                              ((nb067AlphaDummy205), (nb067AlphaDummy207 f)),
                              ((nb067AlphaDummy235), (nb067AlphaDummy236 f)),
                              ((nb067AlphaDummy209), (nb067AlphaDummy210 f)),
                              ((nb067AlphaDummy164), (nb067AlphaDummy166 f)),
                              ((nb067AlphaDummy163), (nb067AlphaDummy165 f)),
                              ((nb067AlphaDummy167), (nb067AlphaDummy168 f)),
                              ((nb067AlphaDummy085), (nb067AlphaDummy088 f)),
                              ((nb067AlphaDummy084), (nb067AlphaDummy087 f)),
                              ((nb067AlphaDummy083), (nb067AlphaDummy086 f)),
                              ((nb067AlphaDummy089), (nb067AlphaDummy090 f)),
                              ((nb067AlphaDummy000), f),
                              ((nb067AlphaDummy003), (nb067AlphaDummy004 x y f)),
                              ((nb067AlphaDummy002), y), ((nb067AlphaDummy001), x),
                              ((nb067AlphaDummy005), (nb067AlphaDummy006 x y f))]
                            (synC1c) (by simp only [fv_syn_c1c])))
                        (TAlphaWff.neg (nb067SplitAlpha0056 x y f)))))))) (TAlphaWff.classMem
              (TAlphaClass.cv (TAlphaVar.there
                  (show (nb067AlphaDummy213) ≠ (nb067AlphaDummy217) from (by
                      unfold nb067AlphaDummy217;
                      with_reducible
                        exact
                          (Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0222) 0))))
                  (show (nb067AlphaDummy215 f) ≠ (nb067AlphaDummy218 f) from (by
                      unfold nb067AlphaDummy218;
                      with_reducible
                        exact
                          (Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0223 f) 0))))
                  (TAlphaVar.here _ _ _))) (TAlphaClass.reflOfClosed
                [((nb067AlphaDummy217), (nb067AlphaDummy218 f)),
                  ((nb067AlphaDummy213), (nb067AlphaDummy215 f)),
                  ((nb067AlphaDummy214), (nb067AlphaDummy216 f)),
                  ((nb067AlphaDummy239), (nb067AlphaDummy240 f)),
                  ((nb067AlphaDummy237), (nb067AlphaDummy238 f)),
                  ((nb067AlphaDummy206), (nb067AlphaDummy208 f)),
                  ((nb067AlphaDummy205), (nb067AlphaDummy207 f)),
                  ((nb067AlphaDummy235), (nb067AlphaDummy236 f)),
                  ((nb067AlphaDummy209), (nb067AlphaDummy210 f)),
                  ((nb067AlphaDummy164), (nb067AlphaDummy166 f)),
                  ((nb067AlphaDummy163), (nb067AlphaDummy165 f)),
                  ((nb067AlphaDummy167), (nb067AlphaDummy168 f)),
                  ((nb067AlphaDummy085), (nb067AlphaDummy088 f)),
                  ((nb067AlphaDummy084), (nb067AlphaDummy087 f)),
                  ((nb067AlphaDummy083), (nb067AlphaDummy086 f)),
                  ((nb067AlphaDummy089), (nb067AlphaDummy090 f)),
                  ((nb067AlphaDummy000), f),
                  ((nb067AlphaDummy003), (nb067AlphaDummy004 x y f)),
                  ((nb067AlphaDummy002), y), ((nb067AlphaDummy001), x),
                  ((nb067AlphaDummy005), (nb067AlphaDummy006 x y f))]
                (synCnnc) (by simp only [fv_syn_cnnc]))))) (TAlphaWff.conj
          (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cv
              (TAlphaVar.there (show (nb067AlphaDummy213) ≠ (nb067AlphaDummy217) from (by
                    unfold nb067AlphaDummy217;
                    with_reducible
                      exact (Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0222) 0))))
                (show (nb067AlphaDummy215 f) ≠ (nb067AlphaDummy218 f) from (by
                    unfold nb067AlphaDummy218;
                    with_reducible
                      exact
                        (Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0223 f) 0))))
                (TAlphaVar.here _ _ _)))) (TAlphaWff.neg (TAlphaWff.classMem (TAlphaClass.cv
                (TAlphaVar.there (show (nb067AlphaDummy213) ≠ (nb067AlphaDummy217) from
                    (by
                      unfold nb067AlphaDummy217;
                      with_reducible
                        exact
                          (Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0222) 0))))
                  (show (nb067AlphaDummy215 f) ≠ (nb067AlphaDummy218 f) from (by
                      unfold nb067AlphaDummy218;
                      with_reducible
                        exact
                          (Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0223 f) 0))))
                  (TAlphaVar.here _ _ _))) (TAlphaClass.reflOfClosed
                [((nb067AlphaDummy217), (nb067AlphaDummy218 f)),
                  ((nb067AlphaDummy213), (nb067AlphaDummy215 f)),
                  ((nb067AlphaDummy214), (nb067AlphaDummy216 f)),
                  ((nb067AlphaDummy239), (nb067AlphaDummy240 f)),
                  ((nb067AlphaDummy237), (nb067AlphaDummy238 f)),
                  ((nb067AlphaDummy206), (nb067AlphaDummy208 f)),
                  ((nb067AlphaDummy205), (nb067AlphaDummy207 f)),
                  ((nb067AlphaDummy235), (nb067AlphaDummy236 f)),
                  ((nb067AlphaDummy209), (nb067AlphaDummy210 f)),
                  ((nb067AlphaDummy164), (nb067AlphaDummy166 f)),
                  ((nb067AlphaDummy163), (nb067AlphaDummy165 f)),
                  ((nb067AlphaDummy167), (nb067AlphaDummy168 f)),
                  ((nb067AlphaDummy085), (nb067AlphaDummy088 f)),
                  ((nb067AlphaDummy084), (nb067AlphaDummy087 f)),
                  ((nb067AlphaDummy083), (nb067AlphaDummy086 f)),
                  ((nb067AlphaDummy089), (nb067AlphaDummy090 f)),
                  ((nb067AlphaDummy000), f),
                  ((nb067AlphaDummy003), (nb067AlphaDummy004 x y f)),
                  ((nb067AlphaDummy002), y), ((nb067AlphaDummy001), x),
                  ((nb067AlphaDummy005), (nb067AlphaDummy006 x y f))]
                (synCnnc) (by simp only [fv_syn_cnnc]))))))))

theorem nb067_alphaDummy_163_ne_206 : nb067AlphaDummy163 ≠ nb067AlphaDummy206 := by
  unfold nb067AlphaDummy206
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0242 1)

theorem nb067_alphaDummy_165_ne_208 (f : Var) :
    (nb067AlphaDummy165 f) ≠ (nb067AlphaDummy208 f) := by
  unfold nb067AlphaDummy208
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0244 f) 1)

theorem nb067_alphaDummy_163_ne_205 : nb067AlphaDummy163 ≠ nb067AlphaDummy205 := by
  unfold nb067AlphaDummy205
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0242 0)

theorem nb067_alphaDummy_165_ne_207 (f : Var) :
    (nb067AlphaDummy165 f) ≠ (nb067AlphaDummy207 f) := by
  unfold nb067AlphaDummy207
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0244 f) 0)

theorem nb067_alphaDummy_163_ne_235 : nb067AlphaDummy163 ≠ nb067AlphaDummy235 := by
  unfold nb067AlphaDummy235
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0246 0)

theorem nb067_alphaDummy_165_ne_236 (f : Var) :
    (nb067AlphaDummy165 f) ≠ (nb067AlphaDummy236 f) := by
  unfold nb067AlphaDummy236
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0247 f) 0)

theorem nb067_alphaDummy_163_ne_209 : nb067AlphaDummy163 ≠ nb067AlphaDummy209 := by
  unfold nb067AlphaDummy209
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0243 0)

theorem nb067_alphaDummy_165_ne_210 (f : Var) :
    (nb067AlphaDummy165 f) ≠ (nb067AlphaDummy210 f) := by
  unfold nb067AlphaDummy210
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0245 f) 0)

theorem nb067_alphaDummy_206_ne_239 : nb067AlphaDummy206 ≠ nb067AlphaDummy239 := by
  unfold nb067AlphaDummy239
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0250 0)

theorem nb067_alphaDummy_208_ne_240 (f : Var) :
    (nb067AlphaDummy208 f) ≠ (nb067AlphaDummy240 f) := by
  unfold nb067AlphaDummy240
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0251 f) 0)

theorem nb067_alphaDummy_206_ne_237 : nb067AlphaDummy206 ≠ nb067AlphaDummy237 := by
  unfold nb067AlphaDummy237
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0248 0)

theorem nb067_alphaDummy_208_ne_238 (f : Var) :
    (nb067AlphaDummy208 f) ≠ (nb067AlphaDummy238 f) := by
  unfold nb067AlphaDummy238
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0249 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb067_split_alpha_0058`. -/
@[expose]
noncomputable def nb067SplitAlpha0058 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb067AlphaDummy235), (nb067AlphaDummy236 f)),
        ((nb067AlphaDummy209), (nb067AlphaDummy210 f)),
        ((nb067AlphaDummy164), (nb067AlphaDummy166 f)),
        ((nb067AlphaDummy163), (nb067AlphaDummy165 f)),
        ((nb067AlphaDummy167), (nb067AlphaDummy168 f)),
        ((nb067AlphaDummy085), (nb067AlphaDummy088 f)),
        ((nb067AlphaDummy084), (nb067AlphaDummy087 f)),
        ((nb067AlphaDummy083), (nb067AlphaDummy086 f)),
        ((nb067AlphaDummy089), (nb067AlphaDummy090 f)),
        ((nb067AlphaDummy000), f),
        ((nb067AlphaDummy003), (nb067AlphaDummy004 x y f)),
        ((nb067AlphaDummy002), y), ((nb067AlphaDummy001), x),
        ((nb067AlphaDummy005), (nb067AlphaDummy006 x y f))]
      (Wff.imp (Wff.classMem (Class.cv (nb067AlphaDummy235))
          (Class.cab (nb067AlphaDummy205)
            (synWrex (nb067AlphaDummy206) (Class.cv (nb067AlphaDummy163))
              (Wff.classEq (Class.cv (nb067AlphaDummy205))
                (synCun (synCphi (Class.cv (nb067AlphaDummy206))) (synCsn (synC0c)))))))
        (Wff.neg (Wff.classMem (Class.cv (nb067AlphaDummy235))
            (Class.cab (nb067AlphaDummy205)
              (synWrex (nb067AlphaDummy206) (Class.cv (nb067AlphaDummy163))
                (Wff.classEq (Class.cv (nb067AlphaDummy205))
                  (synCun (synCphi (Class.cv (nb067AlphaDummy206)))
                    (synCsn (synC0c)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb067AlphaDummy236 f))
          (Class.cab (nb067AlphaDummy207 f)
            (synWrex (nb067AlphaDummy208 f) (Class.cv (nb067AlphaDummy165 f))
              (Wff.classEq (Class.cv (nb067AlphaDummy207 f))
                (synCun (synCphi (Class.cv (nb067AlphaDummy208 f)))
                  (synCsn (synC0c))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb067AlphaDummy236 f))
            (Class.cab (nb067AlphaDummy207 f)
              (synWrex (nb067AlphaDummy208 f) (Class.cv (nb067AlphaDummy165 f))
                (Wff.classEq (Class.cv (nb067AlphaDummy207 f))
                  (synCun (synCphi (Class.cv (nb067AlphaDummy208 f)))
                    (synCsn (synC0c))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb067_alphaDummy_163_ne_206 (nb067_alphaDummy_165_ne_208 f) <|
      TAlphaVar.there nb067_alphaDummy_163_ne_205 (nb067_alphaDummy_165_ne_207 f) <|
      TAlphaVar.there nb067_alphaDummy_163_ne_235 (nb067_alphaDummy_165_ne_236 f) <|
      TAlphaVar.there nb067_alphaDummy_163_ne_209 (nb067_alphaDummy_165_ne_210 f) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb067AlphaDummy000))).fv) (by decide))
        (freshVar_injective (((Class.cv f)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb067AlphaDummy164))).fv ∪ ((Class.cv
            (nb067AlphaDummy163))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb067AlphaDummy166 f))).fv ∪ ((Class.cv (nb067AlphaDummy165
            f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <|
      TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb067_alphaDummy_206_ne_213 (nb067_alphaDummy_208_ne_215 f) <|
          TAlphaVar.there nb067_alphaDummy_206_ne_214 (nb067_alphaDummy_208_ne_216 f) <|
          TAlphaVar.there nb067_alphaDummy_206_ne_239 (nb067_alphaDummy_208_ne_240 f) <|
          TAlphaVar.there nb067_alphaDummy_206_ne_237 (nb067_alphaDummy_208_ne_238 f) <|
          TAlphaVar.here _ _ _)
        (nb067SplitAlpha0057 x y f)) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])

theorem nb067_alphaDummy_164_ne_167 : nb067AlphaDummy164 ≠ nb067AlphaDummy167 := by
  unfold nb067AlphaDummy167
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0174 0)

theorem nb067_alphaDummy_166_ne_168 (f : Var) :
    (nb067AlphaDummy166 f) ≠ (nb067AlphaDummy168 f) := by
  unfold nb067AlphaDummy168
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0175 f) 0)

theorem nb067_alphaDummy_163_ne_167 : nb067AlphaDummy163 ≠ nb067AlphaDummy167 := by
  unfold nb067AlphaDummy167
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0172 0)

theorem nb067_alphaDummy_165_ne_168 (f : Var) :
    (nb067AlphaDummy165 f) ≠ (nb067AlphaDummy168 f) := by
  unfold nb067AlphaDummy168
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0173 f) 0)

theorem nb067_alphaDummy_163_ne_170 : nb067AlphaDummy163 ≠ nb067AlphaDummy170 := by
  unfold nb067AlphaDummy170
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0176 1)

theorem nb067_alphaDummy_165_ne_172 (f : Var) :
    (nb067AlphaDummy165 f) ≠ (nb067AlphaDummy172 f) := by
  unfold nb067AlphaDummy172
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0178 f) 1)

theorem nb067_alphaDummy_163_ne_169 : nb067AlphaDummy163 ≠ nb067AlphaDummy169 := by
  unfold nb067AlphaDummy169
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0176 0)

theorem nb067_alphaDummy_165_ne_171 (f : Var) :
    (nb067AlphaDummy165 f) ≠ (nb067AlphaDummy171 f) := by
  unfold nb067AlphaDummy171
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0178 f) 0)

theorem nb067_alphaDummy_163_ne_175 : nb067AlphaDummy163 ≠ nb067AlphaDummy175 := by
  unfold nb067AlphaDummy175
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0180 0)

theorem nb067_alphaDummy_165_ne_176 (f : Var) :
    (nb067AlphaDummy165 f) ≠ (nb067AlphaDummy176 f) := by
  unfold nb067AlphaDummy176
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0181 f) 0)

theorem nb067_alphaDummy_163_ne_173 : nb067AlphaDummy163 ≠ nb067AlphaDummy173 := by
  unfold nb067AlphaDummy173
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0177 0)

theorem nb067_alphaDummy_165_ne_174 (f : Var) :
    (nb067AlphaDummy165 f) ≠ (nb067AlphaDummy174 f) := by
  unfold nb067AlphaDummy174
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0179 f) 0)

theorem nb067_alphaDummy_164_ne_206 : nb067AlphaDummy164 ≠ nb067AlphaDummy206 := by
  unfold nb067AlphaDummy206
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0214 1)

theorem nb067_alphaDummy_166_ne_208 (f : Var) :
    (nb067AlphaDummy166 f) ≠ (nb067AlphaDummy208 f) := by
  unfold nb067AlphaDummy208
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0216 f) 1)

theorem nb067_alphaDummy_164_ne_205 : nb067AlphaDummy164 ≠ nb067AlphaDummy205 := by
  unfold nb067AlphaDummy205
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0214 0)

theorem nb067_alphaDummy_166_ne_207 (f : Var) :
    (nb067AlphaDummy166 f) ≠ (nb067AlphaDummy207 f) := by
  unfold nb067AlphaDummy207
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0216 f) 0)

theorem nb067_alphaDummy_164_ne_211 : nb067AlphaDummy164 ≠ nb067AlphaDummy211 := by
  unfold nb067AlphaDummy211
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0218 0)

theorem nb067_alphaDummy_166_ne_212 (f : Var) :
    (nb067AlphaDummy166 f) ≠ (nb067AlphaDummy212 f) := by
  unfold nb067AlphaDummy212
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0219 f) 0)

theorem nb067_alphaDummy_164_ne_209 : nb067AlphaDummy164 ≠ nb067AlphaDummy209 := by
  unfold nb067AlphaDummy209
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0215 0)

theorem nb067_alphaDummy_166_ne_210 (f : Var) :
    (nb067AlphaDummy166 f) ≠ (nb067AlphaDummy210 f) := by
  unfold nb067AlphaDummy210
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0217 f) 0)

theorem nb067_alphaDummy_000_ne_164 : nb067AlphaDummy000 ≠ nb067AlphaDummy164 := by
  unfold nb067AlphaDummy164
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0262 1)

theorem nb067_alphaDummy_f_ne_166 (f : Var) : f ≠ (nb067AlphaDummy166 f) := by
  unfold nb067AlphaDummy166
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0263 f) 1)

theorem nb067_alphaDummy_000_ne_163 : nb067AlphaDummy000 ≠ nb067AlphaDummy163 := by
  unfold nb067AlphaDummy163
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0262 0)

theorem nb067_alphaDummy_f_ne_165 (f : Var) : f ≠ (nb067AlphaDummy165 f) := by
  unfold nb067AlphaDummy165
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0263 f) 0)

theorem nb067_alphaDummy_000_ne_167 : nb067AlphaDummy000 ≠ nb067AlphaDummy167 := by
  unfold nb067AlphaDummy167
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0260 0)

theorem nb067_alphaDummy_f_ne_168 (f : Var) : f ≠ (nb067AlphaDummy168 f) := by
  unfold nb067AlphaDummy168
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0261 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb067_split_alpha_0059`. -/
@[expose]
noncomputable def nb067SplitAlpha0059 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb067AlphaDummy164), (nb067AlphaDummy166 f)),
        ((nb067AlphaDummy163), (nb067AlphaDummy165 f)),
        ((nb067AlphaDummy167), (nb067AlphaDummy168 f)),
        ((nb067AlphaDummy085), (nb067AlphaDummy088 f)),
        ((nb067AlphaDummy084), (nb067AlphaDummy087 f)),
        ((nb067AlphaDummy083), (nb067AlphaDummy086 f)),
        ((nb067AlphaDummy089), (nb067AlphaDummy090 f)),
        ((nb067AlphaDummy000), f),
        ((nb067AlphaDummy003), (nb067AlphaDummy004 x y f)),
        ((nb067AlphaDummy002), y), ((nb067AlphaDummy001), x),
        ((nb067AlphaDummy005), (nb067AlphaDummy006 x y f))]
      (Wff.imp (Wff.classEq (Class.cv (nb067AlphaDummy167))
          (synCop (Class.cv (nb067AlphaDummy163)) (Class.cv (nb067AlphaDummy164))))
        (Wff.neg (synWbr (Class.cv (nb067AlphaDummy164)) (Class.cv (nb067AlphaDummy000))
            (Class.cv (nb067AlphaDummy163)))))
      (Wff.imp (Wff.classEq (Class.cv (nb067AlphaDummy168 f))
          (synCop (Class.cv (nb067AlphaDummy165 f)) (Class.cv (nb067AlphaDummy166 f))))
        (Wff.neg (synWbr (Class.cv (nb067AlphaDummy166 f)) (Class.cv f)
            (Class.cv (nb067AlphaDummy165 f))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there (Ne.symm nb067_alphaDummy_164_ne_167)
            (Ne.symm (nb067_alphaDummy_166_ne_168 f)) <| TAlphaVar.there
            (Ne.symm nb067_alphaDummy_163_ne_167) (Ne.symm (nb067_alphaDummy_165_ne_168 f)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb067_alphaDummy_163_ne_170 (nb067_alphaDummy_165_ne_172 f) <|
              TAlphaVar.there nb067_alphaDummy_163_ne_169 (nb067_alphaDummy_165_ne_171 f) <|
              TAlphaVar.there nb067_alphaDummy_163_ne_175 (nb067_alphaDummy_165_ne_176 f) <|
              TAlphaVar.there nb067_alphaDummy_163_ne_173 (nb067_alphaDummy_165_ne_174 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb067AlphaDummy000))).fv) (by decide))
                (freshVar_injective (((Class.cv f)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb067AlphaDummy163))).fv ∪ ((Class.cv
                    (nb067AlphaDummy164))).fv) (by decide))
                (freshVar_injective (((Class.cv (nb067AlphaDummy165 f))).fv ∪ ((Class.cv
                    (nb067AlphaDummy166 f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.cab (TAlphaWff.ex (TAlphaWff.neg (nb067SplitAlpha0050 x y f)))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg (TAlphaWff.neg (nb067SplitAlpha0053 x y f))) <| TAlphaWff.neg <|
  TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb067_alphaDummy_164_ne_206 (nb067_alphaDummy_166_ne_208 f) <|
              TAlphaVar.there nb067_alphaDummy_164_ne_205 (nb067_alphaDummy_166_ne_207 f) <|
              TAlphaVar.there nb067_alphaDummy_164_ne_211 (nb067_alphaDummy_166_ne_212 f) <|
              TAlphaVar.there nb067_alphaDummy_164_ne_209 (nb067_alphaDummy_166_ne_210 f) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb067AlphaDummy164))).fv ∪ ((Class.cv
                    (nb067AlphaDummy163))).fv) (by decide))
                (freshVar_injective (((Class.cv (nb067AlphaDummy166 f))).fv ∪ ((Class.cv
                    (nb067AlphaDummy165 f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.cab (TAlphaWff.ex (TAlphaWff.neg (nb067SplitAlpha0055 x y f)))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg (TAlphaWff.neg (nb067SplitAlpha0058 x y f))) <| TAlphaClass.cv <|
  TAlphaVar.there nb067_alphaDummy_000_ne_164 (nb067_alphaDummy_f_ne_166 f) <|
  TAlphaVar.there nb067_alphaDummy_000_ne_163 (nb067_alphaDummy_f_ne_165 f) <|
  TAlphaVar.there nb067_alphaDummy_000_ne_167 (nb067_alphaDummy_f_ne_168 f) <|
  TAlphaVar.there nb067_alphaDummy_000_ne_085 (nb067_alphaDummy_f_ne_088 f) <|
  TAlphaVar.there nb067_alphaDummy_000_ne_084 (nb067_alphaDummy_f_ne_087 f) <|
  TAlphaVar.there nb067_alphaDummy_000_ne_083 (nb067_alphaDummy_f_ne_086 f) <|
  TAlphaVar.there nb067_alphaDummy_000_ne_089 (nb067_alphaDummy_f_ne_090 f) (TAlphaVar.here _ _ _)

theorem nb067_alphaDummy_256_ne_263 : nb067AlphaDummy256 ≠ nb067AlphaDummy263 := by
  unfold nb067AlphaDummy263
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0278 0)

theorem nb067_alphaDummy_259_ne_264 (f : Var) :
    (nb067AlphaDummy259 f) ≠ (nb067AlphaDummy264 f) := by
  unfold nb067AlphaDummy264
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0279 f) 0)

theorem nb067_alphaDummy_256_ne_261 : nb067AlphaDummy256 ≠ nb067AlphaDummy261 := by
  unfold nb067AlphaDummy261
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0276 0)

theorem nb067_alphaDummy_259_ne_262 (f : Var) :
    (nb067AlphaDummy259 f) ≠ (nb067AlphaDummy262 f) := by
  unfold nb067AlphaDummy262
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0277 f) 0)

theorem nb067_alphaDummy_257_ne_263 : nb067AlphaDummy257 ≠ nb067AlphaDummy263 := by
  unfold nb067AlphaDummy263
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0282 0)

theorem nb067_alphaDummy_260_ne_264 (f : Var) :
    (nb067AlphaDummy260 f) ≠ (nb067AlphaDummy264 f) := by
  unfold nb067AlphaDummy264
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0283 f) 0)

theorem nb067_alphaDummy_257_ne_261 : nb067AlphaDummy257 ≠ nb067AlphaDummy261 := by
  unfold nb067AlphaDummy261
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0280 0)

theorem nb067_alphaDummy_260_ne_262 (f : Var) :
    (nb067AlphaDummy260 f) ≠ (nb067AlphaDummy262 f) := by
  unfold nb067AlphaDummy262
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0281 f) 0)

theorem nb067_alphaDummy_256_ne_267 : nb067AlphaDummy256 ≠ nb067AlphaDummy267 := by
  unfold nb067AlphaDummy267
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0286 0)

theorem nb067_alphaDummy_259_ne_268 (f : Var) :
    (nb067AlphaDummy259 f) ≠ (nb067AlphaDummy268 f) := by
  unfold nb067AlphaDummy268
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0287 f) 0)

theorem nb067_alphaDummy_256_ne_265 : nb067AlphaDummy256 ≠ nb067AlphaDummy265 := by
  unfold nb067AlphaDummy265
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0284 0)

theorem nb067_alphaDummy_259_ne_266 (f : Var) :
    (nb067AlphaDummy259 f) ≠ (nb067AlphaDummy266 f) := by
  unfold nb067AlphaDummy266
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0285 f) 0)

theorem nb067_alphaDummy_257_ne_269 : nb067AlphaDummy257 ≠ nb067AlphaDummy269 := by
  unfold nb067AlphaDummy269
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0290 0)

theorem nb067_alphaDummy_260_ne_270 (f : Var) :
    (nb067AlphaDummy260 f) ≠ (nb067AlphaDummy270 f) := by
  unfold nb067AlphaDummy270
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0291 f) 0)

theorem nb067_alphaDummy_257_ne_265 : nb067AlphaDummy257 ≠ nb067AlphaDummy265 := by
  unfold nb067AlphaDummy265
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0288 0)

theorem nb067_alphaDummy_260_ne_266 (f : Var) :
    (nb067AlphaDummy260 f) ≠ (nb067AlphaDummy266 f) := by
  unfold nb067AlphaDummy266
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0289 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb067_split_alpha_0060`. -/
@[expose]
noncomputable def nb067SplitAlpha0060 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb067AlphaDummy257), (nb067AlphaDummy260 f)),
        ((nb067AlphaDummy256), (nb067AlphaDummy259 f)),
        ((nb067AlphaDummy255), (nb067AlphaDummy258 f)),
        ((nb067AlphaDummy253), (nb067AlphaDummy254 f)),
        ((nb067AlphaDummy249), (nb067AlphaDummy251 f)),
        ((nb067AlphaDummy250), (nb067AlphaDummy252 f)),
        ((nb067AlphaDummy242), (nb067AlphaDummy244 f)),
        ((nb067AlphaDummy241), (nb067AlphaDummy243 f)),
        ((nb067AlphaDummy247), (nb067AlphaDummy248 f)),
        ((nb067AlphaDummy245), (nb067AlphaDummy246 f)),
        ((nb067AlphaDummy085), (nb067AlphaDummy088 f)),
        ((nb067AlphaDummy084), (nb067AlphaDummy087 f)),
        ((nb067AlphaDummy083), (nb067AlphaDummy086 f)),
        ((nb067AlphaDummy089), (nb067AlphaDummy090 f)),
        ((nb067AlphaDummy000), f),
        ((nb067AlphaDummy003), (nb067AlphaDummy004 x y f)),
        ((nb067AlphaDummy002), y), ((nb067AlphaDummy001), x),
        ((nb067AlphaDummy005), (nb067AlphaDummy006 x y f))]
      (Wff.imp (Wff.classEq
          (synCin (Class.cv (nb067AlphaDummy256)) (Class.cv (nb067AlphaDummy257)))
          (synC0)) (Wff.neg (Wff.classEq (Class.cv (nb067AlphaDummy255))
            (synCun (Class.cv (nb067AlphaDummy256)) (Class.cv (nb067AlphaDummy257))))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (nb067AlphaDummy259 f))
            (Class.cv (nb067AlphaDummy260 f))) (synC0)) (Wff.neg
          (Wff.classEq (Class.cv (nb067AlphaDummy258 f))
            (synCun (Class.cv (nb067AlphaDummy259 f))
              (Class.cv (nb067AlphaDummy260 f)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb067_alphaDummy_256_ne_263 (nb067_alphaDummy_259_ne_264 f) <|
              TAlphaVar.there nb067_alphaDummy_256_ne_261 (nb067_alphaDummy_259_ne_262 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb067AlphaDummy249))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb067AlphaDummy251 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb067_alphaDummy_257_ne_263 (nb067_alphaDummy_260_ne_264 f) <|
          TAlphaVar.there nb067_alphaDummy_257_ne_261 (nb067_alphaDummy_260_ne_262 f) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
  TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb067AlphaDummy249))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb067AlphaDummy251 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (nb067AlphaDummy249))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb067AlphaDummy251 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb067_alphaDummy_256_ne_267 (nb067_alphaDummy_259_ne_268 f) <|
      TAlphaVar.there nb067_alphaDummy_256_ne_265 (nb067_alphaDummy_259_ne_266 f) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb067AlphaDummy249))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb067AlphaDummy251 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
  TAlphaVar.there nb067_alphaDummy_257_ne_269 (nb067_alphaDummy_260_ne_270 f) <|
  TAlphaVar.there nb067_alphaDummy_257_ne_265 (nb067_alphaDummy_260_ne_266 f) (TAlphaVar.here _ _ _)


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C067C001Part027`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb067_split_alpha_0061`. -/
@[expose]
noncomputable def nb067SplitAlpha0061 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb067AlphaDummy249), (nb067AlphaDummy251 f)),
        ((nb067AlphaDummy250), (nb067AlphaDummy252 f)),
        ((nb067AlphaDummy242), (nb067AlphaDummy244 f)),
        ((nb067AlphaDummy241), (nb067AlphaDummy243 f)),
        ((nb067AlphaDummy247), (nb067AlphaDummy248 f)),
        ((nb067AlphaDummy245), (nb067AlphaDummy246 f)),
        ((nb067AlphaDummy085), (nb067AlphaDummy088 f)),
        ((nb067AlphaDummy084), (nb067AlphaDummy087 f)),
        ((nb067AlphaDummy083), (nb067AlphaDummy086 f)),
        ((nb067AlphaDummy089), (nb067AlphaDummy090 f)),
        ((nb067AlphaDummy000), f),
        ((nb067AlphaDummy003), (nb067AlphaDummy004 x y f)),
        ((nb067AlphaDummy002), y), ((nb067AlphaDummy001), x),
        ((nb067AlphaDummy005), (nb067AlphaDummy006 x y f))]
      (Wff.neg (synWa (Wff.classMem (Class.cv (nb067AlphaDummy249))
            (Class.cv (nb067AlphaDummy242))) (Wff.classEq (Class.cv (nb067AlphaDummy250))
            (synCif (Wff.classMem (Class.cv (nb067AlphaDummy249)) (synCnnc))
              (synCplc (Class.cv (nb067AlphaDummy249)) (synC1c))
              (Class.cv (nb067AlphaDummy249))))))
      (Wff.neg (synWa (Wff.classMem (Class.cv (nb067AlphaDummy251 f))
            (Class.cv (nb067AlphaDummy244 f)))
          (Wff.classEq (Class.cv (nb067AlphaDummy252 f))
            (synCif (Wff.classMem (Class.cv (nb067AlphaDummy251 f)) (synCnnc))
              (synCplc (Class.cv (nb067AlphaDummy251 f)) (synC1c))
              (Class.cv (nb067AlphaDummy251 f)))))) :=
  (TAlphaWff.neg (TAlphaWff.conj (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
        (TAlphaClass.cv (TAlphaVar.there
            (show (nb067AlphaDummy242) ≠ (nb067AlphaDummy249) from (by
                unfold nb067AlphaDummy249;
                with_reducible
                  exact (Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0270) 0))))
            (show (nb067AlphaDummy244 f) ≠ (nb067AlphaDummy251 f) from (by
                unfold nb067AlphaDummy251;
                with_reducible
                  exact (Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0271 f) 0))))
            (TAlphaVar.there (show (nb067AlphaDummy242) ≠ (nb067AlphaDummy250) from (by
                  unfold nb067AlphaDummy250;
                  with_reducible
                    exact (Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0270) 1))))
              (show (nb067AlphaDummy244 f) ≠ (nb067AlphaDummy252 f) from (by
                  unfold nb067AlphaDummy252;
                  with_reducible
                    exact (Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0271 f) 1))))
              (TAlphaVar.here _ _ _))))) (TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.there
            (freshVar_injective (((Class.cv (nb067AlphaDummy242))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb067AlphaDummy244 f))).fv) (by decide))
            (TAlphaVar.here _ _ _))) (TAlphaClass.cab (TAlphaWff.imp (TAlphaWff.neg
              (TAlphaWff.conj (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                  (TAlphaClass.cab (TAlphaWff.ex (TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                          (TAlphaClass.cv (TAlphaVar.there
                              (show (nb067AlphaDummy249) ≠ (nb067AlphaDummy256) from (by
                                  unfold nb067AlphaDummy256;
                                  with_reducible
                                    exact
                                      (Nat.ne_of_lt
                                        (mem_lt_freshVar (nb067_support_mem_0274) 1))))
                              (show (nb067AlphaDummy251 f) ≠ (nb067AlphaDummy259 f) from
                                (by
                                  unfold nb067AlphaDummy259;
                                  with_reducible
                                    exact
                                      (Nat.ne_of_lt
                                        (mem_lt_freshVar (nb067_support_mem_0275 f) 1))))
                              (TAlphaVar.there
                                (show (nb067AlphaDummy249) ≠ (nb067AlphaDummy255) from (by
                                    unfold nb067AlphaDummy255;
                                    with_reducible
                                      exact
                                        (Nat.ne_of_lt
                                          (mem_lt_freshVar (nb067_support_mem_0274) 0)))) (show
                                  (nb067AlphaDummy251 f) ≠ (nb067AlphaDummy258 f) from (by
                                    unfold nb067AlphaDummy258;
                                    with_reducible
                                      exact
                                        (Nat.ne_of_lt
                                          (mem_lt_freshVar (nb067_support_mem_0275 f)
                                            0)))) (TAlphaVar.there
                                  (show (nb067AlphaDummy249) ≠ (nb067AlphaDummy253) from
                                    (by
                                      unfold nb067AlphaDummy253;
                                      with_reducible
                                        exact
                                          (Nat.ne_of_lt
                                            (mem_lt_freshVar (nb067_support_mem_0272)
                                              0)))) (show
                                    (nb067AlphaDummy251 f) ≠ (nb067AlphaDummy254 f) from
                                    (by
                                      unfold nb067AlphaDummy254;
                                      with_reducible
                                        exact
                                          (Nat.ne_of_lt
                                            (mem_lt_freshVar (nb067_support_mem_0273 f)
                                              0)))) (TAlphaVar.here _ _ _)))))) (TAlphaWff.ex
                          (TAlphaWff.conj
                            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                              (TAlphaClass.reflOfClosed
                                [((nb067AlphaDummy257), (nb067AlphaDummy260 f)),
                                  ((nb067AlphaDummy256), (nb067AlphaDummy259 f)),
                                  ((nb067AlphaDummy255), (nb067AlphaDummy258 f)),
                                  ((nb067AlphaDummy253), (nb067AlphaDummy254 f)),
                                  ((nb067AlphaDummy249), (nb067AlphaDummy251 f)),
                                  ((nb067AlphaDummy250), (nb067AlphaDummy252 f)),
                                  ((nb067AlphaDummy242), (nb067AlphaDummy244 f)),
                                  ((nb067AlphaDummy241), (nb067AlphaDummy243 f)),
                                  ((nb067AlphaDummy247), (nb067AlphaDummy248 f)),
                                  ((nb067AlphaDummy245), (nb067AlphaDummy246 f)),
                                  ((nb067AlphaDummy085), (nb067AlphaDummy088 f)),
                                  ((nb067AlphaDummy084), (nb067AlphaDummy087 f)),
                                  ((nb067AlphaDummy083), (nb067AlphaDummy086 f)),
                                  ((nb067AlphaDummy089), (nb067AlphaDummy090 f)),
                                  ((nb067AlphaDummy000), f), ((nb067AlphaDummy003),
                                    (nb067AlphaDummy004 x y f)),
                                  ((nb067AlphaDummy002), y), ((nb067AlphaDummy001), x),
                                  ((nb067AlphaDummy005), (nb067AlphaDummy006 x y f))]
                                (synC1c) (by simp only [fv_syn_c1c])))
                            (TAlphaWff.neg (nb067SplitAlpha0060 x y f))))))))
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.there
                      (show (nb067AlphaDummy249) ≠ (nb067AlphaDummy253) from (by
                          unfold nb067AlphaDummy253;
                          with_reducible
                            exact
                              (Nat.ne_of_lt
                                (mem_lt_freshVar (nb067_support_mem_0272) 0))))
                      (show (nb067AlphaDummy251 f) ≠ (nb067AlphaDummy254 f) from (by
                          unfold nb067AlphaDummy254;
                          with_reducible
                            exact
                              (Nat.ne_of_lt
                                (mem_lt_freshVar (nb067_support_mem_0273 f) 0))))
                      (TAlphaVar.here _ _ _))) (TAlphaClass.reflOfClosed
                    [((nb067AlphaDummy253), (nb067AlphaDummy254 f)),
                      ((nb067AlphaDummy249), (nb067AlphaDummy251 f)),
                      ((nb067AlphaDummy250), (nb067AlphaDummy252 f)),
                      ((nb067AlphaDummy242), (nb067AlphaDummy244 f)),
                      ((nb067AlphaDummy241), (nb067AlphaDummy243 f)),
                      ((nb067AlphaDummy247), (nb067AlphaDummy248 f)),
                      ((nb067AlphaDummy245), (nb067AlphaDummy246 f)),
                      ((nb067AlphaDummy085), (nb067AlphaDummy088 f)),
                      ((nb067AlphaDummy084), (nb067AlphaDummy087 f)),
                      ((nb067AlphaDummy083), (nb067AlphaDummy086 f)),
                      ((nb067AlphaDummy089), (nb067AlphaDummy090 f)),
                      ((nb067AlphaDummy000), f),
                      ((nb067AlphaDummy003), (nb067AlphaDummy004 x y f)),
                      ((nb067AlphaDummy002), y), ((nb067AlphaDummy001), x),
                      ((nb067AlphaDummy005), (nb067AlphaDummy006 x y f))]
                    (synCnnc) (by simp only [fv_syn_cnnc]))))) (TAlphaWff.conj
              (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cv
                  (TAlphaVar.there (show (nb067AlphaDummy249) ≠ (nb067AlphaDummy253) from
                      (by
                        unfold nb067AlphaDummy253;
                        with_reducible
                          exact
                            (Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0272) 0))))
                    (show (nb067AlphaDummy251 f) ≠ (nb067AlphaDummy254 f) from (by
                        unfold nb067AlphaDummy254;
                        with_reducible
                          exact
                            (Nat.ne_of_lt
                              (mem_lt_freshVar (nb067_support_mem_0273 f) 0))))
                    (TAlphaVar.here _ _ _)))) (TAlphaWff.neg (TAlphaWff.classMem (TAlphaClass.cv
                    (TAlphaVar.there
                      (show (nb067AlphaDummy249) ≠ (nb067AlphaDummy253) from (by
                          unfold nb067AlphaDummy253;
                          with_reducible
                            exact
                              (Nat.ne_of_lt
                                (mem_lt_freshVar (nb067_support_mem_0272) 0))))
                      (show (nb067AlphaDummy251 f) ≠ (nb067AlphaDummy254 f) from (by
                          unfold nb067AlphaDummy254;
                          with_reducible
                            exact
                              (Nat.ne_of_lt
                                (mem_lt_freshVar (nb067_support_mem_0273 f) 0))))
                      (TAlphaVar.here _ _ _))) (TAlphaClass.reflOfClosed
                    [((nb067AlphaDummy253), (nb067AlphaDummy254 f)),
                      ((nb067AlphaDummy249), (nb067AlphaDummy251 f)),
                      ((nb067AlphaDummy250), (nb067AlphaDummy252 f)),
                      ((nb067AlphaDummy242), (nb067AlphaDummy244 f)),
                      ((nb067AlphaDummy241), (nb067AlphaDummy243 f)),
                      ((nb067AlphaDummy247), (nb067AlphaDummy248 f)),
                      ((nb067AlphaDummy245), (nb067AlphaDummy246 f)),
                      ((nb067AlphaDummy085), (nb067AlphaDummy088 f)),
                      ((nb067AlphaDummy084), (nb067AlphaDummy087 f)),
                      ((nb067AlphaDummy083), (nb067AlphaDummy086 f)),
                      ((nb067AlphaDummy089), (nb067AlphaDummy090 f)),
                      ((nb067AlphaDummy000), f),
                      ((nb067AlphaDummy003), (nb067AlphaDummy004 x y f)),
                      ((nb067AlphaDummy002), y), ((nb067AlphaDummy001), x),
                      ((nb067AlphaDummy005), (nb067AlphaDummy006 x y f))]
                    (synCnnc) (by simp only [fv_syn_cnnc]))))))))))

/-- Checked nominal proof certificate identified upstream as `nb067_split_alpha_0062`. -/
@[expose]
noncomputable def nb067SplitAlpha0062 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb067AlphaDummy257), (nb067AlphaDummy260 f)),
        ((nb067AlphaDummy256), (nb067AlphaDummy259 f)),
        ((nb067AlphaDummy255), (nb067AlphaDummy258 f)),
        ((nb067AlphaDummy253), (nb067AlphaDummy254 f)),
        ((nb067AlphaDummy249), (nb067AlphaDummy251 f)),
        ((nb067AlphaDummy250), (nb067AlphaDummy252 f)),
        ((nb067AlphaDummy275), (nb067AlphaDummy276 f)),
        ((nb067AlphaDummy273), (nb067AlphaDummy274 f)),
        ((nb067AlphaDummy242), (nb067AlphaDummy244 f)),
        ((nb067AlphaDummy241), (nb067AlphaDummy243 f)),
        ((nb067AlphaDummy271), (nb067AlphaDummy272 f)),
        ((nb067AlphaDummy245), (nb067AlphaDummy246 f)),
        ((nb067AlphaDummy085), (nb067AlphaDummy088 f)),
        ((nb067AlphaDummy084), (nb067AlphaDummy087 f)),
        ((nb067AlphaDummy083), (nb067AlphaDummy086 f)),
        ((nb067AlphaDummy089), (nb067AlphaDummy090 f)),
        ((nb067AlphaDummy000), f),
        ((nb067AlphaDummy003), (nb067AlphaDummy004 x y f)),
        ((nb067AlphaDummy002), y), ((nb067AlphaDummy001), x),
        ((nb067AlphaDummy005), (nb067AlphaDummy006 x y f))]
      (Wff.imp (Wff.classEq
          (synCin (Class.cv (nb067AlphaDummy256)) (Class.cv (nb067AlphaDummy257)))
          (synC0)) (Wff.neg (Wff.classEq (Class.cv (nb067AlphaDummy255))
            (synCun (Class.cv (nb067AlphaDummy256)) (Class.cv (nb067AlphaDummy257))))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (nb067AlphaDummy259 f))
            (Class.cv (nb067AlphaDummy260 f))) (synC0)) (Wff.neg
          (Wff.classEq (Class.cv (nb067AlphaDummy258 f))
            (synCun (Class.cv (nb067AlphaDummy259 f))
              (Class.cv (nb067AlphaDummy260 f)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb067_alphaDummy_256_ne_263 (nb067_alphaDummy_259_ne_264 f) <|
              TAlphaVar.there nb067_alphaDummy_256_ne_261 (nb067_alphaDummy_259_ne_262 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb067AlphaDummy249))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb067AlphaDummy251 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb067_alphaDummy_257_ne_263 (nb067_alphaDummy_260_ne_264 f) <|
          TAlphaVar.there nb067_alphaDummy_257_ne_261 (nb067_alphaDummy_260_ne_262 f) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
  TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb067AlphaDummy249))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb067AlphaDummy251 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (nb067AlphaDummy249))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb067AlphaDummy251 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb067_alphaDummy_256_ne_267 (nb067_alphaDummy_259_ne_268 f) <|
      TAlphaVar.there nb067_alphaDummy_256_ne_265 (nb067_alphaDummy_259_ne_266 f) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb067AlphaDummy249))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb067AlphaDummy251 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
  TAlphaVar.there nb067_alphaDummy_257_ne_269 (nb067_alphaDummy_260_ne_270 f) <|
  TAlphaVar.there nb067_alphaDummy_257_ne_265 (nb067_alphaDummy_260_ne_266 f) (TAlphaVar.here _ _ _)

theorem nb067_alphaDummy_249_ne_256 : nb067AlphaDummy249 ≠ nb067AlphaDummy256 := by
  unfold nb067AlphaDummy256
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0274 1)

theorem nb067_alphaDummy_251_ne_259 (f : Var) :
    (nb067AlphaDummy251 f) ≠ (nb067AlphaDummy259 f) := by
  unfold nb067AlphaDummy259
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0275 f) 1)

theorem nb067_alphaDummy_249_ne_255 : nb067AlphaDummy249 ≠ nb067AlphaDummy255 := by
  unfold nb067AlphaDummy255
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0274 0)

theorem nb067_alphaDummy_251_ne_258 (f : Var) :
    (nb067AlphaDummy251 f) ≠ (nb067AlphaDummy258 f) := by
  unfold nb067AlphaDummy258
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0275 f) 0)

theorem nb067_alphaDummy_249_ne_253 : nb067AlphaDummy249 ≠ nb067AlphaDummy253 := by
  unfold nb067AlphaDummy253
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0272 0)

theorem nb067_alphaDummy_251_ne_254 (f : Var) :
    (nb067AlphaDummy251 f) ≠ (nb067AlphaDummy254 f) := by
  unfold nb067AlphaDummy254
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0273 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb067_split_alpha_0063`. -/
@[expose]
noncomputable def nb067SplitAlpha0063 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb067AlphaDummy249), (nb067AlphaDummy251 f)),
        ((nb067AlphaDummy250), (nb067AlphaDummy252 f)),
        ((nb067AlphaDummy275), (nb067AlphaDummy276 f)),
        ((nb067AlphaDummy273), (nb067AlphaDummy274 f)),
        ((nb067AlphaDummy242), (nb067AlphaDummy244 f)),
        ((nb067AlphaDummy241), (nb067AlphaDummy243 f)),
        ((nb067AlphaDummy271), (nb067AlphaDummy272 f)),
        ((nb067AlphaDummy245), (nb067AlphaDummy246 f)),
        ((nb067AlphaDummy085), (nb067AlphaDummy088 f)),
        ((nb067AlphaDummy084), (nb067AlphaDummy087 f)),
        ((nb067AlphaDummy083), (nb067AlphaDummy086 f)),
        ((nb067AlphaDummy089), (nb067AlphaDummy090 f)),
        ((nb067AlphaDummy000), f),
        ((nb067AlphaDummy003), (nb067AlphaDummy004 x y f)),
        ((nb067AlphaDummy002), y), ((nb067AlphaDummy001), x),
        ((nb067AlphaDummy005), (nb067AlphaDummy006 x y f))]
      (Wff.imp (Wff.classMem (Class.cv (nb067AlphaDummy249))
          (Class.cv (nb067AlphaDummy242))) (Wff.neg
          (Wff.classEq (Class.cv (nb067AlphaDummy250))
            (synCif (Wff.classMem (Class.cv (nb067AlphaDummy249)) (synCnnc))
              (synCplc (Class.cv (nb067AlphaDummy249)) (synC1c))
              (Class.cv (nb067AlphaDummy249))))))
      (Wff.imp (Wff.classMem (Class.cv (nb067AlphaDummy251 f))
          (Class.cv (nb067AlphaDummy244 f))) (Wff.neg
          (Wff.classEq (Class.cv (nb067AlphaDummy252 f))
            (synCif (Wff.classMem (Class.cv (nb067AlphaDummy251 f)) (synCnnc))
              (synCplc (Class.cv (nb067AlphaDummy251 f)) (synC1c))
              (Class.cv (nb067AlphaDummy251 f)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb067_alphaDummy_242_ne_249 (nb067_alphaDummy_244_ne_251 f) <|
      TAlphaVar.there nb067_alphaDummy_242_ne_250 (nb067_alphaDummy_244_ne_252 f) <|
      TAlphaVar.there nb067_alphaDummy_242_ne_275 (nb067_alphaDummy_244_ne_276 f) <|
      TAlphaVar.there nb067_alphaDummy_242_ne_273 (nb067_alphaDummy_244_ne_274 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb067AlphaDummy242))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb067AlphaDummy244 f))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb067_alphaDummy_249_ne_256 (nb067_alphaDummy_251_ne_259 f) <|
              TAlphaVar.there nb067_alphaDummy_249_ne_255 (nb067_alphaDummy_251_ne_258 f) <|
              TAlphaVar.there nb067_alphaDummy_249_ne_253 (nb067_alphaDummy_251_ne_254 f) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <|
          TAlphaWff.neg (nb067SplitAlpha0062 x y f)) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb067_alphaDummy_249_ne_253 (nb067_alphaDummy_251_ne_254 f) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb067_alphaDummy_249_ne_253 (nb067_alphaDummy_251_ne_254 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb067_alphaDummy_249_ne_253 (nb067_alphaDummy_251_ne_254 f) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])

/-- Checked nominal proof certificate identified upstream as `nb067_split_alpha_0064`. -/
@[expose]
noncomputable def nb067SplitAlpha0064 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb067AlphaDummy271), (nb067AlphaDummy272 f)),
        ((nb067AlphaDummy245), (nb067AlphaDummy246 f)),
        ((nb067AlphaDummy085), (nb067AlphaDummy088 f)),
        ((nb067AlphaDummy084), (nb067AlphaDummy087 f)),
        ((nb067AlphaDummy083), (nb067AlphaDummy086 f)),
        ((nb067AlphaDummy089), (nb067AlphaDummy090 f)),
        ((nb067AlphaDummy000), f),
        ((nb067AlphaDummy003), (nb067AlphaDummy004 x y f)),
        ((nb067AlphaDummy002), y), ((nb067AlphaDummy001), x),
        ((nb067AlphaDummy005), (nb067AlphaDummy006 x y f))]
      (Wff.imp (Wff.classMem (Class.cv (nb067AlphaDummy271))
          (Class.cab (nb067AlphaDummy241)
            (synWrex (nb067AlphaDummy242) (Class.cv (nb067AlphaDummy084))
              (Wff.classEq (Class.cv (nb067AlphaDummy241))
                (synCun (synCphi (Class.cv (nb067AlphaDummy242))) (synCsn (synC0c)))))))
        (Wff.neg (Wff.classMem (Class.cv (nb067AlphaDummy271))
            (Class.cab (nb067AlphaDummy241)
              (synWrex (nb067AlphaDummy242) (Class.cv (nb067AlphaDummy084))
                (Wff.classEq (Class.cv (nb067AlphaDummy241))
                  (synCun (synCphi (Class.cv (nb067AlphaDummy242)))
                    (synCsn (synC0c)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb067AlphaDummy272 f))
          (Class.cab (nb067AlphaDummy243 f)
            (synWrex (nb067AlphaDummy244 f) (Class.cv (nb067AlphaDummy087 f))
              (Wff.classEq (Class.cv (nb067AlphaDummy243 f))
                (synCun (synCphi (Class.cv (nb067AlphaDummy244 f)))
                  (synCsn (synC0c))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb067AlphaDummy272 f))
            (Class.cab (nb067AlphaDummy243 f)
              (synWrex (nb067AlphaDummy244 f) (Class.cv (nb067AlphaDummy087 f))
                (Wff.classEq (Class.cv (nb067AlphaDummy243 f))
                  (synCun (synCphi (Class.cv (nb067AlphaDummy244 f)))
                    (synCsn (synC0c))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb067_alphaDummy_084_ne_242 (nb067_alphaDummy_087_ne_244 f) <|
      TAlphaVar.there nb067_alphaDummy_084_ne_241 (nb067_alphaDummy_087_ne_243 f) <|
      TAlphaVar.there nb067_alphaDummy_084_ne_271 (nb067_alphaDummy_087_ne_272 f) <|
      TAlphaVar.there nb067_alphaDummy_084_ne_245 (nb067_alphaDummy_087_ne_246 f) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb067AlphaDummy000))).fv ∪ ((synCcnv (Class.cv
            (nb067AlphaDummy000)))).fv) (by decide))
        (freshVar_injective (((Class.cv f)).fv ∪ ((synCcnv (Class.cv f))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb067AlphaDummy085))).fv ∪ ((Class.cv
            (nb067AlphaDummy084))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb067AlphaDummy088 f))).fv ∪ ((Class.cv (nb067AlphaDummy087
            f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex (TAlphaWff.neg (nb067SplitAlpha0063 x y f))) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])

/-- Checked nominal proof certificate identified upstream as `nb067_split_alpha_0065`. -/
@[expose]
noncomputable def nb067SplitAlpha0065 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb067AlphaDummy085), (nb067AlphaDummy088 f)),
        ((nb067AlphaDummy084), (nb067AlphaDummy087 f)),
        ((nb067AlphaDummy083), (nb067AlphaDummy086 f)),
        ((nb067AlphaDummy089), (nb067AlphaDummy090 f)),
        ((nb067AlphaDummy000), f),
        ((nb067AlphaDummy003), (nb067AlphaDummy004 x y f)),
        ((nb067AlphaDummy002), y), ((nb067AlphaDummy001), x),
        ((nb067AlphaDummy005), (nb067AlphaDummy006 x y f))]
      (Wff.imp (synWbr (Class.cv (nb067AlphaDummy083))
          (synCcnv (Class.cv (nb067AlphaDummy000))) (Class.cv (nb067AlphaDummy085)))
        (Wff.neg (synWbr (Class.cv (nb067AlphaDummy085)) (Class.cv (nb067AlphaDummy000))
            (Class.cv (nb067AlphaDummy084)))))
      (Wff.imp (synWbr (Class.cv (nb067AlphaDummy086 f)) (synCcnv (Class.cv f))
          (Class.cv (nb067AlphaDummy088 f))) (Wff.neg
          (synWbr (Class.cv (nb067AlphaDummy088 f)) (Class.cv f)
            (Class.cv (nb067AlphaDummy087 f))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb067_alphaDummy_083_ne_128 (nb067_alphaDummy_086_ne_130 f) <|
                  TAlphaVar.there nb067_alphaDummy_083_ne_127 (nb067_alphaDummy_086_ne_129 f) <|
                  TAlphaVar.there nb067_alphaDummy_083_ne_133 (nb067_alphaDummy_086_ne_134 f) <|
                  TAlphaVar.there nb067_alphaDummy_083_ne_131 (nb067_alphaDummy_086_ne_132 f) <|
                  TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb067AlphaDummy000))).fv ∪ ((synCcnv (Class.cv
                        (nb067AlphaDummy000)))).fv) (by decide))
                    (freshVar_injective (((Class.cv f)).fv ∪ ((synCcnv (Class.cv f))).fv) (by
                        decide)) <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb067AlphaDummy000))).fv ∪ ((synCcnv (Class.cv
                        (nb067AlphaDummy000)))).fv) (by decide))
                    (freshVar_injective (((Class.cv f)).fv ∪ ((synCcnv (Class.cv f))).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <| TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb067AlphaDummy083))).fv ∪ ((Class.cv
                        (nb067AlphaDummy085))).fv) (by decide))
                    (freshVar_injective (((Class.cv (nb067AlphaDummy086 f))).fv ∪ ((Class.cv
                        (nb067AlphaDummy088 f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaClass.cab (TAlphaWff.neg (TAlphaWff.all (nb067SplitAlpha0045 x y f)))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb067SplitAlpha0048 x y f))) <| TAlphaClass.cab <|
      TAlphaWff.ex (TAlphaWff.ex (TAlphaWff.neg (nb067SplitAlpha0059 x y f)))) <| TAlphaWff.neg <|
  TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb067_alphaDummy_085_ne_242 (nb067_alphaDummy_088_ne_244 f) <|
              TAlphaVar.there nb067_alphaDummy_085_ne_241 (nb067_alphaDummy_088_ne_243 f) <|
              TAlphaVar.there nb067_alphaDummy_085_ne_247 (nb067_alphaDummy_088_ne_248 f) <|
              TAlphaVar.there nb067_alphaDummy_085_ne_245 (nb067_alphaDummy_088_ne_246 f) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb067AlphaDummy085))).fv ∪ ((Class.cv
                    (nb067AlphaDummy084))).fv) (by decide))
                (freshVar_injective (((Class.cv (nb067AlphaDummy088 f))).fv ∪ ((Class.cv
                    (nb067AlphaDummy087 f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.cab (TAlphaWff.neg (TAlphaWff.all (nb067SplitAlpha0061 x y f)))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg (TAlphaWff.neg (nb067SplitAlpha0064 x y f))) <| TAlphaClass.cv <|
  TAlphaVar.there nb067_alphaDummy_000_ne_085 (nb067_alphaDummy_f_ne_088 f) <|
  TAlphaVar.there nb067_alphaDummy_000_ne_084 (nb067_alphaDummy_f_ne_087 f) <|
  TAlphaVar.there nb067_alphaDummy_000_ne_083 (nb067_alphaDummy_f_ne_086 f) <|
  TAlphaVar.there nb067_alphaDummy_000_ne_089 (nb067_alphaDummy_f_ne_090 f) (TAlphaVar.here _ _ _)


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C067C001Part028`. -/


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

theorem nb067_alphaDummy_296_ne_303 : nb067AlphaDummy296 ≠ nb067AlphaDummy303 := by
  unfold nb067AlphaDummy303
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0316 0)

theorem nb067_alphaDummy_299_ne_304 (f : Var) :
    (nb067AlphaDummy299 f) ≠ (nb067AlphaDummy304 f) := by
  unfold nb067AlphaDummy304
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0317 f) 0)

theorem nb067_alphaDummy_296_ne_301 : nb067AlphaDummy296 ≠ nb067AlphaDummy301 := by
  unfold nb067AlphaDummy301
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0314 0)

theorem nb067_alphaDummy_299_ne_302 (f : Var) :
    (nb067AlphaDummy299 f) ≠ (nb067AlphaDummy302 f) := by
  unfold nb067AlphaDummy302
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0315 f) 0)

theorem nb067_alphaDummy_297_ne_303 : nb067AlphaDummy297 ≠ nb067AlphaDummy303 := by
  unfold nb067AlphaDummy303
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0320 0)

theorem nb067_alphaDummy_300_ne_304 (f : Var) :
    (nb067AlphaDummy300 f) ≠ (nb067AlphaDummy304 f) := by
  unfold nb067AlphaDummy304
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0321 f) 0)

theorem nb067_alphaDummy_297_ne_301 : nb067AlphaDummy297 ≠ nb067AlphaDummy301 := by
  unfold nb067AlphaDummy301
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0318 0)

theorem nb067_alphaDummy_300_ne_302 (f : Var) :
    (nb067AlphaDummy300 f) ≠ (nb067AlphaDummy302 f) := by
  unfold nb067AlphaDummy302
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0319 f) 0)

theorem nb067_alphaDummy_296_ne_307 : nb067AlphaDummy296 ≠ nb067AlphaDummy307 := by
  unfold nb067AlphaDummy307
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0324 0)

theorem nb067_alphaDummy_299_ne_308 (f : Var) :
    (nb067AlphaDummy299 f) ≠ (nb067AlphaDummy308 f) := by
  unfold nb067AlphaDummy308
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0325 f) 0)

theorem nb067_alphaDummy_296_ne_305 : nb067AlphaDummy296 ≠ nb067AlphaDummy305 := by
  unfold nb067AlphaDummy305
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0322 0)

theorem nb067_alphaDummy_299_ne_306 (f : Var) :
    (nb067AlphaDummy299 f) ≠ (nb067AlphaDummy306 f) := by
  unfold nb067AlphaDummy306
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0323 f) 0)

theorem nb067_alphaDummy_297_ne_309 : nb067AlphaDummy297 ≠ nb067AlphaDummy309 := by
  unfold nb067AlphaDummy309
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0328 0)

theorem nb067_alphaDummy_300_ne_310 (f : Var) :
    (nb067AlphaDummy300 f) ≠ (nb067AlphaDummy310 f) := by
  unfold nb067AlphaDummy310
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0329 f) 0)

theorem nb067_alphaDummy_297_ne_305 : nb067AlphaDummy297 ≠ nb067AlphaDummy305 := by
  unfold nb067AlphaDummy305
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0326 0)

theorem nb067_alphaDummy_300_ne_306 (f : Var) :
    (nb067AlphaDummy300 f) ≠ (nb067AlphaDummy306 f) := by
  unfold nb067AlphaDummy306
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0327 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb067_split_alpha_0066`. -/
@[expose]
noncomputable def nb067SplitAlpha0066 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb067AlphaDummy297), (nb067AlphaDummy300 f)),
        ((nb067AlphaDummy296), (nb067AlphaDummy299 f)),
        ((nb067AlphaDummy295), (nb067AlphaDummy298 f)),
        ((nb067AlphaDummy293), (nb067AlphaDummy294 f)),
        ((nb067AlphaDummy289), (nb067AlphaDummy291 f)),
        ((nb067AlphaDummy290), (nb067AlphaDummy292 f)),
        ((nb067AlphaDummy282), (nb067AlphaDummy284 f)),
        ((nb067AlphaDummy281), (nb067AlphaDummy283 f)),
        ((nb067AlphaDummy287), (nb067AlphaDummy288 f)),
        ((nb067AlphaDummy285), (nb067AlphaDummy286 f)),
        ((nb067AlphaDummy278), (nb067AlphaDummy280 f)),
        ((nb067AlphaDummy277), (nb067AlphaDummy279 f)),
        ((nb067AlphaDummy000), f),
        ((nb067AlphaDummy003), (nb067AlphaDummy004 x y f)),
        ((nb067AlphaDummy002), y), ((nb067AlphaDummy001), x),
        ((nb067AlphaDummy005), (nb067AlphaDummy006 x y f))]
      (Wff.imp (Wff.classEq
          (synCin (Class.cv (nb067AlphaDummy296)) (Class.cv (nb067AlphaDummy297)))
          (synC0)) (Wff.neg (Wff.classEq (Class.cv (nb067AlphaDummy295))
            (synCun (Class.cv (nb067AlphaDummy296)) (Class.cv (nb067AlphaDummy297))))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (nb067AlphaDummy299 f))
            (Class.cv (nb067AlphaDummy300 f))) (synC0)) (Wff.neg
          (Wff.classEq (Class.cv (nb067AlphaDummy298 f))
            (synCun (Class.cv (nb067AlphaDummy299 f))
              (Class.cv (nb067AlphaDummy300 f)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb067_alphaDummy_296_ne_303 (nb067_alphaDummy_299_ne_304 f) <|
              TAlphaVar.there nb067_alphaDummy_296_ne_301 (nb067_alphaDummy_299_ne_302 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb067AlphaDummy289))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb067AlphaDummy291 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb067_alphaDummy_297_ne_303 (nb067_alphaDummy_300_ne_304 f) <|
          TAlphaVar.there nb067_alphaDummy_297_ne_301 (nb067_alphaDummy_300_ne_302 f) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
  TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb067AlphaDummy289))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb067AlphaDummy291 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (nb067AlphaDummy289))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb067AlphaDummy291 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb067_alphaDummy_296_ne_307 (nb067_alphaDummy_299_ne_308 f) <|
      TAlphaVar.there nb067_alphaDummy_296_ne_305 (nb067_alphaDummy_299_ne_306 f) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb067AlphaDummy289))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb067AlphaDummy291 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
  TAlphaVar.there nb067_alphaDummy_297_ne_309 (nb067_alphaDummy_300_ne_310 f) <|
  TAlphaVar.there nb067_alphaDummy_297_ne_305 (nb067_alphaDummy_300_ne_306 f) (TAlphaVar.here _ _ _)

/-- Checked nominal proof certificate identified upstream as `nb067_split_alpha_0067`. -/
@[expose]
noncomputable def nb067SplitAlpha0067 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb067AlphaDummy282), (nb067AlphaDummy284 f)),
        ((nb067AlphaDummy281), (nb067AlphaDummy283 f)),
        ((nb067AlphaDummy287), (nb067AlphaDummy288 f)),
        ((nb067AlphaDummy285), (nb067AlphaDummy286 f)),
        ((nb067AlphaDummy278), (nb067AlphaDummy280 f)),
        ((nb067AlphaDummy277), (nb067AlphaDummy279 f)),
        ((nb067AlphaDummy000), f),
        ((nb067AlphaDummy003), (nb067AlphaDummy004 x y f)),
        ((nb067AlphaDummy002), y), ((nb067AlphaDummy001), x),
        ((nb067AlphaDummy005), (nb067AlphaDummy006 x y f))]
      (Wff.classEq (Class.cv (nb067AlphaDummy281))
        (synCphi (Class.cv (nb067AlphaDummy282))))
      (Wff.classEq (Class.cv (nb067AlphaDummy283 f))
        (synCphi (Class.cv (nb067AlphaDummy284 f)))) :=
  (TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.there (freshVar_injective
          (((Class.cv (nb067AlphaDummy278))).fv ∪ ((Class.cv (nb067AlphaDummy277))).fv)
          (by decide)) (freshVar_injective (((Class.cv (nb067AlphaDummy280 f))).fv ∪
            ((Class.cv (nb067AlphaDummy279 f))).fv) (by decide)) (TAlphaVar.here _ _ _)))
    (TAlphaClass.cab (TAlphaWff.ex (TAlphaWff.conj
          (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cv
              (TAlphaVar.there (show (nb067AlphaDummy282) ≠ (nb067AlphaDummy289) from (by
                    unfold nb067AlphaDummy289;
                    with_reducible
                      exact (Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0308) 0))))
                (show (nb067AlphaDummy284 f) ≠ (nb067AlphaDummy291 f) from (by
                    unfold nb067AlphaDummy291;
                    with_reducible
                      exact
                        (Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0309 f) 0))))
                (TAlphaVar.there (show (nb067AlphaDummy282) ≠ (nb067AlphaDummy290) from
                    (by
                      unfold nb067AlphaDummy290;
                      with_reducible
                        exact
                          (Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0308) 1))))
                  (show (nb067AlphaDummy284 f) ≠ (nb067AlphaDummy292 f) from (by
                      unfold nb067AlphaDummy292;
                      with_reducible
                        exact
                          (Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0309 f) 1))))
                  (TAlphaVar.here _ _ _))))) (TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.there
                (freshVar_injective (((Class.cv (nb067AlphaDummy282))).fv) (by decide))
                (freshVar_injective (((Class.cv (nb067AlphaDummy284 f))).fv) (by decide))
                (TAlphaVar.here _ _ _))) (TAlphaClass.cab (TAlphaWff.imp (TAlphaWff.neg
                  (TAlphaWff.conj (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                      (TAlphaClass.cab (TAlphaWff.ex (TAlphaWff.conj
                            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                              (TAlphaClass.cv (TAlphaVar.there
                                  (show (nb067AlphaDummy289) ≠ (nb067AlphaDummy296) from
                                    (by
                                      unfold nb067AlphaDummy296;
                                      with_reducible
                                        exact
                                          (Nat.ne_of_lt
                                            (mem_lt_freshVar (nb067_support_mem_0312)
                                              1)))) (show
                                    (nb067AlphaDummy291 f) ≠ (nb067AlphaDummy299 f) from
                                    (by
                                      unfold nb067AlphaDummy299;
                                      with_reducible
                                        exact
                                          (Nat.ne_of_lt
                                            (mem_lt_freshVar (nb067_support_mem_0313 f)
                                              1)))) (TAlphaVar.there (show
                                      (nb067AlphaDummy289) ≠ (nb067AlphaDummy295) from (by
                                        unfold nb067AlphaDummy295;
                                        with_reducible
                                          exact
                                            (Nat.ne_of_lt
                                              (mem_lt_freshVar (nb067_support_mem_0312)
                                                0)))) (show (nb067AlphaDummy291 f) ≠
                                        (nb067AlphaDummy298 f) from (by
                                        unfold nb067AlphaDummy298;
                                        with_reducible
                                          exact
                                            (Nat.ne_of_lt
                                              (mem_lt_freshVar (nb067_support_mem_0313 f)
                                                0)))) (TAlphaVar.there (show
                                        (nb067AlphaDummy289) ≠ (nb067AlphaDummy293) from
                                        (by
                                          unfold nb067AlphaDummy293;
                                          with_reducible
                                            exact
                                              (Nat.ne_of_lt
                                                (mem_lt_freshVar (nb067_support_mem_0310)
                                                  0)))) (show (nb067AlphaDummy291 f) ≠
        (nb067AlphaDummy294 f) from (by
                                          unfold nb067AlphaDummy294;
                                          with_reducible
                                            exact
                                              (Nat.ne_of_lt
                                                (mem_lt_freshVar
                                                  (nb067_support_mem_0311 f) 0))))
                                      (TAlphaVar.here _ _ _)))))) (TAlphaWff.ex (TAlphaWff.conj
                                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                                  (TAlphaClass.reflOfClosed
                                    [((nb067AlphaDummy297), (nb067AlphaDummy300 f)),
                                      ((nb067AlphaDummy296), (nb067AlphaDummy299 f)),
                                      ((nb067AlphaDummy295), (nb067AlphaDummy298 f)),
                                      ((nb067AlphaDummy293), (nb067AlphaDummy294 f)),
                                      ((nb067AlphaDummy289), (nb067AlphaDummy291 f)),
                                      ((nb067AlphaDummy290), (nb067AlphaDummy292 f)),
                                      ((nb067AlphaDummy282), (nb067AlphaDummy284 f)),
                                      ((nb067AlphaDummy281), (nb067AlphaDummy283 f)),
                                      ((nb067AlphaDummy287), (nb067AlphaDummy288 f)),
                                      ((nb067AlphaDummy285), (nb067AlphaDummy286 f)),
                                      ((nb067AlphaDummy278), (nb067AlphaDummy280 f)),
                                      ((nb067AlphaDummy277), (nb067AlphaDummy279 f)),
                                      ((nb067AlphaDummy000), f), ((nb067AlphaDummy003),
                                        (nb067AlphaDummy004 x y f)),
                                      ((nb067AlphaDummy002), y),
                                      ((nb067AlphaDummy001), x), ((nb067AlphaDummy005),
                                        (nb067AlphaDummy006 x y f))]
                                    (synC1c) (by simp only [fv_syn_c1c])))
                                (TAlphaWff.neg (nb067SplitAlpha0066 x y f))))))))
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.there
                          (show (nb067AlphaDummy289) ≠ (nb067AlphaDummy293) from (by
                              unfold nb067AlphaDummy293;
                              with_reducible
                                exact
                                  (Nat.ne_of_lt
                                    (mem_lt_freshVar (nb067_support_mem_0310) 0))))
                          (show (nb067AlphaDummy291 f) ≠ (nb067AlphaDummy294 f) from (by
                              unfold nb067AlphaDummy294;
                              with_reducible
                                exact
                                  (Nat.ne_of_lt
                                    (mem_lt_freshVar (nb067_support_mem_0311 f) 0))))
                          (TAlphaVar.here _ _ _))) (TAlphaClass.reflOfClosed
                        [((nb067AlphaDummy293), (nb067AlphaDummy294 f)),
                          ((nb067AlphaDummy289), (nb067AlphaDummy291 f)),
                          ((nb067AlphaDummy290), (nb067AlphaDummy292 f)),
                          ((nb067AlphaDummy282), (nb067AlphaDummy284 f)),
                          ((nb067AlphaDummy281), (nb067AlphaDummy283 f)),
                          ((nb067AlphaDummy287), (nb067AlphaDummy288 f)),
                          ((nb067AlphaDummy285), (nb067AlphaDummy286 f)),
                          ((nb067AlphaDummy278), (nb067AlphaDummy280 f)),
                          ((nb067AlphaDummy277), (nb067AlphaDummy279 f)),
                          ((nb067AlphaDummy000), f),
                          ((nb067AlphaDummy003), (nb067AlphaDummy004 x y f)),
                          ((nb067AlphaDummy002), y), ((nb067AlphaDummy001), x),
                          ((nb067AlphaDummy005), (nb067AlphaDummy006 x y f))]
                        (synCnnc) (by simp only [fv_syn_cnnc]))))) (TAlphaWff.conj
                  (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cv
                      (TAlphaVar.there
                        (show (nb067AlphaDummy289) ≠ (nb067AlphaDummy293) from (by
                            unfold nb067AlphaDummy293;
                            with_reducible
                              exact
                                (Nat.ne_of_lt
                                  (mem_lt_freshVar (nb067_support_mem_0310) 0))))
                        (show (nb067AlphaDummy291 f) ≠ (nb067AlphaDummy294 f) from (by
                            unfold nb067AlphaDummy294;
                            with_reducible
                              exact
                                (Nat.ne_of_lt
                                  (mem_lt_freshVar (nb067_support_mem_0311 f) 0))))
                        (TAlphaVar.here _ _ _)))) (TAlphaWff.neg (TAlphaWff.classMem
                      (TAlphaClass.cv (TAlphaVar.there
                          (show (nb067AlphaDummy289) ≠ (nb067AlphaDummy293) from (by
                              unfold nb067AlphaDummy293;
                              with_reducible
                                exact
                                  (Nat.ne_of_lt
                                    (mem_lt_freshVar (nb067_support_mem_0310) 0))))
                          (show (nb067AlphaDummy291 f) ≠ (nb067AlphaDummy294 f) from (by
                              unfold nb067AlphaDummy294;
                              with_reducible
                                exact
                                  (Nat.ne_of_lt
                                    (mem_lt_freshVar (nb067_support_mem_0311 f) 0))))
                          (TAlphaVar.here _ _ _))) (TAlphaClass.reflOfClosed
                        [((nb067AlphaDummy293), (nb067AlphaDummy294 f)),
                          ((nb067AlphaDummy289), (nb067AlphaDummy291 f)),
                          ((nb067AlphaDummy290), (nb067AlphaDummy292 f)),
                          ((nb067AlphaDummy282), (nb067AlphaDummy284 f)),
                          ((nb067AlphaDummy281), (nb067AlphaDummy283 f)),
                          ((nb067AlphaDummy287), (nb067AlphaDummy288 f)),
                          ((nb067AlphaDummy285), (nb067AlphaDummy286 f)),
                          ((nb067AlphaDummy278), (nb067AlphaDummy280 f)),
                          ((nb067AlphaDummy277), (nb067AlphaDummy279 f)),
                          ((nb067AlphaDummy000), f),
                          ((nb067AlphaDummy003), (nb067AlphaDummy004 x y f)),
                          ((nb067AlphaDummy002), y), ((nb067AlphaDummy001), x),
                          ((nb067AlphaDummy005), (nb067AlphaDummy006 x y f))]
                        (synCnnc) (by simp only [fv_syn_cnnc]))))))))))))

/-- Checked nominal proof certificate identified upstream as `nb067_split_alpha_0068`. -/
@[expose]
noncomputable def nb067SplitAlpha0068 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb067AlphaDummy297), (nb067AlphaDummy300 f)),
        ((nb067AlphaDummy296), (nb067AlphaDummy299 f)),
        ((nb067AlphaDummy295), (nb067AlphaDummy298 f)),
        ((nb067AlphaDummy293), (nb067AlphaDummy294 f)),
        ((nb067AlphaDummy289), (nb067AlphaDummy291 f)),
        ((nb067AlphaDummy290), (nb067AlphaDummy292 f)),
        ((nb067AlphaDummy315), (nb067AlphaDummy316 f)),
        ((nb067AlphaDummy313), (nb067AlphaDummy314 f)),
        ((nb067AlphaDummy282), (nb067AlphaDummy284 f)),
        ((nb067AlphaDummy281), (nb067AlphaDummy283 f)),
        ((nb067AlphaDummy311), (nb067AlphaDummy312 f)),
        ((nb067AlphaDummy285), (nb067AlphaDummy286 f)),
        ((nb067AlphaDummy278), (nb067AlphaDummy280 f)),
        ((nb067AlphaDummy277), (nb067AlphaDummy279 f)),
        ((nb067AlphaDummy000), f),
        ((nb067AlphaDummy003), (nb067AlphaDummy004 x y f)),
        ((nb067AlphaDummy002), y), ((nb067AlphaDummy001), x),
        ((nb067AlphaDummy005), (nb067AlphaDummy006 x y f))]
      (Wff.imp (Wff.classEq
          (synCin (Class.cv (nb067AlphaDummy296)) (Class.cv (nb067AlphaDummy297)))
          (synC0)) (Wff.neg (Wff.classEq (Class.cv (nb067AlphaDummy295))
            (synCun (Class.cv (nb067AlphaDummy296)) (Class.cv (nb067AlphaDummy297))))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (nb067AlphaDummy299 f))
            (Class.cv (nb067AlphaDummy300 f))) (synC0)) (Wff.neg
          (Wff.classEq (Class.cv (nb067AlphaDummy298 f))
            (synCun (Class.cv (nb067AlphaDummy299 f))
              (Class.cv (nb067AlphaDummy300 f)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb067_alphaDummy_296_ne_303 (nb067_alphaDummy_299_ne_304 f) <|
              TAlphaVar.there nb067_alphaDummy_296_ne_301 (nb067_alphaDummy_299_ne_302 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb067AlphaDummy289))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb067AlphaDummy291 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb067_alphaDummy_297_ne_303 (nb067_alphaDummy_300_ne_304 f) <|
          TAlphaVar.there nb067_alphaDummy_297_ne_301 (nb067_alphaDummy_300_ne_302 f) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
  TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb067AlphaDummy289))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb067AlphaDummy291 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (nb067AlphaDummy289))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb067AlphaDummy291 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb067_alphaDummy_296_ne_307 (nb067_alphaDummy_299_ne_308 f) <|
      TAlphaVar.there nb067_alphaDummy_296_ne_305 (nb067_alphaDummy_299_ne_306 f) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb067AlphaDummy289))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb067AlphaDummy291 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
  TAlphaVar.there nb067_alphaDummy_297_ne_309 (nb067_alphaDummy_300_ne_310 f) <|
  TAlphaVar.there nb067_alphaDummy_297_ne_305 (nb067_alphaDummy_300_ne_306 f) (TAlphaVar.here _ _ _)


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C067C001Part029`. -/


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

theorem nb067_alphaDummy_282_ne_289 : nb067AlphaDummy282 ≠ nb067AlphaDummy289 := by
  unfold nb067AlphaDummy289
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0308 0)

theorem nb067_alphaDummy_284_ne_291 (f : Var) :
    (nb067AlphaDummy284 f) ≠ (nb067AlphaDummy291 f) := by
  unfold nb067AlphaDummy291
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0309 f) 0)

theorem nb067_alphaDummy_282_ne_290 : nb067AlphaDummy282 ≠ nb067AlphaDummy290 := by
  unfold nb067AlphaDummy290
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0308 1)

theorem nb067_alphaDummy_284_ne_292 (f : Var) :
    (nb067AlphaDummy284 f) ≠ (nb067AlphaDummy292 f) := by
  unfold nb067AlphaDummy292
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0309 f) 1)

theorem nb067_alphaDummy_282_ne_315 : nb067AlphaDummy282 ≠ nb067AlphaDummy315 := by
  unfold nb067AlphaDummy315
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0338 0)

theorem nb067_alphaDummy_284_ne_316 (f : Var) :
    (nb067AlphaDummy284 f) ≠ (nb067AlphaDummy316 f) := by
  unfold nb067AlphaDummy316
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0339 f) 0)

theorem nb067_alphaDummy_282_ne_313 : nb067AlphaDummy282 ≠ nb067AlphaDummy313 := by
  unfold nb067AlphaDummy313
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0336 0)

theorem nb067_alphaDummy_284_ne_314 (f : Var) :
    (nb067AlphaDummy284 f) ≠ (nb067AlphaDummy314 f) := by
  unfold nb067AlphaDummy314
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0337 f) 0)

theorem nb067_alphaDummy_289_ne_296 : nb067AlphaDummy289 ≠ nb067AlphaDummy296 := by
  unfold nb067AlphaDummy296
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0312 1)

theorem nb067_alphaDummy_291_ne_299 (f : Var) :
    (nb067AlphaDummy291 f) ≠ (nb067AlphaDummy299 f) := by
  unfold nb067AlphaDummy299
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0313 f) 1)

theorem nb067_alphaDummy_289_ne_295 : nb067AlphaDummy289 ≠ nb067AlphaDummy295 := by
  unfold nb067AlphaDummy295
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0312 0)

theorem nb067_alphaDummy_291_ne_298 (f : Var) :
    (nb067AlphaDummy291 f) ≠ (nb067AlphaDummy298 f) := by
  unfold nb067AlphaDummy298
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0313 f) 0)

theorem nb067_alphaDummy_289_ne_293 : nb067AlphaDummy289 ≠ nb067AlphaDummy293 := by
  unfold nb067AlphaDummy293
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0310 0)

theorem nb067_alphaDummy_291_ne_294 (f : Var) :
    (nb067AlphaDummy291 f) ≠ (nb067AlphaDummy294 f) := by
  unfold nb067AlphaDummy294
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0311 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb067_split_alpha_0069`. -/
@[expose]
noncomputable def nb067SplitAlpha0069 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb067AlphaDummy289), (nb067AlphaDummy291 f)),
        ((nb067AlphaDummy290), (nb067AlphaDummy292 f)),
        ((nb067AlphaDummy315), (nb067AlphaDummy316 f)),
        ((nb067AlphaDummy313), (nb067AlphaDummy314 f)),
        ((nb067AlphaDummy282), (nb067AlphaDummy284 f)),
        ((nb067AlphaDummy281), (nb067AlphaDummy283 f)),
        ((nb067AlphaDummy311), (nb067AlphaDummy312 f)),
        ((nb067AlphaDummy285), (nb067AlphaDummy286 f)),
        ((nb067AlphaDummy278), (nb067AlphaDummy280 f)),
        ((nb067AlphaDummy277), (nb067AlphaDummy279 f)),
        ((nb067AlphaDummy000), f),
        ((nb067AlphaDummy003), (nb067AlphaDummy004 x y f)),
        ((nb067AlphaDummy002), y), ((nb067AlphaDummy001), x),
        ((nb067AlphaDummy005), (nb067AlphaDummy006 x y f))]
      (Wff.imp (Wff.classMem (Class.cv (nb067AlphaDummy289))
          (Class.cv (nb067AlphaDummy282))) (Wff.neg
          (Wff.classEq (Class.cv (nb067AlphaDummy290))
            (synCif (Wff.classMem (Class.cv (nb067AlphaDummy289)) (synCnnc))
              (synCplc (Class.cv (nb067AlphaDummy289)) (synC1c))
              (Class.cv (nb067AlphaDummy289))))))
      (Wff.imp (Wff.classMem (Class.cv (nb067AlphaDummy291 f))
          (Class.cv (nb067AlphaDummy284 f))) (Wff.neg
          (Wff.classEq (Class.cv (nb067AlphaDummy292 f))
            (synCif (Wff.classMem (Class.cv (nb067AlphaDummy291 f)) (synCnnc))
              (synCplc (Class.cv (nb067AlphaDummy291 f)) (synC1c))
              (Class.cv (nb067AlphaDummy291 f)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb067_alphaDummy_282_ne_289 (nb067_alphaDummy_284_ne_291 f) <|
      TAlphaVar.there nb067_alphaDummy_282_ne_290 (nb067_alphaDummy_284_ne_292 f) <|
      TAlphaVar.there nb067_alphaDummy_282_ne_315 (nb067_alphaDummy_284_ne_316 f) <|
      TAlphaVar.there nb067_alphaDummy_282_ne_313 (nb067_alphaDummy_284_ne_314 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb067AlphaDummy282))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb067AlphaDummy284 f))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb067_alphaDummy_289_ne_296 (nb067_alphaDummy_291_ne_299 f) <|
              TAlphaVar.there nb067_alphaDummy_289_ne_295 (nb067_alphaDummy_291_ne_298 f) <|
              TAlphaVar.there nb067_alphaDummy_289_ne_293 (nb067_alphaDummy_291_ne_294 f) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <|
          TAlphaWff.neg (nb067SplitAlpha0068 x y f)) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb067_alphaDummy_289_ne_293 (nb067_alphaDummy_291_ne_294 f) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb067_alphaDummy_289_ne_293 (nb067_alphaDummy_291_ne_294 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb067_alphaDummy_289_ne_293 (nb067_alphaDummy_291_ne_294 f) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])

theorem nb067_alphaDummy_277_ne_282 : nb067AlphaDummy277 ≠ nb067AlphaDummy282 := by
  unfold nb067AlphaDummy282
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0330 1)

theorem nb067_alphaDummy_279_ne_284 (f : Var) :
    (nb067AlphaDummy279 f) ≠ (nb067AlphaDummy284 f) := by
  unfold nb067AlphaDummy284
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0332 f) 1)

theorem nb067_alphaDummy_277_ne_281 : nb067AlphaDummy277 ≠ nb067AlphaDummy281 := by
  unfold nb067AlphaDummy281
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0330 0)

theorem nb067_alphaDummy_279_ne_283 (f : Var) :
    (nb067AlphaDummy279 f) ≠ (nb067AlphaDummy283 f) := by
  unfold nb067AlphaDummy283
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0332 f) 0)

theorem nb067_alphaDummy_277_ne_311 : nb067AlphaDummy277 ≠ nb067AlphaDummy311 := by
  unfold nb067AlphaDummy311
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0334 0)

theorem nb067_alphaDummy_279_ne_312 (f : Var) :
    (nb067AlphaDummy279 f) ≠ (nb067AlphaDummy312 f) := by
  unfold nb067AlphaDummy312
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0335 f) 0)

theorem nb067_alphaDummy_277_ne_285 : nb067AlphaDummy277 ≠ nb067AlphaDummy285 := by
  unfold nb067AlphaDummy285
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb067_support_mem_0331 0)

theorem nb067_alphaDummy_279_ne_286 (f : Var) :
    (nb067AlphaDummy279 f) ≠ (nb067AlphaDummy286 f) := by
  unfold nb067AlphaDummy286
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0333 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb067_split_alpha_0070`. -/
@[expose]
noncomputable def nb067SplitAlpha0070 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb067AlphaDummy311), (nb067AlphaDummy312 f)),
        ((nb067AlphaDummy285), (nb067AlphaDummy286 f)),
        ((nb067AlphaDummy278), (nb067AlphaDummy280 f)),
        ((nb067AlphaDummy277), (nb067AlphaDummy279 f)),
        ((nb067AlphaDummy000), f),
        ((nb067AlphaDummy003), (nb067AlphaDummy004 x y f)),
        ((nb067AlphaDummy002), y), ((nb067AlphaDummy001), x),
        ((nb067AlphaDummy005), (nb067AlphaDummy006 x y f))]
      (Wff.imp (Wff.classMem (Class.cv (nb067AlphaDummy311))
          (Class.cab (nb067AlphaDummy281)
            (synWrex (nb067AlphaDummy282) (Class.cv (nb067AlphaDummy277))
              (Wff.classEq (Class.cv (nb067AlphaDummy281))
                (synCun (synCphi (Class.cv (nb067AlphaDummy282))) (synCsn (synC0c)))))))
        (Wff.neg (Wff.classMem (Class.cv (nb067AlphaDummy311))
            (Class.cab (nb067AlphaDummy281)
              (synWrex (nb067AlphaDummy282) (Class.cv (nb067AlphaDummy277))
                (Wff.classEq (Class.cv (nb067AlphaDummy281))
                  (synCun (synCphi (Class.cv (nb067AlphaDummy282)))
                    (synCsn (synC0c)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb067AlphaDummy312 f))
          (Class.cab (nb067AlphaDummy283 f)
            (synWrex (nb067AlphaDummy284 f) (Class.cv (nb067AlphaDummy279 f))
              (Wff.classEq (Class.cv (nb067AlphaDummy283 f))
                (synCun (synCphi (Class.cv (nb067AlphaDummy284 f)))
                  (synCsn (synC0c))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb067AlphaDummy312 f))
            (Class.cab (nb067AlphaDummy283 f)
              (synWrex (nb067AlphaDummy284 f) (Class.cv (nb067AlphaDummy279 f))
                (Wff.classEq (Class.cv (nb067AlphaDummy283 f))
                  (synCun (synCphi (Class.cv (nb067AlphaDummy284 f)))
                    (synCsn (synC0c))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb067_alphaDummy_277_ne_282 (nb067_alphaDummy_279_ne_284 f) <|
      TAlphaVar.there nb067_alphaDummy_277_ne_281 (nb067_alphaDummy_279_ne_283 f) <|
      TAlphaVar.there nb067_alphaDummy_277_ne_311 (nb067_alphaDummy_279_ne_312 f) <|
      TAlphaVar.there nb067_alphaDummy_277_ne_285 (nb067_alphaDummy_279_ne_286 f) <| TAlphaVar.there
        (freshVar_injective (((synCcnv (Class.cv (nb067AlphaDummy000)))).fv ∪ ((synCvv)).fv) (by
            decide))
        (freshVar_injective (((synCcnv (Class.cv f))).fv ∪ ((synCvv)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb067AlphaDummy278))).fv ∪ ((Class.cv
            (nb067AlphaDummy277))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb067AlphaDummy280 f))).fv ∪ ((Class.cv (nb067AlphaDummy279
            f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex (TAlphaWff.neg (nb067SplitAlpha0069 x y f))) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])

/-- Checked nominal proof certificate identified upstream as `nb067_split_alpha_0071`. -/
@[expose]
noncomputable def nb067SplitAlpha0071 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb067AlphaDummy185), (nb067AlphaDummy188 f)),
        ((nb067AlphaDummy184), (nb067AlphaDummy187 f)),
        ((nb067AlphaDummy183), (nb067AlphaDummy186 f)),
        ((nb067AlphaDummy181), (nb067AlphaDummy182 f)),
        ((nb067AlphaDummy177), (nb067AlphaDummy179 f)),
        ((nb067AlphaDummy178), (nb067AlphaDummy180 f)),
        ((nb067AlphaDummy170), (nb067AlphaDummy172 f)),
        ((nb067AlphaDummy169), (nb067AlphaDummy171 f)),
        ((nb067AlphaDummy175), (nb067AlphaDummy176 f)),
        ((nb067AlphaDummy173), (nb067AlphaDummy174 f)),
        ((nb067AlphaDummy164), (nb067AlphaDummy166 f)),
        ((nb067AlphaDummy163), (nb067AlphaDummy165 f)),
        ((nb067AlphaDummy167), (nb067AlphaDummy168 f)),
        ((nb067AlphaDummy278), (nb067AlphaDummy280 f)),
        ((nb067AlphaDummy277), (nb067AlphaDummy279 f)),
        ((nb067AlphaDummy000), f),
        ((nb067AlphaDummy003), (nb067AlphaDummy004 x y f)),
        ((nb067AlphaDummy002), y), ((nb067AlphaDummy001), x),
        ((nb067AlphaDummy005), (nb067AlphaDummy006 x y f))]
      (Wff.imp (Wff.classEq
          (synCin (Class.cv (nb067AlphaDummy184)) (Class.cv (nb067AlphaDummy185)))
          (synC0)) (Wff.neg (Wff.classEq (Class.cv (nb067AlphaDummy183))
            (synCun (Class.cv (nb067AlphaDummy184)) (Class.cv (nb067AlphaDummy185))))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (nb067AlphaDummy187 f))
            (Class.cv (nb067AlphaDummy188 f))) (synC0)) (Wff.neg
          (Wff.classEq (Class.cv (nb067AlphaDummy186 f))
            (synCun (Class.cv (nb067AlphaDummy187 f))
              (Class.cv (nb067AlphaDummy188 f)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb067_alphaDummy_184_ne_191 (nb067_alphaDummy_187_ne_192 f) <|
              TAlphaVar.there nb067_alphaDummy_184_ne_189 (nb067_alphaDummy_187_ne_190 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb067AlphaDummy177))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb067AlphaDummy179 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb067_alphaDummy_185_ne_191 (nb067_alphaDummy_188_ne_192 f) <|
          TAlphaVar.there nb067_alphaDummy_185_ne_189 (nb067_alphaDummy_188_ne_190 f) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
  TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb067AlphaDummy177))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb067AlphaDummy179 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (nb067AlphaDummy177))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb067AlphaDummy179 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb067_alphaDummy_184_ne_195 (nb067_alphaDummy_187_ne_196 f) <|
      TAlphaVar.there nb067_alphaDummy_184_ne_193 (nb067_alphaDummy_187_ne_194 f) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb067AlphaDummy177))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb067AlphaDummy179 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
  TAlphaVar.there nb067_alphaDummy_185_ne_197 (nb067_alphaDummy_188_ne_198 f) <|
  TAlphaVar.there nb067_alphaDummy_185_ne_193 (nb067_alphaDummy_188_ne_194 f) (TAlphaVar.here _ _ _)

/-- Checked nominal proof certificate identified upstream as `nb067_split_alpha_0072`. -/
@[expose]
noncomputable def nb067SplitAlpha0072 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb067AlphaDummy177), (nb067AlphaDummy179 f)),
        ((nb067AlphaDummy178), (nb067AlphaDummy180 f)),
        ((nb067AlphaDummy170), (nb067AlphaDummy172 f)),
        ((nb067AlphaDummy169), (nb067AlphaDummy171 f)),
        ((nb067AlphaDummy175), (nb067AlphaDummy176 f)),
        ((nb067AlphaDummy173), (nb067AlphaDummy174 f)),
        ((nb067AlphaDummy164), (nb067AlphaDummy166 f)),
        ((nb067AlphaDummy163), (nb067AlphaDummy165 f)),
        ((nb067AlphaDummy167), (nb067AlphaDummy168 f)),
        ((nb067AlphaDummy278), (nb067AlphaDummy280 f)),
        ((nb067AlphaDummy277), (nb067AlphaDummy279 f)),
        ((nb067AlphaDummy000), f),
        ((nb067AlphaDummy003), (nb067AlphaDummy004 x y f)),
        ((nb067AlphaDummy002), y), ((nb067AlphaDummy001), x),
        ((nb067AlphaDummy005), (nb067AlphaDummy006 x y f))]
      (Wff.imp (Wff.classMem (Class.cv (nb067AlphaDummy177))
          (Class.cv (nb067AlphaDummy170))) (Wff.neg
          (Wff.classEq (Class.cv (nb067AlphaDummy178))
            (synCif (Wff.classMem (Class.cv (nb067AlphaDummy177)) (synCnnc))
              (synCplc (Class.cv (nb067AlphaDummy177)) (synC1c))
              (Class.cv (nb067AlphaDummy177))))))
      (Wff.imp (Wff.classMem (Class.cv (nb067AlphaDummy179 f))
          (Class.cv (nb067AlphaDummy172 f))) (Wff.neg
          (Wff.classEq (Class.cv (nb067AlphaDummy180 f))
            (synCif (Wff.classMem (Class.cv (nb067AlphaDummy179 f)) (synCnnc))
              (synCplc (Class.cv (nb067AlphaDummy179 f)) (synC1c))
              (Class.cv (nb067AlphaDummy179 f)))))) :=
  (TAlphaWff.imp (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cv
        (TAlphaVar.there (show (nb067AlphaDummy170) ≠ (nb067AlphaDummy177) from (by
              unfold nb067AlphaDummy177;
              with_reducible
                exact (Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0182) 0))))
          (show (nb067AlphaDummy172 f) ≠ (nb067AlphaDummy179 f) from (by
              unfold nb067AlphaDummy179;
              with_reducible
                exact (Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0183 f) 0))))
          (TAlphaVar.there (show (nb067AlphaDummy170) ≠ (nb067AlphaDummy178) from (by
                unfold nb067AlphaDummy178;
                with_reducible
                  exact (Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0182) 1))))
            (show (nb067AlphaDummy172 f) ≠ (nb067AlphaDummy180 f) from (by
                unfold nb067AlphaDummy180;
                with_reducible
                  exact (Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0183 f) 1))))
            (TAlphaVar.here _ _ _))))) (TAlphaWff.neg (TAlphaWff.classEq (TAlphaClass.cv
          (TAlphaVar.there
            (freshVar_injective (((Class.cv (nb067AlphaDummy170))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb067AlphaDummy172 f))).fv) (by decide))
            (TAlphaVar.here _ _ _))) (TAlphaClass.cab (TAlphaWff.imp (TAlphaWff.neg
              (TAlphaWff.conj (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                  (TAlphaClass.cab (TAlphaWff.ex (TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                          (TAlphaClass.cv (TAlphaVar.there
                              (show (nb067AlphaDummy177) ≠ (nb067AlphaDummy184) from (by
                                  unfold nb067AlphaDummy184;
                                  with_reducible
                                    exact
                                      (Nat.ne_of_lt
                                        (mem_lt_freshVar (nb067_support_mem_0186) 1))))
                              (show (nb067AlphaDummy179 f) ≠ (nb067AlphaDummy187 f) from
                                (by
                                  unfold nb067AlphaDummy187;
                                  with_reducible
                                    exact
                                      (Nat.ne_of_lt
                                        (mem_lt_freshVar (nb067_support_mem_0187 f) 1))))
                              (TAlphaVar.there
                                (show (nb067AlphaDummy177) ≠ (nb067AlphaDummy183) from (by
                                    unfold nb067AlphaDummy183;
                                    with_reducible
                                      exact
                                        (Nat.ne_of_lt
                                          (mem_lt_freshVar (nb067_support_mem_0186) 0)))) (show
                                  (nb067AlphaDummy179 f) ≠ (nb067AlphaDummy186 f) from (by
                                    unfold nb067AlphaDummy186;
                                    with_reducible
                                      exact
                                        (Nat.ne_of_lt
                                          (mem_lt_freshVar (nb067_support_mem_0187 f)
                                            0)))) (TAlphaVar.there
                                  (show (nb067AlphaDummy177) ≠ (nb067AlphaDummy181) from
                                    (by
                                      unfold nb067AlphaDummy181;
                                      with_reducible
                                        exact
                                          (Nat.ne_of_lt
                                            (mem_lt_freshVar (nb067_support_mem_0184)
                                              0)))) (show
                                    (nb067AlphaDummy179 f) ≠ (nb067AlphaDummy182 f) from
                                    (by
                                      unfold nb067AlphaDummy182;
                                      with_reducible
                                        exact
                                          (Nat.ne_of_lt
                                            (mem_lt_freshVar (nb067_support_mem_0185 f)
                                              0)))) (TAlphaVar.here _ _ _)))))) (TAlphaWff.ex
                          (TAlphaWff.conj
                            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                              (TAlphaClass.reflOfClosed
                                [((nb067AlphaDummy185), (nb067AlphaDummy188 f)),
                                  ((nb067AlphaDummy184), (nb067AlphaDummy187 f)),
                                  ((nb067AlphaDummy183), (nb067AlphaDummy186 f)),
                                  ((nb067AlphaDummy181), (nb067AlphaDummy182 f)),
                                  ((nb067AlphaDummy177), (nb067AlphaDummy179 f)),
                                  ((nb067AlphaDummy178), (nb067AlphaDummy180 f)),
                                  ((nb067AlphaDummy170), (nb067AlphaDummy172 f)),
                                  ((nb067AlphaDummy169), (nb067AlphaDummy171 f)),
                                  ((nb067AlphaDummy175), (nb067AlphaDummy176 f)),
                                  ((nb067AlphaDummy173), (nb067AlphaDummy174 f)),
                                  ((nb067AlphaDummy164), (nb067AlphaDummy166 f)),
                                  ((nb067AlphaDummy163), (nb067AlphaDummy165 f)),
                                  ((nb067AlphaDummy167), (nb067AlphaDummy168 f)),
                                  ((nb067AlphaDummy278), (nb067AlphaDummy280 f)),
                                  ((nb067AlphaDummy277), (nb067AlphaDummy279 f)),
                                  ((nb067AlphaDummy000), f), ((nb067AlphaDummy003),
                                    (nb067AlphaDummy004 x y f)),
                                  ((nb067AlphaDummy002), y), ((nb067AlphaDummy001), x),
                                  ((nb067AlphaDummy005), (nb067AlphaDummy006 x y f))]
                                (synC1c) (by simp only [fv_syn_c1c])))
                            (TAlphaWff.neg (nb067SplitAlpha0071 x y f))))))))
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.there
                      (show (nb067AlphaDummy177) ≠ (nb067AlphaDummy181) from (by
                          unfold nb067AlphaDummy181;
                          with_reducible
                            exact
                              (Nat.ne_of_lt
                                (mem_lt_freshVar (nb067_support_mem_0184) 0))))
                      (show (nb067AlphaDummy179 f) ≠ (nb067AlphaDummy182 f) from (by
                          unfold nb067AlphaDummy182;
                          with_reducible
                            exact
                              (Nat.ne_of_lt
                                (mem_lt_freshVar (nb067_support_mem_0185 f) 0))))
                      (TAlphaVar.here _ _ _))) (TAlphaClass.reflOfClosed
                    [((nb067AlphaDummy181), (nb067AlphaDummy182 f)),
                      ((nb067AlphaDummy177), (nb067AlphaDummy179 f)),
                      ((nb067AlphaDummy178), (nb067AlphaDummy180 f)),
                      ((nb067AlphaDummy170), (nb067AlphaDummy172 f)),
                      ((nb067AlphaDummy169), (nb067AlphaDummy171 f)),
                      ((nb067AlphaDummy175), (nb067AlphaDummy176 f)),
                      ((nb067AlphaDummy173), (nb067AlphaDummy174 f)),
                      ((nb067AlphaDummy164), (nb067AlphaDummy166 f)),
                      ((nb067AlphaDummy163), (nb067AlphaDummy165 f)),
                      ((nb067AlphaDummy167), (nb067AlphaDummy168 f)),
                      ((nb067AlphaDummy278), (nb067AlphaDummy280 f)),
                      ((nb067AlphaDummy277), (nb067AlphaDummy279 f)),
                      ((nb067AlphaDummy000), f),
                      ((nb067AlphaDummy003), (nb067AlphaDummy004 x y f)),
                      ((nb067AlphaDummy002), y), ((nb067AlphaDummy001), x),
                      ((nb067AlphaDummy005), (nb067AlphaDummy006 x y f))]
                    (synCnnc) (by simp only [fv_syn_cnnc]))))) (TAlphaWff.conj
              (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cv
                  (TAlphaVar.there (show (nb067AlphaDummy177) ≠ (nb067AlphaDummy181) from
                      (by
                        unfold nb067AlphaDummy181;
                        with_reducible
                          exact
                            (Nat.ne_of_lt (mem_lt_freshVar (nb067_support_mem_0184) 0))))
                    (show (nb067AlphaDummy179 f) ≠ (nb067AlphaDummy182 f) from (by
                        unfold nb067AlphaDummy182;
                        with_reducible
                          exact
                            (Nat.ne_of_lt
                              (mem_lt_freshVar (nb067_support_mem_0185 f) 0))))
                    (TAlphaVar.here _ _ _)))) (TAlphaWff.neg (TAlphaWff.classMem (TAlphaClass.cv
                    (TAlphaVar.there
                      (show (nb067AlphaDummy177) ≠ (nb067AlphaDummy181) from (by
                          unfold nb067AlphaDummy181;
                          with_reducible
                            exact
                              (Nat.ne_of_lt
                                (mem_lt_freshVar (nb067_support_mem_0184) 0))))
                      (show (nb067AlphaDummy179 f) ≠ (nb067AlphaDummy182 f) from (by
                          unfold nb067AlphaDummy182;
                          with_reducible
                            exact
                              (Nat.ne_of_lt
                                (mem_lt_freshVar (nb067_support_mem_0185 f) 0))))
                      (TAlphaVar.here _ _ _))) (TAlphaClass.reflOfClosed
                    [((nb067AlphaDummy181), (nb067AlphaDummy182 f)),
                      ((nb067AlphaDummy177), (nb067AlphaDummy179 f)),
                      ((nb067AlphaDummy178), (nb067AlphaDummy180 f)),
                      ((nb067AlphaDummy170), (nb067AlphaDummy172 f)),
                      ((nb067AlphaDummy169), (nb067AlphaDummy171 f)),
                      ((nb067AlphaDummy175), (nb067AlphaDummy176 f)),
                      ((nb067AlphaDummy173), (nb067AlphaDummy174 f)),
                      ((nb067AlphaDummy164), (nb067AlphaDummy166 f)),
                      ((nb067AlphaDummy163), (nb067AlphaDummy165 f)),
                      ((nb067AlphaDummy167), (nb067AlphaDummy168 f)),
                      ((nb067AlphaDummy278), (nb067AlphaDummy280 f)),
                      ((nb067AlphaDummy277), (nb067AlphaDummy279 f)),
                      ((nb067AlphaDummy000), f),
                      ((nb067AlphaDummy003), (nb067AlphaDummy004 x y f)),
                      ((nb067AlphaDummy002), y), ((nb067AlphaDummy001), x),
                      ((nb067AlphaDummy005), (nb067AlphaDummy006 x y f))]
                    (synCnnc) (by simp only [fv_syn_cnnc]))))))))))


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C067C001Part030`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb067_split_alpha_0073`. -/
@[expose]
noncomputable def nb067SplitAlpha0073 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb067AlphaDummy185), (nb067AlphaDummy188 f)),
        ((nb067AlphaDummy184), (nb067AlphaDummy187 f)),
        ((nb067AlphaDummy183), (nb067AlphaDummy186 f)),
        ((nb067AlphaDummy181), (nb067AlphaDummy182 f)),
        ((nb067AlphaDummy177), (nb067AlphaDummy179 f)),
        ((nb067AlphaDummy178), (nb067AlphaDummy180 f)),
        ((nb067AlphaDummy203), (nb067AlphaDummy204 f)),
        ((nb067AlphaDummy201), (nb067AlphaDummy202 f)),
        ((nb067AlphaDummy170), (nb067AlphaDummy172 f)),
        ((nb067AlphaDummy169), (nb067AlphaDummy171 f)),
        ((nb067AlphaDummy199), (nb067AlphaDummy200 f)),
        ((nb067AlphaDummy173), (nb067AlphaDummy174 f)),
        ((nb067AlphaDummy164), (nb067AlphaDummy166 f)),
        ((nb067AlphaDummy163), (nb067AlphaDummy165 f)),
        ((nb067AlphaDummy167), (nb067AlphaDummy168 f)),
        ((nb067AlphaDummy278), (nb067AlphaDummy280 f)),
        ((nb067AlphaDummy277), (nb067AlphaDummy279 f)),
        ((nb067AlphaDummy000), f),
        ((nb067AlphaDummy003), (nb067AlphaDummy004 x y f)),
        ((nb067AlphaDummy002), y), ((nb067AlphaDummy001), x),
        ((nb067AlphaDummy005), (nb067AlphaDummy006 x y f))]
      (Wff.imp (Wff.classEq
          (synCin (Class.cv (nb067AlphaDummy184)) (Class.cv (nb067AlphaDummy185)))
          (synC0)) (Wff.neg (Wff.classEq (Class.cv (nb067AlphaDummy183))
            (synCun (Class.cv (nb067AlphaDummy184)) (Class.cv (nb067AlphaDummy185))))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (nb067AlphaDummy187 f))
            (Class.cv (nb067AlphaDummy188 f))) (synC0)) (Wff.neg
          (Wff.classEq (Class.cv (nb067AlphaDummy186 f))
            (synCun (Class.cv (nb067AlphaDummy187 f))
              (Class.cv (nb067AlphaDummy188 f)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb067_alphaDummy_184_ne_191 (nb067_alphaDummy_187_ne_192 f) <|
              TAlphaVar.there nb067_alphaDummy_184_ne_189 (nb067_alphaDummy_187_ne_190 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb067AlphaDummy177))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb067AlphaDummy179 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb067_alphaDummy_185_ne_191 (nb067_alphaDummy_188_ne_192 f) <|
          TAlphaVar.there nb067_alphaDummy_185_ne_189 (nb067_alphaDummy_188_ne_190 f) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
  TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb067AlphaDummy177))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb067AlphaDummy179 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (nb067AlphaDummy177))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb067AlphaDummy179 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb067_alphaDummy_184_ne_195 (nb067_alphaDummy_187_ne_196 f) <|
      TAlphaVar.there nb067_alphaDummy_184_ne_193 (nb067_alphaDummy_187_ne_194 f) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb067AlphaDummy177))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb067AlphaDummy179 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
  TAlphaVar.there nb067_alphaDummy_185_ne_197 (nb067_alphaDummy_188_ne_198 f) <|
  TAlphaVar.there nb067_alphaDummy_185_ne_193 (nb067_alphaDummy_188_ne_194 f) (TAlphaVar.here _ _ _)

/-- Checked nominal proof certificate identified upstream as `nb067_split_alpha_0074`. -/
@[expose]
noncomputable def nb067SplitAlpha0074 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb067AlphaDummy177), (nb067AlphaDummy179 f)),
        ((nb067AlphaDummy178), (nb067AlphaDummy180 f)),
        ((nb067AlphaDummy203), (nb067AlphaDummy204 f)),
        ((nb067AlphaDummy201), (nb067AlphaDummy202 f)),
        ((nb067AlphaDummy170), (nb067AlphaDummy172 f)),
        ((nb067AlphaDummy169), (nb067AlphaDummy171 f)),
        ((nb067AlphaDummy199), (nb067AlphaDummy200 f)),
        ((nb067AlphaDummy173), (nb067AlphaDummy174 f)),
        ((nb067AlphaDummy164), (nb067AlphaDummy166 f)),
        ((nb067AlphaDummy163), (nb067AlphaDummy165 f)),
        ((nb067AlphaDummy167), (nb067AlphaDummy168 f)),
        ((nb067AlphaDummy278), (nb067AlphaDummy280 f)),
        ((nb067AlphaDummy277), (nb067AlphaDummy279 f)),
        ((nb067AlphaDummy000), f),
        ((nb067AlphaDummy003), (nb067AlphaDummy004 x y f)),
        ((nb067AlphaDummy002), y), ((nb067AlphaDummy001), x),
        ((nb067AlphaDummy005), (nb067AlphaDummy006 x y f))]
      (Wff.imp (Wff.classMem (Class.cv (nb067AlphaDummy177))
          (Class.cv (nb067AlphaDummy170))) (Wff.neg
          (Wff.classEq (Class.cv (nb067AlphaDummy178))
            (synCif (Wff.classMem (Class.cv (nb067AlphaDummy177)) (synCnnc))
              (synCplc (Class.cv (nb067AlphaDummy177)) (synC1c))
              (Class.cv (nb067AlphaDummy177))))))
      (Wff.imp (Wff.classMem (Class.cv (nb067AlphaDummy179 f))
          (Class.cv (nb067AlphaDummy172 f))) (Wff.neg
          (Wff.classEq (Class.cv (nb067AlphaDummy180 f))
            (synCif (Wff.classMem (Class.cv (nb067AlphaDummy179 f)) (synCnnc))
              (synCplc (Class.cv (nb067AlphaDummy179 f)) (synC1c))
              (Class.cv (nb067AlphaDummy179 f)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb067_alphaDummy_170_ne_177 (nb067_alphaDummy_172_ne_179 f) <|
      TAlphaVar.there nb067_alphaDummy_170_ne_178 (nb067_alphaDummy_172_ne_180 f) <|
      TAlphaVar.there nb067_alphaDummy_170_ne_203 (nb067_alphaDummy_172_ne_204 f) <|
      TAlphaVar.there nb067_alphaDummy_170_ne_201 (nb067_alphaDummy_172_ne_202 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb067AlphaDummy170))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb067AlphaDummy172 f))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb067_alphaDummy_177_ne_184 (nb067_alphaDummy_179_ne_187 f) <|
              TAlphaVar.there nb067_alphaDummy_177_ne_183 (nb067_alphaDummy_179_ne_186 f) <|
              TAlphaVar.there nb067_alphaDummy_177_ne_181 (nb067_alphaDummy_179_ne_182 f) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <|
          TAlphaWff.neg (nb067SplitAlpha0073 x y f)) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb067_alphaDummy_177_ne_181 (nb067_alphaDummy_179_ne_182 f) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb067_alphaDummy_177_ne_181 (nb067_alphaDummy_179_ne_182 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb067_alphaDummy_177_ne_181 (nb067_alphaDummy_179_ne_182 f) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])

/-- Checked nominal proof certificate identified upstream as `nb067_split_alpha_0075`. -/
@[expose]
noncomputable def nb067SplitAlpha0075 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb067AlphaDummy199), (nb067AlphaDummy200 f)),
        ((nb067AlphaDummy173), (nb067AlphaDummy174 f)),
        ((nb067AlphaDummy164), (nb067AlphaDummy166 f)),
        ((nb067AlphaDummy163), (nb067AlphaDummy165 f)),
        ((nb067AlphaDummy167), (nb067AlphaDummy168 f)),
        ((nb067AlphaDummy278), (nb067AlphaDummy280 f)),
        ((nb067AlphaDummy277), (nb067AlphaDummy279 f)),
        ((nb067AlphaDummy000), f),
        ((nb067AlphaDummy003), (nb067AlphaDummy004 x y f)),
        ((nb067AlphaDummy002), y), ((nb067AlphaDummy001), x),
        ((nb067AlphaDummy005), (nb067AlphaDummy006 x y f))]
      (Wff.imp (Wff.classMem (Class.cv (nb067AlphaDummy199))
          (Class.cab (nb067AlphaDummy169)
            (synWrex (nb067AlphaDummy170) (Class.cv (nb067AlphaDummy164))
              (Wff.classEq (Class.cv (nb067AlphaDummy169))
                (synCun (synCphi (Class.cv (nb067AlphaDummy170))) (synCsn (synC0c)))))))
        (Wff.neg (Wff.classMem (Class.cv (nb067AlphaDummy199))
            (Class.cab (nb067AlphaDummy169)
              (synWrex (nb067AlphaDummy170) (Class.cv (nb067AlphaDummy164))
                (Wff.classEq (Class.cv (nb067AlphaDummy169))
                  (synCun (synCphi (Class.cv (nb067AlphaDummy170)))
                    (synCsn (synC0c)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb067AlphaDummy200 f))
          (Class.cab (nb067AlphaDummy171 f)
            (synWrex (nb067AlphaDummy172 f) (Class.cv (nb067AlphaDummy166 f))
              (Wff.classEq (Class.cv (nb067AlphaDummy171 f))
                (synCun (synCphi (Class.cv (nb067AlphaDummy172 f)))
                  (synCsn (synC0c))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb067AlphaDummy200 f))
            (Class.cab (nb067AlphaDummy171 f)
              (synWrex (nb067AlphaDummy172 f) (Class.cv (nb067AlphaDummy166 f))
                (Wff.classEq (Class.cv (nb067AlphaDummy171 f))
                  (synCun (synCphi (Class.cv (nb067AlphaDummy172 f)))
                    (synCsn (synC0c))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb067_alphaDummy_164_ne_170 (nb067_alphaDummy_166_ne_172 f) <|
      TAlphaVar.there nb067_alphaDummy_164_ne_169 (nb067_alphaDummy_166_ne_171 f) <|
      TAlphaVar.there nb067_alphaDummy_164_ne_199 (nb067_alphaDummy_166_ne_200 f) <|
      TAlphaVar.there nb067_alphaDummy_164_ne_173 (nb067_alphaDummy_166_ne_174 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb067AlphaDummy163))).fv ∪ ((Class.cv
            (nb067AlphaDummy164))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb067AlphaDummy165 f))).fv ∪ ((Class.cv (nb067AlphaDummy166
            f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex (TAlphaWff.neg (nb067SplitAlpha0074 x y f))) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])

/-- Checked nominal proof certificate identified upstream as `nb067_split_alpha_0076`. -/
@[expose]
noncomputable def nb067SplitAlpha0076 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb067AlphaDummy221), (nb067AlphaDummy224 f)),
        ((nb067AlphaDummy220), (nb067AlphaDummy223 f)),
        ((nb067AlphaDummy219), (nb067AlphaDummy222 f)),
        ((nb067AlphaDummy217), (nb067AlphaDummy218 f)),
        ((nb067AlphaDummy213), (nb067AlphaDummy215 f)),
        ((nb067AlphaDummy214), (nb067AlphaDummy216 f)),
        ((nb067AlphaDummy206), (nb067AlphaDummy208 f)),
        ((nb067AlphaDummy205), (nb067AlphaDummy207 f)),
        ((nb067AlphaDummy211), (nb067AlphaDummy212 f)),
        ((nb067AlphaDummy209), (nb067AlphaDummy210 f)),
        ((nb067AlphaDummy164), (nb067AlphaDummy166 f)),
        ((nb067AlphaDummy163), (nb067AlphaDummy165 f)),
        ((nb067AlphaDummy167), (nb067AlphaDummy168 f)),
        ((nb067AlphaDummy278), (nb067AlphaDummy280 f)),
        ((nb067AlphaDummy277), (nb067AlphaDummy279 f)),
        ((nb067AlphaDummy000), f),
        ((nb067AlphaDummy003), (nb067AlphaDummy004 x y f)),
        ((nb067AlphaDummy002), y), ((nb067AlphaDummy001), x),
        ((nb067AlphaDummy005), (nb067AlphaDummy006 x y f))]
      (Wff.imp (Wff.classEq
          (synCin (Class.cv (nb067AlphaDummy220)) (Class.cv (nb067AlphaDummy221)))
          (synC0)) (Wff.neg (Wff.classEq (Class.cv (nb067AlphaDummy219))
            (synCun (Class.cv (nb067AlphaDummy220)) (Class.cv (nb067AlphaDummy221))))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (nb067AlphaDummy223 f))
            (Class.cv (nb067AlphaDummy224 f))) (synC0)) (Wff.neg
          (Wff.classEq (Class.cv (nb067AlphaDummy222 f))
            (synCun (Class.cv (nb067AlphaDummy223 f))
              (Class.cv (nb067AlphaDummy224 f)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb067_alphaDummy_220_ne_227 (nb067_alphaDummy_223_ne_228 f) <|
              TAlphaVar.there nb067_alphaDummy_220_ne_225 (nb067_alphaDummy_223_ne_226 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb067AlphaDummy213))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb067AlphaDummy215 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb067_alphaDummy_221_ne_227 (nb067_alphaDummy_224_ne_228 f) <|
          TAlphaVar.there nb067_alphaDummy_221_ne_225 (nb067_alphaDummy_224_ne_226 f) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
  TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb067AlphaDummy213))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb067AlphaDummy215 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (nb067AlphaDummy213))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb067AlphaDummy215 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb067_alphaDummy_220_ne_231 (nb067_alphaDummy_223_ne_232 f) <|
      TAlphaVar.there nb067_alphaDummy_220_ne_229 (nb067_alphaDummy_223_ne_230 f) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb067AlphaDummy213))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb067AlphaDummy215 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
  TAlphaVar.there nb067_alphaDummy_221_ne_233 (nb067_alphaDummy_224_ne_234 f) <|
  TAlphaVar.there nb067_alphaDummy_221_ne_229 (nb067_alphaDummy_224_ne_230 f) (TAlphaVar.here _ _ _)


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
