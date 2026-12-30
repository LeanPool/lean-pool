/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C078C001Block015

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C078C001Part051`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0020`. -/
@[expose]
noncomputable def nb078SplitAlpha0020 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb078AlphaDummy199), (nb078AlphaDummy200 f)),
        ((nb078AlphaDummy168), (nb078AlphaDummy170 f)),
        ((nb078AlphaDummy167), (nb078AlphaDummy169 f)),
        ((nb078AlphaDummy197), (nb078AlphaDummy198 f)),
        ((nb078AlphaDummy171), (nb078AlphaDummy172 f)),
        ((nb078AlphaDummy011), (nb078AlphaDummy014 f)),
        ((nb078AlphaDummy010), (nb078AlphaDummy013 f)),
        ((nb078AlphaDummy009), (nb078AlphaDummy012 f)),
        ((nb078AlphaDummy015), (nb078AlphaDummy016 f)),
        ((nb078AlphaDummy000), f), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.neg (synWa (Wff.classMem (Class.cv (nb078AlphaDummy199))
            (synCcompl (synCphi (Class.cv (nb078AlphaDummy168)))))
          (Wff.classMem (Class.cv (nb078AlphaDummy199)) (synCcompl (synCsn (synC0c))))))
      (Wff.neg (synWa (Wff.classMem (Class.cv (nb078AlphaDummy200 f))
            (synCcompl (synCphi (Class.cv (nb078AlphaDummy170 f)))))
          (Wff.classMem (Class.cv (nb078AlphaDummy200 f))
            (synCcompl (synCsn (synC0c)))))) :=
  TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_168_ne_175 (nb078_alphaDummy_170_ne_177 f) <|
          TAlphaVar.there nb078_alphaDummy_168_ne_176 (nb078_alphaDummy_170_ne_178 f) <|
          TAlphaVar.there nb078_alphaDummy_168_ne_201 (nb078_alphaDummy_170_ne_202 f) <|
          TAlphaVar.there nb078_alphaDummy_168_ne_199 (nb078_alphaDummy_170_ne_200 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb078AlphaDummy168))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb078AlphaDummy170 f))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
        (TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_175_ne_182 (nb078_alphaDummy_177_ne_185 f) <|
                  TAlphaVar.there nb078_alphaDummy_175_ne_181 (nb078_alphaDummy_177_ne_184 f) <|
                  TAlphaVar.there nb078_alphaDummy_175_ne_179 (nb078_alphaDummy_177_ne_180 f) <|
                  TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
                (TAlphaWff.classEq
                    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there nb078_alphaDummy_182_ne_189
                            (nb078_alphaDummy_185_ne_190 f) <| TAlphaVar.there
                            nb078_alphaDummy_182_ne_187 (nb078_alphaDummy_185_ne_188 f) <|
                          TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb078AlphaDummy175))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb078AlphaDummy177 f))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_183_ne_189 (nb078_alphaDummy_186_ne_190 f) <|
                      TAlphaVar.there nb078_alphaDummy_183_ne_187 (nb078_alphaDummy_186_ne_188 f) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy175))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy177 f))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy175))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy177 f))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_182_ne_193 (nb078_alphaDummy_185_ne_194 f) <|
                  TAlphaVar.there nb078_alphaDummy_182_ne_191 (nb078_alphaDummy_185_ne_192 f) <|
                  TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy175))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy177 f))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_183_ne_195 (nb078_alphaDummy_186_ne_196 f) <|
              TAlphaVar.there nb078_alphaDummy_183_ne_191 (nb078_alphaDummy_186_ne_192 f) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem
            (TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_175_ne_179 (nb078_alphaDummy_177_ne_180 f) <|
              TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_175_ne_179 (nb078_alphaDummy_177_ne_180 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_175_ne_179 (nb078_alphaDummy_177_ne_180 f) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C078C001Part052`. -/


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

theorem nb078_alphaDummy_203_ne_208 : nb078AlphaDummy203 ≠ nb078AlphaDummy208 := by
  unfold nb078AlphaDummy208
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0238 1)

theorem nb078_alphaDummy_205_ne_210 (f : Var) :
    (nb078AlphaDummy205 f) ≠ (nb078AlphaDummy210 f) := by
  unfold nb078AlphaDummy210
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0240 f) 1)

theorem nb078_alphaDummy_203_ne_207 : nb078AlphaDummy203 ≠ nb078AlphaDummy207 := by
  unfold nb078AlphaDummy207
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0238 0)

theorem nb078_alphaDummy_205_ne_209 (f : Var) :
    (nb078AlphaDummy205 f) ≠ (nb078AlphaDummy209 f) := by
  unfold nb078AlphaDummy209
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0240 f) 0)

theorem nb078_alphaDummy_203_ne_237 : nb078AlphaDummy203 ≠ nb078AlphaDummy237 := by
  unfold nb078AlphaDummy237
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0242 0)

theorem nb078_alphaDummy_205_ne_238 (f : Var) :
    (nb078AlphaDummy205 f) ≠ (nb078AlphaDummy238 f) := by
  unfold nb078AlphaDummy238
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0243 f) 0)

theorem nb078_alphaDummy_203_ne_211 : nb078AlphaDummy203 ≠ nb078AlphaDummy211 := by
  unfold nb078AlphaDummy211
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0239 0)

theorem nb078_alphaDummy_205_ne_212 (f : Var) :
    (nb078AlphaDummy205 f) ≠ (nb078AlphaDummy212 f) := by
  unfold nb078AlphaDummy212
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0241 f) 0)

theorem nb078_alphaDummy_208_ne_215 : nb078AlphaDummy208 ≠ nb078AlphaDummy215 := by
  unfold nb078AlphaDummy215
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0216 0)

theorem nb078_alphaDummy_210_ne_217 (f : Var) :
    (nb078AlphaDummy210 f) ≠ (nb078AlphaDummy217 f) := by
  unfold nb078AlphaDummy217
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0217 f) 0)

theorem nb078_alphaDummy_208_ne_216 : nb078AlphaDummy208 ≠ nb078AlphaDummy216 := by
  unfold nb078AlphaDummy216
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0216 1)

theorem nb078_alphaDummy_210_ne_218 (f : Var) :
    (nb078AlphaDummy210 f) ≠ (nb078AlphaDummy218 f) := by
  unfold nb078AlphaDummy218
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0217 f) 1)

theorem nb078_alphaDummy_208_ne_241 : nb078AlphaDummy208 ≠ nb078AlphaDummy241 := by
  unfold nb078AlphaDummy241
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0246 0)

theorem nb078_alphaDummy_210_ne_242 (f : Var) :
    (nb078AlphaDummy210 f) ≠ (nb078AlphaDummy242 f) := by
  unfold nb078AlphaDummy242
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0247 f) 0)

theorem nb078_alphaDummy_208_ne_239 : nb078AlphaDummy208 ≠ nb078AlphaDummy239 := by
  unfold nb078AlphaDummy239
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0244 0)

theorem nb078_alphaDummy_210_ne_240 (f : Var) :
    (nb078AlphaDummy210 f) ≠ (nb078AlphaDummy240 f) := by
  unfold nb078AlphaDummy240
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0245 f) 0)

theorem nb078_alphaDummy_215_ne_222 : nb078AlphaDummy215 ≠ nb078AlphaDummy222 := by
  unfold nb078AlphaDummy222
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0220 1)

theorem nb078_alphaDummy_217_ne_225 (f : Var) :
    (nb078AlphaDummy217 f) ≠ (nb078AlphaDummy225 f) := by
  unfold nb078AlphaDummy225
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0221 f) 1)

theorem nb078_alphaDummy_215_ne_221 : nb078AlphaDummy215 ≠ nb078AlphaDummy221 := by
  unfold nb078AlphaDummy221
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0220 0)

theorem nb078_alphaDummy_217_ne_224 (f : Var) :
    (nb078AlphaDummy217 f) ≠ (nb078AlphaDummy224 f) := by
  unfold nb078AlphaDummy224
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0221 f) 0)

theorem nb078_alphaDummy_215_ne_219 : nb078AlphaDummy215 ≠ nb078AlphaDummy219 := by
  unfold nb078AlphaDummy219
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0218 0)

theorem nb078_alphaDummy_217_ne_220 (f : Var) :
    (nb078AlphaDummy217 f) ≠ (nb078AlphaDummy220 f) := by
  unfold nb078AlphaDummy220
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0219 f) 0)

theorem nb078_alphaDummy_222_ne_229 : nb078AlphaDummy222 ≠ nb078AlphaDummy229 := by
  unfold nb078AlphaDummy229
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0224 0)

theorem nb078_alphaDummy_225_ne_230 (f : Var) :
    (nb078AlphaDummy225 f) ≠ (nb078AlphaDummy230 f) := by
  unfold nb078AlphaDummy230
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0225 f) 0)

theorem nb078_alphaDummy_222_ne_227 : nb078AlphaDummy222 ≠ nb078AlphaDummy227 := by
  unfold nb078AlphaDummy227
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0222 0)

theorem nb078_alphaDummy_225_ne_228 (f : Var) :
    (nb078AlphaDummy225 f) ≠ (nb078AlphaDummy228 f) := by
  unfold nb078AlphaDummy228
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0223 f) 0)

theorem nb078_alphaDummy_223_ne_229 : nb078AlphaDummy223 ≠ nb078AlphaDummy229 := by
  unfold nb078AlphaDummy229
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0228 0)

theorem nb078_alphaDummy_226_ne_230 (f : Var) :
    (nb078AlphaDummy226 f) ≠ (nb078AlphaDummy230 f) := by
  unfold nb078AlphaDummy230
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0229 f) 0)

theorem nb078_alphaDummy_223_ne_227 : nb078AlphaDummy223 ≠ nb078AlphaDummy227 := by
  unfold nb078AlphaDummy227
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0226 0)

theorem nb078_alphaDummy_226_ne_228 (f : Var) :
    (nb078AlphaDummy226 f) ≠ (nb078AlphaDummy228 f) := by
  unfold nb078AlphaDummy228
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0227 f) 0)

theorem nb078_alphaDummy_222_ne_233 : nb078AlphaDummy222 ≠ nb078AlphaDummy233 := by
  unfold nb078AlphaDummy233
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0232 0)

theorem nb078_alphaDummy_225_ne_234 (f : Var) :
    (nb078AlphaDummy225 f) ≠ (nb078AlphaDummy234 f) := by
  unfold nb078AlphaDummy234
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0233 f) 0)

theorem nb078_alphaDummy_222_ne_231 : nb078AlphaDummy222 ≠ nb078AlphaDummy231 := by
  unfold nb078AlphaDummy231
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0230 0)

theorem nb078_alphaDummy_225_ne_232 (f : Var) :
    (nb078AlphaDummy225 f) ≠ (nb078AlphaDummy232 f) := by
  unfold nb078AlphaDummy232
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0231 f) 0)

theorem nb078_alphaDummy_223_ne_235 : nb078AlphaDummy223 ≠ nb078AlphaDummy235 := by
  unfold nb078AlphaDummy235
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0236 0)

theorem nb078_alphaDummy_226_ne_236 (f : Var) :
    (nb078AlphaDummy226 f) ≠ (nb078AlphaDummy236 f) := by
  unfold nb078AlphaDummy236
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0237 f) 0)

theorem nb078_alphaDummy_223_ne_231 : nb078AlphaDummy223 ≠ nb078AlphaDummy231 := by
  unfold nb078AlphaDummy231
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0234 0)

theorem nb078_alphaDummy_226_ne_232 (f : Var) :
    (nb078AlphaDummy226 f) ≠ (nb078AlphaDummy232 f) := by
  unfold nb078AlphaDummy232
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0235 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0021`. -/
@[expose]
noncomputable def nb078SplitAlpha0021 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb078AlphaDummy208), (nb078AlphaDummy210 f)),
        ((nb078AlphaDummy207), (nb078AlphaDummy209 f)),
        ((nb078AlphaDummy237), (nb078AlphaDummy238 f)),
        ((nb078AlphaDummy211), (nb078AlphaDummy212 f)),
        ((nb078AlphaDummy204), (nb078AlphaDummy206 f)),
        ((nb078AlphaDummy203), (nb078AlphaDummy205 f)),
        ((nb078AlphaDummy000), f), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy208))
          (Class.cv (nb078AlphaDummy203))) (Wff.neg
          (Wff.classEq (Class.cv (nb078AlphaDummy207))
            (synCun (synCphi (Class.cv (nb078AlphaDummy208))) (synCsn (synC0c))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy210 f))
          (Class.cv (nb078AlphaDummy205 f))) (Wff.neg
          (Wff.classEq (Class.cv (nb078AlphaDummy209 f))
            (synCun (synCphi (Class.cv (nb078AlphaDummy210 f))) (synCsn (synC0c)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_203_ne_208 (nb078_alphaDummy_205_ne_210 f) <|
      TAlphaVar.there nb078_alphaDummy_203_ne_207 (nb078_alphaDummy_205_ne_209 f) <|
      TAlphaVar.there nb078_alphaDummy_203_ne_237 (nb078_alphaDummy_205_ne_238 f) <|
      TAlphaVar.there nb078_alphaDummy_203_ne_211 (nb078_alphaDummy_205_ne_212 f) <| TAlphaVar.there
        (freshVar_injective (((synCcnv (Class.cv (nb078AlphaDummy000)))).fv ∪ ((synCvv)).fv) (by
            decide))
        (freshVar_injective (((synCcnv (Class.cv f))).fv ∪ ((synCvv)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy204))).fv ∪ ((Class.cv
            (nb078AlphaDummy203))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy206 f))).fv ∪ ((Class.cv (nb078AlphaDummy205
            f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_208_ne_215 (nb078_alphaDummy_210_ne_217 f) <|
          TAlphaVar.there nb078_alphaDummy_208_ne_216 (nb078_alphaDummy_210_ne_218 f) <|
          TAlphaVar.there nb078_alphaDummy_208_ne_241 (nb078_alphaDummy_210_ne_242 f) <|
          TAlphaVar.there nb078_alphaDummy_208_ne_239 (nb078_alphaDummy_210_ne_240 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb078AlphaDummy208))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb078AlphaDummy210 f))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
        (TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_215_ne_222 (nb078_alphaDummy_217_ne_225 f) <|
                  TAlphaVar.there nb078_alphaDummy_215_ne_221 (nb078_alphaDummy_217_ne_224 f) <|
                  TAlphaVar.there nb078_alphaDummy_215_ne_219 (nb078_alphaDummy_217_ne_220 f) <|
                  TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
                (TAlphaWff.classEq
                    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there nb078_alphaDummy_222_ne_229
                            (nb078_alphaDummy_225_ne_230 f) <| TAlphaVar.there
                            nb078_alphaDummy_222_ne_227 (nb078_alphaDummy_225_ne_228 f) <|
                          TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb078AlphaDummy215))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb078AlphaDummy217 f))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_223_ne_229 (nb078_alphaDummy_226_ne_230 f) <|
                      TAlphaVar.there nb078_alphaDummy_223_ne_227 (nb078_alphaDummy_226_ne_228 f) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy215))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy217 f))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy215))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy217 f))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_222_ne_233 (nb078_alphaDummy_225_ne_234 f) <|
                  TAlphaVar.there nb078_alphaDummy_222_ne_231 (nb078_alphaDummy_225_ne_232 f) <|
                  TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy215))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy217 f))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_223_ne_235 (nb078_alphaDummy_226_ne_236 f) <|
              TAlphaVar.there nb078_alphaDummy_223_ne_231 (nb078_alphaDummy_226_ne_232 f) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem
            (TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_215_ne_219 (nb078_alphaDummy_217_ne_220 f) <|
              TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_215_ne_219 (nb078_alphaDummy_217_ne_220 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_215_ne_219 (nb078_alphaDummy_217_ne_220 f) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C078C001Part053`. -/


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

theorem nb078_alphaDummy_204_ne_208 : nb078AlphaDummy204 ≠ nb078AlphaDummy208 := by
  unfold nb078AlphaDummy208
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0210 1)

theorem nb078_alphaDummy_206_ne_210 (f : Var) :
    (nb078AlphaDummy206 f) ≠ (nb078AlphaDummy210 f) := by
  unfold nb078AlphaDummy210
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0212 f) 1)

theorem nb078_alphaDummy_204_ne_207 : nb078AlphaDummy204 ≠ nb078AlphaDummy207 := by
  unfold nb078AlphaDummy207
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0210 0)

theorem nb078_alphaDummy_206_ne_209 (f : Var) :
    (nb078AlphaDummy206 f) ≠ (nb078AlphaDummy209 f) := by
  unfold nb078AlphaDummy209
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0212 f) 0)

theorem nb078_alphaDummy_204_ne_213 : nb078AlphaDummy204 ≠ nb078AlphaDummy213 := by
  unfold nb078AlphaDummy213
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0214 0)

theorem nb078_alphaDummy_206_ne_214 (f : Var) :
    (nb078AlphaDummy206 f) ≠ (nb078AlphaDummy214 f) := by
  unfold nb078AlphaDummy214
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0215 f) 0)

theorem nb078_alphaDummy_204_ne_211 : nb078AlphaDummy204 ≠ nb078AlphaDummy211 := by
  unfold nb078AlphaDummy211
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0211 0)

theorem nb078_alphaDummy_206_ne_212 (f : Var) :
    (nb078AlphaDummy206 f) ≠ (nb078AlphaDummy212 f) := by
  unfold nb078AlphaDummy212
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0213 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0022`. -/
@[expose]
noncomputable def nb078SplitAlpha0022 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb078AlphaDummy211), (nb078AlphaDummy212 f)),
        ((nb078AlphaDummy204), (nb078AlphaDummy206 f)),
        ((nb078AlphaDummy203), (nb078AlphaDummy205 f)),
        ((nb078AlphaDummy000), f), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy211)) (synCcompl
            (Class.cab (nb078AlphaDummy207)
              (synWrex (nb078AlphaDummy208) (Class.cv (nb078AlphaDummy204))
                (Wff.classEq (Class.cv (nb078AlphaDummy207))
                  (synCphi (Class.cv (nb078AlphaDummy208)))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy211)) (synCcompl
              (Class.cab (nb078AlphaDummy207)
                (synWrex (nb078AlphaDummy208) (Class.cv (nb078AlphaDummy203))
                  (Wff.classEq (Class.cv (nb078AlphaDummy207))
                    (synCun (synCphi (Class.cv (nb078AlphaDummy208)))
                      (synCsn (synC0c))))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy212 f)) (synCcompl
            (Class.cab (nb078AlphaDummy209 f)
              (synWrex (nb078AlphaDummy210 f) (Class.cv (nb078AlphaDummy206 f))
                (Wff.classEq (Class.cv (nb078AlphaDummy209 f))
                  (synCphi (Class.cv (nb078AlphaDummy210 f)))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy212 f)) (synCcompl
              (Class.cab (nb078AlphaDummy209 f)
                (synWrex (nb078AlphaDummy210 f) (Class.cv (nb078AlphaDummy205 f))
                  (Wff.classEq (Class.cv (nb078AlphaDummy209 f))
                    (synCun (synCphi (Class.cv (nb078AlphaDummy210 f)))
                      (synCsn (synC0c)))))))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_204_ne_208 (nb078_alphaDummy_206_ne_210 f) <|
          TAlphaVar.there nb078_alphaDummy_204_ne_207 (nb078_alphaDummy_206_ne_209 f) <|
          TAlphaVar.there nb078_alphaDummy_204_ne_213 (nb078_alphaDummy_206_ne_214 f) <|
          TAlphaVar.there nb078_alphaDummy_204_ne_211 (nb078_alphaDummy_206_ne_212 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb078AlphaDummy204))).fv ∪ ((Class.cv
                (nb078AlphaDummy203))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb078AlphaDummy206 f))).fv ∪ ((Class.cv
                (nb078AlphaDummy205 f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_208_ne_215 (nb078_alphaDummy_210_ne_217 f) <|
          TAlphaVar.there nb078_alphaDummy_208_ne_216 (nb078_alphaDummy_210_ne_218 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb078AlphaDummy208))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb078AlphaDummy210 f))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
        (TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_215_ne_222 (nb078_alphaDummy_217_ne_225 f) <|
                  TAlphaVar.there nb078_alphaDummy_215_ne_221 (nb078_alphaDummy_217_ne_224 f) <|
                  TAlphaVar.there nb078_alphaDummy_215_ne_219 (nb078_alphaDummy_217_ne_220 f) <|
                  TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
                (TAlphaWff.classEq
                    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there nb078_alphaDummy_222_ne_229
                            (nb078_alphaDummy_225_ne_230 f) <| TAlphaVar.there
                            nb078_alphaDummy_222_ne_227 (nb078_alphaDummy_225_ne_228 f) <|
                          TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb078AlphaDummy215))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb078AlphaDummy217 f))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_223_ne_229 (nb078_alphaDummy_226_ne_230 f) <|
                      TAlphaVar.there nb078_alphaDummy_223_ne_227 (nb078_alphaDummy_226_ne_228 f) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy215))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy217 f))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy215))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy217 f))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_222_ne_233 (nb078_alphaDummy_225_ne_234 f) <|
                  TAlphaVar.there nb078_alphaDummy_222_ne_231 (nb078_alphaDummy_225_ne_232 f) <|
                  TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy215))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy217 f))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_223_ne_235 (nb078_alphaDummy_226_ne_236 f) <|
              TAlphaVar.there nb078_alphaDummy_223_ne_231 (nb078_alphaDummy_226_ne_232 f) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem
            (TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_215_ne_219 (nb078_alphaDummy_217_ne_220 f) <|
              TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_215_ne_219 (nb078_alphaDummy_217_ne_220 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_215_ne_219 (nb078_alphaDummy_217_ne_220 f) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.neg <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conjSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab (TAlphaWff.ex (TAlphaWff.neg (nb078SplitAlpha0021 x y f)))


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
