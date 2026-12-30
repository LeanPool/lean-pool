/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C090C001Block033

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C090C001Part098`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb090_split_alpha_0076`. -/
@[expose]
noncomputable def nb090SplitAlpha0076 (v : Var) (u : Var) (A : Class) (h : Var) :
    TAlphaWff
      [((nb090AlphaDummy205 A), (nb090AlphaDummy206 h)),
        ((nb090AlphaDummy203 A), (nb090AlphaDummy204 h)),
        ((nb090AlphaDummy172 A), (nb090AlphaDummy174 h)),
        ((nb090AlphaDummy171 A), (nb090AlphaDummy173 h)),
        ((nb090AlphaDummy201 A), (nb090AlphaDummy202 h)),
        ((nb090AlphaDummy175 A), (nb090AlphaDummy176 h)),
        ((nb090AlphaDummy130 A), (nb090AlphaDummy132 h)),
        ((nb090AlphaDummy129 A), (nb090AlphaDummy131 h)),
        ((nb090AlphaDummy133 A), (nb090AlphaDummy134 h)),
        ((nb090AlphaDummy425 A), (nb090AlphaDummy428 h)),
        ((nb090AlphaDummy424 A), (nb090AlphaDummy427 h)),
        ((nb090AlphaDummy423 A), (nb090AlphaDummy426 h)),
        ((nb090AlphaDummy429 A), (nb090AlphaDummy430 h)),
        ((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v),
        ((nb090AlphaDummy001 A), u),
        ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy205 A))
          (synCphi (Class.cv (nb090AlphaDummy172 A)))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy205 A))
            (synCphi (Class.cv (nb090AlphaDummy172 A))))))
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy206 h))
          (synCphi (Class.cv (nb090AlphaDummy174 h)))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy206 h))
            (synCphi (Class.cv (nb090AlphaDummy174 h)))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_172_ne_179 A) (nb090_alphaDummy_174_ne_181 h) <|
      TAlphaVar.there (nb090_alphaDummy_172_ne_180 A) (nb090_alphaDummy_174_ne_182 h) <|
      TAlphaVar.there (nb090_alphaDummy_172_ne_205 A) (nb090_alphaDummy_174_ne_206 h) <|
      TAlphaVar.there (nb090_alphaDummy_172_ne_203 A) (nb090_alphaDummy_174_ne_204 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb090AlphaDummy172 A))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb090AlphaDummy174 h))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_179_ne_186 A) (nb090_alphaDummy_181_ne_189 h) <|
              TAlphaVar.there (nb090_alphaDummy_179_ne_185 A) (nb090_alphaDummy_181_ne_188 h) <|
              TAlphaVar.there (nb090_alphaDummy_179_ne_183 A) (nb090_alphaDummy_181_ne_184 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb090_alphaDummy_186_ne_193 A)
                        (nb090_alphaDummy_189_ne_194 h) <| TAlphaVar.there
                        (nb090_alphaDummy_186_ne_191 A) (nb090_alphaDummy_189_ne_192 h) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb090AlphaDummy179 A))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb090AlphaDummy181 h))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb090_alphaDummy_187_ne_193 A) (nb090_alphaDummy_190_ne_194 h) <|
                  TAlphaVar.there (nb090_alphaDummy_187_ne_191 A) (nb090_alphaDummy_190_ne_192 h) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy179 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy181 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy179 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy181 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_186_ne_197 A) (nb090_alphaDummy_189_ne_198 h) <|
              TAlphaVar.there (nb090_alphaDummy_186_ne_195 A) (nb090_alphaDummy_189_ne_196 h) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy179 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy181 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_187_ne_199 A) (nb090_alphaDummy_190_ne_200 h) <|
          TAlphaVar.there (nb090_alphaDummy_187_ne_195 A) (nb090_alphaDummy_190_ne_196 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_179_ne_183 A) (nb090_alphaDummy_181_ne_184 h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_179_ne_183 A) (nb090_alphaDummy_181_ne_184 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_179_ne_183 A) (nb090_alphaDummy_181_ne_184 h) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C090C001Part099`. -/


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

theorem nb090_alphaDummy_000_ne_244 (A : Class) :
    (nb090AlphaDummy000 A) ≠ (nb090AlphaDummy244 A) := by
  unfold nb090AlphaDummy244
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0290 A) 1)

theorem nb090_alphaDummy_h_ne_246 (h : Var) : h ≠ (nb090AlphaDummy246 h) := by
  unfold nb090AlphaDummy246
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0291 h) 1)

theorem nb090_alphaDummy_000_ne_243 (A : Class) :
    (nb090AlphaDummy000 A) ≠ (nb090AlphaDummy243 A) := by
  unfold nb090AlphaDummy243
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0290 A) 0)

theorem nb090_alphaDummy_h_ne_245 (h : Var) : h ≠ (nb090AlphaDummy245 h) := by
  unfold nb090AlphaDummy245
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0291 h) 0)

theorem nb090_alphaDummy_283_ne_292 (A : Class) :
    (nb090AlphaDummy283 A) ≠ (nb090AlphaDummy292 A) := by
  unfold nb090AlphaDummy292
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0326 A) 1)

theorem nb090_alphaDummy_284_ne_294 (u : Var) :
    (nb090AlphaDummy284 u) ≠ (nb090AlphaDummy294 u) := by
  unfold nb090AlphaDummy294
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0328 u) 1)

theorem nb090_alphaDummy_283_ne_291 (A : Class) :
    (nb090AlphaDummy283 A) ≠ (nb090AlphaDummy291 A) := by
  unfold nb090AlphaDummy291
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0326 A) 0)

theorem nb090_alphaDummy_284_ne_293 (u : Var) :
    (nb090AlphaDummy284 u) ≠ (nb090AlphaDummy293 u) := by
  unfold nb090AlphaDummy293
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0328 u) 0)

theorem nb090_alphaDummy_283_ne_321 (A : Class) :
    (nb090AlphaDummy283 A) ≠ (nb090AlphaDummy321 A) := by
  unfold nb090AlphaDummy321
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0330 A) 0)

theorem nb090_alphaDummy_284_ne_322 (u : Var) :
    (nb090AlphaDummy284 u) ≠ (nb090AlphaDummy322 u) := by
  unfold nb090AlphaDummy322
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0331 u) 0)

theorem nb090_alphaDummy_283_ne_295 (A : Class) :
    (nb090AlphaDummy283 A) ≠ (nb090AlphaDummy295 A) := by
  unfold nb090AlphaDummy295
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0327 A) 0)

theorem nb090_alphaDummy_284_ne_296 (u : Var) :
    (nb090AlphaDummy284 u) ≠ (nb090AlphaDummy296 u) := by
  unfold nb090AlphaDummy296
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0329 u) 0)

theorem nb090_alphaDummy_285_ne_327 (A : Class) :
    (nb090AlphaDummy285 A) ≠ (nb090AlphaDummy327 A) := by
  unfold nb090AlphaDummy327
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0336 A) 0)

theorem nb090_alphaDummy_286_ne_328 (u : Var) :
    (nb090AlphaDummy286 u) ≠ (nb090AlphaDummy328 u) := by
  unfold nb090AlphaDummy328
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0337 u) 0)

/-- Left side of the implication certified by `nb090SplitAlpha0077`. -/
@[expose]
noncomputable def nb090SplitAlpha0077Left (v u : Var) (A : Class) (h : Var) (dv_h_u : h ≠ u)
    (dv_h_v : h ≠ v) (dv_u_v : u ≠ v) :
    TAlphaWff [((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v), ((nb090AlphaDummy001 A),
      u), ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      (synWf (Class.cv (nb090AlphaDummy000 A)) (synCfv (synC2nd) (Class.cv (nb090AlphaDummy001 A)))
      (synCfv (synC2nd) (Class.cv (nb090AlphaDummy002 A)))) (synWf (Class.cv h) (synCfv (synC2nd)
      (Class.cv u)) (synCfv (synC2nd) (Class.cv v))) :=
  TAlphaWff.conj
    (TAlphaWff.conj (nb090SplitAlpha0022 v u A h) <| TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synCvv) (by simp only [fv_syn_cvv])) <| TAlphaWff.classMem
            (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj (nb090SplitAlpha0023 v u A h) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex (TAlphaWff.neg (nb090SplitAlpha0024 v u A h))) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there (Ne.symm (nb090_alphaDummy_130_ne_133 A))
                    (Ne.symm (nb090_alphaDummy_132_ne_134 h)) <| TAlphaVar.there
                    (Ne.symm (nb090_alphaDummy_129_ne_133 A))
                    (Ne.symm (nb090_alphaDummy_131_ne_134 h)) <| TAlphaVar.here _ _ _) <|
              TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0025 v u A h))) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb090_alphaDummy_130_ne_136 A) (nb090_alphaDummy_132_ne_138 h) <|
                  TAlphaVar.there (nb090_alphaDummy_130_ne_135 A) (nb090_alphaDummy_132_ne_137 h) <|
                  TAlphaVar.there (nb090_alphaDummy_130_ne_165 A) (nb090_alphaDummy_132_ne_166 h) <|
                  TAlphaVar.there (nb090_alphaDummy_130_ne_139 A) (nb090_alphaDummy_132_ne_140 h) <|
                  TAlphaVar.here _ _ _) <| TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective _ (by decide))
                    (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj (nb090SplitAlpha0026 v u A h) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
                (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaWff.classMem
            (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0027 v u A h))) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb090_alphaDummy_129_ne_172 A) (nb090_alphaDummy_131_ne_174 h) <|
                  TAlphaVar.there (nb090_alphaDummy_129_ne_171 A) (nb090_alphaDummy_131_ne_173 h) <|
                  TAlphaVar.there (nb090_alphaDummy_129_ne_201 A) (nb090_alphaDummy_131_ne_202 h) <|
                  TAlphaVar.there (nb090_alphaDummy_129_ne_175 A) (nb090_alphaDummy_131_ne_176 h) <|
                  TAlphaVar.there (freshVar_injective _ (by decide))
                    (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective _ (by decide))
                    (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj (nb090SplitAlpha0028 v u A h) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
                (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_000_ne_130 A) (nb090_alphaDummy_h_ne_132 h) <|
          TAlphaVar.there (nb090_alphaDummy_000_ne_129 A) (nb090_alphaDummy_h_ne_131 h) <|
          TAlphaVar.there (nb090_alphaDummy_000_ne_133 A) (nb090_alphaDummy_h_ne_134 h) <|
          TAlphaVar.there (nb090_alphaDummy_000_ne_244 A) (nb090_alphaDummy_h_ne_246 h) <|
          TAlphaVar.there (nb090_alphaDummy_000_ne_243 A) (nb090_alphaDummy_h_ne_245 h) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.objMem
            (TAlphaVar.there (freshVar_injective _ (by decide))
                (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.cab <| TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.classMem
            (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0029 v u A h dv_h_u dv_u_v))) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb090_alphaDummy_283_ne_292 A) (nb090_alphaDummy_284_ne_294 u) <|
                  TAlphaVar.there (nb090_alphaDummy_283_ne_291 A) (nb090_alphaDummy_284_ne_293 u) <|
                  TAlphaVar.there (nb090_alphaDummy_283_ne_321 A) (nb090_alphaDummy_284_ne_322 u) <|
                  TAlphaVar.there (nb090_alphaDummy_283_ne_295 A) (nb090_alphaDummy_284_ne_296 u) <|
                  TAlphaVar.here _ _ _) <| TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective _ (by decide))
                    (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaClass.cab (TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0030 v u A h)))) <|
          TAlphaClass.reflOfReflOn _ (synC2nd) (nb090WppRefl0108 v u A h)) <| TAlphaClass.cab <|
      TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_285_ne_327 A) (nb090_alphaDummy_286_ne_328 u) <|
      TAlphaVar.here _ _ _)
    (nb090SplitAlpha0037 v u A h dv_h_v)

/-- Right side of the implication certified by `nb090SplitAlpha0077`. -/
@[expose]
noncomputable def nb090SplitAlpha0077Right (v u : Var) (A : Class) (h : Var) :
    TAlphaWff [((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v), ((nb090AlphaDummy001 A),
      u), ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      (Wff.neg (synWfun (synCcnv (Class.cv (nb090AlphaDummy000 A)))))
      (Wff.neg (synWfun (synCcnv (Class.cv h)))) :=
  TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex (TAlphaWff.ex (TAlphaWff.neg (nb090SplitAlpha0057 v u A h)))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfReflOn _ (synCid) (nb090WppRefl0196 v u A h)) <| TAlphaClass.cab <|
  TAlphaWff.ex <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there (Ne.symm (nb090_alphaDummy_424_ne_429 A))
            (Ne.symm (nb090_alphaDummy_427_ne_430 h)) <| TAlphaVar.there
            (Ne.symm (nb090_alphaDummy_423_ne_429 A)) (Ne.symm (nb090_alphaDummy_426_ne_430 h)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0058 v u A h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_424_ne_432 A) (nb090_alphaDummy_427_ne_434 h) <|
          TAlphaVar.there (nb090_alphaDummy_424_ne_431 A) (nb090_alphaDummy_427_ne_433 h) <|
          TAlphaVar.there (nb090_alphaDummy_424_ne_461 A) (nb090_alphaDummy_427_ne_462 h) <|
          TAlphaVar.there (nb090_alphaDummy_424_ne_435 A) (nb090_alphaDummy_427_ne_436 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <|
          TAlphaVar.there (freshVar_injective _ (by decide)) (freshVar_injective _ (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab (nb090SplitAlpha0059 v u A h)) <| TAlphaWff.ex <|
  TAlphaWff.conj (nb090SplitAlpha0070 v u A h) <| TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0071 v u A h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_424_ne_582 A) (nb090_alphaDummy_427_ne_584 h) <|
          TAlphaVar.there (nb090_alphaDummy_424_ne_581 A) (nb090_alphaDummy_427_ne_583 h) <|
          TAlphaVar.there (nb090_alphaDummy_424_ne_611 A) (nb090_alphaDummy_427_ne_612 h) <|
          TAlphaVar.there (nb090_alphaDummy_424_ne_585 A) (nb090_alphaDummy_427_ne_586 h) <|
          TAlphaVar.there (freshVar_injective _ (by decide)) (freshVar_injective _ (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <|
          TAlphaVar.there (freshVar_injective _ (by decide)) (freshVar_injective _ (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
      TAlphaWff.neg (nb090SplitAlpha0072 v u A h)) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there (Ne.symm (nb090_alphaDummy_130_ne_133 A))
            (Ne.symm (nb090_alphaDummy_132_ne_134 h)) <| TAlphaVar.there
            (Ne.symm (nb090_alphaDummy_129_ne_133 A)) (Ne.symm (nb090_alphaDummy_131_ne_134 h)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0073 v u A h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_130_ne_136 A) (nb090_alphaDummy_132_ne_138 h) <|
          TAlphaVar.there (nb090_alphaDummy_130_ne_135 A) (nb090_alphaDummy_132_ne_137 h) <|
          TAlphaVar.there (nb090_alphaDummy_130_ne_165 A) (nb090_alphaDummy_132_ne_166 h) <|
          TAlphaVar.there (nb090_alphaDummy_130_ne_139 A) (nb090_alphaDummy_132_ne_140 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <|
          TAlphaVar.there (freshVar_injective _ (by decide)) (freshVar_injective _ (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0074 v u A h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0075 v u A h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_129_ne_172 A) (nb090_alphaDummy_131_ne_174 h) <|
          TAlphaVar.there (nb090_alphaDummy_129_ne_171 A) (nb090_alphaDummy_131_ne_173 h) <|
          TAlphaVar.there (nb090_alphaDummy_129_ne_201 A) (nb090_alphaDummy_131_ne_202 h) <|
          TAlphaVar.there (nb090_alphaDummy_129_ne_175 A) (nb090_alphaDummy_131_ne_176 h) <|
          TAlphaVar.there (freshVar_injective _ (by decide)) (freshVar_injective _ (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <|
          TAlphaVar.there (freshVar_injective _ (by decide)) (freshVar_injective _ (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0076 v u A h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaClass.cv <|
  TAlphaVar.there (nb090_alphaDummy_000_ne_130 A) (nb090_alphaDummy_h_ne_132 h) <|
  TAlphaVar.there (nb090_alphaDummy_000_ne_129 A) (nb090_alphaDummy_h_ne_131 h) <|
  TAlphaVar.there (nb090_alphaDummy_000_ne_133 A) (nb090_alphaDummy_h_ne_134 h) <|
  TAlphaVar.there (nb090_alphaDummy_000_ne_425 A) (nb090_alphaDummy_h_ne_428 h) <|
  TAlphaVar.there (nb090_alphaDummy_000_ne_424 A) (nb090_alphaDummy_h_ne_427 h) <|
  TAlphaVar.there (nb090_alphaDummy_000_ne_423 A) (nb090_alphaDummy_h_ne_426 h) <|
  TAlphaVar.there (nb090_alphaDummy_000_ne_429 A) (nb090_alphaDummy_h_ne_430 h) <|
  TAlphaVar.here _ _ _

/-- Checked nominal proof certificate identified upstream as `nb090_split_alpha_0077`. -/
@[expose]
noncomputable def nb090SplitAlpha0077 (v : Var) (u : Var) (A : Class) (h : Var)
    (dv_h_u : h ≠ u) (dv_h_v : h ≠ v) (dv_u_v : u ≠ v) :
    TAlphaWff
      [((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v),
        ((nb090AlphaDummy001 A), u),
        ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      (Wff.imp (synWf (Class.cv (nb090AlphaDummy000 A))
          (synCfv (synC2nd) (Class.cv (nb090AlphaDummy001 A)))
          (synCfv (synC2nd) (Class.cv (nb090AlphaDummy002 A))))
        (Wff.neg (synWfun (synCcnv (Class.cv (nb090AlphaDummy000 A))))))
      (Wff.imp (synWf (Class.cv h) (synCfv (synC2nd) (Class.cv u))
          (synCfv (synC2nd) (Class.cv v))) (Wff.neg (synWfun (synCcnv (Class.cv h))))) :=
  TAlphaWff.imp
    (nb090SplitAlpha0077Left v u A h dv_h_u dv_h_v dv_u_v)
    (nb090SplitAlpha0077Right v u A h)


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
