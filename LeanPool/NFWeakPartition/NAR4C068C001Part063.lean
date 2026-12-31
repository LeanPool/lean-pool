/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C068C001Block015

/-! NF weak partition development: NAR4C068C001Part063. -/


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

/-- Checked nominal proof certificate identified upstream as `nominal_df_en`. -/
@[expose]
noncomputable def nominalDfEn (x : Var) (y : Var) (f : Var) (dv_f_x : f ≠ x)
    (dv_f_y : f ≠ y) (dv_x_y : x ≠ y) :
    Nominal.NPrf
      (.classEq (synCen) (synCopab x y (synWex f (synWf1o (.cv f) (.cv x) (.cv y))))) :=
  by
  exact Nominal.alphaClassEq <| TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.ex <|
    TAlphaWff.conj (nb068SplitAlpha0004 x y f dv_x_y) <| TAlphaWff.ex <|
    TAlphaWff.conj (TAlphaWff.neg (nb068SplitAlpha0192 x y f dv_f_x dv_f_y dv_x_y)) <|
    TAlphaWff.conj (TAlphaWff.neg (nb068SplitAlpha0077 x y f dv_f_x dv_x_y)) <| TAlphaWff.classEq
      (TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
          (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
            TAlphaClass.reflOfClosed _ (synCvv) (by simp only [fv_syn_cvv])) <| TAlphaWff.classMem
          (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
              (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                TAlphaWff.neg <| TAlphaWff.conjSelf <|
                TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                TAlphaWff.ex <|
                TAlphaWff.conj
                  (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                    TAlphaVar.there nb068_alphaDummy_284_ne_288 (nb068_alphaDummy_286_ne_290 f) <|
                    TAlphaVar.there nb068_alphaDummy_284_ne_287 (nb068_alphaDummy_286_ne_289 f) <|
                    TAlphaVar.there nb068_alphaDummy_284_ne_293 (nb068_alphaDummy_286_ne_294 f) <|
                    TAlphaVar.there nb068_alphaDummy_284_ne_291 (nb068_alphaDummy_286_ne_292 f) <|
                    TAlphaVar.here _ _ _)
                  (nb068SplitAlpha0085 x y f)) <|
            TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
            TAlphaWff.neg (TAlphaWff.neg (nb068SplitAlpha0088 x y f))) <| TAlphaClass.cv <|
        TAlphaVar.there nb068_alphaDummy_000_ne_284 (nb068_alphaDummy_f_ne_286 f) <|
        TAlphaVar.there nb068_alphaDummy_000_ne_283 (nb068_alphaDummy_f_ne_285 f) <|
        TAlphaVar.here _ _ _) <| TAlphaClass.cv <|
    TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide)) (Ne.symm dv_f_y) <|
    TAlphaVar.here _ _ _

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
