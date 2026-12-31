/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NAR4H5C095M3Part045

/-! NF weak partition development: NAR4H5C095M3Part046. -/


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

/-- Checked nominal proof certificate identified upstream as `nb095_split_alpha_0102`. -/
@[expose]
noncomputable def nb095SplitAlpha0102 (x : Var) (u : Var) (D : Class) (R : Class)
    (S_cls : Class) (f : Var) (E : Class) (dv_D_f : f ∉ D.fv) (dv_D_u : u ∉ D.fv)
    (dv_D_x : x ∉ D.fv) (dv_E_f : f ∉ E.fv) (dv_E_u : u ∉ E.fv) (dv_E_x : x ∉ E.fv)
    (dv_R_f : f ∉ R.fv) (dv_R_u : u ∉ R.fv) (dv_R_x : x ∉ R.fv) (dv_S_f : f ∉ S_cls.fv)
    (dv_S_u : u ∉ S_cls.fv) (dv_S_x : x ∉ S_cls.fv) (dv_f_u : f ≠ u) (dv_f_x : f ≠ x)
    (dv_u_x : u ≠ x) :
    TAlphaWff
      [((nb095AlphaDummy004 D R S_cls E), (nb095AlphaDummy006 x u D R S_cls f E)),
        ((nb095AlphaDummy003 D R S_cls E), (nb095AlphaDummy005 x u D R S_cls f E)),
        ((nb095AlphaDummy001 D R S_cls E), u),
        ((nb095AlphaDummy002 D R S_cls E), x),
        ((nb095AlphaDummy000 D R S_cls E), f)]
      (Wff.imp (synWbr (synCfv (Class.cv (nb095AlphaDummy000 D R S_cls E))
            (Class.cv (nb095AlphaDummy003 D R S_cls E))) (synCin S_cls (synCxp (synCin E
                (synCima (synCcnv (synCdif S_cls (synCid)))
                  (synCsn (Class.cv (nb095AlphaDummy001 D R S_cls E))))) (synCin E
                (synCima (synCcnv (synCdif S_cls (synCid)))
                  (synCsn (Class.cv (nb095AlphaDummy001 D R S_cls E)))))))
          (synCfv (Class.cv (nb095AlphaDummy000 D R S_cls E))
            (Class.cv (nb095AlphaDummy004 D R S_cls E))))
        (synWbr (Class.cv (nb095AlphaDummy003 D R S_cls E)) (synCin R (synCxp (synCin D
                (synCima (synCcnv (synCdif R (synCid)))
                  (synCsn (Class.cv (nb095AlphaDummy002 D R S_cls E))))) (synCin D
                (synCima (synCcnv (synCdif R (synCid)))
                  (synCsn (Class.cv (nb095AlphaDummy002 D R S_cls E)))))))
          (Class.cv (nb095AlphaDummy004 D R S_cls E))))
      (Wff.imp (synWbr
          (synCfv (Class.cv f) (Class.cv (nb095AlphaDummy005 x u D R S_cls f E)))
          (synCin S_cls (synCxp (synCin E
                (synCima (synCcnv (synCdif S_cls (synCid))) (synCsn (Class.cv u))))
              (synCin E
                (synCima (synCcnv (synCdif S_cls (synCid))) (synCsn (Class.cv u))))))
          (synCfv (Class.cv f) (Class.cv (nb095AlphaDummy006 x u D R S_cls f E))))
        (synWbr (Class.cv (nb095AlphaDummy005 x u D R S_cls f E)) (synCin R (synCxp
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (Class.cv x))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (Class.cv x))))))
          (Class.cv (nb095AlphaDummy006 x u D R S_cls f E)))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <|
              TAlphaWff.neg (nb095SplitAlpha0092 x u D R S_cls f E dv_f_u dv_f_x)) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex (TAlphaWff.neg (nb095SplitAlpha0095 x u D R S_cls f E dv_f_u dv_f_x))) <|
      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.reflOfReflOn
            ([((nb095AlphaDummy791 D R S_cls E), (nb095AlphaDummy792 u S_cls E)),
                ((nb095AlphaDummy789 D R S_cls E), (nb095AlphaDummy790 u S_cls E)),
                ((nb095AlphaDummy004 D R S_cls E), (nb095AlphaDummy006 x u D R S_cls f E)),
                ((nb095AlphaDummy003 D R S_cls E), (nb095AlphaDummy005 x u D R S_cls f E)),
                ((nb095AlphaDummy001 D R S_cls E), u), ((nb095AlphaDummy002 D R S_cls E), x),
                ((nb095AlphaDummy000 D R S_cls E), f)])
            S_cls (nb095FocusedRefl0009 x u D R S_cls f E dv_S_f dv_S_u dv_S_x)) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there (Ne.symm (nb095_alphaDummy_794_ne_797 D R S_cls E))
                (Ne.symm (nb095_alphaDummy_796_ne_798 u S_cls E)) <| TAlphaVar.there
                (Ne.symm (nb095_alphaDummy_793_ne_797 D R S_cls E))
                (Ne.symm (nb095_alphaDummy_795_ne_798 u S_cls E)) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0096 x u D R S_cls f E))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb095_alphaDummy_794_ne_800 D R S_cls E)
                (nb095_alphaDummy_796_ne_802 u S_cls E) <| TAlphaVar.there
                (nb095_alphaDummy_794_ne_799 D R S_cls E) (nb095_alphaDummy_796_ne_801 u S_cls E) <|
              TAlphaVar.there (nb095_alphaDummy_794_ne_829 D R S_cls E)
                (nb095_alphaDummy_796_ne_830 u S_cls E) <| TAlphaVar.there
                (nb095_alphaDummy_794_ne_803 D R S_cls E) (nb095_alphaDummy_796_ne_804 u S_cls E) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb095AlphaDummy793 D R S_cls E))).fv ∪ ((Class.cv
                    (nb095AlphaDummy794 D R S_cls E))).fv) (by decide))
                (freshVar_injective (((Class.cv (nb095AlphaDummy795 u S_cls E))).fv ∪ ((Class.cv
                    (nb095AlphaDummy796 u S_cls E))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0097 x u D R S_cls f E))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
            (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <|
      TAlphaWff.neg
        (nb095SplitAlpha0100 x u D R S_cls f E dv_E_f dv_E_u dv_E_x dv_S_f dv_S_u dv_S_x)) <|
  TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0083 x u D R S_cls f E))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex (TAlphaWff.neg (nb095SplitAlpha0084 x u D R S_cls f E))) <| TAlphaClass.cab <|
  TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfReflOn
        ([((nb095AlphaDummy617 D R S_cls E), (nb095AlphaDummy618 x D R)), ((nb095AlphaDummy615 D R
            S_cls E), (nb095AlphaDummy616 x D R)), ((nb095AlphaDummy004 D R S_cls E),
            (nb095AlphaDummy006 x u D R S_cls f E)), ((nb095AlphaDummy003 D R S_cls E),
            (nb095AlphaDummy005 x u D R S_cls f E)), ((nb095AlphaDummy001 D R S_cls E), u),
            ((nb095AlphaDummy002 D R S_cls E), x), ((nb095AlphaDummy000 D R S_cls E), f)])
        R (nb095FocusedRefl0007 x u D R S_cls f E dv_R_f dv_R_u dv_R_x)) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there (Ne.symm (nb095_alphaDummy_620_ne_623 D R S_cls E))
            (Ne.symm (nb095_alphaDummy_622_ne_624 x D R)) <| TAlphaVar.there
            (Ne.symm (nb095_alphaDummy_619_ne_623 D R S_cls E))
            (Ne.symm (nb095_alphaDummy_621_ne_624 x D R)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0085 x u D R S_cls f E))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb095_alphaDummy_620_ne_626 D R S_cls E)
            (nb095_alphaDummy_622_ne_628 x D R) <| TAlphaVar.there
            (nb095_alphaDummy_620_ne_625 D R S_cls E) (nb095_alphaDummy_622_ne_627 x D R) <|
          TAlphaVar.there (nb095_alphaDummy_620_ne_655 D R S_cls E)
            (nb095_alphaDummy_622_ne_656 x D R) <| TAlphaVar.there
            (nb095_alphaDummy_620_ne_629 D R S_cls E) (nb095_alphaDummy_622_ne_630 x D R) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb095AlphaDummy619 D R S_cls E))).fv ∪ ((Class.cv
                (nb095AlphaDummy620 D R S_cls E))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb095AlphaDummy621 x D R))).fv ∪ ((Class.cv
                (nb095AlphaDummy622 x D R))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0086 x u D R S_cls f E))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <|
  TAlphaWff.neg
    (nb095SplitAlpha0089 x u D R S_cls f E dv_D_f dv_D_u dv_D_x dv_R_f dv_R_u dv_R_x dv_u_x)

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired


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

/-- Checked nominal proof certificate identified upstream as `nb095_split_alpha_0103`. -/
@[expose]
noncomputable def nb095SplitAlpha0103 (x : Var) (u : Var) (D : Class) (R : Class)
    (S_cls : Class) (f : Var) (E : Class) (dv_D_f : f ∉ D.fv) (dv_D_u : u ∉ D.fv)
    (dv_D_x : x ∉ D.fv) (dv_E_f : f ∉ E.fv) (dv_E_u : u ∉ E.fv) (dv_E_x : x ∉ E.fv)
    (dv_R_f : f ∉ R.fv) (dv_R_u : u ∉ R.fv) (dv_R_x : x ∉ R.fv) (dv_S_f : f ∉ S_cls.fv)
    (dv_S_u : u ∉ S_cls.fv) (dv_S_x : x ∉ S_cls.fv) (dv_f_u : f ≠ u) (dv_f_x : f ≠ x)
    (dv_u_x : u ≠ x) :
    TAlphaWff
      [((nb095AlphaDummy003 D R S_cls E), (nb095AlphaDummy005 x u D R S_cls f E)),
        ((nb095AlphaDummy001 D R S_cls E), u),
        ((nb095AlphaDummy002 D R S_cls E), x),
        ((nb095AlphaDummy000 D R S_cls E), f)]
      (Wff.imp (Wff.classMem (Class.cv (nb095AlphaDummy003 D R S_cls E)) (synCin D
            (synCima (synCcnv (synCdif R (synCid)))
              (synCsn (Class.cv (nb095AlphaDummy002 D R S_cls E))))))
        (synWral (nb095AlphaDummy004 D R S_cls E) (synCin D
            (synCima (synCcnv (synCdif R (synCid)))
              (synCsn (Class.cv (nb095AlphaDummy002 D R S_cls E))))) (synWb
            (synWbr (Class.cv (nb095AlphaDummy003 D R S_cls E)) (synCin R (synCxp
                  (synCin D (synCima (synCcnv (synCdif R (synCid)))
                      (synCsn (Class.cv (nb095AlphaDummy002 D R S_cls E))))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid)))
                      (synCsn (Class.cv (nb095AlphaDummy002 D R S_cls E)))))))
              (Class.cv (nb095AlphaDummy004 D R S_cls E))) (synWbr
              (synCfv (Class.cv (nb095AlphaDummy000 D R S_cls E))
                (Class.cv (nb095AlphaDummy003 D R S_cls E))) (synCin S_cls (synCxp
                  (synCin E (synCima (synCcnv (synCdif S_cls (synCid)))
                      (synCsn (Class.cv (nb095AlphaDummy001 D R S_cls E))))) (synCin E
                    (synCima (synCcnv (synCdif S_cls (synCid)))
                      (synCsn (Class.cv (nb095AlphaDummy001 D R S_cls E)))))))
              (synCfv (Class.cv (nb095AlphaDummy000 D R S_cls E))
                (Class.cv (nb095AlphaDummy004 D R S_cls E)))))))
      (Wff.imp (Wff.classMem (Class.cv (nb095AlphaDummy005 x u D R S_cls f E))
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (Class.cv x)))))
        (synWral (nb095AlphaDummy006 x u D R S_cls f E)
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (Class.cv x))))
          (synWb (synWbr (Class.cv (nb095AlphaDummy005 x u D R S_cls f E)) (synCin R
                (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (Class.cv x))))
                  (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (Class.cv x))))))
              (Class.cv (nb095AlphaDummy006 x u D R S_cls f E))) (synWbr
              (synCfv (Class.cv f) (Class.cv (nb095AlphaDummy005 x u D R S_cls f E)))
              (synCin S_cls (synCxp (synCin E (synCima (synCcnv (synCdif S_cls (synCid)))
                      (synCsn (Class.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S_cls (synCid))) (synCsn (Class.cv u))))))
              (synCfv (Class.cv f) (Class.cv (nb095AlphaDummy006 x u D R S_cls f E))))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.reflOfReflOn _ D
            (nb095FocusedRefl0005 x u D R S_cls f E dv_D_f dv_D_u dv_D_x)) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb095_alphaDummy_002_ne_253 D R S_cls E) (nb095_alphaDummy_x_ne_254 x) <|
          TAlphaVar.there (nb095_alphaDummy_002_ne_250 D R S_cls E)
            (nb095_alphaDummy_x_ne_252 x R) <| TAlphaVar.there
            (nb095_alphaDummy_002_ne_249 D R S_cls E) (nb095_alphaDummy_x_ne_251 x R) <|
          TAlphaVar.there (nb095_alphaDummy_002_ne_247 D R S_cls E)
            (nb095_alphaDummy_x_ne_248 x D R) <| TAlphaVar.there
            (nb095_alphaDummy_002_ne_245 D R S_cls E) (nb095_alphaDummy_x_ne_246 x D R) <|
          TAlphaVar.there (nb095_alphaDummy_002_ne_003 D R S_cls E)
            (nb095_alphaDummy_x_ne_005 x u D R S_cls f E) <|
          TAlphaVar.there (freshVar_injective _ (by decide)) (Ne.symm dv_u_x) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0079 x u D R S_cls f E))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb095_alphaDummy_249_ne_256 D R S_cls E)
                (nb095_alphaDummy_251_ne_258 x R) <| TAlphaVar.there
                (nb095_alphaDummy_249_ne_255 D R S_cls E) (nb095_alphaDummy_251_ne_257 x R) <|
              TAlphaVar.there (nb095_alphaDummy_249_ne_285 D R S_cls E)
                (nb095_alphaDummy_251_ne_286 x R) <| TAlphaVar.there
                (nb095_alphaDummy_249_ne_259 D R S_cls E) (nb095_alphaDummy_251_ne_260 x R) <|
              TAlphaVar.there (freshVar_injective _ (by decide))
                (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective _ (by decide))
                (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0080 x u D R S_cls f E))) <|
      TAlphaClass.reflOfReflOn _ (synCcnv (synCdif R (synCid)))
        (nb095WppRefl0267 x u D R S_cls f E dv_R_f dv_R_u dv_R_x)) <| TAlphaWff.all <| TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.reflOfReflOn _ D
            (nb095FocusedRefl0006 x u D R S_cls f E dv_D_f dv_D_u dv_D_x)) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb095_alphaDummy_002_ne_253 D R S_cls E) (nb095_alphaDummy_x_ne_254 x) <|
          TAlphaVar.there (nb095_alphaDummy_002_ne_250 D R S_cls E)
            (nb095_alphaDummy_x_ne_252 x R) <| TAlphaVar.there
            (nb095_alphaDummy_002_ne_249 D R S_cls E) (nb095_alphaDummy_x_ne_251 x R) <|
          TAlphaVar.there (nb095_alphaDummy_002_ne_247 D R S_cls E)
            (nb095_alphaDummy_x_ne_248 x D R) <| TAlphaVar.there
            (nb095_alphaDummy_002_ne_245 D R S_cls E) (nb095_alphaDummy_x_ne_246 x D R) <|
          TAlphaVar.there (nb095_alphaDummy_002_ne_004 D R S_cls E)
            (nb095_alphaDummy_x_ne_006 x u D R S_cls f E) <| TAlphaVar.there
            (nb095_alphaDummy_002_ne_003 D R S_cls E)
            (nb095_alphaDummy_x_ne_005 x u D R S_cls f E) <|
          TAlphaVar.there (freshVar_injective _ (by decide)) (Ne.symm dv_u_x) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0081 x u D R S_cls f E))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb095_alphaDummy_249_ne_256 D R S_cls E)
                (nb095_alphaDummy_251_ne_258 x R) <| TAlphaVar.there
                (nb095_alphaDummy_249_ne_255 D R S_cls E) (nb095_alphaDummy_251_ne_257 x R) <|
              TAlphaVar.there (nb095_alphaDummy_249_ne_285 D R S_cls E)
                (nb095_alphaDummy_251_ne_286 x R) <| TAlphaVar.there
                (nb095_alphaDummy_249_ne_259 D R S_cls E) (nb095_alphaDummy_251_ne_260 x R) <|
              TAlphaVar.there (freshVar_injective _ (by decide))
                (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective _ (by decide))
                (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj (nb095SplitAlpha0082 x u D R S_cls f E) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
            (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <|
      TAlphaClass.reflOfReflOn _ (synCcnv (synCdif R (synCid)))
        (nb095WppRefl0275 x u D R S_cls f E dv_R_f dv_R_u dv_R_x)) <|
  TAlphaWff.conj
    (nb095SplitAlpha0101 x u D R S_cls f E dv_D_f dv_D_u dv_D_x dv_E_f dv_E_u dv_E_x dv_R_f dv_R_u
        dv_R_x dv_S_f dv_S_u dv_S_x dv_f_u dv_f_x dv_u_x)
    (nb095SplitAlpha0102 x u D R S_cls f E dv_D_f dv_D_u dv_D_x dv_E_f dv_E_u dv_E_x dv_R_f dv_R_u
        dv_R_x dv_S_f dv_S_u dv_S_x dv_f_u dv_f_x dv_u_x)

/-- Checked nominal proof certificate identified upstream as `nominal_df_wecutiso`. -/
@[expose]
noncomputable def nominalDfWecutiso (x : Var) (u : Var) (D : Class) (R : Class)
    (S_cls : Class) (f : Var) (E : Class) (dv_D_f : f ∉ D.fv) (dv_D_u : u ∉ D.fv)
    (dv_D_x : x ∉ D.fv) (dv_E_f : f ∉ E.fv) (dv_E_u : u ∉ E.fv) (dv_E_x : x ∉ E.fv)
    (dv_R_f : f ∉ R.fv) (dv_R_u : u ∉ R.fv) (dv_R_x : x ∉ R.fv) (dv_S_f : f ∉ S_cls.fv)
    (dv_S_u : u ∉ S_cls.fv) (dv_S_x : x ∉ S_cls.fv) (dv_f_u : f ≠ u) (dv_f_x : f ≠ x)
    (dv_u_x : u ≠ x) :
    Nominal.NPrf
      (.classEq (synCwecutiso R D S_cls E) (.cab f (synWrex x D (synWrex u E
              (synWiso (.cv f) (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
                (synCin S_cls (synCxp (synCin E
                      (synCima (synCcnv (synCdif S_cls (synCid))) (synCsn (.cv u))))
                    (synCin E (synCima (synCcnv (synCdif S_cls (synCid)))
                        (synCsn (.cv u))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin E (synCima (synCcnv (synCdif S_cls (synCid)))
                    (synCsn (.cv u))))))))) :=
  by
  exact
    Nominal.alphaClassEq
      (TAlphaClass.cab (TAlphaWff.ex (TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
              (TAlphaClass.reflOfReflOn [((nb095AlphaDummy002 D R S_cls E), x),
                  ((nb095AlphaDummy000 D R S_cls E), f)]
                D (nb095FocusedRefl0000 x D R S_cls f E dv_D_f dv_D_x))) (TAlphaWff.ex
              (TAlphaWff.conj (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                  (TAlphaClass.reflOfReflOn [((nb095AlphaDummy001 D R S_cls E), u),
                      ((nb095AlphaDummy002 D R S_cls E), x),
                      ((nb095AlphaDummy000 D R S_cls E), f)]
                    E (nb095FocusedRefl0001 x u D R S_cls f E dv_E_f dv_E_u dv_E_x)))
                (TAlphaWff.conj (TAlphaWff.neg
                    (nb095SplitAlpha0078 x u D R S_cls f E dv_D_f dv_D_u dv_D_x dv_E_f
                      dv_E_u dv_E_x dv_R_f dv_R_u dv_R_x dv_S_f dv_S_u dv_S_x dv_f_u
                      dv_f_x dv_u_x)) (TAlphaWff.all
                    (nb095SplitAlpha0103 x u D R S_cls f E dv_D_f dv_D_u dv_D_x dv_E_f
                      dv_E_u dv_E_x dv_R_f dv_R_u dv_R_x dv_S_f dv_S_u dv_S_x dv_f_u
                      dv_f_x dv_u_x))))))))

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
