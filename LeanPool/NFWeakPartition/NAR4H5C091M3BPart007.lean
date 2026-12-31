/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.AlphaSupport.NAR4H5C091M3BPart007Stage1


/-! NF weak partition development: NAR4H5C091M3BPart007. -/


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

/-- Checked nominal proof certificate identified upstream as `nb091_wpp_refl_0033`. -/
@[expose]
noncomputable def nb091WppRefl0033 (D : Class) (R : Class) (p : Var)
    (dv_R_p : p ∉ R.fv) :
    TReflOn
      [((nb091AlphaDummy106 D R), (nb091AlphaDummy108 R p)),
        ((nb091AlphaDummy105 D R), (nb091AlphaDummy107 R p)),
        ((nb091AlphaDummy103 D R), (nb091AlphaDummy104 D R p)),
        ((nb091AlphaDummy101 D R), (nb091AlphaDummy102 D R p)),
        ((nb091AlphaDummy048 D R), (nb091AlphaDummy050 D R p)),
        ((nb091AlphaDummy047 D R), (nb091AlphaDummy049 D R p)),
        ((nb091AlphaDummy177 D R), (nb091AlphaDummy178 D R p)),
        ((nb091AlphaDummy051 D R), (nb091AlphaDummy052 D R p)),
        ((nb091AlphaDummy045 D R), (nb091AlphaDummy046 D R p)),
        ((nb091AlphaDummy042 D R), (nb091AlphaDummy044 D R p)),
        ((nb091AlphaDummy041 D R), (nb091AlphaDummy043 D R p)),
        ((nb091AlphaDummy001 D R), (nb091AlphaDummy002 D R p)),
        ((nb091AlphaDummy000 D R), p),
        ((nb091AlphaDummy003 D R), (nb091AlphaDummy004 D R p))]
      ((synCcnv (synCdif R (synCid)))).fv :=
  TEnvFresh.reflOn (nb091_compact_envfresh_0036 D R p dv_R_p)

theorem nb091_alphaDummy_048_ne_181 (D R : Class) :
    (nb091AlphaDummy048 D R) ≠ (nb091AlphaDummy181 D R) := by
  unfold nb091AlphaDummy181
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb091_support_mem_0180 D R) 0)

theorem nb091_alphaDummy_050_ne_182 (D R : Class) (p : Var) :
    (nb091AlphaDummy050 D R p) ≠ (nb091AlphaDummy182 D R p) := by
  unfold nb091AlphaDummy182
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb091_support_mem_0181 D R p) 0)

theorem nb091_alphaDummy_048_ne_179 (D R : Class) :
    (nb091AlphaDummy048 D R) ≠ (nb091AlphaDummy179 D R) := by
  unfold nb091AlphaDummy179
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb091_support_mem_0178 D R) 0)

theorem nb091_alphaDummy_050_ne_180 (D R : Class) (p : Var) :
    (nb091AlphaDummy050 D R p) ≠ (nb091AlphaDummy180 D R p) := by
  unfold nb091AlphaDummy180
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb091_support_mem_0179 D R p) 0)

/-- Checked nominal proof certificate identified upstream as `nb091_split_alpha_0011`. -/
@[expose]
noncomputable def nb091SplitAlpha0011 (D : Class) (R : Class) (p : Var) :
    TAlphaWff
      [((nb091AlphaDummy048 D R), (nb091AlphaDummy050 D R p)),
        ((nb091AlphaDummy047 D R), (nb091AlphaDummy049 D R p)),
        ((nb091AlphaDummy177 D R), (nb091AlphaDummy178 D R p)),
        ((nb091AlphaDummy051 D R), (nb091AlphaDummy052 D R p)),
        ((nb091AlphaDummy045 D R), (nb091AlphaDummy046 D R p)),
        ((nb091AlphaDummy042 D R), (nb091AlphaDummy044 D R p)),
        ((nb091AlphaDummy041 D R), (nb091AlphaDummy043 D R p)),
        ((nb091AlphaDummy001 D R), (nb091AlphaDummy002 D R p)),
        ((nb091AlphaDummy000 D R), p),
        ((nb091AlphaDummy003 D R), (nb091AlphaDummy004 D R p))]
      (Wff.classEq (Class.cv (nb091AlphaDummy047 D R))
        (synCun (synCphi (Class.cv (nb091AlphaDummy048 D R))) (synCsn (synC0c))))
      (Wff.classEq (Class.cv (nb091AlphaDummy049 D R p))
        (synCun (synCphi (Class.cv (nb091AlphaDummy050 D R p))) (synCsn (synC0c)))) :=
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((synCin R (synCxp (synCin D (synCima (synCcnv (synCdif R (synCid)))
            (synCsn (synCuni (synCuni (Class.cv (nb091AlphaDummy000 D R))))))) (synCin D (synCima
            (synCcnv (synCdif R (synCid))) (synCsn (synCuni (synCuni (Class.cv (nb091AlphaDummy000 D
            R)))))))))).fv ∪ ((synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (synCuni
            (synCuni (Class.cv (nb091AlphaDummy000 D R)))))))).fv) (by decide))
        (freshVar_injective (((synCin R (synCxp (synCin D (synCima (synCcnv (synCdif R (synCid)))
            (synCsn (synCuni (synCuni (Class.cv p)))))) (synCin D (synCima (synCcnv (synCdif R
            (synCid))) (synCsn (synCuni (synCuni (Class.cv p))))))))).fv ∪ ((synCin D (synCima
            (synCcnv (synCdif R (synCid))) (synCsn (synCuni (synCuni (Class.cv p))))))).fv) (by
            decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb091_alphaDummy_048_ne_155 D R) (nb091_alphaDummy_050_ne_157 D R p) <|
          TAlphaVar.there (nb091_alphaDummy_048_ne_156 D R) (nb091_alphaDummy_050_ne_158 D R p) <|
          TAlphaVar.there (nb091_alphaDummy_048_ne_181 D R) (nb091_alphaDummy_050_ne_182 D R p) <|
          TAlphaVar.there (nb091_alphaDummy_048_ne_179 D R) (nb091_alphaDummy_050_ne_180 D R p) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb091AlphaDummy048 D R))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb091AlphaDummy050 D R p))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
        (TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb091_alphaDummy_155_ne_162 D R)
                    (nb091_alphaDummy_157_ne_165 D R p) <| TAlphaVar.there
                    (nb091_alphaDummy_155_ne_161 D R) (nb091_alphaDummy_157_ne_164 D R p) <|
                  TAlphaVar.there (nb091_alphaDummy_155_ne_159 D R)
                    (nb091_alphaDummy_157_ne_160 D R p) <| TAlphaVar.here _ _ _) <| TAlphaWff.ex <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
                (TAlphaWff.classEq
                    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there (nb091_alphaDummy_162_ne_169 D R)
                            (nb091_alphaDummy_165_ne_170 D R p) <| TAlphaVar.there
                            (nb091_alphaDummy_162_ne_167 D R) (nb091_alphaDummy_165_ne_168 D R p) <|
                          TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb091AlphaDummy155 D R))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb091AlphaDummy157 D R p))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <| TAlphaVar.there (nb091_alphaDummy_163_ne_169 D R)
                        (nb091_alphaDummy_166_ne_170 D R p) <| TAlphaVar.there
                        (nb091_alphaDummy_163_ne_167 D R) (nb091_alphaDummy_166_ne_168 D R p) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb091AlphaDummy155 D R))).fv ∪ ((synC1c)).fv)
                        (by decide))
                    (freshVar_injective (((Class.cv (nb091AlphaDummy157 D R p))).fv ∪ ((synC1c)).fv)
                        (by decide)) <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb091AlphaDummy155 D R))).fv ∪ ((synC1c)).fv)
                        (by decide))
                    (freshVar_injective (((Class.cv (nb091AlphaDummy157 D R p))).fv ∪ ((synC1c)).fv)
                        (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb091_alphaDummy_162_ne_173 D R)
                    (nb091_alphaDummy_165_ne_174 D R p) <| TAlphaVar.there
                    (nb091_alphaDummy_162_ne_171 D R) (nb091_alphaDummy_165_ne_172 D R p) <|
                  TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb091AlphaDummy155 D R))).fv ∪ ((synC1c)).fv)
                        (by decide))
                    (freshVar_injective (((Class.cv (nb091AlphaDummy157 D R p))).fv ∪ ((synC1c)).fv)
                        (by decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb091_alphaDummy_163_ne_175 D R)
                (nb091_alphaDummy_166_ne_176 D R p) <| TAlphaVar.there
                (nb091_alphaDummy_163_ne_171 D R) (nb091_alphaDummy_166_ne_172 D R p) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem
            (TAlphaClass.cv <| TAlphaVar.there (nb091_alphaDummy_155_ne_159 D R)
                (nb091_alphaDummy_157_ne_160 D R p) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb091_alphaDummy_155_ne_159 D R) (nb091_alphaDummy_157_ne_160 D R p) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb091_alphaDummy_155_ne_159 D R) (nb091_alphaDummy_157_ne_160 D R p) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])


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

theorem nb091_alphaDummy_000_ne_177 (D R : Class) :
    (nb091AlphaDummy000 D R) ≠ (nb091AlphaDummy177 D R) := by
  unfold nb091AlphaDummy177
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb091_support_mem_0176 D R) 0)

theorem nb091_alphaDummy_p_ne_178 (D R : Class) (p : Var) : p ≠ (nb091AlphaDummy178 D R p) := by
  unfold nb091AlphaDummy178
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb091_support_mem_0177 D R p) 0)

/-- Checked nominal proof certificate identified upstream as `nb091_split_alpha_0012`. -/
@[expose]
noncomputable def nb091SplitAlpha0012 (D : Class) (R : Class) (p : Var)
    (dv_D_p : p ∉ D.fv) (dv_R_p : p ∉ R.fv) :
    TAlphaWff
      [((nb091AlphaDummy177 D R), (nb091AlphaDummy178 D R p)),
        ((nb091AlphaDummy051 D R), (nb091AlphaDummy052 D R p)),
        ((nb091AlphaDummy045 D R), (nb091AlphaDummy046 D R p)),
        ((nb091AlphaDummy042 D R), (nb091AlphaDummy044 D R p)),
        ((nb091AlphaDummy041 D R), (nb091AlphaDummy043 D R p)),
        ((nb091AlphaDummy001 D R), (nb091AlphaDummy002 D R p)),
        ((nb091AlphaDummy000 D R), p),
        ((nb091AlphaDummy003 D R), (nb091AlphaDummy004 D R p))]
      (Wff.imp (Wff.classMem (Class.cv (nb091AlphaDummy177 D R))
          (Class.cab (nb091AlphaDummy047 D R) (synWrex (nb091AlphaDummy048 D R)
              (synCin D (synCima (synCcnv (synCdif R (synCid)))
                  (synCsn (synCuni (synCuni (Class.cv (nb091AlphaDummy000 D R)))))))
              (Wff.classEq (Class.cv (nb091AlphaDummy047 D R))
                (synCun (synCphi (Class.cv (nb091AlphaDummy048 D R)))
                  (synCsn (synC0c))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb091AlphaDummy177 D R))
            (Class.cab (nb091AlphaDummy047 D R) (synWrex (nb091AlphaDummy048 D R)
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn
                      (synCuni (synCuni (Class.cv (nb091AlphaDummy000 D R)))))))
                (Wff.classEq (Class.cv (nb091AlphaDummy047 D R))
                  (synCun (synCphi (Class.cv (nb091AlphaDummy048 D R)))
                    (synCsn (synC0c)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb091AlphaDummy178 D R p))
          (Class.cab (nb091AlphaDummy049 D R p) (synWrex (nb091AlphaDummy050 D R p)
              (synCin D (synCima (synCcnv (synCdif R (synCid)))
                  (synCsn (synCuni (synCuni (Class.cv p))))))
              (Wff.classEq (Class.cv (nb091AlphaDummy049 D R p))
                (synCun (synCphi (Class.cv (nb091AlphaDummy050 D R p)))
                  (synCsn (synC0c))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb091AlphaDummy178 D R p))
            (Class.cab (nb091AlphaDummy049 D R p) (synWrex (nb091AlphaDummy050 D R p)
                (synCin D (synCima (synCcnv (synCdif R (synCid)))
                    (synCsn (synCuni (synCuni (Class.cv p))))))
                (Wff.classEq (Class.cv (nb091AlphaDummy049 D R p))
                  (synCun (synCphi (Class.cv (nb091AlphaDummy050 D R p)))
                    (synCsn (synC0c))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.reflOfReflOn
            ([((nb091AlphaDummy103 D R), (nb091AlphaDummy104 D R p)), ((nb091AlphaDummy101 D R),
                (nb091AlphaDummy102 D R p)), ((nb091AlphaDummy048 D R), (nb091AlphaDummy050 D R p)),
                ((nb091AlphaDummy047 D R), (nb091AlphaDummy049 D R p)), ((nb091AlphaDummy177 D R),
                (nb091AlphaDummy178 D R p)), ((nb091AlphaDummy051 D R), (nb091AlphaDummy052 D R p)),
                ((nb091AlphaDummy045 D R), (nb091AlphaDummy046 D R p)), ((nb091AlphaDummy042 D R),
                (nb091AlphaDummy044 D R p)), ((nb091AlphaDummy041 D R), (nb091AlphaDummy043 D R p)),
                ((nb091AlphaDummy001 D R), (nb091AlphaDummy002 D R p)), ((nb091AlphaDummy000 D R),
                p), ((nb091AlphaDummy003 D R), (nb091AlphaDummy004 D R p))])
            D (nb091FocusedRefl0002 D R p dv_D_p)) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.objMem
                (TAlphaVar.there
                    (freshVar_injective (((synCuni (Class.cv (nb091AlphaDummy000 D R)))).fv) (by
                        decide))
                    (freshVar_injective (((synCuni (Class.cv p))).fv) (by decide)) <|
                  TAlphaVar.here _ _ _) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.objMem
                (TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb091AlphaDummy000 D R))).fv) (by decide))
                    (freshVar_injective (((Class.cv p)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.cv <|
          TAlphaVar.there (nb091_alphaDummy_000_ne_116 D R) (nb091_alphaDummy_p_ne_118 p) <|
          TAlphaVar.there (nb091_alphaDummy_000_ne_115 D R) (nb091_alphaDummy_p_ne_117 p) <|
          TAlphaVar.there (nb091_alphaDummy_000_ne_112 D R) (nb091_alphaDummy_p_ne_114 p) <|
          TAlphaVar.there (nb091_alphaDummy_000_ne_111 D R) (nb091_alphaDummy_p_ne_113 p) <|
          TAlphaVar.there (nb091_alphaDummy_000_ne_109 D R) (nb091_alphaDummy_p_ne_110 p) <|
          TAlphaVar.there (nb091_alphaDummy_000_ne_106 D R) (nb091_alphaDummy_p_ne_108 R p) <|
          TAlphaVar.there (nb091_alphaDummy_000_ne_105 D R) (nb091_alphaDummy_p_ne_107 R p) <|
          TAlphaVar.there (nb091_alphaDummy_000_ne_103 D R) (nb091_alphaDummy_p_ne_104 D R p) <|
          TAlphaVar.there (nb091_alphaDummy_000_ne_101 D R) (nb091_alphaDummy_p_ne_102 D R p) <|
          TAlphaVar.there (nb091_alphaDummy_000_ne_048 D R) (nb091_alphaDummy_p_ne_050 D R p) <|
          TAlphaVar.there (nb091_alphaDummy_000_ne_047 D R) (nb091_alphaDummy_p_ne_049 D R p) <|
          TAlphaVar.there (nb091_alphaDummy_000_ne_177 D R) (nb091_alphaDummy_p_ne_178 D R p) <|
          TAlphaVar.there (nb091_alphaDummy_000_ne_051 D R) (nb091_alphaDummy_p_ne_052 D R p) <|
          TAlphaVar.there (nb091_alphaDummy_000_ne_045 D R) (nb091_alphaDummy_p_ne_046 D R p) <|
          TAlphaVar.there (nb091_alphaDummy_000_ne_042 D R) (nb091_alphaDummy_p_ne_044 D R p) <|
          TAlphaVar.there (nb091_alphaDummy_000_ne_041 D R) (nb091_alphaDummy_p_ne_043 D R p) <|
          TAlphaVar.there (nb091_alphaDummy_000_ne_001 D R) (nb091_alphaDummy_p_ne_002 D R p) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb091SplitAlpha0009 D R p))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb091_alphaDummy_105_ne_120 D R) (nb091_alphaDummy_107_ne_122 R p) <|
              TAlphaVar.there (nb091_alphaDummy_105_ne_119 D R) (nb091_alphaDummy_107_ne_121 R p) <|
              TAlphaVar.there (nb091_alphaDummy_105_ne_149 D R) (nb091_alphaDummy_107_ne_150 R p) <|
              TAlphaVar.there (nb091_alphaDummy_105_ne_123 D R) (nb091_alphaDummy_107_ne_124 R p) <|
              TAlphaVar.there
                (freshVar_injective (((synCcnv (synCdif R (synCid)))).fv ∪ ((synCsn (synCuni
                    (synCuni (Class.cv (nb091AlphaDummy000 D R)))))).fv) (by decide))
                (freshVar_injective (((synCcnv (synCdif R (synCid)))).fv ∪ ((synCsn (synCuni
                    (synCuni (Class.cv p))))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb091AlphaDummy106 D R))).fv ∪ ((Class.cv
                    (nb091AlphaDummy105 D R))).fv) (by decide))
                (freshVar_injective (((Class.cv (nb091AlphaDummy108 R p))).fv ∪ ((Class.cv
                    (nb091AlphaDummy107 R p))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb091SplitAlpha0010 D R p))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
            (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <|
      TAlphaClass.reflOfReflOn
        ([((nb091AlphaDummy106 D R), (nb091AlphaDummy108 R p)), ((nb091AlphaDummy105 D R),
            (nb091AlphaDummy107 R p)), ((nb091AlphaDummy103 D R), (nb091AlphaDummy104 D R p)),
            ((nb091AlphaDummy101 D R), (nb091AlphaDummy102 D R p)), ((nb091AlphaDummy048 D R),
            (nb091AlphaDummy050 D R p)), ((nb091AlphaDummy047 D R), (nb091AlphaDummy049 D R p)),
            ((nb091AlphaDummy177 D R), (nb091AlphaDummy178 D R p)), ((nb091AlphaDummy051 D R),
            (nb091AlphaDummy052 D R p)), ((nb091AlphaDummy045 D R), (nb091AlphaDummy046 D R p)),
            ((nb091AlphaDummy042 D R), (nb091AlphaDummy044 D R p)), ((nb091AlphaDummy041 D R),
            (nb091AlphaDummy043 D R p)), ((nb091AlphaDummy001 D R), (nb091AlphaDummy002 D R p)),
            ((nb091AlphaDummy000 D R), p), ((nb091AlphaDummy003 D R), (nb091AlphaDummy004 D R p))])
        (synCcnv (synCdif R (synCid))) (nb091WppRefl0033 D R p dv_R_p))
    (nb091SplitAlpha0011 D R p)


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
