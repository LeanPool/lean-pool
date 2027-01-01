/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C077C001Block016

/-! NF weak partition development: NAR4C077C001Part048. -/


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

/-- Checked nominal proof certificate identified upstream as `nb077_split_alpha_0034`. -/
@[expose]
noncomputable def nb077SplitAlpha0034 (x : Var) (F : Class) (I : Class) :
    TAlphaWff
      [((nb077AlphaDummy345 F I), (nb077AlphaDummy346 x)),
        ((nb077AlphaDummy343 F I), (nb077AlphaDummy344 x)),
        ((nb077AlphaDummy312 F I), (nb077AlphaDummy314 x)),
        ((nb077AlphaDummy311 F I), (nb077AlphaDummy313 x)),
        ((nb077AlphaDummy341 F I), (nb077AlphaDummy342 x)),
        ((nb077AlphaDummy315 F I), (nb077AlphaDummy316 x)),
        ((nb077AlphaDummy061 F I), (nb077AlphaDummy064 x)),
        ((nb077AlphaDummy060 F I), (nb077AlphaDummy063 x)),
        ((nb077AlphaDummy059 F I), (nb077AlphaDummy062 x)),
        ((nb077AlphaDummy065 F I), (nb077AlphaDummy066 x)),
        ((nb077AlphaDummy057 F I), (nb077AlphaDummy058 x F)),
        ((nb077AlphaDummy055 F I), (nb077AlphaDummy056 x F)),
        ((nb077AlphaDummy016 F I), (nb077AlphaDummy018 x F I)),
        ((nb077AlphaDummy015 F I), (nb077AlphaDummy017 x F I)),
        ((nb077AlphaDummy001 F I), (nb077AlphaDummy002 x F I)),
        ((nb077AlphaDummy004 F I), (nb077AlphaDummy006 x F I)),
        ((nb077AlphaDummy003 F I), (nb077AlphaDummy005 x F I))]
      (Wff.imp (Wff.classMem (Class.cv (nb077AlphaDummy345 F I))
          (synCphi (Class.cv (nb077AlphaDummy312 F I)))) (Wff.neg
          (Wff.classMem (Class.cv (nb077AlphaDummy345 F I))
            (synCphi (Class.cv (nb077AlphaDummy312 F I))))))
      (Wff.imp (Wff.classMem (Class.cv (nb077AlphaDummy346 x))
          (synCphi (Class.cv (nb077AlphaDummy314 x)))) (Wff.neg
          (Wff.classMem (Class.cv (nb077AlphaDummy346 x))
            (synCphi (Class.cv (nb077AlphaDummy314 x)))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_312_ne_319 F I) (nb077_alphaDummy_314_ne_321 x) <|
      TAlphaVar.there (nb077_alphaDummy_312_ne_320 F I) (nb077_alphaDummy_314_ne_322 x) <|
      TAlphaVar.there (nb077_alphaDummy_312_ne_345 F I) (nb077_alphaDummy_314_ne_346 x) <|
      TAlphaVar.there (nb077_alphaDummy_312_ne_343 F I) (nb077_alphaDummy_314_ne_344 x) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb077AlphaDummy312 F I))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb077AlphaDummy314 x))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb077_alphaDummy_319_ne_326 F I) (nb077_alphaDummy_321_ne_329 x) <|
              TAlphaVar.there (nb077_alphaDummy_319_ne_325 F I) (nb077_alphaDummy_321_ne_328 x) <|
              TAlphaVar.there (nb077_alphaDummy_319_ne_323 F I) (nb077_alphaDummy_321_ne_324 x) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb077_alphaDummy_326_ne_333 F I)
                        (nb077_alphaDummy_329_ne_334 x) <| TAlphaVar.there
                        (nb077_alphaDummy_326_ne_331 F I) (nb077_alphaDummy_329_ne_332 x) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb077AlphaDummy319 F I))).fv ∪
                            ((synC1c)).fv) (by decide))
                        (freshVar_injective (((Class.cv (nb077AlphaDummy321 x))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb077_alphaDummy_327_ne_333 F I)
                    (nb077_alphaDummy_330_ne_334 x) <| TAlphaVar.there
                    (nb077_alphaDummy_327_ne_331 F I) (nb077_alphaDummy_330_ne_332 x) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb077AlphaDummy319 F I))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb077AlphaDummy321 x))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb077AlphaDummy319 F I))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb077AlphaDummy321 x))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb077_alphaDummy_326_ne_337 F I) (nb077_alphaDummy_329_ne_338 x) <|
              TAlphaVar.there (nb077_alphaDummy_326_ne_335 F I) (nb077_alphaDummy_329_ne_336 x) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb077AlphaDummy319 F I))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb077AlphaDummy321 x))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb077_alphaDummy_327_ne_339 F I) (nb077_alphaDummy_330_ne_340 x) <|
          TAlphaVar.there (nb077_alphaDummy_327_ne_335 F I) (nb077_alphaDummy_330_ne_336 x) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb077_alphaDummy_319_ne_323 F I) (nb077_alphaDummy_321_ne_324 x) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_319_ne_323 F I) (nb077_alphaDummy_321_ne_324 x) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb077_alphaDummy_319_ne_323 F I) (nb077_alphaDummy_321_ne_324 x) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])

theorem nb077_compact_envfresh_0124 (x : Var) (F : Class) (I : Class) :
    TEnvFresh
      [((nb077AlphaDummy061 F I), (nb077AlphaDummy064 x)),
        ((nb077AlphaDummy060 F I), (nb077AlphaDummy063 x)),
        ((nb077AlphaDummy059 F I), (nb077AlphaDummy062 x)),
        ((nb077AlphaDummy065 F I), (nb077AlphaDummy066 x)),
        ((nb077AlphaDummy057 F I), (nb077AlphaDummy058 x F)),
        ((nb077AlphaDummy055 F I), (nb077AlphaDummy056 x F)),
        ((nb077AlphaDummy016 F I), (nb077AlphaDummy018 x F I)),
        ((nb077AlphaDummy015 F I), (nb077AlphaDummy017 x F I)),
        ((nb077AlphaDummy001 F I), (nb077AlphaDummy002 x F I)),
        ((nb077AlphaDummy004 F I), (nb077AlphaDummy006 x F I)),
        ((nb077AlphaDummy003 F I), (nb077AlphaDummy005 x F I))]
      ((synCcnv (synC1st))).fv :=
  by
  exact
    (TEnvFresh.consFresh (nb077AlphaDummy061 F I) (nb077AlphaDummy064 x)
      (nb077_wpp_notmem_0912 F I) (nb077_wpp_notmem_0913 x)
      (TEnvFresh.consFresh (nb077AlphaDummy060 F I) (nb077AlphaDummy063 x)
        (nb077_wpp_notmem_0914 F I) (nb077_wpp_notmem_0915 x)
        (TEnvFresh.consFresh (nb077AlphaDummy059 F I) (nb077AlphaDummy062 x)
          (nb077_wpp_notmem_0916 F I) (nb077_wpp_notmem_0917 x)
          (TEnvFresh.consFresh (nb077AlphaDummy065 F I) (nb077AlphaDummy066 x)
            (nb077_wpp_notmem_0918 F I) (nb077_wpp_notmem_0919 x)
            (TEnvFresh.consFresh (nb077AlphaDummy057 F I) (nb077AlphaDummy058 x F)
              (nb077_wpp_notmem_0920 F I) (nb077_wpp_notmem_0921 x F)
              (TEnvFresh.consFresh (nb077AlphaDummy055 F I) (nb077AlphaDummy056 x F)
                (nb077_wpp_notmem_0922 F I) (nb077_wpp_notmem_0923 x F)
                (TEnvFresh.consFresh (nb077AlphaDummy016 F I)
                  (nb077AlphaDummy018 x F I) (nb077_wpp_notmem_0924 F I)
                  (nb077_wpp_notmem_0925 x F I) (TEnvFresh.consFresh (nb077AlphaDummy015 F I)
                    (nb077AlphaDummy017 x F I) (nb077_wpp_notmem_0926 F I)
                    (nb077_wpp_notmem_0927 x F I)
                    (TEnvFresh.consFresh (nb077AlphaDummy001 F I)
                      (nb077AlphaDummy002 x F I) (nb077_wpp_notmem_0932 F I)
                      (nb077_wpp_notmem_0933 x F I)
                      (TEnvFresh.consFresh (nb077AlphaDummy004 F I)
                        (nb077AlphaDummy006 x F I) (nb077_wpp_notmem_0934 F I)
                        (nb077_wpp_notmem_0935 x F I)
                        (TEnvFresh.consFresh (nb077AlphaDummy003 F I)
                          (nb077AlphaDummy005 x F I) (nb077_wpp_notmem_0936 F I)
                          (nb077_wpp_notmem_0937 x F I)
                          (TEnvFresh.nil ((synCcnv (synC1st))).fv))))))))))))

/-- Checked nominal proof certificate identified upstream as `nb077_wpp_refl_0124`. -/
@[expose]
noncomputable def nb077WppRefl0124 (x : Var) (F : Class) (I : Class) :
    TReflOn
      [((nb077AlphaDummy061 F I), (nb077AlphaDummy064 x)),
        ((nb077AlphaDummy060 F I), (nb077AlphaDummy063 x)),
        ((nb077AlphaDummy059 F I), (nb077AlphaDummy062 x)),
        ((nb077AlphaDummy065 F I), (nb077AlphaDummy066 x)),
        ((nb077AlphaDummy057 F I), (nb077AlphaDummy058 x F)),
        ((nb077AlphaDummy055 F I), (nb077AlphaDummy056 x F)),
        ((nb077AlphaDummy016 F I), (nb077AlphaDummy018 x F I)),
        ((nb077AlphaDummy015 F I), (nb077AlphaDummy017 x F I)),
        ((nb077AlphaDummy001 F I), (nb077AlphaDummy002 x F I)),
        ((nb077AlphaDummy004 F I), (nb077AlphaDummy006 x F I)),
        ((nb077AlphaDummy003 F I), (nb077AlphaDummy005 x F I))]
      ((synCcnv (synC1st))).fv :=
  TEnvFresh.reflOn (nb077_compact_envfresh_0124 x F I)

theorem nb077_compact_envfresh_0125 (x : Var) (F : Class) (I : Class) :
    TEnvFresh
      [((nb077AlphaDummy057 F I), (nb077AlphaDummy058 x F)),
        ((nb077AlphaDummy055 F I), (nb077AlphaDummy056 x F)),
        ((nb077AlphaDummy016 F I), (nb077AlphaDummy018 x F I)),
        ((nb077AlphaDummy015 F I), (nb077AlphaDummy017 x F I)),
        ((nb077AlphaDummy001 F I), (nb077AlphaDummy002 x F I)),
        ((nb077AlphaDummy004 F I), (nb077AlphaDummy006 x F I)),
        ((nb077AlphaDummy003 F I), (nb077AlphaDummy005 x F I))]
      ((synCcom (synCcnv (synC2nd)) (synCcom F (synC2nd)))).fv :=
  by
  exact
    (TEnvFresh.consFresh (nb077AlphaDummy057 F I) (nb077AlphaDummy058 x F)
      (nb077_wpp_notmem_0938 F I) (nb077_wpp_notmem_0939 x F)
      (TEnvFresh.consFresh (nb077AlphaDummy055 F I) (nb077AlphaDummy056 x F)
        (nb077_wpp_notmem_0940 F I) (nb077_wpp_notmem_0941 x F)
        (TEnvFresh.consFresh (nb077AlphaDummy016 F I) (nb077AlphaDummy018 x F I)
          (nb077_wpp_notmem_0942 F I) (nb077_wpp_notmem_0943 x F I)
          (TEnvFresh.consFresh (nb077AlphaDummy015 F I) (nb077AlphaDummy017 x F I)
            (nb077_wpp_notmem_0944 F I) (nb077_wpp_notmem_0945 x F I)
            (TEnvFresh.consFresh (nb077AlphaDummy001 F I) (nb077AlphaDummy002 x F I)
              (nb077_wpp_notmem_0950 F I) (nb077_wpp_notmem_0951 x F I)
              (TEnvFresh.consFresh (nb077AlphaDummy004 F I)
                (nb077AlphaDummy006 x F I) (nb077_wpp_notmem_0952 F I)
                (nb077_wpp_notmem_0953 x F I) (TEnvFresh.consFresh (nb077AlphaDummy003 F I)
                  (nb077AlphaDummy005 x F I) (nb077_wpp_notmem_0954 F I)
                  (nb077_wpp_notmem_0955 x F I) (TEnvFresh.nil
                    ((synCcom (synCcnv (synC2nd)) (synCcom F (synC2nd)))).fv))))))))

/-- Checked nominal proof certificate identified upstream as `nb077_wpp_refl_0125`. -/
@[expose]
noncomputable def nb077WppRefl0125 (x : Var) (F : Class) (I : Class) :
    TReflOn
      [((nb077AlphaDummy057 F I), (nb077AlphaDummy058 x F)),
        ((nb077AlphaDummy055 F I), (nb077AlphaDummy056 x F)),
        ((nb077AlphaDummy016 F I), (nb077AlphaDummy018 x F I)),
        ((nb077AlphaDummy015 F I), (nb077AlphaDummy017 x F I)),
        ((nb077AlphaDummy001 F I), (nb077AlphaDummy002 x F I)),
        ((nb077AlphaDummy004 F I), (nb077AlphaDummy006 x F I)),
        ((nb077AlphaDummy003 F I), (nb077AlphaDummy005 x F I))]
      ((synCcom (synCcnv (synC2nd)) (synCcom F (synC2nd)))).fv :=
  TEnvFresh.reflOn (nb077_compact_envfresh_0125 x F I)

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
