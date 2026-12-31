/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NAR4H5C095M3Part044

/-! NF weak partition development: NAR4H5C095M3Part045. -/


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

/-- Checked nominal proof certificate identified upstream as `nb095_split_alpha_0099`. -/
@[expose]
noncomputable def nb095SplitAlpha0099 (x : Var) (u : Var) (D : Class) (R : Class)
    (S_cls : Class) (f : Var) (E : Class) :
    TAlphaWff
      [((nb095AlphaDummy379 D R S_cls E), (nb095AlphaDummy380 u S_cls)),
        ((nb095AlphaDummy377 D R S_cls E), (nb095AlphaDummy378 u S_cls)),
        ((nb095AlphaDummy346 D R S_cls E), (nb095AlphaDummy348 u S_cls)),
        ((nb095AlphaDummy345 D R S_cls E), (nb095AlphaDummy347 u S_cls)),
        ((nb095AlphaDummy375 D R S_cls E), (nb095AlphaDummy376 u S_cls)),
        ((nb095AlphaDummy349 D R S_cls E), (nb095AlphaDummy350 u S_cls)),
        ((nb095AlphaDummy340 D R S_cls E), (nb095AlphaDummy342 u S_cls)),
        ((nb095AlphaDummy339 D R S_cls E), (nb095AlphaDummy341 u S_cls)),
        ((nb095AlphaDummy337 D R S_cls E), (nb095AlphaDummy338 u S_cls E)),
        ((nb095AlphaDummy335 D R S_cls E), (nb095AlphaDummy336 u S_cls E)),
        ((nb095AlphaDummy794 D R S_cls E), (nb095AlphaDummy796 u S_cls E)),
        ((nb095AlphaDummy793 D R S_cls E), (nb095AlphaDummy795 u S_cls E)),
        ((nb095AlphaDummy797 D R S_cls E), (nb095AlphaDummy798 u S_cls E)),
        ((nb095AlphaDummy791 D R S_cls E), (nb095AlphaDummy792 u S_cls E)),
        ((nb095AlphaDummy789 D R S_cls E), (nb095AlphaDummy790 u S_cls E)),
        ((nb095AlphaDummy004 D R S_cls E), (nb095AlphaDummy006 x u D R S_cls f E)),
        ((nb095AlphaDummy003 D R S_cls E), (nb095AlphaDummy005 x u D R S_cls f E)),
        ((nb095AlphaDummy001 D R S_cls E), u),
        ((nb095AlphaDummy002 D R S_cls E), x),
        ((nb095AlphaDummy000 D R S_cls E), f)]
      (Wff.imp (Wff.classMem (Class.cv (nb095AlphaDummy379 D R S_cls E))
          (synCphi (Class.cv (nb095AlphaDummy346 D R S_cls E)))) (Wff.neg
          (Wff.classMem (Class.cv (nb095AlphaDummy379 D R S_cls E))
            (synCphi (Class.cv (nb095AlphaDummy346 D R S_cls E))))))
      (Wff.imp (Wff.classMem (Class.cv (nb095AlphaDummy380 u S_cls))
          (synCphi (Class.cv (nb095AlphaDummy348 u S_cls)))) (Wff.neg
          (Wff.classMem (Class.cv (nb095AlphaDummy380 u S_cls))
            (synCphi (Class.cv (nb095AlphaDummy348 u S_cls)))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (nb095_alphaDummy_346_ne_353 D R S_cls E) (nb095_alphaDummy_348_ne_355 u S_cls) <|
      TAlphaVar.there (nb095_alphaDummy_346_ne_354 D R S_cls E)
        (nb095_alphaDummy_348_ne_356 u S_cls) <| TAlphaVar.there
        (nb095_alphaDummy_346_ne_379 D R S_cls E) (nb095_alphaDummy_348_ne_380 u S_cls) <|
      TAlphaVar.there (nb095_alphaDummy_346_ne_377 D R S_cls E)
        (nb095_alphaDummy_348_ne_378 u S_cls) <| TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb095AlphaDummy346 D R S_cls E))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb095AlphaDummy348 u S_cls))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb095_alphaDummy_353_ne_360 D R S_cls E)
                (nb095_alphaDummy_355_ne_363 u S_cls) <| TAlphaVar.there
                (nb095_alphaDummy_353_ne_359 D R S_cls E) (nb095_alphaDummy_355_ne_362 u S_cls) <|
              TAlphaVar.there (nb095_alphaDummy_353_ne_357 D R S_cls E)
                (nb095_alphaDummy_355_ne_358 u S_cls) <| TAlphaVar.here _ _ _) <| TAlphaWff.ex <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb095_alphaDummy_360_ne_367 D R S_cls E)
                        (nb095_alphaDummy_363_ne_368 u S_cls) <| TAlphaVar.there
                        (nb095_alphaDummy_360_ne_365 D R S_cls E)
                        (nb095_alphaDummy_363_ne_366 u S_cls) <| TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb095AlphaDummy353 D R S_cls E))).fv ∪
                            ((synC1c)).fv) (by decide))
                        (freshVar_injective (((Class.cv (nb095AlphaDummy355 u S_cls))).fv ∪
                            ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb095_alphaDummy_361_ne_367 D R S_cls E)
                    (nb095_alphaDummy_364_ne_368 u S_cls) <| TAlphaVar.there
                    (nb095_alphaDummy_361_ne_365 D R S_cls E)
                    (nb095_alphaDummy_364_ne_366 u S_cls) <| TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb095AlphaDummy353 D R S_cls E))).fv ∪
                    ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (nb095AlphaDummy355 u S_cls))).fv ∪ ((synC1c)).fv)
                    (by decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb095AlphaDummy353 D R S_cls E))).fv ∪
                    ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (nb095AlphaDummy355 u S_cls))).fv ∪ ((synC1c)).fv)
                    (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb095_alphaDummy_360_ne_371 D R S_cls E)
                (nb095_alphaDummy_363_ne_372 u S_cls) <| TAlphaVar.there
                (nb095_alphaDummy_360_ne_369 D R S_cls E) (nb095_alphaDummy_363_ne_370 u S_cls) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb095AlphaDummy353 D R S_cls E))).fv ∪
                    ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (nb095AlphaDummy355 u S_cls))).fv ∪ ((synC1c)).fv)
                    (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb095_alphaDummy_361_ne_373 D R S_cls E)
            (nb095_alphaDummy_364_ne_374 u S_cls) <| TAlphaVar.there
            (nb095_alphaDummy_361_ne_369 D R S_cls E) (nb095_alphaDummy_364_ne_370 u S_cls) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <| TAlphaVar.there (nb095_alphaDummy_353_ne_357 D R S_cls E)
            (nb095_alphaDummy_355_ne_358 u S_cls) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (nb095_alphaDummy_353_ne_357 D R S_cls E) (nb095_alphaDummy_355_ne_358 u S_cls) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <| TAlphaVar.there (nb095_alphaDummy_353_ne_357 D R S_cls E)
        (nb095_alphaDummy_355_ne_358 u S_cls) <| TAlphaVar.here _ _ _) <|
  TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])

theorem nb095_focused_notmem_0094 (D : Class) (R : Class) (S_cls : Class) (E : Class) :
    (nb095AlphaDummy794 D R S_cls E) ∉ S_cls.fv :=
  by
  change
    freshVar
        (((synCin E (synCima (synCcnv (synCdif S_cls (synCid)))
                (synCsn (Class.cv (nb095AlphaDummy001 D R S_cls E)))))).fv ∪ ((synCin E
              (synCima (synCcnv (synCdif S_cls (synCid)))
                (synCsn (Class.cv (nb095AlphaDummy001 D R S_cls E)))))).fv)
        1 ∉
      S_cls.fv
  refine NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 1 ?_
  intro supportVariable hu
  rw [Finset.mem_union]
  left
  rw [fv_syn_cin E
      (synCima (synCcnv (synCdif S_cls (synCid)))
        (synCsn (Class.cv (nb095AlphaDummy001 D R S_cls E))))]
  rw [Finset.mem_union]
  right
  rw [fv_syn_cima (synCcnv (synCdif S_cls (synCid)))
      (synCsn (Class.cv (nb095AlphaDummy001 D R S_cls E)))]
  rw [Finset.mem_union]
  left
  rw [fv_syn_ccnv (synCdif S_cls (synCid))]
  rw [fv_syn_cdif S_cls (synCid)]
  rw [Finset.mem_union]
  left
  exact hu

theorem nb095_wpp_notmem_2160 (D : Class) (R : Class) (S_cls : Class) (E : Class) :
    (nb095AlphaDummy794 D R S_cls E) ∉ ((synCcnv (synCdif S_cls (synCid)))).fv := by
  simpa only [nb095AlphaDummy794, fv_syn_ccnv, fv_syn_cdif, Finset.mem_union,
    fv_syn_cid, not_or] using
    (And.intro (nb095_focused_notmem_0094 D R S_cls E)
      (nb095_compact_fv_empty_0614 D R S_cls E))

theorem nb095_focused_notmem_0095 (u : Var) (S_cls : Class) (E : Class) :
    (nb095AlphaDummy796 u S_cls E) ∉ S_cls.fv :=
  by
  change
    freshVar
        (((synCin E (synCima (synCcnv (synCdif S_cls (synCid)))
                (synCsn (Class.cv u))))).fv ∪ ((synCin E
              (synCima (synCcnv (synCdif S_cls (synCid))) (synCsn (Class.cv u))))).fv)
        1 ∉
      S_cls.fv
  refine NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 1 ?_
  intro supportVariable hu
  rw [Finset.mem_union]
  left
  rw [fv_syn_cin E
      (synCima (synCcnv (synCdif S_cls (synCid))) (synCsn (Class.cv u)))]
  rw [Finset.mem_union]
  right
  rw [fv_syn_cima (synCcnv (synCdif S_cls (synCid))) (synCsn (Class.cv u))]
  rw [Finset.mem_union]
  left
  rw [fv_syn_ccnv (synCdif S_cls (synCid))]
  rw [fv_syn_cdif S_cls (synCid)]
  rw [Finset.mem_union]
  left
  exact hu

theorem nb095_wpp_notmem_2161 (u : Var) (S_cls : Class) (E : Class) :
    (nb095AlphaDummy796 u S_cls E) ∉ ((synCcnv (synCdif S_cls (synCid)))).fv := by
  simpa only [nb095AlphaDummy796, fv_syn_ccnv, fv_syn_cdif, Finset.mem_union,
    fv_syn_cid, not_or] using
    (And.intro (nb095_focused_notmem_0095 u S_cls E) (nb095_compact_fv_empty_0615 u S_cls E))

theorem nb095_focused_notmem_0096 (D : Class) (R : Class) (S_cls : Class) (E : Class) :
    (nb095AlphaDummy793 D R S_cls E) ∉ S_cls.fv :=
  by
  change
    freshVar
        (((synCin E (synCima (synCcnv (synCdif S_cls (synCid)))
                (synCsn (Class.cv (nb095AlphaDummy001 D R S_cls E)))))).fv ∪ ((synCin E
              (synCima (synCcnv (synCdif S_cls (synCid)))
                (synCsn (Class.cv (nb095AlphaDummy001 D R S_cls E)))))).fv)
        0 ∉
      S_cls.fv
  refine NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0 ?_
  intro supportVariable hu
  rw [Finset.mem_union]
  left
  rw [fv_syn_cin E
      (synCima (synCcnv (synCdif S_cls (synCid)))
        (synCsn (Class.cv (nb095AlphaDummy001 D R S_cls E))))]
  rw [Finset.mem_union]
  right
  rw [fv_syn_cima (synCcnv (synCdif S_cls (synCid)))
      (synCsn (Class.cv (nb095AlphaDummy001 D R S_cls E)))]
  rw [Finset.mem_union]
  left
  rw [fv_syn_ccnv (synCdif S_cls (synCid))]
  rw [fv_syn_cdif S_cls (synCid)]
  rw [Finset.mem_union]
  left
  exact hu

theorem nb095_wpp_notmem_2162 (D : Class) (R : Class) (S_cls : Class) (E : Class) :
    (nb095AlphaDummy793 D R S_cls E) ∉ ((synCcnv (synCdif S_cls (synCid)))).fv := by
  simpa only [nb095AlphaDummy793, fv_syn_ccnv, fv_syn_cdif, Finset.mem_union,
    fv_syn_cid, not_or] using
    (And.intro (nb095_focused_notmem_0096 D R S_cls E)
      (nb095_compact_fv_empty_0616 D R S_cls E))

theorem nb095_focused_notmem_0097 (u : Var) (S_cls : Class) (E : Class) :
    (nb095AlphaDummy795 u S_cls E) ∉ S_cls.fv :=
  by
  change
    freshVar
        (((synCin E (synCima (synCcnv (synCdif S_cls (synCid)))
                (synCsn (Class.cv u))))).fv ∪ ((synCin E
              (synCima (synCcnv (synCdif S_cls (synCid))) (synCsn (Class.cv u))))).fv)
        0 ∉
      S_cls.fv
  refine NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0 ?_
  intro supportVariable hu
  rw [Finset.mem_union]
  left
  rw [fv_syn_cin E
      (synCima (synCcnv (synCdif S_cls (synCid))) (synCsn (Class.cv u)))]
  rw [Finset.mem_union]
  right
  rw [fv_syn_cima (synCcnv (synCdif S_cls (synCid))) (synCsn (Class.cv u))]
  rw [Finset.mem_union]
  left
  rw [fv_syn_ccnv (synCdif S_cls (synCid))]
  rw [fv_syn_cdif S_cls (synCid)]
  rw [Finset.mem_union]
  left
  exact hu

theorem nb095_wpp_notmem_2163 (u : Var) (S_cls : Class) (E : Class) :
    (nb095AlphaDummy795 u S_cls E) ∉ ((synCcnv (synCdif S_cls (synCid)))).fv := by
  simpa only [nb095AlphaDummy795, fv_syn_ccnv, fv_syn_cdif, Finset.mem_union,
    fv_syn_cid, not_or] using
    (And.intro (nb095_focused_notmem_0097 u S_cls E) (nb095_compact_fv_empty_0617 u S_cls E))

theorem nb095_focused_notmem_0098 (D : Class) (R : Class) (S_cls : Class) (E : Class) :
    (nb095AlphaDummy797 D R S_cls E) ∉ S_cls.fv :=
  by
  change
    freshVar
        (({(nb095AlphaDummy793 D R S_cls E)} : Finset Var) ∪
            ({(nb095AlphaDummy794 D R S_cls E)} : Finset Var) ∪ ((synWa
              (Wff.classMem (Class.cv (nb095AlphaDummy793 D R S_cls E)) (synCin E
                  (synCima (synCcnv (synCdif S_cls (synCid)))
                    (synCsn (Class.cv (nb095AlphaDummy001 D R S_cls E))))))
              (Wff.classMem (Class.cv (nb095AlphaDummy794 D R S_cls E)) (synCin E
                  (synCima (synCcnv (synCdif S_cls (synCid)))
                    (synCsn (Class.cv (nb095AlphaDummy001 D R S_cls E)))))))).fv)
        0 ∉
      S_cls.fv
  refine NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0 ?_
  intro supportVariable hu
  rw [Finset.mem_union]
  right
  rw [fv_syn_wa
      (Wff.classMem (Class.cv (nb095AlphaDummy793 D R S_cls E)) (synCin E
          (synCima (synCcnv (synCdif S_cls (synCid)))
            (synCsn (Class.cv (nb095AlphaDummy001 D R S_cls E))))))
      (Wff.classMem (Class.cv (nb095AlphaDummy794 D R S_cls E)) (synCin E
          (synCima (synCcnv (synCdif S_cls (synCid)))
            (synCsn (Class.cv (nb095AlphaDummy001 D R S_cls E))))))]
  rw [Finset.mem_union]
  left
  rw [fv_wff_classMem (Class.cv (nb095AlphaDummy793 D R S_cls E))
      (synCin E (synCima (synCcnv (synCdif S_cls (synCid)))
          (synCsn (Class.cv (nb095AlphaDummy001 D R S_cls E)))))]
  rw [Finset.mem_union]
  right
  rw [fv_syn_cin E
      (synCima (synCcnv (synCdif S_cls (synCid)))
        (synCsn (Class.cv (nb095AlphaDummy001 D R S_cls E))))]
  rw [Finset.mem_union]
  right
  rw [fv_syn_cima (synCcnv (synCdif S_cls (synCid)))
      (synCsn (Class.cv (nb095AlphaDummy001 D R S_cls E)))]
  rw [Finset.mem_union]
  left
  rw [fv_syn_ccnv (synCdif S_cls (synCid))]
  rw [fv_syn_cdif S_cls (synCid)]
  rw [Finset.mem_union]
  left
  exact hu

theorem nb095_wpp_notmem_2164 (D : Class) (R : Class) (S_cls : Class) (E : Class) :
    (nb095AlphaDummy797 D R S_cls E) ∉ ((synCcnv (synCdif S_cls (synCid)))).fv := by
  simpa only [nb095AlphaDummy797, fv_syn_ccnv, fv_syn_cdif, Finset.mem_union,
    fv_syn_cid, not_or] using
    (And.intro (nb095_focused_notmem_0098 D R S_cls E)
      (nb095_compact_fv_empty_0618 D R S_cls E))

theorem nb095_focused_notmem_0099 (u : Var) (S_cls : Class) (E : Class) :
    (nb095AlphaDummy798 u S_cls E) ∉ S_cls.fv :=
  by
  change
    freshVar
        (({(nb095AlphaDummy795 u S_cls E)} : Finset Var) ∪
            ({(nb095AlphaDummy796 u S_cls E)} : Finset Var) ∪ ((synWa
              (Wff.classMem (Class.cv (nb095AlphaDummy795 u S_cls E)) (synCin E
                  (synCima (synCcnv (synCdif S_cls (synCid))) (synCsn (Class.cv u)))))
              (Wff.classMem (Class.cv (nb095AlphaDummy796 u S_cls E)) (synCin E
                  (synCima (synCcnv (synCdif S_cls (synCid)))
                    (synCsn (Class.cv u))))))).fv)
        0 ∉
      S_cls.fv
  refine NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0 ?_
  intro supportVariable hu
  rw [Finset.mem_union]
  right
  rw [fv_syn_wa
      (Wff.classMem (Class.cv (nb095AlphaDummy795 u S_cls E)) (synCin E
          (synCima (synCcnv (synCdif S_cls (synCid))) (synCsn (Class.cv u)))))
      (Wff.classMem (Class.cv (nb095AlphaDummy796 u S_cls E)) (synCin E
          (synCima (synCcnv (synCdif S_cls (synCid))) (synCsn (Class.cv u)))))]
  rw [Finset.mem_union]
  left
  rw [fv_wff_classMem (Class.cv (nb095AlphaDummy795 u S_cls E))
      (synCin E (synCima (synCcnv (synCdif S_cls (synCid))) (synCsn (Class.cv u))))]
  rw [Finset.mem_union]
  right
  rw [fv_syn_cin E
      (synCima (synCcnv (synCdif S_cls (synCid))) (synCsn (Class.cv u)))]
  rw [Finset.mem_union]
  right
  rw [fv_syn_cima (synCcnv (synCdif S_cls (synCid))) (synCsn (Class.cv u))]
  rw [Finset.mem_union]
  left
  rw [fv_syn_ccnv (synCdif S_cls (synCid))]
  rw [fv_syn_cdif S_cls (synCid)]
  rw [Finset.mem_union]
  left
  exact hu

theorem nb095_wpp_notmem_2165 (u : Var) (S_cls : Class) (E : Class) :
    (nb095AlphaDummy798 u S_cls E) ∉ ((synCcnv (synCdif S_cls (synCid)))).fv := by
  simpa only [nb095AlphaDummy798, fv_syn_ccnv, fv_syn_cdif, Finset.mem_union,
    fv_syn_cid, not_or] using
    (And.intro (nb095_focused_notmem_0099 u S_cls E) (nb095_compact_fv_empty_0619 u S_cls E))

theorem nb095_wpp_notmem_2166 (D : Class) (R : Class) (S_cls : Class) (E : Class) :
    (nb095AlphaDummy791 D R S_cls E) ∉ ((synCcnv (synCdif S_cls (synCid)))).fv := by
  simpa only [nb095AlphaDummy791, fv_syn_ccnv, fv_syn_cdif, Finset.mem_union,
    fv_syn_cid, not_or] using
    (And.intro (nb095_focused_notmem_0072 D R S_cls E)
      (nb095_compact_fv_empty_0620 D R S_cls E))

theorem nb095_wpp_notmem_2167 (u : Var) (S_cls : Class) (E : Class) :
    (nb095AlphaDummy792 u S_cls E) ∉ ((synCcnv (synCdif S_cls (synCid)))).fv := by
  simpa only [nb095AlphaDummy792, fv_syn_ccnv, fv_syn_cdif, Finset.mem_union,
    fv_syn_cid, not_or] using
    (And.intro (nb095_focused_notmem_0073 u S_cls E) (nb095_compact_fv_empty_0621 u S_cls E))

theorem nb095_wpp_notmem_2168 (D : Class) (R : Class) (S_cls : Class) (E : Class) :
    (nb095AlphaDummy789 D R S_cls E) ∉ ((synCcnv (synCdif S_cls (synCid)))).fv := by
  simpa only [nb095AlphaDummy789, fv_syn_ccnv, fv_syn_cdif, Finset.mem_union,
    fv_syn_cid, not_or] using
    (And.intro (nb095_focused_notmem_0074 D R S_cls E)
      (nb095_compact_fv_empty_0622 D R S_cls E))

theorem nb095_wpp_notmem_2169 (u : Var) (S_cls : Class) (E : Class) :
    (nb095AlphaDummy790 u S_cls E) ∉ ((synCcnv (synCdif S_cls (synCid)))).fv := by
  simpa only [nb095AlphaDummy790, fv_syn_ccnv, fv_syn_cdif, Finset.mem_union,
    fv_syn_cid, not_or] using
    (And.intro (nb095_focused_notmem_0075 u S_cls E) (nb095_compact_fv_empty_0623 u S_cls E))

theorem nb095_wpp_notmem_2170 (D : Class) (R : Class) (S_cls : Class) (E : Class) :
    (nb095AlphaDummy004 D R S_cls E) ∉ ((synCcnv (synCdif S_cls (synCid)))).fv := by
  simpa only [nb095AlphaDummy004, fv_syn_ccnv, fv_syn_cdif, Finset.mem_union,
    fv_syn_cid, not_or] using
    (And.intro (nb095_focused_notmem_0076 D R S_cls E)
      (nb095_compact_fv_empty_0436 D R S_cls E))

theorem nb095_wpp_notmem_2171 (x : Var) (u : Var) (D : Class) (R : Class) (S_cls : Class)
    (f : Var) (E : Class) :
    (nb095AlphaDummy006 x u D R S_cls f E) ∉
      ((synCcnv (synCdif S_cls (synCid)))).fv :=
  by
  simpa only [nb095AlphaDummy006, fv_syn_ccnv, fv_syn_cdif, Finset.mem_union,
    fv_syn_cid, not_or] using
    (And.intro (nb095_focused_notmem_0077 x u D R S_cls f E)
      (nb095_compact_fv_empty_0437 x u D R S_cls f E))

theorem nb095_wpp_notmem_2172 (D : Class) (R : Class) (S_cls : Class) (E : Class) :
    (nb095AlphaDummy003 D R S_cls E) ∉ ((synCcnv (synCdif S_cls (synCid)))).fv := by
  simpa only [nb095AlphaDummy003, fv_syn_ccnv, fv_syn_cdif, Finset.mem_union,
    fv_syn_cid, not_or] using
    (And.intro (nb095_focused_notmem_0078 D R S_cls E)
      (nb095_compact_fv_empty_0434 D R S_cls E))

theorem nb095_wpp_notmem_2173 (x : Var) (u : Var) (D : Class) (R : Class) (S_cls : Class)
    (f : Var) (E : Class) :
    (nb095AlphaDummy005 x u D R S_cls f E) ∉
      ((synCcnv (synCdif S_cls (synCid)))).fv :=
  by
  simpa only [nb095AlphaDummy005, fv_syn_ccnv, fv_syn_cdif, Finset.mem_union,
    fv_syn_cid, not_or] using
    (And.intro (nb095_focused_notmem_0079 x u D R S_cls f E)
      (nb095_compact_fv_empty_0435 x u D R S_cls f E))

theorem nb095_compact_envfresh_0344 (x : Var) (u : Var) (D : Class) (R : Class)
    (S_cls : Class) (f : Var) (E : Class) (dv_S_f : f ∉ S_cls.fv) (dv_S_u : u ∉ S_cls.fv)
    (dv_S_x : x ∉ S_cls.fv) :
    TEnvFresh
      [((nb095AlphaDummy340 D R S_cls E), (nb095AlphaDummy342 u S_cls)),
        ((nb095AlphaDummy339 D R S_cls E), (nb095AlphaDummy341 u S_cls)),
        ((nb095AlphaDummy337 D R S_cls E), (nb095AlphaDummy338 u S_cls E)),
        ((nb095AlphaDummy335 D R S_cls E), (nb095AlphaDummy336 u S_cls E)),
        ((nb095AlphaDummy794 D R S_cls E), (nb095AlphaDummy796 u S_cls E)),
        ((nb095AlphaDummy793 D R S_cls E), (nb095AlphaDummy795 u S_cls E)),
        ((nb095AlphaDummy797 D R S_cls E), (nb095AlphaDummy798 u S_cls E)),
        ((nb095AlphaDummy791 D R S_cls E), (nb095AlphaDummy792 u S_cls E)),
        ((nb095AlphaDummy789 D R S_cls E), (nb095AlphaDummy790 u S_cls E)),
        ((nb095AlphaDummy004 D R S_cls E), (nb095AlphaDummy006 x u D R S_cls f E)),
        ((nb095AlphaDummy003 D R S_cls E), (nb095AlphaDummy005 x u D R S_cls f E)),
        ((nb095AlphaDummy001 D R S_cls E), u),
        ((nb095AlphaDummy002 D R S_cls E), x),
        ((nb095AlphaDummy000 D R S_cls E), f)]
      ((synCcnv (synCdif S_cls (synCid)))).fv :=
  by
  exact
    (TEnvFresh.consFresh (nb095AlphaDummy340 D R S_cls E)
      (nb095AlphaDummy342 u S_cls) (nb095_wpp_notmem_0988 D R S_cls E)
      (nb095_wpp_notmem_0989 u S_cls) (TEnvFresh.consFresh (nb095AlphaDummy339 D R S_cls E)
        (nb095AlphaDummy341 u S_cls) (nb095_wpp_notmem_0990 D R S_cls E)
        (nb095_wpp_notmem_0991 u S_cls) (TEnvFresh.consFresh (nb095AlphaDummy337 D R S_cls E)
          (nb095AlphaDummy338 u S_cls E) (nb095_wpp_notmem_0992 D R S_cls E)
          (nb095_wpp_notmem_0993 u S_cls E)
          (TEnvFresh.consFresh (nb095AlphaDummy335 D R S_cls E)
            (nb095AlphaDummy336 u S_cls E) (nb095_wpp_notmem_0994 D R S_cls E)
            (nb095_wpp_notmem_0995 u S_cls E)
            (TEnvFresh.consFresh (nb095AlphaDummy794 D R S_cls E)
              (nb095AlphaDummy796 u S_cls E) (nb095_wpp_notmem_2160 D R S_cls E)
              (nb095_wpp_notmem_2161 u S_cls E)
              (TEnvFresh.consFresh (nb095AlphaDummy793 D R S_cls E)
                (nb095AlphaDummy795 u S_cls E) (nb095_wpp_notmem_2162 D R S_cls E)
                (nb095_wpp_notmem_2163 u S_cls E)
                (TEnvFresh.consFresh (nb095AlphaDummy797 D R S_cls E)
                  (nb095AlphaDummy798 u S_cls E) (nb095_wpp_notmem_2164 D R S_cls E)
                  (nb095_wpp_notmem_2165 u S_cls E)
                  (TEnvFresh.consFresh (nb095AlphaDummy791 D R S_cls E)
                    (nb095AlphaDummy792 u S_cls E) (nb095_wpp_notmem_2166 D R S_cls E)
                    (nb095_wpp_notmem_2167 u S_cls E)
                    (TEnvFresh.consFresh (nb095AlphaDummy789 D R S_cls E)
                      (nb095AlphaDummy790 u S_cls E) (nb095_wpp_notmem_2168 D R S_cls E)
                      (nb095_wpp_notmem_2169 u S_cls E)
                      (TEnvFresh.consFresh (nb095AlphaDummy004 D R S_cls E)
                        (nb095AlphaDummy006 x u D R S_cls f E)
                        (nb095_wpp_notmem_2170 D R S_cls E)
                        (nb095_wpp_notmem_2171 x u D R S_cls f E)
                        (TEnvFresh.consFresh (nb095AlphaDummy003 D R S_cls E)
                          (nb095AlphaDummy005 x u D R S_cls f E)
                          (nb095_wpp_notmem_2172 D R S_cls E)
                          (nb095_wpp_notmem_2173 x u D R S_cls f E)
                          (TEnvFresh.consFresh (nb095AlphaDummy001 D R S_cls E) u
                            (nb095_wpp_notmem_1000 D R S_cls E)
                            (nb095_wpp_notmem_1001 u S_cls dv_S_u)
                            (TEnvFresh.consFresh (nb095AlphaDummy002 D R S_cls E) x
                              (nb095_wpp_notmem_1002 D R S_cls E)
                              (nb095_wpp_notmem_1003 x S_cls dv_S_x)
                              (TEnvFresh.consFresh (nb095AlphaDummy000 D R S_cls E) f
                                (nb095_wpp_notmem_1004 D R S_cls E)
                                (nb095_wpp_notmem_1005 S_cls f dv_S_f) (TEnvFresh.nil ((synCcnv
                                      (synCdif S_cls (synCid)))).fv)))))))))))))))


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
