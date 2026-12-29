/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NominalAlphaTransport
public import LeanPool.NFWeakPartition.WPPCompactSyntaxFVExplicitPart010
public import LeanPool.NFWeakPartition.FocusedFVPaths

/-! NF weak partition development: NominalAlphaRepairedBase001035Proj1Reflected001. -/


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

/-! Shared variables, support facts, and alpha certificates for `nominalDfProj1`. -/


namespace Proj1Alpha

/-- Bound variable `alphaDummy000` used by `nominalDfProj1`. -/
@[expose]
noncomputable def alphaDummy000 (A : Class) : Var :=
  (freshVar ((A).fv) 0)

/-- Bound variable `alphaDummy001` used by `nominalDfProj1`. -/
@[expose]
noncomputable def alphaDummy001 (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy000 A))).fv) 0)

/-- Bound variable `alphaDummy002` used by `nominalDfProj1`. -/
@[expose]
noncomputable def alphaDummy002 (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy000 A))).fv) 1)

/-- Bound variable `alphaDummy003` used by `nominalDfProj1`. -/
@[expose]
noncomputable def alphaDummy003 (x : Var) : Var :=
  (freshVar (((Class.cv x)).fv) 0)

/-- Bound variable `alphaDummy004` used by `nominalDfProj1`. -/
@[expose]
noncomputable def alphaDummy004 (x : Var) : Var :=
  (freshVar (((Class.cv x)).fv) 1)

/-- Bound variable `alphaDummy005` used by `nominalDfProj1`. -/
@[expose]
noncomputable def alphaDummy005 (A : Class) : Var :=
  (freshVar (((Wff.classMem (Class.cv (alphaDummy001 A)) (synCnnc))).fv ∪
    ((synCplc (Class.cv (alphaDummy001 A)) (synC1c))).fv ∪ ((Class.cv (alphaDummy001 A))).fv) 0)

/-- Bound variable `alphaDummy006` used by `nominalDfProj1`. -/
@[expose]
noncomputable def alphaDummy006 (x : Var) : Var :=
  (freshVar (((Wff.classMem (Class.cv (alphaDummy003 x)) (synCnnc))).fv ∪
    ((synCplc (Class.cv (alphaDummy003 x)) (synC1c))).fv ∪ ((Class.cv (alphaDummy003 x))).fv) 0)

/-- Bound variable `alphaDummy007` used by `nominalDfProj1`. -/
@[expose]
noncomputable def alphaDummy007 (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy001 A))).fv ∪ ((synC1c)).fv) 0)

/-- Bound variable `alphaDummy008` used by `nominalDfProj1`. -/
@[expose]
noncomputable def alphaDummy008 (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy001 A))).fv ∪ ((synC1c)).fv) 1)

/-- Bound variable `alphaDummy009` used by `nominalDfProj1`. -/
@[expose]
noncomputable def alphaDummy009 (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy001 A))).fv ∪ ((synC1c)).fv) 2)

/-- Bound variable `alphaDummy010` used by `nominalDfProj1`. -/
@[expose]
noncomputable def alphaDummy010 (x : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy003 x))).fv ∪ ((synC1c)).fv) 0)

/-- Bound variable `alphaDummy011` used by `nominalDfProj1`. -/
@[expose]
noncomputable def alphaDummy011 (x : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy003 x))).fv ∪ ((synC1c)).fv) 1)

/-- Bound variable `alphaDummy012` used by `nominalDfProj1`. -/
@[expose]
noncomputable def alphaDummy012 (x : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy003 x))).fv ∪ ((synC1c)).fv) 2)

/-- Bound variable `alphaDummy013` used by `nominalDfProj1`. -/
@[expose]
noncomputable def alphaDummy013 (A : Class) : Var :=
  (freshVar (((synCnin (Class.cv (alphaDummy008 A)) (Class.cv (alphaDummy009 A)))).fv ∪
    ((synCnin (Class.cv (alphaDummy008 A)) (Class.cv (alphaDummy009 A)))).fv) 0)

/-- Bound variable `alphaDummy014` used by `nominalDfProj1`. -/
@[expose]
noncomputable def alphaDummy014 (x : Var) : Var :=
  (freshVar (((synCnin (Class.cv (alphaDummy011 x)) (Class.cv (alphaDummy012 x)))).fv ∪
    ((synCnin (Class.cv (alphaDummy011 x)) (Class.cv (alphaDummy012 x)))).fv) 0)

/-- Bound variable `alphaDummy015` used by `nominalDfProj1`. -/
@[expose]
noncomputable def alphaDummy015 (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy008 A))).fv ∪ ((Class.cv (alphaDummy009 A))).fv) 0)

/-- Bound variable `alphaDummy016` used by `nominalDfProj1`. -/
@[expose]
noncomputable def alphaDummy016 (x : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy011 x))).fv ∪ ((Class.cv (alphaDummy012 x))).fv) 0)

/-- Bound variable `alphaDummy017` used by `nominalDfProj1`. -/
@[expose]
noncomputable def alphaDummy017 (A : Class) : Var :=
  (freshVar (((synCcompl (Class.cv (alphaDummy008 A)))).fv ∪
    ((synCcompl (Class.cv (alphaDummy009 A)))).fv) 0)

/-- Bound variable `alphaDummy018` used by `nominalDfProj1`. -/
@[expose]
noncomputable def alphaDummy018 (x : Var) : Var :=
  (freshVar (((synCcompl (Class.cv (alphaDummy011 x)))).fv ∪
    ((synCcompl (Class.cv (alphaDummy012 x)))).fv) 0)

/-- Bound variable `alphaDummy019` used by `nominalDfProj1`. -/
@[expose]
noncomputable def alphaDummy019 (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy008 A))).fv ∪ ((Class.cv (alphaDummy008 A))).fv) 0)

/-- Bound variable `alphaDummy020` used by `nominalDfProj1`. -/
@[expose]
noncomputable def alphaDummy020 (x : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy011 x))).fv ∪ ((Class.cv (alphaDummy011 x))).fv) 0)

/-- Bound variable `alphaDummy021` used by `nominalDfProj1`. -/
@[expose]
noncomputable def alphaDummy021 (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy009 A))).fv ∪ ((Class.cv (alphaDummy009 A))).fv) 0)

/-- Bound variable `alphaDummy022` used by `nominalDfProj1`. -/
@[expose]
noncomputable def alphaDummy022 (x : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy012 x))).fv ∪ ((Class.cv (alphaDummy012 x))).fv) 0)

theorem fresh_030 (A : Class) : (alphaDummy000 A) ∉ ((A).fv) := by
  exact freshVar_not_mem ((A).fv) 0

theorem support_mem_0000 (A : Class) : (alphaDummy000 A) ∈ (((Class.cv (alphaDummy000 A))).fv) := by
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0001 (x : Var) : x ∈ (((Class.cv x)).fv) := by
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0002 (A : Class) :
    (alphaDummy001 A) ∈ (((Wff.classMem (Class.cv (alphaDummy001 A)) (synCnnc))).fv ∪
      ((synCplc (Class.cv (alphaDummy001 A)) (synC1c))).fv ∪ ((Class.cv (alphaDummy001 A))).fv) :=
  by
  with_reducible rw [Finset.mem_union]
  left
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_wff_classMem]
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0003 (x : Var) :
    (alphaDummy003 x) ∈ (((Wff.classMem (Class.cv (alphaDummy003 x)) (synCnnc))).fv ∪
      ((synCplc (Class.cv (alphaDummy003 x)) (synC1c))).fv ∪ ((Class.cv (alphaDummy003 x))).fv) :=
  by
  with_reducible rw [Finset.mem_union]
  left
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_wff_classMem]
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0004 (A : Class) :
    (alphaDummy001 A) ∈ (((Class.cv (alphaDummy001 A))).fv ∪ ((synC1c)).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0005 (x : Var) :
    (alphaDummy003 x) ∈ (((Class.cv (alphaDummy003 x))).fv ∪ ((synC1c)).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0006 (A : Class) :
    (alphaDummy008 A) ∈ (((synCnin (Class.cv (alphaDummy008 A)) (Class.cv (alphaDummy009 A)))).fv ∪
      ((synCnin (Class.cv (alphaDummy008 A)) (Class.cv (alphaDummy009 A)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_cnin]
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0007 (x : Var) :
    (alphaDummy011 x) ∈ (((synCnin (Class.cv (alphaDummy011 x)) (Class.cv (alphaDummy012 x)))).fv ∪
      ((synCnin (Class.cv (alphaDummy011 x)) (Class.cv (alphaDummy012 x)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_cnin]
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0008 (A : Class) :
    (alphaDummy008 A) ∈ (((Class.cv (alphaDummy008 A))).fv ∪ ((Class.cv (alphaDummy009 A))).fv) :=
  by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0009 (x : Var) :
    (alphaDummy011 x) ∈ (((Class.cv (alphaDummy011 x))).fv ∪ ((Class.cv (alphaDummy012 x))).fv) :=
  by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0010 (A : Class) :
    (alphaDummy009 A) ∈ (((synCnin (Class.cv (alphaDummy008 A)) (Class.cv (alphaDummy009 A)))).fv ∪
      ((synCnin (Class.cv (alphaDummy008 A)) (Class.cv (alphaDummy009 A)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_cnin]
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0011 (x : Var) :
    (alphaDummy012 x) ∈ (((synCnin (Class.cv (alphaDummy011 x)) (Class.cv (alphaDummy012 x)))).fv ∪
      ((synCnin (Class.cv (alphaDummy011 x)) (Class.cv (alphaDummy012 x)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_cnin]
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0012 (A : Class) :
    (alphaDummy009 A) ∈ (((Class.cv (alphaDummy008 A))).fv ∪ ((Class.cv (alphaDummy009 A))).fv) :=
  by
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0013 (x : Var) :
    (alphaDummy012 x) ∈ (((Class.cv (alphaDummy011 x))).fv ∪ ((Class.cv (alphaDummy012 x))).fv) :=
  by
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0014 (A : Class) :
    (alphaDummy008 A) ∈ (((synCcompl (Class.cv (alphaDummy008 A)))).fv ∪
      ((synCcompl (Class.cv (alphaDummy009 A)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_ccompl]
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0015 (x : Var) :
    (alphaDummy011 x) ∈ (((synCcompl (Class.cv (alphaDummy011 x)))).fv ∪
      ((synCcompl (Class.cv (alphaDummy012 x)))).fv) := by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_syn_ccompl]
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0016 (A : Class) :
    (alphaDummy008 A) ∈ (((Class.cv (alphaDummy008 A))).fv ∪ ((Class.cv (alphaDummy008 A))).fv) :=
  by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0017 (x : Var) :
    (alphaDummy011 x) ∈ (((Class.cv (alphaDummy011 x))).fv ∪ ((Class.cv (alphaDummy011 x))).fv) :=
  by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0018 (A : Class) :
    (alphaDummy009 A) ∈ (((synCcompl (Class.cv (alphaDummy008 A)))).fv ∪
      ((synCcompl (Class.cv (alphaDummy009 A)))).fv) := by
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_syn_ccompl]
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0019 (x : Var) :
    (alphaDummy012 x) ∈ (((synCcompl (Class.cv (alphaDummy011 x)))).fv ∪
      ((synCcompl (Class.cv (alphaDummy012 x)))).fv) := by
  with_reducible rw [Finset.mem_union]
  right
  rw [fv_syn_ccompl]
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0020 (A : Class) :
    (alphaDummy009 A) ∈ (((Class.cv (alphaDummy009 A))).fv ∪ ((Class.cv (alphaDummy009 A))).fv) :=
  by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem support_mem_0021 (x : Var) :
    (alphaDummy012 x) ∈ (((Class.cv (alphaDummy012 x))).fv ∪ ((Class.cv (alphaDummy012 x))).fv) :=
  by
  with_reducible rw [Finset.mem_union]
  left
  rw [fv_class_cv]
  exact Finset.mem_singleton_self _

theorem wpp_notmem_0000 (A : Class) : (alphaDummy000 A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0001 (x : Var) : x ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0002 (A : Class) : (alphaDummy002 A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0003 (x : Var) : (alphaDummy004 x) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0004 (A : Class) : (alphaDummy001 A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0005 (x : Var) : (alphaDummy003 x) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0006 (A : Class) : (alphaDummy005 A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0007 (x : Var) : (alphaDummy006 x) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0008 (A : Class) : (alphaDummy007 A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0009 (x : Var) : (alphaDummy010 x) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0010 (A : Class) : (alphaDummy008 A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0011 (x : Var) : (alphaDummy011 x) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0012 (A : Class) : (alphaDummy009 A) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

theorem wpp_notmem_0013 (x : Var) : (alphaDummy012 x) ∉ ((synC1c)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c1c) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0000` used by `nominalDfProj1`. -/
@[expose]
noncomputable def wppRefl0000 (x : Var) (A : Class) :
    TReflOn [((alphaDummy009 A), (alphaDummy012 x)), ((alphaDummy008 A), (alphaDummy011 x)),
      ((alphaDummy007 A), (alphaDummy010 x)), ((alphaDummy005 A), (alphaDummy006 x)),
      ((alphaDummy001 A), (alphaDummy003 x)), ((alphaDummy002 A), (alphaDummy004 x)),
      ((alphaDummy000 A), x)] ((synC1c)).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0012 A)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0013 x)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0010 A)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0011 x)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0008 A)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0009 x)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0006 A)) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0007 x)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0004 A)) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0005 x)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => ((wpp_notmem_0002 A)) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0003 x)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => ((wpp_notmem_0000 A)) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0001 x)) (h_eq ▸ hu))
                  (TAlphaVar.free (by simp) (by simp)))))))))

theorem wpp_notmem_0014 (A : Class) : (alphaDummy000 A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0015 (x : Var) : x ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0016 (A : Class) : (alphaDummy002 A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0017 (x : Var) : (alphaDummy004 x) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0018 (A : Class) : (alphaDummy001 A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0019 (x : Var) : (alphaDummy003 x) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0020 (A : Class) : (alphaDummy005 A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0021 (x : Var) : (alphaDummy006 x) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0022 (A : Class) : (alphaDummy007 A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0023 (x : Var) : (alphaDummy010 x) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0024 (A : Class) : (alphaDummy008 A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0025 (x : Var) : (alphaDummy011 x) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0026 (A : Class) : (alphaDummy009 A) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

theorem wpp_notmem_0027 (x : Var) : (alphaDummy012 x) ∉ ((synC0)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_c0) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0001` used by `nominalDfProj1`. -/
@[expose]
noncomputable def wppRefl0001 (x : Var) (A : Class) :
    TReflOn [((alphaDummy009 A), (alphaDummy012 x)), ((alphaDummy008 A), (alphaDummy011 x)),
      ((alphaDummy007 A), (alphaDummy010 x)), ((alphaDummy005 A), (alphaDummy006 x)),
      ((alphaDummy001 A), (alphaDummy003 x)), ((alphaDummy002 A), (alphaDummy004 x)),
      ((alphaDummy000 A), x)] ((synC0)).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0026 A)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0027 x)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0024 A)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0025 x)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0022 A)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0023 x)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0020 A)) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0021 x)) (h_eq ▸ hu))
            (TAlphaVar.there (fun h_eq => ((wpp_notmem_0018 A)) (h_eq ▸ hu))
              (fun h_eq => ((wpp_notmem_0019 x)) (h_eq ▸ hu))
              (TAlphaVar.there (fun h_eq => ((wpp_notmem_0016 A)) (h_eq ▸ hu))
                (fun h_eq => ((wpp_notmem_0017 x)) (h_eq ▸ hu))
                (TAlphaVar.there (fun h_eq => ((wpp_notmem_0014 A)) (h_eq ▸ hu))
                  (fun h_eq => ((wpp_notmem_0015 x)) (h_eq ▸ hu))
                  (TAlphaVar.free (by simp) (by simp)))))))))

/-- Alpha certificate `splitAlpha0000` used by `nominalDfProj1`. -/
@[expose]
noncomputable def splitAlpha0000 (x : Var) (A : Class) :
    TAlphaWff [((alphaDummy009 A), (alphaDummy012 x)), ((alphaDummy008 A), (alphaDummy011 x)),
      ((alphaDummy007 A), (alphaDummy010 x)), ((alphaDummy005 A), (alphaDummy006 x)),
      ((alphaDummy001 A), (alphaDummy003 x)), ((alphaDummy002 A), (alphaDummy004 x)),
      ((alphaDummy000 A), x)] (Wff.imp (Wff.classEq (synCin (Class.cv (alphaDummy008 A))
      (Class.cv (alphaDummy009 A))) (synC0)) (Wff.neg (Wff.classEq (Class.cv (alphaDummy007 A))
      (synCun (Class.cv (alphaDummy008 A)) (Class.cv (alphaDummy009 A))))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (alphaDummy011 x)) (Class.cv (alphaDummy012 x)))
      (synC0)) (Wff.neg (Wff.classEq (Class.cv (alphaDummy010 x))
      (synCun (Class.cv (alphaDummy011 x)) (Class.cv (alphaDummy012 x)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0008 A) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0009 x) 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0006 A) 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0007 x) 0)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (alphaDummy001 A))).fv ∪ ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (alphaDummy003 x))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0012 A) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 x) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0010 A) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0011 x) 0)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.neg <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy001 A))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy003 x))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy001 A))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy003 x))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0016 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0017 x) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0014 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0015 x) 0)) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (alphaDummy001 A))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (alphaDummy003 x))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0020 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0021 x) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0018 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0019 x) 0)) <| TAlphaVar.here _ _ _

theorem wpp_notmem_0028 (A : Class) : (alphaDummy000 A) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0029 (x : Var) : x ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0030 (A : Class) : (alphaDummy002 A) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0031 (x : Var) : (alphaDummy004 x) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0032 (A : Class) : (alphaDummy001 A) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0033 (x : Var) : (alphaDummy003 x) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0034 (A : Class) : (alphaDummy005 A) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

theorem wpp_notmem_0035 (x : Var) : (alphaDummy006 x) ∉ ((synCnnc)).fv := by
  exact (fun h_mem => ((fun h_mem => (by simp at h_mem))) ((fv_syn_cnnc) ▸ h_mem))

/-- Reflexivity certificate `wpp_refl_0002` used by `nominalDfProj1`. -/
@[expose]
noncomputable def wppRefl0002 (x : Var) (A : Class) :
    TReflOn [((alphaDummy005 A), (alphaDummy006 x)), ((alphaDummy001 A), (alphaDummy003 x)),
      ((alphaDummy002 A), (alphaDummy004 x)), ((alphaDummy000 A), x)] ((synCnnc)).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0034 A)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0035 x)) (h_eq ▸ hu))
      (TAlphaVar.there (fun h_eq => ((wpp_notmem_0032 A)) (h_eq ▸ hu))
        (fun h_eq => ((wpp_notmem_0033 x)) (h_eq ▸ hu))
        (TAlphaVar.there (fun h_eq => ((wpp_notmem_0030 A)) (h_eq ▸ hu))
          (fun h_eq => ((wpp_notmem_0031 x)) (h_eq ▸ hu))
          (TAlphaVar.there (fun h_eq => ((wpp_notmem_0028 A)) (h_eq ▸ hu))
            (fun h_eq => ((wpp_notmem_0029 x)) (h_eq ▸ hu))
            (TAlphaVar.free (by simp) (by simp))))))

theorem focused_notmem_0000 (A : Class) : (alphaDummy000 A) ∉ A.fv := by
  change freshVar ((A).fv) 0 ∉ A.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0
      (fun u hu => hu)

theorem wpp_notmem_0036 (A : Class) : (alphaDummy000 A) ∉ (A).fv := by
  exact (focused_notmem_0000 A)

theorem wpp_notmem_0037 (x : Var) (A : Class) (dv_A_x : x ∉ A.fv) : x ∉ (A).fv := by
  exact dv_A_x

/-- Reflexivity certificate `wpp_refl_0003` used by `nominalDfProj1`. -/
@[expose]
noncomputable def wppRefl0003 (x : Var) (A : Class) (dv_A_x : x ∉ A.fv) :
    TReflOn [((alphaDummy000 A), x)] (A).fv := by
  intro u hu
  exact
    (TAlphaVar.there (fun h_eq => ((wpp_notmem_0036 A)) (h_eq ▸ hu))
      (fun h_eq => ((wpp_notmem_0037 x A dv_A_x)) (h_eq ▸ hu)) (TAlphaVar.free (by simp) (by simp)))

end Proj1Alpha

open Proj1Alpha

/-- Checked nominal proof certificate identified upstream as `nominal_df_proj1`. -/
@[expose]
noncomputable def nominalDfProj1 (x : Var) (A : Class) (dv_A_x : x ∉ A.fv) :
    Nominal.NPrf (.classEq (synCproj1 A) (.cab x (.classMem (synCphi (.cv x)) A))) :=
  by
  exact Nominal.alphaClassEq <| TAlphaClass.cab <| TAlphaWff.classMem
      (TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
          (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
            TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0000 A) 0))
              (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0001 x) 0)) <| TAlphaVar.there
              (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0000 A) 1))
              (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0001 x) 1)) <| TAlphaVar.here _ _ _) <|
        TAlphaWff.classEq
          (TAlphaClass.cv <| TAlphaVar.there
              (freshVar_injective (((Class.cv (alphaDummy000 A))).fv) (by decide))
              (freshVar_injective (((Class.cv x)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
        TAlphaClass.cab <| TAlphaWff.imp
          (TAlphaWff.neg <| TAlphaWff.conj
              (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                TAlphaWff.ex <| TAlphaWff.conj
                  (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                    TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0004 A) 1))
                      (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0005 x) 1)) <| TAlphaVar.there
                      (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0004 A) 0))
                      (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0005 x) 0)) <| TAlphaVar.there
                      (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0002 A) 0))
                      (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0003 x) 0)) <|
                    TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
                  (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                    TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <|
                TAlphaWff.neg (splitAlpha0000 x A)) <| TAlphaWff.classMem
              (TAlphaClass.cv <| TAlphaVar.there
                  (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0002 A) 0))
                  (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0003 x) 0)) <|
                TAlphaVar.here _ _ _) <|
            TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
          (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
            TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0002 A) 0))
              (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0003 x) 0)) <| TAlphaVar.here _ _ _) <|
        TAlphaWff.neg <| TAlphaWff.classMem
          (TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0002 A) 0))
              (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0003 x) 0)) <| TAlphaVar.here _ _ _) <|
        TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <|
    TAlphaClass.reflOfReflOn [((alphaDummy000 A), x)] A (wppRefl0003 x A dv_A_x)

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
