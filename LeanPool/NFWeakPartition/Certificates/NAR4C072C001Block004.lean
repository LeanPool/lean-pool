/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C072C001Block003

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C072C001Part014`. -/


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

theorem nb072_alphaDummy_125_ne_158 (A B R S_cls H : Class) :
    (nb072AlphaDummy125 A B R S_cls H) ≠ (nb072AlphaDummy158 A B R S_cls H) := by
  unfold nb072AlphaDummy158
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb072_support_mem_0160 A B R S_cls H) 0)

theorem nb072_alphaDummy_127_ne_159 (y : Var) (H : Class) :
    (nb072AlphaDummy127 y H) ≠ (nb072AlphaDummy159 y H) := by
  unfold nb072AlphaDummy159
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb072_support_mem_0161 y H) 0)

theorem nb072_alphaDummy_125_ne_156 (A B R S_cls H : Class) :
    (nb072AlphaDummy125 A B R S_cls H) ≠ (nb072AlphaDummy156 A B R S_cls H) := by
  unfold nb072AlphaDummy156
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb072_support_mem_0158 A B R S_cls H) 0)

theorem nb072_alphaDummy_127_ne_157 (y : Var) (H : Class) :
    (nb072AlphaDummy127 y H) ≠ (nb072AlphaDummy157 y H) := by
  unfold nb072AlphaDummy157
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb072_support_mem_0159 y H) 0)

/-- Checked nominal proof certificate identified upstream as `nb072_split_alpha_0005`. -/
@[expose]
noncomputable def nb072SplitAlpha0005 (x : Var) (y : Var) (A : Class) (B : Class)
    (R : Class) (S_cls : Class) (H : Class) :
    TAlphaWff
      [((nb072AlphaDummy158 A B R S_cls H), (nb072AlphaDummy159 y H)),
        ((nb072AlphaDummy156 A B R S_cls H), (nb072AlphaDummy157 y H)),
        ((nb072AlphaDummy125 A B R S_cls H), (nb072AlphaDummy127 y H)),
        ((nb072AlphaDummy124 A B R S_cls H), (nb072AlphaDummy126 y H)),
        ((nb072AlphaDummy154 A B R S_cls H), (nb072AlphaDummy155 y H)),
        ((nb072AlphaDummy128 A B R S_cls H), (nb072AlphaDummy129 y H)),
        ((nb072AlphaDummy116 A B R S_cls H), (nb072AlphaDummy117 y H)),
        ((nb072AlphaDummy118 A B R S_cls H), (nb072AlphaDummy119 y H)),
        ((nb072AlphaDummy121 A B R S_cls H), (nb072AlphaDummy123 y H)),
        ((nb072AlphaDummy120 A B R S_cls H), (nb072AlphaDummy122 y H)),
        ((nb072AlphaDummy039 A B R S_cls H), (nb072AlphaDummy041 x y H)),
        ((nb072AlphaDummy038 A B R S_cls H), (nb072AlphaDummy040 x y H)),
        ((nb072AlphaDummy114 A B R S_cls H), (nb072AlphaDummy115 x y H)),
        ((nb072AlphaDummy042 A B R S_cls H), (nb072AlphaDummy043 x y H)),
        ((nb072AlphaDummy001 A B R S_cls H), y),
        ((nb072AlphaDummy000 A B R S_cls H), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb072AlphaDummy158 A B R S_cls H))
          (synCphi (Class.cv (nb072AlphaDummy125 A B R S_cls H)))) (Wff.neg
          (Wff.classMem (Class.cv (nb072AlphaDummy158 A B R S_cls H))
            (synCphi (Class.cv (nb072AlphaDummy125 A B R S_cls H))))))
      (Wff.imp (Wff.classMem (Class.cv (nb072AlphaDummy159 y H))
          (synCphi (Class.cv (nb072AlphaDummy127 y H)))) (Wff.neg
          (Wff.classMem (Class.cv (nb072AlphaDummy159 y H))
            (synCphi (Class.cv (nb072AlphaDummy127 y H)))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (nb072_alphaDummy_125_ne_132 A B R S_cls H) (nb072_alphaDummy_127_ne_134 y H) <|
      TAlphaVar.there (nb072_alphaDummy_125_ne_133 A B R S_cls H)
        (nb072_alphaDummy_127_ne_135 y H) <| TAlphaVar.there
        (nb072_alphaDummy_125_ne_158 A B R S_cls H) (nb072_alphaDummy_127_ne_159 y H) <|
      TAlphaVar.there (nb072_alphaDummy_125_ne_156 A B R S_cls H)
        (nb072_alphaDummy_127_ne_157 y H) <| TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb072AlphaDummy125 A B R S_cls H))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb072AlphaDummy127 y H))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb072_alphaDummy_132_ne_139 A B R S_cls H)
                (nb072_alphaDummy_134_ne_142 y H) <| TAlphaVar.there
                (nb072_alphaDummy_132_ne_138 A B R S_cls H) (nb072_alphaDummy_134_ne_141 y H) <|
              TAlphaVar.there (nb072_alphaDummy_132_ne_136 A B R S_cls H)
                (nb072_alphaDummy_134_ne_137 y H) <| TAlphaVar.here _ _ _) <| TAlphaWff.ex <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb072_alphaDummy_139_ne_146 A B R S_cls H)
                        (nb072_alphaDummy_142_ne_147 y H) <| TAlphaVar.there
                        (nb072_alphaDummy_139_ne_144 A B R S_cls H)
                        (nb072_alphaDummy_142_ne_145 y H) <| TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb072AlphaDummy132 A B R S_cls H))).fv ∪
                            ((synC1c)).fv) (by decide))
                        (freshVar_injective (((Class.cv (nb072AlphaDummy134 y H))).fv ∪
                            ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb072_alphaDummy_140_ne_146 A B R S_cls H)
                    (nb072_alphaDummy_143_ne_147 y H) <| TAlphaVar.there
                    (nb072_alphaDummy_140_ne_144 A B R S_cls H) (nb072_alphaDummy_143_ne_145 y H) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb072AlphaDummy132 A B R S_cls H))).fv ∪
                    ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (nb072AlphaDummy134 y H))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb072AlphaDummy132 A B R S_cls H))).fv ∪
                    ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (nb072AlphaDummy134 y H))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb072_alphaDummy_139_ne_150 A B R S_cls H)
                (nb072_alphaDummy_142_ne_151 y H) <| TAlphaVar.there
                (nb072_alphaDummy_139_ne_148 A B R S_cls H) (nb072_alphaDummy_142_ne_149 y H) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb072AlphaDummy132 A B R S_cls H))).fv ∪
                    ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (nb072AlphaDummy134 y H))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb072_alphaDummy_140_ne_152 A B R S_cls H)
            (nb072_alphaDummy_143_ne_153 y H) <| TAlphaVar.there
            (nb072_alphaDummy_140_ne_148 A B R S_cls H) (nb072_alphaDummy_143_ne_149 y H) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <| TAlphaVar.there (nb072_alphaDummy_132_ne_136 A B R S_cls H)
            (nb072_alphaDummy_134_ne_137 y H) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (nb072_alphaDummy_132_ne_136 A B R S_cls H) (nb072_alphaDummy_134_ne_137 y H) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <| TAlphaVar.there (nb072_alphaDummy_132_ne_136 A B R S_cls H)
        (nb072_alphaDummy_134_ne_137 y H) <| TAlphaVar.here _ _ _) <|
  TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C072C001Part015`. -/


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

theorem nb072_focused_notmem_0022 (A : Class) (B : Class) (R : Class) (S_cls : Class)
    (H : Class) : (nb072AlphaDummy116 A B R S_cls H) ∉ H.fv :=
  by
  change
    freshVar ((H).fv ∪ ((Class.cv (nb072AlphaDummy001 A B R S_cls H))).fv) 0 ∉ H.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0
      (fun u hu => Finset.mem_union_left _ (hu))

theorem nb072_focused_notmem_0023 (y : Var) (H : Class) :
    (nb072AlphaDummy117 y H) ∉ H.fv :=
  by
  change freshVar ((H).fv ∪ ((Class.cv y)).fv) 0 ∉ H.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0
      (fun u hu => Finset.mem_union_left _ (hu))

theorem nb072_focused_notmem_0024 (A : Class) (B : Class) (R : Class) (S_cls : Class)
    (H : Class) : (nb072AlphaDummy118 A B R S_cls H) ∉ H.fv :=
  by
  change
    freshVar
        (({(nb072AlphaDummy116 A B R S_cls H)} : Finset Var) ∪
          ((synWbr (Class.cv (nb072AlphaDummy001 A B R S_cls H)) H
              (Class.cv (nb072AlphaDummy116 A B R S_cls H)))).fv)
        0 ∉
      H.fv
  refine NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0 ?_
  intro u hu
  rw [Finset.mem_union]
  right
  rw [fv_syn_wbr (Class.cv (nb072AlphaDummy001 A B R S_cls H)) H
      (Class.cv (nb072AlphaDummy116 A B R S_cls H))]
  rw [Finset.mem_union]
  right
  exact hu

theorem nb072_focused_notmem_0025 (y : Var) (H : Class) :
    (nb072AlphaDummy119 y H) ∉ H.fv :=
  by
  change
    freshVar
        (({(nb072AlphaDummy117 y H)} : Finset Var) ∪
          ((synWbr (Class.cv y) H (Class.cv (nb072AlphaDummy117 y H)))).fv)
        0 ∉
      H.fv
  refine NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0 ?_
  intro u hu
  rw [Finset.mem_union]
  right
  rw [fv_syn_wbr (Class.cv y) H (Class.cv (nb072AlphaDummy117 y H))]
  rw [Finset.mem_union]
  right
  exact hu

theorem nb072_focused_notmem_0026 (A : Class) (B : Class) (R : Class) (S_cls : Class)
    (H : Class) : (nb072AlphaDummy121 A B R S_cls H) ∉ H.fv :=
  by
  change
    freshVar
        (((Class.cab (nb072AlphaDummy118 A B R S_cls H) (Wff.classEq
              (Class.cab (nb072AlphaDummy116 A B R S_cls H)
                (synWbr (Class.cv (nb072AlphaDummy001 A B R S_cls H)) H
                  (Class.cv (nb072AlphaDummy116 A B R S_cls H))))
              (synCsn (Class.cv (nb072AlphaDummy118 A B R S_cls H)))))).fv)
        1 ∉
      H.fv
  refine NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 1 ?_
  intro u hu
  rw [fv_class_cab (nb072AlphaDummy118 A B R S_cls H)
      (Wff.classEq (Class.cab (nb072AlphaDummy116 A B R S_cls H)
          (synWbr (Class.cv (nb072AlphaDummy001 A B R S_cls H)) H
            (Class.cv (nb072AlphaDummy116 A B R S_cls H))))
        (synCsn (Class.cv (nb072AlphaDummy118 A B R S_cls H))))]
  rw [Finset.mem_erase]
  constructor
  · exact fun h_eq => ((nb072_focused_notmem_0024 A B R S_cls H)) (h_eq ▸ hu)
  · rw [fv_wff_classEq
        (Class.cab (nb072AlphaDummy116 A B R S_cls H)
          (synWbr (Class.cv (nb072AlphaDummy001 A B R S_cls H)) H
            (Class.cv (nb072AlphaDummy116 A B R S_cls H))))
        (synCsn (Class.cv (nb072AlphaDummy118 A B R S_cls H)))]
    rw [Finset.mem_union]
    left
    rw [fv_class_cab (nb072AlphaDummy116 A B R S_cls H)
        (synWbr (Class.cv (nb072AlphaDummy001 A B R S_cls H)) H
          (Class.cv (nb072AlphaDummy116 A B R S_cls H)))]
    rw [Finset.mem_erase]
    constructor
    · exact fun h_eq => ((nb072_focused_notmem_0022 A B R S_cls H)) (h_eq ▸ hu)
    · rw [fv_syn_wbr (Class.cv (nb072AlphaDummy001 A B R S_cls H)) H
          (Class.cv (nb072AlphaDummy116 A B R S_cls H))]
      rw [Finset.mem_union]
      right
      exact hu

theorem nb072_focused_notmem_0027 (y : Var) (H : Class) :
    (nb072AlphaDummy123 y H) ∉ H.fv :=
  by
  change
    freshVar
        (((Class.cab (nb072AlphaDummy119 y H) (Wff.classEq
              (Class.cab (nb072AlphaDummy117 y H)
                (synWbr (Class.cv y) H (Class.cv (nb072AlphaDummy117 y H))))
              (synCsn (Class.cv (nb072AlphaDummy119 y H)))))).fv)
        1 ∉
      H.fv
  refine NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 1 ?_
  intro u hu
  rw [fv_class_cab (nb072AlphaDummy119 y H)
      (Wff.classEq (Class.cab (nb072AlphaDummy117 y H)
          (synWbr (Class.cv y) H (Class.cv (nb072AlphaDummy117 y H))))
        (synCsn (Class.cv (nb072AlphaDummy119 y H))))]
  rw [Finset.mem_erase]
  constructor
  · exact fun h_eq => ((nb072_focused_notmem_0025 y H)) (h_eq ▸ hu)
  · rw [fv_wff_classEq
        (Class.cab (nb072AlphaDummy117 y H)
          (synWbr (Class.cv y) H (Class.cv (nb072AlphaDummy117 y H))))
        (synCsn (Class.cv (nb072AlphaDummy119 y H)))]
    rw [Finset.mem_union]
    left
    rw [fv_class_cab (nb072AlphaDummy117 y H)
        (synWbr (Class.cv y) H (Class.cv (nb072AlphaDummy117 y H)))]
    rw [Finset.mem_erase]
    constructor
    · exact fun h_eq => ((nb072_focused_notmem_0023 y H)) (h_eq ▸ hu)
    · rw [fv_syn_wbr (Class.cv y) H (Class.cv (nb072AlphaDummy117 y H))]
      rw [Finset.mem_union]
      right
      exact hu

theorem nb072_focused_notmem_0028 (A : Class) (B : Class) (R : Class) (S_cls : Class)
    (H : Class) : (nb072AlphaDummy120 A B R S_cls H) ∉ H.fv :=
  by
  change
    freshVar
        (((Class.cab (nb072AlphaDummy118 A B R S_cls H) (Wff.classEq
              (Class.cab (nb072AlphaDummy116 A B R S_cls H)
                (synWbr (Class.cv (nb072AlphaDummy001 A B R S_cls H)) H
                  (Class.cv (nb072AlphaDummy116 A B R S_cls H))))
              (synCsn (Class.cv (nb072AlphaDummy118 A B R S_cls H)))))).fv)
        0 ∉
      H.fv
  refine NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0 ?_
  intro u hu
  rw [fv_class_cab (nb072AlphaDummy118 A B R S_cls H)
      (Wff.classEq (Class.cab (nb072AlphaDummy116 A B R S_cls H)
          (synWbr (Class.cv (nb072AlphaDummy001 A B R S_cls H)) H
            (Class.cv (nb072AlphaDummy116 A B R S_cls H))))
        (synCsn (Class.cv (nb072AlphaDummy118 A B R S_cls H))))]
  rw [Finset.mem_erase]
  constructor
  · exact fun h_eq => ((nb072_focused_notmem_0024 A B R S_cls H)) (h_eq ▸ hu)
  · rw [fv_wff_classEq
        (Class.cab (nb072AlphaDummy116 A B R S_cls H)
          (synWbr (Class.cv (nb072AlphaDummy001 A B R S_cls H)) H
            (Class.cv (nb072AlphaDummy116 A B R S_cls H))))
        (synCsn (Class.cv (nb072AlphaDummy118 A B R S_cls H)))]
    rw [Finset.mem_union]
    left
    rw [fv_class_cab (nb072AlphaDummy116 A B R S_cls H)
        (synWbr (Class.cv (nb072AlphaDummy001 A B R S_cls H)) H
          (Class.cv (nb072AlphaDummy116 A B R S_cls H)))]
    rw [Finset.mem_erase]
    constructor
    · exact fun h_eq => ((nb072_focused_notmem_0022 A B R S_cls H)) (h_eq ▸ hu)
    · rw [fv_syn_wbr (Class.cv (nb072AlphaDummy001 A B R S_cls H)) H
          (Class.cv (nb072AlphaDummy116 A B R S_cls H))]
      rw [Finset.mem_union]
      right
      exact hu

theorem nb072_focused_notmem_0029 (y : Var) (H : Class) :
    (nb072AlphaDummy122 y H) ∉ H.fv :=
  by
  change
    freshVar
        (((Class.cab (nb072AlphaDummy119 y H) (Wff.classEq
              (Class.cab (nb072AlphaDummy117 y H)
                (synWbr (Class.cv y) H (Class.cv (nb072AlphaDummy117 y H))))
              (synCsn (Class.cv (nb072AlphaDummy119 y H)))))).fv)
        0 ∉
      H.fv
  refine NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0 ?_
  intro u hu
  rw [fv_class_cab (nb072AlphaDummy119 y H)
      (Wff.classEq (Class.cab (nb072AlphaDummy117 y H)
          (synWbr (Class.cv y) H (Class.cv (nb072AlphaDummy117 y H))))
        (synCsn (Class.cv (nb072AlphaDummy119 y H))))]
  rw [Finset.mem_erase]
  constructor
  · exact fun h_eq => ((nb072_focused_notmem_0025 y H)) (h_eq ▸ hu)
  · rw [fv_wff_classEq
        (Class.cab (nb072AlphaDummy117 y H)
          (synWbr (Class.cv y) H (Class.cv (nb072AlphaDummy117 y H))))
        (synCsn (Class.cv (nb072AlphaDummy119 y H)))]
    rw [Finset.mem_union]
    left
    rw [fv_class_cab (nb072AlphaDummy117 y H)
        (synWbr (Class.cv y) H (Class.cv (nb072AlphaDummy117 y H)))]
    rw [Finset.mem_erase]
    constructor
    · exact fun h_eq => ((nb072_focused_notmem_0023 y H)) (h_eq ▸ hu)
    · rw [fv_syn_wbr (Class.cv y) H (Class.cv (nb072AlphaDummy117 y H))]
      rw [Finset.mem_union]
      right
      exact hu

theorem nb072_focused_notmem_0030 (A : Class) (B : Class) (R : Class) (S_cls : Class)
    (H : Class) : (nb072AlphaDummy114 A B R S_cls H) ∉ H.fv :=
  by
  change
    freshVar
        (((Class.cab (nb072AlphaDummy038 A B R S_cls H)
              (synWrex (nb072AlphaDummy039 A B R S_cls H)
                (synCfv H (Class.cv (nb072AlphaDummy001 A B R S_cls H)))
                (Wff.classEq (Class.cv (nb072AlphaDummy038 A B R S_cls H))
                  (synCun (synCphi (Class.cv (nb072AlphaDummy039 A B R S_cls H)))
                    (synCsn (synC0c))))))).fv ∪
          ((Class.cab (nb072AlphaDummy038 A B R S_cls H)
              (synWrex (nb072AlphaDummy039 A B R S_cls H)
                (synCfv H (Class.cv (nb072AlphaDummy001 A B R S_cls H)))
                (Wff.classEq (Class.cv (nb072AlphaDummy038 A B R S_cls H))
                  (synCun (synCphi (Class.cv (nb072AlphaDummy039 A B R S_cls H)))
                    (synCsn (synC0c))))))).fv)
        0 ∉
      H.fv
  refine NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0 ?_
  intro u hu
  rw [Finset.mem_union]
  left
  rw [fv_class_cab (nb072AlphaDummy038 A B R S_cls H)
      (synWrex (nb072AlphaDummy039 A B R S_cls H)
        (synCfv H (Class.cv (nb072AlphaDummy001 A B R S_cls H)))
        (Wff.classEq (Class.cv (nb072AlphaDummy038 A B R S_cls H))
          (synCun (synCphi (Class.cv (nb072AlphaDummy039 A B R S_cls H)))
            (synCsn (synC0c)))))]
  rw [Finset.mem_erase]
  constructor
  · exact fun h_eq => ((nb072_focused_notmem_0014 A B R S_cls H)) (h_eq ▸ hu)
  · rw [fv_syn_wrex (nb072AlphaDummy039 A B R S_cls H)
        (synCfv H (Class.cv (nb072AlphaDummy001 A B R S_cls H)))
        (Wff.classEq (Class.cv (nb072AlphaDummy038 A B R S_cls H))
          (synCun (synCphi (Class.cv (nb072AlphaDummy039 A B R S_cls H)))
            (synCsn (synC0c))))]
    rw [Finset.mem_union]
    left
    rw [Finset.mem_erase]
    constructor
    · exact fun h_eq => ((nb072_focused_notmem_0012 A B R S_cls H)) (h_eq ▸ hu)
    · rw [fv_syn_cfv H (Class.cv (nb072AlphaDummy001 A B R S_cls H))]
      rw [Finset.mem_union]
      right
      exact hu

theorem nb072_focused_notmem_0031 (x : Var) (y : Var) (H : Class) :
    (nb072AlphaDummy115 x y H) ∉ H.fv :=
  by
  change
    freshVar
        (((Class.cab (nb072AlphaDummy040 x y H)
              (synWrex (nb072AlphaDummy041 x y H) (synCfv H (Class.cv y))
                (Wff.classEq (Class.cv (nb072AlphaDummy040 x y H))
                  (synCun (synCphi (Class.cv (nb072AlphaDummy041 x y H)))
                    (synCsn (synC0c))))))).fv ∪ ((Class.cab (nb072AlphaDummy040 x y H)
              (synWrex (nb072AlphaDummy041 x y H) (synCfv H (Class.cv y))
                (Wff.classEq (Class.cv (nb072AlphaDummy040 x y H))
                  (synCun (synCphi (Class.cv (nb072AlphaDummy041 x y H)))
                    (synCsn (synC0c))))))).fv)
        0 ∉
      H.fv
  refine NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0 ?_
  intro u hu
  rw [Finset.mem_union]
  left
  rw [fv_class_cab (nb072AlphaDummy040 x y H)
      (synWrex (nb072AlphaDummy041 x y H) (synCfv H (Class.cv y))
        (Wff.classEq (Class.cv (nb072AlphaDummy040 x y H))
          (synCun (synCphi (Class.cv (nb072AlphaDummy041 x y H))) (synCsn (synC0c)))))]
  rw [Finset.mem_erase]
  constructor
  · exact fun h_eq => ((nb072_focused_notmem_0015 x y H)) (h_eq ▸ hu)
  · rw [fv_syn_wrex (nb072AlphaDummy041 x y H) (synCfv H (Class.cv y))
        (Wff.classEq (Class.cv (nb072AlphaDummy040 x y H))
          (synCun (synCphi (Class.cv (nb072AlphaDummy041 x y H))) (synCsn (synC0c))))]
    rw [Finset.mem_union]
    left
    rw [Finset.mem_erase]
    constructor
    · exact fun h_eq => ((nb072_focused_notmem_0013 x y H)) (h_eq ▸ hu)
    · rw [fv_syn_cfv H (Class.cv y)]
      rw [Finset.mem_union]
      right
      exact hu

theorem nb072_compact_envfresh_0029 (x : Var) (y : Var) (A : Class) (B : Class)
    (R : Class) (S_cls : Class) (H : Class) (dv_H_x : x ∉ H.fv) (dv_H_y : y ∉ H.fv) :
    TEnvFresh
      [((nb072AlphaDummy116 A B R S_cls H), (nb072AlphaDummy117 y H)),
        ((nb072AlphaDummy118 A B R S_cls H), (nb072AlphaDummy119 y H)),
        ((nb072AlphaDummy121 A B R S_cls H), (nb072AlphaDummy123 y H)),
        ((nb072AlphaDummy120 A B R S_cls H), (nb072AlphaDummy122 y H)),
        ((nb072AlphaDummy039 A B R S_cls H), (nb072AlphaDummy041 x y H)),
        ((nb072AlphaDummy038 A B R S_cls H), (nb072AlphaDummy040 x y H)),
        ((nb072AlphaDummy114 A B R S_cls H), (nb072AlphaDummy115 x y H)),
        ((nb072AlphaDummy042 A B R S_cls H), (nb072AlphaDummy043 x y H)),
        ((nb072AlphaDummy001 A B R S_cls H), y),
        ((nb072AlphaDummy000 A B R S_cls H), x)]
      H.fv :=
  by
  exact
    (TEnvFresh.consFresh (nb072AlphaDummy116 A B R S_cls H) (nb072AlphaDummy117 y H)
      (nb072_focused_notmem_0022 A B R S_cls H) (nb072_focused_notmem_0023 y H)
      (TEnvFresh.consFresh (nb072AlphaDummy118 A B R S_cls H)
        (nb072AlphaDummy119 y H) (nb072_focused_notmem_0024 A B R S_cls H)
        (nb072_focused_notmem_0025 y H)
        (TEnvFresh.consFresh (nb072AlphaDummy121 A B R S_cls H)
          (nb072AlphaDummy123 y H) (nb072_focused_notmem_0026 A B R S_cls H)
          (nb072_focused_notmem_0027 y H)
          (TEnvFresh.consFresh (nb072AlphaDummy120 A B R S_cls H)
            (nb072AlphaDummy122 y H) (nb072_focused_notmem_0028 A B R S_cls H)
            (nb072_focused_notmem_0029 y H)
            (TEnvFresh.consFresh (nb072AlphaDummy039 A B R S_cls H)
              (nb072AlphaDummy041 x y H) (nb072_focused_notmem_0012 A B R S_cls H)
              (nb072_focused_notmem_0013 x y H)
              (TEnvFresh.consFresh (nb072AlphaDummy038 A B R S_cls H)
                (nb072AlphaDummy040 x y H) (nb072_focused_notmem_0014 A B R S_cls H)
                (nb072_focused_notmem_0015 x y H)
                (TEnvFresh.consFresh (nb072AlphaDummy114 A B R S_cls H)
                  (nb072AlphaDummy115 x y H) (nb072_focused_notmem_0030 A B R S_cls H)
                  (nb072_focused_notmem_0031 x y H)
                  (TEnvFresh.consFresh (nb072AlphaDummy042 A B R S_cls H)
                    (nb072AlphaDummy043 x y H) (nb072_focused_notmem_0018 A B R S_cls H)
                    (nb072_focused_notmem_0019 x y H)
                    (TEnvFresh.consFresh (nb072AlphaDummy001 A B R S_cls H) y
                      (nb072_focused_notmem_0020 A B R S_cls H) dv_H_y
                      (TEnvFresh.consFresh (nb072AlphaDummy000 A B R S_cls H) x
                        (nb072_focused_notmem_0021 A B R S_cls H) dv_H_x
                        (TEnvFresh.nil H.fv)))))))))))

/-- Checked nominal proof certificate identified upstream as `nb072_focused_refl_0004`. -/
@[expose]
noncomputable def nb072FocusedRefl0004 (x : Var) (y : Var) (A : Class) (B : Class)
    (R : Class) (S_cls : Class) (H : Class) (dv_H_x : x ∉ H.fv) (dv_H_y : y ∉ H.fv) :
    TReflOn
      [((nb072AlphaDummy116 A B R S_cls H), (nb072AlphaDummy117 y H)),
        ((nb072AlphaDummy118 A B R S_cls H), (nb072AlphaDummy119 y H)),
        ((nb072AlphaDummy121 A B R S_cls H), (nb072AlphaDummy123 y H)),
        ((nb072AlphaDummy120 A B R S_cls H), (nb072AlphaDummy122 y H)),
        ((nb072AlphaDummy039 A B R S_cls H), (nb072AlphaDummy041 x y H)),
        ((nb072AlphaDummy038 A B R S_cls H), (nb072AlphaDummy040 x y H)),
        ((nb072AlphaDummy114 A B R S_cls H), (nb072AlphaDummy115 x y H)),
        ((nb072AlphaDummy042 A B R S_cls H), (nb072AlphaDummy043 x y H)),
        ((nb072AlphaDummy001 A B R S_cls H), y),
        ((nb072AlphaDummy000 A B R S_cls H), x)]
      H.fv :=
  TEnvFresh.reflOn (nb072_compact_envfresh_0029 x y A B R S_cls H dv_H_x dv_H_y)


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
