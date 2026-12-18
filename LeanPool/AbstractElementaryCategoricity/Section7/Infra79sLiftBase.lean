/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sRename

/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- step: a level-ν object has a permitted arrow into a level-λ object (λ > ν)
- excerpt: aec.tex 3010 "Choose a much larger eligible λ > ν and lift the type to a level-λ base by
  a presentation arrow."
- note: piece of `infra_79s_lift`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Presentation arrows take any object into a larger eligible level, without a closure
hypothesis on its source. -/
theorem WorkingScheme.liftBase {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) {ν l : Cardinal.{u}}
    (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible) (hνl : ν < l) (X : W.Object ν hν) :
    ∃ (B : W.Object l hl) (ι : SystemArrow K S (W.asSystem hν X) (W.asSystem hl B)),
      W.permitted (X := X) (Y := B) ι := by
  classical
  obtain ⟨D⟩ := hW.presentations.exists_data
  -- every object is a well-ordered presentation `F(I)` (Def 5.2(2))
  obtain ⟨I, _, _, _, hI, φ, hφ⟩ := D.onto hν X
  have hb := W.isStructIso_bijective _ X φ hφ
  have hφp := W.structural_iso _ X φ hφ
  let ψ := infra79sInvArrow φ hb
  have hψ : W.permitted (X := X) (Y := D.pres hν I hI) ψ := by
    refine W.coherent ψ (SystemArrow.refl _) φ
      (W.structural_iso X X _ (W.isStructIso_refl X)) hφp (fun w => ?_)
    ext y
    exact infra_79s_invArrow_right φ hb w y
  -- the level-`l` presentation on `l.ord.ToType`
  let J := l.ord.ToType
  have hJ : #J = l := Cardinal.mk_ord_toType l
  have hl0 : l ≠ 0 := (lt_of_lt_of_le Cardinal.aleph0_pos (W.eligible_infinite l hl)).ne'
  have : Nonempty J := by
    rw [← Cardinal.mk_ne_zero_iff, hJ]; exact hl0
  -- an order embedding `I ↪o J`, since `type I < l.ord` (`#I = ν < l`)
  have hlt : Ordinal.type (α := I) (· < ·) < l.ord := by
    rw [Cardinal.lt_ord, Ordinal.card_type, hI]; exact hνl
  have hle : Ordinal.type (α := I) (· < ·) ≤ Ordinal.type (α := J) (· < ·) := by
    rw [Ordinal.type_toType]; exact hlt.le
  obtain ⟨g⟩ := Ordinal.type_le_iff'.1 hle
  let g' : I ↪o J := OrderEmbedding.ofStrictMono g (fun a b h => g.map_rel_iff.2 h)
  obtain ⟨arr, harr, -⟩ := D.arrow hν hl I J hI hJ g'
  exact ⟨D.pres hl J hJ, SystemArrow.comp ψ arr, W.comp ψ arr hψ harr⟩

/-- An object at level `ν` has a permitted arrow into an object at any larger level of the tail. -/
theorem infra_79s_lift_base {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν < l →
      ∀ (X : W.Object ν hν),
        ∃ (B : W.Object l hl) (ι : SystemArrow K S (W.asSystem hν X) (W.asSystem hl B)),
          W.permitted (X := X) (Y := B) ι :=
  ⟨T5, ⟨subset_rfl, hT5.2.1, hT5.2.2⟩, fun _ _ _ _ => W.liftBase hW⟩

end
end AEC
