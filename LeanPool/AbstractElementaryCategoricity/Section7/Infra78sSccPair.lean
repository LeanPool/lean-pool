/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sGaloisTrans
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralIsolation

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: mixed Löwenheim–Skolem pairs — a level-λ pair inside a level-κ pair covering a given small
  part
- excerpt: aec.tex 2969 "Mixed Löwenheim--Skolem supplies the requested level-λ pairs."
- note: piece of `infra_78s_sc_close`; general-scheme counterpart of `infra_78_mixed_ls_pair`
  (MixedLevel.lean). Proof: Definition 5.2(2) mixed downward closure twice and factorization
  through the image (`infra_79s_factorImage`).
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **Mixed Löwenheim–Skolem pair (scheme).** -/
theorem infra_78s_scc_pair {W : WorkingScheme K S} (hW : IsWorkingPackage W) {μ κ : Cardinal.{u}}
    (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible) (hμκ : μ ≤ κ) {X Y : W.Object κ hκ}
    (j : SystemArrow K S (W.asSystem hκ X) (W.asSystem hκ Y)) (hj : W.permitted (X := X) (Y := Y) j)
    (A0 : Set (Occurrence K S (W.asSystem hκ X))) (B0 : Set (Occurrence K S (W.asSystem hκ Y)))
    (hA : #A0 ≤ μ) (hB : #B0 ≤ μ) :
    ∃ (A V : W.Object μ hμ)
      (fa : SystemArrow K S (W.asSystem hμ A) (W.asSystem hκ X))
      (fv : SystemArrow K S (W.asSystem hμ V) (W.asSystem hκ Y))
      (incl : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ V)),
      W.permitted (X := A) (Y := X) fa ∧ W.permitted (X := V) (Y := Y) fv ∧
      W.permitted (X := A) (Y := V) incl ∧
      SystemArrow.comp incl fv = SystemArrow.comp fa j ∧
      A0 ⊆ Set.range fa.mapOcc ∧ B0 ⊆ Set.range fv.mapOcc ∧
      #(Set.range fa.mapOcc) ≤ μ ∧ #(Set.range fv.mapOcc) ≤ μ := by
  classical
  have hdown : HasMixedDownward W := hW.core.2.1
  obtain ⟨A, fa, hfa, hcovA⟩ := hdown.downward hκ hμ X A0 Subtype.val hμκ hA
  let B1 : Set (Occurrence K S (W.asSystem hκ Y)) :=
    B0 ∪ Set.range (fun x : Occurrence K S (W.asSystem hμ A) => j.mapOcc (fa.mapOcc x))
  have hB1 : #B1 ≤ μ :=
    (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le (W.eligible_infinite μ hμ) hB
      (Cardinal.mk_range_le.trans (General.cardOcc A)))
  obtain ⟨V, fv, hfv, hcovV⟩ := hdown.downward hκ hμ Y B1 Subtype.val hμκ hB1
  obtain ⟨g, hg, hgc⟩ := infra_79s_factorImage (SystemArrow.comp fa j) fv (W.comp _ _ hfa hj) hfv
    (fun x => by
      obtain ⟨y, hy⟩ := hcovV ⟨_, Or.inr ⟨x, rfl⟩⟩
      exact ⟨y, hy⟩)
  refine ⟨A, V, fa, fv, g, hfa, hfv, hg, hgc, fun x hx => ?_, fun x hx => ?_,
    Cardinal.mk_range_le.trans (General.cardOcc A), Cardinal.mk_range_le.trans (General.cardOcc V)⟩
  · obtain ⟨y, hy⟩ := hcovA ⟨x, hx⟩
    exact ⟨y, hy.symm⟩
  · obtain ⟨y, hy⟩ := hcovV ⟨x, Or.inl hx⟩
    exact ⟨y, hy.symm⟩

end
end AEC
