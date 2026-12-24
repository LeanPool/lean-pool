/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part9Remaining
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part10InPointDown
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part10Chain
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part10Hull

/-!
# Corollary 10.10 reduction

Theorem 10.9 supplies one cardinal `λ`. `infra_10_10_chain` cuts any larger bad pair down
to size `λ`. `infra_10_10_inPoint_down` turns “every point of the submodel lies in the
image” into `P(B) = f⟦P(A)⟧`. `infra_10_10_hull` supplies the intermediate model for
`|P(M)| = ‖M‖`. Those three lemmas are the remaining holes; this file is the glue.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Upward absoluteness of `P`. A `λ₀`-section witnessing `x ∈ P(A)` remains a section in `B`
after composing with a strong pointed map. -/
theorem infra_10_10_inPoint_up {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    {A B : PointedModel K D} (f : Language.Embedding K.τ A.M.carrier B.M.carrier)
    (hf : K.Strong f) (hcopy : f.comp A.copy = B.copy) {x : A.M.carrier}
    (hx : InPointSet D A.M A.copy x) : InPointSet D B.M B.copy (f x) := by
  obtain ⟨N, f0, g, b, hN, hf0, hg, hcard, hcomp, hb, hreal⟩ := hx
  refine ⟨N, f0, f.comp g, b, hN, hf0, K.strong_trans g f hg hf, hcard, ?_, ?_, hreal⟩
  · rw [Language.Embedding.comp_assoc, hcomp, hcopy]
  · rw [Language.Embedding.comp_apply, hb]

/-- `P(B) = f⟦P(A)⟧` once every point of `B` lies in the image. Upward is composition of
sections; downward rebuilds the witness in `A`. -/
theorem infra_10_10_points_iff {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    {A B : PointedModel K D} (f : Language.Embedding K.τ A.M.carrier B.M.carrier)
    (hf : K.Strong f) (hcopy : f.comp A.copy = B.copy)
    (hcover : ∀ y, InPointSet D B.M B.copy y → ∃ x, f x = y) :
    ∀ y, InPointSet D B.M B.copy y ↔ ∃ x, InPointSet D A.M A.copy x ∧ f x = y := by
  intro y
  constructor
  · intro hy
    obtain ⟨x, hxy, hxP⟩ := infra_10_10_inPoint_down hD hls0 f hf hcopy hy (hcover y hy)
    exact ⟨x, hxP, hxy⟩
  · rintro ⟨x, hxP, rfl⟩
    exact infra_10_10_inPoint_up f hf hcopy hxP

/-- Cut a bad pair down to cardinality `λ`, with the point-set hypothesis restored by
downward absoluteness. -/
theorem infra_10_10_cut_to_level {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    {lam : Cardinal.{u}} (hlam : D.lam0 < lam) (hls : ls K ≤ lam) {A B : PointedModel K D}
    (f : Language.Embedding K.τ A.M.carrier B.M.carrier) (hf : K.Strong f)
    (hcopy : f.comp A.copy = B.copy) (hcard : lam ≤ Model.card A.M)
    (hP : ∀ y, InPointSet D B.M B.copy y ↔ ∃ x, InPointSet D A.M A.copy x ∧ f x = y)
    (hsurj : ¬ Function.Surjective f) (hΔ : DiagramRestricts D) :
    ∃ (A' B' : PointedModel K D) (f' : Language.Embedding K.τ A'.M.carrier B'.M.carrier),
      K.Strong f' ∧ f'.comp A'.copy = B'.copy ∧ Model.card A'.M = lam ∧
        Model.card B'.M = lam ∧
          (∀ y, InPointSet D B'.M B'.copy y ↔
            ∃ x, InPointSet D A'.M A'.copy x ∧ f' x = y) ∧
            ¬ Function.Surjective f' := by
  obtain ⟨A', B', f', hf', hcopy', hA', hB', hcover, hsurj'⟩ :=
    infra_10_10_chain hlam hls f hf hcopy hcard hP hsurj hΔ
  exact ⟨A', B', f', hf', hcopy', hA', hB',
    infra_10_10_points_iff hD hls0 f' hf' hcopy' hcover, hsurj'⟩

/-- No-growth above `λ`. Surjectivity at models of size exactly `λ` (Theorem 10.9) extends to
every strong pointed map with `‖A‖ ≥ λ` and `P(B) = f⟦P(A)⟧`, because a non-surjective map
cuts down to a non-surjective map of size `λ`. -/
theorem infra_10_10_nogrowth {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    {lam : Cardinal.{u}} (hlam : D.lam0 < lam) (hls : ls K ≤ lam) (hΔ : DiagramRestricts D)
    (hlevel : ∀ (A B : PointedModel K D) (f : Language.Embedding K.τ A.M.carrier B.M.carrier),
      K.Strong f → f.comp A.copy = B.copy → Model.card A.M = lam → Model.card B.M = lam →
        (∀ y, InPointSet D B.M B.copy y ↔ ∃ x, InPointSet D A.M A.copy x ∧ f x = y) →
          Function.Surjective f)
    {A B : PointedModel K D} (f : Language.Embedding K.τ A.M.carrier B.M.carrier)
    (hf : K.Strong f) (hcopy : f.comp A.copy = B.copy) (hcard : lam ≤ Model.card A.M)
    (hP : ∀ y, InPointSet D B.M B.copy y ↔ ∃ x, InPointSet D A.M A.copy x ∧ f x = y) :
    Function.Surjective f := by
  by_contra hsurj
  obtain ⟨A', B', f', hf', hcopy', hA', hB', hP', hsurj'⟩ :=
    infra_10_10_cut_to_level hD hls0 hlam hls f hf hcopy hcard hP hsurj hΔ
  exact hsurj' (hlevel A' B' f' hf' hcopy' hA' hB' hP')

/-- `|P(M)| = ‖M‖` for `‖M‖ > λ`, from no-growth. `P(M)` injects into `M`. If the cardinal
were smaller, the hull would be a non-surjective strong pointed map fixing the copy of `M₀`
and preserving `P`, contradicting no-growth. -/
theorem infra_10_10_point_card {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    {lam : Cardinal.{u}} (hlam : D.lam0 < lam) (hls : ls K ≤ lam) (hΔ : DiagramRestricts D)
    (hNoGrowth : ∀ (A B : PointedModel K D) (f : Language.Embedding K.τ A.M.carrier B.M.carrier),
      K.Strong f → f.comp A.copy = B.copy → lam ≤ Model.card A.M →
        (∀ y, InPointSet D B.M B.copy y ↔ ∃ x, InPointSet D A.M A.copy x ∧ f x = y) →
          Function.Surjective f)
    (M : PointedModel K D) (hM : lam < Model.card M.M) :
    #{x | InPointSet D M.M M.copy x} = Model.card M.M := by
  have hle : #{x | InPointSet D M.M M.copy x} ≤ Model.card M.M :=
    Cardinal.mk_le_of_injective (Subtype.val_injective (p := fun x => InPointSet D M.M M.copy x))
  rcases lt_or_ge #{x | InPointSet D M.M M.copy x} (Model.card M.M) with hlt | hge
  · obtain ⟨N, f, hf, hcopy, hlo, hhi, hcover⟩ := infra_10_10_hull hlam hls hΔ M hM hlt
    have hns : ¬ Function.Surjective f := fun hs =>
      not_le_of_gt hhi (Cardinal.mk_le_of_surjective hs)
    exact (hns (hNoGrowth N M f hf hcopy hlo
      (infra_10_10_points_iff hD hls0 f hf hcopy hcover))).elim
  · exact le_antisymm hle hge

/-- No-growth on the tail, and `|P(M)| = ‖M‖` above the threshold from Theorem 10.9. -/
theorem infra_10_10_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
      (hΔ : DiagramRestricts D) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧
      (∀ (A B : PointedModel K D) (f : Language.Embedding K.τ A.M.carrier B.M.carrier),
        K.Strong f → f.comp A.copy = B.copy → lam ≤ Model.card A.M →
        (∀ y, InPointSet D B.M B.copy y ↔ ∃ x, InPointSet D A.M A.copy x ∧ f x = y) →
        Function.Bijective f) ∧
      ∀ M : PointedModel K D, lam < Model.card M.M →
        #{x | InPointSet D M.M M.copy x} = Model.card M.M := by
  obtain ⟨lam, hlam, hls, hlevel⟩ := infra_10_9_remaining K D hD hD0
  have hNoGrowth :
      ∀ (A B : PointedModel K D) (f : Language.Embedding K.τ A.M.carrier B.M.carrier),
        K.Strong f → f.comp A.copy = B.copy → lam ≤ Model.card A.M →
          (∀ y, InPointSet D B.M B.copy y ↔ ∃ x, InPointSet D A.M A.copy x ∧ f x = y) →
            Function.Surjective f :=
    fun A B f hf hcopy hcard hP =>
      infra_10_10_nogrowth hD hls0 hlam hls hΔ hlevel f hf hcopy hcard hP
  refine ⟨lam, hlam, ?_, ?_⟩
  · intro A B f hf hcopy hcard hP
    exact ⟨f.injective, hNoGrowth A B f hf hcopy hcard hP⟩
  · intro M hM
    exact infra_10_10_point_card hD hls0 hlam hls hΔ hNoGrowth M hM

end
end AEC
