/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.Morita.Balogh.Basic
public import LeanPool.TopologyByExample.Theorems.Morita.Balogh.ChoiceDefs
public import LeanPool.TopologyByExample.Theorems.Morita.Balogh.MoritaPAbstract
public import LeanPool.TopologyByExample.Theorems.Morita.Defs

/-!
# Balogh's spaces: assembly

This file assembles Balogh's theorem `BaloghSpaces` from two inputs:

* the existence of a system of complete neighbourhoods `NbhdSystem κ ξs` for every family of
  served stages `ξs`, and
* `MainLemmaStatement κ`: Balogh's non-refinement argument (§§3–4 of the paper), which says that
  given such a system for the stages serving the covers `(W_{μ_γ}, X \ Z_γ)`, the closed sets
  `Z_γ ⊆ W_{μ_γ}` do not cover the space.

The space is `BaloghX κ`. It is `T₁` and normal, a Morita P-space because every open set is open
in the order topology on each column and every `Y × ω₁` is a `G_δ`, and the row prefixes
`Wset μ` form an increasing open ω₁-cover continuous at limits. A family of at most `κ` closed
sets, each inside some `Wset μ`, is reindexed by `Kap κ` and shown not to cover the space by the
main lemma.

## Main results

* `MainLemmaStatement`: the statement of Balogh's main lemma.
* `baloghSpaces_of`: `BaloghSpaces` follows from the two inputs above.

## References

* Z. Balogh, Nonshrinking open covers and K. Morita's duality conjectures, Topology Appl. 115
  (2001) 333–341, Theorem 1.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open Set
open scoped Cardinal Topology

namespace TopologyByExample.Morita.Balogh

/-- Balogh's §3–4 non-refinement argument, as proved in MainLemma (statement fixed here). -/
def MainLemmaStatement (κ : Cardinal.{0}) : Prop :=
  ∀ (ξs : Kap κ → Stage κ), (∀ γ, Served (ξs γ)) → NbhdSystem κ ξs →
    ∀ (Z : Kap κ → Set (Pt κ)) (μs : Kap κ → Omega1),
      (∀ γ, IsClosed[baloghTop κ] (Z γ)) → (∀ γ, Z γ ⊆ Wset (μs γ)) →
      (∀ γ, req κ (ξs γ) = .inr (Wset (μs γ), (Z γ)ᶜ)) → ⋃ γ, Z γ ≠ univ

/-- The row prefixes of `BaloghX κ` form a nonshrinking ω₁-cover, given the main lemma. -/
def nonshrinkingCover {κ : Cardinal.{0}} (hκ : ℵ₁ ≤ κ)
    (hC : ∀ ξs : Kap κ → Stage κ, (∀ γ, Served (ξs γ)) → Nonempty (NbhdSystem κ ξs))
    (hM : MainLemmaStatement κ) : NonshrinkingCover κ (BaloghX κ) where
  W := Wset
  isOpen := isOpen_Wset
  mono := wset_mono
  cover := iUnion_wset
  cont := wset_cont
  noRefine := by
    intro ι F hι hF hW hcov
    choose μ hμ using hW
    have hne : Nonempty ι := by
      have h₁ : Nonempty (Col κ) := Cardinal.mk_ne_zero_iff.1 (by
        rw [mk_col]; exact Cardinal.power_ne_zero _ two_ne_zero)
      have h₂ : Nonempty Omega1 := Cardinal.mk_ne_zero_iff.1 (by
        rw [Cardinal.mk_ord_toType]; exact Cardinal.aleph_pos 1 |>.ne')
      obtain ⟨i, -⟩ := mem_iUnion.1
        (hcov ▸ mem_univ ((Classical.arbitrary (Col κ), Classical.arbitrary Omega1) : Pt κ))
      exact ⟨i⟩
    have hle : #ι ≤ #(Kap κ) := by rwa [Cardinal.mk_ord_toType]
    obtain ⟨f⟩ := hle
    set e : Kap κ → ι := Function.invFun f
    have he : Function.Surjective e := Function.invFun_surjective f.injective
    set Z : Kap κ → Set (Pt κ) := fun γ ↦ F (e γ)
    have hZc : ∀ γ, IsClosed[baloghTop κ] (Z γ) := fun γ ↦ hF (e γ)
    have hZW : ∀ γ, Z γ ⊆ Wset (μ (e γ)) := fun γ ↦ hμ (e γ)
    have hserve : ∀ γ, ∃ ξ, Served ξ ∧ req κ ξ = .inr (Wset (μ (e γ)), (Z γ)ᶜ) := by
      intro γ
      refine exists_served hκ ?_ (isOpen_Wset _) (hZc γ).isOpen_compl
      exact eq_univ_of_forall fun x ↦ by
        by_cases hx : x ∈ Z γ
        · exact Or.inl (hZW γ hx)
        · exact Or.inr hx
    choose ξs hξs hreq using hserve
    obtain ⟨N⟩ := hC ξs hξs
    refine hM ξs hξs N Z (fun γ ↦ μ (e γ)) hZc hZW hreq ?_
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov ▸ mem_univ x)
    obtain ⟨γ, rfl⟩ := he i
    exact mem_iUnion.2 ⟨γ, hi⟩

/-- **Balogh's theorem**, assembled: if complete neighbourhood systems exist for all served
stages and the main lemma holds, then for every `κ ≥ ℵ₁` the space `BaloghX κ` is a normal `T₁`
Morita P-space with a nonshrinking ω₁-cover for `κ`. -/
theorem baloghSpaces_of
    (hC : ∀ κ : Cardinal.{0}, ℵ₁ ≤ κ → ∀ ξs : Kap κ → Stage κ, (∀ γ, Served (ξs γ)) →
      Nonempty (NbhdSystem κ ξs))
    (hM : ∀ κ : Cardinal.{0}, ℵ₁ ≤ κ → MainLemmaStatement κ) : BaloghSpaces := by
  intro κ hκ
  refine ⟨BaloghX κ, inferInstance, inferInstance, normalSpace hκ, ?_,
    ⟨nonshrinkingCover hκ (hC κ hκ) (hM κ hκ)⟩⟩
  exact isMoritaPSpace_of_orderly_of_isGδ (baloghTop κ) (fun _ hU c ↦ isOpen_sec hU c)
    (exists_open_seq_iInter_eq hκ)

end TopologyByExample.Morita.Balogh
