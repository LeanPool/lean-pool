/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.KappaDowker.Limit
public import LeanPool.TopologyByExample.Theorems.DiscreteFamilies

/-!
# Separation cones in Rudin's κ-Dowker space

Let `t` be a coordinate bound all of whose values have cofinality above `κ`, and let `H` be a
discrete family of subsets of `Space P`. Rudin's Lemma 5 provides `f < t` such that the points
`x` with `f < x ≤ t` meet at most one member of `H`. This is the key step of the proof that the
space is collectionwise normal.

The proof first fixes `α < κ` and considers only points all of whose coordinates have cofinality at
most `λ_α` (Rudin's Lemma 6). The low coordinates are those `β` where `t β` itself has cofinality
at most `λ_α`; on the others such points lie strictly below `t`. If no cone works, a chain of
length `λ_α` of pairs of points in different members of `H` has a limit point, every neighbourhood
of which contains a whole pair: this contradicts discreteness. Lemma 5 follows by taking the
coordinatewise supremum of the `κ` many cones obtained for the various `α`.

## Main results

* `TopologyByExample.KappaDowker.exists_discrete_family_cone_of_cof_le`: Rudin's Lemma 6.
* `TopologyByExample.KappaDowker.exists_discrete_family_cone`: Rudin's Lemma 5.

This file follows the plan of, and generalises, the pair-free cone lemmas of
`TopologyByExample.Spaces.RudinPart02`, which formalizes Rudin's original Dowker space.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

noncomputable section

open Set
open Cardinal hiding univ

namespace TopologyByExample.KappaDowker

variable {κ : Cardinal.{0}} {P : Params κ}

/-- **Rudin's Lemma 6.** For fixed `α`, some `f < t` has the property that the points `x` with
`f < x ≤ t` all of whose coordinates have cofinality at most `λ_α` meet at most one member of a
discrete family. -/
theorem exists_discrete_family_cone_of_cof_le {ι : Type*} (H : ι → Set (Space P))
    (hH : IsDiscreteFamily H) (α : Idx κ) (t : Idx κ → Ordinal.{0})
    (ht : ∀ i, κ < (t i).cof) (htop : ∀ i, t i ≤ P.top i) :
    ∃ f : Idx κ → Ordinal.{0}, (∀ i, f i < t i) ∧
      ∀ j j', ∀ x ∈ H j, ∀ y ∈ H j',
        (∀ i, x.coord i ≤ t i) → (∀ i, y.coord i ≤ t i) →
        (∀ i, (x.coord i).cof ≤ P.lam α) → (∀ i, (y.coord i).cof ≤ P.lam α) →
        (∀ i, f i < x.coord i) → (∀ i, f i < y.coord i) → j = j' := by
  classical
  by_contra! h
  let N : Set (Idx κ) := {β | (t β).cof ≤ P.lam α}
  have hN : ∀ β ∈ N, κ < (t β).cof ∧ (t β).cof ≤ P.lam α ∧ t β ≤ P.top β :=
    fun β hβ ↦ ⟨ht β, hβ, htop β⟩
  have hM : ∀ β ∉ N, P.lam α < (t β).cof := fun β hβ ↦ lt_of_not_ge hβ
  have hlt (z : Space P) (hz : ∀ i, z.coord i ≤ t i) (hzc : ∀ i, (z.coord i).cof ≤ P.lam α)
      (β : Idx κ) (hβ : β ∉ N) : z.coord β < t β :=
    lt_of_le_of_ne (hz β) fun he ↦ hβ (show (t β).cof ≤ P.lam α by rw [← he]; exact hzc β)
  obtain ⟨r, hr⟩ := exists_recurrent_tuple P α
  obtain ⟨s, hs⟩ := exists_cofinal_family P α fun β hβ ↦ ⟨(hN β hβ).1, (hN β hβ).2.1⟩
  have hJ : #Bool ≤ κ := by
    rw [Cardinal.mk_fintype, Fintype.card_bool]
    exact (Cardinal.natCast_lt_aleph0 (n := 2)).le.trans P.aleph0_le
  let Good : (Bool → Space P) → Prop := fun p ↦
    (∃ j j', p false ∈ H j ∧ p true ∈ H j' ∧ j ≠ j') ∧
      ∀ c i, (p c).coord i ≤ t i ∧ ((p c).coord i).cof ≤ P.lam α
  obtain ⟨q, hgood, hlow, hstrict, -⟩ := exists_chain α hJ Good (fun δ β ↦ s β (r δ β))
    (fun δ β hβ ↦ (hs β hβ).1 _) hM fun f hf ↦ by
      obtain ⟨j, j', x, hx, y, hy, hxt, hyt, hxc, hyc, hfx, hfy, hne⟩ := h f hf
      refine ⟨fun c ↦ cond c y x, ⟨⟨j, j', hx, hy, hne⟩, fun c i ↦ ?_⟩, fun c β ↦ ?_,
        fun c β hβ ↦ ?_⟩
      · cases c
        · exact ⟨hxt i, hxc i⟩
        · exact ⟨hyt i, hyc i⟩
      · cases c
        · exact hfx β
        · exact hfy β
      · cases c
        · exact hlt x hxt hxc β hβ
        · exact hlt y hyt hyc β hβ
  obtain ⟨x, -, -, hnhds⟩ := exists_mixed_limit r hr s (fun β hβ ↦ (hs β hβ).2) hN q
    (fun δ c β _ ↦ ((hgood δ).2 c β).1) hlow hstrict
  obtain ⟨U, hU, hxU, hUi⟩ := hH x
  obtain ⟨δ, hδ⟩ := hnhds U hU hxU
  obtain ⟨⟨j, j', h1, h2, hne⟩, -⟩ := hgood δ
  exact hne (hUi j j' ⟨_, hδ false, h1⟩ ⟨_, hδ true, h2⟩)

/-- **Rudin's Lemma 5.** Below a bound `t` all of whose values have cofinality above `κ`, some
`f < t` has the property that the points `x` with `f < x ≤ t` meet at most one member of a
discrete family. -/
theorem exists_discrete_family_cone {ι : Type*} (H : ι → Set (Space P))
    (hH : IsDiscreteFamily H) (t : Idx κ → Ordinal.{0})
    (ht : ∀ i, κ < (t i).cof) (htop : ∀ i, t i ≤ P.top i) :
    ∃ f : Idx κ → Ordinal.{0}, (∀ i, f i < t i) ∧
      ∀ j j', ∀ x ∈ H j, ∀ y ∈ H j',
        (∀ i, x.coord i ≤ t i) → (∀ i, y.coord i ≤ t i) →
        (∀ i, f i < x.coord i) → (∀ i, f i < y.coord i) → j = j' := by
  classical
  choose f hf hfree using fun α ↦ exists_discrete_family_cone_of_cof_le H hH α t ht htop
  refine ⟨fun i ↦ ⨆ α, f α i, fun i ↦ iSup_lt_of_mk_le Params.mk_idx.le (ht i) fun α ↦ hf α i,
    ?_⟩
  intro j j' x hx y hy hxt hyt hfx hfy
  obtain ⟨γ₁, h₁⟩ := x.bounded
  obtain ⟨γ₂, h₂⟩ := y.bounded
  have hle (α i : Idx κ) : f α i ≤ ⨆ α, f α i := Ordinal.le_iSup (fun α ↦ f α i) α
  exact hfree (max γ₁ γ₂) j j' x hx y hy hxt hyt
    (fun i ↦ (h₁ i).trans (P.lam_strictMono.monotone (le_max_left _ _)))
    (fun i ↦ (h₂ i).trans (P.lam_strictMono.monotone (le_max_right _ _)))
    (fun i ↦ (hle _ i).trans_lt (hfx i)) fun i ↦ (hle _ i).trans_lt (hfy i)

end TopologyByExample.KappaDowker
