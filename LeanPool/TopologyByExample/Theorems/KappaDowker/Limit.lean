/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.KappaDowker.Basic
public import LeanPool.TopologyByExample.Theorems.KappaDowker.Cardinals

/-!
# Chains of length `λ_α` and their limits in Rudin's κ-Dowker space

Rudin's proofs of the main lemmas about the κ-Dowker space `Space P` share one pattern. The
coordinates are split into a set `N` of "low" coordinates and its complement. If a property can
always be realised above any point strictly below a bound `t`, a transfinite recursion of length
`λ_α` produces a chain of witnesses that increases strictly on the coordinates outside `N`, while
on `N` the witnesses lie above a prescribed cofinal sequence of bounds. The chain then has a limit
point: it equals `t` on `N` and the supremum of the chain elsewhere, and every neighbourhood of it
contains an entire stage of the chain.

The cofinal bounds on `N` are organised by a recurrent enumeration of the `κ`-tuples of indices
below `λ_α` (there are only `λ_α` of them, as `λ_α ^ κ = λ_α`): each tuple recurs arbitrarily late,
so whichever tuple of bounds a neighbourhood demands is eventually met.

## Main results

* `TopologyByExample.KappaDowker.exists_chain`: the transfinite recursion of length `λ_α`.
* `TopologyByExample.KappaDowker.exists_mixed_limit`: the limit point of such a chain.
* `TopologyByExample.KappaDowker.exists_recurrent_tuple`: a recurrent enumeration of the
  `κ`-tuples of indices.
* `TopologyByExample.KappaDowker.exists_cofinal_family`: cofinal coordinate maps for the low
  coordinates.

This file follows the plan of, and generalises, the strict tail chains and their limits in
`TopologyByExample.Spaces.RudinPart01` and `TopologyByExample.Spaces.RudinPart02`,
which formalize Rudin's original Dowker space.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

noncomputable section

open Set
open Cardinal hiding univ

namespace TopologyByExample.KappaDowker

variable {κ : Cardinal.{0}} {P : Params κ}

/-- **Chain lemma.** If witnesses of a property `Good` of `J`-indexed families of points exist
strictly above every point strictly below `t`, with coordinates outside `N` staying below `t`, then
there is a chain of such families of length `λ_α` lying above the prescribed bounds `g0` on `N`
and increasing strictly outside `N`. -/
theorem exists_chain (α : Idx κ) {N : Set (Idx κ)} {t : Idx κ → Ordinal.{0}} {J : Type}
    (hJ : #J ≤ κ) (Good : (J → Space P) → Prop) (g0 : P.Index α → Idx κ → Ordinal.{0})
    (hg0 : ∀ δ, ∀ β ∈ N, g0 δ β < t β) (hM : ∀ β ∉ N, P.lam α < (t β).cof)
    (hext : ∀ f : Idx κ → Ordinal.{0}, (∀ β, f β < t β) → ∃ p : J → Space P, Good p ∧
      (∀ j β, f β < (p j).coord β) ∧ ∀ j, ∀ β ∉ N, (p j).coord β < t β) :
    ∃ q : P.Index α → J → Space P, (∀ δ, Good (q δ)) ∧
      (∀ δ j, ∀ β ∈ N, g0 δ β < (q δ j).coord β) ∧
      (∀ δ δ', δ < δ' → ∀ j j', ∀ β ∉ N, (q δ j).coord β < (q δ' j').coord β) ∧
      ∀ δ j, ∀ β ∉ N, (q δ j).coord β < t β := by
  classical
  let T := {p : J → Space P // Good p ∧ ∀ j, ∀ β ∉ N, (p j).coord β < t β}
  have hsize (δ : P.Index α) : #(Iio δ × J) < P.lam α := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.mul_lt_of_lt (P.aleph0_le_lam α) (P.mk_Iio_index_lt α δ)
      (hJ.trans_lt (P.lt_lam α))
  have stage (δ : P.Index α) (prev : ∀ γ, γ < δ → T) : ∃ p : T,
      (∀ j, ∀ β ∈ N, g0 δ β < (p.val j).coord β) ∧
      ∀ γ (hγ : γ < δ) j j', ∀ β ∉ N, ((prev γ hγ).val j).coord β < (p.val j').coord β := by
    let f : Idx κ → Ordinal.{0} := fun β ↦ if β ∈ N then g0 δ β else
      ⨆ z : Iio δ × J, ((prev z.1.val z.1.property).val z.2).coord β
    have hf (β : Idx κ) : f β < t β := by
      by_cases hβ : β ∈ N
      · simpa only [f, hβ, ↓reduceIte] using hg0 δ β hβ
      · simp only [f, hβ, ↓reduceIte]
        exact Ordinal.iSup_lt_of_lt_cof ((hsize δ).trans (hM β hβ))
          fun z ↦ (prev z.1.val z.1.property).property.2 z.2 β hβ
    obtain ⟨p, hgood, hlow, hpM⟩ := hext f hf
    refine ⟨⟨p, hgood, hpM⟩, fun j β hβ ↦ ?_, fun γ hγ j j' β hβ ↦ ?_⟩
    · simpa only [f, hβ, ↓reduceIte] using hlow j β
    · have h := hlow j' β
      simp only [f, hβ, ↓reduceIte] at h
      exact (Ordinal.le_iSup (fun z : Iio δ × J ↦ ((prev z.1.val z.1.property).val z.2).coord β)
        (⟨γ, hγ⟩, j)).trans_lt h
  let q : P.Index α → T := wellFounded_lt.fix fun δ prev ↦ (stage δ prev).choose
  have hq (δ : P.Index α) :
      (∀ j, ∀ β ∈ N, g0 δ β < ((q δ).val j).coord β) ∧
      ∀ γ, γ < δ → ∀ j j', ∀ β ∉ N, ((q γ).val j).coord β < ((q δ).val j').coord β := by
    have he : q δ = (stage δ (fun γ _ ↦ q γ)).choose := by
      dsimp only [q]
      rw [WellFounded.fix_eq]
    rw [he]
    exact (stage δ (fun γ _ ↦ q γ)).choose_spec
  exact ⟨fun δ ↦ (q δ).val, fun δ ↦ (q δ).property.1, fun δ ↦ (hq δ).1,
    fun δ δ' h ↦ (hq δ').2 δ h, fun δ ↦ (q δ).property.2⟩

/-- **Mixed limit.** A chain of length `λ_α` that increases strictly outside `N`, lies below `t`
on `N`, and lies above the recurrently enumerated cofinal bounds `s β (r δ β)` on `N`, has a limit
point: it equals `t` on `N`, lies above the whole chain outside `N`, and each of its
neighbourhoods contains a whole stage of the chain. -/
theorem exists_mixed_limit {α : Idx κ} {N : Set (Idx κ)} {t : Idx κ → Ordinal.{0}} {J : Type}
    [Nonempty J] (r : P.Index α → Idx κ → P.Index α) (hr : ∀ a b, ∃ c, a < c ∧ r c = b)
    (s : Idx κ → P.Index α → Ordinal.{0}) (hs : ∀ β ∈ N, ∀ b < t β, ∃ i, b < s β i)
    (hN : ∀ β ∈ N, κ < (t β).cof ∧ (t β).cof ≤ P.lam α ∧ t β ≤ P.top β)
    (q : P.Index α → J → Space P) (hqN : ∀ δ j, ∀ β ∈ N, (q δ j).coord β ≤ t β)
    (hqs : ∀ δ j, ∀ β ∈ N, s β (r δ β) < (q δ j).coord β)
    (hstrict : ∀ δ δ', δ < δ' → ∀ j j', ∀ β ∉ N, (q δ j).coord β < (q δ' j').coord β) :
    ∃ x : Space P, (∀ β ∈ N, x.coord β = t β) ∧
      (∀ β ∉ N, ∀ δ j, (q δ j).coord β ≤ x.coord β) ∧
      ∀ U : Set (Space P), IsOpen U → x ∈ U → ∃ δ, ∀ j, q δ j ∈ U := by
  classical
  let j0 : J := Classical.arbitrary J
  let sup : Idx κ → Ordinal.{0} := fun β ↦ ⨆ δ, (q δ j0).coord β
  have hsupcof (β : Idx κ) (hβ : β ∉ N) : (sup β).cof = P.lam α := by
    rw [Ordinal.cof_iSup (fun δ δ' h ↦ hstrict δ δ' h j0 j0 β hβ), Ordinal.cof_toType,
      (P.lam_isRegular α).cof_ord]
  let c : Idx κ → Ordinal.{0} := fun β ↦ if β ∈ N then t β else sup β
  have hcN (β : Idx κ) (hβ : β ∈ N) : c β = t β := by simp only [c, hβ, ↓reduceIte]
  have hcM (β : Idx κ) (hβ : β ∉ N) : c β = sup β := by simp only [c, hβ, ↓reduceIte]
  have hle (β : Idx κ) : c β ≤ P.top β := by
    by_cases hβ : β ∈ N
    · rw [hcN β hβ]
      exact (hN β hβ).2.2
    · rw [hcM β hβ]
      exact Ordinal.iSup_le fun δ ↦ (q δ j0).le_top β
  have hcof (β : Idx κ) : κ < (c β).cof ∧ (c β).cof ≤ P.lam α := by
    by_cases hβ : β ∈ N
    · rw [hcN β hβ]
      exact ⟨(hN β hβ).1, (hN β hβ).2.1⟩
    · rw [hcM β hβ, hsupcof β hβ]
      exact ⟨P.lt_lam α, le_rfl⟩
  let x : Space P := ⟨c, hle, fun β ↦ (hcof β).1, ⟨α, fun β ↦ (hcof β).2⟩⟩
  have hqx (δ : P.Index α) (j : J) (β : Idx κ) (hβ : β ∉ N) : (q δ j).coord β ≤ x.coord β := by
    change _ ≤ c β
    rw [hcM β hβ]
    obtain ⟨δ', hδ'⟩ := exists_gt δ
    exact (hstrict δ δ' hδ' j j0 β hβ).le.trans
      (Ordinal.le_iSup (fun δ ↦ (q δ j0).coord β) δ')
  refine ⟨x, hcN, fun β hβ δ j ↦ hqx δ j β hβ, ?_⟩
  intro U hU hxU
  obtain ⟨l, hl, hlU⟩ := Space.exists_box_self_subset hU hxU
  have tuple_exists (β : Idx κ) : ∃ i : P.Index α, β ∈ N → l β < s β i := by
    by_cases hβ : β ∈ N
    · obtain ⟨i, hi⟩ := hs β hβ (l β) (by simpa only [x, hcN β hβ] using hl β)
      exact ⟨i, fun _ ↦ hi⟩
    · exact ⟨Classical.arbitrary _, fun h ↦ (hβ h).elim⟩
  choose R hR using tuple_exists
  have stage_exists (β : Idx κ) : ∃ δ : P.Index α, β ∉ N → l β < (q δ j0).coord β := by
    by_cases hβ : β ∈ N
    · exact ⟨Classical.arbitrary _, fun h ↦ (h hβ).elim⟩
    · have h : l β < sup β := by simpa only [x, hcM β hβ] using hl β
      obtain ⟨δ, hδ⟩ := Ordinal.lt_iSup_iff.1 h
      exact ⟨δ, fun _ ↦ hδ⟩
  choose a ha using stage_exists
  obtain ⟨b, hb⟩ := P.exists_index_above α (by rw [Params.mk_idx]; exact P.lt_lam α) a
  obtain ⟨d, hbd, hrd⟩ := hr b R
  refine ⟨d, fun j ↦ hlU fun β ↦ ⟨?_, ?_⟩⟩
  · by_cases hβ : β ∈ N
    · have h := hqs d j β hβ
      rw [hrd] at h
      exact (hR β hβ).trans h
    · exact (ha β hβ).trans (hstrict (a β) d ((hb β).trans hbd) j0 j β hβ)
  · by_cases hβ : β ∈ N
    · change _ ≤ c β
      rw [hcN β hβ]
      exact hqN d j β hβ
    · exact hqx d j β hβ

/-- The `κ`-tuples of indices below `λ_α` admit a recurrent enumeration of length `λ_α`. -/
theorem exists_recurrent_tuple (P : Params κ) (α : Idx κ) :
    ∃ r : P.Index α → Idx κ → P.Index α, ∀ a b, ∃ c, a < c ∧ r c = b :=
  P.exists_recurrent_map α _ (P.mk_tuple_le α)

/-- Each coordinate whose bound `t β` has cofinality in `(κ, λ_α]` carries a cofinal map
from the index type of length `λ_α`. -/
theorem exists_cofinal_family (P : Params κ) (α : Idx κ) {N : Set (Idx κ)}
    {t : Idx κ → Ordinal.{0}} (hN : ∀ β ∈ N, κ < (t β).cof ∧ (t β).cof ≤ P.lam α) :
    ∃ s : Idx κ → P.Index α → Ordinal.{0}, ∀ β ∈ N,
      (∀ i, s β i < t β) ∧ ∀ b < t β, ∃ i, b < s β i := by
  classical
  have h (β : Idx κ) : ∃ s : P.Index α → Ordinal.{0}, β ∈ N →
      (∀ i, s i < t β) ∧ ∀ b < t β, ∃ i, b < s i := by
    by_cases hβ : β ∈ N
    · have hlim : Order.IsSuccLimit (t β) := Ordinal.one_lt_cof_iff.1
        ((Cardinal.one_lt_aleph0.trans_le P.aleph0_le).trans (hN β hβ).1)
      obtain ⟨s, hs⟩ := P.exists_cofinal_map α hlim (hN β hβ).2
      exact ⟨s, fun _ ↦ hs⟩
    · exact ⟨fun _ ↦ 0, fun h ↦ (hβ h).elim⟩
  choose s hs using h
  exact ⟨s, hs⟩

end TopologyByExample.KappaDowker
