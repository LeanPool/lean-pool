/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.TwentySevenLines.SkewTriples
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Sixes of skew lines

A *six* is a set of six pairwise skew lines, such as the six exceptional curves `a₀, …, a₅` of a
presentation of the cubic surface as a blow-up of the plane.

## Main results

* `two_sixes`: every skew triple lies in exactly two sixes;
* `card_sixes`: there are `72` sixes.

## Implementation notes

The sixes containing a skew triple `τ` are the unions `τ ∪ σ`, for `σ` a skew triple of lines
skew to every line of `τ`. For `τ = {a₀, a₁, a₂}` there are two of them, `{a₃, a₄, a₅}` and
`{c₃₄, c₃₅, c₄₅}`, and transitivity on skew triples gives the general case. The number `72` then
comes by double counting against the `720` skew triples: a six contains `C(6, 3) = 20` of them.
A direct enumeration of the `6`-subsets of `Fin 27` would be too large for the kernel.
-/

@[expose] public section

namespace LeanPool.TwentySevenLines

/-- The sixes: sets of six pairwise skew lines. -/
def sixes : Finset (Finset (Fin 27)) :=
  (Finset.univ.powersetCard 6).filter fun s => ∀ x ∈ s, ∀ y ∈ s, ¬ meetGraph.Adj x y

theorem mem_sixes {B : Finset (Fin 27)} :
    B ∈ sixes ↔ B.card = 6 ∧ ∀ x ∈ B, ∀ y ∈ B, ¬ meetGraph.Adj x y := by
  simp [sixes, Finset.mem_powersetCard]

/-- The lines outside `τ` skew to every line of `τ`. -/
def skewTo (τ : Finset (Fin 27)) : Finset (Fin 27) :=
  Finset.univ.filter fun x => x ∉ τ ∧ ∀ y ∈ τ, ¬ meetGraph.Adj x y

/-- The skew triples disjoint from `τ` whose union with `τ` is pairwise skew. -/
def skewExtensions (τ : Finset (Fin 27)) : Finset (Finset (Fin 27)) :=
  ((skewTo τ).powersetCard 3).filter fun σ => ∀ x ∈ σ, ∀ y ∈ σ, ¬ meetGraph.Adj x y

theorem skewExtensions_baseTriple : (skewExtensions baseTriple).card = 2 := by
  decide +kernel

theorem image_mem_sixes (h : meetGraph ≃g meetGraph) {B : Finset (Fin 27)} (hB : B ∈ sixes) :
    B.image h ∈ sixes := by
  rw [mem_sixes] at hB ⊢
  refine ⟨by rw [Finset.card_image_of_injective _ h.injective, hB.1], fun x hx y hy => ?_⟩
  rw [Finset.mem_image] at hx hy
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  rw [h.map_adj_iff]
  exact hB.2 u hu v hv

theorem mem_skewExtensions {τ σ : Finset (Fin 27)} (h : σ ∈ skewExtensions τ) :
    σ.card = 3 ∧ Disjoint τ σ ∧ (∀ x ∈ σ, ∀ y ∈ τ, ¬ meetGraph.Adj x y) ∧
      ∀ x ∈ σ, ∀ y ∈ σ, ¬ meetGraph.Adj x y := by
  rw [skewExtensions, Finset.mem_filter, Finset.mem_powersetCard] at h
  obtain ⟨⟨hL, h3⟩, hd⟩ := h
  have hL' : ∀ x ∈ σ, x ∉ τ ∧ ∀ y ∈ τ, ¬ meetGraph.Adj x y := fun x hx => by
    have := hL hx
    rw [skewTo, Finset.mem_filter] at this
    exact this.2
  exact ⟨h3, Finset.disjoint_left.2 fun x hx hxσ => (hL' x hxσ).1 hx,
    fun x hx => (hL' x hx).2, hd⟩

/-- The sixes containing a skew triple `τ` are the `τ ∪ σ`, `σ ∈ skewExtensions τ`. -/
theorem sixes_above {τ : Finset (Fin 27)} (hτ : τ ∈ skewTriples) :
    (sixes.filter (τ ⊆ ·)).card = (skewExtensions τ).card := by
  rw [mem_skewTriples] at hτ
  refine Finset.card_nbij' (fun B => B \ τ) (fun σ => τ ∪ σ) ?_ ?_ ?_ ?_
  · intro B hB
    rw [Finset.mem_coe, Finset.mem_filter, mem_sixes] at hB
    obtain ⟨⟨h6, hd⟩, hτB⟩ := hB
    rw [Finset.mem_coe, skewExtensions, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨fun x hx => ?_, ?_⟩, fun x hx y hy =>
      hd x (Finset.mem_sdiff.1 hx).1 y (Finset.mem_sdiff.1 hy).1⟩
    · rw [Finset.mem_sdiff] at hx
      rw [skewTo, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hx.2, fun y hy => hd x hx.1 y (hτB hy)⟩
    · rw [Finset.card_sdiff_of_subset hτB, h6, hτ.1]
  · intro σ hσ
    obtain ⟨h3, hdis, hst, hss⟩ := mem_skewExtensions hσ
    rw [Finset.mem_coe, Finset.mem_filter, mem_sixes]
    refine ⟨⟨by rw [Finset.card_union_of_disjoint hdis, hτ.1, h3], fun x hx y hy => ?_⟩,
      Finset.subset_union_left⟩
    rcases Finset.mem_union.1 hx with hx | hx <;> rcases Finset.mem_union.1 hy with hy | hy
    · exact hτ.2 x hx y hy
    · exact fun h => hst y hy x hx h.symm
    · exact hst x hx y hy
    · exact hss x hx y hy
  · intro B hB
    exact Finset.union_sdiff_of_subset (Finset.mem_filter.1 hB).2
  · intro σ hσ
    exact Finset.union_sdiff_cancel_left (mem_skewExtensions hσ).2.1

/-- **Every skew triple lies in exactly two sixes.** -/
theorem two_sixes : ∀ τ ∈ skewTriples, (sixes.filter (τ ⊆ ·)).card = 2 :=
  fun τ hτ => by
    obtain ⟨h, rfl⟩ := exists_iso_skewTriple hτ
    rw [card_filter_image sixes (fun k _ hX => image_mem_sixes k hX) h,
      sixes_above baseTriple_mem, skewExtensions_baseTriple]

/-- **There are `72` sixes.** -/
theorem card_sixes : sixes.card = 72 := by
  have h := Finset.card_mul_eq_card_mul (s := sixes) (t := skewTriples) (r := fun B τ => τ ⊆ B)
    (m := 20) (n := 2) (fun B hB => ?_) (fun τ hτ => ?_)
  · rw [card_skewTriples] at h
    omega
  · rw [mem_sixes] at hB
    have : skewTriples.filter (· ⊆ B) = B.powersetCard 3 := by
      ext τ
      rw [Finset.mem_filter, mem_skewTriples, Finset.mem_powersetCard]
      exact ⟨fun h => ⟨h.2, h.1.1⟩,
        fun h => ⟨⟨h.2, fun x hx y hy => hB.2 x (h.1 hx) y (h.1 hy)⟩, h.1⟩⟩
    change (skewTriples.filter (· ⊆ B)).card = 20
    rw [this, Finset.card_powersetCard, hB.1]
    rfl
  · change (sixes.filter (τ ⊆ ·)).card = 2
    exact two_sixes τ hτ

end LeanPool.TwentySevenLines
