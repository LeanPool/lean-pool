/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.KalaiD5.Geometry.FewFacets

/-!
# Polytopes with `d + 2` facets: simple vertices and the `K_{p,q}` step

* `PolytopeSet.natCard_facets_mem_eq_of_forall_not_isPyramid`: if a
  `d`-polytope `X` has `d + 2` facets and is not a pyramid with apex `v`, a vertex `v` lies in
  exactly `d` facets. At least `d` by `PolytopeSet.finrank_le_natCard_facets_mem`, at most `d + 1`
  by `PolytopeSet.natCard_facets_mem_add_one_le`, and `d + 1` would make `X` a pyramid with apex `v`
  by `PolytopeSet.natCard_facets_mem_add_one_eq_iff`. Only the apex `v` is excluded; the
  form `∀ R a, ¬ IsPyramid X R a` follows by instantiation.
* `exists_completeBipartite`: a finite simple graph with an edge, in
  which every edge `ab` and every `c ∉ {a, b}` has exactly one of `ac`, `bc` an edge, and every
  vertex is avoided by some edge, is complete bipartite with both sides of size at least `2`. Pure
  combinatorics; `S` is the neighbourhood of an endpoint `b` of an edge.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace PolytopeSet

/-- If a `d`-polytope `X` has `d + 2` facets and is not a pyramid with apex `v`, then a vertex `v`
lies in exactly `d` facets. Only the apex `v` is excluded:
the hypothesis `∀ R a, ¬ IsPyramid X R a` gives `hnp` by instantiation. -/
theorem natCard_facets_mem_eq_of_forall_not_isPyramid {X : Set E} {d : ℕ} {v : E}
    (hX : PolytopeSet X) (hd : finrank ℝ (vectorSpan ℝ X) = d)
    (hq : Nat.card {G : Face X // G.rank = d} = d + 2) (hnp : ∀ R : Set E, ¬ IsPyramid X R v)
    (hv : v ∈ extremePoints ℝ X) :
    Nat.card {G : Face X // G.rank = d ∧ v ∈ (G : Set E)} = d := by
  subst hd
  have h1 := hX.finrank_le_natCard_facets_mem hv
  have h2 := hX.natCard_facets_mem_add_one_le hv
  have h3 := (hX.natCard_facets_mem_add_one_eq_iff hv).not.2 (not_exists.2 hnp)
  omega

end PolytopeSet

section CompleteBipartite

variable {α : Type*}

/-- A finite simple graph with an edge such that, for every edge `ab` and every `c ∉ {a, b}`,
exactly one of `ac`, `bc` is an edge, and such that every vertex is avoided by some edge, is
complete bipartite between a set `s` and its complement, each of size at least two (the `K_{p,q}`
step for polytopes with `d + 2` facets). -/
theorem exists_completeBipartite [Finite α] (H : SimpleGraph α)
    (htriple : ∀ a b c, H.Adj a b → c ≠ a → c ≠ b → (H.Adj a c ↔ ¬ H.Adj b c))
    (hedge : ∃ a b, H.Adj a b) (hcover : ∀ a, ∃ b c, H.Adj b c ∧ a ≠ b ∧ a ≠ c) :
    ∃ s : Set α, 2 ≤ s.ncard ∧ 2 ≤ sᶜ.ncard ∧ ∀ a b, H.Adj a b ↔ (a ∈ s ↔ b ∉ s) := by
  obtain ⟨a, b, hab⟩ := hedge
  -- `s` is the neighbourhood of `b`.
  have key : ∀ x y, H.Adj b x → ¬ H.Adj b y → H.Adj x y := fun x y hx hy ↦ by
    by_cases hyb : y = b
    · subst hyb
      exact hx.symm
    · have hyx : y ≠ x := fun h ↦ hy (h ▸ hx)
      exact not_not.1 (fun h ↦ hy ((htriple b x y hx hyb hyx).2 h))
  have iff_adj : ∀ x y, H.Adj x y ↔ (H.Adj b x ↔ ¬ H.Adj b y) := fun x y ↦ by
    constructor
    · intro hxy
      by_cases hxb : x = b
      · subst hxb
        simp [hxy]
      by_cases hyb : y = b
      · subst hyb
        simp [hxy.symm]
      have := htriple x y b hxy (Ne.symm hxb) (Ne.symm hyb)
      simpa [H.adj_comm] using this
    · intro h
      by_cases hx : H.Adj b x
      · exact key x y hx (h.1 hx)
      · have hy : H.Adj b y := not_not.1 (fun hy ↦ hx (h.2 hy))
        exact (key y x hy hx).symm
  -- each edge has exactly one endpoint in `s`; so edges avoiding `a ∈ s` (resp. `b ∉ s`) give a
  -- second point of `s` (resp. `sᶜ`)
  have hex : ∀ x y, H.Adj x y → (H.Adj b x ∨ H.Adj b y) ∧ (¬ H.Adj b x ∨ ¬ H.Adj b y) :=
    fun x y h ↦ by
      have := (iff_adj x y).1 h
      tauto
  refine ⟨{x | H.Adj b x}, ?_, ?_, fun x y ↦ iff_adj x y⟩
  · obtain ⟨p, q, hpq, hap, haq⟩ := hcover a
    refine (Set.one_lt_ncard_iff (Set.toFinite _)).2 ?_
    rcases (hex p q hpq).1 with hp | hq
    · exact ⟨a, p, hab.symm, hp, hap⟩
    · exact ⟨a, q, hab.symm, hq, haq⟩
  · obtain ⟨p, q, hpq, hbp, hbq⟩ := hcover b
    refine (Set.one_lt_ncard_iff (Set.toFinite _)).2 ?_
    rcases (hex p q hpq).2 with hp | hq
    · exact ⟨b, p, H.loopless.irrefl b, hp, hbp⟩
    · exact ⟨b, q, H.loopless.irrefl b, hq, hbq⟩

end CompleteBipartite

end KalaiD5
