/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.TychonoffPlank
public import LeanPool.TopologyByExample.Theorems.FortissimoSpaces
public import LeanPool.TopologyByExample.Theorems.Paracompactness

/-!
# Deleted products: the planks are neither normal nor countably paracompact

Let `X` be a T₁ space and `p` a point of `X` such that any countably many neighbourhoods of `p`
have a common point other than `p`; let `Y` be a Hausdorff space and `q` the limit of an injective
sequence `y` of points other than `q`. Then the product `X × Y` with the point `(p, q)` removed is
neither normal nor countably paracompact.

*Not normal.* The sets `A = (X ∖ {p}) × {q}` and `B = {p} × (Y ∖ {q})` are disjoint and closed in
the deleted product. If `U ⊇ B` is open, then for each `n` the points `x` with `(x, y n) ∈ U` form
a neighbourhood of `p`; a point `x ≠ p` common to all of them gives points `(x, y n)` of `U`
converging to `(x, q) ∈ A`, so every open set around `A` meets `U`.

*Not countably paracompact.* The sets `Fₙ = {p} × {y m : m ≥ n}` are closed, decreasing, with
empty intersection. If open sets `Gₙ ⊇ Fₙ` decrease, the same choice of `x` puts `(x, y m)` in
`Gₘ ⊆ Gₙ` for `m ≥ n`, so `(x, q)` lies in the closure of every `Gₙ`.

The hypothesis on `p` holds for the point `ω₁` of `[0, ω₁]` (a countable intersection of
neighbourhoods contains a tail of the countable ordinals), for the new point of a fortissimo space
on an uncountable set (a countable intersection of cocountable sets is cocountable) and for the
point at infinity of the Fort space on an uncountable set (a countable intersection of cofinite
sets is cocountable). With `Y = [0, ω]` and `q = ω` this covers the deleted Tychonoff, Dieudonné
and Thomas planks.

## Main statements

* `TopologyByExample.not_normalSpace_compl_singleton_prod`: the deleted product is not normal.
* `TopologyByExample.not_normalSpace_and_not_countablyParacompactSpace_compl_singleton_prod`: it is
  neither normal nor countably paracompact.
* `TopologyByExample.OmegaOnePlusOne.exists_ne_infty_forall_mem`,
  `TopologyByExample.Fortissimo.exists_ne_point_forall_mem`,
  `TopologyByExample.FortSpaces.exists_ne_infty_forall_mem`: the hypothesis on `p` for the three
  points above.

## Tags

deleted product, plank, normal space, countably paracompact

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology

namespace TopologyByExample

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The row through `y'` of a deleted product, as a map into it: `x ↦ (x, y')` for `y' ≠ q`. -/
private def deletedRow {p : X} {q : Y} (y' : Y) (hy' : y' ≠ q) : X → ({(p, q)}ᶜ : Set (X × Y)) :=
  fun x ↦ ⟨(x, y'), fun h ↦ hy' (congrArg Prod.snd h)⟩

/-- The rows of a deleted product away from `q` are continuous. -/
private theorem continuous_deletedRow {p : X} {q : Y} (y' : Y) (hy' : y' ≠ q) :
    Continuous (deletedRow (p := p) y' hy') :=
  (continuous_id.prodMk continuous_const).subtype_mk _

/-- The column through `x` of a deleted product, as a map into it: `y' ↦ (x, y')` for `x ≠ p`. -/
private def deletedCol {p : X} {q : Y} (x : X) (hx : x ≠ p) : Y → ({(p, q)}ᶜ : Set (X × Y)) :=
  fun y' ↦ ⟨(x, y'), fun h ↦ hx (congrArg Prod.fst h)⟩

/-- The columns of a deleted product away from `p` are continuous. -/
private theorem continuous_deletedCol {p : X} {q : Y} (x : X) (hx : x ≠ p) :
    Continuous (deletedCol (q := q) x hx) :=
  (continuous_const.prodMk continuous_id).subtype_mk _

/-- **A deleted product is not normal.** Let `p ∈ X` and `q ∈ Y` be closed points such that any
countably many neighbourhoods of `p` have a common point other than `p`, and `q` is the limit of a
sequence of points other than `q`. Then `(X × Y) ∖ {(p, q)}` is not normal: `(X ∖ {p}) × {q}` and
`{p} × (Y ∖ {q})` are disjoint closed sets without disjoint neighbourhoods. -/
theorem not_normalSpace_compl_singleton_prod [T1Space X] [T1Space Y] {p : X} {q : Y}
    (hp : ∀ N : ℕ → Set X, (∀ n, N n ∈ 𝓝 p) → ∃ x, x ≠ p ∧ ∀ n, x ∈ N n)
    {y : ℕ → Y} (hyq : ∀ n, y n ≠ q) (hy : Tendsto y atTop (𝓝 q)) :
    ¬NormalSpace ({(p, q)}ᶜ : Set (X × Y)) := by
  intro _
  set D : Set (X × Y) := {(p, q)}ᶜ
  have hA : IsClosed {d : D | d.val.2 = q} :=
    isClosed_singleton.preimage (continuous_snd.comp continuous_subtype_val)
  have hB : IsClosed {d : D | d.val.1 = p} :=
    isClosed_singleton.preimage (continuous_fst.comp continuous_subtype_val)
  have hAB : Disjoint {d : D | d.val.2 = q} {d : D | d.val.1 = p} :=
    disjoint_left.2 fun d h₁ h₂ ↦ d.property (Prod.ext h₂ h₁)
  obtain ⟨V, U, hV, hU, hAV, hBU, hVU⟩ := normal_separation hA hB hAB
  obtain ⟨x, hxp, hx⟩ := hp (fun n ↦ deletedRow (p := p) (y n) (hyq n) ⁻¹' U) fun n ↦
    ((hU.preimage (continuous_deletedRow _ _)).mem_nhds (hBU rfl))
  have ht : Tendsto (fun n ↦ deletedCol (q := q) x hxp (y n)) atTop
      (𝓝 (deletedCol (q := q) x hxp q)) :=
    ((continuous_deletedCol x hxp).tendsto q).comp hy
  obtain ⟨n, hn⟩ := (ht.eventually (hV.mem_nhds (hAV rfl))).exists
  exact disjoint_left.1 hVU hn (hx n)

/-- **A deleted product is neither normal nor countably paracompact.** Let `X` be T₁ and `Y`
Hausdorff, let `p ∈ X` be such that any countably many neighbourhoods of `p` have a common point
other than `p`, and let `y` be an injective sequence in `Y`, converging to `q`, with `y n ≠ q` for
every `n`. Then `(X × Y) ∖ {(p, q)}` is neither normal nor countably paracompact. -/
theorem not_normalSpace_and_not_countablyParacompactSpace_compl_singleton_prod [T1Space X]
    [T2Space Y] {p : X} {q : Y}
    (hp : ∀ N : ℕ → Set X, (∀ n, N n ∈ 𝓝 p) → ∃ x, x ≠ p ∧ ∀ n, x ∈ N n)
    {y : ℕ → Y} (hinj : y.Injective) (hyq : ∀ n, y n ≠ q) (hy : Tendsto y atTop (𝓝 q)) :
    ¬NormalSpace ({(p, q)}ᶜ : Set (X × Y)) ∧
      ¬CountablyParacompactSpace ({(p, q)}ᶜ : Set (X × Y)) := by
  refine ⟨not_normalSpace_compl_singleton_prod hp hyq hy, fun hX ↦ ?_⟩
  set D : Set (X × Y) := {(p, q)}ᶜ
  let F : ℕ → Set D := fun n ↦ {d | d.val.1 = p ∧ d.val.2 ∈ insert q (range fun m ↦ y (n + m))}
  have hFc (n : ℕ) : IsClosed (F n) := by
    have htail : Tendsto (fun m ↦ y (n + m)) atTop (𝓝 q) :=
      hy.comp (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.add_le_add_left h n)
        fun m ↦ ⟨m, Nat.le_add_left m n⟩)
    exact (isClosed_singleton.preimage (continuous_fst.comp continuous_subtype_val)).inter
      (htail.isCompact_insert_range.isClosed.preimage (continuous_snd.comp continuous_subtype_val))
  have hFa : Antitone F := by
    intro n k hnk d ⟨hd1, hd2⟩
    refine ⟨hd1, ?_⟩
    rcases hd2 with hd2 | ⟨m, hm⟩
    · exact Or.inl hd2
    · refine Or.inr ⟨k - n + m, ?_⟩
      simp only at hm ⊢
      rw [← hm]
      congr 1
      omega
  have hF : ⋂ n, F n = ∅ := by
    refine eq_empty_of_forall_notMem fun d hd ↦ ?_
    rw [mem_iInter] at hd
    have hq : d.val.2 ≠ q := fun h ↦ d.property (Prod.ext (hd 0).1 h)
    obtain ⟨m₀, hm₀⟩ := (hd 0).2.resolve_left hq
    obtain ⟨m₁, hm₁⟩ := (hd (m₀ + 1)).2.resolve_left hq
    have := hinj (hm₀.trans hm₁.symm)
    omega
  obtain ⟨G, hGo, hFG, hGa, hG⟩ := hX.exists_open_iInter_closure_eq_empty hFc hFa hF
  have hmem (m : ℕ) : deletedRow (p := p) (y m) (hyq m) p ∈ G m :=
    hFG m ⟨rfl, Or.inr ⟨0, by simp [deletedRow]⟩⟩
  obtain ⟨x, hxp, hx⟩ := hp (fun m ↦ deletedRow (p := p) (y m) (hyq m) ⁻¹' G m) fun m ↦
    ((hGo m).preimage (continuous_deletedRow _ _)).mem_nhds (hmem m)
  have ht : Tendsto (fun n ↦ deletedCol (q := q) x hxp (y n)) atTop
      (𝓝 (deletedCol (q := q) x hxp q)) :=
    ((continuous_deletedCol x hxp).tendsto q).comp hy
  have hcl (n : ℕ) : deletedCol (q := q) x hxp q ∈ closure (G n) :=
    mem_closure_of_tendsto ht (eventually_atTop.2 ⟨n, fun m hm ↦ hGa hm (hx m)⟩)
  have : deletedCol (q := q) x hxp q ∈ ⋂ n, closure (G n) := mem_iInter.2 hcl
  rwa [hG] at this

/-- In `[0, ω₁]`, modelled as `OnePoint OmegaOne`, any countably many neighbourhoods of `ω₁` have
a common countable ordinal: each contains every countable ordinal above some bound, and a countable
set of bounds is bounded. -/
theorem OmegaOnePlusOne.exists_ne_infty_forall_mem (N : ℕ → Set (OnePoint OmegaOne))
    (hN : ∀ n, N n ∈ 𝓝 (OnePoint.infty : OnePoint OmegaOne)) :
    ∃ x, x ≠ OnePoint.infty ∧ ∀ n, x ∈ N n := by
  choose b hb using fun n ↦ TychonoffPlank.exists_forall_lt_mem_of_mem_nhds_infty (hN n)
  obtain ⟨β, -, hβ⟩ := OmegaOne.exists_gt_and_forall_gt ⊥ b
  exact ⟨β, OnePoint.coe_ne_infty β, fun n ↦ hb n β (hβ n)⟩

/-- In a fortissimo space on an uncountable set, any countably many neighbourhoods of the new
point have a common point other than it: each has countable complement. -/
theorem Fortissimo.exists_ne_point_forall_mem {Z : Type*} [Uncountable Z]
    (N : ℕ → Set (Fortissimo Z)) (hN : ∀ n, N n ∈ 𝓝 (Fortissimo.point : Fortissimo Z)) :
    ∃ x, x ≠ Fortissimo.point ∧ ∀ n, x ∈ N n := by
  have hc : (⋃ n, (Fortissimo.some ⁻¹' N n)ᶜ).Countable :=
    countable_iUnion fun n ↦ (Fortissimo.mem_nhds_point_iff.1 (hN n)).2
  obtain ⟨z, hz⟩ : (⋃ n, (Fortissimo.some ⁻¹' N n)ᶜ)ᶜ.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
    exact _root_.not_countable (countable_univ_iff.1 (h ▸ hc))
  refine ⟨z, Fortissimo.some_ne_point z, fun n ↦ ?_⟩
  simp only [mem_compl_iff, mem_iUnion, mem_preimage, not_exists, not_not] at hz
  exact hz n

/-- In the Fort space `OnePoint Z` on an uncountable discrete space `Z`, any countably many
neighbourhoods of the point at infinity have a common point other than it: each has finite
complement. -/
theorem FortSpaces.exists_ne_infty_forall_mem {Z : Type*} [TopologicalSpace Z] [DiscreteTopology Z]
    [Uncountable Z] (N : ℕ → Set (OnePoint Z))
    (hN : ∀ n, N n ∈ 𝓝 (OnePoint.infty : OnePoint Z)) :
    ∃ x, x ≠ OnePoint.infty ∧ ∀ n, x ∈ N n := by
  have hfin (n : ℕ) : ((↑) ⁻¹' N n : Set Z)ᶜ.Finite := by
    have h := hN n
    rw [FortSpaces.nhds_infty_eq_cofinite, mem_sup, mem_map] at h
    exact h.1
  have hc : (⋃ n, ((↑) ⁻¹' N n : Set Z)ᶜ).Countable :=
    countable_iUnion fun n ↦ (hfin n).countable
  obtain ⟨z, hz⟩ : (⋃ n, ((↑) ⁻¹' N n : Set Z)ᶜ)ᶜ.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
    exact _root_.not_countable (countable_univ_iff.1 (h ▸ hc))
  refine ⟨z, OnePoint.coe_ne_infty z, fun n ↦ ?_⟩
  simp only [mem_compl_iff, mem_iUnion, mem_preimage, not_exists, not_not] at hz
  exact hz n

end TopologyByExample
