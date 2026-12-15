/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.Morita.Defs

/-!
# Nonshrinking ω₁-covers and nonnormal products

Let `κ ≥ ℵ₁` and let `Z` carry a nonshrinking ω₁-cover `W μ` for `κ` (`NonshrinkingCover κ Z`).
Let `Y` be a `T₁` space with at most `κ` points, `A α` (`α < ω₁`) an increasing family of subsets of
`Y`, and `y` a point in the closure of `⋃ α, A α` but in the closure of no single `A α`. Then
`Z × Y` is not normal.

Write `L α` for the complement of `W α`. The sets `K₀ = Z × {y}` and
`K₁ = ⋃ α, L α × closure (A α)` are disjoint, since `y` lies in no `closure (A α)`. The set `K₁` is
closed: given a point `(x, z)` of its closure, let `γ` be least with `x ∈ W γ`; continuity of the
cover at limits gives `ν < γ` with `x ∈ W (succ ν)`. The open set `W (succ ν) × Y` only meets
the terms of `K₁` with `α ≤ ν`, all inside `Z × closure (A ν)`, so `z ∈ closure (A ν)`, while
`x ∉ W ν` by minimality of `γ`. If `Z × Y` were normal, take disjoint open sets `U ⊇ K₀` and
`U' ⊇ K₁`. For `b ∈ A α` the closed set of `x` with `(x, b) ∉ U'` lies in `W α`. These at most
`κ` closed sets do not cover `Z`; but for an uncovered `x`, the point `(x, y)` lies in `U`, so
some `(x, b)` with `b ∈ A α` lies in `U`, hence outside `U'`: a contradiction.

## Main results

* `TopologyByExample.Morita.not_normalSpace_prod_of_nonshrinking`.

## References

* K. Chiba, T. C. Przymusiński, M. E. Rudin, Normality of product spaces and Morita's
  conjectures, Topology Appl. 22 (1986) 19–32, Lemma 3.

The proof follows that lemma, stated here for any space with a nonshrinking ω₁-cover (the paper
states it for a particular space). We put the closures of the sets `A α` into `K₁` and use
continuity of the cover at limit stages to see that `K₁` is closed; Balogh's cover has this
property, and we include it in `NonshrinkingCover`.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open Set Topology
open scoped Cardinal

namespace TopologyByExample.Morita

/-- **Chiba–Przymusiński–Rudin, Lemma 3** (in this generality). If `Z` has a nonshrinking ω₁-cover
for `κ ≥ ℵ₁`, and the `T₁` space `Y` has at most `κ` points and an increasing ω₁-family of subsets
`A α` with a point `y` in the closure of the union but in the closure of no `A α`, then `Z × Y` is
not normal. -/
theorem not_normalSpace_prod_of_nonshrinking {Z Y : Type} [TopologicalSpace Z]
    [TopologicalSpace Y] [T1Space Y] {κ : Cardinal.{0}} (hκ : ℵ₁ ≤ κ) (hY : #Y ≤ κ)
    (C : NonshrinkingCover κ Z) (A : Omega1 → Set Y) (hA : Monotone A) (y : Y)
    (hy : y ∈ closure (⋃ α, A α)) (hy' : ∀ α, y ∉ closure (A α)) : ¬ NormalSpace (Z × Y) := by
  intro hN
  set K₀ : Set (Z × Y) := univ ×ˢ {y} with hK₀
  set K₁ : Set (Z × Y) := ⋃ α, (C.W α)ᶜ ×ˢ closure (A α) with hK₁
  have hK₀c : IsClosed K₀ := isClosed_univ.prod isClosed_singleton
  have hK₁c : IsClosed K₁ := by
    refine closure_subset_iff_isClosed.1 fun p hp ↦ ?_
    have hex : {γ | p.1 ∈ C.W γ}.Nonempty := mem_iUnion.1 (C.cover.symm ▸ mem_univ p.1)
    set γ := wellFounded_lt.min _ hex
    have hγ : p.1 ∈ C.W γ := wellFounded_lt.min_mem _ hex
    obtain ⟨ν, hνγ, hν⟩ := C.cont p.1 γ hγ
    have hxν : p.1 ∉ C.W ν := fun h ↦ wellFounded_lt.not_lt_min {γ | p.1 ∈ C.W γ} (x := ν) h hνγ
    have hO : IsOpen (C.W (Order.succ ν) ×ˢ (univ : Set Y)) := (C.isOpen _).prod isOpen_univ
    have hsub : C.W (Order.succ ν) ×ˢ (univ : Set Y) ∩ K₁ ⊆ univ ×ˢ closure (A ν) := by
      rintro q ⟨⟨hq1, -⟩, hq⟩
      obtain ⟨α, hqα1, hqα2⟩ := mem_iUnion.1 hq
      refine ⟨mem_univ _, closure_mono (hA ?_) hqα2⟩
      refine Order.le_of_lt_succ (lt_of_not_ge fun h ↦ hqα1 (C.mono h hq1))
    have hpz : p ∈ closure (C.W (Order.succ ν) ×ˢ (univ : Set Y) ∩ K₁) :=
      hO.inter_closure ⟨⟨hν, mem_univ _⟩, hp⟩
    have hp2 : p.2 ∈ closure (A ν) :=
      (closure_minimal hsub (isClosed_univ.prod isClosed_closure) hpz).2
    exact mem_iUnion.2 ⟨ν, hxν, hp2⟩
  have hdisj : Disjoint K₀ K₁ := by
    refine disjoint_left.2 fun p hp0 hp1 ↦ ?_
    obtain ⟨α, -, hα⟩ := mem_iUnion.1 hp1
    exact hy' α (hp0.2 ▸ hα)
  obtain ⟨U, U', hU, hU', hK₀U, hK₁U', hUU'⟩ := normal_separation hK₀c hK₁c hdisj
  -- the closed sets indexed by pairs `(α, b)` with `b ∈ A α`
  let ι : Type := {q : Omega1 × Y // q.2 ∈ A q.1}
  let F : ι → Set Z := fun q ↦ (fun x ↦ (x, q.val.2)) ⁻¹' U'ᶜ
  have hι : #ι ≤ κ := by
    have hκ0 : ℵ₀ ≤ κ := Cardinal.aleph0_le_aleph 1 |>.trans hκ
    calc #ι ≤ #(Omega1 × Y) := Cardinal.mk_subtype_le _
      _ = #Omega1 * #Y := by rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
      _ ≤ κ * κ := by rw [mk_omega1]; exact mul_le_mul' hκ hY
      _ = κ := Cardinal.mul_eq_self hκ0
  have hFc : ∀ q, IsClosed (F q) := fun q ↦
    hU'.isClosed_compl.preimage (continuous_id.prodMk continuous_const)
  have hFW : ∀ q, ∃ μ, F q ⊆ C.W μ := fun q ↦ by
    refine ⟨q.val.1, fun x hx ↦ ?_⟩
    by_contra hxW
    exact hx (hK₁U' (mem_iUnion.2 ⟨q.val.1, hxW, subset_closure q.property⟩))
  obtain ⟨x, hx⟩ : ∃ x, x ∉ ⋃ q, F q := by
    by_contra h
    push Not at h
    exact C.noRefine ι F hι hFc hFW (eq_univ_of_forall h)
  have hxy : (x, y) ∈ U := hK₀U ⟨mem_univ _, rfl⟩
  have hnhds : (fun z ↦ (x, z)) ⁻¹' U ∈ 𝓝 y :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hU.mem_nhds hxy)
  obtain ⟨b, hbU, hb⟩ := mem_closure_iff_nhds.1 hy _ hnhds
  obtain ⟨α, hbα⟩ := mem_iUnion.1 hb
  refine hx (mem_iUnion.2 ⟨⟨(α, b), hbα⟩, ?_⟩)
  exact fun hU'b ↦ disjoint_left.1 hUU' hbU hU'b

end TopologyByExample.Morita
