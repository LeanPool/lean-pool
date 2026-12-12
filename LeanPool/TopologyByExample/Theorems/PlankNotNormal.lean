/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Order.WithTop
public import Mathlib.Topology.Separation.Regular

/-!
# Products that are not normal: the plank argument

The classical proof that `ω₁ × (ω₁ + 1)` is not normal separates nothing: the diagonal
`{(x, x)}` and the top edge `ω₁ × {ω₁}` are disjoint closed sets, and any open set `V` around the
top edge contains, above each `x`, a vertical segment `{x} × (b x, ω₁]`. Choosing `x₀ < x₁ < ⋯`
with `x (n + 1)` above `b (x n)`, the points `(x n, x (n + 1))` lie in `V` and converge to the
diagonal point `(z, z)`, where `z` is the supremum; so every open set around the diagonal meets
`V`.

The argument uses only the following: a continuous map `e : X → Y` into a Hausdorff space `Y`
(whose graph plays the diagonal) missing a point `y` of `Y` (whose horizontal line plays the top
edge), such that for every choice of neighbourhoods `N x` of `y`, one for each `x`, some convergent
sequence `u` in `X` has `e (u (n + 1)) ∈ N (u n)` for all `n`. We state it in that form, and
deduce it for a well order `W` without a greatest element in which every countable set is bounded
above, with `Y = WithTop W` (that is, `W + 1`) and `e` the inclusion. The case `W = ω₁` is the
space `ω₁ × (ω₁ + 1)`.

## Main statements

* `TopologyByExample.not_normalSpace_prod_of_forall_exists_tendsto`: the general argument.
* `TopologyByExample.not_normalSpace_prod_withTop`: for a well order `W` with no greatest element
  in which countable sets are bounded above, `W × WithTop W` is not normal.

The case of `ω₁` itself, `TopologyByExample.OmegaOne.not_normalSpace_prod_withTop`, is in
`TopologyByExample.Spaces.OmegaOne`.

## Tags

normal space, product, plank, first uncountable ordinal

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology

namespace TopologyByExample

/-- **The plank argument.** Let `e : X → Y` be continuous, with `Y` Hausdorff, and let `y` be a
point of `Y` not in the range of `e`. Suppose that for every family `N x` of neighbourhoods of `y`
there is a convergent sequence `u` in `X` with `e (u (n + 1)) ∈ N (u n)` for every `n`. Then
`X × Y` is not normal: the graph of `e` and `X × {y}` are disjoint closed sets without disjoint
neighbourhoods. -/
theorem not_normalSpace_prod_of_forall_exists_tendsto {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {e : X → Y} (he : Continuous e) {y : Y}
    (hy : ∀ x, e x ≠ y)
    (h : ∀ N : X → Set Y, (∀ x, N x ∈ 𝓝 y) →
      ∃ (u : ℕ → X) (z : X), Tendsto u atTop (𝓝 z) ∧ ∀ n, e (u (n + 1)) ∈ N (u n)) :
    ¬NormalSpace (X × Y) := by
  intro _
  have hA : IsClosed {p : X × Y | e p.1 = p.2} := isClosed_eq (he.comp continuous_fst)
    continuous_snd
  have hB : IsClosed {p : X × Y | p.2 = y} := isClosed_eq continuous_snd continuous_const
  have hAB : Disjoint {p : X × Y | e p.1 = p.2} {p : X × Y | p.2 = y} :=
    disjoint_left.2 fun p hpA hpB ↦ hy p.1 (hpA.trans hpB)
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := normal_separation hA hB hAB
  obtain ⟨u, z, hu, huN⟩ := h (fun x ↦ (fun y' ↦ (x, y')) ⁻¹' V) fun x ↦
    (hV.preimage (continuous_const.prodMk continuous_id)).mem_nhds (hBV rfl)
  have ht : Tendsto (fun n ↦ (u n, e (u (n + 1)))) atTop (𝓝 (z, e z)) :=
    hu.prodMk_nhds ((he.tendsto z).comp (hu.comp (tendsto_add_atTop_nat 1)))
  obtain ⟨n, hn⟩ := (ht.eventually (hU.mem_nhds (hAU (show e z = e z from rfl)))).exists
  exact disjoint_left.1 hUV hn (huN n)

/-- In a nonempty linear order `W` with the order topology, every neighbourhood of `⊤` in
`WithTop W` contains all `j : W` above some `b : W`. -/
theorem exists_forall_lt_coe_mem_of_mem_nhds_top {W : Type*} [LinearOrder W]
    [TopologicalSpace W] [OrderTopology W] [Nonempty W] {N : Set (WithTop W)}
    (hN : N ∈ 𝓝 (⊤ : WithTop W)) : ∃ b : W, ∀ j : W, b < j → (j : WithTop W) ∈ N := by
  obtain ⟨a, ha, haN⟩ := nhds_top_basis.mem_iff.1 hN
  induction a with
  | top => exact absurd ha (lt_irrefl _)
  | coe b => exact ⟨b, fun j hj ↦ haN (WithTop.coe_lt_coe.2 hj)⟩

/-- **The plank `W × (W + 1)` is not normal.** Let `W` be a well order with the order topology,
without a greatest element, in which every countable set is bounded above (such as `ω₁`). Then
`W × WithTop W` is not normal: the diagonal and the top edge `W × {⊤}` cannot be separated. -/
theorem not_normalSpace_prod_withTop {W : Type*} [LinearOrder W] [TopologicalSpace W]
    [OrderTopology W] [WellFoundedLT W] [NoMaxOrder W] [Nonempty W]
    (hW : ∀ s : Set W, s.Countable → BddAbove s) : ¬NormalSpace (W × WithTop W) := by
  refine not_normalSpace_prod_of_forall_exists_tendsto WithTop.continuous_coe
    (y := ⊤) (fun _ ↦ WithTop.coe_ne_top) fun N hN ↦ ?_
  choose b hb using fun x ↦ exists_forall_lt_coe_mem_of_mem_nhds_top (hN x)
  choose f hf using fun x : W ↦ exists_gt (max x (b x))
  obtain ⟨x₀⟩ := (inferInstance : Nonempty W)
  let u : ℕ → W := fun n ↦ Nat.rec x₀ (fun _ d ↦ f d) n
  have hsucc (n : ℕ) : u (n + 1) = f (u n) := rfl
  have hu : StrictMono u := strictMono_nat_of_lt_succ fun n ↦
    (le_max_left _ _).trans_lt (hsucc n ▸ hf (u n))
  have hne : (upperBounds (range u)).Nonempty := hW _ (countable_range u)
  have hz : IsLUB (range u) (wellFounded_lt.min _ hne) :=
    ⟨wellFounded_lt.min_mem _ hne, fun _ hc ↦ not_lt.1 fun h ↦ wellFounded_lt.not_lt_min _ hc h⟩
  refine ⟨u, _, tendsto_atTop_isLUB hu.monotone hz, fun n ↦ ?_⟩
  rw [hsucc]
  exact hb (u n) _ ((le_max_right _ _).trans_lt (hf (u n)))

end TopologyByExample
