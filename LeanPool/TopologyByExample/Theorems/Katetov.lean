/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Operators.Product

/-!
# Katětov's theorem on completely normal products

If `X × Y` is completely normal and `Y` is a T₁ space with a convergent sequence of points
`y n → y₀`, none equal to its limit, then every closed set of `X` is a $G_\delta$ set, so `X` is
perfectly normal. This is one half of a theorem of Katětov. It shows, for instance, that the
product of a normal space that is not perfectly normal with the unit interval is not completely
normal.

The proof: let `F` be closed in `X`. The sets `A = Fᶜ × {y₀}` and `B = F × {y n | n}` are
separated (each is disjoint from the closure of the other), so they have disjoint open
neighbourhoods `U` and `V`. Let `G m` be the set of `x` with `(x, y n) ∈ V` for some `n ≥ m`;
it is open and contains `F`. A point `x ∉ F` has `(x, y₀) ∈ U`, so `(x, y n) ∈ U` for all large
`n`, and then `x ∉ G m` for large `m`. Hence `F` is the intersection of the `G m`.

## Main statements

* `TopologyByExample.isGδ_of_completelyNormalSpace_prod`: closed sets of `X` are $G_\delta$.
* `TopologyByExample.perfectlyNormalSpace_of_completelyNormalSpace_prod`: `X` is perfectly
  normal.
* `TopologyByExample.not_completelyNormalSpace_prod`: if `X` is not perfectly normal, then
  `X × Y` is not completely normal.

## References

M. Katětov, *Complete normality of Cartesian products*, Fund. Math. 35 (1948), 271–274.

## Tags

completely normal, perfectly normal, product, Katětov

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology

namespace TopologyByExample

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Katětov's theorem** (one half). If `X × Y` is completely normal and the T₁ space `Y` has a
sequence `y n → y₀` with no term equal to `y₀`, then every closed set of `X` is a $G_\delta$
set. -/
theorem isGδ_of_completelyNormalSpace_prod [CompletelyNormalSpace (X × Y)] [T1Space Y]
    {y : ℕ → Y} {y₀ : Y} (hy : Tendsto y atTop (𝓝 y₀)) (hne : ∀ n, y n ≠ y₀) {F : Set X}
    (hF : IsClosed F) : IsGδ F := by
  have h₁ : Disjoint (closure (Fᶜ ×ˢ {y₀})) (F ×ˢ range y) := by
    rw [closure_prod_eq, closure_singleton]
    exact disjoint_left.2 fun p hpA hpB ↦ by
      obtain ⟨n, hn⟩ := hpB.2
      exact hne n (hn.trans hpA.2)
  have h₂ : Disjoint (Fᶜ ×ˢ {y₀}) (closure (F ×ˢ range y)) := by
    rw [closure_prod_eq, hF.closure_eq]
    exact disjoint_left.2 fun p hpA hpB ↦ hpA.1 hpB.1
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ :=
    separatedNhds_iff_disjoint.2 (completely_normal h₁ h₂)
  have hG (m : ℕ) : IsOpen (⋃ n ≥ m, {x : X | (x, y n) ∈ V}) :=
    isOpen_iUnion fun n ↦ isOpen_iUnion fun _ ↦
      hV.preimage (continuous_id.prodMk (continuous_const (y := y n)))
  have hF' : F = ⋂ m : ℕ, ⋃ n ≥ m, {x : X | (x, y n) ∈ V} := by
    ext x
    simp only [mem_iInter, mem_iUnion, mem_ofPred_eq, exists_prop]
    refine ⟨fun hx m ↦ ⟨m, le_rfl, hBV ⟨hx, mem_range_self m⟩⟩, fun h ↦ by_contra fun hx ↦ ?_⟩
    have hxU : U ∈ 𝓝 (x, y₀) := hU.mem_nhds (hAU ⟨hx, rfl⟩)
    obtain ⟨m, hm⟩ := mem_atTop_sets.1
      ((((continuous_const (y := x)).prodMk continuous_id).tendsto y₀).comp hy hxU)
    obtain ⟨n, hn, hnV⟩ := h m
    exact hUV.ne_of_mem (hm n hn) hnV rfl
  rw [hF']
  exact .iInter_of_isOpen hG

/-- If `X × Y` is completely normal and the T₁ space `Y` has a sequence `y n → y₀` with no term
equal to `y₀`, then `X` is perfectly normal. -/
theorem perfectlyNormalSpace_of_completelyNormalSpace_prod [CompletelyNormalSpace (X × Y)]
    [T1Space Y] {y : ℕ → Y} {y₀ : Y} (hy : Tendsto y atTop (𝓝 y₀)) (hne : ∀ n, y n ≠ y₀) :
    PerfectlyNormalSpace X :=
  have : Nonempty Y := ⟨y₀⟩
  have := completelyNormalSpace_of_completelyNormalSpace_prod_left (X := X) (Y := Y)
  { closed_gdelta := fun _ hF ↦ isGδ_of_completelyNormalSpace_prod hy hne hF }

/-- If `X` is not perfectly normal and the T₁ space `Y` has a sequence `y n → y₀` with no term
equal to `y₀`, then `X × Y` is not completely normal. -/
theorem not_completelyNormalSpace_prod [T1Space Y] (hX : ¬PerfectlyNormalSpace X) {y : ℕ → Y}
    {y₀ : Y} (hy : Tendsto y atTop (𝓝 y₀)) (hne : ∀ n, y n ≠ y₀) :
    ¬CompletelyNormalSpace (X × Y) :=
  fun _ ↦ hX (perfectlyNormalSpace_of_completelyNormalSpace_prod hy hne)

end TopologyByExample
