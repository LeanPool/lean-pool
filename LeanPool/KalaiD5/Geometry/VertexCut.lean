/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.Euler
public import LeanPool.KalaiD5.Geometry.VertexStar

/-!
# Vertices on one side of a hyperplane induce a connected subgraph

For a polytope `X`, a functional `μ` and a threshold `t`, the vertices `v` of `X` with `t < μ v`
are joined inside that set by paths of edges of `X`. The functional is perturbed to `ℓ` which is
injective on `V(X)` and has the same vertices above its threshold (`exists_dual_injOn_lt_iff`); an
`ℓ`-increasing edge path then climbs from any selected vertex to the `ℓ`-maximum, as in
`PolytopeSet.reflTransGen_isEdge`, and never leaves the selected set. The neighbour step is
`PolytopeSet.exists_isEdge_lt`.
-/

@[expose] public section

open Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-- **Connected vertex cuts**: the vertices of a polytope
strictly on one side of a hyperplane `{μ = t}` are joined to each other by paths of edges of `X`
all of whose vertices lie strictly on that side. -/
theorem reflTransGen_isEdge_of_lt (hX : PolytopeSet X) (μ : Module.Dual ℝ E) (t : ℝ) {v w : E}
    (hv : v ∈ Set.extremePoints ℝ X) (hw : w ∈ Set.extremePoints ℝ X) (htv : t < μ v)
    (htw : t < μ w) :
    Relation.ReflTransGen (fun a b ↦ IsEdge X a b ∧ t < μ a ∧ t < μ b) v w := by
  classical
  have hfin := hX.extremePoints_finite
  obtain ⟨ℓ, c, hinj, hiff⟩ := exists_dual_injOn_lt_iff hfin μ t
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image _ ℓ hfin ⟨v, hv⟩
  have hcm : ∀ u ∈ Set.extremePoints ℝ X, c < ℓ u → t < μ u := fun u hu h ↦ (hiff u hu).1 h
  -- every selected vertex is joined to the top vertex `m` inside the selected set
  have key : ∀ n : ℕ, ∀ u ∈ Set.extremePoints ℝ X, c < ℓ u →
      (hfin.toFinset.filter (fun x ↦ ℓ u < ℓ x)).card = n →
      Relation.ReflTransGen (fun a b ↦ IsEdge X a b ∧ t < μ a ∧ t < μ b) u m := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro u hu hcu hn
      by_cases hum : u = m
      · rw [hum]
      have hlt : ℓ u < ℓ m := lt_of_le_of_ne (hmax u hu) fun h ↦ hum (hinj hu hm h)
      obtain ⟨w, hedge, huw⟩ := exists_isEdge_lt hX hu ℓ hm hlt
      have hwX := hedge.mem_extremePoints_right
      have hcw : c < ℓ w := hcu.trans huw
      refine Relation.ReflTransGen.head ⟨hedge, hcm u hu hcu, hcm w hwX hcw⟩
        (ih _ ?_ w hwX hcw rfl)
      rw [← hn]
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun x hx ↦ ?_).2 ⟨w, ?_, ?_⟩)
      · simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, huw.trans hx.2⟩
      · simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨hwX, huw⟩
      · simp
  have hcv : c < ℓ v := (hiff v hv).2 htv
  have hcw : c < ℓ w := (hiff w hw).2 htw
  have : Std.Symm (fun a b ↦ IsEdge X a b ∧ t < μ a ∧ t < μ b) :=
    ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  exact (key _ v hv hcv rfl).trans (symm_of _ (key _ w hw hcw rfl))

end PolytopeSet

end KalaiD5
