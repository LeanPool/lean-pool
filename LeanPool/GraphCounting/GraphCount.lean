/-
Copyright (c) 2026 danil179. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: danil179
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import LeanPool.GraphCounting.Bridge

/-!
# Tier 2: counting simple graphs up to isomorphism

Permutations of `α` relabel simple graphs on `α`; the orbits of this action are exactly the
isomorphism classes (`orbitRel_iff_nonempty_iso`).  We prove the Burnside formula behind the
whole Gemini document:

  `numGraphs α · |α|! = ∑_{σ ∈ Perm α} 2 ^ cClassical |α| (cycleMult σ)`,

i.e. `n! · g_n = ∑_π 2^{c(π)}` with `c(π)` the classical Redfield–Pólya exponent.

Steps:
* graphs on `α` are the same as sets of edges, equivariantly (`graphEquivEdgeSets`);
* a `σ`-invariant set of edges is a union of `⟨σ⟩`-orbits, so `σ` fixes exactly
  `2 ^ #(edge orbits of ⟨σ⟩)` graphs (`card_fixed_graphs`);
* Burnside's lemma for `Perm α` acting on graphs, and the permutation bridge
  `card_edgeOrbits_eq_cClassical`.
-/

@[expose] public section

open Finset Function Equiv
open scoped Pointwise Nat

namespace GraphProof

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Relabelling graphs -/

/-- `σ • G` is `G` with its vertices renamed by `σ`. -/
instance instMulActionPermSimpleGraph : MulAction (Perm α) (SimpleGraph α) where
  smul σ G := G.comap ⇑σ⁻¹
  one_smul _ := SimpleGraph.ext rfl
  mul_smul _ _ _ := SimpleGraph.ext rfl

omit [Fintype α] [DecidableEq α] in
@[simp] theorem smul_adj (σ : Perm α) (G : SimpleGraph α) (u v : α) :
    (σ • G).Adj u v ↔ G.Adj (σ⁻¹ u) (σ⁻¹ v) := Iff.rfl

omit [Fintype α] [DecidableEq α] in
/-- Two graphs lie in the same orbit iff they are isomorphic. -/
theorem mem_orbit_iff_nonempty_iso (G H : SimpleGraph α) :
    H ∈ MulAction.orbit (Perm α) G ↔ Nonempty (G ≃g H) := by
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨⟨σ, fun {a b} => by simp⟩⟩
  · rintro ⟨f⟩
    refine ⟨f.toEquiv, ?_⟩
    ext u v
    change G.Adj (f.toEquiv⁻¹ u) (f.toEquiv⁻¹ v) ↔ H.Adj u v
    rw [← f.map_adj_iff]
    have h1 : f (f.toEquiv⁻¹ u) = u := f.toEquiv.apply_symm_apply u
    have h2 : f (f.toEquiv⁻¹ v) = v := f.toEquiv.apply_symm_apply v
    rw [h1, h2]

omit [Fintype α] [DecidableEq α] in
theorem orbitRel_iff_nonempty_iso (G H : SimpleGraph α) :
    MulAction.orbitRel (Perm α) (SimpleGraph α) G H ↔ Nonempty (H ≃g G) := by
  rw [MulAction.orbitRel_apply, mem_orbit_iff_nonempty_iso]

/-- The number of simple graphs on `α` up to isomorphism: the number of orbits of the
relabelling action, whose orbit relation is isomorphism (`orbitRel_iff_nonempty_iso`). -/
noncomputable def numGraphs (α : Type*) : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient (Perm α) (SimpleGraph α))

/-! ### Graphs as edge sets -/

omit [Fintype α] in
/-- Simple graphs on `α` are the same as sets of edges. -/
def graphEquivEdgeSets : SimpleGraph α ≃ Set (Edge α) where
  toFun G := {e | e.val ∈ G.edgeSet}
  invFun S := SimpleGraph.fromEdgeSet (Subtype.val '' S)
  left_inv G := by
    have h : Subtype.val '' {e : Edge α | e.val ∈ G.edgeSet} = G.edgeSet := by
      ext e
      constructor
      · rintro ⟨e', he', rfl⟩
        exact he'
      · intro he
        exact ⟨⟨e, G.not_isDiag_of_mem_edgeSet he⟩, he, rfl⟩
    simp only [h, SimpleGraph.fromEdgeSet_edgeSet]
  right_inv S := by
    ext e
    simp only [Set.mem_ofPred_eq, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_image,
      Sym2.mem_diagSet]
    constructor
    · rintro ⟨⟨e', he', hee'⟩, -⟩
      rwa [← Subtype.ext hee']
    · intro he
      exact ⟨⟨e, he, rfl⟩, e.property⟩

omit [Fintype α] [DecidableEq α] in
theorem graphEquivEdgeSets_smul (σ : Perm α) (G : SimpleGraph α) :
    graphEquivEdgeSets (σ • G) = σ • graphEquivEdgeSets G := by
  ext ⟨e, he⟩
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  revert he
  refine Sym2.ind (fun u v => ?_) e
  intro he
  change s(u, v) ∈ (σ • G).edgeSet ↔ s(u, v).map ⇑σ⁻¹ ∈ G.edgeSet
  rw [Sym2.map_mk, SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet, smul_adj]

/-! ### Invariant sets are unions of orbits -/

omit [Fintype α] [DecidableEq α] in
/-- A set invariant under `σ` is a union of `⟨σ⟩`-orbits: there are `2 ^ #orbits` of them. -/
theorem card_invariant_sets {X : Type*} [Finite X] [MulAction (Perm α) X] (σ : Perm α) :
    Nat.card {S : Set X // σ • S = S} =
      2 ^ Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) X) := by
  classical
  have hinv : ∀ S : Set X, σ • S = S → ∀ g ∈ Subgroup.zpowers σ, ∀ x ∈ S, g • x ∈ S := by
    intro S hS g hg x hx
    have hstab : Subgroup.zpowers σ ≤ MulAction.stabilizer (Perm α) S :=
      Subgroup.zpowers_le.mpr (MulAction.mem_stabilizer_iff.mpr hS)
    have hgS : g • S = S := MulAction.mem_stabilizer_iff.mp (hstab hg)
    rw [← hgS]
    exact Set.smul_mem_smul_set hx
  have hmk : ∀ g ∈ Subgroup.zpowers σ, ∀ x : X,
      (Quotient.mk _ (g • x) : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) X) =
        Quotient.mk _ x :=
    fun g hg x => Quotient.sound (MulAction.mem_orbit x (⟨g, hg⟩ : Subgroup.zpowers σ))
  let e : {S : Set X // σ • S = S} ≃ Set (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) X) :=
    { toFun := fun S => Quotient.mk _ '' S.val
      invFun := fun T => ⟨Quotient.mk _ ⁻¹' T, by
        ext x
        rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_preimage, Set.mem_preimage,
          hmk σ⁻¹ (Subgroup.inv_mem _ (Subgroup.mem_zpowers σ)) x]⟩
      left_inv := fun S => by
        apply Subtype.ext
        ext x
        simp only [Set.mem_preimage, Set.mem_image]
        constructor
        · rintro ⟨y, hy, hxy⟩
          obtain ⟨⟨g, hg⟩, rfl⟩ := Quotient.exact hxy.symm
          exact hinv S.val S.property g hg y hy
        · intro hx
          exact ⟨x, hx, rfl⟩
      right_inv := fun T => Set.image_preimage_eq T Quotient.mk_surjective }
  have : Fintype (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) X) := Fintype.ofFinite _
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_set, Nat.card_eq_fintype_card]

omit [Fintype α] [DecidableEq α] in
/-- **A permutation `σ` fixes exactly `2 ^ #(edge orbits of ⟨σ⟩)` graphs.** -/
theorem card_fixed_graphs [Finite α] (σ : Perm α) :
    Nat.card {G : SimpleGraph α // σ • G = G} =
      2 ^ Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Edge α)) := by
  have h1 : Nat.card {G : SimpleGraph α // σ • G = G} =
      Nat.card {S : Set (Edge α) // σ • S = S} :=
    Nat.card_congr (graphEquivEdgeSets.subtypeEquiv (fun G => by
      rw [← graphEquivEdgeSets_smul, Equiv.apply_eq_iff_eq]))
  rw [h1, card_invariant_sets]

/-! ### The Burnside formula for graphs -/

/-- **`n! · g_n = ∑_σ 2^{c(σ)}`.** The number of simple graphs on `α` up to isomorphism, times
`|α|!`, equals the sum over all permutations of `2` to the classical Redfield–Pólya exponent of
their cycle type. -/
theorem numGraphs_mul_factorial :
    numGraphs α * (Fintype.card α)! =
      ∑ σ : Perm α, 2 ^ cClassical (Fintype.card α) (cycleMult σ) := by
  classical
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Perm α) (SimpleGraph α)
  rw [Fintype.card_perm] at hB
  rw [numGraphs, Nat.card_eq_fintype_card, ← hB]
  refine sum_congr rfl fun σ _ => ?_
  rw [← card_edgeOrbits_eq_cClassical, ← card_fixed_graphs, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun G => Iff.rfl))

/-- The same statement for `n` labelled vertices `Fin n`. -/
theorem numGraphs_fin_mul_factorial (n : ℕ) :
    numGraphs (Fin n) * n ! = ∑ σ : Perm (Fin n), 2 ^ cClassical n (cycleMult σ) := by
  simpa using numGraphs_mul_factorial (α := Fin n)

end GraphProof
