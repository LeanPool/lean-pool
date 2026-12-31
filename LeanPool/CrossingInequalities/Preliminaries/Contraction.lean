/-
Copyright (c) 2026 Caius Folkerts, The Formal Papers Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Caius Folkerts, The Formal Papers Authors
-/

/-
Adapted from PaperLib.Combinatorics.GraphMinor.Contraction
at a83cc06f548cf3e81555fba2de928e8d66fbe8e5 (Apache-2.0).
Imports and scope adjusted for the crossing bounds.
See the source and attribution links in the project entry.
-/
module

public import LeanPool.CrossingInequalities.Preliminaries.Minor

/-!
# Realizing a minor by copies and edge contractions

## References

* Sariel Har-Peled, Kent Quanrud, *Notes on Approximation Algorithms for Polynomial-Expansion
  and Low-Density Graphs*, arXiv:1603.03098 (2016) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

universe u

section Definitions

variable {W V : Type*}

/-- An equivalence relation `s` on `V` is *$G$-connected* (`SimpleGraph.IsConnectedSetoid G s`) if
every equivalence class `{x : V | s.r x v}` induces a connected subgraph of `G`. -/
def IsConnectedSetoid (G : SimpleGraph V) (s : Setoid V) : Prop :=
  ∀ v : V, (G.induce {x | s.r x v}).Connected

/-- Characterization of `SimpleGraph.IsConnectedSetoid`: `s` is $G$-connected if and only if every
equivalence class `{x | s.r x v}` induces a connected subgraph of `G`. -/
@[simp, grind =]
lemma isConnectedSetoid_iff (G : SimpleGraph V) (s : Setoid V) :
    G.IsConnectedSetoid s ↔ ∀ v : V, (G.induce {x | s.r x v}).Connected := Iff.rfl

/-- The quotient simple graph $G / s$ on `Quotient s` obtained by pushing `G` forward along the
quotient projection `Quotient.mk s`. -/
def quotientGraph (G : SimpleGraph V) (s : Setoid V) : SimpleGraph (Quotient s) :=
  G.map (Quotient.mk s)

/-- Adjacency characterization for `SimpleGraph.quotientGraph`: distinct equivalence classes
`c₁, c₂ : Quotient s` are adjacent in `G.quotientGraph s` if and only if some edge of `G` connects
a representative of `c₁` to a representative of `c₂`. -/
@[simp, grind =]
lemma quotientGraph_adj_iff {G : SimpleGraph V} {s : Setoid V} {c₁ c₂ : Quotient s} :
    (G.quotientGraph s).Adj c₁ c₂ ↔
      c₁ ≠ c₂ ∧ ∃ x y : V, G.Adj x y ∧ Quotient.mk s x = c₁ ∧ Quotient.mk s y = c₂ := Iff.rfl

/-- The equivalence relation $\sim_e$ on `V` identifying the two members of an unordered pair
`e : Sym2 V`, characterized by `x = y ∨ s(x, y) = e`. -/
@[instance_reducible]
def edgeSetoid (e : Sym2 V) : Setoid V where
  r x y := x = y ∨ s(x, y) = e
  iseqv := by
    refine ⟨fun _ ↦ Or.inl rfl, fun h ↦ ?_, fun hxy hyz ↦ ?_⟩
    · exact h.elim (fun h ↦ Or.inl h.symm) fun h ↦ Or.inr (Sym2.eq_swap.trans h)
    · rcases hxy with rfl | hxy
      · exact hyz
      · rcases hyz with rfl | hyz
        · exact Or.inr hxy
        · exact (Sym2.eq_iff.mp (hxy.trans hyz.symm)).elim
            (fun ⟨h, _⟩ ↦ h ▸ Or.inr hyz) fun ⟨h, _⟩ ↦ Or.inl h

/-- Canonical quotient projection `V → Quotient (edgeSetoid e)` for single-edge contraction along
`e : Sym2 V`. -/
def contractProj (e : Sym2 V) : V → Quotient (edgeSetoid e) := Quotient.mk (edgeSetoid e)

/-- Equality characterization for `SimpleGraph.contractProj`: two vertices have the same image under
`contractProj e` if and only if they are equal or form the unordered pair `e`. -/
@[simp, grind =]
lemma contractProj_eq_iff {e : Sym2 V} {x y : V} :
    contractProj e x = contractProj e y ↔ x = y ∨ s(x, y) = e := Quotient.eq

/-- The single-edge contraction $G / e$ of a simple graph `G` along an unordered pair
`e : Sym2 V`, defined as the quotient simple graph `G.quotientGraph (edgeSetoid e)`. -/
def contractEdge (G : SimpleGraph V) (e : Sym2 V) : SimpleGraph (Quotient (edgeSetoid e)) :=
  G.quotientGraph (edgeSetoid e)

/-- Adjacency characterization for `SimpleGraph.contractEdge`: distinct classes `c₁, c₂` are
adjacent in `G.contractEdge e` if and only if some edge of `G` connects a representative of `c₁` to
a representative of `c₂`. -/
@[simp, grind =]
lemma contractEdge_adj_iff {G : SimpleGraph V} {e : Sym2 V} {c₁ c₂ : Quotient (edgeSetoid e)} :
    (G.contractEdge e).Adj c₁ c₂ ↔
      c₁ ≠ c₂ ∧ ∃ x y : V, G.Adj x y ∧ contractProj e x = c₁ ∧ contractProj e y = c₂ := Iff.rfl

end Definitions

section SubgraphAndQuotientMinors

variable {W W₁ W₂ V V₁ V₂ : Type*}

/-- Every subgraph copy `f : Copy H G` exhibits `H` as a minor of `G`. -/
theorem Copy.isMinor {H : SimpleGraph W} {G : SimpleGraph V} (f : Copy H G) : IsMinor H G :=
  IsMinor.of_injective_of_adj f.injective fun _ _ hadj ↦ f.toHom.map_adj hadj

/-- For any $G$-connected equivalence relation `s` on `V`, the fiber preimages
`c ↦ Quotient.mk s ⁻¹' {c}` form a minor model of `G.quotientGraph s` in `G`. -/
theorem IsConnectedSetoid.isMinorModel_preimage {G : SimpleGraph V} {s : Setoid V}
    (hs : G.IsConnectedSetoid s) :
    IsMinorModel (G.quotientGraph s) G (fun c ↦ Quotient.mk s ⁻¹' {c}) := by
  rw [isMinorModel_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c; obtain ⟨v, rfl⟩ := Quotient.exists_rep c; exact ⟨v, rfl⟩
  · intro c
    obtain ⟨v, rfl⟩ := Quotient.exists_rep c
    have hset : Quotient.mk s ⁻¹' {Quotient.mk s v} = {x : V | s.r x v} := by
      ext x; simp [Quotient.eq]
    exact hset ▸ hs v
  · intro c₁ c₂ hne; rw [Set.disjoint_left]; exact fun _ hx₁ hx₂ ↦ hne (hx₁.symm.trans hx₂)
  · intro c₁ c₂ hadj
    obtain ⟨_, x, y, hxy, hx, hy⟩ := quotientGraph_adj_iff.mp hadj
    exact ⟨x, hx, y, hy, hxy⟩

/-- Every quotient of `G` by a $G$-connected equivalence relation is a minor of `G`. -/
theorem IsConnectedSetoid.isMinor_quotientGraph {G : SimpleGraph V} {s : Setoid V}
    (hs : G.IsConnectedSetoid s) : IsMinor (G.quotientGraph s) G :=
  isMinor_iff _ _ |>.mpr ⟨_, hs.isMinorModel_preimage⟩

/-- For any adjacent pair `G.Adj u v`, the equivalence relation `edgeSetoid s(u, v)` is
$G$-connected. -/
theorem Adj.isConnectedSetoid_edgeSetoid {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) :
    G.IsConnectedSetoid (edgeSetoid s(u, v)) := by
  rw [isConnectedSetoid_iff]
  intro w
  rw [connected_iff]
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, ⟨⟨w, Or.inl rfl⟩⟩⟩
  rcases (edgeSetoid s(u, v)).trans hx ((edgeSetoid s(u, v)).symm hy) with h | h
  · subst h; exact .refl _
  · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Adj.reachable hadj
    · exact Adj.reachable hadj.symm

/-- For every edge `e ∈ G.edgeSet`, the single-edge equivalence relation `edgeSetoid e` is
$G$-connected. -/
theorem isConnectedSetoid_edgeSetoid_of_mem_edgeSet {G : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ G.edgeSet) : G.IsConnectedSetoid (edgeSetoid e) := by
  induction e
  exact (G.mem_edgeSet.mp he).isConnectedSetoid_edgeSetoid

/-- Every proper single-edge contraction `G.contractEdge e` (`e ∈ G.edgeSet`) is a minor of `G`. -/
theorem isMinor_contractEdge_of_mem_edgeSet {G : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ G.edgeSet) : IsMinor (G.contractEdge e) G :=
  (isConnectedSetoid_edgeSetoid_of_mem_edgeSet he).isMinor_quotientGraph

end SubgraphAndQuotientMinors

section StepMinorAndAntisymmetry

private lemma isMinorModel_not_contractProj_eq_of_mem_disjoint {W V : Type*}
    {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V} (hB : IsMinorModel H G B)
    {w₀ w₁ w₂ : W} (hne : w₁ ≠ w₂) {u v x₁ x₂ : V}
    (hu : u ∈ B w₀) (hv : v ∈ B w₀) (hx₁ : x₁ ∈ B w₁) (hx₂ : x₂ ∈ B w₂)
    (heq : contractProj s(u, v) x₁ = contractProj s(u, v) x₂) : False := by
  classical
  rcases contractProj_eq_iff.mp heq with rfl | hpair
  · exact Set.disjoint_left.mp (hB.disjoint hne) hx₁ hx₂
  · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · by_cases hw : w₁ = w₀
      · subst hw; exact Set.disjoint_left.mp (hB.disjoint hne) hv hx₂
      · exact Set.disjoint_left.mp (hB.disjoint hw) hx₁ hu
    · by_cases hw : w₁ = w₀
      · subst hw; exact Set.disjoint_left.mp (hB.disjoint hne) hu hx₂
      · exact Set.disjoint_left.mp (hB.disjoint hw) hx₁ hv

private lemma isMinorModel_image_contractProj {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {B : W → Set V} (hB : IsMinorModel H G B) {w₀ : W} {u v : V}
    (hu : u ∈ B w₀) (hv : v ∈ B w₀) :
    IsMinorModel H (G.contractEdge s(u, v))
      (fun w ↦ contractProj s(u, v) '' B w) := by
  rw [isMinorModel_iff]
  refine ⟨fun w ↦ (hB.nonempty w).image _, ?_, ?_, ?_⟩
  · intro w
    rw [connected_iff]
    obtain ⟨z₀, hz₀⟩ := hB.nonempty w
    refine ⟨fun ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦ ?_, ⟨⟨contractProj s(u, v) z₀, ⟨z₀, hz₀, rfl⟩⟩⟩⟩
    rcases hc₁ with ⟨x, hx, rfl⟩
    rcases hc₂ with ⟨y, hy, rfl⟩
    obtain ⟨p⟩ := (hB.connected w).preconnected ⟨x, hx⟩ ⟨y, hy⟩
    have hreach : ∀ {a b : B w} (_ : (G.induce (B w)).Walk a b),
        ((G.contractEdge s(u, v)).induce (contractProj s(u, v) '' B w)).Reachable
          ⟨contractProj s(u, v) a.val, ⟨a.val, a.property, rfl⟩⟩
          ⟨contractProj s(u, v) b.val, ⟨b.val, b.property, rfl⟩⟩ := by
      intro a b q
      induction q with
      | nil => exact .refl _
      | @cons a₁ a₂ _ ha _ ih =>
        classical
        by_cases heq : contractProj s(u, v) a₁.val = contractProj s(u, v) a₂.val
        · exact (Subtype.ext heq :
            (⟨contractProj s(u, v) a₁.val, ⟨a₁.val, a₁.property, rfl⟩⟩ : ↥(contractProj s(u, v) ''
                B w)) =
              ⟨contractProj s(u, v) a₂.val, ⟨a₂.val, a₂.property, rfl⟩⟩) ▸ ih
        · have hadj_ind :
              ((G.contractEdge s(u, v)).induce (contractProj s(u, v) '' B w)).Adj
                ⟨contractProj s(u, v) a₁.val, ⟨a₁.val, a₁.property, rfl⟩⟩
                ⟨contractProj s(u, v) a₂.val, ⟨a₂.val, a₂.property, rfl⟩⟩ :=
            contractEdge_adj_iff.mpr ⟨heq, a₁.val, a₂.val, ha, rfl, rfl⟩
          exact hadj_ind.reachable.trans ih
    exact hreach p
  · intro w₁ w₂ hne
    rw [Set.disjoint_left]
    rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
    exact isMinorModel_not_contractProj_eq_of_mem_disjoint hB hne hu hv hx₁ hx₂ heq.symm
  · intro w₁ w₂ hw_adj
    obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj hw_adj
    refine ⟨contractProj s(u, v) x, ⟨x, hx, rfl⟩, contractProj s(u, v) y, ⟨y, hy, rfl⟩,
      contractEdge_adj_iff.mpr ⟨fun heq ↦
        isMinorModel_not_contractProj_eq_of_mem_disjoint hB hw_adj.ne hu hv hx hy heq,
        x, y, hxy, rfl, rfl⟩⟩

private lemma sum_branch_excess_image_contractProj {W V : Type*} [Fintype W] [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V} (hB : IsMinorModel H G B)
    {w₀ : W} {u v : V} (hu : u ∈ B w₀) (hv : v ∈ B w₀) (hadj : G.Adj u v) :
    (∑ w : W, (((contractProj s(u, v) '' B w).ncard - 1))) + 1 =
      ∑ w : W, ((B w).ncard - 1) := by
  classical
  have hcard_other : ∀ w : W, w ≠ w₀ → (contractProj s(u, v) '' B w).ncard = (B w).ncard := by
    intro w hw
    refine Set.InjOn.ncard_image fun x hx y _ hxy ↦ ?_
    rcases contractProj_eq_iff.mp hxy with rfl | hpair
    · rfl
    · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact False.elim (Set.disjoint_left.mp (hB.disjoint hw) hx hu)
      · exact False.elim (Set.disjoint_left.mp (hB.disjoint hw) hx hv)
  have hcard_w₀ : (contractProj s(u, v) '' B w₀).ncard + 1 = (B w₀).ncard := by
    have himg : contractProj s(u, v) '' B w₀ = contractProj s(u, v) '' (B w₀ \ {v}) := by
      ext c
      refine ⟨?_, fun ⟨x, ⟨hx, _⟩, hc⟩ ↦ ⟨x, hx, hc⟩⟩
      rintro ⟨x, hx, rfl⟩
      by_cases hxv : x = v
      · subst hxv; exact ⟨u, ⟨hu, hadj.ne⟩, contractProj_eq_iff.mpr (Or.inr rfl)⟩
      · exact ⟨x, ⟨hx, hxv⟩, rfl⟩
    have hinj : Set.InjOn (contractProj s(u, v)) (B w₀ \ {v}) := by
      rintro x ⟨_, hxv⟩ y ⟨_, hyv⟩ hxy
      rcases contractProj_eq_iff.mp hxy with rfl | hpair
      · rfl
      · rcases Sym2.eq_iff.mp hpair with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;>
          [exact False.elim (hyv rfl); exact False.elim (hxv rfl)]
    rw [himg, hinj.ncard_image]
    have hdiff :=
      Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hv) (Set.toFinite _)
    rwa [Set.ncard_singleton] at hdiff
  have htwo : 2 ≤ (B w₀).ncard := by
    have hsub : ({u, v} : Set V) ⊆ B w₀ := by rintro z (rfl | rfl) <;> assumption
    exact Set.ncard_pair hadj.ne ▸ Set.ncard_le_ncard hsub
  rw [← Finset.add_sum_erase Finset.univ
      (fun w ↦ (contractProj s(u, v) '' B w).ncard - 1) (Finset.mem_univ w₀),
    ← Finset.add_sum_erase Finset.univ (fun w ↦ (B w).ncard - 1) (Finset.mem_univ w₀)]
  have hsum_eq : ∑ w ∈ Finset.univ.erase w₀, ((contractProj s(u, v) '' B w).ncard - 1) =
      ∑ w ∈ Finset.univ.erase w₀, ((B w).ncard - 1) :=
    Finset.sum_congr rfl fun w hw ↦ by rw [hcard_other w (Finset.ne_of_mem_erase hw)]
  rw [hsum_eq]; omega

private noncomputable def copyOfBranchExcessZero {W V : Type*} [Fintype W] [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V} (hB : IsMinorModel H G B)
    (h0 : ∑ w : W, ((B w).ncard - 1) = 0) : Copy H G := by
  have hcard : ∀ w : W, (B w).ncard = 1 := fun w ↦ by
    have hle : (B w).ncard - 1 = 0 := Finset.sum_eq_zero_iff.mp h0 w (Finset.mem_univ w)
    have hpos : 0 < (B w).ncard := (Set.ncard_pos (Set.toFinite (B w))).mpr (hB.nonempty w)
    omega
  let f : W → V := fun w ↦ (hB.nonempty w).some
  have hf_mem : ∀ w : W, f w ∈ B w := fun w ↦ (hB.nonempty w).some_mem
  have hf_eq : ∀ {w : W} {x : V}, x ∈ B w → x = f w := fun {w x} hx ↦ by
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp (hcard w)
    exact (Set.mem_singleton_iff.mp (ha ▸ hx)).trans (Set.mem_singleton_iff.mp (ha ▸ hf_mem w)).symm
  refine ⟨⟨f, fun hadj ↦ ?_⟩, fun u v huv ↦ ?_⟩
  · obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj hadj
    rwa [hf_eq hx, hf_eq hy] at hxy
  · change f u = f v at huv
    by_contra hne
    exact Set.disjoint_left.mp (hB.disjoint hne) (hf_mem u) (huv ▸ hf_mem v)

private lemma exists_internal_adj_of_branch_excess_pos {W V : Type*} [Fintype W] [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V} (hB : IsMinorModel H G B)
    (hpos : 0 < ∑ w : W, ((B w).ncard - 1)) :
    ∃ (w₀ : W) (u v : V), u ∈ B w₀ ∧ v ∈ B w₀ ∧ G.Adj u v := by
  have hex : ∃ w₀ : W, 0 < (B w₀).ncard - 1 := by
    by_contra! hall
    have hzero : ∑ w : W, ((B w).ncard - 1) = 0 :=
      Finset.sum_eq_zero fun w _ ↦ Nat.eq_zero_of_le_zero (hall w)
    omega
  rcases hex with ⟨w₀, hw₀⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := (Set.one_lt_ncard (Set.toFinite (B w₀))).mp (by omega)
  obtain ⟨⟨z, hz⟩, hadj⟩ :=
    ((hB.connected w₀).preconnected ⟨x, hx⟩ ⟨y, hy⟩).nonempty_neighborSet_left
      fun h ↦ hxy (congrArg Subtype.val h)
  exact ⟨w₀, x, z, hx, hz, hadj⟩

/-- Stepwise graph minor relation (`SimpleGraph.IsStepMinor`): the smallest reflexive and
transitive relation across simple graphs in `Type u` containing all subgraph copies (`of_copy`)
and all proper single-edge contractions (`contract`). -/
inductive IsStepMinor : ∀ {W : Type u} {V : Type u}, SimpleGraph W → SimpleGraph V → Prop
  | of_copy {W V : Type u} {H : SimpleGraph W} {G : SimpleGraph V} (f : Copy H G) :
      IsStepMinor H G
  | contract {V : Type u} {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet) :
      IsStepMinor (G.contractEdge e) G
  | refl {V : Type u} (G : SimpleGraph V) : IsStepMinor G G
  | trans {U W V : Type u} {F : SimpleGraph U} {H : SimpleGraph W} {G : SimpleGraph V} :
      IsStepMinor F H → IsStepMinor H G → IsStepMinor F G

/-- Every stepwise minor `IsStepMinor H G` is a connected branch-set minor `IsMinor H G`. -/
theorem IsStepMinor.isMinor {W V : Type u} {H : SimpleGraph W} {G : SimpleGraph V}
    (h : IsStepMinor H G) : IsMinor H G := by
  induction h with
  | of_copy f => exact f.isMinor
  | contract he => exact isMinor_contractEdge_of_mem_edgeSet he
  | refl G => exact IsMinor.refl G
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma isStepMinor_of_branch_excess_eq {W : Type u} [Fintype W] {H : SimpleGraph W} :
    ∀ (k : ℕ) {V : Type u} [Finite V] {G : SimpleGraph V} {B : W → Set V},
      IsMinorModel H G B → ∑ w : W, ((B w).ncard - 1) = k → IsStepMinor H G
  | 0, _, _, _, _, hB, h0 => IsStepMinor.of_copy (copyOfBranchExcessZero hB h0)
  | k + 1, _, _, G, B, hB, hk => by
      obtain ⟨w₀, u, v, hu, hv, hadj⟩ :=
        exists_internal_adj_of_branch_excess_pos hB (hk ▸ Nat.succ_pos k)
      have hB' := isMinorModel_image_contractProj hB hu hv
      have hk' : ∑ w : W, (((contractProj s(u, v) '' B w).ncard - 1)) = k := by
        have hsum := sum_branch_excess_image_contractProj hB hu hv hadj; omega
      exact (isStepMinor_of_branch_excess_eq k hB' hk').trans
        (IsStepMinor.contract (G.mem_edgeSet.mpr hadj))

/-- On finite simple graphs in the same universe, connected branch-set minor containment
`IsMinor H G` is equivalent to stepwise containment `IsStepMinor H G` via subgraph copies and
proper single-edge contractions. -/
theorem isMinor_iff_isStepMinor {W V : Type u} [Finite W] [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V} :
    IsMinor H G ↔ IsStepMinor H G := by
  refine ⟨fun h ↦ ?_, IsStepMinor.isMinor⟩
  cases nonempty_fintype W
  obtain ⟨B, hB⟩ := isMinor_iff H G |>.mp h
  exact isStepMinor_of_branch_excess_eq (∑ w : W, ((B w).ncard - 1)) hB rfl

end StepMinorAndAntisymmetry

end SimpleGraph
