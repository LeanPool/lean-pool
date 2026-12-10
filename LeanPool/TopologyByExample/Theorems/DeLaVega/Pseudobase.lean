/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.DeLaVega.Traces

/-!
# Pseudobases of size `𝔠` on closed subspaces of density at most `𝔠`

A family `𝓑` of sets is a *pseudobase at `y`* if for every `z ≠ y` some member of `𝓑` contains `y`
but not `z`.

* If `H = ⋂ₙ Gₙ` with `Gₙ` open and `H ⊆ closure S` with `S` countable, then the sets `Gₙ` together
  with the complements of the closures of subsets of `S` form a family of at most `𝔠` open sets
  that is a pseudobase at every point of `H`.
* In a compact Hausdorff space of countable tightness in which every point lies in such a set `H`,
  every closed set `Y` with a dense subset of at most `𝔠` points carries a family of at most `𝔠`
  open sets that is a pseudobase at every point of `Y`: by `mk_range_inter_le`, at most `𝔠` of the
  sets `H` are needed to cover `Y`.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public noncomputable section

open Set Filter Function Topology
open Cardinal hiding univ

namespace TopologyByExample.OpenProblems.Solutions.TbeOp0080

variable {X : Type} [TopologicalSpace X]

/-- `𝓑` is a pseudobase at `y`: every point other than `y` is excluded by a member of `𝓑`
containing `y`. -/
def IsPseudobaseAt (𝓑 : Set (Set X)) (y : X) : Prop :=
  ∀ z, z ≠ y → ∃ P ∈ 𝓑, y ∈ P ∧ z ∉ P

/-- The family attached to `H = ⋂ₙ Gₙ ⊆ closure S`. -/
def psiFamily (G : ℕ → Set X) (S : Set X) : Set (Set X) :=
  range G ∪ (fun C ↦ (closure C)ᶜ) '' 𝒫 S

/-- The family attached to `H` consists of open sets. -/
theorem isOpen_of_mem_psiFamily {G : ℕ → Set X} (hG : ∀ n, IsOpen (G n)) {S P : Set X}
    (hP : P ∈ psiFamily G S) : IsOpen P := by
  rcases hP with ⟨n, rfl⟩ | ⟨C, -, rfl⟩
  · exact hG n
  · exact isClosed_closure.isOpen_compl

/-- The family attached to `H` has at most `𝔠` members when `S` is countable. -/
theorem mk_psiFamily_le (G : ℕ → Set X) {S : Set X} (hS : S.Countable) :
    #(psiFamily G S) ≤ 𝔠 := by
  have h1 : #(range G) ≤ 𝔠 :=
    (mk_le_aleph0_iff.2 (countable_range G).to_subtype).trans aleph0_le_continuum
  have h2 : #((fun C ↦ (closure C)ᶜ) '' 𝒫 S) ≤ 𝔠 := by
    refine mk_image_le.trans ?_
    have hP : #(𝒫 S) = #(Set S) := by
      rw [← mk_congr (Equiv.Set.powerset S)]
    rw [hP, mk_set, ← two_power_aleph0]
    exact power_le_power_left two_ne_zero (mk_le_aleph0_iff.2 hS.to_subtype)
  exact (mk_union_le _ _).trans ((add_le_add h1 h2).trans_eq continuum_add_self)

/-- **Arhangel'skii–van Mill–Ridderbos, Lemma 3.1 (for `κ = ω`).** The family attached to
`H = ⋂ₙ Gₙ ⊆ closure S` is a pseudobase at every point of `H`, in a Hausdorff space. -/
theorem isPseudobaseAt_psiFamily [T2Space X] {G : ℕ → Set X} {S : Set X}
    (hS : ⋂ n, G n ⊆ closure S) {x : X} (hx : x ∈ ⋂ n, G n) :
    IsPseudobaseAt (psiFamily G S) x := by
  intro z hzx
  by_cases hz : z ∈ ⋂ n, G n
  · obtain ⟨U, V, hU, hV, hxU, hzV, hUV⟩ := t2_separation hzx.symm
    refine ⟨(closure (S ∩ V))ᶜ, Or.inr ⟨S ∩ V, inter_subset_left, rfl⟩, ?_, ?_⟩
    · intro hxc
      have hxc' : x ∈ closure (S ∩ V) := hxc
      have : x ∈ closure V := closure_mono inter_subset_right hxc'
      exact disjoint_left.1 (hUV.closure_right hU) hxU this
    · intro hzc
      apply hzc
      have := hV.inter_closure ⟨hzV, hS hz⟩
      rwa [inter_comm] at this
  · obtain ⟨n, hn⟩ := mem_iInter.not.1 hz |> not_forall.1
    exact ⟨G n, Or.inl ⟨n, rfl⟩, mem_iInter.1 hx n, hn⟩

variable [CompactSpace X] [T2Space X] [CountablyTightSpace X]

/-- **Arhangel'skii–van Mill–Ridderbos, Lemma 3.4 (for `κ = ω`).** If every point of a compact
Hausdorff space of countable tightness lies in a closed `G_δ` set contained in the closure of a
countable set, then every closed `Y` with a dense subset of at most `𝔠` points carries a family of
at most `𝔠` open sets which is a pseudobase at every point of `Y`. -/
theorem exists_pseudobase
    (hG : ∀ z : X, ∃ H : Set X, IsClosed H ∧ IsGδ H ∧ z ∈ H ∧ ∃ S : Set X, S.Countable ∧
      H ⊆ closure S)
    {Y D : Set X} (hY : IsClosed Y) (hYD : Y ⊆ closure D) (hD : #D ≤ 𝔠) :
    ∃ 𝓑 : Set (Set X), #𝓑 ≤ 𝔠 ∧ (∀ P ∈ 𝓑, IsOpen P) ∧ ∀ y ∈ Y, IsPseudobaseAt 𝓑 y := by
  have hG' : ∀ z : X, ∃ g : (ℕ → Set X) × Set X, (∀ n, IsOpen (g.1 n)) ∧
      IsClosed (⋂ n, g.1 n) ∧ z ∈ ⋂ n, g.1 n ∧ g.2.Countable ∧ ⋂ n, g.1 n ⊆ closure g.2 := by
    intro z
    obtain ⟨H, hHc, hHg, hzH, S, hS, hHS⟩ := hG z
    obtain ⟨g, hgo, rfl⟩ := isGδ_iff_eq_iInter_nat.1 hHg
    exact ⟨(g, S), hgo, hHc, hzH, hS, hHS⟩
  choose g hgo hgc hzg hgS hgcl using hG'
  let H : X → Set X := fun z ↦ ⋂ n, (g z).1 n
  have hH : ∀ z, IsClosed (H z) ∧ IsGδ (H z) := fun z ↦
    ⟨hgc z, IsGδ.iInter fun n ↦ (hgo z n).isGδ⟩
  let t : X → Set X := fun z ↦ H z ∩ Y
  have ht : #(range t) ≤ 𝔠 := mk_range_inter_le hY hYD hD H hH
  let 𝓑 : Set (Set X) := ⋃ τ : range t, psiFamily (g (rangeSplitting t τ)).1
    (g (rangeSplitting t τ)).2
  refine ⟨𝓑, ?_, ?_, ?_⟩
  · refine (TbeOp0521.mk_iUnion_le_of_le _ fun τ ↦ mk_psiFamily_le _ (hgS _)).trans ?_
    exact (mul_le_mul' ht le_rfl).trans_eq continuum_mul_self
  · intro P hP
    obtain ⟨τ, hτ⟩ := mem_iUnion.1 hP
    exact isOpen_of_mem_psiFamily (hgo _) hτ
  · intro y hy z hzy
    let τ : range t := ⟨t y, y, rfl⟩
    have hτ : t (rangeSplitting t τ) = t y := apply_rangeSplitting t τ
    have hyH : y ∈ H (rangeSplitting t τ) := by
      have : y ∈ t (rangeSplitting t τ) := by rw [hτ]; exact ⟨hzg y, hy⟩
      exact this.1
    obtain ⟨P, hP, hyP, hzP⟩ := isPseudobaseAt_psiFamily (hgcl _) hyH z hzy
    exact ⟨P, mem_iUnion.2 ⟨τ, hP⟩, hyP, hzP⟩

end TopologyByExample.OpenProblems.Solutions.TbeOp0080
