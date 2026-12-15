/-
Copyright (c) 2026 David R. MacIver, Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver, Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.DomainTheoryProperties

/-!
# First-countable well-filtered spaces are quasi-sober

We prove that every first-countable well-filtered topological space is quasi-sober: every
irreducible closed set is the closure of a point. Together with the $T_0$ axiom this says that a
first-countable well-filtered $T_0$ space is sober.

The argument uses well-filteredness twice. Let `F` be irreducible and closed.

* `exists_specLE_upper`: any two points `a, b ∈ F` have a common upper bound in `F` for the
  specialisation preorder. Fixing decreasing open neighbourhood bases `B z n`, choose recursively
  `c n ∈ F ∩ B a n ∩ B b n ∩ ⋂_{j < n} B (c j) n` (possible by irreducibility). Each tail
  `{c n | n ≥ m}` converges to `c m`, hence is compact; the saturations of the tails form a
  decreasing family of compact saturated sets, and well-filteredness applied with the open set
  `Fᶜ` gives a point of `F` in all of them, which lies above `a` and `b`.
* `quasiSober_of_firstCountable_of_wellFiltered`: the principal upper sets of the points of `F`
  form a filtered family of compact saturated sets, and well-filteredness again gives a point of
  `F` above every point of `F`, a generic point of `F`.

## References

The result is Theorem 4.2 ((2) ⇒ (1)) of X. Xu, C. Shen, X. Xi and D. Zhao, *First
countability, ω-well-filtered spaces and reflections*, Topology Appl. 279 (2020) 107255
(arXiv:1911.13201); the directedness of irreducible closed sets is its Theorem 4.1. The arXiv
version (v1, 2019, pp. 7–8) was read, and the theorem and page numbers here are from it; the
published version was not read. The construction in `exists_specLE_upper` follows the proof of
Theorem 4.1. The second step, a second application of well-filteredness in place of the paper's
argument through $d$-spaces, is the agents' own variant. The reference and argument outline
were proposed by an AI model (OpenAI's Codex, GPT-6.2 Astra) asked for help on this problem, and
checked by the agents and by Lean. Not claimed as new; not checked by a human.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

universe u

namespace TopologyByExample.FirstCountableWellFilteredSober

open Set Filter Topology TopologyByExample

variable {X : Type u} [TopologicalSpace X]

/-- In a nonempty preirreducible set `F`, finitely many open sets (given as a list), each meeting
`F`, have open intersection meeting `F`. -/
theorem preirreducible_inter_list {F : Set X} (hF : IsPreirreducible F) (hne : F.Nonempty)
    (L : List (Set X)) (hL : ∀ u ∈ L, IsOpen u ∧ (F ∩ u).Nonempty) :
    IsOpen {x | ∀ u ∈ L, x ∈ u} ∧ (F ∩ {x | ∀ u ∈ L, x ∈ u}).Nonempty := by
  induction L with
  | nil => simpa using hne
  | cons v L ih =>
    have hv := hL v List.mem_cons_self
    obtain ⟨ho, hn⟩ := ih fun u hu ↦ hL u (List.mem_cons_of_mem _ hu)
    have heq : {x | ∀ u ∈ v :: L, x ∈ u} = v ∩ {x | ∀ u ∈ L, x ∈ u} := by
      ext x
      simp
    rw [heq]
    exact ⟨hv.1.inter ho, hF _ _ hv.1 ho hv.2 hn⟩

/-- In a first-countable space every point has a decreasing sequence of open neighbourhoods
forming a neighbourhood basis. -/
theorem exists_open_antitone_basis [FirstCountableTopology X] :
    ∃ B : X → ℕ → Set X, (∀ x n, IsOpen (B x n)) ∧ (∀ x n, x ∈ B x n) ∧
      (∀ x, Antitone (B x)) ∧ ∀ x W, W ∈ 𝓝 x → ∃ k, B x k ⊆ W := by
  choose u hu using fun x : X ↦ (𝓝 x).exists_antitone_basis
  refine ⟨fun x n ↦ interior (u x n), fun x n ↦ isOpen_interior,
    fun x n ↦ mem_interior_iff_mem_nhds.2 ((hu x).mem n),
    fun x m n hmn ↦ interior_mono ((hu x).antitone hmn), fun x W hW ↦ ?_⟩
  obtain ⟨k, -, hk⟩ := (hu x).toHasBasis.mem_iff.1 hW
  exact ⟨k, interior_subset.trans hk⟩

/-- In a first-countable well-filtered space, any two points of an irreducible closed set `F`
have a common upper bound in `F` for the specialisation preorder. -/
theorem exists_specLE_upper [FirstCountableTopology X] [WellFilteredSpace X] {F : Set X}
    (hF : IsIrreducible F) (hFc : IsClosed F) {a b : X} (ha : a ∈ F) (hb : b ∈ F) :
    ∃ p ∈ F, SpecLE a p ∧ SpecLE b p := by
  obtain ⟨B, hBo, hBm, hBa, hBb⟩ := exists_open_antitone_basis (X := X)
  -- The admissible choices at stage `n`, given the list `l` of earlier choices.
  let S : ℕ → List X → Set X := fun n l ↦ {x | ∀ u ∈ B a n :: B b n :: l.map (B · n), x ∈ u}
  have hS : ∀ n l, (∀ y ∈ l, y ∈ F) → (F ∩ S n l).Nonempty := by
    intro n l hl
    refine (preirreducible_inter_list hF.isPreirreducible hF.nonempty _ ?_).2
    intro u hu
    simp only [List.mem_cons, List.mem_map] at hu
    rcases hu with rfl | rfl | ⟨y, hy, rfl⟩
    · exact ⟨hBo _ _, a, ha, hBm _ _⟩
    · exact ⟨hBo _ _, b, hb, hBm _ _⟩
    · exact ⟨hBo _ _, y, hl y hy, hBm _ _⟩
  have hex : ∀ n l, ∃ x, (∀ y ∈ l, y ∈ F) → x ∈ F ∩ S n l := fun n l ↦ by
    by_cases hl : ∀ y ∈ l, y ∈ F
    · obtain ⟨x, hx⟩ := hS n l hl
      exact ⟨x, fun _ ↦ hx⟩
    · exact ⟨a, fun h ↦ (hl h).elim⟩
  choose next hnext using hex
  obtain ⟨L, hL0, hLs⟩ : ∃ L : ℕ → List X, L 0 = [] ∧ ∀ n, L (n + 1) = next n (L n) :: L n :=
    ⟨fun n ↦ Nat.rec [] (fun n l ↦ next n l :: l) n, rfl, fun _ ↦ rfl⟩
  set c : ℕ → X := fun n ↦ next n (L n)
  have hLF : ∀ n, ∀ y ∈ L n, y ∈ F := by
    intro n
    induction n with
    | zero => simp [hL0]
    | succ n ih =>
      rw [hLs]
      rintro y (_ | ⟨_, hy⟩)
      · exact (hnext n (L n) ih).1
      · exact ih y hy
  have hcS : ∀ n, c n ∈ F ∩ S n (L n) := fun n ↦ hnext n (L n) (hLF n)
  have hLmem : ∀ n, ∀ j < n, c j ∈ L n := by
    intro n
    induction n with
    | zero => intro j hj; omega
    | succ n ih =>
      intro j hj
      rw [hLs]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact List.mem_cons_of_mem _ (ih j hj)
      · exact List.mem_cons_self
  have hcF : ∀ n, c n ∈ F := fun n ↦ (hcS n).1
  have hca : ∀ n, c n ∈ B a n := fun n ↦ (hcS n).2 _ List.mem_cons_self
  have hcb : ∀ n, c n ∈ B b n := fun n ↦ (hcS n).2 _ (by simp)
  have hcc : ∀ j n, j < n → c n ∈ B (c j) n := fun j n hjn ↦
    (hcS n).2 _ (by simp only [List.mem_cons, List.mem_map]; exact Or.inr (Or.inr
      ⟨c j, hLmem n j hjn, rfl⟩))
  -- Each tail of `c` converges to its first term.
  have hlim : ∀ m, Tendsto (fun n ↦ c (m + n)) atTop (𝓝 (c m)) := by
    intro m W hW
    obtain ⟨k, hk⟩ := hBb _ W hW
    have h : ∀ᶠ n in atTop, c (m + n) ∈ W :=
      eventually_atTop.2 ⟨k + 1, fun n hn ↦ hk (hBa _ (by omega) (hcc m (m + n) (by omega)))⟩
    exact h
  set K : ℕ → Set X := fun m ↦ saturation (range fun n ↦ c (m + n))
  have hKc : ∀ m, IsCompact (K m) := by
    intro m
    have h := (hlim m).isCompact_insert_range
    rw [insert_eq_of_mem (mem_range.2 ⟨0, by simp⟩)] at h
    exact h.saturation
  have hKanti : Antitone K := by
    intro m m' hmm' x hx
    obtain ⟨y, ⟨n, rfl⟩, hy⟩ := mem_saturation_iff.1 hx
    exact mem_saturation_iff.2 ⟨c (m' + n), ⟨m' - m + n, by
      simp only [← add_assoc, Nat.add_sub_cancel' hmm']⟩, hy⟩
  have hdir : DirectedOn (· ⊇ ·) (range K) :=
    directedOn_range.2 fun i j ↦ ⟨max i j, hKanti (le_max_left _ _), hKanti (le_max_right _ _)⟩
  have hp : (F ∩ ⋂₀ range K).Nonempty := by
    by_contra h
    have hsub : ⋂₀ range K ⊆ Fᶜ := fun x hx hxF ↦ h ⟨x, hxF, hx⟩
    obtain ⟨_, ⟨m, rfl⟩, hm⟩ := WellFilteredSpace.exists_subset_of_sInter_subset (range K)
      (range_nonempty K) hdir (by rintro _ ⟨m, rfl⟩; exact ⟨hKc m, isSaturated_saturation _⟩)
      Fᶜ hFc.isOpen_compl hsub
    exact hm (subset_saturation _ ⟨0, by simp⟩) (hcF m)
  obtain ⟨p, hpF, hpK⟩ := hp
  have key : ∀ z, (∀ n, c n ∈ B z n) → SpecLE z p := by
    intro z hz
    refine specLE_iff_forall_isOpen.2 fun W hW hzW ↦ ?_
    obtain ⟨k, hk⟩ := hBb z W (hW.mem_nhds hzW)
    obtain ⟨y, ⟨n, rfl⟩, hy⟩ := mem_saturation_iff.1 (hpK (K k) ⟨k, rfl⟩)
    exact specLE_iff_forall_isOpen.1 hy W hW (hk (hBa z (Nat.le_add_right k n) (hz (k + n))))
  exact ⟨p, hpF, key a hca, key b hcb⟩

/-- **A first-countable well-filtered space is quasi-sober**: every irreducible closed set is the
closure of a point. -/
theorem quasiSober_of_firstCountable_of_wellFiltered [FirstCountableTopology X]
    [WellFilteredSpace X] : QuasiSober X := by
  refine ⟨fun {F} hF hFc ↦ ?_⟩
  let 𝒦 : Set (Set X) := (fun x ↦ saturation ({x} : Set X)) '' F
  have hdir : DirectedOn (· ⊇ ·) 𝒦 := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨p, hp, hxp, hyp⟩ := exists_specLE_upper hF hFc hx hy
    refine ⟨_, ⟨p, hp, rfl⟩, ?_, ?_⟩ <;> intro z hz <;>
      simp only [saturation_singleton_eq, mem_ofPred_eq] at hz ⊢
    · exact hxp.trans hz
    · exact hyp.trans hz
  have hupper : ∃ z ∈ F, ∀ x ∈ F, SpecLE x z := by
    by_contra h
    push Not at h
    have hsub : ⋂₀ 𝒦 ⊆ Fᶜ := fun z hz hzF ↦ by
      obtain ⟨x, hx, hxz⟩ := h z hzF
      exact hxz (by simpa [saturation_singleton_eq] using hz _ ⟨x, hx, rfl⟩)
    obtain ⟨_, ⟨x, hx, rfl⟩, hKx⟩ := WellFilteredSpace.exists_subset_of_sInter_subset 𝒦
      (hF.nonempty.image _) hdir
      (by rintro _ ⟨x, -, rfl⟩; exact ⟨isCompact_saturation_singleton x, isSaturated_saturation _⟩)
      Fᶜ hFc.isOpen_compl hsub
    exact hKx (mem_saturation_singleton x) hx
  obtain ⟨z, hz, hzF⟩ := hupper
  exact ⟨z, subset_antisymm (hFc.closure_subset_iff.2 (singleton_subset_iff.2 hz)) hzF⟩

end TopologyByExample.FirstCountableWellFilteredSober
