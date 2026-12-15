/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.DowkerAlephTwo.Ordinals
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The walk topology on `ω₂ × ℤ`

Points are pairs `(ξ, j)` with `ξ < ω₂` and `j ∈ ℤ`. A set `U` is open when, at each of its points
`(δ, j)` with `δ` of cofinality `ω₁`, it contains `(ξ, j + ρ₂(ξ, δ))` for all `ξ` in a left
neighbourhood of `δ`. All other points are isolated. The sets
`G δ j γ = {(δ, j)} ∪ {(ξ, j + ρ₂(ξ, δ)) : γ < ξ < δ}` form a local base of clopen sets at
`(δ, j)` (`isOpen_G`, `isClosed_G`).

Main results:
* the space is `T₁` and regular (hence Hausdorff);
* the initial pieces `{p | p.o ≤ β}` are clopen (`isClopen_le`) and Lindelöf (`isLindelof_le`);
* two disjoint closed sets, one of them inside an initial piece, have disjoint open
  neighbourhoods (`separatedNhds_of_bounded`);
* the sets `{p | n ≤ p.z}` are open (`isOpen_z_ge`).

## References

* R. R. Carvalho and V. de O. Rodrigues, *A Dowker P-space of cardinality ℵ₂ in ZFC*,
  arXiv:2612.09821v1 (2026), preprint, Definition 6.4, Lemma 6.5 and Proposition 6.6 (read in
  full). Departures: the openness condition and the basic sets use a strict lower bound `γ < ξ`
  instead of a successor ordinal `γ ≤ ξ` (the same topology); the Lindelöf induction merges the
  successor and countable-cofinality cases; the separation lemma replaces the paper's route to
  normality through extensions of maps (Lemma 6.11, Proposition 6.12) and uses only regularity
  and the Lindelöf property of initial pieces. The proof of `hasSeparatingCover_of_isLindelof`
  follows Mathlib's `IsClosed.HasSeparatingCover`.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

noncomputable section

open Set Topology Filter

namespace TopologyByExample.DowkerAlephTwo

/-- A point of `ω₂ × ℤ`. -/
@[ext]
structure Pt where
  /-- The ordinal coordinate. -/
  o : Omega2
  /-- The integer coordinate. -/
  z : ℤ

/-- The walk topology on `ω₂ × ℤ`. -/
instance : TopologicalSpace Pt where
  IsOpen U := ∀ p ∈ U, p.o ∈ E →
    ∃ γ < p.o, ∀ ξ, γ < ξ → ξ < p.o → (⟨ξ, p.z + rho2 ξ p.o⟩ : Pt) ∈ U
  isOpen_univ _ _ hp := by
    obtain ⟨γ, hγ⟩ := exists_lt_of_mem_E hp
    exact ⟨γ, hγ, fun _ _ _ ↦ mem_univ _⟩
  isOpen_inter U V hU hV p hp hE := by
    obtain ⟨γ₁, h₁, hU'⟩ := hU p hp.1 hE
    obtain ⟨γ₂, h₂, hV'⟩ := hV p hp.2 hE
    exact ⟨max γ₁ γ₂, max_lt h₁ h₂, fun ξ hξ hξp ↦
      ⟨hU' ξ (lt_of_le_of_lt (le_max_left _ _) hξ) hξp,
        hV' ξ (lt_of_le_of_lt (le_max_right _ _) hξ) hξp⟩⟩
  isOpen_sUnion S hS p hp hE := by
    obtain ⟨U, hUS, hpU⟩ := mem_sUnion.mp hp
    obtain ⟨γ, hγ, hU⟩ := hS U hUS p hpU hE
    exact ⟨γ, hγ, fun ξ h1 h2 ↦ mem_sUnion.mpr ⟨U, hUS, hU ξ h1 h2⟩⟩

theorem isOpen_iff {U : Set Pt} : IsOpen U ↔ ∀ p ∈ U, p.o ∈ E →
    ∃ γ < p.o, ∀ ξ, γ < ξ → ξ < p.o → (⟨ξ, p.z + rho2 ξ p.o⟩ : Pt) ∈ U := Iff.rfl

/-- A closed set missing a point `p` of cofinality `ω₁` misses a whole basic neighbourhood. -/
theorem IsClosed.exists_avoid {F : Set Pt} (hF : IsClosed F) {p : Pt} (hp : p ∉ F)
    (hE : p.o ∈ E) : ∃ γ < p.o, ∀ ξ, γ < ξ → ξ < p.o → (⟨ξ, p.z + rho2 ξ p.o⟩ : Pt) ∉ F :=
  isOpen_iff.mp hF.isOpen_compl p hp hE

/-- The basic neighbourhood `{(δ, j)} ∪ {(ξ, j + ρ₂(ξ, δ)) : γ < ξ < δ}`. -/
def G (δ : Omega2) (j : ℤ) (γ : Omega2) : Set Pt :=
  {p | p = ⟨δ, j⟩ ∨ (γ < p.o ∧ p.o < δ ∧ p.z = j + rho2 p.o δ)}

theorem mem_G_self (δ : Omega2) (j : ℤ) (γ : Omega2) : (⟨δ, j⟩ : Pt) ∈ G δ j γ := Or.inl rfl

theorem isOpen_G (δ : Omega2) (j : ℤ) {γ : Omega2} (hγ : γ < δ) :
    IsOpen (G δ j γ) := by
  rintro p (rfl | ⟨hγp, hpδ, hpz⟩) hE
  · exact ⟨γ, hγ, fun ξ h1 h2 ↦ Or.inr ⟨h1, h2, rfl⟩⟩
  · obtain ⟨θ, hθ, hadd⟩ := rho2_add hE δ hpδ.le
    refine ⟨max γ θ, max_lt hγp hθ, fun ξ h1 h2 ↦ Or.inr ⟨?_, h2.trans hpδ, ?_⟩⟩
    · exact lt_of_le_of_lt (le_max_left _ _) h1
    · simp only [hpz, hadd ξ (lt_of_le_of_lt (le_max_right _ _) h1) h2.le]
      push_cast
      ring

theorem isClosed_singleton_pt (q : Pt) : IsClosed ({q} : Set Pt) := by
  rw [← isOpen_compl_iff]
  intro p hp hE
  rcases lt_or_ge q.o p.o with h | h
  · refine ⟨q.o, h, fun ξ h1 _ he ↦ ?_⟩
    rw [mem_singleton_iff] at he
    exact h1.ne (congrArg Pt.o he).symm
  · obtain ⟨γ, hγ⟩ := exists_lt_of_mem_E hE
    refine ⟨γ, hγ, fun ξ _ h2 he ↦ ?_⟩
    rw [mem_singleton_iff] at he
    exact (h2.trans_le h).ne (congrArg Pt.o he)

instance : T1Space Pt := ⟨isClosed_singleton_pt⟩

theorem isOpen_singleton_of_not_mem {p : Pt} (hp : p.o ∉ E) : IsOpen ({p} : Set Pt) := by
  rintro q rfl hE
  exact absurd hE hp

theorem isClosed_G (δ : Omega2) (j : ℤ) {γ : Omega2} (hγ : γ < δ) :
    IsClosed (G δ j γ) := by
  rw [← isOpen_compl_iff]
  intro p hp hE
  rcases lt_or_ge δ p.o with h | h
  · refine ⟨δ, h, fun ξ h1 _ hG ↦ ?_⟩
    rcases hG with he | ⟨_, h3, _⟩
    · exact h1.ne (congrArg Pt.o he).symm
    · exact h1.asymm h3
  rcases le_or_gt p.o γ with h' | h'
  · obtain ⟨γ', hγ'⟩ := exists_lt_of_mem_E hE
    refine ⟨γ', hγ', fun ξ _ h2 hG ↦ ?_⟩
    rcases hG with he | ⟨h3, _, _⟩
    · have : ξ = δ := congrArg Pt.o he
      exact absurd (h2.trans_le (h'.trans hγ.le)) (by rw [this]; exact lt_irrefl _)
    · exact absurd (h3.trans (h2.trans_le h')) (lt_irrefl _)
  · obtain ⟨θ, hθ, hadd⟩ := rho2_add hE δ h
    refine ⟨max γ θ, max_lt h' hθ, fun ξ h1 h2 hG ↦ hp ?_⟩
    rcases hG with he | ⟨_, _, h5⟩
    · have : ξ = δ := congrArg Pt.o he
      exact absurd (h2.trans_le h) (by rw [this]; exact lt_irrefl _)
    · have hz : p.z = j + rho2 p.o δ := by
        simp only [hadd ξ (lt_of_le_of_lt (le_max_right _ _) h1) h2.le] at h5
        push_cast at h5
        linarith
      rcases h.lt_or_eq with hlt | heq
      · exact Or.inr ⟨h', hlt, hz⟩
      · left
        exact Pt.ext heq (by simp [hz, heq])

instance : RegularSpace Pt := by
  refine .of_exists_mem_nhds_isClosed_subset fun p s hs ↦ ?_
  obtain ⟨U, hUs, hU, hpU⟩ := mem_nhds_iff.mp hs
  by_cases hE : p.o ∈ E
  · obtain ⟨γ, hγ, hsub⟩ := hU p hpU hE
    refine ⟨G p.o p.z γ, (isOpen_G p.o p.z hγ).mem_nhds (mem_G_self _ _ _),
      isClosed_G p.o p.z hγ, fun q hq ↦ hUs ?_⟩
    rcases hq with rfl | ⟨h1, h2, h3⟩
    · exact hpU
    · have := hsub q.o h1 h2
      rwa [← h3] at this
  · exact ⟨{p}, (isOpen_singleton_of_not_mem hE).mem_nhds rfl, isClosed_singleton_pt p,
      singleton_subset_iff.mpr (hUs hpU)⟩

/-- The initial piece below `β` (inclusive). -/
def Le (β : Omega2) : Set Pt := {p | p.o ≤ β}

theorem mem_Le {p : Pt} {β : Omega2} : p ∈ Le β ↔ p.o ≤ β := Iff.rfl

theorem isOpen_gt (β : Omega2) : IsOpen {p : Pt | β < p.o} := fun _ hp _ ↦
  ⟨β, hp, fun _ h1 _ ↦ h1⟩

theorem isClopen_le (β : Omega2) : IsClopen (Le β) := by
  refine ⟨?_, ?_⟩
  · rw [← isOpen_compl_iff]
    convert isOpen_gt β using 1
    ext p
    simp [Le]
  · intro p hp hE
    obtain ⟨γ, hγ⟩ := exists_lt_of_mem_E hE
    exact ⟨γ, hγ, fun _ _ h2 ↦ (h2.trans_le hp).le⟩

theorem isOpen_z_ge (n : ℤ) : IsOpen {p : Pt | n ≤ p.z} := by
  intro p hp hE
  obtain ⟨γ, hγ⟩ := exists_lt_of_mem_E hE
  refine ⟨γ, hγ, fun ξ _ _ ↦ ?_⟩
  change n ≤ p.z + rho2 ξ p.o
  have : n ≤ p.z := hp
  omega

/-- **Initial pieces are Lindelöf** (Carvalho–Rodrigues, Proposition 6.6(v)). -/
theorem isLindelof_le (β : Omega2) : IsLindelof (Le β) := by
  induction β using WellFoundedLT.induction with
  | _ β IH =>
  by_cases hβ : β ∈ E
  · refine isLindelof_of_countable_subcover fun {ι} U hU hcov ↦ ?_
    have hex : ∀ z : ℤ, ∃ i, (⟨β, z⟩ : Pt) ∈ U i :=
      fun z ↦ mem_iUnion.mp (hcov (mem_Le.mpr (le_refl β)))
    choose i hi using hex
    have hex' : ∀ z : ℤ, ∃ γ < β, ∀ ξ, γ < ξ → ξ < β → (⟨ξ, z + rho2 ξ β⟩ : Pt) ∈ U (i z) :=
      fun z ↦ hU (i z) _ (hi z) hβ
    choose g hg hgU using hex'
    obtain ⟨γ, hγβ, hγ⟩ := exists_bound_of_mem_E hβ (countable_range g)
      (by rintro _ ⟨z, rfl⟩; exact hg z)
    obtain ⟨t, htc, ht⟩ := (IH γ hγβ).elim_countable_subcover U hU
      (fun p hp ↦ hcov (mem_Le.mpr ((mem_Le.mp hp).trans hγβ.le)))
    refine ⟨t ∪ range i, htc.union (countable_range i), fun p hp ↦ ?_⟩
    have hp' : p.o ≤ β := mem_Le.mp hp
    rcases le_or_gt p.o γ with h1 | h1
    · obtain ⟨k, hk, hpk⟩ := mem_iUnion₂.mp (ht (mem_Le.mpr h1))
      exact mem_iUnion₂.mpr ⟨k, Or.inl hk, hpk⟩
    rcases hp'.lt_or_eq with h2 | h2
    · refine mem_iUnion₂.mpr ⟨i (p.z - rho2 p.o β), Or.inr ⟨_, rfl⟩, ?_⟩
      have := hgU (p.z - rho2 p.o β) p.o ((hγ _ ⟨_, rfl⟩).trans h1) h2
      convert this using 1
      ext <;> simp
    · refine mem_iUnion₂.mpr ⟨i p.z, Or.inr ⟨_, rfl⟩, ?_⟩
      have := hi p.z
      rw [← h2] at this
      exact this
  · obtain ⟨S, hSc, hSβ, hScof⟩ := exists_countable_cofinal_of_not_mem_E hβ
    have heq : Le β = range (fun z : ℤ ↦ (⟨β, z⟩ : Pt)) ∪ ⋃ s ∈ S, Le s := by
      ext p
      simp only [Le, mem_ofPred_eq, mem_union, mem_range, mem_iUnion, exists_prop]
      constructor
      · intro hp
        rcases hp.lt_or_eq with h | h
        · obtain ⟨s, hs, hps⟩ := hScof p.o h
          exact Or.inr ⟨s, hs, hps⟩
        · exact Or.inl ⟨p.z, by ext <;> simp [h]⟩
      · rintro (⟨z, rfl⟩ | ⟨s, hs, hps⟩)
        · exact le_rfl
        · exact hps.trans (hSβ s hs).le
    rw [heq]
    exact (countable_range _).isLindelof.union
      (hSc.isLindelof_biUnion fun s hs ↦ IH s (hSβ s hs))

/-- A Lindelöf set and a disjoint closed set in a regular space: a countable separating cover.
(The argument of Mathlib's `IsClosed.HasSeparatingCover`, for a Lindelöf set.) -/
theorem hasSeparatingCover_of_isLindelof {X : Type*} [TopologicalSpace X] [RegularSpace X]
    {s t : Set X} (hs : IsLindelof s) (ht : IsClosed t) (hst : Disjoint s t) :
    HasSeparatingCover s t := by
  rcases isEmpty_or_nonempty X with hX | hX
  · rw [eq_empty_of_isEmpty s]
    exact hasSeparatingCovers_iff_separatedNhds.mpr (SeparatedNhds.empty_left t) |>.1
  have (a : X) : ∃ n : Set X, IsOpen n ∧ Disjoint (closure n) t ∧ (a ∈ s → a ∈ n) := by
    by_cases ains : a ∈ s
    · obtain ⟨n, nna, ncl, nsubkc⟩ :=
        ((regularSpace_tfae X).out 1 4 :).mp ‹RegularSpace X› a tᶜ <|
          ht.compl_mem_nhds (disjoint_left.mp hst ains)
      exact ⟨interior n, isOpen_interior,
        disjoint_left.mpr fun ⦃_⦄ ain ↦
          nsubkc <| (IsClosed.closure_subset_iff ncl).mpr interior_subset ain,
        fun _ ↦ mem_interior_iff_mem_nhds.mpr nna⟩
    · exact ⟨∅, isOpen_empty, SeparatedNhds.empty_left t |>.disjoint_closure_left,
        fun h ↦ absurd h ains⟩
  choose u u_open u_dis u_nhds using this
  obtain ⟨f, f_cov⟩ := hs.indexed_countable_subcover
    u u_open (fun a ainh ↦ mem_iUnion.mpr ⟨a, u_nhds a ainh⟩)
  exact ⟨u ∘ f, f_cov, fun n ↦ ⟨u_open (f n), u_dis (f n)⟩⟩

/-- Two disjoint closed sets, one of them inside an initial piece, have disjoint open
neighbourhoods. -/
theorem separatedNhds_of_bounded {A B : Set Pt} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : Disjoint A B) {β : Omega2} (hAβ : A ⊆ Le β) : SeparatedNhds A B := by
  have hL := isLindelof_le β
  have hAL : IsLindelof A := hL.of_isClosed_subset hA hAβ
  have hBL : IsLindelof (B ∩ Le β) := hL.of_isClosed_subset (hB.inter (isClopen_le β).1)
    inter_subset_right
  have hAB' : Disjoint A (B ∩ Le β) := hAB.mono_right inter_subset_left
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := hasSeparatingCovers_iff_separatedNhds.mp
    ⟨hasSeparatingCover_of_isLindelof hAL (hB.inter (isClopen_le β).1) hAB',
      hasSeparatingCover_of_isLindelof hBL hA hAB'.symm⟩
  refine ⟨U ∩ Le β, V ∪ (Le β)ᶜ, hU.inter (isClopen_le β).2,
    hV.union (isClopen_le β).1.isOpen_compl, subset_inter hAU hAβ, ?_, ?_⟩
  · intro p hp
    by_cases hpL : p ∈ Le β
    · exact Or.inl (hBV ⟨hp, hpL⟩)
    · exact Or.inr hpL
  · rw [disjoint_iff_inter_eq_empty]
    ext p
    simp only [mem_inter_iff, mem_union, mem_compl_iff, mem_empty_iff_false, iff_false]
    rintro ⟨⟨hpU, hpL⟩, hpV | hpL'⟩
    · exact disjoint_left.mp hUV hpU hpV
    · exact hpL' hpL

end TopologyByExample.DowkerAlephTwo
