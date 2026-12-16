/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Infra.BK.Core
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Hom.Basic

/-!
# Disjoint occurrence of events on `ι → Bool`

Configurations are `ω : ι → Bool` with the coordinatewise order `false < true`; an event is a
`Set (ι → Bool)` and is *increasing* if it is an upper set. The *disjoint occurrence*
`disjointOcc A B` is the set of `ω` for which there are disjoint finite sets `K L ⊆ ι` such that
every configuration agreeing with `ω` on `K` lies in `A` and every configuration agreeing with `ω`
on `L` lies in `B`.

The probability `prob p A` is the sum of `weight p ω = ∏ i, (if ω i then p i else 1 - p i)` over
`ω ∈ A` (independent Bernoulli coordinates).

* `AhlbergHoffman.BK.isUpperSet_disjointOcc`: `A □ B` is increasing for increasing `A`, `B`;
* `AhlbergHoffman.BK.prob_disjointOcc_le_of_half`: the BK inequality when all `p i ≤ 1/2` or
  `p i = 1`, via the families-of-finite-sets core (`Infra/BK/Core`).
-/

@[expose] public section

open Finset

namespace AhlbergHoffman.BK

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The disjoint occurrence `A □ B`: there are disjoint finite sets `K` and `L` of coordinates such
that every configuration agreeing with `ω` on `K` lies in `A` and every configuration agreeing with
`ω` on `L` lies in `B`. -/
def disjointOcc (A B : Set (ι → Bool)) : Set (ι → Bool) :=
  {ω | ∃ K L : Finset ι, Disjoint K L ∧ (∀ ω' : ι → Bool, (∀ i ∈ K, ω' i = ω i) → ω' ∈ A) ∧
    ∀ ω' : ι → Bool, (∀ i ∈ L, ω' i = ω i) → ω' ∈ B}

@[inherit_doc] scoped infixl:70 " □ " => disjointOcc

/-- Weight of a configuration under independent Bernoulli coordinates with open probabilities
`p`. -/
def weight (p : ι → ℝ) (ω : ι → Bool) : ℝ := ∏ i, if ω i then p i else 1 - p i

/-- Probability of an event under independent Bernoulli coordinates with open probabilities `p`
(the sum of the weights of its configurations). -/
noncomputable def prob (p : ι → ℝ) (A : Set (ι → Bool)) : ℝ := ∑ ω, A.indicator (weight p) ω

variable {p : ι → ℝ}

omit [Fintype ι] [DecidableEq ι] in
/-- If a witness set works for an upper set at `ω`, it works at every larger configuration. -/
lemma witness_mono {A : Set (ι → Bool)} (hA : IsUpperSet A) {K : Finset ι} {ω ω2 : ι → Bool}
    (hle : ω ≤ ω2) (h : ∀ ω' : ι → Bool, (∀ i ∈ K, ω' i = ω i) → ω' ∈ A) :
    ∀ ω' : ι → Bool, (∀ i ∈ K, ω' i = ω2 i) → ω' ∈ A := by
  classical
  intro ω' hω'
  refine hA (a := fun i => if i ∈ K then ω i else ω' i) ?_ (h _ fun i hi => by simp [hi])
  intro i
  by_cases hi : i ∈ K
  · simp only [hi, ite_true]; rw [hω' i hi]; exact hle i
  · simp [hi]

omit [Fintype ι] [DecidableEq ι] in
/-- If `A` and `B` are increasing, so is `A □ B`. -/
theorem isUpperSet_disjointOcc {A B : Set (ι → Bool)} (hA : IsUpperSet A) (hB : IsUpperSet B) :
    IsUpperSet (disjointOcc A B) := by
  intro ω ω2 hle ⟨K, L, hd, hK, hL⟩
  exact ⟨K, L, hd, witness_mono hA hle hK, witness_mono hB hle hL⟩

/-- The configuration with open set `s`. -/
def cfg (s : Finset ι) : ι → Bool := fun i => decide (i ∈ s)

/-- Finite sets of coordinates and configurations are equivalent. -/
def cfgEquiv : Finset ι ≃ (ι → Bool) where
  toFun := cfg
  invFun ω := Finset.univ.filter fun i => ω i = true
  left_inv s := by ext i; simp [cfg]
  right_inv ω := by funext i; simp [cfg]

omit [Fintype ι] in
lemma monotone_cfg : Monotone (cfg : Finset ι → ι → Bool) := by
  intro s t hst i
  by_cases h : i ∈ s
  · simp [cfg, h, hst h]
  · simp [cfg, h]

lemma prob_eq_core (p : ι → ℝ) (A : Set (ι → Bool)) :
    prob p A = Core.prob p Finset.univ (cfg ⁻¹' A) := by
  unfold prob Core.prob
  rw [Finset.powerset_univ]
  refine (Fintype.sum_equiv cfgEquiv _ _ fun s => ?_).symm
  have hw : Core.wt p Finset.univ s = weight p (cfg s) := by simp [Core.wt, weight, cfg]
  change _ = A.indicator (weight p) (cfg s)
  by_cases h : cfg s ∈ A
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show s ∈ cfg ⁻¹' A from h), hw]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show s ∉ cfg ⁻¹' A from h)]

omit [Fintype ι] in
lemma cfg_preimage_disjointOcc_subset (A B : Set (ι → Bool)) :
    cfg ⁻¹' disjointOcc A B ⊆ Core.disjOcc (cfg ⁻¹' A) (cfg ⁻¹' B) := by
  rintro s ⟨K, L, hd, hK, hL⟩
  refine ⟨K.filter (· ∈ s), L.filter (· ∈ s), ?_, ?_,
    Finset.disjoint_filter_filter hd, hK _ ?_, hL _ ?_⟩
  · intro i hi; exact (Finset.mem_filter.1 hi).2
  · intro i hi; exact (Finset.mem_filter.1 hi).2
  · intro i hi
    simp [cfg, hi]
  · intro i hi
    simp [cfg, hi]

lemma prob_nonneg (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (A : Set (ι → Bool)) : 0 ≤ prob p A := by
  rw [prob_eq_core]; exact Core.prob_nonneg hp _ _

lemma prob_univ (p : ι → ℝ) : prob p Set.univ = 1 := by
  rw [prob_eq_core]; exact Core.prob_univ p _

lemma prob_mono (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) {A B : Set (ι → Bool)} (h : A ⊆ B) :
    prob p A ≤ prob p B := by
  rw [prob_eq_core, prob_eq_core]
  exact Core.prob_mono hp fun s _ hs => h hs

/-- The BK inequality for increasing events when every coordinate has open probability at most
`1/2` or equal to `1`. -/
theorem prob_disjointOcc_le_of_half (hp : ∀ i, 0 ≤ p i ∧ (p i ≤ 1 / 2 ∨ p i = 1))
    {A B : Set (ι → Bool)} (hA : IsUpperSet A) (hB : IsUpperSet B) :
    prob p (disjointOcc A B) ≤ prob p A * prob p B := by
  have hp' : ∀ i, 0 ≤ p i ∧ p i ≤ 1 := by
    intro i
    refine ⟨(hp i).1, ?_⟩
    rcases (hp i).2 with h | h
    · linarith
    · exact h.le
  rw [prob_eq_core, prob_eq_core, prob_eq_core]
  exact (Core.prob_mono hp' fun s _ h => cfg_preimage_disjointOcc_subset A B h).trans
    (Core.prob_disjOcc_le hp _ _ _ (hA.preimage monotone_cfg) (hB.preimage monotone_cfg))

end AhlbergHoffman.BK
