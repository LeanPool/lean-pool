/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.FixedTargetFourierLimits.TVBinomial

public import Mathlib.Data.Finset.Powerset

public import Mathlib.Tactic
/-! # Exact conditional weights of the free Bernoulli centers

Bit words are represented by their set of one bits. Each word has its
product Bernoulli weight. Summing over the possible free one-bit sets of a
given size yields the exact binomial factor used in Appendix D.1.
-/

@[expose] public section

namespace C153.FastSmoothing

open scoped BigOperators
open CXS61Lean3.TV

/-- Product Bernoulli mass of a specified word by its occupied bits. -/
def wordWeight {ι : Type*} (sites : Finset ι) (p : ℝ) (ones : Finset ι) : ℝ :=
  p ^ ones.card * (1 - p) ^ (sites.card - ones.card)

/-- Before normalization, the weight of any fixed pattern times the conditional
mass of a given free-center count. The weight is zero when the count exceeds
the number of free sites. -/
theorem free_count_weight {ι : Type*} [DecidableEq ι]
    {sites free fixed : Finset ι} (hfree : free ⊆ sites) (hfixed : fixed ⊆ sites)
    (hd : Disjoint fixed free) (p : ℝ) (k : ℕ) :
    (∑ chosen ∈ free.powersetCard k, wordWeight sites p (fixed ∪ chosen)) =
      wordWeight (sites \ free) p fixed * binMass free.card p k := by
  have hcard : fixed.card + free.card ≤ sites.card := by
    rw [← Finset.card_union_of_disjoint hd]
    exact Finset.card_le_card (Finset.union_subset hfixed hfree)
  calc
    _ = ∑ _chosen ∈ free.powersetCard k,
        wordWeight (sites \ free) p fixed * (p ^ k * (1 - p) ^ (free.card - k)) := by
      apply Finset.sum_congr rfl
      intro chosen hc
      obtain ⟨hsub, hk⟩ := Finset.mem_powersetCard.mp hc
      have hsize : k ≤ free.card := hk ▸ Finset.card_le_card hsub
      rw [wordWeight, wordWeight, Finset.card_sdiff_of_subset hfree,
        Finset.card_union_of_disjoint (hd.mono_right hsub), hk, pow_add]
      rw [show sites.card - (fixed.card + k) =
        (sites.card - free.card - fixed.card) + (free.card - k) by omega, pow_add]
      ring
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, binMass]; ring

/-- Mass of either outcome of a Bernoulli bit. -/
def bitWeight (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

/-- The zero-endpoint test of an independent pair has Bernoulli success weight
`(1 - p)^2`. The failure weight includes all three other endpoint patterns. -/
theorem zero_endpoints_weight (p : ℝ) (b : Bool) :
    (∑ z : Bool × Bool,
      if (!z.1 && !z.2) = b then bitWeight p z.1 * bitWeight p z.2 else 0) =
      bitWeight ((1 - p) ^ 2) b := by
  cases b <;> simp [Fintype.sum_prod_type, bitWeight] <;> ring

/-- Disjoint endpoint pairs give the product Bernoulli law for the entire
eligibility vector before the center bits are considered. -/
theorem eligible_vector_weight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (target : ι → Bool) :
    (∑ e : ι → Bool × Bool, ∏ i,
      if (!(e i).1 && !(e i).2) = target i then
        bitWeight p (e i).1 * bitWeight p (e i).2 else 0) =
      ∏ i, bitWeight ((1 - p) ^ 2) (target i) := by
  let w (i : ι) (z : Bool × Bool) :=
    if (!z.1 && !z.2) = target i then bitWeight p z.1 * bitWeight p z.2 else 0
  change (∑ e : ι → Bool × Bool, ∏ i, w i (e i)) = _
  calc
    _ = ∏ i, ∑ z, w i z := (Fintype.prod_sum w).symm
    _ = _ := Finset.prod_congr rfl fun i _ ↦ zero_endpoints_weight p (target i)

end C153.FastSmoothing
