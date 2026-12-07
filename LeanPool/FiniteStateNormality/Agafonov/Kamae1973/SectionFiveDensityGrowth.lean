/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SectionFiveIndicatorAlgebra
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.LiminfLimsup

/-!
# Positive lower density and support enumeration

A binary sequence with positive lower density has infinite support. Its
increasing support enumerator has eventual linear growth, and the same
conclusion applies to any strictly increasing selector whose range indicator
has positive lower density.

Kamae (1973), Section 5, condition (5.2), pp. 148–149.
-/

@[expose] public section



namespace Agafonov
namespace Kamae1973

open Filter Topology

/-- Positive lower density gives a fixed positive lower bound on all
sufficiently long prefix densities. This is the quantitative form of
condition (5.2) used in Kamae (1973), Section 5, pp. 148–149. -/
private theorem positiveLowerDensity_eventually_lower
    (x : ℕ → Bool) (hx : HasPositiveLowerDensity x) :
    ∃ δ : ℝ, ∃ N₀ : ℕ, 0 < δ ∧
      ∀ N : ℕ, N₀ ≤ N →
        δ < (oneRank x N : ℝ) / (N : ℝ) := by
  let f : ℕ → ℝ := fun N => (oneRank x N : ℝ) / (N : ℝ)
  let d : ℝ := liminf f atTop
  have hd : 0 < d := hx
  let δ : ℝ := d / 2
  have hδ : 0 < δ := by
    dsimp [δ]
    linarith
  have hδd : δ < liminf f atTop := by
    dsimp [δ, d]
    linarith
  have hbounded : atTop.IsBoundedUnder (· ≥ ·) f := by
    apply isBoundedUnder_of_eventually_ge (a := 0)
    filter_upwards [] with N
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hevent : ∀ᶠ N : ℕ in atTop, δ < f N :=
    eventually_lt_of_lt_liminf hδd hbounded
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hevent
  refine ⟨δ, N₀, hδ, ?_⟩
  intro N hN
  simpa [f] using hN₀ N hN

/-- If the support is bounded by M, then every prefix contains at most
M + 1 true entries. -/
private theorem oneRank_le_of_support_bdd
    (x : ℕ → Bool) (M : ℕ)
    (hM : ∀ i, x i = true → i ≤ M) (N : ℕ) :
    oneRank x N ≤ M + 1 := by
  unfold oneRank
  have hsubset :
      (Finset.range N).filter (fun i => x i = true) ⊆
        Finset.range (M + 1) := by
    intro i hi
    have hxi : x i = true := (Finset.mem_filter.mp hi).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hM i hxi))
  calc
    ((Finset.range N).filter (fun i => x i = true)).card ≤
        (Finset.range (M + 1)).card :=
      Finset.card_le_card hsubset
    _ = M + 1 := by simp

/-- Positive lower density forces infinitely many true entries: otherwise
all prefix counts would be bounded, contradicting the eventual positive
lower bound for their normalized values. Kamae (1973), condition (5.2),
pp. 148–149. -/
theorem positiveLowerDensity_infiniteOnes
    (x : ℕ → Bool) (hx : HasPositiveLowerDensity x) :
    HasInfiniteOnes x := by
  classical
  by_contra hnot
  change ¬ Set.Infinite {i : ℕ | x i = true} at hnot
  have hfinite : ({i : ℕ | x i = true}).Finite := by
    by_contra hfin
    exact hnot hfin
  obtain ⟨M, hM⟩ := hfinite.bddAbove
  have hsupportBound : ∀ i, x i = true → i ≤ M := by
    intro i hi
    exact hM hi
  obtain ⟨δ, N₀, hδ, hN₀⟩ :=
    positiveLowerDensity_eventually_lower x hx
  obtain ⟨N, hN⟩ :=
    exists_nat_gt (max (N₀ : ℝ) (((M + 1 : ℕ) : ℝ) / δ))
  have hN₀' : N₀ ≤ N := by
    exact Nat.cast_le.mp
      (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hN))
  have hK : (((M + 1 : ℕ) : ℝ) / δ) < (N : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hN
  have hKmul : ((M + 1 : ℕ) : ℝ) < δ * (N : ℝ) := by
    have h := (div_lt_iff₀ hδ).mp hK
    nlinarith [h]
  have hNpos : 0 < (N : ℝ) := by
    by_contra hn
    have hn' : (N : ℝ) ≤ 0 := le_of_not_gt hn
    have hmul : δ * (N : ℝ) ≤ 0 := by
      calc
        δ * (N : ℝ) ≤ δ * 0 :=
          mul_le_mul_of_nonneg_left hn' hδ.le
        _ = 0 := by ring
    linarith
  have hratio := hN₀ N hN₀'
  have hmul :
      δ * (N : ℝ) < (oneRank x N : ℝ) :=
    (lt_div_iff₀ hNpos).1 hratio
  have hrank : oneRank x N ≤ M + 1 :=
    oneRank_le_of_support_bdd x M hsupportBound N
  have hrankReal :
      (oneRank x N : ℝ) ≤ ((M + 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr hrank
  exact (not_lt_of_ge hrankReal) (lt_trans hKmul hmul)

/-- The k-th true position is at least k, since the support enumerator
is strictly increasing. -/
private theorem index_le_kthOne
    (x : ℕ → Bool) (hx : HasInfiniteOnes x) (k : ℕ) :
    k ≤ kthOne x k := by
  induction k with
  | zero =>
      exact Nat.zero_le _
  | succ k ih =>
      have hlt :
          kthOne x k < kthOne x (k + 1) :=
        kthOne_strictMono x hx (Nat.lt_succ_self k)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih hlt)

/-- The support enumerator of a positive-lower-density binary sequence has
eventual linear growth. At the prefix ending immediately after its k-th
one, the prefix count is k+1; applying condition (5.2) there gives
kthOne x k ≤ (2 / δ) * k for all sufficiently large k.
Kamae (1973), Section 5, pp. 148–149. -/
theorem positiveLowerDensity_kthOne_growth
    (x : ℕ → Bool) (hx : HasPositiveLowerDensity x) :
    HasLinearGrowth (kthOne x) := by
  obtain ⟨δ, N₀, hδ, hN₀⟩ :=
    positiveLowerDensity_eventually_lower x hx
  have hinf : HasInfiniteOnes x :=
    positiveLowerDensity_infiniteOnes x hx
  refine ⟨2 / δ, Filter.eventually_atTop.2 ⟨max N₀ 1, ?_⟩⟩
  intro k hk
  have hkN : N₀ ≤ k :=
    le_trans (Nat.le_max_left _ _) hk
  have hkpos : 1 ≤ k :=
    le_trans (Nat.le_max_right _ _) hk
  have hkindex : k ≤ kthOne x k :=
    index_le_kthOne x hinf k
  have hcutoff : N₀ ≤ kthOne x k + 1 :=
    le_trans hkN
      (le_trans (Nat.le_add_right k 1)
        (Nat.add_le_add_right hkindex 1))
  have hratio := hN₀ (kthOne x k + 1) hcutoff
  rw [oneRank_succ_kthOne x hinf k] at hratio
  have hden : 0 < ((kthOne x k + 1 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.zero_lt_succ (kthOne x k))
  have hmul :
      δ * ((kthOne x k + 1 : ℕ) : ℝ) <
        ((k + 1 : ℕ) : ℝ) :=
    (lt_div_iff₀ hden).1 hratio
  have hquot :
      (kthOne x k : ℝ) + 1 < ((k : ℝ) + 1) / δ := by
    apply (lt_div_iff₀ hδ).2
    simpa only [Nat.cast_add, Nat.cast_one, mul_comm] using hmul
  have hkreal : (1 : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast hkpos
  have hlinear : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by
    linarith
  have hdiv :
      ((k : ℝ) + 1) / δ ≤ (2 * (k : ℝ)) / δ :=
    div_le_div_of_nonneg_right hlinear hδ.le
  refine le_of_lt ?_
  calc
    (kthOne x k : ℝ) < (kthOne x k : ℝ) + 1 := by linarith
    _ < ((k : ℝ) + 1) / δ := hquot
    _ ≤ (2 * (k : ℝ)) / δ := hdiv
    _ = (2 / δ) * (k : ℝ) := by ring

/-- A strictly increasing selector with a positive-lower-density range
indicator has eventual linear growth. Its support enumerator is the
selector itself, by the range-indicator identity. Kamae (1973),
Lemma 4.1, p. 141, and Section 5, pp. 148–149. -/
theorem positiveLowerDensity_rangeIndicator_growth
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (h : HasPositiveLowerDensity (rangeIndicator τ)) :
    HasLinearGrowth τ := by
  simpa only [kthOne_rangeIndicator τ hτ] using
    positiveLowerDensity_kthOne_growth (rangeIndicator τ) h

end Kamae1973
end Agafonov
