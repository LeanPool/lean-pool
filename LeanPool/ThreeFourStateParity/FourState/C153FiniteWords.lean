/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.ThreeFourStateParity.FourState.C153FastConditionalWeights

public import LeanPool.FixedTargetFourierLimits.TVScoreMoments
/-! # Finite independent Bernoulli words and count mixtures -/

@[expose] public section

open scoped BigOperators

namespace C153.FastSmoothing

open CXS61Lean3.TV

/-- Exact product weight of a finite Bernoulli word. -/
def independentWeight {ι : Type*} [Fintype ι] (p : ℝ) (w : ι → Bool) : ℝ :=
  ∏ i, bitWeight p (w i)

theorem bitWeight_nonneg {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (b : Bool) :
    0 ≤ bitWeight p b := by
  cases b <;> simp [bitWeight, hp, sub_nonneg.mpr hp₁]

theorem independentWeight_nonneg {ι : Type*} [Fintype ι] {p : ℝ}
    (hp : 0 ≤ p) (hp₁ : p ≤ 1) (w : ι → Bool) : 0 ≤ independentWeight p w :=
  Finset.prod_nonneg fun i _ ↦ bitWeight_nonneg hp hp₁ (w i)

theorem sum_independentWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) :
    (∑ w : ι → Bool, independentWeight p w) = 1 := by
  classical
  unfold independentWeight
  rw [← Fintype.prod_sum]
  simp [bitWeight]

/-- The set of occupied sites of a word. -/
def occupied {ι : Type*} [Fintype ι] (w : ι → Bool) : Finset ι :=
  Finset.univ.filter fun i ↦ w i = true

private noncomputable def boolFinsetEquiv {ι : Type*} [Fintype ι] :
    (ι → Bool) ≃ Finset ι := by
  classical
  exact
    { toFun := occupied
      invFun := fun S i ↦ decide (i ∈ S)
      left_inv := fun w ↦ by funext i; cases h : w i <;> simp [occupied, h]
      right_inv := fun S ↦ by ext i; simp [occupied] }

private theorem independentWeight_eq_occupied {ι : Type*} [Fintype ι]
    (p : ℝ) (w : ι → Bool) :
    independentWeight p w = p ^ (occupied w).card *
      (1 - p) ^ (Fintype.card ι - (occupied w).card) := by
  classical
  unfold independentWeight
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ w i = true)]
  have h₁ : (∏ i ∈ occupied w, bitWeight p (w i)) = p ^ (occupied w).card := by
    rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro i hi
    simp only [occupied, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [bitWeight, hi]
  have h₀ : (∏ i ∈ Finset.univ.filter (fun i ↦ ¬w i = true), bitWeight p (w i)) =
      (1 - p) ^ (Fintype.card ι - (occupied w).card) := by
    have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
      (p := fun i ↦ w i = true)
    change (occupied w).card + _ = Fintype.card ι at hcard
    rw [← show (Finset.univ.filter fun i ↦ ¬w i = true).card =
      Fintype.card ι - (occupied w).card by omega, ← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    cases h : w i <;> simp_all [bitWeight]
  exact congrArg₂ (· * ·) h₁ h₀

/-- Summing independently weighted words by count gives the binomial mixture.
The identity holds for vector-valued observables, not only scalar moments. -/
theorem independent_count_mix {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [AddCommMonoid E] [Module ℝ E]
    (p : ℝ) (f : ℕ → E) :
    (∑ w : ι → Bool, independentWeight p w • f (occupied w).card) =
      ∑ k ∈ Finset.range (Fintype.card ι + 1), binMass (Fintype.card ι) p k • f k := by
  classical
  let N := Fintype.card ι
  let g (S : Finset ι) := (p ^ S.card * (1 - p) ^ (N - S.card)) • f S.card
  calc
    _ = ∑ w : ι → Bool, g (boolFinsetEquiv w) := by
      apply Finset.sum_congr rfl
      intro w _
      exact congrArg (fun a : ℝ ↦ a • f (occupied w).card)
        (independentWeight_eq_occupied p w)
    _ = ∑ S : Finset ι, g S := (boolFinsetEquiv : (ι → Bool) ≃ Finset ι).sum_comp g
    _ = ∑ k ∈ Finset.range (N + 1), ∑ S ∈
        (Finset.univ : Finset (Finset ι)).filter (fun S ↦ S.card = k), g S := by
      symm
      apply Finset.sum_fiberwise_of_maps_to
      intro S _
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ S))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      have hfilter : (Finset.univ : Finset (Finset ι)).filter (fun S ↦ S.card = k) =
          (Finset.univ : Finset ι).powersetCard k := by
        ext S
        simp
      rw [hfilter]
      calc
        _ = ∑ S ∈ (Finset.univ : Finset ι).powersetCard k,
            (p ^ k * (1 - p) ^ (N - k)) • f k := by
          apply Finset.sum_congr rfl
          intro S hS
          dsimp [g]
          rw [(Finset.mem_powersetCard.mp hS).2]
        _ = _ := by
          rw [Finset.sum_const, Finset.card_powersetCard,
            Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
            smul_smul, binMass]
          congr 1
          dsimp [N]
          ring

/-- The product of the exact Bernoulli weights on the retained and free subsets
reconstructs the full word weight. -/
theorem independentWeight_split {ι : Type*} [Fintype ι] (p : ℝ)
    (s : ι → Prop) [DecidablePred s] (w : ι → Bool) :
    independentWeight p w =
      independentWeight p (fun j : {i // s i} ↦ w j) *
        independentWeight p (fun j : {i // ¬s i} ↦ w j) := by
  exact (Fintype.prod_subtype_mul_prod_subtype s (fun i ↦ bitWeight p (w i))).symm

end C153.FastSmoothing
