/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.LowerSeries

/-! Summing the event costs over a family of modes with bounded multiplicities. -/

@[expose] public section

noncomputable section
namespace Twist.Lower

variable {ι K : Type*}

/-- Combinatorial inputs for the weighted union bound. -/
structure ModeData (s : Finset ι) (A : Finset K) (J : K → Finset ι)
    (w : K → ι → ℝ) (low : K → Prop) [DecidablePred low] : Prop where
  subset : ∀ k ∈ A, J k ⊆ s
  nonempty : ∀ k ∈ A, (J k).Nonempty
  nonneg : ∀ k ∈ A, ∀ i ∈ s, 0 ≤ w k i
  big : ∀ k ∈ A, ∀ i ∈ J k, 1 / 4 ≤ w k i
  extra : ∀ k ∈ A, ¬ low k → ∃ i ∈ s, i ∉ J k ∧ 1 / (8 * 25 ^ (J k).card) ≤ w k i
  low_count : ∀ j : ℕ, 0 < j → (A.filter (fun k => low k ∧ (J k).card = j)).card ≤
    4 * 25 ^ j
  high_count : ∀ j : ℕ, 0 < j → (A.filter (fun k => ¬low k ∧ (J k).card = j)).card ≤
    2 * 4 ^ j * s.card.choose j

private theorem weighted_sum_bound (A : Finset K) (J : K → Finset ι)
    (L : K → Prop) [DecidablePred L] (B : K → ℝ) (count : ℕ → ℕ) (cost : ℕ → ℝ)
    {S : ℝ} (hS : 0 ≤ S) (hcost : ∀ j, 0 ≤ cost j) {d : ℕ}
    (hj : ∀ k ∈ A, 1 ≤ (J k).card ∧ (J k).card ≤ d)
    (hcount : ∀ j, 0 < j → (A.filter (fun k => L k ∧ (J k).card = j)).card ≤ count j)
    (hB : ∀ k ∈ A, L k → B k ≤ cost (J k).card * S) :
    (∑ k ∈ A.filter L, B k) ≤
      (∑ j ∈ Finset.range d, (count (j + 1) : ℝ) * cost (j + 1)) * S := by
  calc
    _ = ∑ k ∈ A.filter L, ∑ j ∈ Finset.range d, if (J k).card = j + 1 then B k else 0 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨h1, h2⟩ := hj k (Finset.mem_filter.mp hk).1
      rw [Finset.sum_eq_single ((J k).card - 1)]
      · rw [ite_eq_left (by omega)]
      · intro j _ h
        exact ite_eq_right (by omega)
      · intro h
        exact (h (Finset.mem_range.mpr (by omega))).elim
    _ ≤ _ := by
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← Finset.sum_filter, Finset.filter_filter]
      refine le_trans (Finset.sum_le_sum (g := fun _ => cost (j + 1) * S) (fun k hk => ?_)) ?_
      · obtain ⟨hk, hL, hJ⟩ := Finset.mem_filter.mp hk
        exact hJ ▸ hB k hk hL
      · rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (hcount _ (Nat.succ_pos _))) (hcost _)) hS

variable {n : ℕ} [NeZero n] {P : Type*} [AddCommGroup P] [Fintype P]
variable (φ : ι → P →+ ZMod n) {s : Finset ι} {A : Finset K} {J : K → Finset ι}
variable {w : K → ι → ℝ} {low : K → Prop} [DecidablePred low] {t R X : ℝ}

/-- The sum of the failure masses is at most a quarter of the whole mass. -/
theorem badMass_sum (data : ModeData s A J w low)
    (ht : 1 / 4 ≤ t) (ht' : t < 1 / 2) (hR : 0 ≤ R)
    (hX : 400 * R ≤ X) (hD : 1600 * R * s.card ≤ X ^ 2)
    (hsmall : 1664 * R * Real.exp (2 * X) ≤ 1 / 4) :
    (∑ k ∈ A, badMass φ t s (w k) R) ≤ (∑ p, weight φ t s p) / 4 := by
  have hx : 0 ≤ X := by linarith
  have hj (k : K) (hk : k ∈ A) : 1 ≤ (J k).card ∧ (J k).card ≤ s.card :=
    ⟨Finset.card_pos.mpr (data.nonempty k hk), Finset.card_le_card (data.subset k hk)⟩
  have hS := (mass_pos φ (by linarith : 0 < t) ht' s).le
  let B (k : K) := badMass φ t s (w k) R
  have hl := weighted_sum_bound A J low B _ (lowCost R) hS
    (by intro j; unfold lowCost; positivity) hj data.low_count
    (fun k hk _ => badMass_low φ ht ht' hR (data.subset k hk) (data.nonempty k hk)
      (data.nonneg k hk) (data.big k hk))
  have hh := weighted_sum_bound A J (fun k => ¬low k) B _ (highCost R) hS
    (by intro j; unfold highCost; positivity) hj data.high_count
    (fun k hk h => badMass_high φ ht ht' hR (data.subset k hk) (data.nonempty k hk)
      (data.nonneg k hk) (data.big k hk) (data.extra k hk h))
  change (∑ k ∈ A, B k) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not A low]
  refine (add_le_add hl hh).trans ?_
  rw [← add_mul, div_eq_mul_one_div, mul_comm _ (1 / 4)]
  apply mul_le_mul_of_nonneg_right _ hS
  refine (add_le_add (low_series hR hX s.card) (high_series hR hx hD)).trans ?_
  refine le_trans ?_ hsmall
  rw [show (1664 : ℝ) = 1600 + 64 by norm_num, add_mul, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
    (by positivity)) le_rfl

end Twist.Lower
