/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Law.Quadratic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Independent samples of a finite set of sites

All expectations below are finite sums. The masks containing a fixed block
of queries have total probability equal to the prescribed power of θ.
-/

@[expose] public section
open Finset
noncomputable section
namespace Chowla.Sample

variable {θ : ℝ} {S T R : Finset ℤ}

/-- Probability of a particular mask when each element is selected independently with
probability `θ`. -/
def weight (θ : ℝ) (S M : Finset ℤ) : ℝ :=
  θ ^ M.card * (1 - θ) ^ (S \ M).card

/-- Expectation over all independent masks on `S`. -/
def avg (θ : ℝ) (S : Finset ℤ) (f : Finset ℤ → ℝ) : ℝ :=
  ∑ M ∈ S.powerset, weight θ S M * f M

/-- Indicator that the mask contains every element of `T`. -/
def hit (T M : Finset ℤ) : ℝ := if T ⊆ M then 1 else 0

theorem weight_pos (hθ : 0 < θ) (hθ' : θ < 1) (S M : Finset ℤ) :
    0 < weight θ S M :=
  mul_pos (pow_pos hθ _) (pow_pos (sub_pos.mpr hθ') _)

theorem weight_sum (θ : ℝ) (S : Finset ℤ) : ∑ M ∈ S.powerset, weight θ S M = 1 := by
  simpa only [weight, prod_const, add_sub_cancel, add_sub_cancel_left, add_sub_cancel_right,
    add_sub_assoc', ← add_sub_assoc, add_sub_cancel_left, add_sub_cancel_right, one_pow]
    using (prod_add (fun _ : ℤ => θ) (fun _ => 1 - θ) S).symm

theorem avg_hit (θ : ℝ) (h : T ⊆ S) : avg θ S (hit T) = θ ^ T.card := by
  calc
    _ = ∑ M ∈ S.powerset with T ⊆ M, weight θ S M := by
      simp only [avg, hit, mul_ite, mul_one, mul_zero, sum_filter]
    _ = ∑ M ∈ (S \ T).powerset, θ ^ T.card * weight θ (S \ T) M := by
      refine sum_nbij' (· \ T) (· ∪ T) ?_ ?_ ?_ ?_ ?_
      · intro M hM
        exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp hM).1)
          Subset.rfl)
      · intro M hM
        exact mem_filter.mpr ⟨mem_powerset.mpr
          (union_subset ((mem_powerset.mp hM).trans sdiff_subset) h), subset_union_right⟩
      · intro M hM
        exact sdiff_union_of_subset (mem_filter.mp hM).2
      · intro M hM
        exact union_sdiff_cancel_right (disjoint_sdiff.symm.mono_left (mem_powerset.mp hM))
      · intro M hM
        have hTM := (mem_filter.mp hM).2
        have eq : (S \ T) \ (M \ T) = S \ M := by
          ext x
          simp only [mem_sdiff]
          constructor
          · rintro ⟨⟨hx, ht⟩, hm⟩
            exact ⟨hx, fun h' => hm ⟨h', ht⟩⟩
          · rintro ⟨hx, hm⟩
            exact ⟨⟨hx, fun ht => hm (hTM ht)⟩, fun h' => hm h'.1⟩
        have c : M.card = T.card + (M \ T).card := by
          rw [card_sdiff_of_subset hTM, Nat.add_sub_of_le (card_le_card hTM)]
        unfold weight
        rw [eq, c, pow_add, mul_assoc]
    _ = _ := by rw [← mul_sum, weight_sum, mul_one]

theorem avg_sum {ι : Type*} (θ : ℝ) (S : Finset ℤ) (s : Finset ι)
    (f : ι → Finset ℤ → ℝ) :
    avg θ S (fun M => ∑ i ∈ s, f i M) = ∑ i ∈ s, avg θ S (f i) := by
  simp only [avg, mul_sum]
  exact sum_comm

theorem avg_mul (θ : ℝ) (S : Finset ℤ) (a : ℝ) (f : Finset ℤ → ℝ) :
    avg θ S (fun M => a * f M) = a * avg θ S f := by
  simp only [avg, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_div (θ : ℝ) (S : Finset ℤ) (f : Finset ℤ → ℝ) (a : ℝ) :
    avg θ S (fun M => f M / a) = avg θ S f / a := by
  simp only [avg, ← mul_div_assoc, sum_div]

theorem avg_card (θ : ℝ) (S : Finset ℤ) :
    avg θ S (fun M => M.card) = S.card * θ := by
  calc
    _ = avg θ S (fun M => ∑ i ∈ S, hit {i} M) := by
      apply sum_congr rfl
      intro M hM
      have h : S.filter (· ∈ M) = M := by
        ext i
        simp only [mem_filter, and_iff_right_iff_imp]
        exact fun hi => mem_powerset.mp hM hi
      simp only [hit, singleton_subset_iff, ← sum_filter, h, sum_const, nsmul_eq_mul, mul_one]
    _ = _ := by
      rw [avg_sum _ _ _ (fun i => hit {i})]
      calc
        _ = ∑ _i ∈ S, θ := by
          apply sum_congr rfl
          intro i hi
          rw [avg_hit θ (singleton_subset_iff.mpr hi), card_singleton, pow_one]
        _ = _ := by simp

/-- Horvitz–Thompson multiplier for a complete query set of size k. -/
def probe (θ : ℝ) (k : ℕ) (T M : Finset ℤ) : ℝ := hit T M / θ ^ k

variable {k : ℕ}

theorem avg_probe (hθ : 0 < θ) (h : T ⊆ S) (ht : T.card = k) :
    avg θ S (probe θ k T) = 1 := by
  unfold probe
  rw [avg_div, avg_hit _ h, ht, div_self (pow_pos hθ _).ne']

theorem avg_cov (hθ : 0 < θ) (h : T ⊆ S) (ht : T.card = k)
    (h' : R ⊆ S) (hr : R.card = k) :
    avg θ S (fun M => (probe θ k T M - 1) * (probe θ k R M - 1)) =
      θ ^ (T ∪ R).card / (θ ^ k * θ ^ k) - 1 := by
  have he : (fun M => probe θ k T M * probe θ k R M) =
      (fun M => hit (T ∪ R) M / (θ ^ k * θ ^ k)) := by
    funext M
    rw [probe, probe, div_mul_div_comm]
    congr 1
    simp only [hit, union_subset_iff]
    split <;> split <;> simp_all
  have main : avg θ S (fun M => probe θ k T M * probe θ k R M) =
      θ ^ (T ∪ R).card / (θ ^ k * θ ^ k) := by
    rw [he, avg_div, avg_hit _ (union_subset h h')]
  have eq : avg θ S (fun M => (probe θ k T M - 1) * (probe θ k R M - 1)) =
      avg θ S (fun M => probe θ k T M * probe θ k R M) -
      avg θ S (probe θ k T) - avg θ S (probe θ k R) +
      ∑ M ∈ S.powerset, weight θ S M := by
    unfold avg
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [eq, main, avg_probe hθ h ht, avg_probe hθ h' hr, weight_sum]
  ring

theorem abs_cov_le (hθ : 0 < θ) (hθ' : θ ≤ 1) (h : T ⊆ S) (ht : T.card = k)
    (h' : R ⊆ S) (hr : R.card = k) :
    |avg θ S (fun M => (probe θ k T M - 1) * (probe θ k R M - 1))| ≤
      if Disjoint T R then 0 else 1 / θ ^ k := by
  rw [avg_cov hθ h ht h' hr]
  have hk := pow_pos hθ k
  split
  next hd =>
    rw [card_union_of_disjoint hd, ht, hr, pow_add, div_self (mul_pos hk hk).ne',
      sub_self, abs_zero]
  next =>
    have hu := pow_le_pow_of_le_one hθ.le hθ'
      (show k ≤ (T ∪ R).card from ht ▸ card_le_card subset_union_left)
    have hl := pow_le_pow_of_le_one hθ.le hθ'
      (show (T ∪ R).card ≤ k + k by simpa only [ht, hr] using card_union_le T R)
    rw [pow_add] at hl
    rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ (mul_pos hk hk)).mpr (by simpa using hl)))]
    apply (sub_le_self _ zero_le_one).trans
    rw [div_le_div_iff₀ (mul_pos hk hk) hk, one_mul]
    exact mul_le_mul_of_nonneg_right hu hk.le

/-- Simultaneous choice with small cardinality and small error. -/
theorem exists_mask (hθ : 0 < θ) (hθ' : θ < 1)
    (f : Finset ℤ → ℝ) (hf : ∀ M ⊆ S, 0 ≤ f M)
    {E C : ℝ} (hE : 0 < E) (hC : 0 < C)
    (he : avg θ S f ≤ E) (hc : S.card * θ ≤ C) :
    ∃ M ⊆ S, f M ≤ 2 * E ∧ (M.card : ℝ) ≤ 2 * C := by
  have hs : ∑ M ∈ S.powerset, weight θ S M * (f M / E + M.card / C) ≤
      ∑ M ∈ S.powerset, weight θ S M * 2 := by
    have ee := avg_div θ S f E
    have ec := avg_div θ S (fun M => M.card) C
    rw [avg_card] at ec
    simp only [mul_add, sum_add_distrib, ← sum_mul, weight_sum, one_mul]
    change avg θ S (fun M => f M / E) + avg θ S (fun M => M.card / C) ≤ 2
    rw [ee, ec]
    linarith only [(div_le_one hE).mpr he, (div_le_one hC).mpr hc]
  obtain ⟨M, hM, hm⟩ := exists_le_of_sum_le (powerset_nonempty S) hs
  have h := le_of_mul_le_mul_left hm (weight_pos hθ hθ' _ _)
  refine ⟨M, mem_powerset.mp hM, (div_le_iff₀ hE).mp ?_, (div_le_iff₀ hC).mp ?_⟩
  · exact (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hC.le)).trans h
  · exact (le_add_of_nonneg_left (div_nonneg (hf M (mem_powerset.mp hM)) hE.le)).trans h

end Chowla.Sample
