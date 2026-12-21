/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Sample.Suffix
public import LeanPool.OrdinaryChowla.Entropy.BandMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Removing the last slot from the actual prior -/

@[expose] public section
open Filter Real Finset
noncomputable section
namespace Chowla.Sample.Schedule
open Chowla.Entropy Chowla.Law
open Chowla.Entropy.StageBins (Label chosen)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → Slot) (i : ι)

/-- Keep all earlier bins as the first component and expose one final bin. -/
def lastSplit : Label s ≃ Label (fun j : {j // j ≠ i} => s j) × (s i).Label :=
  (Equiv.piSplitAt i (fun j => (s j).Label)).trans (Equiv.prodComm ..)

private theorem extract (f : ι → ℝ) :
    (∏ x, f x) = (∏ x : {j // j ≠ i}, f x) * f i := by
  rw [← Finset.prod_subtype (p := fun j => j ≠ i) (univ.erase i) (by simp)]
  exact (prod_erase_mul _ _ (mem_univ i)).symm

theorem lastSplit_prior (x : Label s) : StageBins.prior s x =
    StageBins.prior (fun j : {j // j ≠ i} => s j) (lastSplit s i x).1 *
      (s i).prior (lastSplit s i x).2 :=
  extract i fun j => (s j).prior (x j)

theorem lastSplit_X (x : Label s) : Fixed.X (chosen s x) =
    Fixed.X (chosen (fun j : {j // j ≠ i} => s j) (lastSplit s i x).1) *
    ((s i).bin (lastSplit s i x).2).x :=
  extract i fun j => ((s j).bin (x j)).x

theorem lastSplit_variance {M : ℕ} [NeZero M] (P : Label s → ℕ)
    (hx : ∀ (b : Label (fun j : {j // j ≠ i} => s j)) (c : (s i).Label),
      (200 : ℝ) ^ 4 * 2 ≤ ((s i).bin c).x ∧
      Fixed.X (chosen (fun j : {j // j ≠ i} => s j) b) ≤ ((s i).bin c).x)
    (hP : ∀ b, (P b : ℝ) ≤ Fixed.X (chosen s b) ∧ Fixed.X (chosen s b) < 2 * (P b : ℝ))
    (hd : ∀ b, ∀ p ∈ primes (P b), p ∣ M)
    (hne : ∀ b, (primes (P b)).Nonempty) :
    Haar.mean M (fun z => ((∑ b, StageBins.prior s b * markMean (P b) 0 z) - 1) ^ 2) ≤
      512 / (s i).V := by
  let r := fun j : {j // j ≠ i} => s j
  let e := lastSplit s i
  let f := fun b : Label r => Fixed.X (chosen r b)
  have hf (b : Label r) : 1 ≤ f b := one_le_prod₀ fun j _ => (chosen r b j).hx
  have ht (b : Label r) (c : (s i).Label) :
      (P (e.symm (b, c)) : ℝ) ≤ f b * ((s i).bin c).x ∧
      f b * ((s i).bin c).x < 2 * (P (e.symm (b, c)) : ℝ) := by
    have h := hP (e.symm (b, c))
    rw [lastSplit_X s i] at h
    simp only [e, Equiv.apply_symm_apply] at h
    exact h
  have hw (z : ℕ) : (∑ b, StageBins.prior s b * markMean (P b) 0 z) =
      ∑ b : Label r × (s i).Label, (StageBins.prior r b.1 * (s i).prior b.2) *
        markMean (P (e.symm b)) 0 z := by
    refine Fintype.sum_equiv e _ _ fun b => ?_
    rw [Equiv.symm_apply_apply, lastSplit_prior s i]
  simp only [hw]
  exact Haar.variance_last (s i) (fun x => P (e.symm x)) f hf hx ht
    (fun x => hd _) (fun x => hne _) (StageBins.prior_nonneg r) (StageBins.prior_sum r)

namespace Large
variable {Q : ℕ} (a : Large Q)
include a

theorem suffix_variance (g : Bins.Supply Q) {M : ℕ} [NeZero M]
    (hd : ∀ b, ∀ p ∈ primes (g.factor (h Q) (m Q - h Q) b), p ∣ M)
    (hne : ∀ b, (primes (g.factor (h Q) (m Q - h Q) b)).Nonempty) :
    Haar.mean M (fun z => ((∑ b, StageBins.prior (g.segment (h Q) (m Q - h Q)) b *
      markMean (g.factor (h Q) (m Q - h Q) b) 0 z) - 1) ^ 2) ≤ 1 / u Q := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image univ (offset Q)
    (show (univ : Finset (Tail Q)).Nonempty from Finset.card_pos.mp
      (by rw [card_univ]; exact lt_of_lt_of_le (by decide) a.card_tail))
  let t := fun j : {j // j ≠ i} => offset Q j
  have ht : Function.Injective t := (offset_injective Q).comp Subtype.val_injective
  have hlt (j : {j // j ≠ i}) : t j < offset Q i :=
    lt_of_le_of_ne (hi j (mem_univ _)) ((offset_injective Q).ne j.property)
  apply le_trans (lastSplit_variance (g.segment (h Q) (m Q - h Q)) i _
    (g.last_dominates t ht hlt) (fun b => ⟨(a.suffix_band g b).lo, (a.suffix_band g b).hi⟩)
    hd hne)
  have hu := a.uq
  have hn := a.nq
  have h₁ : 512 * u Q ≤ (n Q : ℝ) ^ 6 := by
    have h₂ : 512 ≤ u Q ^ 5 := by linarith only [pow_le_pow_left₀ (by norm_num) a.hu 5]
    apply le_trans _ (pow_le_pow_left₀ hu.le a.nlo 6)
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right h₂ hu.le
  rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) (suffix_volume g i)) hu, one_mul]
  exact h₁.trans (suffix_volume g i)

end Large
end Chowla.Sample.Schedule
