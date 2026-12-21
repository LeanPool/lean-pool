/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Entropy.Fixed

/-! # Averaging over the bins in a set of slots

The two estimates apply to any number of slots. In particular they
hold for each of the prefix, the suffix and one individual stage.
-/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators
namespace Chowla.Entropy.StageBins
open Haar

variable {ι : Type*} [Fintype ι] (s : ι → Slot)

/-- One bin label for each slot. -/
abbrev Label := ∀ i, (s i).Label
/-- Bin selected in each slot. -/
def chosen (a : Label s) (i : ι) := (s i).bin (a i)
/-- Product law for the choice of one bin in every slot. -/
def prior (a : Label s) : ℝ := ∏ i, (s i).prior (a i)
/-- Common modulus of the slots in a stage. -/
def q : ℕ := ∏ i, (s i).q
/-- All primes used by the stage. -/
def S : Finset ℕ := univ.biUnion (fun i => (s i).S)
/-- Distinct slots use disjoint prime sets. -/
def Separate : Prop := Pairwise (fun i j => Disjoint (s i).S (s j).S)
/-- Sum of the reciprocal slot masses with the bin cap factor. -/
def budget : ℝ := ∑ i, 8 / (s i).V

theorem q_pos : 0 < q s := prod_pos fun i _ => (s i).q_pos

theorem prior_nonneg (a : Label s) : 0 ≤ prior s a :=
  prod_nonneg fun i _ => (s i).prior_nonneg _

theorem prior_sum [DecidableEq ι] : ∑ a, prior s a = 1 := by
  unfold prior
  rw [← Fintype.prod_sum]
  exact prod_eq_one fun i _ => (s i).prior_sum

theorem subset (a : Label s) : Fixed.S (chosen s a) ⊆ S s :=
  biUnion_mono fun i _ => (s i).bin_subset _

theorem chosen_q_dvd (a : Label s) : Fixed.q (chosen s a) ∣ q s :=
  prod_dvd_prod_of_dvd _ _ fun i _ => (s i).dvd_q _

theorem dvd_q (i : ι) : (s i).q ∣ q s :=
  dvd_prod_of_mem (fun j => (s j).q) (mem_univ i)

theorem prime {p : ℕ} (hp : p ∈ S s) : p.Prime := by
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  obtain ⟨a, _, ha⟩ := mem_biUnion.mp hi
  exact ((s i).bin a).hp p ha

theorem prime_dvd_q {p : ℕ} (hp : p ∈ S s) : p ∣ q s := by
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  obtain ⟨a, _, ha⟩ := mem_biUnion.mp hi
  exact ((Erase.dvd_modulus ha).trans ((s i).dvd_q a)).trans (dvd_q s i)

variable {s} (hs : Separate s)
include hs

omit [Fintype ι] in
theorem Separate.fixed (a : Label s) : Fixed.Separate (chosen s a) :=
  fun i j h => (hs h).mono ((s i).bin_subset (a i)) ((s j).bin_subset (a j))

omit [Fintype ι] in
theorem Separate.coprime : Pairwise (fun i j => (s i).q.Coprime (s j).q) :=
  fun _ _ h => Slot.coprime_of_disjoint (hs h)

theorem Separate.q_dvd {M : ℕ} (hd : ∀ p ∈ S s, p ∣ M) : q s ∣ M := by
  refine prod_dvd M hs.coprime (fun i => ?_) univ
  refine prod_dvd M (s i).coprime (fun j => ?_) univ
  rw [((s i).bin j).q_eq]
  exact prod_dvd M ((s i).bin j).coprime (fun t =>
    hd _ (mem_biUnion.mpr ⟨i, mem_univ i, (s i).bin_subset j t.property⟩)) univ

variable [DecidableEq ι]

omit hs in
theorem A_eq (s : ι → Slot) (n : ℕ) :
    (∑ a, prior s a * Fixed.A (chosen s a) n) = ∏ i, (s i).extraMean n := by
  simp only [Fixed.A_eq, prior, chosen, ← prod_mul_distrib, Slot.extraMean, mixture,
    Fintype.prod_sum]

theorem Separate.V_eq (n : ℕ) :
    (∑ a, prior s a * Fixed.V (chosen s a) n) = ∏ i, (s i).markMean n := by
  have he (a : Label s) := (hs.fixed a).V_eq n
  simp only [he, prior, chosen, ← prod_mul_distrib, Slot.markMean, mixture, Fintype.prod_sum]

variable {M : ℕ} [NeZero M] (hd : q s ∣ M)
include hd

theorem Separate.A_density :
    Density M (q s) (fun n => ∑ a, prior s a * Fixed.A (chosen s a) n) := by
  simp only [A_eq]
  exact density_prod hs.coprime (fun i => (s i).extraMean_density ((dvd_q s i).trans hd))

theorem Separate.V_density :
    Density M (q s) (fun n => ∑ a, prior s a * Fixed.V (chosen s a) n) := by
  simp only [hs.V_eq]
  exact density_prod hs.coprime (fun i => (s i).markMean_density ((dvd_q s i).trans hd))

/-- Squared L² bound for the mixture of extra marks. -/
theorem Separate.variance_A :
    Haar.mean M (fun n => ((∑ a, prior s a * Fixed.A (chosen s a) n) - 1) ^ 2) ≤
      Real.exp (budget s) - 1 := by
  simp only [A_eq]
  exact variance_prod_le hs.coprime
    (fun i => (s i).extraMean_density ((dvd_q s i).trans hd))
    (fun i => (s i).second_extraMean ((dvd_q s i).trans hd))

/-- Squared L² bound for the mixture of divisibility marks. -/
theorem Separate.variance_V :
    Haar.mean M (fun n => ((∑ a, prior s a * Fixed.V (chosen s a) n) - 1) ^ 2) ≤
      Real.exp (budget s) - 1 := by
  simp only [hs.V_eq]
  exact variance_prod_le hs.coprime
    (fun i => (s i).markMean_density ((dvd_q s i).trans hd))
    (fun i => (s i).second_markMean ((dvd_q s i).trans hd))

end Chowla.Entropy.StageBins
