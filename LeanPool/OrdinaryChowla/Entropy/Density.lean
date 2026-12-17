/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Entropy.Haar
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Weighted mixtures and products of independent residue densities -/

@[expose] public section
noncomputable section
open Finset Chowla.Erase
open scoped BigOperators
namespace Chowla.Entropy.Haar

variable {M : ℕ} [NeZero M] {ι : Type*} [Fintype ι]

/-- A nonnegative function of a residue class with integral one. -/
structure Density (M q : ℕ) [NeZero M] (f : ℕ → ℝ) : Prop where
  divides : q ∣ M
  depends : Depends q f
  nonneg : ∀ z, 0 ≤ f z
  integral : mean M f = 1

/-- Second moment on the complete period M. -/
def second (M : ℕ) [NeZero M] (f : ℕ → ℝ) : ℝ :=
  mean M (fun z => (f z) ^ 2)

theorem second_nonneg (M : ℕ) [NeZero M] (f : ℕ → ℝ) : 0 ≤ second M f :=
  mean_nonneg M (fun _ => sq_nonneg _)

theorem mark_density {p : ℕ} (hd : p ∣ M) : Density M p (mark p) :=
  ⟨hd, Depends.mark p, mark_nonneg p, mean_mark M hd⟩

theorem Density.second_le {q : ℕ} {f : ℕ → ℝ} (h : Density M q f)
    {R : ℝ} (hR : ∀ z, f z ≤ R) : second M f ≤ R := by
  have hs (z : ℕ) : (f z) ^ 2 ≤ f z * R := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (hR z) (h.nonneg z)
  exact (mean_mono M hs).trans_eq (by rw [mean_mul_const, h.integral, one_mul])

/-- An arbitrary convex combination of residue densities. -/
def mixture (w : ι → ℝ) (F : ι → ℕ → ℝ) (z : ℕ) : ℝ :=
  ∑ i, w i * F i z

theorem mean_mixture (M : ℕ) [NeZero M] (w : ι → ℝ) (F : ι → ℕ → ℝ) :
    mean M (mixture w F) = ∑ i, w i * mean M (F i) := by
  unfold mixture
  rw [mean_sum M _ (fun i z => w i * F i z)]
  simp only [mean_const_mul]

variable {q : ι → ℕ} {F : ι → ℕ → ℝ} {w : ι → ℝ}

theorem density_mixture {m : ℕ} (hd : m ∣ M) (hqm : ∀ i, q i ∣ m)
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) (hf : ∀ i, Density M (q i) (F i)) :
    Density M m (mixture w F) := by
  refine ⟨hd, ?_, fun z => sum_nonneg (fun i _ => mul_nonneg (hw i) ((hf i).nonneg z)), ?_⟩
  · intro x y he
    exact sum_congr rfl (fun i _ => congrArg (w i * ·) ((hf i).depends x y (he.of_dvd (hqm i))))
  · rw [mean_mixture]
    simp only [(hf _).integral, mul_one, hn]

private theorem mean_row (hc : Pairwise (fun i j => (q i).Coprime (q j)))
    (hn : ∑ i, w i = 1) (hf : ∀ i, Density M (q i) (F i)) (j : ι) :
    mean M (fun z => F j z * mixture w F z) = 1 + w j * (second M (F j) - 1) := by
  classical
  have hx (i : ι) (hi : i ≠ j) : mean M (fun z => F j z * F i z) = 1 := by
    rw [mean_mul M (hf j).divides (hf i).divides (hc (Ne.symm hi))
      (hf j).depends (hf i).depends, (hf j).integral, (hf i).integral, one_mul]
  have hprod : (fun z => F j z * mixture w F z) =
      mixture w (fun i z => F j z * F i z) := by
    funext z
    simp only [mixture, mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [hprod, mean_mixture, ← sum_erase_add _ _ (mem_univ j)]
  have he : ∑ i ∈ univ.erase j, w i * mean M (fun z => F j z * F i z) =
      ∑ i ∈ univ.erase j, w i := sum_congr rfl fun i hi => by rw [hx i (mem_erase.mp hi).1, mul_one]
  rw [he]
  rw [← sum_erase_add _ _ (mem_univ j)] at hn
  simp only [second, sq]
  linarith

/-- The excess second moment of the mixture only sees the diagonal.
This also allows the moduli to involve different sets of primes. -/
theorem second_mixture_le (hc : Pairwise (fun i j => (q i).Coprime (q j)))
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) (hf : ∀ i, Density M (q i) (F i))
    {δ : ℝ} (hδ : ∀ i, w i * (second M (F i) - 1) ≤ δ) :
    second M (mixture w F) ≤ 1 + δ := by
  have hprod : (fun z => (mixture w F z) ^ 2) =
      mixture w (fun i z => F i z * mixture w F z) := by
    funext z
    simp only [mixture, sq, ← mul_assoc, ← sum_mul]
  rw [second, hprod, mean_mixture]
  calc
    _ ≤ ∑ i, w i * (1 + δ) := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
      rw [mean_row hc hn hf i]
      exact add_le_add le_rfl (hδ i)
    _ = _ := by rw [← sum_mul, hn, one_mul]

theorem density_prod (hc : Pairwise (fun i j => (q i).Coprime (q j)))
    (hf : ∀ i, Density M (q i) (F i)) :
    Density M (∏ i, q i) (fun z => ∏ i, F i z) := by
  refine ⟨prod_dvd M hc (fun i => (hf i).divides) _,
    Depends.prod _ (fun i _ => (hf i).depends),
    (fun z => prod_nonneg fun i _ => (hf i).nonneg z), ?_⟩
  rw [mean_prod M hc (fun i => (hf i).divides) (fun i => (hf i).depends)]
  exact prod_eq_one fun i _ => (hf i).integral

theorem second_prod (hc : Pairwise (fun i j => (q i).Coprime (q j)))
    (hf : ∀ i, Density M (q i) (F i)) :
    second M (fun z => ∏ i, F i z) = ∏ i, second M (F i) := by
  simp only [second, ← prod_pow]
  exact mean_prod M hc (fun i => (hf i).divides)
    (fun i => (hf i).depends.map (fun a => a ^ 2)) univ

theorem Density.variance {k : ℕ} {f : ℕ → ℝ} (h : Density M k f) :
    mean M (fun z => (f z - 1) ^ 2) = second M f - 1 := by
  simp only [sub_sq, one_pow, mul_one]
  rw [mean_add, mean_sub, mean_const, mean_const_mul, h.integral, second]
  ring

theorem variance_prod_le (hc : Pairwise (fun i j => (q i).Coprime (q j)))
    (hf : ∀ i, Density M (q i) (F i))
    {δ : ι → ℝ} (hδ : ∀ i, second M (F i) ≤ 1 + δ i) :
    mean M (fun z => ((∏ i, F i z) - 1) ^ 2) ≤ Real.exp (∑ i, δ i) - 1 := by
  rw [(density_prod hc hf).variance, second_prod hc hf, Real.exp_sum]
  refine sub_le_sub ?_ le_rfl
  exact prod_le_prod₀ (fun i _ => second_nonneg _ _)
    (fun i _ => (hδ i).trans (by rw [add_comm]; exact Real.add_one_le_exp _))

end Chowla.Entropy.Haar
