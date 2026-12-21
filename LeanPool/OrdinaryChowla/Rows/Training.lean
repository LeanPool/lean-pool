/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Rows.Error
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Least squares on a row with many reference words -/

@[expose] public section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows

variable {N : ℕ} {ι β : Type*} [Fintype β]

/-- A fixed tie rule. -/
def best [Fintype ι] [Nonempty ι] (f : ι → ℝ) : ι :=
  Classical.choose (exists_min_image univ f univ_nonempty)

theorem best_le [Fintype ι] [Nonempty ι] (f : ι → ℝ) (a : ι) :
    f (best f) ≤ f a :=
  (Classical.choose_spec (exists_min_image univ f univ_nonempty)).2 _ (mem_univ a)

/-- Mean weighted distance to the family of training words. -/
def objective (Ω : β → ℕ → ℝ) (n : ℕ) (Q : β → Fin N → ℝ) (a : Fin N → ℝ) : ℝ :=
  𝔼 j, distance (Ω j) n a (Q j)

theorem distance_avg (Ω : β → ℕ → ℝ) (n : ℕ) (a b : Fin N → ℝ) :
    distance (fun n => 𝔼 j, Ω j n) n a b = 𝔼 j, distance (Ω j) n a b := by
  unfold distance
  simp_rw [expect_mul]
  exact expect_comm _ _ _

theorem train_point {Ω : β → ℕ → ℝ} (hp : ∀ j n, 0 ≤ Ω j n)
    {n : ℕ} {Q : β → Fin N → ℝ} {a b : Fin N → ℝ}
    (h : objective Ω n Q a ≤ objective Ω n Q b) (Y : Fin N → ℝ) :
    distance (fun x => 𝔼 j, Ω j x) n a b ≤
      8 * distance (fun x => 𝔼 j, Ω j x) n b Y + 8 * objective Ω n Q Y := by
  have h₁ : distance (fun x => 𝔼 j, Ω j x) n a b ≤
      2 * objective Ω n Q a + 2 * objective Ω n Q b := by
    rw [distance_avg]
    unfold objective
    rw [mul_expect, mul_expect, ← expect_add_distrib]
    refine expect_le_expect fun j _ => ?_
    rw [distance_comm _ _ b (Q j)]
    exact distance_triangle (hp j) n a b (Q j)
  have h₂ : objective Ω n Q b ≤ 2 * distance (fun x => 𝔼 j, Ω j x) n b Y +
      2 * objective Ω n Q Y := by
    rw [distance_avg]
    unfold objective
    rw [mul_expect, mul_expect, ← expect_add_distrib]
    exact expect_le_expect fun j _ => distance_triangle (hp j) n b (Q j) Y
  linarith only [h₁, h₂, h]

variable {W : ℕ → ℝ} {Ω : β → ℕ → ℝ} {Q : β → Block N}
variable {a b Y : Block N}

theorem err_avg (u : Cut) (k : ℕ) (hb : ∀ j, Bdd fun _ n => Ω j n)
    (ha : One a) (hc : One b) :
    err u k (fun n => 𝔼 j, Ω j n) a b = 𝔼 j, err u k (Ω j) a b := by
  unfold err
  simp_rw [distance_avg]
  exact I_expect u k univ
    (fun j X n => distance (Ω j) n (a X n) (b X n))
    (fun j _ => bdd_distance (hb j) ha hc)

theorem train (u : Cut) (k : ℕ) (hb : ∀ j, Bdd fun _ n => Ω j n)
    (hp : ∀ j n, 0 ≤ Ω j n) (he : ∀ n, (𝔼 j, Ω j n) = W n)
    (ha : One a) (hc : One b) (hq : ∀ j, One (Q j)) (hy : One Y)
    (h : ∀ X n, objective Ω n (fun j => Q j X n) (a X n) ≤
      objective Ω n (fun j => Q j X n) (b X n)) :
    err u k W a b ≤ 8 * err u k W b Y + 8 * (𝔼 j, err u k (Ω j) Y (Q j)) := by
  rw [← funext he]
  have hw := bdd_expect univ (fun j _ n => Ω j n) (fun j _ => hb j)
  let O (j : β) : Obs := fun X n => distance (Ω j) n (Y X n) (Q j X n)
  have ho (j) (_ : j ∈ univ) : Bdd (O j) := bdd_distance (hb j) hy (hq j)
  have hm := bdd_expect univ O ho
  have ht := bdd_distance hw hc hy
  refine le_trans (I_mono u k (bdd_distance hw ha hc)
    (((bdd_const 8).mul ht).add ((bdd_const 8).mul hm)) ?_) ?_
  · exact fun X n => train_point hp (h X n) (Y X n)
  rw [I_add u k ((bdd_const 8).mul ht) ((bdd_const 8).mul hm),
    I_const_mul u k 8 ht, I_const_mul u k 8 hm, I_expect u k univ O ho]
  exact le_rfl

end Chowla.Rows
