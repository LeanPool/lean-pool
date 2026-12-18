/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.MarkedGraph.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Expanding the cofactor square into unweighted overlap sums -/

@[expose] public section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace Chowla.MarkedGraph
open Chowla.Levels.Band

variable {ι : Type*} [Fintype ι] {P U : Finset ℕ} {Q : ℝ}
  {X h j M : ℕ} {z : ι → ℕ} {f : ι → ℕ → ℂ} {A : ℕ → ℂ}

theorem energy_nonneg (P U : Finset ℕ) (j M : ℕ) (A : ℕ → ℂ) :
    0 ≤ energy M (ν P j) U A :=
  sum_nonneg fun _ _ => mul_nonneg (nu_nonneg ..) (sq_nonneg _)

theorem comb_pair (U : Finset ℕ) (A : ℕ → ℂ) (t : ℕ) :
    ((‖comb U A t‖^2 : ℝ) : ℂ) = ∑ p ∈ U, ∑ q ∈ U, pair A A p q t := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', comb, map_sum, mul_sum]
  exact sum_congr rfl fun p _ => sum_mul _ _ _

theorem energy_expand (hA : A 0 = 0) :
    (energy M (ν P j) U A : ℂ) =
      ∑ p ∈ U, ∑ q ∈ U, ((∑ t ∈ range M, fluctuation P j A A p q t) +
        overlap M A A p q) := by
  have he (m : ℕ) : ((ν P j m * ‖comb U A m‖^2 : ℝ) : ℂ) =
      ∑ p ∈ U, ∑ q ∈ U, (fluctuation P j A A p q m + pair A A p q m) := by
    rw [Complex.ofReal_mul, comb_pair, mul_sum]
    refine sum_congr rfl fun _ _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by
      rw [fluctuation, Complex.ofReal_sub, Complex.ofReal_one]
      ring
  rw [energy, Complex.ofReal_sum]
  calc
    _ = ∑ m ∈ range M, ((ν P j m * ‖comb U A m‖^2 : ℝ) : ℂ) := by
      apply sum_subset (fun n hn => mem_range.mpr (mem_Ico.mp hn).2)
      intro n hn hn'
      have h : n = 0 := by
        by_contra hh
        exact hn' (mem_Ico.mpr ⟨Nat.pos_of_ne_zero hh, mem_range.mp hn⟩)
      simp [h, comb, hA]
    _ = _ := by
      simp only [he, overlap, ← sum_add_distrib]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm

theorem overlap_bundle (M p q : ℕ) (f : ι → ℕ → ℂ) (c : ι → ℂ)
    (hc : ∀ i, ‖c i‖ ≤ 1) :
    ‖overlap M (bundle c f) (bundle c f) p q‖ ≤
      ∑ i, ∑ l, ‖overlap M (f i) (f l) p q‖ := by
  have he : overlap M (bundle c f) (bundle c f) p q =
      ∑ i, ∑ l, c i * conj (c l) * overlap M (f i) (f l) p q := by
    simp only [overlap, pair, bundle, map_sum, sum_mul, mul_sum, map_mul]
    conv_rhs => rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun t _ => by ring
  rw [he]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro l _
  rw [norm_mul, norm_mul, RCLike.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) (hc _)).trans (hc _))

/-- Total absolute overlap over all prime pairs and block pairs. -/
def overlapSum (M : ℕ) (U : Finset ℕ) (f : ι → ℕ → ℂ) : ℝ :=
  ∑ p ∈ U, ∑ q ∈ U, ∑ i, ∑ l, ‖overlap M (f i) (f l) p q‖

theorem Blocks.erase [Nonempty ι] (a : Scale X h Q) (b : Blocks X h z)
    (g : Primes P U Q) (hf : ∀ i, Supported (z i) h (f i)) {κ : ℝ}
    (ha : Discrepancy P U j (length X Q) (step h Q) f κ)
    (c : ι → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1) :
    energy (length X Q) (ν P j) U (bundle c f) ≤
      κ * length X Q * (U.card : ℝ) ^ 2 + overlapSum (length X Q) U f := by
  let M := length X Q
  let A := bundle c f
  have hz : A 0 = 0 := b.early_zero a hf c (q := 1) (by
    have h := a.one
    push_cast
    linarith) (t := 0) a.step_pos
  rw [← Complex.norm_of_nonneg (energy_nonneg ..), energy_expand hz]
  apply le_trans (b := ∑ p ∈ U, ∑ q ∈ U, (κ * M + ∑ i, ∑ l, ‖overlap M (f i) (f l) p q‖))
  · apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro p hp
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro q hq
    exact (norm_add_le _ _).trans (add_le_add (b.fluctuation_sum a g hf ha c hc hp hq)
      (overlap_bundle _ _ _ f c hc))
  · simp only [sum_add_distrib, sum_const, nsmul_eq_mul, M, overlapSum]
    exact le_of_eq (by ring)

theorem Blocks.overlaps [Nonempty ι] (a : Scale X h Q) (b : Blocks X h z)
    (g : Primes P U Q) (hf : ∀ i, Supported (z i) h (f i)) {κ η : ℝ} (hη : 0 < η)
    (hb : η * X ≤ ∑ i, ‖score P U j h (z i) (f i)‖)
    (ha : Discrepancy P U j (length X Q) (step h Q) f κ)
    (hk : 128 * κ ≤ η ^ 2) :
    3 * η ^ 2 * height X h * width h Q * (U.card : ℝ) ^ 2 ≤ overlapSum (length X Q) U f := by
  obtain ⟨c, hc, he⟩ := b.weighted a g hf hη hb
  have hQ := a.qpos
  have h₁ := he.trans (mul_le_mul_of_nonneg_left (b.erase a g hf ha c hc) (by positivity))
  have h₂ := mul_le_mul_of_nonneg_right hk
    (show 0 ≤ Q * length X Q * (U.card : ℝ) ^ 2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_right a.length_hi
    (show 0 ≤ η ^ 2 * (U.card : ℝ) ^ 2 by positivity)
  have h₄ := (eq_div_iff hQ.ne').mp a.y_width
  apply le_of_mul_le_mul_left _ hQ
  linarith only [h₁, h₂, h₃, mul_nonneg (sq_nonneg η)
    (show 0 ≤ (X : ℝ) * (U.card : ℝ) ^ 2 by positivity),
    congrArg (fun x : ℝ => x * η ^ 2 * (U.card : ℝ) ^ 2) h₄]

end Chowla.MarkedGraph
