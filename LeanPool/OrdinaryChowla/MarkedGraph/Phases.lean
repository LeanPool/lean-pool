/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.MarkedGraph.Cofactor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Phase alignment on a separated set of intervals -/

@[expose] public section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace Chowla.MarkedGraph
open Chowla.Levels.Band

variable {ι : Type*} [Fintype ι] {P U : Finset ℕ} {Q η δ σ : ℝ}
  {X h j : ℕ} {z : ι → ℕ} {f : ι → ℕ → ℂ}

/-- Pointwise linear combination of the block tests. -/
def bundle (c : ι → ℂ) (f : ι → ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ i, c i * f i n

/-- Phase multiplier making a nonzero complex number real and positive. -/
def phase (w : ℂ) := conj w / ‖w‖

theorem phase_unit (w : ℂ) : ‖phase w‖ ≤ 1 := by
  by_cases hw : w = 0
  · simp [phase, hw]
  rw [phase, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    RCLike.norm_conj, div_self (norm_ne_zero_iff.mpr hw)]

theorem phase_eq (w : ℂ) : phase w * w = ‖w‖ := by
  rw [phase, div_mul_eq_mul_div, mul_comm (conj w), Complex.mul_conj']
  by_cases hw : w = 0
  · simp [hw]
  rw [sq, mul_div_cancel_right₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr hw)]

omit [Fintype ι] in theorem Blocks.contained (a : Scale X h Q) (b : Blocks X h z) (i : ι) :
    Ico (z i) (z i + h) ⊆ Ico 1 (3 * X) := by
  have h₁ := a.hx
  have h₂ := b.extent i
  have h₃ := a.xpos
  exact Ico_subset_Ico (by omega) (by omega)

theorem Blocks.global (a : Scale X h Q) (b : Blocks X h z)
    (hf : ∀ i, Supported (z i) h (f i)) (c : ι → ℂ)
    {n : ℕ} (hn : bundle c f n ≠ 0) :
    X ≤ n ∧ n < 3 * X := by
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero hn
  have h₁ := hf i n (right_ne_zero_of_mul hi)
  have h₂ := b.extent i
  have h₃ := a.hx
  omega

theorem Blocks.total_eq (a : Scale X h Q) (b : Blocks X h z)
    (hf : ∀ i, Supported (z i) h (f i)) (c : ι → ℂ) :
    total P U j X (bundle c f) = ∑ i, c i * score P U j h (z i) (f i) := by
  unfold total bundle score
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [mul_left_comm _ (c i)]
  apply Eq.symm
  apply sum_subset (b.contained a i)
  intro n _ hn
  have he : f i n = 0 := by
    by_contra hf'
    exact hn (mem_Ico.mpr (hf i n hf'))
  simp [he]

theorem Blocks.aligned (a : Scale X h Q) (b : Blocks X h z)
    (hf : ∀ i, Supported (z i) h (f i)) :
    ∃ c : ι → ℂ, (∀ i, ‖c i‖ ≤ 1) ∧
      ‖total P U j X (bundle c f)‖ = ∑ i, ‖score P U j h (z i) (f i)‖ := by
  refine ⟨fun i => phase (score P U j h (z i) (f i)), fun _ => phase_unit _, ?_⟩
  rw [b.total_eq a hf]
  simp only [phase_eq, ← Complex.ofReal_sum]
  exact Complex.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)

theorem score_lower (a : Scale X h Q) (hδ : 0 < δ) (hσ : 0 < σ)
    (hv : δ * height X h ≤ Fintype.card ι)
    (hb : ∀ i, σ * h ≤ ‖score P U j h (z i) (f i)‖) :
    (δ * σ / 100) * X ≤ ∑ i, ‖score P U j h (z i) (f i)‖ := by
  have hh := a.hpos
  apply le_trans _ (sum_le_sum (s := univ) (fun i _ => hb i))
  rw [sum_const, card_univ, nsmul_eq_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right hv (by positivity))
  unfold height position
  exact le_of_eq (by field_simp)

theorem Blocks.weighted (a : Scale X h Q) (b : Blocks X h z) (g : Primes P U Q)
    (hf : ∀ i, Supported (z i) h (f i)) (hη : 0 < η)
    (hb : η * X ≤ ∑ i, ‖score P U j h (z i) (f i)‖) :
    ∃ c : ι → ℂ, (∀ i, ‖c i‖ ≤ 1) ∧
      η ^ 2 * X * (U.card : ℝ) ^ 2 ≤ 16 * Q * energy (length X Q) (ν P j) U (bundle c f) := by
  obtain ⟨c, hc, he⟩ := b.aligned (P := P) (U := U) (j := j) a hf
  have hs (n : ℕ) (hn : 3 * X ≤ n) : bundle c f n = 0 := by
    by_contra hz
    exact (b.global a hf c hz).2.not_ge hn
  exact ⟨c, hc, energy_lower a g hs hη (hb.trans_eq he.symm)⟩

end Chowla.MarkedGraph
