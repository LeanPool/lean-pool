/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.MarkedGraph.Arithmetic
public import LeanPool.OrdinaryChowla.Abelian.Test
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Arithmetic replacement for two periodically weighted interval words -/

@[expose] public section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace Chowla.MarkedGraph
open Chowla.Levels.Band

open OAI.Erdos3 Real Chowla.MarkedArithmetic

/-- A periodic factor and a cut are stored independently of the orbit. -/
def Piece (R : ℝ) (u : ℤ → ℂ) (f : ℕ → ℂ) : Prop :=
  ∃ l r m : ℕ, 0 < m ∧ (m : ℝ) ≤ R ∧ ∃ ψ : ℕ → ℂ, Function.Periodic ψ m ∧
    (∀ n, ‖ψ n‖ ≤ 1) ∧ ∀ n, f n = if n ∈ Ico l r then ψ n * u n else 0

private lemma periodic_val {ψ : ℕ → ℂ} {m : ℕ} (h : Function.Periodic ψ m)
    (n : ℕ) : ψ (n : ZMod m).val = ψ n := by
  rw [ZMod.val_natCast]
  have hs := h.nat_mul (n / m) (n%m)
  change ψ (n%m + (n / m) * m) = ψ (n%m) at hs
  rw [Nat.mul_comm (n / m), Nat.mod_add_div] at hs
  exact hs.symm

variable {R p B : ℝ} {d c M a b x : ℕ} {u v : ℤ → ℂ} {f g : ℕ → ℂ}

/-- The full word paired against a label (a,b), viewed from the
start of a sliding interval x. The conjugation here accounts for the
convention used by the cyclic correlation. -/
def productWord (u v : ℤ → ℂ) (a b x : ℕ) (n : ℤ) : ℂ :=
  star (u (b * n + (b * x : ℕ))) * v (a * n + (a * x : ℕ))

theorem Piece.allowed (hf : Piece R u f) (hg : Piece R v g)
    (hw : Direct.CyclicWitness d c p (productWord u v a b x))
    (hunit : ∀ n, ‖productWord u v a b x n‖ ≤ 1) (hr : R ^ 2 ≤ exp B) (M : ℕ) :
    AllowedOn d c M p B x (pair f g a b) := by
  obtain ⟨l, r, m, hm, hR, ψ, hper, hbound, he⟩ := hf
  obtain ⟨l', r', m', hm', hR', φ, hper', hbound', he'⟩ := hg
  let S (i : ℕ) := b * x + b * i ∈ Ico l r ∧ a * x + a * i ∈ Ico l' r'
  have hc (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) (hi : S i) (hk : S k) : S j := by
    have h₁ := Nat.mul_le_mul_left a hij
    have h₂ := Nat.mul_le_mul_left a hjk
    have h₃ := Nat.mul_le_mul_left b hij
    have h₄ := Nat.mul_le_mul_left b hjk
    simp only [S, mem_Ico] at hi hk ⊢
    omega
  obtain ⟨l₀, r₀, hl, hr₀, hcut⟩ := Abelian.clip M S hc
  let ψ₀ (n : ℕ) := star (ψ (b * x + b * n)) * φ (a * x + a * n)
  have hp : Function.Periodic ψ₀ (m * m') := by
    have h₁ := Abelian.periodic_multiple (Abelian.periodic_affine hper (b * x) b)
      (dvd_mul_right m m')
    have h₂ := Abelian.periodic_multiple (Abelian.periodic_affine hper' (a * x) a)
      (dvd_mul_left m' m)
    exact fun n => congrArg₂ (· * ·) (congrArg star (h₁ n)) (h₂ n)
  have hψ (i : ℕ) : ‖ψ₀ i‖ ≤ 1 := by
    unfold ψ₀
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hbound _)).trans (hbound' _)
  let _ : NeZero (m * m') := ⟨(Nat.mul_pos hm hm').ne'⟩
  let w (z : ZMod (m * m')) := ψ₀ z.val
  have hsum : (∑ z, ‖w z‖) ≤ exp B := by
    refine (sum_le_sum (fun z _ => hψ z.val)).trans ?_
    simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_mul]
    exact (mul_le_mul hR hR' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hR)).trans
      (by rwa [← sq])
  let u₀ (n : ℤ) := productWord u v a b x n * finiteIndicator (Ico (l₀ : ℤ) r₀) n *
    w (n : ZMod (m * m'))
  refine ⟨u₀, ⟨productWord u v a b x, hw, hunit, m * m', inferInstance, w, fun z => hψ z.val,
    hsum, l₀, r₀, hl, hr₀, rfl⟩, ?_⟩
  intro i hi
  have hi' : (i : ℤ) ∈ Ico (l₀ : ℤ) r₀ ↔ S i := by
    rw [show ((i : ℤ) ∈ Ico (l₀ : ℤ) r₀) ↔ i ∈ Ico l₀ r₀ by simp,
      hcut, and_iff_right (mem_range.mp hi)]
  have hw' : w (↑(i : ℤ)) = ψ₀ i := by
    rw [Int.cast_natCast]
    exact periodic_val hp i
  unfold u₀
  rw [hw', pair, he, he', Nat.mul_add b, Nat.mul_add a]
  simp only [finiteIndicator, hi', S, productWord, ψ₀, Int.natCast_add, Int.natCast_mul,
    add_comm ((b : ℤ) * (i : ℤ)), add_comm ((a : ℤ) * (i : ℤ)), starRingEnd_apply]
  split_ifs <;> simp_all only [star_zero, star_mul, star_star, mul_zero, zero_mul, mul_one,
    and_self, not_true_eq_false, not_false_eq_true, false_and, and_false]
  ring

end Chowla.MarkedGraph
