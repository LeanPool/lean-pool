/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.TestHeight

/-!
# Uniform polynomial bounds for real-valued costs

For a common base T at least two, polynomial costs are stable under
addition, multiplication, maxima, powers and rounding up.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {β : Type*} {T f g : β → ℝ}

/-- A nonnegative quantity bounded by a fixed power of the scale. -/
def PowerControl (T f : β → ℝ) : Prop :=
  ∃ n : ℕ, ∀ x, 2 ≤ T x → 0 ≤ f x ∧ f x ≤ T x ^ n

namespace PowerControl

theorem const (T : β → ℝ) {a : ℝ} (ha : 0 ≤ a) : PowerControl T (fun _ => a) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt a (by norm_num : (1 : ℝ) < 2)
  exact ⟨n, fun x hx => ⟨ha, hn.le.trans (pow_le_pow_left₀ (by norm_num) hx _)⟩⟩

theorem input (T : β → ℝ) : PowerControl T T :=
  ⟨1, fun x hx => ⟨by linarith, (pow_one _).symm.le⟩⟩

theorem nonneg (hf : PowerControl T f) {x} (hx : 2 ≤ T x) : 0 ≤ f x := by
  obtain ⟨n, hn⟩ := hf
  exact (hn x hx).1

theorem down (hf : PowerControl T f) (hg : ∀ x, 2 ≤ T x → 0 ≤ g x ∧ g x ≤ f x) :
    PowerControl T g := by
  obtain ⟨n, hn⟩ := hf
  exact ⟨n, fun x hx => ⟨(hg x hx).1, (hg x hx).2.trans (hn x hx).2⟩⟩

theorem add (hf : PowerControl T f) (hg : PowerControl T g) :
    PowerControl T (fun x => f x + g x) := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨m, hm⟩ := hg
  refine ⟨max n m + 1, fun x hx => ?_⟩
  have ht : 1 ≤ T x := by linarith
  obtain ⟨h₁, h₂⟩ := hn x hx
  obtain ⟨h₃, h₄⟩ := hm x hx
  refine ⟨add_nonneg h₁ h₃, ?_⟩
  rw [pow_succ']
  calc
    _ ≤ T x ^ max n m + T x ^ max n m := add_le_add
      (h₂.trans (pow_le_pow_right₀ ht (le_max_left _ _)))
      (h₄.trans (pow_le_pow_right₀ ht (le_max_right _ _)))
    _ ≤ _ := by
      rw [← two_mul]
      exact mul_le_mul_of_nonneg_right hx (pow_nonneg (zero_le_one.trans ht) _)

theorem mul (hf : PowerControl T f) (hg : PowerControl T g) :
    PowerControl T (fun x => f x * g x) := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨m, hm⟩ := hg
  refine ⟨n + m, fun x hx => ?_⟩
  obtain ⟨h₁, h₂⟩ := hn x hx
  obtain ⟨h₃, h₄⟩ := hm x hx
  rw [pow_add]
  exact ⟨mul_nonneg h₁ h₃, mul_le_mul h₂ h₄ h₃ (h₁.trans h₂)⟩

theorem pow (hf : PowerControl T f) (k : ℕ) :
    PowerControl T (fun x => f x ^ k) := by
  obtain ⟨n, hn⟩ := hf
  refine ⟨n * k, fun x hx => ?_⟩
  obtain ⟨h₁, h₂⟩ := hn x hx
  rw [pow_mul]
  exact ⟨pow_nonneg h₁ _, pow_le_pow_left₀ h₁ h₂ _⟩

theorem sup (hf : PowerControl T f) (hg : PowerControl T g) :
    PowerControl T (fun x => max (f x) (g x)) := by
  refine (hf.add hg).down fun x hx => ?_
  have hf' := hf.nonneg hx
  have hg' := hg.nonneg hx
  exact ⟨hf'.trans (le_max_left _ _),
    max_le (le_add_of_nonneg_right hg') (le_add_of_nonneg_left hf')⟩

theorem ceil (hf : PowerControl T f) : PowerControl T (fun x => (⌈f x⌉₊ : ℝ)) :=
  (hf.add (const T zero_le_one)).down fun _ hx =>
    ⟨Nat.cast_nonneg _, (Nat.ceil_lt_add_one (hf.nonneg hx)).le⟩

theorem cell (hf : PowerControl T f) (r : ℕ) :
    PowerControl T (fun x => (cellCount r (f x) : ℝ)) :=
  ((const T (by positivity : 0 ≤ 32 * ((r : ℝ) + 1))).mul hf).ceil

theorem tests (hf : PowerControl T f) (hg : PowerControl T (fun x => (g x)⁻¹)) (r A : ℕ) :
    PowerControl T (fun x => testHeight r A (f x) (g x)) := by
  have hd := detectionMain_pos
  have h := const T (by positivity : 0 ≤ 48 * ((A : ℝ) + 1) * detectionMain)
  simpa only [testHeight, testCount, Nat.cast_add, Nat.cast_one, div_eq_mul_inv] using
    ((hf.cell r).pow r).mul (((h.mul hg).ceil).add (const T zero_le_one))

end PowerControl

end Chowla.PrimeTwist.Spectrum
