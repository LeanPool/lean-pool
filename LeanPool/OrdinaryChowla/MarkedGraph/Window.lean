/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.MarkedGraph.Phases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Short cofactor windows meet at most one interval for each prime -/

@[expose] public section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace Chowla.MarkedGraph
open Chowla.Levels.Band

variable {ι : Type*} [Fintype ι] {P U : Finset ℕ} {Q : ℝ}
  {X h j : ℕ} {z : ι → ℕ} {f : ι → ℕ → ℂ} {x q t : ℕ}

theorem Scale.step_width (a : Scale X h Q) {q : ℕ} (hq : (q : ℝ) ≤ 2 * Q) :
    q * step h Q ≤ h := by
  have h₁ := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) (step h Q))
  exact_mod_cast (by linarith only [h₁, a.step_le, a.hpos] :
    (q : ℝ) * step h Q ≤ h)

omit [Fintype ι] in theorem Blocks.unique (b : Blocks X h z)
    (hf : ∀ i, Supported (z i) h (f i)) {d u v : ℕ} (hq : q * d ≤ h)
    {i l : ι} (hu : u < d) (hv : v < d)
    (hi : f i (q * (x + u)) ≠ 0) (hl : f l (q * (x + v)) ≠ 0) : i = l := by
  by_contra hne
  have h₁ := hf i _ hi
  have h₂ := hf l _ hl
  rw [Nat.mul_add] at h₁ h₂
  have h₃ := Nat.mul_le_mul_left q hu.le
  have h₄ := Nat.mul_le_mul_left q hv.le
  rcases b.sep _ _ hne with h | h <;> omega

theorem Blocks.window [Nonempty ι] (a : Scale X h Q) (b : Blocks X h z)
    (hf : ∀ i, Supported (z i) h (f i)) (c : ι → ℂ) (hq : (q : ℝ) ≤ 2 * Q) (x : ℕ) :
    ∃ i, ∀ u ∈ range (step h Q), bundle c f (q * (x + u)) = c i * f i (q * (x + u)) := by
  classical
  by_cases h : ∃ i, ∃ u ∈ range (step h Q), f i (q * (x + u)) ≠ 0
  · obtain ⟨i, u, hu, hi⟩ := h
    refine ⟨i, fun v hv => sum_eq_single_of_mem i (mem_univ _) ?_⟩
    intro l _ hne
    have ht : f l (q * (x + v)) = 0 := by
      by_contra hl
      exact hne (b.unique hf (a.step_width hq)
        (mem_range.mp hv) (mem_range.mp hu) hl hi)
    rw [ht, mul_zero]
  push Not at h
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  exact ⟨i, fun u hu => by simp [bundle, h _ u hu]⟩

theorem Blocks.early_zero (a : Scale X h Q) (b : Blocks X h z)
    (hf : ∀ i, Supported (z i) h (f i)) (c : ι → ℂ) (hq : (q : ℝ) ≤ 2 * Q)
    (ht : t < step h Q) : bundle c f (q * t) = 0 := by
  by_contra hn
  have h₁ := (b.global a hf c hn).1
  have h₂ := Nat.mul_le_mul_left q ht.le
  have h₃ := a.hx
  have h₄ := a.pos
  have h₅ := a.step_width hq
  omega

theorem Blocks.late_zero (a : Scale X h Q) (b : Blocks X h z)
    (hf : ∀ i, Supported (z i) h (f i)) (c : ι → ℂ) (hq : Q ≤ q)
    (ht : length X Q ≤ t) : bundle c f (q * t) = 0 := by
  by_contra hn
  have h₁ := (b.global a hf c hn).2
  have h₂ := a.length_lo.trans
    (mul_le_mul hq (Nat.cast_le (α := ℝ) |>.mpr ht) (by positivity) (by positivity))
  exact h₁.not_ge (by exact_mod_cast h₂)

/-- Summing an initial segment over all offsets of a window. The zero
margins allow this exact identity even at the ends of the segment. -/
theorem sliding_eq {M d : ℕ} (F : ℕ → ℂ)
    (h₁ : ∀ t < d, F t = 0) (h₂ : ∀ t, M ≤ t → F t = 0) :
    (∑ x ∈ range M, ∑ u ∈ range d, F (x + u)) = d * ∑ t ∈ range M, F t := by
  rw [sum_comm]
  apply Eq.trans _ (show (∑ _ ∈ range d, ∑ t ∈ range M, F t) = _ by
    rw [sum_const, card_range, nsmul_eq_mul])
  refine sum_congr rfl fun u hu => ?_
  have hs := sum_Ico_eq_sum_range F u (u + M)
  rw [Nat.add_sub_cancel_left] at hs
  simp_rw [add_comm _ u]
  rw [← hs]
  have e₁ : (∑ t ∈ range u, F t) = 0 :=
    sum_eq_zero fun t ht => h₁ t ((mem_range.mp ht).trans (mem_range.mp hu))
  have e₂ : (∑ t ∈ Ico M (u + M), F t) = 0 :=
    sum_eq_zero fun t ht => h₂ t (mem_Ico.mp ht).1
  have e₃ := sum_range_add_sum_Ico F (show M ≤ u + M by omega)
  rw [e₂, add_zero] at e₃
  have e₄ := sum_range_add_sum_Ico F (show u ≤ u + M by omega)
  rw [e₁, zero_add] at e₄
  exact e₄.trans e₃.symm

/-- Product of the first word at `q * t` and the conjugate of the second at `p * t`. -/
def pair (A B : ℕ → ℂ) (p q t : ℕ) : ℂ := A (q * t) * conj (B (p * t))

/-- Sum of the paired values over the cofactor interval. -/
def overlap (M : ℕ) (A B : ℕ → ℂ) (p q : ℕ) : ℂ :=
  ∑ t ∈ range M, pair A B p q t

/-- Paired value multiplied by the centered inner prime weight. -/
def fluctuation (P : Finset ℕ) (j : ℕ) (A B : ℕ → ℂ) (p q t : ℕ) : ℂ :=
  ((ν P j t - 1 : ℝ) : ℂ) * pair A B p q t

/-- The arithmetic replacement input, requiring only products of two
individual tests on each short window. -/
def Discrepancy (P U : Finset ℕ) (j M d : ℕ) (f : ι → ℕ → ℂ) (κ : ℝ) : Prop :=
  ∀ p ∈ U, ∀ q ∈ U, ∀ i l : ℕ → ι, (∑ x ∈ range M,
    ‖∑ u ∈ range d, fluctuation P j (f (i x)) (f (l x)) p q (x + u)‖) ≤ κ * M * d

theorem Blocks.fluctuation_sum [Nonempty ι] (a : Scale X h Q) (b : Blocks X h z)
    (g : Primes P U Q) (hf : ∀ i, Supported (z i) h (f i)) {κ : ℝ}
    (ha : Discrepancy P U j (length X Q) (step h Q) f κ)
    (c : ι → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1) {p : ℕ} (hp : p ∈ U) (hq : q ∈ U) :
    ‖∑ t ∈ range (length X Q), fluctuation P j (bundle c f) (bundle c f) p q t‖ ≤
      κ * length X Q := by
  let F := fluctuation P j (bundle c f) (bundle c f) p q
  have h₁ (t : ℕ) (ht : t < step h Q) : F t = 0 := by
    simp [F, fluctuation, pair, b.early_zero a hf c (g.band q hq).2 ht]
  have h₂ (t : ℕ) (ht : length X Q ≤ t) : F t = 0 := by
    simp [F, fluctuation, pair, b.late_zero a hf c (g.band q hq).1 ht]
  choose i hi using b.window a hf c (g.band q hq).2
  choose l hl using b.window a hf c (g.band p hp).2
  apply le_of_mul_le_mul_right _ (Nat.cast_pos (α := ℝ) |>.mpr a.step_pos)
  rw [mul_comm _ (step h Q : ℝ), ← Complex.norm_natCast (step h Q), ← norm_mul,
    ← sliding_eq F h₁ h₂, Complex.norm_natCast]
  apply le_trans (norm_sum_le _ _)
  apply le_trans _ (ha p hp q hq i l)
  refine sum_le_sum fun x _ => ?_
  have he : ∑ u ∈ range (step h Q), F (x + u) = c (i x) * conj (c (l x)) *
      ∑ u ∈ range (step h Q), fluctuation P j (f (i x)) (f (l x)) p q (x + u) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro u hu
    unfold F fluctuation pair
    rw [hi x u hu, hl x u hu, map_mul]
    ring
  rw [he, norm_mul, norm_mul, RCLike.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) (hc _)).trans (hc _))

end Chowla.MarkedGraph
