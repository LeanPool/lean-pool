/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Forbidden.Selection
public import LeanPool.OrdinaryChowla.CentralLift.Rigidity

/-! # Forbidden prime labels on one physical window -/

@[expose] public section
noncomputable section
open Finset Chowla.Lift Chowla.PrimeTwist.Spectrum
namespace Chowla.Forbidden

variable {P : Finset ℕ} {U R K c : ℝ} {d : ℕ} {F : ℝ → ℝ}

private lemma positive_bound (hp : ∀ p ∈ P, Nat.Prime p)
    (hu : ∀ p ∈ P, (p : ℝ) ≤ U) (hU : 1 ≤ U)
    {p : ℕ} (h : p ∈ insert 1 P) : 0 < p ∧ (p : ℝ) ≤ U := by
  rcases mem_insert.mp h with rfl | h'
  · exact ⟨Nat.zero_lt_one, by simpa using hU⟩
  exact ⟨(hp _ h').pos, hu _ h'⟩

/-- Two approximations at coprime dilations yield an integral approximation
on the original interval, with no further loss in the approximation error. -/
lemma descend {A B : ℕ → ℤ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b)
    (hr : ((a : ℝ) * b) * max 1 (Poly.interpolation d * (2 * K)) < R)
    (hA : ∀ t : ℝ, |t - c| ≤ R → |F t - rightEval d A (t / a)| ≤ K)
    (hB : ∀ t : ℝ, |t - c| ≤ R → |F t - rightEval d B (t / b)| ≤ K) :
    ∃ D : ℕ → ℤ, ∀ t : ℝ, |t - c| ≤ R → |F t - rightEval d D t| ≤ K := by
  have he := CentralLift.compare_scaled (A := A) (B := B) (C := c) (k := 0) (l := 0)
    ha hb (by
      intro t ht
      simp only [Int.cast_zero, add_zero]
      rw [two_mul]
      exact (abs_sub_le _ (F t) _).trans (add_le_add
        (by rw [abs_sub_comm]; exact hA t ht) (hB t ht))) hr
  obtain ⟨D, hD⟩ := CentralLift.descend_pair_all ha hcop he
  exact ⟨D, fun t ht => by rw [← hD]; exact hA t ht⟩

/-- A common set of at most two forbidden labels suffices for all single
or double dilations, including repeated labels. -/
theorem single_unit (hp : ∀ p ∈ P, Nat.Prime p) (hu : ∀ p ∈ P, (p : ℝ) ≤ U)
    (hU : 1 ≤ U) (hr : U ^ 4 * max 1 (Poly.interpolation d * (2 * K)) < R)
    (hx : ∀ D : ℕ → ℤ, ¬∀ t : ℝ, |t - c| ≤ R → |F t - rightEval d D t| ≤ K) :
    ∃ bad : Finset ℕ, bad.card ≤ 2 ∧ 1 ∉ bad ∧
      ∀ p ∈ insert 1 P, ∀ q ∈ insert 1 P, p ∉ bad → q ∉ bad →
        ∀ D : ℕ → ℤ, ¬∀ t : ℝ, |t - c| ≤ R → |F t - rightEval d D (t / (p * q : ℕ))| ≤ K := by
  let bad (a : ℕ) : Prop := ∃ A : ℕ → ℤ,
    ∀ t : ℝ, |t - c| ≤ R → |F t - rightEval d A (t / a)| ≤ K
  have hd : ∀ p ∈ insert 1 P, ∀ q ∈ insert 1 P, ∀ r ∈ insert 1 P, ∀ s ∈ insert 1 P,
      bad (p * q) → bad (r * s) → Nat.Coprime (p * q) (r * s) → False := by
    rintro p h₁ q h₂ r h₃ s h₄ ⟨A, hA⟩ ⟨B, hB⟩ hcop
    obtain ⟨h₁', hp'⟩ := positive_bound hp hu hU h₁
    obtain ⟨h₂', hq'⟩ := positive_bound hp hu hU h₂
    obtain ⟨h₃', hr'⟩ := positive_bound hp hu hU h₃
    obtain ⟨h₄', hs'⟩ := positive_bound hp hu hU h₄
    have hUU : ((p * q : ℕ) : ℝ) * (r * s : ℕ) ≤ U ^ 4 := by
      rw [Nat.cast_mul, Nat.cast_mul, show U ^ 4 = U * U * (U * U) by ring]
      exact mul_le_mul (mul_le_mul hp' hq' (by positivity) (zero_le_one.trans hU))
        (mul_le_mul hr' hs' (by positivity) (zero_le_one.trans hU)) (by positivity) (by positivity)
    obtain ⟨D, hD⟩ := descend (Nat.mul_pos h₁' h₂') (Nat.mul_pos h₃' h₄') hcop
      ((mul_le_mul_of_nonneg_right hUU (zero_le_one.trans (le_max_left _ _))).trans_lt hr) hA hB
    exact hx D hD
  obtain ⟨B, hB, ho, he⟩ := hit hp bad hd
  exact ⟨B, hB, ho, fun p hp' q hq ha hb D hD => he p hp' q hq ha hb ⟨D, hD⟩⟩

theorem single (hp : ∀ p ∈ P, Nat.Prime p) (hu : ∀ p ∈ P, (p : ℝ) ≤ U)
    (hU : 1 ≤ U) (hr : U ^ 4 * max 1 (Poly.interpolation d * (2 * K)) < R)
    (hx : ∀ D : ℕ → ℤ, ¬∀ t : ℝ, |t - c| ≤ R → |F t - rightEval d D t| ≤ K) :
    ∃ bad : Finset ℕ, bad.card ≤ 2 ∧ ∀ p ∈ P, ∀ q ∈ P, p ∉ bad → q ∉ bad →
      ∀ D : ℕ → ℤ, ¬∀ t : ℝ, |t - c| ≤ R → |F t - rightEval d D (t / (p * q : ℕ))| ≤ K := by
  obtain ⟨B, hB, _, he⟩ := single_unit hp hu hU hr hx
  exact ⟨B, hB, fun p hp' q hq => he p (mem_insert_of_mem hp') q (mem_insert_of_mem hq)⟩

variable {ι : Type*} {f : ι → ℝ → ℝ}

theorem finite_unit (hp : ∀ p ∈ P, Nat.Prime p) (hu : ∀ p ∈ P, (p : ℝ) ≤ U)
    (hU : 1 ≤ U) (hr : U ^ 4 * max 1 (Poly.interpolation d * (2 * K)) < R)
    (A : Finset ι)
    (hx : ∀ i ∈ A, ∀ D : ℕ → ℤ, ¬∀ t : ℝ, |t - c| ≤ R → |f i t - rightEval d D t| ≤ K) :
    ∃ bad : Finset ℕ, bad.card ≤ 2 * A.card ∧ 1 ∉ bad ∧
      ∀ i ∈ A, ∀ p ∈ insert 1 P, ∀ q ∈ insert 1 P, p ∉ bad → q ∉ bad →
        ∀ D : ℕ → ℤ, ¬∀ t : ℝ, |t - c| ≤ R → |f i t - rightEval d D (t / (p * q : ℕ))| ≤ K :=
  combine A (fun i p q => ∀ D : ℕ → ℤ,
    ¬∀ t : ℝ, |t - c| ≤ R → |f i t - rightEval d D (t / (p * q : ℕ))| ≤ K)
    (fun i hi => single_unit hp hu hU hr (hx i hi))

theorem finite (hp : ∀ p ∈ P, Nat.Prime p) (hu : ∀ p ∈ P, (p : ℝ) ≤ U)
    (hU : 1 ≤ U) (hr : U ^ 4 * max 1 (Poly.interpolation d * (2 * K)) < R)
    (A : Finset ι)
    (hx : ∀ i ∈ A, ∀ D : ℕ → ℤ, ¬∀ t : ℝ, |t - c| ≤ R → |f i t - rightEval d D t| ≤ K) :
    ∃ bad : Finset ℕ, bad.card ≤ 2 * A.card ∧ ∀ i ∈ A, ∀ p ∈ P, ∀ q ∈ P,
      p ∉ bad → q ∉ bad →
        ∀ D : ℕ → ℤ, ¬∀ t : ℝ, |t - c| ≤ R → |f i t - rightEval d D (t / (p * q : ℕ))| ≤ K := by
  obtain ⟨B, hB, _, he⟩ := finite_unit hp hu hU hr A hx
  exact ⟨B, hB, fun i hi p hp' q hq =>
    he i hi p (mem_insert_of_mem hp') q (mem_insert_of_mem hq)⟩

theorem finite_one (hp : ∀ p ∈ P, Nat.Prime p) (hu : ∀ p ∈ P, (p : ℝ) ≤ U)
    (hU : 1 ≤ U) (hr : U ^ 4 * max 1 (Poly.interpolation d * (2 * K)) < R)
    (A : Finset ι)
    (hx : ∀ i ∈ A, ∀ D : ℕ → ℤ, ¬∀ t : ℝ, |t - c| ≤ R → |f i t - rightEval d D t| ≤ K) :
    ∃ bad : Finset ℕ, bad.card ≤ 2 * A.card ∧ ∀ i ∈ A, ∀ p ∈ P, p ∉ bad →
      ∀ D : ℕ → ℤ, ¬∀ t : ℝ, |t - c| ≤ R → |f i t - rightEval d D (t / p)| ≤ K := by
  obtain ⟨B, hB, ho, he⟩ := finite_unit hp hu hU hr A hx
  refine ⟨B, hB, fun i hi p hp' ha => ?_⟩
  simpa only [Nat.mul_one] using he i hi p (mem_insert_of_mem hp') 1 (mem_insert_self _ _) ha ho

end Chowla.Forbidden
