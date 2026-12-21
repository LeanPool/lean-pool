/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Subdirect.Budget
public import LeanPool.OrdinaryChowla.Progressions.Estimates.RationalPowerHeight

/-! # Counting possible horizontal forms and denominators -/

@[expose] public section
noncomputable section
open Finset Module OAI.Erdos3 Chowla.Subdirect
namespace Chowla.Forbidden

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {m : ℕ}

/-- Counting bound for forms with `m` rational coordinates of height at most `H`. -/
def formBound (m H : ℕ) := ((2 * H + 1) * (H + 1)) ^ m

/-- Nonzero horizontal forms of bounded height in the chosen basis. -/
def candidates (e : Basis (Fin m) ℚ L) (H : ℕ) : Set (L →ₗ[ℚ] ℚ) :=
  {χ | χ ≠ 0 ∧ Horizontal χ ∧ FormHeight e χ H}

lemma count (e : Basis (Fin m) ℚ L) (H : ℕ) :
    (candidates e H).Finite ∧ (candidates e H).ncard ≤ formBound m H := by
  let f : candidates e H → (Fin m → ↥(boundedRationalCandidates H)) :=
    fun χ i => ⟨χ.val (e i), mem_boundedRationalCandidates (χ.property.2.2 i)⟩
  have hf : Function.Injective f := by
    intro χ ψ he
    apply Subtype.ext
    apply e.ext
    intro i
    exact congrArg Subtype.val (congrFun he i)
  let : Finite (candidates e H) := Finite.of_injective f hf
  have hc := Nat.card_le_card_of_injective f hf
  refine ⟨Set.toFinite _, ?_⟩
  have ht : (candidates e H).ncard ≤ (boundedRationalCandidates H).card ^ m := by
    simpa only [Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using hc
  exact ht.trans (Nat.pow_le_pow_left (boundedRationalCandidates_card H) m)

/-- Actual nonzero horizontal rational characters in the coefficient box. -/
def forms (e : Basis (Fin m) ℚ L) (H : ℕ) : Finset (L →ₗ[ℚ] ℚ) :=
  (count e H).1.toFinset

variable {e : Basis (Fin m) ℚ L} {H : ℕ} {χ : L →ₗ[ℚ] ℚ}

@[simp] theorem mem_forms :
    χ ∈ forms e H ↔ χ ≠ 0 ∧ Horizontal χ ∧ FormHeight e χ H := by
  rw [forms, Set.Finite.mem_toFinset]
  rfl

theorem card_forms (e : Basis (Fin m) ℚ L) (H : ℕ) :
    (forms e H).card ≤ formBound m H := by
  rw [forms, ← Set.ncard_eq_toFinset_card _ (count e H).1]
  exact (count e H).2

theorem mem_forms_exp {p : ℝ} :
    χ ∈ forms e ⌊Real.exp p⌋₊ ↔ χ ≠ 0 ∧ Horizontal χ ∧
      ∀ j, rationalLogHeight (χ (e j)) ≤ p := by
  simp only [mem_forms, FormHeight, height_floor_exp]

/-- Explicit polynomial bound for the number of labels deleted at a vertex,
including all denominators between 1 and H. -/
def labelBound (m H : ℕ) := 2 * (formBound m H * H)

theorem formBound_le {T : ℝ} (hT : 6 ≤ T) (hH : (H : ℝ) ≤ T) :
    (formBound m H : ℝ) ≤ T ^ (3 * m) := by
  have h0 : 0 ≤ T := by linarith
  rw [formBound, Nat.cast_pow, pow_mul]
  push_cast
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ 3 * T * (2 * T) := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hT (sq_nonneg T)]

theorem labelBound_le {T : ℝ} (hT : 6 ≤ T) (hH : (H : ℝ) ≤ T) :
    (labelBound m H : ℝ) ≤ T ^ (3 * m + 2) := by
  have h0 : 0 ≤ T := by linarith
  rw [labelBound, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul]
  calc
    _ ≤ T * (T ^ (3 * m) * T) := mul_le_mul (by linarith)
      (mul_le_mul (formBound_le hT hH) hH (by positivity) (by positivity))
      (by positivity) h0
    _ = _ := by rw [pow_add]; ring

end Chowla.Forbidden
