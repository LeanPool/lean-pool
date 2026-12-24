/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Subdirect.Alternatives
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.NiltestBasepointNormalization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Polynomial log-height bounds for the rational graph and obstructions -/

@[expose] public section
noncomputable section

open LieModule Module OAI.Erdos3 Real

namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s m H : ℕ}
  {e : Basis (Fin m) ℚ L} {U V : Submodule ℚ L}

variable {ι : Type*} {K : LieSubalgebra ℚ (L × L)} {φ : L ≃ₗ⁅ℚ⁆ L}

variable {p : ℝ}

lemma height_floor_exp (q : ℚ) (p : ℝ) :
    RationalHeightLE q ⌊exp p⌋₊ ↔ rationalLogHeight q ≤ p := by
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [RationalHeightLE, rationalLogHeight, log_le_iff_le_exp (hd.trans_le (le_max_right _ _)),
    max_le_iff, Nat.le_floor_iff (exp_pos p).le, Nat.le_floor_iff (exp_pos p).le]

lemma logHeight_le {q : ℚ} (hq : RationalHeightLE q H) (hH : (H : ℝ) ≤ exp p) :
    rationalLogHeight q ≤ p :=
  (height_floor_exp _ _).mp (hq.mono (Nat.le_floor hH))

lemma poly_ge (hp : 0 ≤ p) {a : ℕ} (ha : 1 ≤ a) : p + 2 ≤ (p + 2) ^ a :=
  le_self_pow₀ (by linarith) (by omega)

lemma poly_step (hp : 0 ≤ p) {a : ℕ} (ha : 1 ≤ a) :
    (p + 2) ^ a + 2 ≤ (p + 2) ^ (a + 1) := by
  have ht := poly_ge hp ha
  rw [pow_succ]
  nlinarith

lemma poly_iterate (hp : 0 ≤ p) {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    ((p + 2) ^ a + 2) ^ b ≤ (p + 2) ^ ((a + 1) * b) := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (poly_step hp ha) b

lemma cost_product (hp : 0 ≤ p) {a : ℕ} {U V : ℕ}
    (hu : (U : ℝ) ≤ exp ((p + 2) ^ a)) (hv : (V : ℝ) ≤ exp ((p + 2) ^ a)) :
    ((U * V : ℕ) : ℝ) ≤ exp ((p + 2) ^ (a + 1)) := by
  rw [Nat.cast_mul]
  apply (mul_le_mul hu hv (by positivity) (by positivity)).trans
  rw [← exp_add, exp_le_exp, pow_succ]
  nlinarith [mul_nonneg (pow_nonneg (by positivity : 0 ≤ p + 2) a) hp]

lemma mapCost_bound (hp : 0 ≤ p) (hm : (m : ℝ) ≤ p) (hH : (H : ℝ) ≤ exp p) :
    (mapCost m H : ℝ) ≤ exp ((p + 2) ^ 8) := by
  have h₁ := rationalSolveHeight_le_budget m H hp hm hH
  have h₂ : (H : ℝ) ≤ exp ((p + 2) ^ 5) :=
    hH.trans (exp_le_exp.mpr (by linarith [poly_ge hp (show 1 ≤ 5 by decide)]))
  exact rational_sum_cost_le_exp _ _ hp 6 1 (cost_product hp h₁ h₂)
    (by rw [pow_one]; linarith)

lemma formCost_bound (hp : 0 ≤ p) (hm : (m : ℝ) ≤ p) (hH : (H : ℝ) ≤ exp p) :
    (formCost m H : ℝ) ≤ exp ((p + 2) ^ 30) := by
  have h₀ : (m : ℝ) ≤ (p + 2) ^ 5 := by linarith [poly_ge hp (show 1 ≤ 5 by decide)]
  have h₁ : (lieCoordinateHeight m H 1 : ℝ) ≤ exp ((p + 2) ^ 5) :=
    lieCoordinateHeight_le_exp _ _ _ hp hm hH
  exact (rationalSolveHeight_le_budget _ _ (by positivity) h₀ h₁).trans
    (exp_le_exp.mpr (poly_iterate hp (by decide : 1 ≤ 5) 5))

/-- Uniform bounds in the logarithmic normalization of the nilmanifold
    model. The cardinality of the spanning family plays no role. -/
theorem log_alternatives (hnil : layer L s = ⊥)
    (hd : Module.finrank ℚ (LieAlgebra.center ℚ L) = 1)
    (hp : 0 ≤ p) (hm : (m : ℝ) ≤ p)
    (hc : ∀ i j k, rationalLogHeight (lieStructureConstants e i j k) ≤ p)
    (v : ι → L × L) (h : Submodule.span ℚ (Set.range v) = K.toSubmodule)
    (hl : ∀ i j, rationalLogHeight (e.repr (v i).1 j) ≤ p)
    (hr : ∀ i j, rationalLogHeight (e.repr (v i).2 j) ≤ p) :
    (∃ χ, Obstruction K χ ∧ ∀ i, rationalLogHeight (χ (e i)) ≤ (p + 2) ^ 30) ∨
      LeftCenter K ∨ RightCenter K ∨
      ∃ φ, Graph K φ ∧ (∀ i j, rationalLogHeight (e.repr (φ (e i)) j) ≤ (p + 2) ^ 8) ∧
        (∀ i j, rationalLogHeight (e.repr (φ.symm (e i)) j) ≤ (p + 2) ^ 8) := by
  let H := ⌊exp p⌋₊
  have hH : 1 ≤ H := Nat.le_floor (by simpa using Real.one_le_exp_iff.mpr hp)
  have hU : (H : ℝ) ≤ exp p := Nat.floor_le (exp_pos p).le
  have hc' := fun i j k => (height_floor_exp _ _).mpr (hc i j k)
  rcases bounded_alternatives hnil hd hH hc' v h
      (fun i j => (height_floor_exp _ _).mpr (hl i j))
      (fun i j => (height_floor_exp _ _).mpr (hr i j)) with
      ⟨χ, hχ, hb⟩ | hl' | hr' | ⟨φ, hφ, h₁, h₂⟩
  · exact Or.inl ⟨χ, hχ, fun i => logHeight_le (hb i) (formCost_bound hp hm hU)⟩
  · exact Or.inr (Or.inl hl')
  · exact Or.inr (Or.inr (Or.inl hr'))
  · exact Or.inr (Or.inr (Or.inr ⟨φ, hφ, fun i j => logHeight_le (h₁ i j) (mapCost_bound hp hm hU),
      fun i j => logHeight_le (h₂ i j) (mapCost_bound hp hm hU)⟩))

end Chowla.Subdirect
