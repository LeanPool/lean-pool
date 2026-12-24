/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Progressions.Linear.RationalKernelBudget
public import LeanPool.OrdinaryChowla.Progressions.Estimates.RationalPowerHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A bounded integral line in the kernel of a frequency -/

@[expose] public section
open OAI.Erdos3 Module Real Finset
open scoped BigOperators
noncomputable section
namespace Chowla.Terminal.Center

variable {s d : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℚ L]

theorem relation (u v : ℤ) {p : ℝ} (hp : 1 ≤ p)
    (hu : |(u : ℝ)| ≤ exp p) (hv : |(v : ℝ)| ≤ exp p) :
    ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ a * u + b * v = 0 ∧
      |(a : ℝ)| ≤ exp p ∧ |(b : ℝ)| ≤ exp p := by
  by_cases h : u = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h], by simpa using
      (Real.one_le_exp_iff.mpr (show 0 ≤ p by linarith)), by simp [(exp_pos p).le]⟩
  · exact ⟨v, -u, Or.inr (neg_ne_zero.mpr h), by ring, hv, by simpa using hu⟩

theorem int_height (a : ℤ) {p : ℝ} (ha : |(a : ℝ)| ≤ exp p) :
    RationalHeightLE (a : ℚ) ⌈exp p⌉₊ := by
  have ht : ((a.natAbs) : ℝ) ≤ exp p := by simpa using ha
  exact ⟨by simpa using (Nat.cast_le.mp (ht.trans (Nat.le_ceil _)) :
    a.natAbs ≤ ⌈exp p⌉₊), by simpa using one_le_ceil_exp p⟩

theorem cost {p : ℝ} (hp : 1 ≤ p) :
    let H := ⌈exp p⌉₊
    ((2 * (H * (H * H)) * (H * (H * H)) : ℕ) : ℝ) ≤ exp ((p + 4) ^ 4) := by
  have hn : 0 ≤ p := by linarith
  have he := ceil_exp_le_exp_add_one hn
  have h₂ : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  dsimp only
  push_cast
  calc
    _ ≤ exp 1 * (exp (p + 1) * (exp (p + 1) * exp (p + 1))) *
        (exp (p + 1) * (exp (p + 1) * exp (p + 1))) := by gcongr
    _ ≤ _ := by
      simp only [← exp_add, exp_le_exp]
      nlinarith [show 0 ≤ p ^ 4 + 16 * p ^ 3 + 96 * p ^ 2 + 250 * p + 249 by positivity]

theorem line (e : Basis (Fin d) ℚ L) {p : ℝ} (hp : 1 ≤ p) {r : ℕ} (hr : 2 ≤ r)
    (v : Fin r → L) (hc : ∀ i (w : L), ⁅v i, w⁆ = 0)
    (hv : ∀ i j, rationalLogHeight (e.repr (v i) j) ≤ p)
    (hl : LinearIndependent ℚ v) (k : Fin r → ℤ) (hk : ∀ i, |(k i : ℝ)| ≤ exp p)
    (m : Fin r → ℕ) (hm : ∀ i, 0 < m i) (hm' : ∀ i, (m i : ℝ) ≤ exp p) :
    ∃ z : L, z ≠ 0 ∧ (∀ y : L, ⁅z, y⁆ = 0) ∧
      (∀ j, rationalLogHeight (e.repr z j) ≤ (p + 4) ^ 4) ∧
      ∃ c : Fin r → ℤ, z = ∑ i, (c i : ℚ) • ((m i : ℚ) • v i) ∧
        (∑ i, c i * k i) = 0 := by
  let i : Fin r := ⟨0, by omega⟩
  let j : Fin r := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  obtain ⟨a, b, hne, hab, ha, hb⟩ := relation _ _ hp (hk i) (hk j)
  let c (t : Fin r) : ℤ := (if i = t then a else 0) + (if j = t then b else 0)
  let z : L := ∑ t, (c t : ℚ) • ((m t : ℚ) • v t)
  have eq : z = (a : ℚ) • ((m i : ℚ) • v i) + (b : ℚ) • ((m j : ℚ) • v j) := by
    simp [z, c, add_smul, Finset.sum_add_distrib, ite_smul]
  refine ⟨z, ?_, ?_, ?_, c, rfl, ?_⟩
  · intro hz
    have h : ∑ t, (c t * (m t : ℚ)) • v t = 0 := by
      simp only [z, ← mul_smul] at hz
      exact hz
    have h₀ (t : Fin r) : c t = 0 := by
      have h₁ := Fintype.linearIndependent_iff.mp hl _ h t
      have ht : (m t : ℚ) ≠ 0 := by exact_mod_cast (hm t).ne'
      exact_mod_cast (mul_eq_zero.mp h₁).resolve_right ht
    exact hne.elim (fun hn => hn (by simpa [c, hij.symm] using h₀ i))
      (fun hn => hn (by simpa [c, hij] using h₀ j))
  · intro y
    rw [eq]
    simp only [add_lie, smul_lie, hc, smul_zero, add_zero]
  · intro t
    have hM (i : Fin r) : RationalHeightLE (m i : ℚ) ⌈exp p⌉₊ := by
      simpa using int_height (m i) (p:=p) (by simpa using hm' i)
    rw [eq, map_add, map_smul, map_smul, map_smul, map_smul]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    exact rationalLogHeight_le_of_height
      (((int_height a ha).mul ((hM i).mul (rationalHeightLE_ceil_exp (hv i t)))).add
        ((int_height b hb).mul ((hM j).mul (rationalHeightLE_ceil_exp (hv j t)))))
      (cost hp)
  · simpa [c, add_mul, Finset.sum_add_distrib, ite_mul] using hab

end Chowla.Terminal.Center
