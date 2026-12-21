/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.LowerUnion

/-! A deterministic extraction step for product-weighted samples. -/

@[expose] public section

noncomputable section
namespace Twist.Lower

variable {n : ℕ} [NeZero n] {P ι K : Type*} [AddCommGroup P] [Fintype P]
variable (φ : ι → P →+ ZMod n) {s : Finset ι} {A : Finset K} {J : K → Finset ι}
variable {w : K → ι → ℝ} {low : K → Prop} [DecidablePred low] {t R X ε C : ℝ}

private theorem exists_outside {f : P → ℝ} {m : P → Prop} [DecidablePred m]
    {b : K → P → Prop} [∀ k, DecidablePred (b k)]
    (hn : ∀ p, 0 ≤ f p) (hz : f 0 = 1) (htot : 3 ≤ ∑ p, f p)
    (hm : (∑ p with m p, f p) ≤ (∑ p, f p) / 4)
    (hb : (∑ k ∈ A, ∑ p with b k p, f p) ≤ (∑ p, f p) / 4) :
    ∃ p : P, p ≠ 0 ∧ 0 < f p ∧ ¬m p ∧ ∀ k ∈ A, ¬b k p := by
  classical
  by_contra! h
  have le (p : P) : f p ≤ (if p = 0 then f p else 0) + (if m p then f p else 0) +
      ∑ k ∈ A, if b k p then f p else 0 := by
    have aux (k : K) (_ : k ∈ A) : 0 ≤ if b k p then f p else 0 :=
      ite_nonneg (hn p) le_rfl
    have ha := Finset.sum_nonneg aux
    have hc : 0 ≤ if p = 0 then f p else 0 := ite_nonneg (hn p) le_rfl
    have hd : 0 ≤ if m p then f p else 0 := ite_nonneg (hn p) le_rfl
    by_cases h₀ : p = 0
    · rw [ite_eq_left h₀]
      exact (le_add_of_nonneg_right hd).trans (le_add_of_nonneg_right ha)
    by_cases h₁ : m p
    · rw [ite_eq_left h₁]
      exact (le_add_of_nonneg_left hc).trans (le_add_of_nonneg_right ha)
    by_cases hp : 0 < f p
    · obtain ⟨k, hk, hkp⟩ := h p h₀ hp h₁
      have ha' := Finset.single_le_sum aux hk
      rw [ite_eq_left hkp] at ha'
      exact ha'.trans (le_add_of_nonneg_left (add_nonneg hc hd))
    · exact (le_of_not_gt hp).trans (add_nonneg (add_nonneg hc hd) ha)
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun p _ => le p)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
    ← Finset.sum_filter, Finset.sum_comm (s := Finset.univ) (t := A)] at hu
  have z : (Finset.univ.filter fun p : P => p = 0) = {0} := by ext; simp
  simp only [z, Finset.sum_singleton, hz, ← Finset.sum_filter] at hu
  linarith only [htot, hm, hb, hu]

theorem exists_good_of_estimates (data : ModeData s A J w low)
    (ht : 1 / 4 ≤ t) (ht' : t < 1 / 2) (hR : 0 ≤ R)
    (hX : 400 * R ≤ X) (hD : 1600 * R * s.card ≤ X ^ 2)
    (hsmall : 1664 * R * Real.exp (2 * X) ≤ 1 / 4)
    (hε : 0 ≤ ε) (hC : 0 < C) (h : ε * s.card = C)
    (htot : 3 ≤ (Fintype.card P : ℝ) * t ^ s.card) :
    ∃ p : P, p ≠ 0 ∧ 0 < weight φ t s p ∧ (smallCount φ t (40 * ε) s p : ℝ) ≤ 640 * C ∧
        ∀ k ∈ A, R < budget φ t s (w k) p := by
  obtain ⟨p, hp, hw, hm, hb⟩ := exists_outside (f := weight φ t s)
    (m := fun p => 640 * C < (smallCount φ t (40 * ε) s p : ℝ))
    (b := fun k p => budget φ t s (w k) p ≤ R) (weight_nonneg φ t s)
    (weight_zero φ t s) (htot.trans (mass_lower φ (by linarith) ht' s))
    (mass_many_small φ ht ht' s hε hC h) (badMass_sum φ data ht ht' hR hX hD hsmall)
  exact ⟨p, hp, hw, le_of_not_gt hm, fun k hk => lt_of_not_ge (hb k hk)⟩

end Twist.Lower
