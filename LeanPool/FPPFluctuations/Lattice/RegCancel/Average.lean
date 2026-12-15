/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Data.Int.Interval
import Mathlib.Probability.Moments.Variance

/-! Boundary terms in column sums and integrals over rare exceptional events. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

private theorem regCancel_sum_Ico_split (f : ℤ → ℝ) {a b c : ℤ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ i ∈ Finset.Ico a c, f i) =
      (∑ i ∈ Finset.Ico a b, f i) + ∑ i ∈ Finset.Ico b c, f i := by
  have he : Finset.Ico a c = Finset.Ico a b ∪ Finset.Ico b c := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_union]
    omega
  rw [he, Finset.sum_union]
  rw [Finset.disjoint_left]
  simp only [Finset.mem_Ico]
  omega

/-- After a shift by s, only the two end intervals contribute to the sum of differences. -/
theorem regCancel_sum_shift_le (f : ℤ → ℝ) {a b s : ℤ} {B : ℝ}
    (hab : a ≤ b) (hs : 0 ≤ s) (h : ∀ i, a - s ≤ i → i < b → |f i| ≤ B) :
    (∑ i ∈ Finset.Ico a b, (f i - f (i - s))) ≤ 2 * (s : ℝ) * B := by
  have hshift : (∑ i ∈ Finset.Ico a b, f (i - s)) = ∑ i ∈ Finset.Ico (a - s) (b - s), f i := by
    apply Finset.sum_bij (fun i _ => i - s)
    · intro i hi
      obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hi
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro i _ j _ he
      omega
    · intro j hj
      obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hj
      exact ⟨j + s, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intros
      rfl
  have h₁ := regCancel_sum_Ico_split f (show a - s ≤ a by omega) hab
  have h₂ := regCancel_sum_Ico_split f (show a - s ≤ b - s by omega) (show b - s ≤ b by omega)
  rw [Finset.sum_sub_distrib, hshift]
  have hcast : ((s.toNat : ℕ) : ℝ) = s := by exact_mod_cast Int.toNat_of_nonneg hs
  have hleft : (∑ i ∈ Finset.Ico (a - s) a, -f i) ≤ s * B := by
    have hh : (Finset.Ico (a - s) a).card = s.toNat := by rw [Int.card_Ico]; congr 1; omega
    calc
      _ ≤ ∑ _i ∈ Finset.Ico (a - s) a, B := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hi
        exact (neg_le_abs _).trans (h i hl (hu.trans_le hab))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hh, hcast]
  have hright : (∑ i ∈ Finset.Ico (b - s) b, f i) ≤ s * B := by
    have hh : (Finset.Ico (b - s) b).card = s.toNat := by rw [Int.card_Ico]; congr 1; omega
    calc
      _ ≤ ∑ _i ∈ Finset.Ico (b - s) b, B := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hi
        exact (le_abs_self _).trans (h i (by omega) hu)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hh, hcast]
  rw [Finset.sum_neg_distrib] at hleft
  linarith only [h₁, h₂, hleft, hright]

/-- Cauchy–Schwarz bounds the integral on an exceptional event. -/
theorem regCancel_abs_setIntegral_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} {S : Set Ω} (hS : MeasurableSet S)
    (hi : Integrable X P) (h₂ : Integrable (fun ω => X ω ^ 2) P) :
    |∫ ω in S, X ω ∂P| ≤ Real.sqrt (∫ ω, X ω ^ 2 ∂P) * Real.sqrt (P.real S) := by
  let Y : Ω → ℝ := S.indicator (fun _ => 1)
  have hY : Measurable Y := measurable_const.indicator hS
  have hY₂ : (fun ω => Y ω ^ 2) = Y := by
    ext ω
    by_cases h : ω ∈ S <;> simp [Y, h]
  have hXp : MemLp (fun ω => |X ω|) 2 P := by
    apply (memLp_two_iff_integrable_sq (by simpa only [Real.norm_eq_abs] using
      hi.norm.aestronglyMeasurable)).mpr
    simpa only [Real.norm_eq_abs, sq_abs] using h₂
  have hYp : MemLp Y 2 P := (memLp_two_iff_integrable_sq hY.aestronglyMeasurable).mpr
    (hY₂.symm ▸ (integrable_const (1 : ℝ)).indicator hS)
  have hpq : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hY₀ : ∀ ω, 0 ≤ Y ω := fun ω => indicator_nonneg (fun _ _ => zero_le_one) ω
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (ae_of_all _ fun ω => abs_nonneg (X ω)) (ae_of_all _ hY₀)
    (by simpa only [ENNReal.ofReal_ofNat] using hXp) (by simpa only [ENNReal.ofReal_ofNat] using
      hYp)
  rw [show (fun ω => |X ω| * Y ω) = S.indicator (fun ω => |X ω|) by
    ext ω
    by_cases h : ω ∈ S <;> simp [Y, h], integral_indicator hS] at hh
  simp only [Real.rpow_ofNat, sq_abs, ← Real.sqrt_eq_rpow] at hh
  rw [hY₂] at hh
  have he : (∫ ω, Y ω ∂P) = P.real S := integral_indicator_one hS
  rw [he] at hh
  have hnorm : |∫ ω in S, X ω ∂P| ≤ ∫ ω in S, |X ω| ∂P := by
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ := P.restrict S) (f := X))
  exact hnorm.trans hh

end FPPLattice
