/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.RawConverse

/-! # Diagonal Bound -/

@[expose] public section
namespace C200.Physical
open Finset U3
open scoped ENNReal
noncomputable section

/-- Shift every old read row at spatial site i by the same hidden address bit. -/
def bitMatrix {d : ℕ} (K : ℕ) (b : Fin d → Bool) : Fin d → Fin K → ℤ := fun i _ => bit (b i)

/-- Exact positive disintegration into bases and shared bits on all d columns,
using the countable, not a finite or rational, raw law. -/
theorem splitColumns_expect {K d : ℕ} (f t : (Fin K → ℤ) → ℝ≥0∞)
    (ok : ∀ v, t (v - 1) + t v ≤ f v) (H : (Fin d → Fin K → ℤ) → ℝ≥0∞) :
    (∑' X, (∏ i, f (X i)) * H X) =
    ∑' X, ∑ b : Fin d → Bool, (∏ i, edgeSplit f t (X i) (b i)) * H (X + bitMatrix K b) := by
  classical
  have pt (X : Fin d → Fin K → ℤ) :
      (∏ i, f (X i)) * H X = ∑' b : Fin d → Bool,
        (∏ i, edgeSplit f t ((X - bitMatrix K b) i) (b i)) * H X := by
    rw [tsum_fintype, ←sum_mul]; congr 1
    simp_rw [reconstruct_col f t ok (X _)]
    rw [Fintype.prod_sum]; rfl
  simp_rw [pt]
  have cv (X : Fin d → Fin K → ℤ) : (∑ b : Fin d → Bool, (∏ i,
    edgeSplit f t (X i) (b i)) * H (X + bitMatrix K b)) =
      ∑' b : Fin d → Bool, (∏ i, edgeSplit f t (X i) (b i)) * H (X + bitMatrix K b) :=
        (tsum_fintype _).symm
  simp only [cv]
  rw [tsum_comm]
  conv_rhs => rw [tsum_comm]
  apply tsum_congr; intro b
  rw [← (Equiv.addRight (bitMatrix K b)).tsum_eq
    (fun X => (∏ i, edgeSplit f t ((X - bitMatrix K b) i) (b i)) * H X)]
  simp

/-- Under a uniform origin, adding any full shared bit word to all K rows is one
translation of the unknown charge. The decision input depends on the base and the
translated origin, not on the hidden word b. -/
theorem shared_origin_shift {K d : ℕ} (D : (Fin K → G d) → G d → ℝ≥0∞)
    (X : Fin d → Fin K → ℤ) (b : Fin d → Bool) :
    (∑ g, D (cleanY (X + bitMatrix K b) g) g) = ∑ h, D (cleanY X h) (h + addr b) := by
  rw [← Equiv.sum_comp (Equiv.addRight (addr b)) (fun g => D (cleanY (X + bitMatrix K b) g) g)]
  apply sum_congr rfl; intro h _
  change D (rawY X b (h + addr b)) (h + addr b) = _
  rw [shared_write]

/-- For any nonnegative randomized subprobability decision and every fixed base, an
injective full address is the only information used in bounding its conditional score. -/
theorem fixed_base_peak {K d : ℕ} (f t : (Fin K → ℤ) → ℝ≥0∞) (hf : ∀ v, f v ≠ ∞)
    (ok : ∀ v, t (v - 1) + t v ≤ f v) (X : Fin d → Fin K → ℤ)
    (D : (Fin K → G d) → G d → ℝ≥0∞) (hn : ∀ y, ∑ g, D y g ≤ 1) :
    (∑ b : Fin d → Bool, (∏ i, edgeSplit f t (X i) (b i)) * (∑ g,
      D (cleanY (X + bitMatrix K b) g) g)) ≤
      (∏ i, (f (X i) - t (X i - 1))) * (Fintype.card (G d) : ℝ≥0∞) := by
  classical
  simp_rw [shared_origin_shift]
  let M := ∏ i, (f (X i) - t (X i - 1))
  have row (b : Fin d → Bool) : (∏ i, edgeSplit f t (X i) (b i)) ≤ M :=
    Finset.prod_le_prod (fun i _ => edgeSplit_le f t hf ok _ _)
  calc
    _ ≤ ∑ b : Fin d → Bool, M * (∑ h, D (cleanY X h) (h + addr b)) :=
      sum_le_sum (fun b _ => mul_le_mul_left (row b) _)
    _ = M * (∑ h, ∑ b : Fin d → Bool, D (cleanY X h) (h + addr b)) := by rw [←mul_sum, sum_comm]
    _ ≤ M * (∑ _h : G d, (1 : ℝ≥0∞)) := by
      apply mul_le_mul_right
      apply sum_le_sum; intro h _
      exact le_trans (le_of_eq (((Equiv.addLeft h).bijective.comp (addr_bijective d)).sum_comp (D
        (cleanY X h)))) (hn _)
    _ = _ := by simp [M]

/-- Exact converse for every admissible countable diagonal matching and every
randomized decision. This is the full signed-report success numerator; uniform
normalization divides both sides by the cardinality of the native charge group. -/
theorem raw_origin_converse {K d : ℕ} (f t : (Fin K → ℤ) → ℝ≥0∞)
    (fnorm : ∑' v, f v = 1) (ok : ∀ v, t (v - 1) + t v ≤ f v)
    (D : (Fin K → G d) → G d → ℝ≥0∞) (hn : ∀ y, ∑ g, D y g ≤ 1) :
    (∑' X : Fin d → Fin K → ℤ, (∏ i, f (X i)) * (∑ g, D (cleanY X g) g)) ≤
      (1 - (∑' v, t v)) ^ d * (Fintype.card (G d) : ℝ≥0∞) := by
  classical
  have hf (v) : f v ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (by
    rw [←fnorm]; exact le_tsum f v)
  rw [splitColumns_expect f t ok (fun X => ∑ g, D (cleanY X g) g)]
  calc
    _ ≤ ∑' X : Fin d → Fin K → ℤ, (∏ i, (f (X i) - t (X i - 1))) * (Fintype.card (G d) : ℝ≥0∞) :=
      tsum_le_tsum (fun X => fixed_base_peak f t hf ok X D hn)
    _ = _ := by
      rw [ENNReal.tsum_mul_right, product_tsum d (fun _ (v : Fin K → ℤ) => f v - t (v - 1))]
      simp only [column_peak_mass f t fnorm ok, prod_const, card_univ, Fintype.card_fin]

end
end C200.Physical
