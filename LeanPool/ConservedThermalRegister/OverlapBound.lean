/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.IntegerConverse
public import LeanPool.ConservedThermalRegister.SpatialLimit

/-! # Overlap Bound -/

@[expose] public section
namespace C200.Physical
open Finset U3
open scoped ENNReal
noncomputable section

/-- One-site unit-translate overlap on the entire integer lattice. -/
def latticeOverlap (w : ℤ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' n, min (w n) (w (n + 1))

/-- A simultaneous one-step diagonal edge in all K reads has a concrete
feasible product weight; the two ends are not treated as independent candidates. -/
def productEdge (w : ℤ → ℝ≥0∞) (K : ℕ) (v : Fin K → ℤ) : ℝ≥0∞ :=
  (∏ k, min (w (v k)) (w (v k + 1))) / 2

/-- Feasibility of the overlap-product matching follows at both endpoints
even for nonsymmetric and full-support site distributions. -/
theorem productEdge_feasible (w : ℤ → ℝ≥0∞) (K : ℕ) (v : Fin K → ℤ) :
    productEdge w K (v - 1) + productEdge w K v ≤ colMass w K v :=
  by
  have left : (∏ k, min (w ((v - 1) k)) (w ((v - 1) k + 1))) ≤ colMass w K v :=
    by
    apply Finset.prod_le_prod; intro k _
    change min (w (v k - 1)) (w (v k - 1 + 1)) ≤ w (v k)
    rw [sub_add_cancel]; exact min_le_right _ _
  have right : (∏ k, min (w (v k)) (w (v k + 1))) ≤ colMass w K v :=
    Finset.prod_le_prod (fun k _ => min_le_left _ _)
  exact
    (add_le_add (ENNReal.div_le_div_right left 2) (ENNReal.div_le_div_right right 2)).trans_eq
      (ENNReal.add_halves _)

/-- The total matched column edge weight is exactly half the Kth power of the
original one-coordinate overlap, with no discarded tails. -/
theorem productEdge_mass (w : ℤ → ℝ≥0∞) (K : ℕ) :
    ∑' v, productEdge w K v = (latticeOverlap w) ^ K / 2 :=
  by
  unfold productEdge; simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
  rw [product_tsum K (fun _ n => min (w n) (w (n + 1)))]
  simp [latticeOverlap]

/-- A normalized full-support law has strictly positive original-site overlap
(already the pair of neighbors zero and one suffices). -/
theorem overlap_range (w : ℤ → ℝ≥0∞) (hw : ∑' n, w n = 1) (hw0 : 0 < w 0) (hw1 : 0 < w 1) :
    0 < (latticeOverlap w).toReal ∧ (latticeOverlap w).toReal ≤ 1 :=
  by
  have le : latticeOverlap w ≤ 1 := by
    rw [← hw]
    exact tsum_le_tsum (fun n => min_le_left (w n) _)
  have low : min (w 0) (w 1) ≤ latticeOverlap w := by
    simpa only [latticeOverlap, zero_add] using
      (le_tsum (fun n : ℤ => min (w n) (w (n + 1))) 0)
  exact
    ⟨ENNReal.toReal_pos_iff.mpr ⟨(lt_min hw0 hw1).trans_le low, le.trans_lt (by simp)⟩, by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top le⟩

/-- The K-reads whole-origin obstruction in the same native signed charge experiment
as the decoder: all admissible randomized rules obey this bound, not merely an ML rule. -/
theorem integer_origin_overlap_converse (w : ℤ → ℝ≥0∞) (hw : ∑' n, w n = 1) (d K : ℕ)
    (D : (Fin K → G d) → G d → ℝ≥0∞) (hn : ∀ y, ∑ g, D y g ≤ 1) :
    experiment K (chargeMass w d) (fun g y => (D y g).toReal) ≤
      (1 - (latticeOverlap w).toReal ^ K / 2) ^ d :=
  by
  have le : latticeOverlap w ≤ 1 := by
    rw [← hw]
    exact tsum_le_tsum (fun n => min_le_left (w n) _)
  have powle := pow_le_pow_left' le K
  rw [one_pow] at powle
  have sub : latticeOverlap w ^ K / 2 ≤ 1 := ENNReal.half_le_self.trans powle
  have h := matching_converse w hw d K (productEdge w K) (productEdge_feasible w K) D hn
  simpa only [productEdge_mass, ENNReal.toReal_sub_of_le sub ENNReal.one_ne_top,
    ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_one, ENNReal.toReal_ofNat] using h

/-- Geometric accuracy rearrangement from U3's finite-origin donor, applied here
to the normalized full-integer overlap rather than a biased finite witness. -/
theorem origin_geometric {x ε : ℝ} (hx : 0 ≤ x) (hX : x ≤ 1) (he : ε ≤ 1 / 2) (d : ℕ)
    (h : 1 - ε ≤ (1 - x) ^ d) : (d : ℝ) * x ≤ 2 * ε :=
  by
  have a := one_add_mul_le_pow (show -2 ≤ x by linarith) d
  have b := mul_le_mul_of_nonneg_left a (pow_nonneg (sub_nonneg.mpr hX) d)
  rw [← mul_pow] at b
  have c : ((1 - x) * (1 + x)) ^ d ≤ (1 : ℝ) ^ d :=
    pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hX) (by linarith))
      (by nlinarith [sq_nonneg x]) _
  have dx : 0 ≤ (d : ℝ) * x := mul_nonneg (Nat.cast_nonneg _) hx
  have n :=
    (mul_le_mul_of_nonneg_right h (show 0 ≤ 1 + (d : ℝ) * x by linarith)).trans (b.trans c)
  rw [one_pow] at n
  nlinarith [mul_nonneg dx (show 0 ≤ 1 / 2 - ε by linarith)]

/-- Any randomized estimator at error ε≤1/2 necessarily has d·σ^K≤4ε,
with σ computed from the actual law on ℤ and no hidden constant or cutoff. -/
theorem integer_origin_necessary (w : ℤ → ℝ≥0∞) (hw : ∑' n, w n = 1) (d K : ℕ)
    (D : (Fin K → G d) → G d → ℝ≥0∞) (hn : ∀ y, ∑ g, D y g ≤ 1) {ε : ℝ} (he : ε ≤ 1 / 2)
    (ok : 1 - ε ≤ experiment K (chargeMass w d) (fun g y => (D y g).toReal)) :
    (d : ℝ) * (latticeOverlap w).toReal ^ K ≤ 4 * ε :=
  by
  have le : latticeOverlap w ≤ 1 := by
    rw [← hw]
    exact tsum_le_tsum (fun n => min_le_left (w n) _)
  have rle : (latticeOverlap w).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top le
  have rpow : (latticeOverlap w).toReal ^ K ≤ (1 : ℝ) ^ K :=
    pow_le_pow_left₀ ENNReal.toReal_nonneg rle K
  rw [one_pow] at rpow
  have h :=
    origin_geometric (x := (latticeOverlap w).toReal ^ K / 2) (by positivity) (by linarith) he
      d (ok.trans (integer_origin_overlap_converse w hw d K D hn))
  linarith

end
end C200.Physical
