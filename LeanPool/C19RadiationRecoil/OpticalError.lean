/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanRadiationPressureDerivation. -/
module

public import LeanPool.C19RadiationRecoil.Transport

/-! # A transverse-field error bound for the live material-current readout -/

@[expose] public section
namespace RadiationPressure.Wide

open LeanDirac LeanGauge.Matter
open scoped BigOperators
noncomputable section

variable {S E : Type}

/-- Axial component of the regulator for a diagnostic on the current layer. -/
def axialPart (u : C3) : C3 := fun i => if i = 2 then u i else 0

/-- State used only in the comparison current. The complete state advances
before this readout separates its regulator components. -/
def axialReading (q : State S) : State S := ⟨q.psi, fun i => axialPart (q.chi i)⟩

/-- Change in the area readout due to the actual transverse regulator. -/
def transverseArea (q : State S) (k : Fin 3) (i : S) : ℂ :=
  wedge (q.chi i - axialPart (q.chi i)) (q.psi i) k

theorem area_components (q : State S) (k : Fin 3) (i : S) :
    LeanGauge.area q k i = LeanGauge.area (axialReading q) k i + transverseArea q k i := by
  fin_cases k <;> simp [LeanGauge.area, axialReading, transverseArea, wedge] <;> ring

private theorem cross_add_left (a b c : ℂ) : cross (a + b) c = cross a c + cross b c := by
  simp [cross, add_mul, Complex.add_im]

private theorem cross_add_right (a b c : ℂ) : cross a (b + c) = cross a b + cross a c := by
  simp [cross, mul_add, Complex.add_im]

private theorem abs_cross (a b : ℂ) : |cross a b| ≤ ‖a‖ * ‖b‖ := by
  have e := Complex.abs_im_le_norm (star a * b)
  simpa [cross, norm_mul] using e

/-- Mixed axial and transverse area terms both contribute to the optical
error in the phase-charge bond readout. -/
def pairingError (a b u v : ℂ) : ℝ :=
  ‖a‖ * ‖v‖ + ‖u‖ * ‖b‖ + ‖u‖ * ‖v‖

theorem pairing_error (a b u v : ℂ) :
    |cross (a + u) (b + v) - cross a b| ≤ pairingError a b u v := by
  simp only [cross_add_left, cross_add_right, pairingError]
  have e : cross a b + cross u b + (cross a v + cross u v) - cross a b =
      (cross a v + cross u b) + cross u v := by ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (abs_cross _ _) (abs_cross _ _))) (abs_cross _ _))

/-- Upper bound on the change of one native charge current when retaining the
axial regulator readout only. The actual matter and the actual axial field
are the same in both terms of this comparison. -/
def bondError (q : State S) (e : Bond S) : ℝ :=
  |e.weight / 19 ^ 2| * ∑ k : Fin 3,
    pairingError (LeanGauge.area (axialReading q) k e.source)
      (LeanGauge.area (axialReading q) k e.target)
      (transverseArea q k e.source) (transverseArea q k e.target)

theorem bond_error (q : State S) (e : Bond S) :
    |flux q e - flux (axialReading q) e| ≤ bondError q e := by
  unfold flux bondError
  rw [← mul_sub, abs_mul, abs_neg, ← Finset.sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    |∑ k : Fin 3, (cross (LeanGauge.area q k e.source) (LeanGauge.area q k e.target) -
        cross (LeanGauge.area (axialReading q) k e.source)
          (LeanGauge.area (axialReading q) k e.target))| ≤
      ∑ k : Fin 3, |cross (LeanGauge.area q k e.source) (LeanGauge.area q k e.target) -
        cross (LeanGauge.area (axialReading q) k e.source)
          (LeanGauge.area (axialReading q) k e.target)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k _
      nth_rw 1 [area_components q k e.source, area_components q k e.target]
      exact pairing_error _ _ _ _

variable [Fintype E]

/-- Bound the optical contribution to a charge moment by summing the absolute
chart distance of each bond against its transverse-area bound. -/
def transferError (x : S → ℝ) (b : E → Bond S) (q : State S) : ℝ :=
  ∑ e, |x (b e).target - x (b e).source| * bondError q (b e)

theorem transfer_error (x : S → ℝ) (b : E → Bond S) (q : State S) :
    |chargeTransfer x b q - chargeTransfer x b (axialReading q)| ≤ transferError x b q := by
  simp only [chargeTransfer, transferError, ← Finset.sum_sub_distrib, ← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (bond_error q (b e)) (abs_nonneg _)

variable [Fintype S]

/-- A sufficient late-window sign test. An axial current margin greater than
the cumulative optical error forces positive displacement in the live state. -/
theorem late_drift_of_margin (h : ℝ) (hh : h ≠ 0) (x : S → ℝ) (b : E → Bond S)
    (p q : State S) (start count : ℕ)
    (margin : let L := layers (LeanGauge.advance h b) p q
      ∑ k ∈ Finset.range count, transferError x b (L (start + k)).2 <
        ∑ k ∈ Finset.range count, chargeTransfer x b (axialReading (L (start + k)).2)) :
    let L := layers (LeanGauge.advance h b) p q
    0 < chargeMoment h x (L (start + count)).1 (L (start + count)).2 -
      chargeMoment h x (L start).1 (L start).2 := by
  let L := layers (LeanGauge.advance h b) p q
  have total :
      ∑ k ∈ Finset.range count,
        (chargeTransfer x b (axialReading (L (start + k)).2) -
          transferError x b (L (start + k)).2) ≤
      ∑ k ∈ Finset.range count, chargeTransfer x b (L (start + k)).2 := by
    apply Finset.sum_le_sum
    intro k _
    have e := (abs_le.mp (transfer_error x b (L (start + k)).2)).1
    linarith
  rw [Finset.sum_sub_distrib] at total
  have positive : 0 < ∑ k ∈ Finset.range count, chargeTransfer x b (L (start + k)).2 := by
    dsimp only at margin
    linarith
  dsimp only
  rw [moment_window h hh x b p q start count]
  exact mul_pos (sq_pos_of_ne_zero hh) positive

end
end RadiationPressure.Wide
