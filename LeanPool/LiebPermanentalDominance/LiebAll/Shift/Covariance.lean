/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Shift.Average

/-! # Averaging the two shifts at the multiplier covariance -/

public section
namespace Lieb.Shift
open Real Finset Matrix MeasureTheory Lieb.Frame Response Phase
open scoped ComplexOrder

variable {n : ℕ} {V X : Mat n} {q : Fin n → ℝ}

/-- The correlated complex Gaussian sample scaled for the shifted comparison. -/
@[expose] noncomputable def sample (Y : Mat n) (t : ℝ) (z : Fin n → ℂ) :=
  (↑(√t):ℂ) • (Y *ᵥ z)

theorem sample_energy (Y : Mat n) {t : ℝ} (ht : 0 ≤ t) :
    Average (fun z => energy (sample Y t z)) (t*(Y*Yᴴ).trace.re) := by
  have h := Average.sum fun i => Average.squared (Y i) ht
  simp only [row_energy,← mul_sum,← Complex.re_sum] at h
  exact h

theorem projected (V Y : Mat n) (t : ℝ) (z : Fin n → ℂ) (i : Fin n) :
    (V *ᵥ sample Y t z) i = (↑(√t):ℂ)*((V*Y) i ⬝ᵥ z) := by
  rw [sample,mulVec_smul,mulVec_mulVec]
  rfl

theorem projected_energy (V Y : Mat n) (i : Fin n) :
    energy ((V*Y) i) = Frame.row V (Y*Yᴴ) i := by
  rw [row_energy,conjTranspose_mul,Frame.row]
  simp only [Matrix.mul_assoc]

namespace Setup

theorem L_pos (h : Setup V q) (i : Fin n) : 0 ≤ L (q i) := by
  unfold L
  have := h.pos i
  have : 0 ≤ 15/4-q i := by linarith [h.le i]
  unfold κ
  positivity

theorem averaged_first (h : Setup V q) (hc : Calibrated) (hX : X.PosSemidef) :
    κ*D^2 * mass (V * Vᴴ) q - a*X.trace.re +
      (∑ i, (ψ 0 (a*Frame.row V X i) - D*L (q i)*Δ (q i) (a*Frame.row V X i))) ≤
      log (V * Vᴴ).permanent.re := by
  obtain ⟨Y,rfl⟩ := gram_repr hX
  have ha : 0 ≤ a := by norm_num [a]
  have hz := Average.sum fun i => (Average.gain ((V*Y) i) ha (le_refl 0)).sub
    ((Average.loss ((V*Y) i) ha (h.pos i)).mul (D*L (q i)))
  simp only [projected_energy] at hz
  refine (sample_energy Y ha).bound hz fun z => ?_
  simpa only [projected] using h.first_shift hc (sample Y a z)

theorem averaged_second (h : Setup V q) (hc : Calibrated) (hX : X.PosSemidef) :
    κ * mass (V * Vᴴ) q - p*X.trace.re +
      (∑ i, ψ (L (q i)) (p*Frame.row V X i)) ≤ log (V * Vᴴ).permanent.re := by
  obtain ⟨Y,rfl⟩ := gram_repr hX
  have hp : 0 ≤ p := by norm_num [p]
  have hz := Average.sum fun i => Average.gain ((V*Y) i) hp (h.L_pos i)
  simp only [projected_energy] at hz
  refine (sample_energy Y hp).bound hz fun z => ?_
  simpa only [projected] using h.second_shift hc (sample Y p z)

end Setup
end Lieb.Shift
