/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.PhysicalCellObservations
public import LeanPool.WeightedClockIdentifiability.StarGreenBlock

/-! Positive common clock scaling preserves every actual stationary sensor
reading and supplies the source return-clock normalization. Chart and transfer
invariance, and the full modulo-clock inverse, remain separate. -/

@[expose] public section

namespace CXS6106n.CommonClockObservations
open Matrix CXS61 PhysicalResponse PositiveResponse
open PhysicalCellObservations StarGreenBlock
noncomputable section
variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
theorem rateGenerator_scaled (src dst : E → Fin (n + 1)) (f r : E → ℝ) (c : ℝ) :
    rateGenerator src dst (fun e => c*f e) (fun e => c*r e) =
      c • rateGenerator src dst f r := by
  have hv : edgeRateTranspose src dst (fun e => c*f e) (fun e => c*r e) =
      c • edgeRateTranspose src dst f r := by
    ext e i
    simp only [edgeRateTranspose,Matrix.smul_apply,smul_eq_mul]
    ring
  simp only [rateGenerator,hv,Matrix.mul_smul]

theorem positive_generator_scaled (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hL : IsPositiveSensorGenerator L) (c : ℝ) (hc : 0 < c) :
    IsPositiveSensorGenerator (c • L) := by
  refine ⟨?_,?_,?_⟩
  · intro j
    simp only [Matrix.smul_apply,smul_eq_mul,←Finset.mul_sum,hL.1,mul_zero]
  · intro i j hij
    exact mul_nonpos_of_nonneg_of_nonpos hc.le (hL.2.1 i j hij)
  · intro i
    exact ⟨mul_neg_of_pos_of_neg hc (hL.2.2 i).1,
      mul_neg_of_pos_of_neg hc (hL.2.2 i).2⟩

theorem positiveLaw_scaled (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hL : IsPositiveSensorGenerator L) (c : ℝ) (hc : 0 < c) :
    positiveLaw (c • L) = positiveLaw L := by
  have hp := positiveLaw_stationary_unique L hL
  have hp' := positiveLaw_stationary_unique (c • L) (positive_generator_scaled L hL c hc)
  apply (hp'.2.2 (positiveLaw L) ?_).symm
  refine ⟨?_,hp.1.2⟩
  rw [Matrix.smul_mulVec,hp.1.1,smul_zero]

omit [DecidableEq E] in
/-- Every positive barrier setting, including all unobserved controls, has
exactly the same diluted stationary reading after a common clock change. -/
theorem clock_preserves_reading (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e)
    (hsupport : ∀ i : Fin n, ∃ e,
      (src e = 0 ∧ dst e = i.succ) ∨ (src e = i.succ ∧ dst e = 0))
    (θ c : ℝ) (hc : 0 < c) (s : E → ℝ) (hs : ∀ e, 0 < barrier s e) :
    reading src dst (fun e => c*f e) (fun e => c*r e) θ s =
      reading src dst f r θ s := by
  classical
  have hL := rateGenerator_positive_sensor src dst
    (fun e => barrier s e*f e) (fun e => barrier s e*r e)
    (fun e => mul_pos (hs e) (hf e)) (fun e => mul_pos (hs e) (hr e)) hsupport
  have hcf : (fun e => barrier s e*(c*f e)) = fun e => c*(barrier s e*f e) := by
    funext e; ring
  have hcr : (fun e => barrier s e*(c*r e)) = fun e => c*(barrier s e*r e) := by
    funext e; ring
  unfold reading
  rw [hcf,hcr,rateGenerator_scaled,positiveLaw_scaled _ hL c hc]

omit [DecidableEq E] in
/-- Every positive simple-star model admits a same-data representative with
one specified sensor return rate equal to one. No clock identification is
claimed: this verifies the normalization operation itself. -/
theorem normalized_representative (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e)
    (star : RootStar src dst) (root : Fin n) (θ : ℝ) :
    ∃ f' r' : E → ℝ, (∀ e, 0 < f' e) ∧ (∀ e, 0 < r' e) ∧
      returns (rateGenerator src dst f' r') root = 1 ∧
      ∀ s, (∀ e, 0 < barrier s e) → reading src dst f' r' θ s =
        reading src dst f r θ s := by
  classical
  let c := (r (star.edge root))⁻¹
  have hc : 0 < c := inv_pos.mpr (hr _)
  refine ⟨(fun e => c*f e),(fun e => c*r e),
    (fun e => mul_pos hc (hf e)),(fun e => mul_pos hc (hr e)),?_,?_⟩
  · rw [actual_returns src dst _ _ star]
    exact inv_mul_cancel₀ (ne_of_gt (hr _))
  · intro s hs
    exact clock_preserves_reading src dst f r hf hr
      (fun i => ⟨star.edge i, Or.inl ⟨star.src_root i,star.dst_hidden i⟩⟩) θ c hc s hs

end
end CXS6106n.CommonClockObservations
