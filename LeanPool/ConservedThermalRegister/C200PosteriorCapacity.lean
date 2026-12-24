/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200PosteriorExponential

/-! # Exponential approach of the original signed-report information rate to capacity -/

@[expose] public section

namespace C200.Physical
open U3 Finset Real Filter
open scoped ENNReal Topology
noncomputable section
/-- For every normalized integer rotor and actual K-report experiment, a_{K,d} ≤ β^K.
All spatial margins are those of the genuine thermal-charge law; no uniform margin assumed. -/
theorem integer_posterior_beta (w : ℤ → ℝ≥0∞) (hw : ∑' n, w n = 1) (K d : ℕ) :
    posteriorRate (chargeMass w d) K ≤ Real.sqrt (1 - (integerCapacity w) ^ 2) ^ K :=
  by
  let p := chargeMass w
  let C := integerCapacity w
  have pos (i) (x) : 0 ≤ p i x := ENNReal.toReal_nonneg
  have norm (i) : ∑ x, p i x = 1 := toReal_norm _ (integerCharge_norm w hw i)
  have proj (i) : pushLaw (p (i + 1)) (nativeDrop i) = p i :=
    by
    funext x;
    change pushLaw (fun z => (integerCharge w (i + 1) z).toReal) (nativeDrop i) x = _
    rw [← epush_real _ (integerCharge_norm w hw (i + 1)), integerCharge_drop w hw]; rfl
  have bd : BddBelow (Set.range (fun i => 1 - halfEquivocation i (p (i + 1)))) := by
    refine ⟨0, ?_⟩; rintro _ ⟨i, rfl⟩;
    exact sub_nonneg.mpr (equivocation_le_one _ _ (pos _) (norm _))
  have margins (i) : nativeMargins C i (p i) := by
    induction i with
    | zero => trivial
    | succ i ih =>
      refine ⟨?_, by simpa only [proj] using ih⟩
      have cap : C ≤ 1 - halfEquivocation i (p (i + 1)) := ciInf_le bd i
      rw [equivocation_eq] at cap
      linarith only [cap, bitIncrement_le_TV i (p (i + 1)) (pos _) (norm _)]
  have le :=
    native_origin_entropy_bound K d (p d) (pos d) (norm d) (integer_spatial_limit w hw).1
      (margins d)
  by_cases hd : d = 0
  · simp [hd, posteriorRate]
  · unfold posteriorRate; rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hd)]
    simpa only [mul_comm] using le
/-- The finite-d capacity deficit cannot exceed the previous normalized posterior entropy.
This sharper uniform K estimate can be passed to any verified fixed-K spatial limit. -/
theorem integer_deficit_beta (w : ℤ → ℝ≥0∞) (hw : ∑' n, w n = 1) (K d : ℕ) (hd : 0 < d) :
    ceilRate (chargeMass w d) - siteRate (chargeMass w d) K ≤
      Real.sqrt (1 - (integerCapacity w) ^ 2) ^ K :=
  by
  let p := chargeMass w d
  rw [(finite_deficit p (toReal_norm _ (integerCharge_norm w hw d)) hd K).2]
  exact
    (sub_le_self _ (posterior_nonneg p (fun _ => ENNReal.toReal_nonneg) _)).trans
      (integer_posterior_beta w hw K d)
/-- For a measured native fixed-K spatial rate c, the original capacity gap is at most β^K. -/
theorem capacity_deficit_beta (w : ℤ → ℝ≥0∞) (hw : ∑' n, w n = 1) (K : ℕ) {c : ℝ}
    (lim : Tendsto (fun d => siteRate (chargeMass w d) K) atTop (𝓝 c)) :
    integerCapacity w - c ≤ Real.sqrt (1 - (integerCapacity w) ^ 2) ^ K :=
  by
  have cap : Tendsto (fun d => ceilRate (chargeMass w d)) atTop (𝓝 (integerCapacity w)) := by
    simpa only [sub_sub_cancel, ceilRate] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (integer_spatial_limit w hw).2
  apply le_of_tendsto (cap.sub lim)
  filter_upwards [eventually_gt_atTop 0] with d hd; exact integer_deficit_beta w hw K d hd
end
end C200.Physical
