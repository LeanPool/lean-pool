/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.Ext
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! C182 Draft 1, the subspace step preceding min–max in the proof of the
directional-rank theorem. The common exterior approximation is a premise.
The actual normalized synthesis trial preserves the dimension of the supplied
common space, and the Rayleigh bound holds on its whole range. -/

@[expose] public section


noncomputable section

namespace U22V

open scoped BigOperators
open WithLp

variable {I K : Type*} [Fintype I] [Fintype K]
variable {E F : Type*} [AddCommGroup E] [Module ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {H : I → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℂ (H i)]

/-- Multiplication of a common exterior field by one vector of tag coordinates. -/
def exteriorTagged (u : EuclideanSpace ℂ K) (w : F) : PiLp 2 (fun _ : K => F) :=
  toLp 2 (fun j => u j • w)

theorem exteriorTagged_norm (u : EuclideanSpace ℂ K) (w : F) :
    ‖exteriorTagged u w‖ = ‖u‖ * ‖w‖ := by
  have h : ‖exteriorTagged u w‖ ^ 2 = (‖u‖ * ‖w‖) ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, exteriorTagged, norm_smul, mul_pow]
    rw [Finset.sum_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp h

omit [Fintype K] in
private theorem exteriorTagged_split (u : EuclideanSpace ℂ K) (v w : F) :
    exteriorTagged u (v + w) = exteriorTagged u v + exteriorTagged u w := by
  ext j
  simp [exteriorTagged, PiLp.add_apply, smul_add]

private def exteriorTaggedLeft (w : F) : EuclideanSpace ℂ K →ₗ[ℂ] PiLp 2 (fun _ : K => F) where
  toFun u := exteriorTagged u w
  map_add' u v := by ext j; simp [exteriorTagged, PiLp.add_apply, add_smul]
  map_smul' c u := by ext j; simp [exteriorTagged, PiLp.smul_apply, smul_smul]

omit [Fintype K] in
private theorem exteriorTagged_smul (u : EuclideanSpace ℂ K) (c : ℂ) (w : F) :
    exteriorTagged u (c • w) = exteriorTagged (c • u) w := by
  ext j
  simp [exteriorTagged, PiLp.smul_apply, smul_smul, mul_comm]

private def commonModeTrialMap (J : ∀ i, E →ₗ[ℂ] H i) (b : I → ℂ) :
    E →ₗ[ℂ] PiLp 2 H where
  toFun v := toLp 2 (fun i => b i • J i v)
  map_add' v w := by ext i; simp [PiLp.add_apply, smul_add]
  map_smul' c v := by ext i; simp [PiLp.smul_apply, smul_smul, mul_comm]

/-- For the normalized block synthesis, construct the actual trial image from
the common-target maps. A common space of dimension N yields N independent
trial vectors with the same uniform norm bound, without a conclusion about
the spectral min–max step. -/
theorem normalized_exterior_trial_range
    (T : E →ₗ[ℂ] F) (hT : Function.Injective T)
    (J : ∀ i, E →ₗ[ℂ] H i) (W : ∀ i, H i →ₗ[ℂ] F)
    (hW : ∀ i x, ‖W i x‖ = ‖x‖) (tags : I → EuclideanSpace ℂ K)
    (htags : ∀ i, ‖tags i‖ = 1) (b : I → ℂ) (hb : ∑ i, ‖b i‖ ^ 2 = 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hεone : ε < 1)
    (close : ∀ i v, ‖W i (J i v) - T v‖ ≤ ε * ‖T v‖) :
    ∃ (Q : E →ₗ[ℂ] PiLp 2 H),
      Function.Injective Q ∧ Module.finrank ℂ Q.range = Module.finrank ℂ E ∧
      ∀ h ∈ Q.range,
        ‖∑ i, exteriorTagged (tags i) (W i (h i))‖ ≤
          (‖∑ i, b i • tags i‖ + Real.sqrt (Fintype.card I) * ε) / (1 - ε) * ‖h‖ := by
  classical
  let Q := commonModeTrialMap J b
  have hQ (v : E) (i : I) : Q v i = b i • J i v := rfl
  have hfloor (v : E) (i : I) : (1 - ε) * ‖T v‖ ≤ ‖J i v‖ := by
    have a := norm_add_le (T v - W i (J i v)) (W i (J i v))
    rw [sub_add_cancel, norm_sub_rev, hW] at a
    linarith only [a, close i v]
  have hlower (v : E) : (1 - ε) * ‖T v‖ ≤ ‖Q v‖ := by
    apply (sq_le_sq₀ (by positivity : 0 ≤ (1 - ε) * ‖T v‖) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [hQ, norm_smul]
    calc
      ((1 - ε) * ‖T v‖) ^ 2 =
          ∑ i, ‖b i‖ ^ 2 * (((1 - ε) * ‖T v‖) ^ 2) := by
        rw [← Finset.sum_mul, hb, one_mul]
      _ ≤ ∑ i, ‖b i‖ ^ 2 * ‖J i v‖ ^ 2 := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left
          ((sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr (hfloor v i))
          (sq_nonneg _)
      _ = _ := by simp only [mul_pow]
  have hinj : Function.Injective Q := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro v hv
    have h0 : Q v = 0 := LinearMap.mem_ker.mp hv
    have hz := hlower v
    rw [h0, norm_zero] at hz
    have hn : ‖T v‖ = 0 := by
      apply le_antisymm _ (norm_nonneg _)
      exact nonpos_of_mul_nonpos_right hz (sub_pos.mpr hεone)
    exact hT (by simpa using norm_eq_zero.mp hn)
  have hb1 : ∑ i, ‖b i‖ ≤ Real.sqrt (Fintype.card I) := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖b i‖) (fun _ : I => (1 : ℝ))
    simp [hb] at hh
    apply (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rwa [Real.sq_sqrt (by positivity)]
  refine ⟨Q, hinj, LinearMap.finrank_range_of_inj hinj, ?_⟩
  rintro h ⟨v, rfl⟩
  let r (i : I) := exteriorTagged (tags i) (b i • (W i (J i v) - T v))
  let c := exteriorTaggedLeft (K := K) (T v)
  have hsplit :
      (∑ i, exteriorTagged (tags i) (W i ((Q v) i))) =
        (∑ i, r i) + c (∑ i, b i • tags i) := by
    rw [map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = r i + exteriorTagged (b i • tags i) (T v)
    rw [hQ, map_smul, ← exteriorTagged_smul, ← exteriorTagged_split, ← smul_add, sub_add_cancel]
  have hrest : ‖∑ i, r i‖ ≤ Real.sqrt (Fintype.card I) * ε * ‖T v‖ := by
    calc
      ‖∑ i, r i‖ ≤ ∑ i, ‖r i‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖b i‖ * (ε * ‖T v‖) := by
        apply Finset.sum_le_sum
        intro i _
        dsimp only [r]
        rw [exteriorTagged_norm, htags, one_mul, norm_smul]
        exact mul_le_mul_of_nonneg_left (close i v) (norm_nonneg _)
      _ ≤ _ := by rw [← Finset.sum_mul, mul_assoc]; gcongr
  have hc : ‖c (∑ i, b i • tags i)‖ = ‖∑ i, b i • tags i‖ * ‖T v‖ :=
    exteriorTagged_norm _ _
  let d := ‖∑ i, b i • tags i‖ + Real.sqrt (Fintype.card I) * ε
  calc
    _ = ‖(∑ i, r i) + c (∑ i, b i • tags i)‖ := by rw [hsplit]
    _ ≤ ‖∑ i, r i‖ + ‖c (∑ i, b i • tags i)‖ := norm_add_le _ _
    _ ≤ d * ‖T v‖ := by rw [hc]; dsimp [d]; linarith only [hrest]
    _ ≤ d / (1 - ε) * ‖Q v‖ := by
      have hv : ‖T v‖ ≤ ‖Q v‖ / (1 - ε) := by
        apply (le_div_iff₀ (sub_pos.mpr hεone)).mpr
        simpa [mul_comm] using hlower v
      calc
        _ ≤ d * (‖Q v‖ / (1 - ε)) := mul_le_mul_of_nonneg_left hv (by dsimp [d]; positivity)
        _ = _ := by ring


end U22V
