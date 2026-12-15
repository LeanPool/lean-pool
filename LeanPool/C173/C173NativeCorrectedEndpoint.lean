/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173CorrectedEndpointLimit
public import LeanPool.C173.C173ContinuumPath

/-! # C173 Native Corrected Endpoint -/

@[expose] public section

open Filter MeasureTheory Set Finset
open scoped Topology NNReal

namespace C173

open Pathwise

noncomputable section

variable {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]
variable {P : Measure Ω} {K : ι → ι → ℝ} {T : ℝ}

/-- The finite physical input value reconstructed from the exact
Gaussian increments of the stopped grid and the printed site scale. -/
def scaledCorrectedEndpoint (path : GibbsQuarticPath P K 0 0 T) (u R H : ℝ)
    (t : ℕ → ℝ≥0) (n : ℕ) (s : ℝ) (w : Ω) (i : ι) : ℝ :=
  Real.sqrt (2 * T) * ∑ j ∈ range (gridTimePrefix t n s),
    Call01.correct (t (j + 1)-t j) (Call11.stoppedHeight path u R H (t j) (t j).coe_nonneg w)
      (Call01.rawIncrement path (t j) (t (j + 1)) w) i

/-- Summing the exact corrected increments gives the native force
endpoint plus the physical left-rule cubic integral on the active prefix. -/
theorem scaledCorrectedEndpoint_eq (path : GibbsQuarticPath P K 0 0 T) (u R : ℝ) (hT : 0 < T)
    {H s δ : ℝ} (hs : s ∈ Icc 0 H) (hδ : 0 ≤ δ)
    (w : Ω) (i : ι) (hc : ContinuousOn (fun v ↦ path.state v w) (Icc 0 H))
    {t : ℕ → ℝ≥0} {n : ℕ} (ht : Monotone t)
    (h0 : (t 0 : ℝ) = 0) (hend : (t n : ℝ) = H)
    (hm : ∀ j < n, (t (j + 1) : ℝ) - t j ≤ δ)
    (hz : path.noise i 0 w = 0) :
    let k := gridTimePrefix t n s
    let m := gridTimePrefix t n (radiusStop path R H w)
    scaledCorrectedEndpoint path u R H t n s w i =
      additiveNoise path.noise T w (t k) i +
        u * ∑ j ∈ range (min k m), (path.state (t j) w i) ^ 3 * ((t (j + 1) : ℝ)-t j) := by
  classical
  let k := gridTimePrefix t n s
  let ρ := radiusStop path R H w
  let m := gridTimePrefix t n ρ
  let σ := Real.sqrt (2 * T)
  have hH : 0 ≤ H := hs.1.trans hs.2
  have hρ := radiusStop_mem_Icc path hH (R := R) w
  have hk : k ≤ n := (gridTimePrefix_spec hs hδ ht h0 hend hm).1
  have hpre (j : ℕ) (hj : j < k) :
      w ∈ Call11.alive path R H (t j) (t j).coe_nonneg ↔ j < m := by
    have hj' := hj.le.trans hk
    have htj : (t j : ℝ) ∈ Icc 0 H := by
      refine ⟨(t j).coe_nonneg, ?_⟩
      rw [← hend]
      exact_mod_cast ht hj'
    exact (alive_iff_before_radiusStop path hH htj hc).trans
      ((gridTimePrefix_spec hρ hδ ht h0 hend hm).2.1 j hj')
  let W (j : ℕ) := path.noise i (t j) w
  let F (j : ℕ) := (path.state (t j) w i) ^ 3 * ((t (j + 1) : ℝ)-t j)
  have hσ : 0 < σ := Real.sqrt_pos.2 (by positivity)
  have hrow (j : ℕ) (hj : j < k) :
      σ * Call01.correct (t (j + 1)-t j) (Call11.stoppedHeight path u R H (t j) (t j).coe_nonneg w)
          (Call01.rawIncrement path (t j) (t (j + 1)) w) i =
        σ * (W (j + 1) - W j) + u * (if j < m then F j else 0) := by
    simp only [Call01.correct, Call01.rawIncrement, NNReal.coe_sub (ht (Nat.le_succ j)),
      Call11.stoppedHeight, hpre j hj]
    by_cases hjm : j < m
    · simp only [hjm, ite_true, W, F]
      change σ * (_ - _ * (-(u/σ) * _)) = _
      field_simp [hσ.ne']
      ring
    · simp [hjm, W]
  have hF : (∑ j ∈ range k, if j < m then F j else 0) = ∑ j ∈ range (min k m), F j := by
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
  have ht0 : t 0 = 0 := by exact_mod_cast h0
  change scaledCorrectedEndpoint path u R H t n s w i = additiveNoise path.noise T w (t k) i + _
  unfold scaledCorrectedEndpoint
  change σ * (∑ j ∈ range k, _) = _
  rw [Finset.mul_sum, Finset.sum_congr rfl (fun j hj ↦ hrow j (Finset.mem_range.mp hj)),
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_range_sub, hF]
  simp only [W, ht0, hz, sub_zero, additiveNoise, Real.toNNReal_coe, σ, F, m, ρ, k]

/-- The finite corrected-driver endpoint converges on the native physical
path, jointly over all fixed times and spatial coordinates on one full event. -/
theorem native_scaledCorrectedEndpoint_ae_tendsto
    (path : GibbsQuarticPath P K 0 0 T) (u R : ℝ) (hT : 0 < T)
    {H : ℝ≥0} (hH : 0 < H) :
    ∀ᵐ w ∂P, ∀ (s : Horizon H) (i : ι),
      Tendsto (fun a ↦ scaledCorrectedEndpoint path u R H (uniformStopGrid H a) (a + 1) s w i)
        atTop (𝓝 (((correctedInput path u (NNReal.coe_nonneg H) (radiusStop path R H w)
          w).2) s i)) := by
  have hH' : 0 < (H : ℝ) := by exact_mod_cast hH
  have hz : ∀ᵐ w ∂P, ∀ i, path.noise i 0 w = 0 :=
    ae_all_iff.mpr fun i ↦ (path.brownian i).eval_zero_ae_eq_zero
  filter_upwards [path.pathwise H hH', path.forcingSegment_ae_eval hH',
    path.stateSegment_ae_extend hH', hz] with w hw hforce hstate hw0
  intro s i
  let ρ := radiusStop path R H w
  have hρ : ρ ∈ Icc 0 (H : ℝ) := radiusStop_mem_Icc path (NNReal.coe_nonneg H) w
  have hsh : ContinuousOn (path.shifted w) (Icc 0 (H : ℝ)) :=
    continuousOn_pi.2 fun j v hv ↦ (hw.2 v hv j).continuousAt.continuousWithinAt
  have hc : ContinuousOn (fun v ↦ path.state v w) (Icc 0 (H : ℝ)) := hsh.add hw.1
  have hx := (continuous_apply i).comp_continuousOn hc
  have hB := (continuous_apply i).comp_continuousOn hw.1
  let t := uniformStopGrid H
  have hlim := corrected_grid_endpoint_tendsto s.property hρ hx hB u (n := fun a ↦ a + 1) (t := t)
    (fun a ↦ (uniformStopGrid_strictMono hH a).monotone)
    (fun a ↦ by simp [t]) (fun a ↦ by simp [t]) (uniformStopMesh_nonneg H)
    (fun a j _ ↦ le_of_eq (uniformStopGrid_step H a j)) (uniformStopMesh_tendsto H)
  have he (a : ℕ) := scaledCorrectedEndpoint_eq path u R hT s.property (uniformStopMesh_nonneg H a)
    w i hc (n := a + 1) (uniformStopGrid_strictMono hH a).monotone (by simp) (by simp)
    (fun j _ ↦ le_of_eq (uniformStopGrid_step H a j)) (hw0 i)
  simp_rw [he]
  have hI : (∫ v in 0..min (s : ℝ) ρ, (extendPath (NNReal.coe_nonneg H) (path.stateSegment H
    w) v i) ^ 3) =
      ∫ v in 0..min (s : ℝ) ρ, (path.state v w i) ^ 3 := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le (le_min s.property.1 hρ.1)] at hv
    exact congrArg (fun x : ι → ℝ ↦ (x i) ^ 3)
      (hstate v ⟨hv.1, hv.2.trans ((min_le_left _ _).trans s.property.2)⟩)
  simp only [correctedInput, ContinuousMap.add_apply, Pi.add_apply, ContinuousMap.smul_apply,
    Pi.smul_apply, smul_eq_mul, cubicCorrection, ContinuousMap.coe_mk, hforce]
  change Tendsto _ atTop (𝓝 (additiveNoise path.noise T w s i + u *
    (∫ v in 0..min (s : ℝ) ρ, (extendPath (NNReal.coe_nonneg H) (path.stateSegment H w) v i) ^ 3)))
  rw [hI]
  exact hlim

end
end C173
