/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173Call44NativeFubiniCandidate
public import LeanPool.C173.C173NativeMixedScoreGrowth
public import LeanPool.C173.C173NativePhysicalEndpointClock
import Mathlib.Tactic.FunProp

/-! # Arbitrary integer moments of the actual homogeneous actions -/
@[expose] public section
open MeasureTheory Matrix ProbabilityTheory Set Finset
open scoped ENNReal NNReal
namespace C173.Hierarchy
open C173.Pathwise C173.Call47 C173.Call46 C173.RootDensity

noncomputable section
variable {ι : Type} {Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

omit [Fintype ι] in
private theorem measurable_bulk (H : ℝ≥0) {f : (ι → ℝ) → ℝ} (hf : Continuous f) :
    Measurable (fun x : StatePath ι H ↦ ∫ t in 0..(H : ℝ), f (extendPath H.coe_nonneg x t)) := by
  let : IsFiniteMeasure ((volume : Measure ℝ).comap (Subtype.val : Horizon (H : ℝ) → ℝ)) :=
    C173.Call44.vertex_time_finite H .sextic
  have h : Continuous (fun p : StatePath ι H × Horizon (H : ℝ) ↦ f (p.1 p.2)) :=
    hf.comp continuous_eval
  have hm := (h.stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure ℝ).comap (Subtype.val : Horizon (H : ℝ) → ℝ))).measurable
  convert hm using 1
  funext x
  exact (C173.Call44.closed_bulk_interval H x f).symm

/-- Borel measurability for the original action on the whole path space. -/
theorem measurable_homogeneous_action (K : ι → ι → ℝ) (T : ℝ) (H : ℝ≥0) :
    Measurable (fun x : StatePath ι H ↦ physicalActionA K T H (extendPath H.coe_nonneg x)) ∧
    Measurable (fun x : StatePath ι H ↦ physicalActionB T H (extendPath H.coe_nonneg x)) := by
  have hev (t : ℝ) (i : ι) :
      Continuous (fun x : StatePath ι H ↦ extendPath H.coe_nonneg x t i) :=
    (continuous_apply i).comp (continuous_eval_const _)
  have hf (i : ι) : Continuous (fun z : ι → ℝ ↦ (z i) ^ 3 * quarticForce K 0 0 z i) := by
    unfold quarticForce
    fun_prop
  constructor
  · unfold physicalActionA
    exact (Finset.measurable_sum _ fun i _ ↦
      ((((hev 0 i).measurable.pow_const 4).add ((hev H i).measurable.pow_const 4)).add
        ((measurable_bulk H (hf i)).const_mul 4)).sub
        ((measurable_bulk H ((continuous_apply i).pow 2)).const_mul (12 * T))).div_const _
  · unfold physicalActionB
    exact (Finset.measurable_sum _ fun i _ ↦
      measurable_bulk H ((continuous_apply i).pow 6)).div_const _

private theorem linearScore_eq_neg (K : ι → ι → ℝ) (T H : ℝ) (x : ℝ → ι → ℝ)
    (hT : T ≠ 0) (hx : Continuous x) :
    mixedActionLinearScore K K 0 T 0 1 H x = -physicalActionA K T H x := by
  have hv (z : ι → ℝ) :
      quarticPotential (fun _ ↦ 1) 0 (0 : ι → ι → ℝ) z = (∑ i, (z i) ^ 4)/4 := by
    simp only [quarticPotential, one_mul, Pi.zero_apply, zero_mul,
      add_zero, Finset.sum_const_zero, div_eq_mul_inv, Finset.sum_mul]
    ring
  have hf (z : ι → ℝ) (i : ι) : mixedDirectionalForce 0 1 z i = (z i) ^ 3 := by
    simp [mixedDirectionalForce]
  have hz (z : ι → ℝ) (i : ι) : extraForce K K 0 z i = 0 := by
    simp [extraForce, C173.Call33.deltaForce]
  have hs (g : ℝ → ι → ℝ) (hg : ∀ i, IntervalIntegrable (fun t ↦ g t i) volume 0 H) :
      (∫ t in 0..H, ∑ i, g t i) = ∑ i, ∫ t in 0..H, g t i :=
    intervalIntegral.integral_finsetSum fun i _ ↦ hg i
  have hC (i : ι) : Continuous (fun z : ι → ℝ ↦ (z i) ^ 3 * quarticForce K 0 0 z i) := by
    unfold quarticForce
    fun_prop
  have h₁ := hs (fun t i ↦ (x t i) ^ 3 * quarticForce K 0 0 (x t) i)
    (fun i ↦ ((hC i).comp hx).intervalIntegrable _ _)
  have h₂ := hs (fun t i ↦ (x t i) ^ 2)
    (fun i ↦ (((continuous_apply i).comp hx).pow 2).intervalIntegrable _ _)
  simp only [mixedActionLinearScore, hv, hf, hz, add_zero, Pi.zero_apply,
    Finset.sum_const_zero, mul_zero, zero_div, physicalActionA, radiusSq, h₁, h₂,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  field_simp [hT]
  ring

private theorem quadraticScore_eq_neg (T H : ℝ) (x : ℝ → ι → ℝ) (hx : Continuous x) :
    mixedActionQuadraticScore 0 T 1 H x = -physicalActionB T H x := by
  have hf (z : ι → ℝ) (i : ι) : mixedDirectionalForce 0 1 z i = (z i) ^ 3 := by
    simp [mixedDirectionalForce]
  simp only [mixedActionQuadraticScore, physicalActionB, hf, ← pow_mul, show 3 * 2 = (6 :
    ℕ) by decide]
  have hfg (i : ι) : IntervalIntegrable (fun t ↦ (x t i) ^ 6) volume 0 H :=
    (((continuous_apply i).comp hx).pow 6).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum (fun i _ ↦ hfg i), neg_div]

/-- The literal actions (20) and (21) have all positive integer moments on the
actual stationary harmonic path law. This is the homogeneous direction of the
physical affine-score majorant, at zero exponential tilt. -/
theorem native_homogeneous_action_moments [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H) (n : ℕ) (hn : n ≠ 0) :
    MemLp (fun x : StatePath ι H ↦
      physicalActionA (harmonicGraphMatrix G α κ) T H (extendPath H.coe_nonneg x))
      n (P.map (path.stateSegment H)) ∧
    MemLp (fun x : StatePath ι H ↦ physicalActionB T H (extendPath H.coe_nonneg x))
      n (P.map (path.stateSegment H)) := by
  let K := harmonicGraphMatrix G α κ
  let Q := P.map (path.stateSegment H)
  let A := fun x : StatePath ι H ↦ physicalActionA K T H (extendPath H.coe_nonneg x)
  let B := fun x : StatePath ι H ↦ physicalActionB T H (extendPath H.coe_nonneg x)
  let J := fun x : StatePath ι H ↦ 1 + physicalEnergyPower H 3 x
  have hsmall : 2 * (0 * ((H : ℝ) + 2)) < α / (2 * T) := by
    simpa only [zero_mul, mul_zero] using
      (div_pos hα (mul_pos (by norm_num : (0 : ℝ) < 2) hT))
  have hJint : Integrable (fun x ↦ J x ^ n) Q := by
    simpa only [zero_mul, Real.exp_zero, one_mul, J, Q] using
      integrable_native_endpoint_root_envelope G hα hκ hT (b := 0) le_rfl hH hsmall n path hind
  obtain ⟨C, hC, hbd⟩ := native_action_affine_scores_le_sixth_energy K K 0 hT 0 1 H
  have hbd' (p : StatePath ι H) : |A p| + |B p| ≤ C * J p := by
    have hx : Continuous (extendPath H.coe_nonneg p) := (map_continuous p).comp continuous_projIcc
    simpa only [linearScore_eq_neg K T H _ hT.ne' hx, quadraticScore_eq_neg T H _ hx,
      abs_neg, A, B, J]
      using hbd p
  have hCJ : Integrable (fun p ↦ C ^ n * J p ^ n) Q := hJint.const_mul _
  have hLp {f : StatePath ι H → ℝ} (hf : Measurable f) (hb : ∀ p, |f p| ≤ C * J p) :
      MemLp f n Q := by
    apply (integrable_norm_rpow_iff hf.aestronglyMeasurable
      (show (n : ℝ≥0∞) ≠ 0 by exact_mod_cast hn) (by simp)).1
    simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
    apply hCJ.mono' (hf.norm.pow_const n).aestronglyMeasurable
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (by simpa only [Real.norm_eq_abs] using hb p) _
  have hm := measurable_homogeneous_action K T H
  exact ⟨hLp hm.1 (fun p ↦ (le_add_of_nonneg_right (abs_nonneg _)).trans (hbd' p)),
    hLp hm.2 (fun p ↦ (le_add_of_nonneg_left (abs_nonneg _)).trans (hbd' p))⟩

end
end C173.Hierarchy
