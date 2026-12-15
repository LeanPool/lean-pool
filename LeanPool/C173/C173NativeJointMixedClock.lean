/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeMixedWordGrowth
public import LeanPool.C173.C173NativePhysicalEndpointClock
import Mathlib.Tactic.Positivity

/-! # Joint compact mixed-word envelopes on the unchanged physical clock -/
@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal BigOperators

namespace C173.Call47
open Pathwise RootDensity Call46
open Call45 (stiffnessShiftSize)

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}

private theorem physicalEnergyPower_nonneg (H : ℝ≥0) (n : ℕ) (p : StatePath ι H) :
    0 ≤ physicalEnergyPower H n p := by
  have hr (v : ι → ℝ) : 0 ≤ radiusSq v := sum_nonneg (fun _ _ ↦ sq_nonneg _)
  unfold physicalEnergyPower
  exact add_nonneg (add_nonneg (pow_nonneg (hr _) _) (pow_nonneg (hr _) _))
    (intervalIntegral.integral_nonneg H.coe_nonneg (fun _ _ ↦ pow_nonneg (hr _) _))

/-- On the actual compact physical three-parameter chart, every finite
polynomial weight of the native full density is dominated by the same
harmonic signed energy rate. No extra exponential margin is imposed
for mixed derivatives. -/
theorem nativeGraphPathDensity_joint_clock_envelope [DecidableEq ι] [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] {α κ T amin U ρmax : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (hmin : 0 < amin) (hU : 0 ≤ U) (hρmax : 0 ≤ ρmax)
    {H : ℝ≥0} (hH : 0 < H) {s : Set NativeGraphParams}
    (hsk : IsCompact s) (hsn : s.Nonempty)
    (hBox : ∀ θ ∈ s, amin ≤ θ.1 ∧ 0 ≤ θ.2.1 ∧ 0 ≤ θ.2.2 ∧ θ.2.2 ≤ U)
    (hNear : ∀ θ ∈ s, stiffnessShiftSize (harmonicGraphMatrix G α κ)
      (harmonicGraphMatrix G θ.1 θ.2.1) ≤ ρmax)
    (hMoment : 2 * (((ρmax + 2 * absEntries (harmonicGraphMatrix G α κ) * ρmax + ρmax ^
      2) / (4 * T)) *
      ((H : ℝ) + 2)) < α / (2 * T))
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) :
    let K₀ := harmonicGraphMatrix G α κ
    let R (θ : NativeGraphParams) (p : StatePath ι H) := nativeGraphPathDensity G
      H.coe_nonneg p K₀ T θ
    let μ := P.map (path.stateSegment H)
    let b := (ρmax + 2 * absEntries K₀ * ρmax + ρmax ^ 2)/(4 * T)
    ∃ c ≥ 0, ∀ N : ℕ,
      let E (p : StatePath ι H) := c * (Real.exp (b * physicalEnergyPower H 1 p)*
        (1 + physicalEnergyPower H 3 p) ^ N)
      Measurable E ∧ Integrable E μ ∧
      ∀ θ ∈ s, ∀ p, 0 < R θ p ∧ R θ p * (1 + physicalEnergyPower H 3 p) ^ N ≤ E p := by
  classical
  let K₀ := harmonicGraphMatrix G α κ
  let μ := P.map (path.stateSegment H)
  let R (θ : NativeGraphParams) (p : StatePath ι H) := nativeGraphPathDensity G H.coe_nonneg
    p K₀ T θ
  let Z (θ : NativeGraphParams) := nativeGraphMixedPartitionJet G T [] θ
  have hZ : ContinuousOn Z s := nativeGraphMixedPartitionJet_continuousOn G hT hmin []
    (fun θ hθ ↦ ⟨(hBox θ hθ).1, (hBox θ hθ).2.1, (hBox θ hθ).2.2.1⟩)
  obtain ⟨θz, hθz, hz⟩ := hsk.exists_isMinOn hsn hZ
  let z := Z θz
  have hz₀ : 0 < z := nativeGraphMixedPartitionJet_nil_pos G hT θz
    (hmin.trans_le (hBox θz hθz).1) (hBox θz hθz).2.1 (hBox θz hθz).2.2.1
  have hEnt (A : ι → ι → ℝ) : 0 ≤ absEntries A :=
    sum_nonneg (fun _ _ ↦ sum_nonneg (fun _ _ ↦ abs_nonneg _))
  have hk₀ : 0 ≤ absEntries K₀ := hEnt K₀
  let Z₀ := gibbsNormalizer 0 0 K₀ T
  have hZ₀ : 0 < Z₀ := by
    have h := native_graph_affine_partition_pos_and_derivative G hT hα
      (convex_singleton (0 : ℝ)) (mem_singleton 0)
      (a := α) (k := κ) (u := 0) (da := 0) (dk := 0) (du := 0)
      (fun _ _ ↦ by simpa only [mul_zero, add_zero] using ⟨le_rfl, hκ, le_rfl⟩)
    change 0 < gibbsNormalizer (fun _ : ι ↦ (0 : ℝ)) 0 (harmonicGraphMatrix G α κ) T
    simpa only [zero_mul, add_zero] using h.1
  let b := (ρmax + 2 * absEntries K₀ * ρmax + ρmax ^ 2)/(4 * T)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  let B₀ := H * (ρmax/2 + 9 * (Fintype.card ι : ℝ) * T * U/(8 * amin))
  let C := (Z₀/z) * Real.exp B₀
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let J₂ := physicalEnergyPower (ι := ι) H 1
  let J₆ := physicalEnergyPower (ι := ι) H 3
  refine ⟨C, hC, fun N ↦ ?_⟩
  let E (p : StatePath ι H) := C * (Real.exp (b * J₂ p) * (1 + J₆ p) ^ N)
  have hE : Integrable E μ :=
    (integrable_native_endpoint_root_envelope G hα hκ hT hb hH hMoment N path hind).const_mul C
  have hEm : Measurable E := (((Real.continuous_exp.measurable.comp
    ((measurable_physicalEnergyPower H 1).const_mul b)).mul
      ((measurable_const.add (measurable_physicalEnergyPower H 3)).pow_const N))).const_mul C
  refine ⟨hEm, hE, fun θ hθ p ↦ ?_⟩
  obtain ⟨ha, hk, hu, huU⟩ := hBox θ hθ
  have hzθ : z ≤ Z θ := hz hθ
  have hz' : 0 < Z θ := hz₀.trans_le hzθ
  let K := harmonicGraphMatrix G θ.1 θ.2.1
  have hρ : stiffnessShiftSize K₀ K ≤ ρmax := hNear θ hθ
  have hRate : mixedSignedEnergyRate K₀ K T ≤ b := by
    let ρ := stiffnessShiftSize K₀ K
    have hρ₀ : 0 ≤ ρ := sum_nonneg (fun _ _ ↦ sum_nonneg (fun _ _ ↦ abs_nonneg _))
    change (ρ + (2 * absEntries K₀ * ρ + ρ ^ 2))/(4 * T) ≤ b
    dsimp only [b]
    have hm : 2 * absEntries K₀ * ρ ≤ 2 * absEntries K₀ * ρmax :=
      mul_le_mul_of_nonneg_left hρ (by positivity)
    have hs := pow_le_pow_left₀ hρ₀ hρ 2
    exact div_le_div_of_nonneg_right (by linarith only [hρ, hm, hs]) (by positivity)
  have hAct := native_mixed_full_action_le_energy G K₀ (hmin.trans_le ha) hk hu hT H p
  simp only at hAct
  have hc0 : 9 * (Fintype.card ι : ℝ) * T * θ.2.2/(8 * θ.1) ≤
      9 * (Fintype.card ι : ℝ) * T * U/(8 * amin) := by
    have haPos := hmin.trans_le ha
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left huU (by positivity))
      (by positivity : 0 ≤ 8 * θ.1)).trans
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hx₀ : 0 ≤ J₂ p := physicalEnergyPower_nonneg H 1 p
  have hBulk : mixedFullAction K₀ K T θ.2.2 H (extendPath H.coe_nonneg p) ≤ B₀ + b * J₂ p :=
    hAct.trans (add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add (div_le_div_of_nonneg_right hρ (by norm_num)) hc0)
      H.coe_nonneg) (mul_le_mul_of_nonneg_right hRate hx₀))
  have hReal : R θ p = (Z₀/Z θ) * Real.exp (mixedFullAction K₀ K T θ.2.2 H (extendPath
    H.coe_nonneg p)) := by
    simp only [R, nativeGraphPathDensity, mixedFullStatePathDensityReal, Z₀, Z,
      nativeGraphMixedPartitionJet_nil, K]
  have hRBound : R θ p ≤ C * Real.exp (b * J₂ p) := by
    rw [hReal]
    calc
      _ ≤ (Z₀/z) * Real.exp (B₀ + b * J₂ p) :=
        mul_le_mul (div_le_div_of_nonneg_left hZ₀.le hz₀ hzθ)
          (Real.exp_le_exp.mpr hBulk) (Real.exp_nonneg _) (by positivity)
      _ = _ := by rw [Real.exp_add]; unfold C; ring
  have hRpos : 0 < R θ p := by rw [hReal]; positivity
  refine ⟨hRpos, ?_⟩
  exact (mul_le_mul_of_nonneg_right hRBound
    (pow_nonneg (by have := physicalEnergyPower_nonneg H 3 p; positivity) N)).trans_eq
      (mul_assoc _ _ _)

end C173.Call47
