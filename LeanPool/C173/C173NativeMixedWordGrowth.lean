/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeMixedDensityJointContinuous
public import LeanPool.C173.C173NativeMixedScoreGrowth
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! # Degree-sharp compact-chart bounds for the original mixed B5 word scores -/
@[expose] public section
noncomputable section

open MeasureTheory Set Finset
open scoped BigOperators NNReal

namespace C173.Call47
open Pathwise RootDensity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (G : SimpleGraph ι) [DecidableRel G.Adj]

private theorem force_dir_affine (a v : NativeGraphParams) (s : ℝ) (x : ι → ℝ) (i : ι) :
    mixedDirectionalForce (harmonicGraphMatrix G (a + s • v).1 (a + s • v).2.1)
      (a + s • v).2.2 x i =
    mixedDirectionalForce (harmonicGraphMatrix G a.1 a.2.1) a.2.2 x i +
      s * mixedDirectionalForce (harmonicGraphMatrix G v.1 v.2.1) v.2.2 x i := by
  have h : (a + s • v).2.2 = a.2.2 + s * v.2.2 := rfl
  have hK : harmonicGraphMatrix G (a + s • v).1 (a + s • v).2.1 =
      affineStiffness (harmonicGraphMatrix G a.1 a.2.1) (harmonicGraphMatrix G v.1 v.2.1) s :=
    (harmonicGraphMatrix_affine G a.1 a.2.1 v.1 v.2.1 s).symm
  simp only [h, hK, mixedDirectionalForce, affineStiffness, add_mul, sum_add_distrib,
    mul_add, mul_sum, mul_assoc]
  ring

/-- The native signed force Hessian is linear in its second
direction along an affine change of that direction. -/
theorem nativeGraphActionCross_affine_right {H : ℝ} (hH : 0 ≤ H) (p : StatePath ι H)
    (T : ℝ) (v a b : NativeGraphParams) (t : ℝ) :
    nativeGraphActionCross G hH p T v (a + t • b) =
      nativeGraphActionCross G hH p T v a + t * nativeGraphActionCross G hH p T v b := by
  let x := extendPath hH p
  let f (w : NativeGraphParams) (r : ℝ) (i : ι) :=
    mixedDirectionalForce (harmonicGraphMatrix G w.1 w.2.1) w.2.2 (x r) i
  let I (w : NativeGraphParams) (r : ℝ) := ∑ i, f v r i * f w r i
  have hx : Continuous x := (map_continuous p).comp continuous_projIcc
  have hf (w : NativeGraphParams) (i : ι) : Continuous (fun r ↦ f w r i) := by
    have hh : Continuous (fun u : ι → ℝ ↦
        mixedDirectionalForce (harmonicGraphMatrix G w.1 w.2.1) w.2.2 u i) :=
      by unfold mixedDirectionalForce; fun_prop
    exact hh.comp hx
  have hi (w : NativeGraphParams) : IntervalIntegrable (I w) volume 0 H :=
    (continuous_finsetSum _ (fun i _ ↦ (hf v i).mul (hf w i))).intervalIntegrable _ _
  have hPt (r : ℝ) : I (a + t • b) r = I a r + t * I b r := by
    simp only [I, f, force_dir_affine, mul_add, sum_add_distrib, mul_sum, mul_left_comm]
  have hInt : (∫ r in 0..H, I (a + t • b) r) =
      (∫ r in 0..H, I a r) + t * (∫ r in 0..H, I b r) := by
    simp_rw [hPt]
    rw [intervalIntegral.integral_add (hi a) ((hi b).const_mul t),
      intervalIntegral.integral_const_mul]
  change -(∫ r in 0..H, I (a + t • b) r)/(2 * T) =
    -(∫ r in 0..H, I a r)/(2 * T) + t * (-(∫ r in 0..H, I b r)/(2 * T))
  rw [hInt]
  ring

/-- The three ordinary coordinate vectors of the physical
trap/spring/quartic chart, in its original order. -/
def nativeGraphBasis : Fin 3 → NativeGraphParams :=
  ![(1, 0, 0), (0, 1, 0), (0, 0, 1)]

private theorem graph_cross_basis {H : ℝ} (hH : 0 ≤ H) (p : StatePath ι H)
    (T : ℝ) (v a : NativeGraphParams) :
    nativeGraphActionCross G hH p T v a =
      a.1 * nativeGraphActionCross G hH p T v (nativeGraphBasis 0)+
      a.2.1 * nativeGraphActionCross G hH p T v (nativeGraphBasis 1)+
      a.2.2 * nativeGraphActionCross G hH p T v (nativeGraphBasis 2) := by
  let X (w : NativeGraphParams) := nativeGraphActionCross G hH p T v w
  have hzero : X 0 = 0 := by
    have h := nativeGraphActionCross_affine_right G hH p T v 0 0 1
    change X (0 + (1 : ℝ) • 0) = X 0 + 1 * X 0 at h
    simp only [smul_zero, add_zero, one_mul] at h
    linarith
  have ha : (0 : NativeGraphParams) + a.1 • nativeGraphBasis 0+
      a.2.1 • nativeGraphBasis 1 + a.2.2 • nativeGraphBasis 2 = a := by
    ext <;> simp [nativeGraphBasis]
  calc
    _ = X (0 + a.1 • nativeGraphBasis 0 + a.2.1 • nativeGraphBasis 1 + a.2.2 •
      nativeGraphBasis 2) :=
      congrArg X ha.symm
    _ = _ := by
      dsimp only [X]
      rw [nativeGraphActionCross_affine_right, nativeGraphActionCross_affine_right,
        nativeGraphActionCross_affine_right, show nativeGraphActionCross G hH p T v 0=0 from
          hzero, zero_add]

omit [DecidableEq ι] in
private theorem energy_nonneg (H : ℝ≥0) (p : StatePath ι H) : 0 ≤ physicalEnergyPower H 3 p := by
  have hr (v : ι → ℝ) : 0 ≤ radiusSq v := sum_nonneg (fun _ _ ↦ sq_nonneg _)
  unfold physicalEnergyPower
  exact add_nonneg (add_nonneg (pow_nonneg (hr _) _) (pow_nonneg (hr _) _))
    (intervalIntegral.integral_nonneg H.coe_nonneg (fun _ _ ↦ pow_nonneg (hr _) _))

private theorem fixed_slope_bound (K₀ : ι → ι → ℝ) {T : ℝ} (hT : 0 < T)
    (H : ℝ≥0) (θ v : NativeGraphParams) :
    ∃ C ≥ 0, ∀ p : StatePath ι H, |nativeGraphActionSlope G H.coe_nonneg p K₀ T θ v| ≤
      C * (1 + physicalEnergyPower H 3 p) := by
  obtain ⟨C, hC, h⟩ := native_action_affine_scores_le_sixth_energy K₀
    (harmonicGraphMatrix G θ.1 θ.2.1) (harmonicGraphMatrix G v.1 v.2.1) hT θ.2.2 v.2.2 H
  refine ⟨C, hC, fun p ↦ ?_⟩
  have hh := h p
  change |nativeGraphActionSlope G H.coe_nonneg p K₀ T θ v|+_ ≤ _ at hh
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans hh

private theorem fixed_cross_bound (K₀ : ι → ι → ℝ) {T : ℝ} (hT : 0 < T)
    (H : ℝ≥0) (v w : NativeGraphParams) :
    ∃ C ≥ 0, ∀ p : StatePath ι H, |nativeGraphActionCross G H.coe_nonneg p T v w| ≤
      C * (1 + physicalEnergyPower H 3 p) := by
  obtain ⟨A, hA, ha⟩ := fixed_slope_bound G K₀ hT H w v
  obtain ⟨B, hB, hb⟩ := fixed_slope_bound G K₀ hT H 0 v
  refine ⟨A + B, add_nonneg hA hB, fun p ↦ ?_⟩
  have he := nativeGraphActionSlope_affine_cross G H.coe_nonneg p K₀ T 0 v w 1
  simp only [one_smul, zero_add, one_mul] at he
  have hEq : nativeGraphActionCross G H.coe_nonneg p T v w =
      nativeGraphActionSlope G H.coe_nonneg p K₀ T w v-
        nativeGraphActionSlope G H.coe_nonneg p K₀ T 0 v := by linarith only [he]
  rw [hEq, add_mul]
  exact (abs_sub _ _).trans (add_le_add (ha p) (hb p))

private theorem compact_slope_bound (K₀ : ι → ι → ℝ) {T : ℝ} (hT : 0 < T)
    (H : ℝ≥0) (v : NativeGraphParams) {s : Set NativeGraphParams}
    (hs : IsCompact s) (hsn : s.Nonempty) :
    ∃ C ≥ 0, ∀ θ ∈ s, ∀ p : StatePath ι H, |nativeGraphActionSlope G H.coe_nonneg p K₀ T θ v| ≤
      C * (1 + physicalEnergyPower H 3 p) := by
  let F (θ : NativeGraphParams) := |θ.1|+|θ.2.1|+|θ.2.2|
  have hF : Continuous F := by unfold F; fun_prop
  obtain ⟨θM, _, hM⟩ := hs.exists_isMaxOn hsn hF.continuousOn
  let M := F θM
  have hM₀ : 0 ≤ M := by unfold M F; positivity
  obtain ⟨A, hA, hA'⟩ := fixed_slope_bound G K₀ hT H 0 v
  obtain ⟨B₀, hB₀, hB₀'⟩ := fixed_cross_bound G K₀ hT H v (nativeGraphBasis 0)
  obtain ⟨B₁, hB₁, hB₁'⟩ := fixed_cross_bound G K₀ hT H v (nativeGraphBasis 1)
  obtain ⟨B₂, hB₂, hB₂'⟩ := fixed_cross_bound G K₀ hT H v (nativeGraphBasis 2)
  refine ⟨A + M * (B₀ + B₁ + B₂), by positivity, fun θ hθ p ↦ ?_⟩
  let W := 1 + physicalEnergyPower H 3 p
  have hW : 0 ≤ W := by unfold W; linarith only [energy_nonneg H p]
  have hMθ : F θ ≤ M := hM hθ
  have hθ₀ : |θ.1| ≤ M := by
    unfold F at hMθ
    linarith only [hMθ, abs_nonneg θ.2.1, abs_nonneg θ.2.2]
  have hθ₁ : |θ.2.1| ≤ M := by
    unfold F at hMθ
    linarith only [hMθ, abs_nonneg θ.1, abs_nonneg θ.2.2]
  have hθ₂ : |θ.2.2| ≤ M := by
    unfold F at hMθ
    linarith only [hMθ, abs_nonneg θ.1, abs_nonneg θ.2.1]
  let X := nativeGraphActionCross G H.coe_nonneg p T v
  have hx₀ : |θ.1 * X (nativeGraphBasis 0)| ≤ M * (B₀ * W) := by
    rw [abs_mul]
    exact mul_le_mul hθ₀ (hB₀' p) (abs_nonneg _) hM₀
  have hx₁ : |θ.2.1 * X (nativeGraphBasis 1)| ≤ M * (B₁ * W) := by
    rw [abs_mul]
    exact mul_le_mul hθ₁ (hB₁' p) (abs_nonneg _) hM₀
  have hx₂ : |θ.2.2 * X (nativeGraphBasis 2)| ≤ M * (B₂ * W) := by
    rw [abs_mul]
    exact mul_le_mul hθ₂ (hB₂' p) (abs_nonneg _) hM₀
  have he := nativeGraphActionSlope_affine_cross G H.coe_nonneg p K₀ T 0 v θ 1
  simp only [one_smul, zero_add, one_mul] at he
  rw [he, graph_cross_basis G]
  change |nativeGraphActionSlope G H.coe_nonneg p K₀ T 0 v+
      (θ.1 * X (nativeGraphBasis 0) + θ.2.1 * X (nativeGraphBasis 1) + θ.2.2 * X
        (nativeGraphBasis 2))| ≤
    (A + M * (B₀ + B₁ + B₂)) * W
  calc
    _ ≤ A * W + (M * (B₀ * W) + M * (B₁ * W) + M * (B₂ * W)) :=
      (abs_add_le _ _).trans (add_le_add (hA' p)
        ((abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add hx₀ hx₁)) hx₂)))
    _ = _ := by ring

namespace NativeMixedScorePoly

/-- Path-energy degree of a mixed score expression. A signed action atom
costs one sixth-energy factor; normalized Gibbs terms are bounded on a
compact chart and cost zero such factors. -/
def growthDegree : NativeMixedScorePoly → ℕ
  | .coeff _ => 0
  | .slope _ => 1
  | .cross _ _ => 1
  | .ratio _ => 0
  | .neg e => e.growthDegree
  | .add e f => max e.growthDegree f.growthDegree
  | .mul e f => e.growthDegree + f.growthDegree

/-- An inserted parameter derivative does not increase the path degree
of a mixed expression before the likelihood product rule. -/
theorem growthDegree_diff_le (v : NativeGraphParams) (e : NativeMixedScorePoly) :
    (e.diff v).growthDegree ≤ e.growthDegree := by
  induction e with
  | coeff _ | slope _ | cross _ _ | ratio _ => simp [diff, growthDegree]
  | neg _ hp => exact hp
  | add _ _ hp hq => exact max_le_max hp hq
  | mul _ _ hp hq => exact max_le (Nat.add_le_add_right hp _) (Nat.add_le_add_left hq _)

/-- A normalized mixed word has path-energy degree at most its length. -/
theorem growthDegree_score_le (w : List NativeGraphParams) :
    (score w).growthDegree ≤ w.length := by
  induction w with
  | nil => exact le_rfl
  | cons v w hw =>
    change max ((score w).diff v).growthDegree ((score w).growthDegree + 1) ≤ w.length + 1
    exact max_le ((growthDegree_diff_le v _).trans (hw.trans (Nat.le_succ _))) (Nat.succ_le_succ hw)

end NativeMixedScorePoly

/-- Every fixed native mixed word has the claimed sixth-energy
polynomial bound uniformly over a compact joint physical chart.
The exponent is the actual word length. -/
theorem nativeGraphPathMixedScore_compact_growth (K₀ : ι → ι → ℝ) {T amin : ℝ}
    (hT : 0 < T) (ha : 0 < amin) (H : ℝ≥0) (w : List NativeGraphParams)
    {s : Set NativeGraphParams} (hs : IsCompact s) (hsn : s.Nonempty)
    (hBox : ∀ θ ∈ s, amin ≤ θ.1 ∧ 0 ≤ θ.2.1 ∧ 0 ≤ θ.2.2) :
    ∃ C ≥ 0, ∀ θ ∈ s, ∀ p : StatePath ι H, |nativeGraphPathMixedScore G H.coe_nonneg p K₀ T w θ| ≤
      C * (1 + physicalEnergyPower H 3 p) ^ w.length := by
  let W (p : StatePath ι H) := 1 + physicalEnergyPower H 3 p
  have hW (p : StatePath ι H) : 1 ≤ W p := le_add_of_nonneg_right (energy_nonneg H p)
  have hEval (q : NativeMixedScorePoly) : ∃ C ≥ 0, ∀ θ ∈ s, ∀ p : StatePath ι H,
      |q.eval (nativeGraphActionSlope G H.coe_nonneg p K₀ T θ)
        (nativeGraphActionCross G H.coe_nonneg p T) (fun w ↦ nativeGraphPartitionRatio G T w θ)| ≤
          C * (W p) ^ q.growthDegree := by
    induction q with
    | coeff c => exact ⟨|c|, abs_nonneg _, fun _ _ _ ↦ by
        simp only [NativeMixedScorePoly.eval, NativeMixedScorePoly.growthDegree, pow_zero,
          mul_one, le_refl]⟩
    | slope v =>
      obtain ⟨C, hC, h⟩ := compact_slope_bound G K₀ hT H v hs hsn
      exact ⟨C, hC, fun θ hθ p ↦ by
        simpa only [NativeMixedScorePoly.eval, NativeMixedScorePoly.growthDegree, pow_one]
          using h θ hθ p⟩
    | cross v w =>
      obtain ⟨C, hC, h⟩ := fixed_cross_bound G K₀ hT H v w
      exact ⟨C, hC, fun _ _ p ↦ by
        simpa only [NativeMixedScorePoly.eval, NativeMixedScorePoly.growthDegree, pow_one]
          using h p⟩
    | ratio w =>
      have hc := (nativeGraphPartitionRatio_continuousOn G hT ha w hBox).abs
      obtain ⟨θ, _, hM⟩ := hs.exists_isMaxOn hsn hc
      exact ⟨|nativeGraphPartitionRatio G T w θ|, abs_nonneg _, fun t ht _ ↦ by
        have hh : |nativeGraphPartitionRatio G T w t| ≤ |nativeGraphPartitionRatio G T w θ| := hM ht
        simpa only [NativeMixedScorePoly.eval, NativeMixedScorePoly.growthDegree, pow_zero,
          mul_one] using hh⟩
    | neg e h =>
      obtain ⟨C, hC, h⟩ := h
      exact ⟨C, hC, fun θ ht p ↦ by
        simpa only [NativeMixedScorePoly.eval, NativeMixedScorePoly.growthDegree, abs_neg]
          using h θ ht p⟩
    | add e f he hf =>
      obtain ⟨C, hC, hce⟩ := he
      obtain ⟨D, hD, hdf⟩ := hf
      refine ⟨C + D, add_nonneg hC hD, fun θ ht p ↦ ?_⟩
      rw [NativeMixedScorePoly.eval, NativeMixedScorePoly.growthDegree, add_mul]
      have he := (hce θ ht p).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (hW p) (le_max_left e.growthDegree f.growthDegree)) hC)
      have hf := (hdf θ ht p).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (hW p) (le_max_right e.growthDegree f.growthDegree)) hD)
      exact (abs_add_le _ _).trans (add_le_add he hf)
    | mul e f he hf =>
      obtain ⟨C, hC, hce⟩ := he
      obtain ⟨D, hD, hdf⟩ := hf
      refine ⟨C * D, mul_nonneg hC hD, fun θ ht p ↦ ?_⟩
      rw [NativeMixedScorePoly.eval, NativeMixedScorePoly.growthDegree, abs_mul, pow_add]
      have hW₀ : 0 ≤ W p := le_trans zero_le_one (hW p)
      calc
        _ ≤ (C * (W p) ^ e.growthDegree) * (D * (W p) ^ f.growthDegree) :=
          mul_le_mul (hce θ ht p) (hdf θ ht p) (abs_nonneg _) (mul_nonneg hC (pow_nonneg hW₀ _))
        _ = _ := by ring
  obtain ⟨C, hC, hq⟩ := hEval (NativeMixedScorePoly.score w)
  refine ⟨C, hC, fun θ hθ p ↦ ?_⟩
  exact (hq θ hθ p).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (hW p) (NativeMixedScorePoly.growthDegree_score_le w)) hC)

end C173.Call47
