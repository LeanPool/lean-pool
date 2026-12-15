/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173HomogeneousGraphLaw
public import LeanPool.C173.C173RightActionLp

/-! # C173 Physical Action Variables -/

@[expose] public section

open Filter MeasureTheory Set Finset Matrix
open scoped NNReal Topology

namespace C173

open Pathwise RootDensity

noncomputable section

variable {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]
variable {P : Measure Ω} {K : ι → ι → ℝ} {T : ℝ}

/-- Equation (20), with both physical endpoints and the literal force. -/
def physicalActionA (K : ι → ι → ℝ) (T H : ℝ) (X : ℝ → ι → ℝ) : ℝ :=
  (∑ i, (((X 0 i) ^ 4 + (X H i) ^ 4) +
    4 * (∫ s in 0..H, (X s i) ^ 3 * quarticForce K 0 0 (X s) i) -
    12 * T * (∫ s in 0..H, (X s i) ^ 2))) / (8 * T)

/-- The linear physical action is measurable as a function of the state path. -/
theorem measurable_physicalActionA {ι : Type*} [Fintype ι] {H : ℝ}
    (hH : 0 ≤ H) (K : ι → ι → ℝ) (T : ℝ) :
    Measurable (fun x : StatePath ι H => physicalActionA K T H (extendPath hH x)) := by
  have hv (v : ℝ) (i : ι) :
      Continuous (fun x : StatePath ι H => extendPath hH x v i) :=
    (continuous_apply i).comp (continuous_eval_const (projIcc 0 H hH v))
  have hp (i : ι) : Continuous (fun x : ι → ℝ => x i ^ 2) := (continuous_apply i).pow _
  have hf (i : ι) : Continuous (fun x : ι → ℝ => x i ^ 3 * quarticForce K 0 0 x i) :=
    ((continuous_apply i).pow _).mul ((continuous_apply i).comp (continuous_quarticForce K 0 0))
  unfold physicalActionA
  exact (Finset.univ.measurable_fun_sum fun i _ =>
    ((((hv 0 i).measurable.pow_const (4 : ℕ)).add ((hv H i).measurable.pow_const (4 : ℕ))).add
      ((measurable_extendPath_integral hH (hf i)).const_mul 4)).sub
      ((measurable_extendPath_integral hH (hp i)).const_mul (12 * T))).div_const _

/-- Equation (21), the nonnegative integrated sixth power. -/
def physicalActionB (T H : ℝ) (X : ℝ → ι → ℝ) : ℝ :=
  (∑ i, (∫ s in 0..H, (X s i) ^ 6)) / (4 * T)

theorem actionUntil_eq_physical_action (K : ι → ι → ℝ) (T u H : ℝ) (X : ℝ → ι → ℝ) :
    (∑ i, actionUntilCoord K T u H X i) / (8 * T) =
      -u * physicalActionA K T H X - u ^ 2 * physicalActionB T H X := by
  have h (i : ι) : actionUntilCoord K T u H X i =
      -u * (((X 0 i) ^ 4 + (X H i) ^ 4) +
        4 * (∫ s in 0..H, (X s i) ^ 3 * quarticForce K 0 0 (X s) i) -
        12 * T * (∫ s in 0..H, (X s i) ^ 2)) -
      u ^ 2 * (2 * (∫ s in 0..H, (X s i) ^ 6)) := by
    dsimp [actionUntilCoord]
    ring
  simp only [h, physicalActionA, physicalActionB, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem physicalActionB_nonneg (hT : 0 < T) {H : ℝ} (hH : 0 ≤ H) (X : ℝ → ι → ℝ) :
    0 ≤ physicalActionB T H X := by
  apply div_nonneg _ (by positivity)
  apply Finset.sum_nonneg
  intro i _
  exact intervalIntegral.integral_nonneg hH (fun s _ ↦ by positivity)

/-- The right-side exponential formula on the continuous full state path. -/
theorem statePathWeight_eq_actionAB {H : ℝ} (hH : 0 ≤ H) (K : ι → ι → ℝ) (T u : ℝ)
    (x : StatePath ι H) :
    statePathWeight hH K T u x =
      (gibbsNormalizer 0 0 K T / gibbsNormalizer (fun _ ↦ u) 0 K T) *
        Real.exp (-u * physicalActionA K T H (extendPath hH x) -
          u ^ 2 * physicalActionB T H (extendPath hH x)) := by
  rw [statePathWeight, actionUntil_eq_physical_action]

/-- The graph-spring envelope gives the lower bound on the actual linear
action, with the printed coefficient, by taking the right limit at zero. -/
theorem native_physicalActionA_lower (path : GibbsQuarticPath P K 0 0 T)
    {adj : ι → ι → ℝ} (hsym : ∀ i j, adj i j = adj j i) (hpos : ∀ i j, 0 ≤ adj i j)
    {α κ H : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (hK : ∀ x i, quarticForce K 0 0 x i = α * x i + κ * RootDensity.spring adj x i)
    (hH : 0 ≤ H) (w : Ω) (hc : ContinuousOn (fun s ↦ path.state s w) (Icc 0 H)) :
    -(9 * (Fintype.card ι : ℝ) * T / (8 * α) * H) ≤
      physicalActionA K T H (fun s ↦ path.state s w) := by
  let A := physicalActionA K T H (fun s ↦ path.state s w)
  let B := physicalActionB T H (fun s ↦ path.state s w)
  let C := 9 * (Fintype.card ι : ℝ) * T / (8 * α) * H
  have hb (u : ℝ) (hu : 0 < u) : -A-u * B ≤ C := by
    have hE := nativeActionUntil_le path hsym hpos hα hκ hu.le hT hK hH w hc
    rw [show (∑ i, nativeActionUntilCoord path u H w i) =
      ∑ i, actionUntilCoord K T u H (fun s ↦ path.state s w) i from
        Finset.sum_congr rfl (fun i _ ↦ nativeActionUntilCoord_eq_actionUntilCoord path u H w i),
      actionUntil_eq_physical_action] at hE
    change -u * A-u ^ 2 * B ≤ _ at hE
    apply le_of_mul_le_mul_left _ hu
    calc
      _ = -u * A-u ^ 2 * B := by ring
      _ ≤ _ := hE
      _ = u * C := by dsimp only [C]; ring
  let u (n : ℕ) := 1 / ((n + 1 : ℕ) : ℝ)
  have hlim : Tendsto u atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
  have hh : Tendsto (fun n ↦ -A-u n * B) atTop (𝓝 (-A)) := by
    simpa only [zero_mul, sub_zero] using ((tendsto_const_nhds (x := -A)).sub
      (hlim.mul (tendsto_const_nhds (x := B))))
  exact neg_le.mp (le_of_tendsto' hh (fun n ↦ hb (u n) (by dsimp [u]; positivity)))

end
end C173
