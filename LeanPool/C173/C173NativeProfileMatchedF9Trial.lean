/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileF9NativeT5Join
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Read the reduced spring secant from the original graded F9 expansion -/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace C173.Call47

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Exact F9 and same-spring matching control each bounded graded trial.
After the genuine regular columns are killed, the matched spring
coordinate alone remains. A fixed trial index never assumes F7,
optimality, or bounded coordinates of unknown competitors. -/
theorem nativeProfile_matched_F9_scalar_at_trial {α κ T : ℝ}
    {fR : ℝ → F} {fS : NativeGraphParams → F} {A U K q : F}
    (hF9 : nativeProfileF9Uniform α κ T fR fS A U K q)
    (probe : F →L[ℝ] ℝ) (hA : probe A = 0) (hU : probe U = 0)
    (χ : ℝ × ℝ → NativeGraphParams) (j : ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hMatch : ∀ᶠ g in 𝓝[Ioi (0 : ℝ)] 0,
      let x := nativeProfileGradedPath α κ T g (0, 0, j)
      let y := χ (g, κ + j * g ^ 2)
      y.2.1 = x.2.1 ∧
      nativeRegularReadout A U (fS y) = nativeRegularReadout A U (fR g) ∧
      nativeProfileRegularDist x y ≤
        L * ‖nativeRegularReadout A U (fS x) - nativeRegularReadout A U (fS y)‖) :
    Tendsto (fun g ↦ probe ((g ^ 4)⁻¹ • (fR g-fS (χ (g, κ + j * g ^ 2))))) (𝓝[Ioi (0 : ℝ)] 0)
      (𝓝 (probe ((1/2 : ℝ) • q)-j * probe K)) := by
  let x (g : ℝ) := nativeProfileGradedPath α κ T g (0, 0, j)
  let y (g : ℝ) := χ (g, κ + j * g ^ 2)
  let enc (g : ℝ) := nativeProfileGradedCoordinates α κ T g (y g)
  let R := nativeRegularReadout A U
  let q₀ : F := (1/2 : ℝ) • q
  let M := ‖q₀-nativeProfileNuisance A U K (0, 0, j)‖+1
  let B := L*‖R‖*M
  have hB : 0 ≤ B := by dsimp only [B, M]; positivity
  have hTrial := hF9 ‖((0, 0, j) : ℝ × ℝ × ℝ)‖ 1 zero_lt_one
  have hBound : ∀ᶠ g in 𝓝[Ioi (0 : ℝ)] 0, ‖enc g‖ ≤ max B |j| ∧
      (enc g).2.2 = j ∧ y g = nativeProfileGradedPath α κ T g (enc g) := by
    filter_upwards [self_mem_nhdsWithin, hTrial, hMatch] with g hg hTrial' hm
    change 0 < g at hg
    have hp : 0 < g ^ 4 := pow_pos hg 4
    have hr := hTrial' (0, 0, j) le_rfl
    change ‖(g ^ 4)⁻¹ • (fR g-fS (x g))-(q₀-nativeProfileNuisance A U K (0, 0, j))‖ ≤ 1 at hr
    have hT : ‖fS (x g)-fR g‖ ≤ M * g ^ 4 := by
      let a := (g ^ 4)⁻¹ • (fR g-fS (x g))
      let b := q₀-nativeProfileNuisance A U K (0, 0, j)
      have ha : ‖a‖ ≤ 1+‖b‖ := (norm_le_norm_sub_add a b).trans (add_le_add_left hr ‖b‖)
      change ‖(g ^ 4)⁻¹ • (fR g-fS (x g))‖ ≤ 1+‖b‖ at ha
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), ← div_eq_inv_mul,
        add_comm 1] at ha
      rw [norm_sub_rev]
      exact (div_le_iff₀ hp).1 ha
    have hd : nativeProfileRegularDist (x g) (y g) ≤ B * g ^ 4 := by
      have h := hm.2.2
      rw [hm.2.1, ← map_sub] at h
      exact h.trans ((mul_le_mul_of_nonneg_left ((R.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hT (norm_nonneg R))) hL).trans_eq (by unfold B; ring))
    have hk : (y g).2.1 = κ + j * g ^ 2 := hm.1
    have ha : (x g).1-(y g).1 =
        -((y g).1-α + 3 * nativeProfileDarkSpringSlope α κ T * g * ((y g).2.1-κ)) := by
      rw [hk]
      dsimp only [x, nativeProfileGradedPath]
      ring
    have hu : (x g).2.2-(y g).2.2 = -((y g).2.2-g) := by
      dsimp only [x, nativeProfileGradedPath]
      ring
    have haB : |(enc g).1| ≤ B := by
      unfold nativeProfileRegularDist at hd
      rw [ha, abs_neg] at hd
      change |((y g).1-α + 3 * nativeProfileDarkSpringSlope α κ T * g * ((y g).2.1-κ))/g ^ 4| ≤ B
      rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
      exact (le_add_of_nonneg_right (abs_nonneg _)).trans hd
    have huB : |(enc g).2.1| ≤ B := by
      unfold nativeProfileRegularDist at hd
      rw [hu, abs_neg] at hd
      change |((y g).2.2-g)/g ^ 4| ≤ B
      rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
      exact (le_add_of_nonneg_left (abs_nonneg _)).trans hd
    have hSpring : (enc g).2.2 = j := by
      change ((y g).2.1-κ)/g ^ 2 = j
      rw [hk]
      field_simp [hg.ne']
      ring
    refine ⟨?_, hSpring, nativeProfile_gradedCoordinates_reconstruct hg.ne' (y g)⟩
    rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, hSpring]
    exact max_le (haB.trans (le_max_left _ _)) (max_le (huB.trans (le_max_left _ _))
      (le_max_right _ _))
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε/(‖probe‖+1)
  have hδ : 0 < δ := by positivity
  filter_upwards [hBound, hF9 (max B |j|) δ hδ] with g hb hF
  have h := hF (enc g) hb.1
  rw [← hb.2.2] at h
  let w := q₀-nativeProfileNuisance A U K (enc g)
  have hw : probe w = probe q₀-j * probe K := by
    change probe (q₀-((enc g).1 • A + (enc g).2.1 • U + (enc g).2.2 • K)) = _
    simp only [map_sub, map_add, map_smul, hA, hU, hb.2.1, smul_eq_mul, mul_zero, zero_add]
  change dist (probe ((g ^ 4)⁻¹ • (fR g-fS (y g)))) (probe q₀-j * probe K) < ε
  rw [← hw, dist_eq_norm, ← map_sub]
  exact ((probe.le_opNorm _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg probe))).trans_lt
    (by dsimp only [δ]; rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < ‖probe‖+1)]
        nlinarith)

end C173.Call47
