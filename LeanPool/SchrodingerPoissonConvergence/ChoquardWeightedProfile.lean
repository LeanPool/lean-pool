/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.ChoquardCartesianEquations
public import LeanPool.SchrodingerPoissonConvergence.RadialProductWeights
public import LeanPool.SchrodingerPoissonConvergence.StandingWeightedCertificate

/-! # One actual Choquard profile supplies all weighted spatial data -/

@[expose] public section

namespace C19SchrodingerPoisson

open Set Filter Finset LeanDirac C19Core.CoarseGraining
open scoped Topology ContDiff
noncomputable section

/-- Cartesian matter profile with the standing Schrödinger–Poisson amplitude scaling. -/
def choquardMatterProfile (a t₀ : ℝ) : MacroPoint → ℝ :=
  radialCartesian (fun s => (6 * Real.sqrt 2 / 19) * (choquardSquaredPath a t₀ s).1)

/-- Cartesian regulator profile shifted to vanish at infinity and rescaled. -/
def choquardRegulatorProfile (a t₀ L : ℝ) : MacroPoint → ℝ :=
  radialCartesian (fun s => (6 / 19 : ℝ) * ((choquardSquaredPath a t₀ s).2 - L))

/-- Standing slow frequency obtained from the asymptotic radial potential. -/
def choquardFrequency (L : ℝ) : ℝ := -(6 / 19 : ℝ) * (L - 1)

private theorem coord_le_one (j : Fin 3) (n : C19Neighbor) :
    |(c19Coord j n : ℝ)| ≤ 1 := by
  fin_cases j <;> fin_cases n <;> norm_num [c19Coord]

theorem choquard_weighted_standing_profile :
    ∃ a > 0, ∃ t₀ : ℝ, ∃ L > 1, ∃ C ≥ 0,
      StandingWeightedProfile (choquardMatterProfile a t₀) (choquardRegulatorProfile a t₀ L)
        (choquardFrequency L) C ∧
      choquardMatterProfile a t₀ 0 = (6 * Real.sqrt 2 / 19) * a := by
  obtain ⟨a, ha, t₀, h₀, hG⟩ := choquard_exists_global_decreasing
  have ha₀ : 0 < a := (by norm_num : (0 : ℝ) < 1 / 2).trans_le ha.1
  have hM : 1 ≤ (501 : ℝ) := by norm_num
  have haM : |a| ≤ (501 : ℝ) := by
    rw [abs_of_pos ha₀]
    exact ha.2
  obtain ⟨L, hL, C, hC, R, hR, _, hTail⟩ := choquard_global_coulomb_bound a 501 t₀ ha₀ hM haM h₀ hG
  let U := fun s => (choquardSquaredPath a t₀ s).1
  let W := fun s => (choquardSquaredPath a t₀ s).2
  let V := fun s => W s - L
  have hSmooth := choquard_squared_path_smooth_on_nonnegative a 501 t₀ hM haM h₀ hG
  have hU (s : ℝ) (hs : 0 ≤ s) : ContDiffAt ℝ ∞ U s := (hSmooth s hs).1
  have hW (s : ℝ) (hs : 0 ≤ s) : ContDiffAt ℝ ∞ W s := (hSmooth s hs).2
  have hV (s : ℝ) (hs : 0 ≤ s) : ContDiffAt ℝ ∞ V s := (hW s hs).sub contDiffAt_const
  obtain ⟨hUe, _, _, hW₂, hW₃, hW₄, hW₁⟩ :=
    choquard_squared_weighted_derivatives a 501 t₀ ha₀ hM haM h₀ hG
  have hFastNat (j : ℕ) (hj : j ≤ 4) : ExteriorBound (iteratedDeriv j U) 4 := by
    interval_cases j <;> simp only [iteratedDeriv_zero, iteratedDeriv_succ] <;> first
      | exact (hUe 4).1
      | exact (hUe 4).2.1
      | exact (hUe 4).2.2.1
      | exact (hUe 4).2.2.2.1
      | exact (hUe 4).2.2.2.2
  have hFast (j : Fin 5) := hFastNat j (Nat.lt_succ_iff.mp j.isLt)
  have hUC (j : Fin 5) : ∃ K ≥ 0, RadialWeight (iteratedDeriv (j : ℕ) U) 7 K :=
    global_radial_weight_of_exterior _ 7 4 (by decide) (scalar_jet_continuous U hU _) (hFast j)
  choose KU hKU hUB using hUC
  let K := ∑ j, KU j
  have hK : 0 ≤ K := sum_nonneg (fun j _ => hKU j)
  have hUAll (j : ℕ) (hj : j ≤ 4) : RadialWeight (iteratedDeriv j U) 7 K :=
    (hUB ⟨j, by omega⟩).larger (single_le_sum (fun j _ => hKU j) (mem_univ _))
  have hv₀ : ∃ K ≥ 0, RadialWeight V 1 K := by
    apply global_radial_weight _ _ (fun s hs => (hV s hs).continuousAt.continuousWithinAt)
    refine ⟨C, hC.le, ?_⟩
    filter_upwards [Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop R),
      eventually_ge_atTop (1 : ℝ)] with s hs hs₁
    have hs₀ := zero_lt_one.trans_le hs₁
    obtain ⟨hPos, hBound, _⟩ := hTail (Real.sqrt s) hs
    change |(choquardSquaredPath a t₀ s).2 - L| * (Real.sqrt s) ^ 1 ≤ C
    rw [choquardSquaredPath, ite_eq_right hs₀.not_gt, pow_one, abs_sub_comm, abs_of_nonneg hPos]
    exact (le_div_iff₀ (Real.sqrt_pos.2 hs₀)).mp hBound
  have hDer : deriv V = deriv W := funext (fun _ => deriv_sub_const L)
  obtain ⟨K₀, hK₀, hV₀⟩ := hv₀
  obtain ⟨K₁, hK₁, hV₁⟩ := global_radial_weight (deriv W) 3
      (by simpa only [iteratedDeriv_one] using scalar_jet_continuous W hW 1) hW₁
  obtain ⟨K₂, hK₂, hV₂⟩ := global_radial_weight_of_exterior (deriv (deriv W)) 3 2 (by decide)
    (by simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using
      scalar_jet_continuous W hW 2) hW₂
  obtain ⟨K₃, hK₃, hV₃⟩ := global_radial_weight_of_exterior (deriv (deriv (deriv W))) 5 3 (by
    decide)
    (by simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using
      scalar_jet_continuous W hW 3) hW₃
  obtain ⟨K₄, hK₄, hV₄⟩ := global_radial_weight_of_exterior (deriv (deriv (deriv (deriv W)))) 7 4
    (by decide)
    (by simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using
      scalar_jet_continuous W hW 4) hW₄
  let J := K₀ + K₁ + K₂ + K₃ + K₄
  have hJ : 0 ≤ J := by positivity
  have hVamp : RadialWeight V 1 J := hV₀.larger (by dsimp only [J]; linarith)
  have hCapsV : RadialJetCaps V J := by
    constructor
    · rw [hDer]
      exact hV₁.larger (by dsimp only [J]; linarith)
    · rw [hDer]
      exact hV₂.larger (by dsimp only [J]; linarith)
    · rw [hDer]
      exact hV₃.larger (by dsimp only [J]; linarith)
    · rw [hDer]
      exact hV₄.larger (by dsimp only [J]; linarith)
  have hVAll (j : ℕ) (hj : j ≤ 4) : RadialWeight (iteratedDeriv j V) 0 J := by
    interval_cases j
    · simpa only [iteratedDeriv_zero] using hVamp.weaker (by decide : 0 ≤ 1)
    · simpa only [iteratedDeriv_one] using hCapsV.first.weaker (by decide : 0 ≤ 3)
    · simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using
      hCapsV.second.weaker (by decide : 0 ≤ 3)
    · simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using
      hCapsV.third.weaker (by decide : 0 ≤ 5)
    · simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using
      hCapsV.fourth.weaker (by decide : 0 ≤ 7)
  let c := 6 * Real.sqrt 2 / 19
  let d := (6 / 19 : ℝ)
  let A := fun s => c * U s
  let B := fun s => d * V s
  let P := fun s => B s * A s
  have hA (s : ℝ) (hs : 0 ≤ s) : ContDiffAt ℝ ∞ A s := contDiffAt_const.mul (hU s hs)
  have hB (s : ℝ) (hs : 0 ≤ s) : ContDiffAt ℝ ∞ B s := contDiffAt_const.mul (hV s hs)
  have hP (s : ℝ) (hs : 0 ≤ s) : ContDiffAt ℝ ∞ P s := (hB s hs).mul (hA s hs)
  have hAC (j : ℕ) (hj : j ≤ 4) : RadialWeight (iteratedDeriv j A) 7 (|c| * K) := by
    intro s hs
    rw [show iteratedDeriv j A s = c * iteratedDeriv j U s from iteratedDeriv_const_mul_field c U]
    exact (hUAll j hj).timesConst c s hs
  have hBC (j : ℕ) (hj : j ≤ 4) : RadialWeight (iteratedDeriv j B) 0 (|d| * J) := by
    intro s hs
    rw [show iteratedDeriv j B s = d * iteratedDeriv j V s from iteratedDeriv_const_mul_field d V]
    exact (hVAll j hj).timesConst d s hs
  have hPC := product_radial_jets B A (|d| * J) (|c| * K) (by positivity) (by positivity) hB hA hBC
    hAC
  let S := |c| * K+|d| * J + 16 * (|d| * J) * (|c| * K)
  have hS : 0 ≤ S := by positivity
  have haS : |c| * K ≤ S := by
    dsimp only [S]
    have h₁ : 0 ≤ |d| * J := mul_nonneg (abs_nonneg d) hJ
    have h₂ : 0 ≤ 16 * (|d| * J) * (|c| * K) := by positivity
    linarith only [h₁, h₂]
  have hbS : |d| * J ≤ S := by
    dsimp only [S]
    have h₁ : 0 ≤ |c| * K := mul_nonneg (abs_nonneg c) hK
    have h₂ : 0 ≤ 16 * (|d| * J) * (|c| * K) := by positivity
    linarith only [h₁, h₂]
  have hpS : 16 * (|d| * J) * (|c| * K) ≤ S := le_add_of_nonneg_left (by positivity)
  have hAC' (j : ℕ) (hj : j ≤ 4) := (hAC j hj).larger haS
  have hPC' (j : ℕ) (hj : j ≤ 4) := (hPC j hj).larger hpS
  have hCaps (F : ℝ → ℝ) (h : ∀ j ≤ 4, RadialWeight (iteratedDeriv j F) 7 S) :
      RadialJetCaps F S := by
    constructor
    · simpa only [iteratedDeriv_one] using (h 1 (by decide)).weaker (by decide : 3 ≤ 7)
    · simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using (h 2 (by
      decide)).weaker (by decide : 3 ≤ 7)
    · simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using (h 3 (by
      decide)).weaker (by decide : 5 ≤ 7)
    · simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using h 4 (by decide)
  have hBV : RadialJetCaps B S := by
    have hbD : deriv B = fun s => d * deriv V s := deriv_const_mul_field' d
    constructor
    · simpa only [hbD] using (hCapsV.first.timesConst d).larger hbS
    · rw [hbD, deriv_const_mul_field']
      exact (hCapsV.second.timesConst d).larger hbS
    · rw [hbD, deriv_const_mul_field', deriv_const_mul_field']
      exact (hCapsV.third.timesConst d).larger hbS
    · rw [hbD, deriv_const_mul_field', deriv_const_mul_field', deriv_const_mul_field']
      exact (hCapsV.fourth.timesConst d).larger hbS
  have hLine (F : ℝ → ℝ) (hF : ∀ s ≥ 0, ContDiffAt ℝ ∞ F s) (h : RadialJetCaps F S)
      (x : MacroPoint) (n : C19Neighbor) (t : ℝ) (ht : |t| ≤ 1) :=
    radial_cartesian_weighted_lines F S hS hF h x (fun j => (c19Coord j n : ℝ)) t
      (fun j => coord_le_one j n) ht
  have hLap (F : ℝ → ℝ) (hF : ∀ s ≥ 0, ContDiffAt ℝ ∞ F s)
      (h : ∀ j ≤ 4, RadialWeight (iteratedDeriv j F) 7 S) (x : MacroPoint) :
      |continuumLap (radialCartesian F) x| ≤ (640 * S) / (1 + macroTaxicab x) ^ 3 := by
    apply radial_cartesian_weighted_laplacian F S hS hF _ _ x
    · exact (hCaps F h).first
    · simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using (h 2 (by
      decide)).weaker (by decide : 5 ≤ 7)
  have hPDE := choquard_cartesian_standing_equations a 501 t₀ 1 L hM haM h₀ hG
  have hEq₁ : radialCartesian A = choquardMatterProfile a t₀ := rfl
  have hEq₂ : radialCartesian B = choquardRegulatorProfile a t₀ L := rfl
  have hProd : radialCartesian P = fun x => choquardRegulatorProfile a t₀ L x *
    choquardMatterProfile a t₀ x := rfl
  let C' := 204288 * S
  have hm (i : ℕ) (hi : i ≤ 204288) : (i : ℝ) * S ≤ C' :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hS
  have hDen (x : MacroPoint) : 0 ≤ 1 + macroTaxicab x :=
    add_nonneg zero_le_one (sum_nonneg (fun j _ => abs_nonneg (x j)))
  refine ⟨a, ha₀, t₀, L, hL, C', by positivity, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [choquardMatterProfile] using hPDE.1.of_le (by simp : (4 : ℕ∞ω) ≤ ∞)
    · simpa [choquardRegulatorProfile] using hPDE.2.1.of_le (by simp : (4 : ℕ∞ω) ≤ ∞)
    · simpa [choquardMatterProfile, choquardRegulatorProfile, choquardFrequency] using hPDE.2.2.1
    · simpa [choquardMatterProfile, choquardRegulatorProfile] using hPDE.2.2.2
    · intro x
      rw [← hEq₁]
      apply (radial_cartesian_weighted_value A 3 S hS _ x).trans
      · exact div_le_div_of_nonneg_right (by norm_num; exact hm 64 (by decide)) (pow_nonneg (hDen
        x) _)
      · simpa only [iteratedDeriv_zero] using (hAC' 0 (by decide)).weaker (by decide : 3 ≤ 7)
    · intro x
      rw [← hEq₂]
      apply (radial_cartesian_weighted_value B 1 S hS ((hVamp.timesConst d).larger hbS) x).trans
      have h : (4 : ℝ) * S ≤ C' := by dsimp only [C']; linarith only [hS]
      simpa only [pow_one] using div_le_div_of_nonneg_right h (hDen x)
    · intro x
      rw [← hEq₁]
      exact (hLap A hA hAC' x).trans (div_le_div_of_nonneg_right (hm 640 (by decide)) (pow_nonneg
        (hDen x) _))
    · intro x
      rw [← hProd]
      exact (hLap P hP hPC' x).trans (div_le_div_of_nonneg_right (hm 640 (by decide)) (pow_nonneg
        (hDen x) _))
    · intro x n t ht
      rw [← hEq₁]
      exact (hLine A hA (hCaps A hAC') x n t ht).1.trans
        (div_le_div_of_nonneg_right (hm 96 (by decide)) (sq_nonneg _))
    · intro x n t ht
      rw [← hEq₂]
      exact (hLine B hB hBV x n t ht).1.trans
        (div_le_div_of_nonneg_right (hm 96 (by decide)) (sq_nonneg _))
    · intro x n t ht
      rw [← hEq₁]
      exact (hLine A hA (hCaps A hAC') x n t ht).2
    · intro x n t ht
      rw [← hEq₂]
      exact (hLine B hB hBV x n t ht).2
    · intro x n t ht
      rw [← hProd]
      exact (hLine P hP (hCaps P hPC') x n t ht).2
  · simp [choquardMatterProfile, radialCartesian, radiusSq, choquardSquaredPath, choquardRadialPath]

end
end C19SchrodingerPoisson
