/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173RookFourthRoot
public import LeanPool.C173.C173RookPathDensityEstimates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Strong native fourth contrast before taking its squared norm -/
@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
namespace C173.RookPath
open Pathwise Hierarchy
open Call38 (pairStiffness)

variable {Ω Ω' X X' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [MeasurableSpace X] [MeasurableSpace X'] {P : Measure Ω} {P' : Measure Ω'}
  {M : Measure X} {M' : Measure X'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
  [IsProbabilityMeasure M] [IsProbabilityMeasure M']

/-- The actual T5 fourth contrast converges strongly to half the same
native path coefficient before one squares its Hilbert norm. The target
laws are the original Gibbs quartic trajectories for the physical
positive half-line. No norm-limit-to-vector-limit inference. -/
theorem native_profile_strong_unshifted_fourth_contrast {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (pairStiffness .rook α κ) 0 0 T)
    (S : GibbsQuarticPath P' (pairStiffness .shrikhande α κ) 0 0 T)
    (hiR : R.InitialNoiseIndependent) (hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H)
    (R' : ∀ u : ℝ, 0 < u → GibbsQuarticPath M (pairStiffness .rook α κ) (fun _ ↦ u) 0 T)
    (S' : ∀ u : ℝ, 0 < u → GibbsQuarticPath M' (pairStiffness .shrikhande α κ) (fun _ ↦ u) 0 T) :
    let Q := homogeneousObservedLaw (H := H) R
    let q := nativePathFourth (H := H) R S
    let r (u : ℝ) (y : Call34.BrightPath H) :=
      ((positiveWindowLawFamily Q R' u).rnDeriv Q y).toReal
    let s (u : ℝ) (y : Call34.BrightPath H) :=
      ((positiveWindowLawFamily Q S' u).rnDeriv Q y).toReal
    let e (u : ℝ) (y : Call34.BrightPath H) :=
      (u ^ 4)⁻¹ * (Real.sqrt (r u y)-Real.sqrt (s u y))-q y/2
    MemLp q 2 Q ∧ (∀ᶠ u in 𝓝[Set.Ioi (0 : ℝ)] 0, MemLp (e u) 2 Q) ∧
      Tendsto (fun u ↦ ∫ y, (e u y) ^ 2 ∂Q) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := by
  dsimp only
  let Q := homogeneousObservedLaw (H := H) R
  let q := nativePathFourth (H := H) R S
  let : IsProbabilityMeasure Q := harmonic_path_probability R hH
  have hQS : Q = homogeneousObservedLaw (H := H) S := coefficient_common_reference hα hκ.le
    hT hH R S hiR hiS
  let r (u : ℝ) (y : Call34.BrightPath H) := ((positiveWindowLawFamily Q R' u).rnDeriv Q y).toReal
  let s (u : ℝ) (y : Call34.BrightPath H) := ((positiveWindowLawFamily Q S' u).rnDeriv Q y).toReal
  obtain ⟨hq, δ, C, hδ, hC, hE⟩ := native_path_fourth_density_error (M := M) (M' := M')
    hα hκ.le hT R S hiR hiS hH
  obtain ⟨δR, A, hδR, hA, hNearR⟩ := pair_path_rn_near_one (M := M) .rook hα hκ.le hT hH 10
    (by decide) R hiR
  obtain ⟨δS, B, hδS, hB, hNearS⟩ := pair_path_rn_near_one (M := M') .shrikhande hα hκ.le hT
    hH 10 (by decide) S hiS
  let ε := min δ (min δR δS)
  have hε : 0 < ε := lt_min hδ (lt_min hδR hδS)
  have hRp (u : ℝ) (hu : 0 < u) : positiveWindowLawFamily Q R' u = homogeneousObservedLaw (H
    := H) (R' u hu) :=
    positiveWindowLawFamily_pos Q R' hu
  have hSp (u : ℝ) (hu : 0 < u) : positiveWindowLawFamily Q S' u = homogeneousObservedLaw (H
    := H) (S' u hu) :=
    positiveWindowLawFamily_pos Q S' hu
  have hErr (u : ℝ) (hu : 0 < u) (hU : u ≤ ε) :
      let E := fun y ↦ r u y-s u y-u ^ 4 * q y
      MemLp E 2 Q ∧ lpNorm E 2 Q ≤ C * u ^ 5 := by
    simpa only [r, s, hRp u hu, hSp u hu] using hE u hu (hU.trans (min_le_left _ _)) (R' u
      hu) (S' u hu)
  have hr₁ (u : ℝ) (hu : 0 < u) (hU : u ≤ ε) :
      eLpNorm (fun y ↦ r u y-1) 10 Q ≤ ENNReal.ofReal (A * u) := by
    simpa only [r, hRp u hu, Nat.cast_ofNat] using hNearR u hu ((hU.trans (min_le_right _
      _)).trans (min_le_left _ _)) (R' u hu)
  have hs₁ (u : ℝ) (hu : 0 < u) (hU : u ≤ ε) :
      eLpNorm (fun y ↦ s u y-1) 10 Q ≤ ENNReal.ofReal (B * u) := by
    have hh := hNearS u hu ((hU.trans (min_le_right _ _)).trans (min_le_right _ _)) (S' u hu)
    dsimp only at hh
    rw [← hQS] at hh
    simpa only [s, hSp u hu, Nat.cast_ofNat] using hh
  have hm (V : ℝ → Measure (Call34.BrightPath H)) (u : ℝ) :
      Measurable (fun y ↦ ((V u).rnDeriv Q y).toReal) :=
    ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv _ _)
  obtain ⟨hRootM, hRoot⟩ := fourth_root_from_actual_error (hm _) (hm _)
    (fun _ _ ↦ ⟨ENNReal.toReal_nonneg, ENNReal.toReal_nonneg⟩) hq hε hC hA hB hErr hr₁ hs₁
  exact ⟨hq, hRootM, hRoot⟩

end C173.RookPath
