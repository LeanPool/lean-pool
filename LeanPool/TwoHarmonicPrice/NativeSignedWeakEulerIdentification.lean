/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeWeakWindowUniqueness

/-! # Identification of a supplied weak path with the fixed signed Euler limit -/
@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory Topology

namespace C201.AppendixB.Path

/-- The canonical signed Euler limit is a native weak solution, and every
supplied native weak solution with the same initial lift and original
driver agrees with that fixed limit at all times on a common full-measure
set. The supplied filtration is used for both processes. -/
theorem native_periodic_signed_euler_identifies_weak_solution {Ω d m : Type*}
    [M : MeasurableSpace Ω] [Fintype d] [Fintype m] (P : Measure Ω)
    [IsProbabilityMeasure P] {a b : ℝ} (ab : a ≤ b) (F : Icc a b → MeasurableSpace Ω)
    (W : Icc a b → Ω → m → ℝ) (wd : NativeWindowDriverWitness P F W)
    (Wcont : ∀ᵐ ω ∂P, ∀ j, Continuous (fun t => W t ω j)) (sign : NativeCurrentSign)
    (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → d → m → ℝ) (Y : Ω → d → ℝ)
    (Ym : @Measurable Ω (d → ℝ) (F ⟨a, left_mem_Icc.2 ab⟩) _ Y) (period : d → ℝ)
    (pp : ∀ i, 0 < period i) (βc : ∀ i, ContDiff ℝ 1 (fun x => β x i))
    (vc : ∀ i, ContDiff ℝ 1 (fun x => v x i)) (sc : ∀ i j, ContDiff ℝ 1 (fun x => σ x i j))
    (βp : ∀ x z, β (x + nativeRectPeriod period z) = β x)
    (vp : ∀ x z, v (x + nativeRectPeriod period z) = v x)
    (sp : ∀ x z, σ (x + nativeRectPeriod period z) = σ x) :
    let A (n : ℕ) (t : Icc a b) :=
      nativeSignedLiftEulerPath sign β v σ (nativeUniformPhysicalDate a b n)
        (fun s => W (projIcc a b ab s)) Y n t
    let X := nativeEulerPathLimit A
    NativeWindowWeakSolution P ab F W (nativeLiftSignedDrift sign β v) σ Y X ∧
      ∀ Z : Icc a b → Ω → d → ℝ,
        NativeWindowWeakSolution P ab F W (nativeLiftSignedDrift sign β v) σ Y Z →
          ∀ᵐ ω ∂P, ∀ t, Z t ω = X t ω := by
  classical
  let A (n : ℕ) (t : Icc a b) :=
    nativeSignedLiftEulerPath sign β v σ (nativeUniformPhysicalDate a b n)
      (fun s => W (projIcc a b ab s)) Y n t
  let X := nativeEulerPathLimit A
  let drift := nativeLiftSignedDrift sign β v
  obtain ⟨_, rfl, xm, _, xc, _, _, _, _⟩ :=
    native_periodic_signed_euler_continuous_adapted_limit P ab F W wd Wcont sign β v σ Y Ym
      period pp βc vc sc βp vp sp
  have hX : NativeWindowWeakSolution P ab F W drift σ Y X := by
    refine ⟨xm, xc, ?_⟩
    intro r i
    obtain ⟨J, I, cv, unique, ae, _, id⟩ :=
      native_periodic_signed_euler_integral_all_dates P ab F W wd Wcont sign β v σ Y Ym period
        pp βc vc sc βp vp sp i
    refine ⟨J r, ⟨cv r, ?_⟩, fun u hu => unique r u hu.1⟩
    filter_upwards [ae r] with ω hω
    simp only [nativePrefixDriftIntegral]
    rw [← hω]
    exact id r ω
  have dc (i : d) : ContDiff ℝ 1 (fun x => drift x i) :=
    (βc i).add (contDiff_const.mul (vc i))
  have dp (x : d → ℝ) (z : d → ℤ) : drift (x + nativeRectPeriod period z) = drift x := by
    funext i
    simp only [drift, nativeLiftSignedDrift, βp, vp]
  obtain ⟨C, Lb, Ls, C0, bb, sb, bl, sl⟩ :=
    native_periodic_lift_euler_coefficients period pp drift σ dc sc dp sp
  refine ⟨hX, ?_⟩
  intro Z hZ
  exact
    nativeWeakWindow_indistinguishable P ab F W wd drift σ Y Z X hZ hX C Lb Ls C0
      (fun i => (dc i).continuous) bb (fun i j => (sc i j).continuous.measurable) sb bl sl

end C201.AppendixB.Path
