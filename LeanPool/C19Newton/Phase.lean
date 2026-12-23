/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19FieldSectors.Stage2.PointSource

/-! # Phase -/

@[expose] public section

/-! Temporal response on the exact populated point family. -/

noncomputable section
namespace LeanNewton
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open scoped LeanEinstein.Stage2

/-- Ratio measured on two committed layers of the aligned material field. -/
def observed (n : ℕ) (i : Site) (s : ℝ) : ℂ :=
  (history s (n+1)).psi i 2 / (history s n).psi i 2

/-- The local effective temporal load of the populated point state. -/
def load (i : Site) (s : ℝ) : ℝ :=
  radius s (c19SliceKernel i) ^ 2 +
    population s (c19SliceKernel i) (FlatClock.L c19SliceKernel i)

/-- The corresponding harmonic temporal phase root. -/
def root (i : Site) (s : ℝ) : ℂ := V2.harmonicPhaseStep (1/19) (load i s)

/-- One history, one clock, every layer. The field quotient has a nonzero denominator. -/
theorem readout :
    ∀ᶠ s : ℝ in 𝓝 0, Stage1.FreelyEvolves (1/19) (history s) ∧
      ∀ n i, (history s n).psi i 2 ≠ 0 ∧ observed n i s = root i s ∧
        V37CycleClockLoad.clock (history s n) i = radius s (c19SliceKernel i)/19 := by
  filter_upwards [point_histories] with s hs
  refine ⟨hs.1, fun n i => ?_⟩
  have nz : (history s n).psi i 2 ≠ 0 := by
    have pos := (hs.2 n).1 i
    intro h
    have allZero : (history s n).psi i = fun _ => 0 := by
      funext k
      fin_cases k
      · simp [history, bodyHistory, V37WeakSourceBalance.rotatingLayers, c3ScaleComplex,
          haloDirection, basis]
      · simp [history, bodyHistory, V37WeakSourceBalance.rotatingLayers, c3ScaleComplex,
          haloDirection, basis]
      · exact h
    simp [allZero, density] at pos
  refine ⟨nz, ?_, (hs.2 n).2.1 i⟩
  apply (div_eq_iff nz).mpr
  simp only [history, bodyHistory, V37WeakSourceBalance.rotatingLayers,
    c3ScaleComplex, V2.clockAmplitude, root, load, pow_succ]
  ring

theorem load_zero (i : Site) : load i 0 = χref^2 + bath := by
  simp [load, population, radius, K]

/-- Exterior load derivative including the response of the background population. -/
theorem load_slope (i : Site) (hi : i ≠ 0) :
    HasDerivAt (load i) (-2 * χref * (1-Stage2.slope) * c19SliceKernel i) 0 := by
  have lap : FlatClock.L c19SliceKernel i = 0 :=
    (c19_slice_kernel_fundamental i).trans (ite_eq_right hi)
  have dr : HasDerivAt (fun s : ℝ => χref-s*c19SliceKernel i)
      (0-1*c19SliceKernel i) 0 :=
    (hasDerivAt_const 0 (χref:ℝ)).sub ((hasDerivAt_id' 0).mul_const _)
  have dy := dr.pow 2
  have dw := ((((dy.sub_const (19^2)).pow 5).const_mul 3).div_const (19^8))
  unfold load population
  simp only [lap, mul_zero, zero_div, add_zero]
  convert dy.add (dw.const_sub K) using 1
  · rfl
  · simp only [Pi.pow_apply, Stage2.slope]
    ring

/-- The linear sensitivity of the phase cosine to clock deficit. -/
def sensitivity : ℝ := (1/19)^2 * χref^2 * (1-Stage2.slope)

theorem sensitivity_pos : 0 < sensitivity := by norm_num [sensitivity, Stage2.slope]

theorem root_slope (i : Site) (hi : i ≠ 0) :
    HasDerivAt (fun s => (root i s).re)
      (sensitivity * (c19SliceKernel i / χref)) 0 := by
  convert ((((load_slope i hi).const_mul ((1/19)^2)).div_const 2).const_sub 1) using 1
  · rfl
  · unfold sensitivity
    ring

/-- Compare measured phase cosine to the clock on the very same background. -/
theorem measured_slope (n : ℕ) (i : Site) (hi : i ≠ 0) :
    HasDerivAt (fun s => (observed n i s).re)
      (sensitivity * deriv (fun s => relativeDent s n i) 0) 0 := by
  rw [((measured_point_response n).2.1 i).deriv]
  apply (root_slope i hi).congr_of_eventuallyEq
  filter_upwards [readout] with s h
  exact congrArg Complex.re (h.2 n i).2.1

end LeanNewton
end
