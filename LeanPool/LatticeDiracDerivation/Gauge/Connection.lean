/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanGaugeDerivation at commit
a45d64dff55ceb987c238a5996aa9732f9dd1b28.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.NativeAction
public import LeanPool.LatticeDiracDerivation.Gauge.Coupling
public import LeanPool.LatticeDiracDerivation.Gauge.Maxwell

/-! # Link exponentials, minimal coupling and curvature -/

@[expose] public section
namespace LeanGauge
open LeanDirac
noncomputable section

open Complex

/-- k is the product of signed charge and the component of the one-form. -/
def parallelPhase (k : ℝ) (h : ℝ) := Complex.exp (-I * (k : ℂ) * h)

theorem phase_unit (k h : ℝ) : ‖parallelPhase k h‖ = 1 := by
  simp [parallelPhase, Complex.norm_exp]

/-- Product rule at zero physical displacement. -/
theorem transported_derivative (f : ℝ → ℂ) (v : ℂ) (k : ℝ)
    (hf : HasDerivAt f v 0) :
    HasDerivAt (fun h => parallelPhase k h * f h) (v - I * k * f 0) 0 := by
  have he := ((Complex.ofRealCLM.hasDerivAt :
    HasDerivAt Complex.ofRealCLM _ (0 : ℝ)).const_mul (-I * (k : ℂ))).cexp
  convert he.mul hf using 1
  · funext x
    rfl
  · simp [sub_eq_add_neg, add_comm]

/-- A mode with momentum p acquires p − qA when the link is supplied. -/
theorem momentum_shift (p q a : ℝ) (z : ℂ) :
    HasDerivAt (fun h => parallelPhase (q*a) h * (Complex.exp (I*p*h) * z))
      (I*(p-q*a)*z) (0 : ℝ) := by
  have he := ((Complex.ofRealCLM.hasDerivAt :
    HasDerivAt Complex.ofRealCLM _ (0 : ℝ)).const_mul (I * (p : ℂ))).cexp
  have d : HasDerivAt (fun h : ℝ => Complex.exp (I*p*h)*z) (I*p*z) 0 := by
    simpa using he.mul_const z
  convert transported_derivative _ _ (q*a) d using 1
  simp
  ring

/-- Four oriented link factors around a coordinate square. -/
def plaquette (q h : ℝ) (a : Potential) (i j : Axis) (x : Site4) :=
  parallelPhase (q*a i x) h * parallelPhase (q*a j (x+step i)) h *
    parallelPhase (-(q*a i (x+step j))) h * parallelPhase (-(q*a j x)) h

theorem flux (q h : ℝ) (hh : h ≠ 0) (a : Potential) (i j : Axis) (x : Site4) :
    plaquette q h a i j x = parallelPhase (q * field h a i j x) (h^2) := by
  unfold plaquette parallelPhase field D
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp [hh]
  ring

theorem flux_invariant (q h : ℝ) (hh : h ≠ 0) (a : Potential) (s : Site4 → ℝ)
    (i j : Axis) (x : Site4) :
    plaquette q h (fun k y => a k y + D h k s y) i j x = plaquette q h a i j x := by
  rw [flux q h hh, field_invariant, flux q h hh]

/-- Local time-dependent phase cancellation with scalar potential convention
i ∂t ψ = H ψ + q V ψ and gauge change V ↦ V − ∂t s. -/
theorem temporal_covariance (u f : ℝ → ℂ) (t q v ds : ℝ) (df Hf : ℂ)
    (hu : HasDerivAt u (I * q * ds * u t) t) (hf : HasDerivAt f df t)
    (eq : I * df = Hf + q * v * f t) :
    ∃ w, HasDerivAt (fun r => u r * f r) w t ∧
      I * w = u t * Hf + q * (v - ds) * (u t * f t) := by
  refine ⟨_, hu.mul hf, ?_⟩
  rw [show Hf = I*df - q*v*f t from by rw [eq]; ring]
  linear_combination (q*ds*u t*f t) * Complex.I_sq

end
end LeanGauge
