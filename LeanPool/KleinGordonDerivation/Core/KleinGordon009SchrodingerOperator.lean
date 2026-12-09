/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanKleinGordonDerivation. -/
module

public import LeanPool.KleinGordonDerivation.Core.KleinGordon008SchrodingerLimit
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Free Schrodinger operator for finite mode sums -/

@[expose] public section

namespace KleinGordonFormal

noncomputable section
open Filter
open scoped Topology ComplexConjugate

/-- Complex scalar envelope on one slow-time and three slow-space coordinates. -/
abbrev ComplexWave := ℝ → ℝ → ℝ → ℝ → ℂ

/-! The arguments of `ComplexWave` in this stage are the slow coordinates
`T = h^2 * t_native` and `X = h * x_native` associated with the scaling in
Stage 8.  This interpretation is part of the readout, not a new lattice
field. -/

/-- Data specifying one complex Schrödinger plane-wave envelope. -/
structure ComplexModeSpec where
  /-- Complex amplitude of the envelope mode. -/
  amplitude : ℂ
  /-- Constant real phase offset. -/
  phase : ℝ
  /-- Spatial wave vector in slow coordinates. -/
  k : WaveVector

/-- Complex plane-wave envelope at a prescribed frequency. -/
def complexWaveAt (A : ℂ) (phase : ℝ) (k : WaveVector) (omega : ℝ) : ComplexWave :=
  fun t x y z => A * Complex.exp
    (Complex.I * (phase + k.1 * x + k.2.1 * y + k.2.2 * z - omega * t))

/-- Interpret one complex mode using a supplied frequency function. -/
def complexModeWith (freq : ComplexModeSpec → ℝ) (m : ComplexModeSpec) : ComplexWave :=
  complexWaveAt m.amplitude m.phase m.k (freq m)

/-- Finite sum of complex modes using a supplied frequency function. -/
def complexWavesWith (freq : ComplexModeSpec → ℝ)
    (modes : List ComplexModeSpec) : ComplexWave :=
  fun t x y z => (modes.map fun m => complexModeWith freq m t x y z).sum

/-- Finite mode sum using the limiting Schrödinger frequency. -/
def schrodingerWaveSum (modes : List ComplexModeSpec) : ComplexWave :=
  complexWavesWith (fun m => schrodingerSymbol m.k) modes

/-- Finite mode sum using the exact scaled rest-envelope frequency. -/
def scaledEnvelopeWaveSum (h : ℝ) (modes : List ComplexModeSpec) : ComplexWave :=
  complexWavesWith (fun m => scaledEnvelopeFrequency h m.k) modes

/-- Second derivative of a one-dimensional complex function. -/
def complexSecond (f : ℝ → ℂ) (s : ℝ) : ℂ := deriv (deriv f) s

/-- Cartesian spatial Laplacian of a complex envelope. -/
def complexLaplacian (f : ComplexWave) (t x y z : ℝ) : ℂ :=
  complexSecond (fun a => f t a y z) x +
  complexSecond (fun a => f t x a z) y +
  complexSecond (fun a => f t x y a) z

/-- Free Schrödinger operator with its coefficient inherited from the KG limit. -/
def schrodingerOperator (f : ComplexWave) (t x y z : ℝ) : ℂ :=
  Complex.I * deriv (fun a => f a x y z) t +
    (speedSq / (2 * chi0) : ℝ) * complexLaplacian f t x y z

theorem affine_cexp_deriv (A : ℂ) (a b x : ℝ) :
    HasDerivAt (fun z : ℝ => A * Complex.exp (Complex.I * (a + b * z)))
      (A * (Complex.I * (b : ℂ)) * Complex.exp (Complex.I * (a + b * x))) x := by
  have hr : HasDerivAt (fun z : ℝ => a + b * z) b x := by
    simpa using (((hasDerivAt_id x).const_mul b).const_add a)
  have hc : HasDerivAt (fun z : ℝ => ((a + b * z : ℝ) : ℂ)) (b : ℂ) x :=
    hr.ofReal_comp
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    (hc.const_mul Complex.I).cexp.const_mul A

theorem complex_I_real_factor_square (b : ℝ) :
    (Complex.I * (b : ℂ)) * (Complex.I * (b : ℂ)) = -((b : ℂ) ^ 2) := by
  calc
    (Complex.I * (b : ℂ)) * (Complex.I * (b : ℂ)) =
        (Complex.I * Complex.I) * ((b : ℂ) * (b : ℂ)) := by ring
    _ = -((b : ℂ) ^ 2) := by rw [Complex.I_mul_I]; ring

private theorem hasDerivAt_complex_list_sum (ms : List α) (f f' : α → ℝ → ℂ)
    (h : ∀ m x, HasDerivAt (f m) (f' m x) x) (x : ℝ) :
    HasDerivAt (fun z => (ms.map fun m => f m z).sum)
      (ms.map fun m => f' m x).sum x := by
  induction ms with
  | nil => simpa using hasDerivAt_const x (0 : ℂ)
  | cons m ms ih => convert (h m x).add ih using 1 <;> rfl

theorem first_affine_cexp_sum (ms : List α) (A : α → ℂ) (a b : α → ℝ) (x : ℝ) :
    deriv (fun z : ℝ => (ms.map fun m =>
      A m * Complex.exp (Complex.I * (a m + b m * z))).sum) x =
      (ms.map fun m => A m * (Complex.I * (b m : ℂ)) *
        Complex.exp (Complex.I * (a m + b m * x))).sum := by
  exact (hasDerivAt_complex_list_sum ms
    (fun m z => A m * Complex.exp (Complex.I * (a m + b m * z)))
    (fun m z => A m * (Complex.I * (b m : ℂ)) *
      Complex.exp (Complex.I * (a m + b m * z)))
    (fun m z => affine_cexp_deriv (A m) (a m) (b m) z) x).deriv

theorem second_affine_cexp_sum (ms : List α) (A : α → ℂ) (a b : α → ℝ) (x : ℝ) :
    complexSecond (fun z : ℝ => (ms.map fun m =>
      A m * Complex.exp (Complex.I * (a m + b m * z))).sum) x =
      (ms.map fun m => -((b m : ℂ) ^ 2) *
        (A m * Complex.exp (Complex.I * (a m + b m * x)))).sum := by
  have h₁ := hasDerivAt_complex_list_sum ms
    (fun m z => A m * Complex.exp (Complex.I * (a m + b m * z)))
    (fun m z => A m * (Complex.I * (b m : ℂ)) *
      Complex.exp (Complex.I * (a m + b m * z)))
    (fun m z => affine_cexp_deriv (A m) (a m) (b m) z)
  have h₂ := hasDerivAt_complex_list_sum ms
    (fun m z => A m * (Complex.I * (b m : ℂ)) *
      Complex.exp (Complex.I * (a m + b m * z)))
    (fun m z => -((b m : ℂ) ^ 2) *
      (A m * Complex.exp (Complex.I * (a m + b m * z))))
    (fun m z => by
      apply (affine_cexp_deriv (A m * (Complex.I * (b m : ℂ)))
        (a m) (b m) z).congr_deriv
      calc
        (A m * (Complex.I * (b m : ℂ))) * (Complex.I * (b m : ℂ)) *
            Complex.exp (Complex.I * (a m + b m * z)) =
            A m * ((Complex.I * (b m : ℂ)) * (Complex.I * (b m : ℂ))) *
              Complex.exp (Complex.I * (a m + b m * z)) := by ring
        _ = A m * (-((b m : ℂ) ^ 2)) *
              Complex.exp (Complex.I * (a m + b m * z)) := by
              rw [complex_I_real_factor_square]
        _ = -((b m : ℂ) ^ 2) *
              (A m * Complex.exp (Complex.I * (a m + b m * z))) := by ring)
  unfold complexSecond
  rw [show deriv (fun z : ℝ => (ms.map fun m =>
      A m * Complex.exp (Complex.I * (a m + b m * z))).sum) =
      (fun z : ℝ => (ms.map fun m => A m * (Complex.I * (b m : ℂ)) *
        Complex.exp (Complex.I * (a m + b m * z))).sum) from
    funext fun z => (h₁ z).deriv, (h₂ x).deriv]

private theorem first_complex_wave_slice (ms : List α) (A : α → ℂ)
    (a b : α → ℝ) (slice : ℝ → ℂ) (s : ℝ)
    (h : ∀ q, slice q = (ms.map fun m =>
      A m * Complex.exp (Complex.I * (a m + b m * q))).sum) :
    deriv slice s = (ms.map fun m => A m * (Complex.I * (b m : ℂ)) *
      Complex.exp (Complex.I * (a m + b m * s))).sum := by
  rw [funext h]
  exact first_affine_cexp_sum ms A a b s

private theorem second_complex_wave_slice (ms : List α) (A : α → ℂ)
    (a b : α → ℝ) (slice : ℝ → ℂ) (s : ℝ)
    (h : ∀ q, slice q = (ms.map fun m =>
      A m * Complex.exp (Complex.I * (a m + b m * q))).sum) :
    complexSecond slice s = (ms.map fun m => -((b m : ℂ) ^ 2) *
      (A m * Complex.exp (Complex.I * (a m + b m * s)))).sum := by
  rw [funext h]
  exact second_affine_cexp_sum ms A a b s

theorem complex_wave_sum_time (freq : ComplexModeSpec → ℝ)
    (ms : List ComplexModeSpec) (t x y z : ℝ) :
    deriv (fun a => complexWavesWith freq ms a x y z) t =
      (ms.map fun m => -(Complex.I * (freq m : ℂ)) *
        complexModeWith freq m t x y z).sum := by
  rw [first_complex_wave_slice ms ComplexModeSpec.amplitude
    (fun m => m.phase + m.k.1 * x + m.k.2.1 * y + m.k.2.2 * z)
    (fun m => -freq m) _ t]
  · apply congrArg List.sum
    apply List.map_congr_left
    intro m hm
    simp only [complexModeWith, complexWaveAt]
    push_cast
    ring_nf
  · intro q
    simp only [complexWavesWith, complexModeWith, complexWaveAt]
    apply congrArg List.sum
    apply List.map_congr_left
    intro m hm
    push_cast
    ring_nf

private theorem complex_wave_sum_x (freq : ComplexModeSpec → ℝ)
    (ms : List ComplexModeSpec) (t x y z : ℝ) :
    complexSecond (fun a => complexWavesWith freq ms t a y z) x =
      (ms.map fun m => -((m.k.1 : ℂ) ^ 2) *
        complexModeWith freq m t x y z).sum := by
  rw [second_complex_wave_slice ms ComplexModeSpec.amplitude
    (fun m => m.phase + m.k.2.1 * y + m.k.2.2 * z - freq m * t)
    (fun m => m.k.1) _ x]
  · apply congrArg List.sum
    apply List.map_congr_left
    intro m hm
    simp only [complexModeWith, complexWaveAt]
    push_cast
    ring_nf
  · intro q
    simp only [complexWavesWith, complexModeWith, complexWaveAt]
    apply congrArg List.sum
    apply List.map_congr_left
    intro m hm
    push_cast
    ring_nf

private theorem complex_wave_sum_y (freq : ComplexModeSpec → ℝ)
    (ms : List ComplexModeSpec) (t x y z : ℝ) :
    complexSecond (fun a => complexWavesWith freq ms t x a z) y =
      (ms.map fun m => -((m.k.2.1 : ℂ) ^ 2) *
        complexModeWith freq m t x y z).sum := by
  rw [second_complex_wave_slice ms ComplexModeSpec.amplitude
    (fun m => m.phase + m.k.1 * x + m.k.2.2 * z - freq m * t)
    (fun m => m.k.2.1) _ y]
  · apply congrArg List.sum
    apply List.map_congr_left
    intro m hm
    simp only [complexModeWith, complexWaveAt]
    push_cast
    ring_nf
  · intro q
    simp only [complexWavesWith, complexModeWith, complexWaveAt]
    apply congrArg List.sum
    apply List.map_congr_left
    intro m hm
    push_cast
    ring_nf

private theorem complex_wave_sum_z (freq : ComplexModeSpec → ℝ)
    (ms : List ComplexModeSpec) (t x y z : ℝ) :
    complexSecond (fun a => complexWavesWith freq ms t x y a) z =
      (ms.map fun m => -((m.k.2.2 : ℂ) ^ 2) *
        complexModeWith freq m t x y z).sum := by
  rw [second_complex_wave_slice ms ComplexModeSpec.amplitude
    (fun m => m.phase + m.k.1 * x + m.k.2.1 * y - freq m * t)
    (fun m => m.k.2.2) _ z]
  · apply congrArg List.sum
    apply List.map_congr_left
    intro m hm
    simp only [complexModeWith, complexWaveAt]
    push_cast
    ring_nf
  · intro q
    simp only [complexWavesWith, complexModeWith, complexWaveAt]
    apply congrArg List.sum
    apply List.map_congr_left
    intro m hm
    push_cast
    ring_nf

private theorem complex_schrodinger_mode_cancel
    (c kx ky kz : ℝ) (w : ℂ) :
    Complex.I *
        (-(Complex.I * ((c * (kx ^ 2 + ky ^ 2 + kz ^ 2) : ℝ) : ℂ)) * w) +
      (c : ℂ) *
        (-((kx : ℂ) ^ 2) * w + -((ky : ℂ) ^ 2) * w + -((kz : ℂ) ^ 2) * w) = 0 := by
  push_cast
  calc
    Complex.I *
          (-(Complex.I * ((c : ℂ) *
            ((kx : ℂ) ^ 2 + (ky : ℂ) ^ 2 + (kz : ℂ) ^ 2))) * w) +
        (c : ℂ) *
          (-((kx : ℂ) ^ 2) * w + -((ky : ℂ) ^ 2) * w +
            -((kz : ℂ) ^ 2) * w) =
        -(Complex.I * Complex.I) * (c : ℂ) *
            ((kx : ℂ) ^ 2 + (ky : ℂ) ^ 2 + (kz : ℂ) ^ 2) * w +
          (c : ℂ) *
            (-((kx : ℂ) ^ 2) * w + -((ky : ℂ) ^ 2) * w +
              -((kz : ℂ) ^ 2) * w) := by ring
    _ = 0 := by rw [Complex.I_mul_I]; ring

theorem finite_schrodinger_waves_solve_operator (ms : List ComplexModeSpec)
    (t x y z : ℝ) : schrodingerOperator (schrodingerWaveSum ms) t x y z = 0 := by
  unfold schrodingerOperator complexLaplacian schrodingerWaveSum
  rw [complex_wave_sum_time, complex_wave_sum_x, complex_wave_sum_y,
    complex_wave_sum_z]
  induction ms with
  | nil => simp
  | cons m ms ih =>
      simp only [List.map_cons, List.sum_cons]
      let w := complexModeWith (fun m => schrodingerSymbol m.k) m t x y z
      have hm :
          Complex.I * (-(Complex.I * (schrodingerSymbol m.k : ℂ)) * w) +
            (speedSq / (2 * chi0) : ℝ) *
              (-((m.k.1 : ℂ) ^ 2) * w + -((m.k.2.1 : ℂ) ^ 2) * w +
                -((m.k.2.2 : ℂ) ^ 2) * w) = 0 := by
        have hs : schrodingerSymbol m.k =
            (speedSq / (2 * chi0)) *
              (m.k.1 ^ 2 + m.k.2.1 ^ 2 + m.k.2.2 ^ 2) := by
          unfold schrodingerSymbol modeKineticSq waveNormSq
          ring
        rw [hs]
        exact complex_schrodinger_mode_cancel (speedSq / (2 * chi0))
          m.k.1 m.k.2.1 m.k.2.2 w
      linear_combination hm + ih

/-- In the native units fixed by the v40.5 tangent, the emergent free
Schrödinger equation is `i * partial_t u = -(6/19) * Laplacian u`. -/
theorem finite_schrodinger_waves_solve_native_equation (ms : List ComplexModeSpec)
    (t x y z : ℝ) :
    Complex.I * deriv (fun a => schrodingerWaveSum ms a x y z) t +
      (6 / 19 : ℝ) * complexLaplacian (schrodingerWaveSum ms) t x y z = 0 := by
  simpa [schrodingerOperator, schrodinger_coefficient_native] using
    finite_schrodinger_waves_solve_operator ms t x y z

theorem scaled_envelope_wave_sum_limit (ms : List ComplexModeSpec)
    (t x y z : ℝ) :
    Tendsto (fun h => scaledEnvelopeWaveSum h ms t x y z) (𝓝[≠] 0)
      (𝓝 (schrodingerWaveSum ms t x y z)) := by
  induction ms with
  | nil => exact tendsto_const_nhds
  | cons m ms ih =>
      have hc : Continuous (fun omega =>
          complexWaveAt m.amplitude m.phase m.k omega t x y z) := by
        unfold complexWaveAt
        fun_prop
      have hm := hc.continuousAt.tendsto.comp
        (scaled_envelope_tends_to_schrodinger m.k)
      simpa [scaledEnvelopeWaveSum, schrodingerWaveSum, complexWavesWith,
        complexModeWith, Function.comp_def] using hm.add ih

end
end KleinGordonFormal
