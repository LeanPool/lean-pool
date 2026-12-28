/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Coherent normal-incidence scattering through finite stacks

Amplitudes are normalized by the square root of the impedance, so the signed
flux is the difference of squared magnitudes of the right- and left-traveling
waves. Pressure and normal velocity are continuous at every interface.
Propagation from right to left through a layer of thickness `d` and wavenumber
`k` multiplies the right-traveling wave by `cos (k*d) - i sin (k*d)` and the
left-traveling wave by its conjugate.

See [Kinsler et al., Fundamentals of Acoustics, §6.2][acoustics] for the
normal-incidence matching conditions.

[acoustics]: https://electronics.physics.helsinki.fi/wp-content/uploads/2019/10/Kinsler_Reflection_and_Transmission.pdf
-/

@[expose] public section

namespace LeanPool.BounceInterface.Coherent

open Complex
open scoped ComplexConjugate

/-- A homogeneous lossless medium with positive characteristic impedance. -/
structure Medium where
  /-- Characteristic impedance. -/
  impedance : ℝ
  /-- Impedance is positive. -/
  impedance_pos : 0 < impedance

/-- A finite layer at a supplied real wavenumber. -/
structure Layer where
  /-- The medium in the layer. -/
  medium : Medium
  /-- Distance between the two boundary planes. -/
  thickness : ℝ
  /-- The two boundaries are separated. -/
  thickness_pos : 0 < thickness
  /-- Spatial wavenumber in the layer. -/
  wavenumber : ℝ

/-- A right-to-left transfer matrix with rows `(a, b)` and
`(conj b, conj a)`, and determinant one. -/
@[ext] structure Transfer where
  /-- Coefficient for the input propagating in the same direction. -/
  a : ℂ
  /-- Coefficient for the input propagating in the opposite direction. -/
  b : ℂ
  /-- The determinant of the conjugate-symmetric matrix is one. -/
  determinant : normSq a - normSq b = 1

/-- Signed flux of a pair of flux-normalized plane-wave amplitudes. -/
def flux (waves : ℂ × ℂ) : ℝ := normSq waves.1 - normSq waves.2

namespace Transfer

/-- Map the pair of amplitudes on the right to the pair on the left. -/
def act (transfer : Transfer) (waves : ℂ × ℂ) : ℂ × ℂ :=
  (transfer.a * waves.1 + transfer.b * waves.2,
    conj transfer.b * waves.1 + conj transfer.a * waves.2)

private theorem flux_matrix (a b x y : ℂ) :
    flux (a * x + b * y, conj b * x + conj a * y) =
      (normSq a - normSq b) * flux (x, y) := by
  simp only [flux, normSq_apply, add_re, add_im, mul_re, mul_im, conj_re, conj_im]
  ring

/-- A transfer preserves the signed flux for any incoming pair. -/
theorem act_flux (transfer : Transfer) (waves : ℂ × ℂ) :
    flux (transfer.act waves) = flux waves := by
  rcases waves with ⟨x, y⟩
  rw [act, flux_matrix, transfer.determinant, one_mul]

/-- Compose two adjacent transfers in spatial order from left to right. -/
def compose (left right : Transfer) : Transfer where
  a := left.a * right.a + left.b * conj right.b
  b := left.a * right.b + left.b * conj right.a
  determinant := by
    have balance := left.act_flux (right.a, conj right.b)
    have conjugate :
        conj (left.a * right.b + left.b * conj right.a) =
          conj left.b * right.a + conj left.a * conj right.b := by
      simp only [map_add, map_mul, conj_conj]
      ring
    simpa only [act, flux, ← conjugate, normSq_conj, right.determinant] using balance

/-- A composed transfer first applies the right-hand transfer. -/
theorem compose_act (left right : Transfer) (waves : ℂ × ℂ) :
    (left.compose right).act waves = left.act (right.act waves) := by
  apply Prod.ext <;> simp only [compose, act, map_add, map_mul, conj_conj] <;> ring

theorem compose_assoc (left middle right : Transfer) :
    (left.compose middle).compose right = left.compose (middle.compose right) := by
  ext <;> simp only [compose, map_add, map_mul, conj_conj] <;> ring

theorem a_ne_zero (transfer : Transfer) : transfer.a ≠ 0 := by
  intro h
  have positive := normSq_nonneg transfer.b
  have determinant := transfer.determinant
  rw [h, map_zero] at determinant
  linarith

/-- Reflected amplitude for unit incidence from the left and none from the right. -/
noncomputable def reflected (transfer : Transfer) : ℂ := conj transfer.b / transfer.a

/-- Transmitted amplitude for unit incidence from the left and none from the right. -/
noncomputable def transmitted (transfer : Transfer) : ℂ := 1 / transfer.a

theorem scattering_eq (transfer : Transfer) :
    transfer.act (transfer.transmitted, 0) = (1, transfer.reflected) := by
  apply Prod.ext <;>
    simp [act, reflected, transmitted, div_eq_mul_inv, transfer.a_ne_zero]

theorem scattering_flux (transfer : Transfer) :
    normSq transfer.reflected + normSq transfer.transmitted = 1 := by
  have balance := transfer.act_flux (transfer.transmitted, 0)
  rw [transfer.scattering_eq] at balance
  simp [flux] at balance
  linarith

theorem scattering_unique (transfer : Transfer) (reflected transmitted : ℂ)
    (h : transfer.act (transmitted, 0) = (1, reflected)) :
    (reflected, transmitted) = (transfer.reflected, transfer.transmitted) := by
  have ht : transmitted = transfer.transmitted := by
    have ht := congrArg Prod.fst h
    simp only [act, mul_zero, add_zero] at ht
    apply (eq_div_iff transfer.a_ne_zero).mpr
    rw [mul_comm]
    exact ht
  rw [ht, transfer.scattering_eq] at h
  exact Prod.ext (congrArg Prod.snd h).symm ht

end Transfer

private theorem sqrt_ne_zero (medium : Medium) : Real.sqrt medium.impedance ≠ 0 :=
  (Real.sqrt_pos.mpr medium.impedance_pos).ne'

/-- Ratio of the right and left pressure normalization factors. -/
noncomputable def pressureRatio (left right : Medium) : ℝ :=
  Real.sqrt right.impedance / Real.sqrt left.impedance

private theorem pressureRatio_mul_swap (left right : Medium) :
    pressureRatio left right * pressureRatio right left = 1 := by
  unfold pressureRatio
  field_simp [sqrt_ne_zero left, sqrt_ne_zero right]

private theorem pressureRatio_trans (left middle right : Medium) :
    pressureRatio left middle * pressureRatio middle right = pressureRatio left right := by
  unfold pressureRatio
  field_simp [sqrt_ne_zero left, sqrt_ne_zero middle]

/-- Transfer across an impedance step, obtained by matching pressure and velocity. -/
noncomputable def interface (left right : Medium) : Transfer where
  a := (((pressureRatio left right + pressureRatio right left) / 2 : ℝ) : ℂ)
  b := (((pressureRatio left right - pressureRatio right left) / 2 : ℝ) : ℂ)
  determinant := by
    rw [normSq_ofReal, normSq_ofReal, ← pressureRatio_mul_swap left right]
    ring

/-- Pressure at the interface in terms of flux-normalized amplitudes. -/
noncomputable def pressure (medium : Medium) (waves : ℂ × ℂ) : ℂ :=
  (Real.sqrt medium.impedance : ℂ) * (waves.1 + waves.2)

/-- Normal velocity at the interface in terms of flux-normalized amplitudes. -/
noncomputable def velocity (medium : Medium) (waves : ℂ × ℂ) : ℂ :=
  (waves.1 - waves.2) / (Real.sqrt medium.impedance : ℂ)

/-- The real part of pressure times conjugate velocity is the signed flux. -/
theorem pressure_velocity_flux (medium : Medium) (waves : ℂ × ℂ) :
    (pressure medium waves * conj (velocity medium waves)).re = flux waves := by
  have normalize :
      pressure medium waves * conj (velocity medium waves) =
        (waves.1 + waves.2) * conj (waves.1 - waves.2) := by
    have root_ne : (Real.sqrt medium.impedance : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (sqrt_ne_zero medium)
    simp only [pressure, velocity, map_div₀, conj_ofReal]
    field_simp [root_ne]
  rw [normalize]
  simp only [flux, normSq_apply, mul_re, add_re, add_im, conj_re, conj_im, sub_re, sub_im]
  ring

theorem interface_match (left right : Medium) (waves : ℂ × ℂ) :
    pressure left ((interface left right).act waves) = pressure right waves ∧
      velocity left ((interface left right).act waves) = velocity right waves := by
  have left_root : (Real.sqrt left.impedance : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (sqrt_ne_zero left)
  have right_root : (Real.sqrt right.impedance : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (sqrt_ne_zero right)
  constructor
  · simp only [pressure, interface, Transfer.act, conj_ofReal]
    simp only [pressureRatio, ofReal_div, ofReal_add, ofReal_sub, ofReal_ofNat]
    field_simp [left_root, right_root]
    ring
  · simp only [velocity, interface, Transfer.act, conj_ofReal]
    simp only [pressureRatio, ofReal_div, ofReal_add, ofReal_sub, ofReal_ofNat]
    field_simp [left_root, right_root]
    ring

/-- The transfer law is exactly continuity of pressure and normal velocity. -/
theorem interface_act_iff (left right : Medium) (leftWaves rightWaves : ℂ × ℂ) :
    leftWaves = (interface left right).act rightWaves ↔
      pressure left leftWaves = pressure right rightWaves ∧
        velocity left leftWaves = velocity right rightWaves := by
  constructor
  · rintro rfl
    exact interface_match left right rightWaves
  · intro h
    let modeled := (interface left right).act rightWaves
    obtain ⟨pressure_eq, velocity_eq⟩ := interface_match left right rightWaves
    have root_ne : (Real.sqrt left.impedance : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (sqrt_ne_zero left)
    have sum_eq : leftWaves.1 + leftWaves.2 = modeled.1 + modeled.2 :=
      mul_left_cancel₀ root_ne (h.1.trans pressure_eq.symm)
    have diff_eq : leftWaves.1 - leftWaves.2 = modeled.1 - modeled.2 := by
      have hdiff := congrArg (fun z : ℂ => z * (Real.sqrt left.impedance : ℂ))
        (h.2.trans velocity_eq.symm)
      simpa only [velocity, div_mul_cancel₀ _ root_ne, modeled] using hdiff
    apply Prod.ext
    · change leftWaves.1 = modeled.1
      linear_combination sum_eq / 2 + diff_eq / 2
    · change leftWaves.2 = modeled.2
      linear_combination sum_eq / 2 - diff_eq / 2

theorem interface_trans (left middle right : Medium) :
    (interface left middle).compose (interface middle right) = interface left right := by
  ext <;> simp only [Transfer.compose, interface, conj_ofReal, ← ofReal_mul, ← ofReal_add] <;>
    apply congrArg ofReal
  · rw [← pressureRatio_trans left middle right, ← pressureRatio_trans right middle left]
    ring
  · rw [← pressureRatio_trans left middle right, ← pressureRatio_trans right middle left]
    ring

/-- Backward propagation phase for the right-traveling wave. -/
noncomputable def phase (layer : Layer) : ℂ :=
  ⟨Real.cos (layer.wavenumber * layer.thickness),
    -Real.sin (layer.wavenumber * layer.thickness)⟩

theorem phase_norm (layer : Layer) : normSq (phase layer) = 1 := by
  rw [normSq_apply]
  change _ * _ + (-Real.sin _) * (-Real.sin _) = _
  rw [neg_mul_neg, ← sq, ← sq, add_comm]
  exact Real.sin_sq_add_cos_sq _

/-- Transfer through the interior of a single layer. -/
noncomputable def propagation (layer : Layer) : Transfer where
  a := phase layer
  b := 0
  determinant := by simp [phase_norm]

theorem propagation_act (layer : Layer) (waves : ℂ × ℂ) :
    (propagation layer).act waves = (phase layer * waves.1, conj (phase layer) * waves.2) := by
  simp [propagation, Transfer.act]

/-- Right-to-left transfer through a finite stack, including both lead interfaces. -/
noncomputable def stack (left : Medium) : List Layer → Medium → Transfer
  | [], right => interface left right
  | layer :: layers, right =>
    ((interface left layer.medium).compose (propagation layer)).compose
      (stack layer.medium layers right)

/-- Joining two stacks at any common intermediate impedance gives their
composed transfer. A pair of intermediate interfaces has no propagation phase. -/
theorem stack_append (left middle right : Medium) (before after : List Layer) :
    stack left (before ++ after) right =
      (stack left before middle).compose (stack middle after right) := by
  induction before generalizing left with
  | nil =>
    cases after with
    | nil => exact (interface_trans left middle right).symm
    | cons first rest =>
      simp only [List.nil_append, stack, ← Transfer.compose_assoc, interface_trans]
  | cons first rest ih =>
    simp only [List.cons_append, stack, ih, Transfer.compose_assoc]

/-- For unit incidence from the left, a finite stack admits unique reflected
and transmitted amplitudes with conserved total outgoing flux. -/
theorem stack_scattering (left right : Medium) (layers : List Layer) :
    ∃! amplitudes : ℂ × ℂ,
      (stack left layers right).act (amplitudes.2, 0) = (1, amplitudes.1) ∧
        normSq amplitudes.1 + normSq amplitudes.2 = 1 := by
  let transfer := stack left layers right
  refine ⟨(transfer.reflected, transfer.transmitted),
    ⟨transfer.scattering_eq, transfer.scattering_flux⟩, ?_⟩
  rintro ⟨reflected, transmitted⟩ h
  exact transfer.scattering_unique reflected transmitted h.1


private theorem interface_a_swap (left right : Medium) :
    (interface right left).a = (interface left right).a := by
  simp only [interface]
  congr 1
  ring

private theorem interface_b_swap (left right : Medium) :
    (interface right left).b = -(interface left right).b := by
  simp only [interface, ← ofReal_neg]
  congr 1
  ring

private theorem conj_interface_a (left right : Medium) :
    conj (interface left right).a = (interface left right).a := by
  simp only [interface, conj_ofReal]

private theorem conj_interface_b (left right : Medium) :
    conj (interface left right).b = (interface left right).b := by
  simp only [interface, conj_ofReal]

private theorem interface_b_ne_zero (left right : Medium)
    (mismatch : left.impedance ≠ right.impedance) : (interface left right).b ≠ 0 := by
  intro h
  have equal : pressureRatio left right = pressureRatio right left := by
    simpa only [interface, ofReal_eq_zero, div_eq_zero_iff, sub_eq_zero, OfNat.ofNat_ne_zero,
      or_false] using h
  unfold pressureRatio at equal
  have cross := (div_eq_div_iff (sqrt_ne_zero left) (sqrt_ne_zero right)).mp equal
  rw [Real.mul_self_sqrt right.impedance_pos.le, Real.mul_self_sqrt left.impedance_pos.le] at cross
  exact mismatch cross.symm

private theorem single_layer_coefficients (lead : Medium) (layer : Layer) :
    let step := interface lead layer.medium
    let p := phase layer
    ((stack lead [layer] lead).a, (stack lead [layer] lead).b) =
      (step.a ^ 2 * p - step.b ^ 2 * conj p, step.a * step.b * (conj p - p)) := by
  dsimp only
  apply Prod.ext <;>
    simp only [stack, Transfer.compose, propagation,
      interface_a_swap lead layer.medium, interface_b_swap lead layer.medium,
      conj_interface_a, conj_interface_b, map_neg, map_zero, mul_zero, add_zero, zero_add] <;>
    ring

/-- The phase-dependent reflected amplitude of one layer surrounded by the same medium. -/
theorem single_layer_reflection (lead : Medium) (layer : Layer) :
    let step := interface lead layer.medium
    let p := phase layer
    (stack lead [layer] lead).reflected =
      conj (step.a * step.b * (conj p - p)) / (step.a ^ 2 * p - step.b ^ 2 * conj p) := by
  have coefficients := single_layer_coefficients lead layer
  have forward := congrArg Prod.fst coefficients
  have backward := congrArg Prod.snd coefficients
  dsimp only at forward backward ⊢
  rw [Transfer.reflected, forward, backward]

/-- A mismatched layer in identical leads is reflectionless exactly at the
zeros of the sine of its thickness times wavenumber. -/
theorem single_layer_reflection_zero_iff (lead : Medium) (layer : Layer)
    (mismatch : lead.impedance ≠ layer.medium.impedance) :
    (stack lead [layer] lead).reflected = 0 ↔
      Real.sin (layer.wavenumber * layer.thickness) = 0 := by
  have denominator := (congrArg Prod.fst (single_layer_coefficients lead layer)).symm
  dsimp only at denominator
  simp only [single_layer_reflection, div_eq_zero_iff, denominator,
    Transfer.a_ne_zero, or_false, map_eq_zero_iff _ (starRingEnd ℂ).injective, mul_eq_zero,
    (interface lead layer.medium).a_ne_zero, interface_b_ne_zero lead layer.medium mismatch,
    false_or, sub_eq_zero]
  constructor
  · intro h
    have im_eq := congrArg Complex.im h
    simp only [conj_im, phase] at im_eq
    linarith
  · intro h
    apply Complex.ext <;> simp [phase, h]

/-- Half-wave resonance eliminates reflection, while a quarter-wave phase
has nonzero reflection whenever the layer and lead impedances differ. -/
theorem single_layer_half_quarter (lead : Medium) (layer : Layer)
    (mismatch : lead.impedance ≠ layer.medium.impedance) :
    (layer.wavenumber * layer.thickness = Real.pi →
      (stack lead [layer] lead).reflected = 0) ∧
    (layer.wavenumber * layer.thickness = Real.pi / 2 →
      (stack lead [layer] lead).reflected ≠ 0) := by
  have zero_iff := single_layer_reflection_zero_iff lead layer mismatch
  constructor
  · intro phase_eq
    exact zero_iff.mpr (phase_eq.symm ▸ Real.sin_pi)
  · intro phase_eq reflected_zero
    have h := zero_iff.mp reflected_zero
    rw [phase_eq, Real.sin_pi_div_two] at h
    exact one_ne_zero h

end LeanPool.BounceInterface.Coherent
