/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.C112HermitePhysicalA3
public import Mathlib.MeasureTheory.Function.L2Space

/-! Supporting results for the continuum fermionic backflow model. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ComplexConjugate InnerProductSpace

namespace C112.Hermite

/-- The complex Hilbert space of square-integrable full-line waves. -/
abbrev Wave := Lp ℂ 2 (volume : Measure ℝ)

private lemma sign_measurable : Measurable signMultiplier :=
  measurable_const.ite measurableSet_Ioi measurable_const

private lemma sign_norm (x : ℝ) : ‖(signMultiplier x : ℂ)‖ = 1 := by
  unfold signMultiplier
  split <;> norm_num

lemma signed_memLp (f : Wave) :
    MemLp (fun x => (signMultiplier x : ℂ) * f x) 2 volume := by
  apply (Lp.memLp f).of_le
  · have h : Measurable (fun x : ℝ => (signMultiplier x : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp sign_measurable
    exact h.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
  · exact Eventually.of_forall (fun x => by rw [norm_mul, sign_norm, one_mul])

/-- Multiplication of a full-line wave by the spatial sign. -/
def signed (f : Wave) : Wave := (signed_memLp f).toLp _

private lemma signed_apply (f : Wave) :
    signed f =ᵐ[volume] fun x => (signMultiplier x : ℂ) * f x :=
  (signed_memLp f).coeFn_toLp

/-- Multiplication by the actual spatial sign is a linear isometry of complex L². -/
def spatialSign : Wave →ₗᵢ[ℂ] Wave where
  toFun := signed
  map_add' f g := by
    apply Lp.ext
    filter_upwards [signed_apply (f + g), signed_apply f, signed_apply g,
      Lp.coeFn_add f g, Lp.coeFn_add (signed f) (signed g)] with x a b c d e
    rw [a, e]
    simp only [Pi.add_apply] at d ⊢
    rw [b, c, d, mul_add]
  map_smul' c f := by
    change signed (c • f) = c • signed f
    apply Lp.ext
    filter_upwards [signed_apply (c • f), signed_apply f,
      Lp.coeFn_smul c f, Lp.coeFn_smul c (signed f)] with x a b d e
    rw [a, e]
    simp only [Pi.smul_apply] at d ⊢
    rw [b, d]
    change (signMultiplier x : ℂ) * (c * f x) = c * ((signMultiplier x : ℂ) * f x)
    ring
  norm_map' f := by
    change ‖signed f‖ = ‖f‖
    rw [signed, Lp.norm_toLp, Lp.norm_def f]
    congr 1
    apply eLpNorm_congr_norm_ae (signed_memLp f).aestronglyMeasurable (Lp.aestronglyMeasurable f)
    exact Eventually.of_forall (fun x => by rw [norm_mul, sign_norm, one_mul])

theorem spatialSign_apply_ae (f : Wave) :
    spatialSign f =ᵐ[volume] fun x => (signMultiplier x : ℂ) * f x :=
  signed_apply f

theorem spatialSign_involution (f : Wave) : spatialSign (spatialSign f) = f := by
  change signed (signed f) = f
  apply Lp.ext
  filter_upwards [signed_apply (signed f), signed_apply f] with x a b
  rw [a, b]
  unfold signMultiplier
  split <;> simp

/-- Reflection through the spatial origin, preserving Lebesgue measure. -/
def reflection : Wave →ₗᵢ[ℂ] Wave :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ => -x) (Measure.measurePreserving_neg volume)

private lemma reflection_apply (f : Wave) : reflection f =ᵐ[volume] fun x => f (-x) :=
  Lp.coeFn_compMeasurePreserving f (Measure.measurePreserving_neg volume)

/-- The sign interchanges the even and odd sectors, through anticommutation
with actual full-line reflection. -/
theorem reflection_spatialSign (f : Wave) :
    reflection (spatialSign f) = -spatialSign (reflection f) := by
  change reflection (signed f) = -signed (reflection f)
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
    (signed_apply f)
  have h0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := volume.ae_ne 0
  apply Lp.ext
  filter_upwards [reflection_apply (signed f), signed_apply (reflection f), reflection_apply f,
    Lp.coeFn_neg (signed (reflection f)), h, h0] with x a b c d e hn
  change signed f (-x) = (signMultiplier (-x) : ℂ) * f (-x) at e
  rw [a, d, e]
  simp only [Pi.neg_apply]
  rw [b, c]
  rcases lt_or_gt_of_ne hn with hx | hx
  · simp [signMultiplier, neg_pos.mpr hx, not_lt.mpr hx.le]
  · simp [signMultiplier, hx, not_lt.mpr (neg_nonpos.mpr hx.le)]

lemma complexMode_memLp (n : ℕ) :
    MemLp (fun x => (mode n x : ℂ)) 2 volume := by
  have hr : MemLp (raw n) 2 volume :=
    polynomialGaussian_memLp (show (0 : ℝ) < 1 by norm_num) _
  have hm : MemLp (mode n) 2 volume := by
    convert hr.const_smul (normFactor n)⁻¹ using 1
    funext x
    simp [mode, div_eq_inv_mul]
  apply hm.of_le
  · have hc : Continuous (mode n) :=
      (polynomialGaussian_continuous 1 (oscillatorPolynomial 1 n)).div_const _
    exact (Complex.continuous_ofReal.comp hc).aestronglyMeasurable
  · exact Eventually.of_forall (fun x => by rw [Complex.norm_real])

/-- The full-line complex `L²` class of a normalized real Hermite mode. -/
def orbital (n : ℕ) : Wave := (complexMode_memLp n).toLp _

private lemma orbital_apply (n : ℕ) : orbital n =ᵐ[volume] fun x => (mode n x : ℂ) :=
  (complexMode_memLp n).coeFn_toLp

theorem reflection_orbital (n : ℕ) : reflection (orbital n) = ((-1 : ℂ) ^ n) • orbital n := by
  apply Lp.ext
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
    (orbital_apply n)
  filter_upwards [reflection_apply (orbital n), h, orbital_apply n,
    Lp.coeFn_smul ((-1 : ℂ) ^ n) (orbital n)] with x hf he ho hg
  change orbital n (-x) = (mode n (-x) : ℂ) at he
  rw [hf, he, hg]
  change (mode n (-x) : ℂ) = (-1 : ℂ) ^ n * orbital n x
  rw [ho, mode_neg]
  push_cast
  rfl

/-- The sign has no matrix elements within a parity sector. -/
theorem sign_inner_sameParity (m n : ℕ) (h : m % 2 = n % 2) :
    ⟪orbital m, spatialSign (orbital n)⟫_ℂ = 0 := by
  have he : Even (m + n) := by
    rw [Nat.even_iff]
    omega
  have hh := reflection.inner_map_map (orbital m) (spatialSign (orbital n))
  rw [reflection_spatialSign, reflection_orbital, reflection_orbital,
    map_smul, inner_neg_right, inner_smul_left, inner_smul_right] at hh
  simp only [map_pow, map_neg, map_one] at hh
  have hp : (-1 : ℂ) ^ m * (-1) ^ n = 1 := by rw [← pow_add, he.neg_one_pow]
  linear_combination (-1 / 2 : ℂ) * hh -
    (1 / 2 : ℂ) * ⟪orbital m, spatialSign (orbital n)⟫_ℂ * hp

/-- (A3) as a complex Hilbert-space matrix element of the actual sign. -/
theorem sign_inner_A3 (j t : ℕ) :
    ⟪orbital (2 * j), spatialSign (orbital (2 * t + 1))⟫_ℂ =
      (p j * r t / (2 * ((t : ℝ) - j + 1 / 2)) : ℝ) := by
  change ⟪orbital (2 * j), signed (orbital (2 * t + 1))⟫_ℂ = _
  rw [L2.inner_def, ← sign_matrix_A3, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [orbital_apply (2 * j), orbital_apply (2 * t + 1),
    signed_apply (orbital (2 * t + 1))] with x a b c
  rw [a, c, b]
  simp [RCLike.inner_apply, mul_comm, mul_left_comm]


end C112.Hermite
