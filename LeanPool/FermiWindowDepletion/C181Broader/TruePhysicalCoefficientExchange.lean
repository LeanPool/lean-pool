/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10AngularCountKernel
public import LeanPool.C182DirectionalRank.Fredholm.FiniteDeterminant
public import LeanPool.C182DirectionalRank.U22V.FourierCoefficientDuality
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Set
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # True Physical Coefficient Exchange -/

public section
noncomputable section
open Set MeasureTheory C182Fredholm
open scoped Pointwise InnerProductSpace ComplexConjugate
namespace C181Broader

private def wave {d : ℕ} (R : ℝ) (p x : PhysicalSpace d) : ℂ :=
  Complex.exp (↑(R * inner ℝ p x) * Complex.I)

private theorem wave_pair {d : ℕ} (R : ℝ) (p x y : PhysicalSpace d) :
    wave R p x * conj (wave R p y) = Complex.exp (↑(inner ℝ p (R • x-R • y)) * Complex.I) := by
  unfold wave
  rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
    inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  apply congrArg Complex.exp
  push_cast
  ring

private theorem wave_symm {d : ℕ} (R : ℝ) (x y : PhysicalSpace d) : wave R x y = wave R y x := by
  simp only [wave, real_inner_comm x y]

private theorem angular_wave_gram {d : ℕ} (R : ℝ) (F : Set (PhysicalSpace d)) (x y :
  PhysicalSpace d) :
    eq10AngularCountKernel F (R • x) (R • y) = (((((2 * Real.pi)^d)⁻¹ : ℝ)) : ℂ) *
      U22V.observationGram (volume.restrict F) (wave R) x y := by
  simp only [eq10AngularCountKernel, U22V.observationGram, wave_pair, Algebra.smul_def]
  rfl

private theorem wave_gram_transpose {d : ℕ} (R : ℝ) (A : Set (PhysicalSpace d)) (p q :
  PhysicalSpace d) :
    U22V.observationGram (volume.restrict A) (wave R) p q =
      U22V.modeGram (volume.restrict A) (wave R) q p := by
  apply integral_congr_ae
  exact .of_forall fun x => by
    change wave R x p * conj (wave R x q) = conj (wave R q x) * wave R p x
    rw [wave_symm R x p, wave_symm R x q, mul_comm]

private theorem sample_constant {X : Type*} (w : ℂ) (K : X → X → ℂ) {n : ℕ} (v : Fin n → X) :
    U22V.sampleDet (fun x y => w * K x y) v = w^n * U22V.sampleDet K v := by
  change (w • (Matrix.of fun i j => K (v i) (v j))).det = _
  simp only [Matrix.det_smul, Fintype.card_fin, U22V.sampleDet]

private theorem sample_flip {X : Type*} (K : X → X → ℂ) {n : ℕ} (v : Fin n → X) :
    U22V.sampleDet (fun x y => K y x) v = U22V.sampleDet K v :=
  Matrix.det_transpose _

private theorem captured_change {d n : ℕ} {R : ℝ} (hR : 0 < R) (A : Set (PhysicalSpace d))
    (f : (Fin n → PhysicalSpace d) → ℝ) :
    (∫ v : Fin n → PhysicalSpace d, f (R • v) ∂Measure.pi (fun _ => volume.restrict A)) =
      (R^Module.finrank ℝ (Fin n → PhysicalSpace d))⁻¹ *
      ∫ v, f v ∂Measure.pi (fun _ : Fin n => volume.restrict (R • A)) := by
  let B := Set.univ.pi (fun _ : Fin n => A)
  have e := Measure.setIntegral_comp_smul_of_pos (volume : Measure (Fin n → PhysicalSpace d)) f B
    hR
  simp only [B, Set.smul_set_pi₀
    hR.ne', MeasureTheory.volume_pi, Measure.restrict_pi_pi, smul_eq_mul] at e
  exact e

/-- All physical factorial-moment coefficients agree under swapping the original
occupied and observed bodies with the SAME dilation R. Normalization is preserved
at every n even when one of the compacts is empty and at n=0. -/
theorem true_physical_coefficient_exchange {d : ℕ} {R : ℝ} (hR : 0 < R)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (hF : IsCompact F) (n : ℕ) :
    coefficient (volume.restrict (R • A)) (eq10AngularCountKernel F) n =
      coefficient (volume.restrict (R • F)) (eq10AngularCountKernel A) n := by
  classical
  let μ := (volume : Measure (PhysicalSpace d)).restrict F
  let ν := (volume : Measure (PhysicalSpace d)).restrict A
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hF.measure_lt_top.ne
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hA.measure_lt_top.ne
  have wm : Measurable (Function.uncurry (wave (d:=d) R)) := by
    unfold Function.uncurry wave
    fun_prop
  obtain ⟨hm, ho, eq⟩ := U22V.integrated_sampleDet_duality μ ν (wave R) wm
    (C:=1) (fun p x => (Complex.norm_exp_ofReal_mul_I _).le) n
  let k : ℝ := ((2 * Real.pi)^d)⁻¹
  let s (H : Set (PhysicalSpace d)) (v : Fin n → PhysicalSpace d) :=
    (corr (eq10AngularCountKernel H) v).re
  have left (v : Fin n → PhysicalSpace d) :
      s A (R • v) = k^n * (U22V.sampleDet (U22V.modeGram ν (wave R)) v).re := by
    change (U22V.sampleDet (fun p q => eq10AngularCountKernel A (R • p) (R • q)) v).re = _
    simp_rw [angular_wave_gram, wave_gram_transpose]
    rw [sample_constant, sample_flip]
    simp only [k, ν, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  have right (v : Fin n → PhysicalSpace d) :
      s F (R • v) = k^n * (U22V.sampleDet (U22V.observationGram μ (wave R)) v).re := by
    change (U22V.sampleDet (fun p q => eq10AngularCountKernel F (R • p) (R • q)) v).re = _
    simp_rw [angular_wave_gram]
    rw [sample_constant]
    simp only [k, μ, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  have raw : (∫ v, s F (R • v) ∂Measure.pi (fun _ => ν)) =
      ∫ v, s A (R • v) ∂Measure.pi (fun _ => μ) := by
    simp_rw [left, right]
    rw [integral_const_mul, integral_const_mul]
    have ident := congrArg (fun z : ℂ => RCLike.re z) eq
    rw [← integral_re hm, ← integral_re ho] at ident
    exact congrArg (fun z : ℝ => k^n * z) ident.symm
  change (∫ v, s F (R • v) ∂Measure.pi (fun _ => volume.restrict A)) =
      ∫ v, s A (R • v) ∂Measure.pi (fun _ => volume.restrict F) at raw
  rw [captured_change hR A (s F), captured_change hR F (s A)] at raw
  have hj : (R ^ Module.finrank ℝ (Fin n → PhysicalSpace d))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _
    hR.ne')
  exact congrArg (· / (n.factorial : ℝ)) (mul_left_cancel₀ hj raw)

end C181Broader
