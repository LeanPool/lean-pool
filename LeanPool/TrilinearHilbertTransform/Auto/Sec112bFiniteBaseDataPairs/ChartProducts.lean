/-
Copyright (c) 2026 Joris Roos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

/- Adapted for Lean Pool from roos-j/lean-trilinearht at
7b4209609e6a7fb9d9935973ee8541495f943660. Imports, names, proof organization and
Mathlib interfaces have been updated; original authorship is retained above. -/

meta import LeanPool.TrilinearHilbertTransform.Auto.ProofTools -- shake: keep

public import LeanPool.TrilinearHilbertTransform.Auto.Sec112bFiniteBaseDataPairs.Setup

/-!
# Multivariable charts and kernel slices

Chart lifts and products together with the kernel-slice bounds used by the transpose estimate.
-/

@[expose] public section

section
namespace TrilinearHT.Auto
open MeasureTheory Metric
open scoped FourierTransform ComplexConjugate ENNReal

/-! ### Several-variable charts from one-variable charts (blueprint lines 642-660) -/

/-- The lift of a one-variable chart along a linear functional `ℓ` on `ℝ^k`:
`z ↦ φ(ℓ · z)`. -/
noncomputable def liftChart {d k : ℕ} (B : QuadraticChartData d) (ℓ : Fin k → ℝ) :
    MultivariableQuadraticChartData k d where
  horizontal := fun i j => B.horizontal i * ℓ j
  quadratic := fun i j => B.quadratic * ℓ i * ℓ j
  symmetric := Matrix.IsSymm.ext fun i j => by ring
  linear := fun j => B.linear * ℓ j
  matrix := B.matrix
  amplitude := B.amplitude
  smooth := B.smooth
  compact := B.compact

theorem liftChart_alongLine {d k : ℕ} (B : QuadraticChartData d) (ℓ z : Fin k → ℝ) :
    multivariableChartAlongLine (liftChart B ℓ) z = dilateQuadraticChart (ℓ ⬝ᵥ z) B := by
  cases B
  simp only [multivariableChartAlongLine, liftChart, dilateQuadraticChart, dotProduct,
    QuadraticChartData.mk.injEq]
  refine ⟨?_, ?_, ?_, trivial, trivial⟩
  · funext i
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · simp only [Finset.mul_sum, Finset.sum_mul, pow_two]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

theorem liftChart_atom {d k : ℕ} (B : QuadraticChartData d) (ℓ z : Fin k → ℝ) :
    multivariableQuadraticChartAtom (liftChart B ℓ) z = quadraticChartAtom B (ℓ ⬝ᵥ z) := by
  have h := multivariableChartAlongLine_atom (liftChart B ℓ) z 1
  rw [one_smul, liftChart_alongLine, dilateQuadraticChart_atom, mul_one] at h
  exact h.symm

theorem liftChart_complexity {d k c₀ : ℕ} {H : ℝ} {B : QuadraticChartData d}
    (hB : QuadraticChartComplexity c₀ H B) (ℓ : Fin k → ℝ) :
    MultivariableQuadraticChartComplexity c₀ H (liftChart B ℓ) := by
  unfold MultivariableQuadraticChartComplexity
  rw [liftChart_alongLine]
  exact dilateQuadraticChart_complexity hB _

/-- The product of two several-variable charts in the same variables. -/
noncomputable def mvProductChart {k d e : ℕ} (M : MultivariableQuadraticChartData k d)
    (N : MultivariableQuadraticChartData k e) : MultivariableQuadraticChartData k (d + e) where
  horizontal := Fin.append M.horizontal N.horizontal
  quadratic := M.quadratic + N.quadratic
  symmetric := M.symmetric.add N.symmetric
  linear := M.linear + N.linear
  matrix := chartBlockMatrix M.matrix N.matrix
  amplitude := productChartAmplitude (multivariableChartAlongLine M 0)
    (multivariableChartAlongLine N 0)
  smooth := productChartAmplitude_smooth _ _
  compact := productChartAmplitude_compact _ _

theorem mvProductChart_alongLine {k d e : ℕ} (M : MultivariableQuadraticChartData k d)
    (N : MultivariableQuadraticChartData k e) (v : Fin k → ℝ) :
    multivariableChartAlongLine (mvProductChart M N) v =
      productQuadraticChart (multivariableChartAlongLine M v)
        (multivariableChartAlongLine N v) := by
  simp only [multivariableChartAlongLine, mvProductChart, productQuadraticChart,
    QuadraticChartData.mk.injEq]
  refine ⟨?_, ?_, ?_, trivial, ?_⟩
  · funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Matrix.mulVec]
      rw [Fin.append_left]
      exact congrArg (· ⬝ᵥ v) (Fin.append_left M.horizontal N.horizontal i)
    · simp only [Matrix.mulVec]
      rw [Fin.append_right]
      exact congrArg (· ⬝ᵥ v) (Fin.append_right M.horizontal N.horizontal i)
  · simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  · rfl

theorem mvProductChart_atom {k d e : ℕ} (M : MultivariableQuadraticChartData k d)
    (N : MultivariableQuadraticChartData k e) (z : Fin k → ℝ) :
    multivariableQuadraticChartAtom (mvProductChart M N) z =
      multivariableQuadraticChartAtom M z * multivariableQuadraticChartAtom N z := by
  have h := multivariableChartAlongLine_atom (mvProductChart M N) z 1
  have hM := multivariableChartAlongLine_atom M z 1
  have hN := multivariableChartAlongLine_atom N z 1
  rw [one_smul] at h hM hN
  rw [← h, ← hM, ← hN, mvProductChart_alongLine, productQuadraticChart_atom]

theorem mvProductChart_complexity {k d e c₀ : ℕ} {H : ℝ}
    {M : MultivariableQuadraticChartData k d} {N : MultivariableQuadraticChartData k e}
    (hM : MultivariableQuadraticChartComplexity c₀ H M)
    (hN : MultivariableQuadraticChartComplexity c₀ H N) (hc : 1 ≤ c₀) :
    MultivariableQuadraticChartComplexity c₀ (H ^ 6) (mvProductChart M N) := by
  unfold MultivariableQuadraticChartComplexity at *
  rw [mvProductChart_alongLine]
  exact productQuadraticChart_complexity hM hN hc

/-! ### The rescaled kernel slice at a fixed path point -/

/-- The kernel in the rescaled coordinates `(U, τ) = ((u - y)/r, t/r)` of the transposed form
in slot `m`: `W(U, τ) = w(y + r(U - mτ), rτ)` (blueprint prop:base, line 1645). -/
noncomputable def kernelSlice (w : ℝ × ℝ → ℂ) (y r : ℝ) (m : Fin 4) (p : ℝ × ℝ) : ℂ :=
  w (y + r * (p.1 - (m : ℝ) * p.2), r * p.2)

/-- Lipschitz constant of the kernel slices of the class. -/
noncomputable def kernelLipConst (κ : LocalKernelClass) : ℝ :=
  5 * (κ.derivativeConstant * 3) ^ (κ.derivativeConstant * 3)

/-- One constant bounding the slices and their Lipschitz constants. -/
noncomputable def sliceConst (κ : LocalKernelClass) : ℝ :=
  localKernelSupBound κ + kernelLipConst κ + 1

theorem kernelLipConst_nonneg (κ : LocalKernelClass) : 0 ≤ kernelLipConst κ := by
  unfold kernelLipConst
  have := κ.one_le_derivativeConstant
  have : 0 ≤ κ.derivativeConstant * 3 := by linarith
  positivity

theorem one_le_sliceConst (κ : LocalKernelClass) : 1 ≤ sliceConst κ := by
  unfold sliceConst
  have := localKernelSupBound_nonneg κ
  have := kernelLipConst_nonneg κ
  linarith

theorem kernelSlice_continuous {κ : LocalKernelClass} {a₀ r : ℝ} {w : ℝ × ℝ → ℂ}
    (hw : IsAdmissibleLocalKernel κ a₀ r w) (y : ℝ) (m : Fin 4) :
    Continuous (kernelSlice w y r m) := by
  unfold kernelSlice
  exact hw.smooth.continuous.comp ((continuous_const.add (continuous_const.mul
    (continuous_fst.sub (continuous_const.mul continuous_snd)))).prodMk
    (continuous_const.mul continuous_snd))

theorem kernelSlice_norm_le {κ : LocalKernelClass} {a₀ r : ℝ} {w : ℝ × ℝ → ℂ}
    (hw : IsAdmissibleLocalKernel κ a₀ r w) (y : ℝ) (m : Fin 4) (p : ℝ × ℝ) :
    ‖kernelSlice w y r m p‖ ≤ sliceConst κ := by
  have := admissibleLocalKernel_norm_le hw (y + r * (p.1 - (m : ℝ) * p.2), r * p.2)
  have := kernelLipConst_nonneg κ
  unfold kernelSlice sliceConst
  linarith

theorem kernelSlice_support {κ : LocalKernelClass} {a₀ r : ℝ} (hr : 0 < r) {w : ℝ × ℝ → ℂ}
    (hw : IsAdmissibleLocalKernel κ a₀ r w) {y : ℝ} (hy : y ∈ Set.Icc a₀ (a₀ + r)) (m : Fin 4)
    (p : ℝ × ℝ) (hp : kernelSlice w y r m p ≠ 0) : |p.1| ≤ 1 ∧ |p.2| ≤ 1 := by
  have hs := admissibleLocalKernel_support hr.le hw
  have ht := localProgressionSupport_time hr.le hs hp
  have hm := hs _ hp m
  simp only [realProgressionCoordinate] at hm
  obtain ⟨hy1, hy2⟩ := hy
  obtain ⟨ht1, ht2⟩ := ht
  obtain ⟨hm1, hm2⟩ := hm
  have e : y + r * (p.1 - (m : ℝ) * p.2) + (m : ℝ) * (r * p.2) = y + r * p.1 := by ring
  rw [e] at hm1 hm2
  constructor
  · rw [abs_le]; constructor
    · by_contra h; push Not at h; nlinarith
    · by_contra h; push Not at h; nlinarith
  · rw [abs_le]; constructor
    · by_contra h; push Not at h; nlinarith
    · by_contra h; push Not at h; nlinarith

theorem kernelSlice_marginal {κ : LocalKernelClass} {a₀ r : ℝ} {w : ℝ × ℝ → ℂ}
    (hw : IsAdmissibleLocalKernel κ a₀ r w) (y : ℝ) (m : Fin 4) (U : ℝ) :
    ∫ τ, kernelSlice w y r m (U, τ) = 0 := by
  have h := Measure.integral_comp_mul_left (fun t => w (y + r * U - (m : ℝ) * t, t)) r
  have e : (fun τ => kernelSlice w y r m (U, τ)) =
      fun τ => (fun t => w (y + r * U - (m : ℝ) * t, t)) (r * τ) := by
    funext τ; unfold kernelSlice; congr 2; ring
  rw [e, h, hw.marginal (y + r * U) m, smul_zero]

/-- Mean value bound for the kernel along coordinate lines. -/
theorem admissibleKernel_lipschitz {κ : LocalKernelClass} {a₀ r : ℝ}
    {w : ℝ × ℝ → ℂ} (hw : IsAdmissibleLocalKernel κ a₀ r w) (x x' t t' : ℝ) :
    ‖w (x, t) - w (x', t')‖ ≤
      r⁻¹ * (κ.derivativeConstant * 3) ^ (κ.derivativeConstant * 3) * (|x - x'| + |t - t'|) := by
  set c := (κ.derivativeConstant * 3) ^ (κ.derivativeConstant * 3) with hc
  have hdiff : Differentiable ℝ w := hw.smooth.differentiable (by simp)
  have hx : ‖w (x, t) - w (x', t)‖ ≤ r⁻¹ * c * |x - x'| := by
    have hd : ∀ s, DifferentiableAt ℝ (fun s => w (s, t)) s := fun s =>
      (hdiff _).comp s ((differentiableAt_id).prodMk (differentiableAt_const _))
    have hb : ∀ s, ‖deriv (fun s => w (s, t)) s‖ ≤ r⁻¹ * c := fun s => by
      have := hw.derivativeBound 1 0 (s, t)
      simp only [localKernelPartial, iteratedDeriv_one, iteratedDeriv_zero] at this
      have e : κ.derivativeConstant * (((1 + 0 : ℕ) : ℝ) + 2) = κ.derivativeConstant * 3 := by
        norm_num
      simp only [e] at this
      simpa only [Nat.add_zero, pow_one] using this
    have := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ) (fun s _ => hd s)
      (fun s _ => hb s) convex_univ (Set.mem_univ x') (Set.mem_univ x)
    rwa [Real.norm_eq_abs] at this
  have ht : ‖w (x', t) - w (x', t')‖ ≤ r⁻¹ * c * |t - t'| := by
    have hd : ∀ s, DifferentiableAt ℝ (fun s => w (x', s)) s := fun s =>
      (hdiff _).comp s ((differentiableAt_const _).prodMk differentiableAt_id)
    have hb : ∀ s, ‖deriv (fun s => w (x', s)) s‖ ≤ r⁻¹ * c := fun s => by
      have := hw.derivativeBound 0 1 (x', s)
      simp only [localKernelPartial, iteratedDeriv_one, iteratedDeriv_zero] at this
      have e : κ.derivativeConstant * (((0 + 1 : ℕ) : ℝ) + 2) = κ.derivativeConstant * 3 := by
        norm_num
      simp only [e] at this
      simpa only [Nat.zero_add, pow_one] using this
    have := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ) (fun s _ => hd s)
      (fun s _ => hb s) convex_univ (Set.mem_univ t') (Set.mem_univ t)
    rwa [Real.norm_eq_abs] at this
  calc ‖w (x, t) - w (x', t')‖ ≤ ‖w (x, t) - w (x', t)‖ + ‖w (x', t) - w (x', t')‖ := by
        rw [← sub_add_sub_cancel (w (x, t)) (w (x', t)) (w (x', t'))]; exact norm_add_le _ _
    _ ≤ r⁻¹ * c * |x - x'| + r⁻¹ * c * |t - t'| := add_le_add hx ht
    _ = _ := by ring

end TrilinearHT.Auto

end
