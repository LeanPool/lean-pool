/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Pauli.Directions

/-! The full spin covariance on a finite family of four-component amplitudes. -/

@[expose] public section

noncomputable section
namespace C19Pauli
open LeanDirac C19Heisenberg
open Complex (I)
open scoped ComplexConjugate

theorem inner_self (z : CubicalCell4) :
    cubicalCell4Inner z z = (cubicalCell4Density z : ℂ) := by
  simp only [cubicalCell4Inner, cubicalCell4Density, Complex.ofReal_sum, Complex.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.sq_norm]

theorem inner_flip (z w : CubicalCell4) : cubicalCell4Inner w z = conj (cubicalCell4Inner z w) := by
  simp [cubicalCell4Inner, mul_comm]

theorem inner_comb (z w y : CubicalCell4) (c d : ℂ) :
    cubicalCell4Inner z (fun j => c*w j + d*y j) =
      c*cubicalCell4Inner z w + d*cubicalCell4Inner z y := by
  simp only [cubicalCell4Inner, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intros
  ring

theorem inner_real (u : Direction) (z : CubicalCell4) :
    (cubicalCell4Inner z (along u z)).im = 0 := by
  have h := inner_flip z (along u z)
  rw [along_adjoint] at h
  have hi := congrArg Complex.im h
  rw [Complex.conj_im] at hi
  linarith

/-- Real unnormalized first moment of spin in a single four-component cell. -/
def entry (u : Direction) (z : CubicalCell4) : ℝ := (cubicalCell4Inner z (along u z)).re

theorem real_product (u v : Direction) (z : CubicalCell4) :
    (cubicalCell4Inner (along u z) (along v z)).re = u.dot v / 4 * cubicalCell4Density z := by
  rw [along_adjoint, along_product, inner_comb, inner_self]
  simp [Complex.mul_re, inner_real]

/-- Spin applied along u with the scalar center a subtracted. -/
def devSpin (u : Direction) (a : ℝ) (z : CubicalCell4) : CubicalCell4 :=
  fun j => (1:ℂ) * along u z j + (-a : ℂ) * z j

theorem real_centered (u v : Direction) (a b : ℝ) (z : CubicalCell4) :
    (cubicalCell4Inner (devSpin u a z) (devSpin v b z)).re =
      u.dot v / 4 * cubicalCell4Density z - a * entry v z -
      b * entry u z + a*b*cubicalCell4Density z := by
  unfold devSpin entry
  rw [inner_comb, inner_flip (along v z), inner_flip z, inner_comb, inner_comb,
    inner_self, along_adjoint v z z, inner_flip (along u z) (along v z)]
  simp [Complex.mul_re, real_product]
  ring

variable {ι : Type} (s : Finset ι) (F : ι → CubicalCell4)

/-- Sum of squared spinor norms over the chosen finite family. -/
def power : ℝ := ∑ k ∈ s, cubicalCell4Density (F k)
/-- Sum of the unnormalized first moments in direction u. -/
def moment (u : Direction) : ℝ := ∑ k ∈ s, entry u (F k)
/-- Directional mean normalized by the total intensity. -/
def mean (u : Direction) : ℝ := moment s F u / power s F
/-- Real centered spin overlap divided by the common intensity. -/
def cov (u v : Direction) : ℝ :=
  (∑ k ∈ s, (cubicalCell4Inner (devSpin u (mean s F u) (F k))
    (devSpin v (mean s F v) (F k))).re) / power s F
/-- Directional variance, given by the diagonal of the covariance form. -/
def varSpin (u : Direction) : ℝ := cov s F u u
/-- Three coordinate means of one finite family of spinors. -/
def meanVector : Direction := ⟨mean s F (axisDir 0), mean s F (axisDir 1), mean s F (axisDir 2)⟩

theorem cov_formula (hn : 0 < power s F) (u v : Direction) :
    cov s F u v = u.dot v / 4 - mean s F u * mean s F v := by
  unfold cov
  simp only [real_centered, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  change (u.dot v / 4 * power s F - mean s F u * moment s F v -
    mean s F v * moment s F u + mean s F u * mean s F v * power s F) / _ = _
  unfold mean
  field_simp
  ring

theorem var_nonneg (hn : 0 < power s F) (u : Direction) : 0 ≤ varSpin s F u := by
  unfold varSpin cov
  simp only [inner_self, Complex.ofReal_re]
  exact div_nonneg (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) hn.le

theorem entry_axes (u : Direction) (z : CubicalCell4) :
    entry u z = u.x*entry (axisDir 0) z + u.y*entry (axisDir 1) z +
      u.z*entry (axisDir 2) z := by
  unfold entry
  rw [along_axis, along_axis, along_axis]
  simp only [along, cubicalCell4Inner, Complex.re_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [Complex.mul_re, Complex.mul_im]
  ring

theorem mean_dot (u : Direction) : mean s F u = u.dot (meanVector s F) := by
  unfold meanVector Direction.dot mean moment
  simp only [entry_axes u, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem polarization_bound (hn : 0 < power s F) :
    (meanVector s F).dot (meanVector s F) ≤ 1/4 := by
  have h := var_nonneg s F hn (meanVector s F)
  rw [varSpin, cov_formula s F hn, mean_dot] at h
  by_contra! he
  nlinarith

/-- Exact gap in the covariance inequality, including parallel directions. -/
theorem covariance_gap (hn : 0 < power s F) (u v : Direction) :
    varSpin s F u * varSpin s F v - cov s F u v ^ 2 - (mean s F (u.cross v) / 2)^2 =
      (u.cross v).dot (u.cross v) * (1 - 4 * (meanVector s F).dot (meanVector s F)) / 16 := by
  unfold varSpin
  rw [cov_formula s F hn, cov_formula s F hn, cov_formula s F hn,
    mean_dot, mean_dot s F v, mean_dot s F (u.cross v)]
  unfold Direction.dot Direction.cross
  ring

theorem directional_uncertainty (hn : 0 < power s F) (u v : Direction) :
    cov s F u v ^ 2 + (mean s F (u.cross v) / 2)^2 ≤ varSpin s F u * varSpin s F v := by
  have hnonneg (w : Direction) : 0 ≤ w.dot w := by
    unfold Direction.dot
    nlinarith [sq_nonneg w.x, sq_nonneg w.y, sq_nonneg w.z]
  have hp : 0 ≤ 1 - 4 * (meanVector s F).dot (meanVector s F) := by
    linarith [polarization_bound s F hn]
  have h := covariance_gap s F hn u v
  linarith [mul_nonneg (hnonneg (u.cross v)) hp]

theorem directional_product (hn : 0 < power s F) (u v : Direction) :
    |mean s F (u.cross v)| / 2 ≤ Real.sqrt (varSpin s F u) * Real.sqrt (varSpin s F v) := by
  rw [← Real.sqrt_mul (var_nonneg s F hn u), Real.le_sqrt (by positivity)
    (mul_nonneg (var_nonneg s F hn u) (var_nonneg s F hn v)), div_pow, sq_abs]
  nlinarith [directional_uncertainty s F hn u v, sq_nonneg (cov s F u v)]

/-- Sum of the spin variances along the three coordinate axes. -/
def totalVariance := varSpin s F (axisDir 0) + varSpin s F (axisDir 1) + varSpin s F (axisDir 2)

theorem total_formula (hn : 0 < power s F) :
    totalVariance s F = 3/4 - (meanVector s F).dot (meanVector s F) := by
  simp only [totalVariance, varSpin, cov_formula s F hn, Direction.dot, meanVector, axisDir]
  ring

theorem total_bound (hn : 0 < power s F) : 1/2 ≤ totalVariance s F := by
  rw [total_formula s F hn]
  linarith [polarization_bound s F hn]

theorem total_equality (hn : 0 < power s F) :
    totalVariance s F = 1/2 ↔ (meanVector s F).dot (meanVector s F) = 1/4 := by
  rw [total_formula s F hn]
  constructor <;> intro h <;> linarith

section Window
variable (p : Packet) (G : SpinField)

theorem power_window : power p.s G = intensity p.s G := (intensity_eq p.s G).symm

theorem mean_window (a : Axis) : mean p.s G (axisDir a) = avg p G a := by
  simp only [mean, moment, entry, along_axis, power_window, avg, pairing, act, Complex.re_sum]

theorem var_window (hn : 0 < intensity p.s G) (a : Axis) :
    varSpin p.s G (axisDir a) = sigma p G a ^ 2 := by
  have hp := hn
  rw [← power_window] at hp
  rw [varSpin, cov_formula _ _ hp, mean_window, variance _ _ hn]
  have h : (axisDir a).dot (axisDir a) = 1 := by fin_cases a <;> norm_num [axisDir, Direction.dot]
  rw [h, pow_two]

theorem sharp_sum (hn : 0 < intensity p.s G) :
    1/2 ≤ sigma p G 0 ^ 2 + sigma p G 1 ^ 2 + sigma p G 2 ^ 2 := by
  simp only [← var_window p G hn]
  exact total_bound p.s G (by rwa [power_window])

theorem both_attain_sum (i : Fin 2) :
    let H := restPacket p (basis i)
    sigma p H 0 ^ 2 + sigma p H 1 ^ 2 + sigma p H 2 ^ 2 = 1/2 := by
  obtain ⟨_, ha, hb, hc, _⟩ := both_spins p i
  dsimp only
  rw [ha, hb, hc]
  norm_num

end Window
end C19Pauli
