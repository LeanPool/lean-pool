/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.LatticeDiracDerivation.LorentzSpin
public import LeanPool.C19Heisenberg.Spin

/-! Directional spin operators and their moments over a finite family of amplitudes. -/

@[expose] public section

noncomputable section
namespace C19Pauli
open LeanDirac C19Heisenberg
open Complex (I)
open scoped ComplexConjugate

/-- Real coefficients in the ordered basis of cubical spin generators. -/
structure Direction where
  /-- Coefficient of the first cubical generator. -/
  x : ℝ
  /-- Coefficient of the second cubical generator. -/
  y : ℝ
  /-- Coefficient of the third cubical generator. -/
  z : ℝ

/-- Euclidean scalar product in the cubical generator basis. -/
def Direction.dot (u v : Direction) : ℝ := u.x*v.x + u.y*v.y + u.z*v.z

/-- Oriented vector product in the cubical generator basis. -/
def Direction.cross (u v : Direction) : Direction :=
  ⟨u.y*v.z-u.z*v.y, u.z*v.x-u.x*v.z, u.x*v.y-u.y*v.x⟩

/-- The three unit coordinate directions in cyclic order. -/
def axisDir : Axis → Direction
  | 0 => ⟨1,0,0⟩
  | 1 => ⟨0,1,0⟩
  | _ => ⟨0,0,1⟩

/-- Four-component spin operator for a real combination of cube directions. -/
def along (u : Direction) (z : CubicalCell4) : CubicalCell4 := fun j =>
  u.x * standardCubicalSpin 0 z j + u.y * standardCubicalSpin 1 z j +
    u.z * standardCubicalSpin 2 z j

theorem along_axis (a : Axis) (z : CubicalCell4) :
    along (axisDir a) z = standardCubicalSpin a z := by
  funext j
  fin_cases a <;> simp [axisDir, along]

/-- The actual two identical blocks in the imported coordinate convention. -/
def block (u : Direction) (q : UniformCell2) : UniformCell2
  | 0 => (-u.x * q 0 + (u.z - I * u.y) * q 1) / 2
  | _ => ((u.z + I * u.y) * q 0 + u.x * q 1) / 2

/-- First pair of spinor components in the Dirac readout. -/
def top (z : CubicalCell4) : UniformCell2 := fun j => z (Fin.castAdd 2 j)
/-- Second pair of spinor components in the Dirac readout. -/
def bot (z : CubicalCell4) : UniformCell2 := fun j => z (Fin.natAdd 2 j)

/-- The block entries are computed from transport generators. -/
theorem along_blocks (u : Direction) (z : CubicalCell4) :
    top (along u z) = block u (top z) ∧ bot (along u z) = block u (bot z) := by
  constructor <;> funext j <;> fin_cases j <;>
    simp [top, bot, along, block, standardCubicalSpin, standardCubicalPlaneBivector,
      standardCubicalGamma, cubicalStandardAlphaX, cubicalStandardAlphaY, cubicalStandardAlphaZ] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

theorem along_linear (u : Direction) (c d : ℂ) (z w : CubicalCell4) :
    along u (fun j => c*z j + d*w j) = fun j => c*along u z j + d*along u w j := by
  funext j
  fin_cases j <;>
    simp [along, standardCubicalSpin, standardCubicalPlaneBivector, standardCubicalGamma,
      cubicalStandardAlphaX, cubicalStandardAlphaY, cubicalStandardAlphaZ] <;> ring

theorem along_adjoint (u : Direction) (z w : CubicalCell4) :
    cubicalCell4Inner (along u z) w = cubicalCell4Inner z (along u w) := by
  have expand (v : CubicalCell4) (f : Fin 4 → ℂ) :
      (∑ j, f j * along u v j) =
      u.x * (∑ j, f j * standardCubicalSpin 0 v j) +
      u.y * (∑ j, f j * standardCubicalSpin 1 v j) +
      u.z * (∑ j, f j * standardCubicalSpin 2 v j) := by
    simp only [along, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
    · apply Finset.sum_congr rfl
      intros
      ring
  unfold cubicalCell4Inner
  rw [expand]
  have h := standard_cubical_spin_is_hermitian
  unfold cubicalCell4Inner at h
  rw [h, h, h]
  simp only [along, Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Product of two spin blocks in the cubical coordinate convention. -/
theorem block_product (u v : Direction) (z : UniformCell2) :
    block u (block v z) = fun j =>
      (u.dot v : ℂ) / 4 * z j + I / 2 * block (u.cross v) z j := by
  funext j
  fin_cases j <;> apply Complex.ext <;>
    simp [block, Direction.dot, Direction.cross, Complex.mul_re, Complex.mul_im] <;> ring

private theorem blocks_ext {z w : CubicalCell4} (ht : top z = top w) (hb : bot z = bot w) :
    z = w := by
  funext i
  fin_cases i
  · exact congrFun ht 0
  · exact congrFun ht 1
  · exact congrFun hb 0
  · exact congrFun hb 1

theorem along_product (u v : Direction) (z : CubicalCell4) :
    along u (along v z) = fun j =>
      (u.dot v : ℂ) / 4 * z j + I / 2 * along (u.cross v) z j := by
  apply blocks_ext
  · rw [(along_blocks _ _).1, (along_blocks _ _).1, block_product,
      ← (along_blocks _ _).1]
    rfl
  · rw [(along_blocks _ _).2, (along_blocks _ _).2, block_product,
      ← (along_blocks _ _).2]
    rfl

theorem along_square (u : Direction) (z : CubicalCell4) :
    along u (along u z) = fun j => (u.dot u : ℂ) / 4 * z j := by
  rw [along_product]
  simp [along, Direction.cross, mul_comm]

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

theorem power_nonneg : 0 ≤ power s F :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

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

theorem var_nonneg (u : Direction) : 0 ≤ varSpin s F u := by
  unfold varSpin cov
  simp only [inner_self, Complex.ofReal_re]
  exact div_nonneg (power_nonneg s _) (power_nonneg s F)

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
  have h := var_nonneg s F (meanVector s F)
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
  rw [← Real.sqrt_mul (var_nonneg s F u), Real.le_sqrt (by positivity)
    (mul_nonneg (var_nonneg s F u) (var_nonneg s F v)), div_pow, sq_abs]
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

end C19Pauli
