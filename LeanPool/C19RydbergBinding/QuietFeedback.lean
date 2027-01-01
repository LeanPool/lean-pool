/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19RydbergBinding.QuietSource
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # Exact transverse restoring force on the quiet history -/

@[expose] public section

namespace Rydberg.Quiet

open Stage1Native Stage1Native.SharedAction LeanEinstein LeanEinstein.Stage2
open LeanEinstein.V37WeakSourceBalance Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

private def coordinateTail (i : ℤ) : ℝ := (1 + |(i : ℝ)|) ^ (-(5 / 4) : ℝ)

private theorem coordinateTail_nonneg (i : ℤ) : 0 ≤ coordinateTail i := by
  unfold coordinateTail
  positivity

private theorem coordinateTail_summable : Summable coordinateTail := by
  let tail (i : ℤ) := 1 / |(i : ℝ)| ^ (5 / 4 : ℝ)
  have summableTail : Summable tail := by
    simpa [tail] using (Real.summable_one_div_int_add_rpow 0 (5 / 4)).2 (by norm_num)
  let spike (i : ℤ) : ℝ := if i = 0 then 1 else 0
  have hs : Summable spike := summable_of_ne_finset_zero
    (s := {0}) (by intro i hi; simp [spike, Finset.notMem_singleton.mp hi])
  apply (summableTail.add hs).of_nonneg_of_le coordinateTail_nonneg
  intro i
  by_cases hi : i = 0
  · subst i
    simp [coordinateTail, spike, tail, Real.zero_rpow (by norm_num : (5 / 4 : ℝ) ≠ 0)]
  · simp only [spike, ite_eq_right hi, add_zero]
    unfold coordinateTail tail
    have hc : (i : ℝ) ≠ 0 := by exact_mod_cast hi
    rw [Real.rpow_neg (by positivity), one_div]
    exact inv_anti₀ (Real.rpow_pos_of_pos (abs_pos.mpr hc) _)
      (Real.rpow_le_rpow (abs_nonneg _) (by linarith) (by norm_num))

private def coordinates : CubicSite ≃ ℤ × ℤ × ℤ where
  toFun i := (i 0, i 1, i 2)
  invFun i := ![i.1, i.2.1, i.2.2]
  left_inv i := by funext j; fin_cases j <;> rfl
  right_inv := by rintro ⟨x, y, z⟩; rfl

private theorem coordinateProduct_summable :
    Summable (fun i : CubicSite => coordinateTail (i 0) * coordinateTail (i 1) * coordinateTail
      (i 2)) := by
  have h := coordinateTail_summable.mul_of_nonneg coordinateTail_summable coordinateTail_nonneg
    coordinateTail_nonneg
  have h' := coordinateTail_summable.mul_of_nonneg h coordinateTail_nonneg
    (by intro i; exact mul_nonneg (coordinateTail_nonneg _) (coordinateTail_nonneg _))
  simpa [coordinates, Function.comp_def, mul_assoc] using (coordinates.summable_iff).2 h'

private theorem radial_tail_le_product (i : CubicSite) :
    1 / (1 + latticeRadius i) ^ 4 ≤ coordinateTail (i 0) * coordinateTail (i 1) * coordinateTail
      (i 2) := by
  let r := 1 + latticeRadius i
  have hr : 1 ≤ r := by dsimp [r]; linarith [lattice_radius_nonnegative i]
  have hp : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have each (j : Fin 3) : r ^ (-(5 / 4) : ℝ) ≤ coordinateTail (i j) := by
    unfold coordinateTail
    rw [Real.rpow_neg hp.le, Real.rpow_neg (by positivity)]
    apply inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
    exact Real.rpow_le_rpow (by positivity)
      (add_le_add_right (lattice_coordinate_le_radius i j) 1) (by norm_num)
  have hprod := mul_le_mul (mul_le_mul (each 0) (each 1) (by positivity)
    (coordinateTail_nonneg _)) (each 2) (by positivity)
    (mul_nonneg (coordinateTail_nonneg _) (coordinateTail_nonneg _))
  change 1 / r ^ 4 ≤ _
  calc
    1 / r ^ 4 = r ^ (-4 : ℝ) := by rw [Real.rpow_neg hp.le]; norm_num [one_div]
    _ ≤ r ^ (-((5 / 4) : ℝ) + (-(5 / 4)) + (-(5 / 4))) :=
      Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
    _ ≤ _ := by simpa only [Real.rpow_add hp] using hprod

theorem weighted_green_fifth_summable :
    Summable (fun i : CubicSite => (1 + latticeRadius i) * c19SliceKernel i ^ 5) := by
  obtain ⟨M, hM, hG⟩ := c19_slice_kernel_inverse_distance_bound
  apply (coordinateProduct_summable.mul_left (M ^ 5)).of_nonneg_of_le
  · intro i
    exact mul_nonneg (by linarith [lattice_radius_nonnegative i]) (pow_nonneg (green_nonnegative
      i) _)
  · intro i
    have radius_pos : 0 < 1 + latticeRadius i := by linarith [lattice_radius_nonnegative i]
    have h := pow_le_pow_left₀ (green_nonnegative i) ((le_abs_self _).trans (hG i)) 5
    rw [div_pow] at h
    have bound := mul_le_mul_of_nonneg_left h radius_pos.le
    have cancel : (1 + latticeRadius i) * (M ^ 5 / (1 + latticeRadius i) ^ 5) =
        M ^ 5 * ((1 + latticeRadius i) ^ 4)⁻¹ := by field_simp [radius_pos.ne']
    rw [cancel] at bound
    apply bound.trans
    exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using radial_tail_le_product i)
      (pow_nonneg hM _)

theorem green_fifth_summable : Summable (fun i : CubicSite => c19SliceKernel i ^ 5) := by
  apply weighted_green_fifth_summable.of_nonneg_of_le
    (fun i => pow_nonneg (green_nonnegative i) _)
  intro i
  exact le_mul_of_one_le_left (pow_nonneg (green_nonnegative i) _)
    (by linarith [lattice_radius_nonnegative i])

/-- Spatial upper envelope for the resident population on the quiet source. -/
def populationEnvelope (i : CubicSite) : ℝ :=
  (3 * 38 ^ 5 / 19 ^ 8) * c19SliceKernel i ^ 5 + if i = 0 then 2 / 3 else 0

theorem population_envelope_summable : Summable populationEnvelope := by
  unfold populationEnvelope
  apply (green_fifth_summable.mul_left _).add
  exact summable_of_ne_finset_zero (s := {0})
    (by intro i hi; simp [Finset.notMem_singleton.mp hi])

theorem population_le_source_envelope (s : ℝ) (i : CubicSite)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : dentRadius s i ∈ Set.Icc 18 19) :
    pointPopulation s i ≤ s * populationEnvelope i := by
  have d : 361 - dentRadius s i ^ 2 = s * c19SliceKernel i * (19 + dentRadius s i) := by
    unfold dentRadius
    ring
  have hG := green_nonnegative i
  have nonnegative : 0 ≤ 361 - dentRadius s i ^ 2 := by
    rw [d]
    positivity [hs.1, hG, hr.1]
  have bound : 361 - dentRadius s i ^ 2 ≤ 38 * s * c19SliceKernel i := by
    rw [d, mul_assoc]
    nlinarith only [mul_le_mul_of_nonneg_left
      (show 19 + dentRadius s i ≤ 38 by linarith [hr.2]) (mul_nonneg hs.1 hG)]
  have well : -w (dentRadius s i ^ 2) ≤ s * ((3 * 38 ^ 5 / 19 ^ 8) * c19SliceKernel i ^ 5) := by
    have hd := pow_le_pow_left₀ nonnegative bound 5
    have hpow : s ^ 5 ≤ s := by
      have ss : s ^ 4 ≤ 1 := pow_le_one₀ hs.1 hs.2
      calc
        s ^ 5 = s * s ^ 4 := by ring
        _ ≤ s * 1 := mul_le_mul_of_nonneg_left ss hs.1
        _ = s := mul_one s
    unfold w
    have hd' := mul_le_mul_of_nonneg_left hd (show 0 ≤ (3 : ℝ) / 19 ^ 8 by norm_num)
    have hs' := mul_le_mul_of_nonneg_right hpow (show 0 ≤ (3 * 38 ^ 5 / 19 ^ 8) * c19SliceKernel
      i ^ 5 by
      positivity)
    nlinarith only [hd', hs']
  unfold pointPopulation populationEnvelope
  by_cases hi : i = 0
  · simp only [ite_eq_left hi, mul_one, mul_add]
    have rp : 0 < dentRadius s i := by linarith [hr.1]
    have core : 12 * s / dentRadius s i ≤ s * (2 / 3) := by
      apply (div_le_iff₀ rp).2
      nlinarith only [mul_le_mul_of_nonneg_left hr.1 hs.1]
    exact add_le_add well core
  · simp only [ite_eq_right hi, mul_zero, zero_div, add_zero]
    exact well

/-- Native resident axial matter profile at a given time layer. -/
def resident (s : ℝ) (n : ℕ) : Rydberg.Native.Profile := fun i => (history s n).psi i 2

/-- Axial regulator profile of the exact quiet source. -/
def radialProfile (s : ℝ) : Rydberg.Native.Profile := fun i => (dentRadius s i : ℂ)

/-- Onsite matter stiffness of the quiet point-source history. -/
def matterRate (s : ℝ) (i : CubicSite) := dentRadius s i ^ 2 + pointPopulation s i

/-- Reciprocal transverse drive applied to the regulator by the area variation. -/
def regulatorDrive (s : ℝ) (n : ℕ) (u : Rydberg.Native.Profile) (i : CubicSite) : ℂ :=
  -Rydberg.Native.restoring (resident s n) (radialProfile s) u (fun _ => 0) i

theorem resident_normSq (s : ℝ) (n : ℕ) (i : CubicSite)
    (reading : density ((history s n).psi i) = pointPopulation s i) :
    Complex.normSq (resident s n i) = pointPopulation s i := by
  have eq : Complex.normSq ((history s n).psi i 2) = density ((history s n).psi i) := by
    simp [history, rotatingLayers, density, c3ScaleComplex, haloDirection, basis,
      Fin.sum_univ_three]
  exact eq.trans reading

/-- This is the incident native regulator force on the trial launch,
expressed using the matter detuning at the source site. -/
theorem regulator_drive_from_mode (s rate : ℝ) (n : ℕ) (u : Rydberg.Native.Profile) (i : CubicSite)
    (hr : dentRadius s i ≠ 0)
    (reading : density ((history s n).psi i) = pointPopulation s i)
    (mode : Rydberg.Native.matter (resident s n) (radialProfile s) u (fun _ => 0) i =
      (rate : ℂ) * u i) :
    regulatorDrive s n u i =
      conj (resident s n i) * ((rate - matterRate s i : ℝ) : ℂ) * u i / (dentRadius s i : ℂ) := by
  let a := Rydberg.Native.stencil
    (Rydberg.Native.area (resident s n) (radialProfile s) u (fun _ => 0)) i
  have zeroStencil : Rydberg.Native.stencil (fun _ => (0 : ℂ)) i = 0 := by
    simp [scalarC19Laplacian]
  have hm : ((matterRate s i : ℝ) : ℂ) * u i + (2 / 361) * (dentRadius s i : ℂ) * a = (rate : ℂ)
    * u i := by
    unfold Rydberg.Native.matter at mode
    rw [resident_normSq s n i reading] at mode
    simpa [a, radialProfile, matterRate, Complex.normSq_ofReal, pow_two, add_comm] using mode
  have hproduct : (2 / 361) * (dentRadius s i : ℂ) * a =
      ((rate : ℂ) - (matterRate s i : ℂ)) * u i := by
    linear_combination hm
  have force : regulatorDrive s n u i = (2 / 361) * conj (resident s n i) * a := by
    unfold regulatorDrive Rydberg.Native.restoring
    simp [zeroStencil, a]
  rw [force, Complex.ofReal_sub]
  apply (eq_div_iff (by exact_mod_cast hr : (dentRadius s i : ℂ) ≠ 0)).2
  linear_combination (conj (resident s n i)) * hproduct

theorem population_envelope_nonnegative (i : CubicSite) : 0 ≤ populationEnvelope i := by
  unfold populationEnvelope
  have h := green_nonnegative i
  split <;> positivity

theorem uniform_matter_rate (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (radius : ∀ i, dentRadius s i ∈ Set.Icc 18 19)
    (pop : ∀ i, 0 ≤ pointPopulation s i)
    (M : ℝ) (hM : 0 ≤ M) (green : ∀ i, c19SliceKernel i ≤ M) (i : CubicSite) :
    |matterRate s i - 361| ≤ s * (38 * M + ((3 * 38 ^ 5 / 19 ^ 8) * M ^ 5 + 2 / 3)) := by
  have r := radius i
  have dent : 361 - dentRadius s i ^ 2 = s * c19SliceKernel i * (19 + dentRadius s i) := by
    unfold dentRadius
    ring
  have d0 : 0 ≤ 361 - dentRadius s i ^ 2 := by
    rw [dent]
    positivity [hs.1, green_nonnegative i, r.1]
  have d1 : 361 - dentRadius s i ^ 2 ≤ s * (38 * M) := by
    rw [dent, mul_assoc, mul_comm 38]
    refine mul_le_mul_of_nonneg_left ?_ hs.1
    exact mul_le_mul (green i) (by linarith [r.2]) (by linarith [r.1]) hM
  have pe : populationEnvelope i ≤ (3 * 38 ^ 5 / 19 ^ 8) * M ^ 5 + 2 / 3 := by
    unfold populationEnvelope
    exact add_le_add (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (green_nonnegative i) (green i) 5) (by norm_num))
      (by split <;> norm_num)
  have hpop := (population_le_source_envelope s i hs r).trans (mul_le_mul_of_nonneg_left pe hs.1)
  rw [show matterRate s i - 361 = -(361 - dentRadius s i ^ 2) + pointPopulation s i by
    unfold matterRate; ring]
  calc
    _ ≤ |-(361 - dentRadius s i ^ 2)|+|pointPopulation s i| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_neg, abs_of_nonneg d0, abs_of_nonneg (pop i), mul_add]
      exact add_le_add d1 hpop

/-- A candidate of squared amplitude at most `A * s³` and local
detuning bounded by `D * s` drives the live regulator at order
`s³` in square-summed amplitude. The spatial weight is the exact
quiet-source population envelope. -/
theorem mode_drive_normSq_bound (s rate A D : ℝ) (n : ℕ)
    (u : Rydberg.Native.Profile) (i : CubicSite) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hr : dentRadius s i ∈ Set.Icc 18 19) (hA : 0 ≤ A)
    (reading : density ((history s n).psi i) = pointPopulation s i)
    (mode : Rydberg.Native.matter (resident s n) (radialProfile s) u (fun _ => 0) i =
      (rate : ℂ) * u i)
    (amplitude : Complex.normSq (u i) ≤ A * s ^ 3)
    (detuning : |rate - matterRate s i| ≤ D * s) :
    Complex.normSq (regulatorDrive s n u i) ≤ (A * D ^ 2 / 324) * s ^ 6 * populationEnvelope i := by
  have rp : 0 < dentRadius s i := by linarith [hr.1]
  have powBound : (rate - matterRate s i) ^ 2 ≤ D ^ 2 * s ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) detuning 2
    simpa only [sq_abs, mul_pow] using h
  rw [regulator_drive_from_mode s rate n u i rp.ne' reading mode,
    Complex.normSq_div, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_conj,
    resident_normSq s n i reading, Complex.normSq_ofReal, Complex.normSq_ofReal]
  have hdenom : (324 : ℝ) ≤ dentRadius s i * dentRadius s i := by
    nlinarith only [hr.1, sq_nonneg (dentRadius s i - 18)]
  have hρ := population_le_source_envelope s i hs hr
  have hnum : pointPopulation s i * ((rate - matterRate s i) * (rate - matterRate s i)) *
      Complex.normSq (u i) ≤ (s * populationEnvelope i) * (D ^ 2 * s ^ 2) * (A * s ^ 3) := by
    exact mul_le_mul (mul_le_mul hρ (by simpa only [pow_two] using powBound)
      (mul_self_nonneg _) (by positivity [hs.1, population_envelope_nonnegative i]))
      amplitude (Complex.normSq_nonneg _) (by positivity [hs.1, population_envelope_nonnegative i])
  calc
    _ ≤ ((s * populationEnvelope i) * (D ^ 2 * s ^ 2) * (A * s ^ 3)) / (dentRadius s i *
      dentRadius s i) :=
      div_le_div_of_nonneg_right hnum (mul_self_nonneg _)
    _ ≤ ((s * populationEnvelope i) * (D ^ 2 * s ^ 2) * (A * s ^ 3)) / 324 :=
      div_le_div_of_nonneg_left (by positivity [hs.1, population_envelope_nonnegative i])
        (by norm_num) hdenom
    _ = _ := by ring

theorem summed_mode_drive_on_quiet_source (s rate A D : ℝ) (n : ℕ)
    (u : Rydberg.Native.Profile) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hr : ∀ i, dentRadius s i ∈ Set.Icc 18 19) (hA : 0 ≤ A)
    (reading : ∀ i, density ((history s n).psi i) = pointPopulation s i)
    (mode : ∀ i, Rydberg.Native.matter (resident s n) (radialProfile s) u (fun _ => 0) i =
      (rate : ℂ) * u i)
    (amplitude : ∀ i, Complex.normSq (u i) ≤ A * s ^ 3)
    (detuning : ∀ i, |rate - matterRate s i| ≤ D * s) :
    Summable (fun i => Complex.normSq (regulatorDrive s n u i)) ∧
      (∑' i, Complex.normSq (regulatorDrive s n u i)) ≤
        (A * D ^ 2 / 324) * s ^ 6 * (∑' i, populationEnvelope i) := by
  have upper := population_envelope_summable.mul_left ((A * D ^ 2 / 324) * s ^ 6)
  have bound (i : CubicSite) := mode_drive_normSq_bound s rate A D n u i hs (hr i) hA
      (reading i) (mode i) (amplitude i) (detuning i)
  have actual := upper.of_nonneg_of_le (fun i => Complex.normSq_nonneg (regulatorDrive s n u i))
    bound
  exact ⟨actual, (actual.tsum_le_tsum bound upper).trans_eq
    (population_envelope_summable.tsum_mul_left _)⟩

end
end Rydberg.Quiet
