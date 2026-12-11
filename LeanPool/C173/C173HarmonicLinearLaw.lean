/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173HarmonicGraphReadout
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Harmonic linear Gaussian laws for the physical Gibbs initialization -/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace C173.RootDensity

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The native harmonic potential is the quadratic form of its literal
matrix with the physical factor 1/2. -/
theorem harmonic_potential_eq_dot (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    quarticPotential 0 0 M x = (x ⬝ᵥ (M *ᵥ x))/2 := by
  simp only [quarticPotential, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_div,
    add_zero, Matrix.mulVec, dotProduct, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

omit [DecidableEq ι] in
private theorem harmonic_potential_translate (M : Matrix ι ι ℝ) (hsym : M.IsSymm) (x c : ι → ℝ) :
    quarticPotential 0 0 M (x-c) =
      quarticPotential 0 0 M x - x ⬝ᵥ (M *ᵥ c) + quarticPotential 0 0 M c := by
  have hc := Matrix.dotProduct_transpose_mulVec M x c
  rw [hsym.eq] at hc
  simp only [harmonic_potential_eq_dot, mulVec_sub, sub_dotProduct, dotProduct_sub, ← hc]
  ring

/-- An arbitrary real form of the literal harmonic Gibbs measure has the
centered Gaussian MGF, using the exact inverse physical stiffness. -/
theorem harmonic_linear_mgf (M : Matrix ι ι ℝ) (hM : M.PosDef)
    (b : ι → ℝ) {T : ℝ} (hT : 0 < T) (hZ : 0 < gibbsNormalizer 0 0 M T) (t : ℝ) :
    mgf (fun x ↦ b ⬝ᵥ x) (gibbsMeasure 0 0 M T) t =
      Real.exp ((T * (b ⬝ᵥ (M⁻¹ *ᵥ b))) * t^2 / 2) := by
  let y := M⁻¹ *ᵥ b
  let c : ι → ℝ := (T*t) • y
  let Z := gibbsNormalizer 0 0 M T
  let E := Real.exp ((T * (b ⬝ᵥ y)) * t^2 / 2)
  have hMdet : IsUnit M.det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
  have hy : M *ᵥ y = b := by
    rw [show y = M⁻¹ *ᵥ b from rfl, mulVec_mulVec, M.mul_nonsing_inv hMdet, one_mulVec]
  have hc : M *ᵥ c = (T*t) • b := by rw [show c = (T*t) • y from rfl, mulVec_smul, hy]
  have hq : quarticPotential 0 0 M c = ((T*t)^2 * (b ⬝ᵥ y))/2 := by
    rw [harmonic_potential_eq_dot, hc]
    simp only [c, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm y b]
    ring
  have hxc (x : ι → ℝ) : x ⬝ᵥ (M *ᵥ c) = (T*t) * (b ⬝ᵥ x) := by
    rw [hc, dotProduct_smul, smul_eq_mul, dotProduct_comm x b]
  have hw : Measurable (fun x ↦ gibbsWeight 0 0 M T x / Z) :=
    ((continuous_gibbsWeight 0 0 M T).div_const _).measurable
  have hp (x : ι → ℝ) : 0 ≤ gibbsWeight 0 0 M T x / Z :=
    div_nonneg (Real.exp_pos _).le hZ.le
  have hpoint (x : ι → ℝ) :
      (ENNReal.ofReal (gibbsWeight 0 0 M T x / Z)).toReal • Real.exp (t * (b ⬝ᵥ x)) =
      (E / Z) * gibbsWeight 0 0 M T (x-c) := by
    rw [ENNReal.toReal_ofReal (hp x), smul_eq_mul]
    simp only [gibbsWeight,
      harmonic_potential_translate M hM.isHermitian.isSymm x c, hq, hxc]
    unfold E
    rw [div_mul_eq_mul_div, ← Real.exp_add, div_mul_eq_mul_div, ← Real.exp_add]
    congr 2
    field_simp [hT.ne']
    ring
  unfold mgf gibbsMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [hpoint]
  rw [integral_const_mul, integral_sub_right_eq_self (gibbsWeight 0 0 M T)]
  change E / Z * Z = E
  exact div_mul_cancel₀ E hZ.ne'

/-- Every actual initial spatial projection is Gaussian, with its exact
variance. This permits arbitrary spatial test coefficients. -/
theorem harmonic_linear_gibbs_hasLaw (M : Matrix ι ι ℝ) (hM : M.PosDef) (b : ι → ℝ)
    {T : ℝ} (hT : 0 < T) [IsProbabilityMeasure (gibbsMeasure 0 0 M T)] :
    HasLaw (fun x ↦ b ⬝ᵥ x)
      (gaussianReal 0 (Real.toNNReal (T*(b ⬝ᵥ (M⁻¹ *ᵥ b))))) (gibbsMeasure 0 0 M T) := by
  have hZ0 : 0 ≤ gibbsNormalizer 0 0 M T := integral_nonneg fun _ ↦ Real.exp_nonneg _
  have hZ : 0 < gibbsNormalizer 0 0 M T := lt_of_le_of_ne hZ0 fun h ↦ by
    have hmass : gibbsMeasure 0 0 M T Set.univ = 1 := measure_univ
    simp [gibbsMeasure, ← h] at hmass
  let y := M⁻¹ *ᵥ b
  have hMy : M *ᵥ y = b := by
    rw [show y = M⁻¹ *ᵥ b from rfl, mulVec_mulVec,
      M.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hM.det_pos.ne'), one_mulVec]
  have hVar : 0 ≤ T*(b ⬝ᵥ y) := by
    rw [← hMy, dotProduct_comm (M *ᵥ y) y]
    exact mul_nonneg hT.le
      (by simpa only [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg y)
  let v := Real.toNNReal (T*(b ⬝ᵥ y))
  let F (x : ι → ℝ) := b ⬝ᵥ x
  have hF : AEMeasurable F (gibbsMeasure 0 0 M T) := by
    apply Measurable.aemeasurable
    exact Finset.univ.measurable_fun_sum fun i _ ↦ measurable_const.mul (measurable_pi_apply i)
  refine ⟨hF, ?_⟩
  symm
  apply TauCeti.Measure.ext_of_mgf
  · simp [integrableExpSet_id_gaussianReal]
  · filter_upwards with t
    rw [mgf_id_map hF, show F = (fun x ↦ b ⬝ᵥ x) from rfl, harmonic_linear_mgf M hM b hT hZ]
    have hg : HasLaw id (gaussianReal 0 v) (gaussianReal 0 v) := by simp
    rw [mgf_gaussianReal hg, Real.coe_toNNReal _ hVar, show y = M⁻¹ *ᵥ b from rfl]
    ring_nf

/-- The positive trap and nonnegative graph spring imply positive
definiteness of the physical harmonic matrix. -/
theorem harmonicGraphMatrix_posDef (G : SimpleGraph ι) [DecidableRel G.Adj]
    {α κ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) : (harmonicGraphMatrix G α κ).PosDef := by
  have hsym : (harmonicGraphMatrix G α κ).IsSymm :=
    Matrix.IsSymm.ext fun i j ↦ harmonicGraphMatrix_symm G α κ j i
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_iff_isSymm.mpr hsym, ?_⟩
  intro x hx
  simp only [star_trivial]
  have hnonzero : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨i, hi⟩ := hnonzero
  have hrad : 0 < radiusSq x := by
    unfold radiusSq
    exact Finset.sum_pos' (fun j _ ↦ sq_nonneg (x j))
      ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  have hq := harmonicGraphMatrix_coercive G α hκ x
  rw [harmonic_potential_eq_dot] at hq
  nlinarith only [hq, mul_pos (show 0 < α/2 by positivity) hrad]

end
end C173.RootDensity
