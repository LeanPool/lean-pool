/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187HermiteBasis
public import LeanPool.C187.C187HermiteWeakForm
public import LeanPool.C187.C187PhysicalOscillatorEigenform
public import LeanPool.C187.C187SectorTensor
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Derivatives, trap integrability, and exact energies of the native
normalized occupation tensors before separate antisymmetrization. -/

@[expose] public section

noncomputable section

open MeasureTheory Polynomial
open scoped ContDiff

namespace C187

variable {ι : Type*} [Fintype ι]

private theorem coordinateProduct_update [DecidableEq ι] (f : ι → ℝ → ℝ)
    (i : ι) (g : ℝ → ℝ) (x : EuclideanSpace ℝ ι) :
    coordinateProduct (Function.update f i g) x =
      (∏ j ∈ Finset.univ.erase i, f j (x j)) * g (x i) := by
  unfold coordinateProduct
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem contDiff_coordinateProduct {f : ι → ℝ → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (coordinateProduct f) :=
  contDiff_prod fun i _ ↦ (hf i).comp
    ((PiLp.proj 2 (fun _ : ι ↦ ℝ) i : EuclideanSpace ℝ ι →L[ℝ] ℝ).contDiff)

theorem fderiv_coordinateProduct [DecidableEq ι] {f : ι → ℝ → ℝ}
    (hf : ∀ i, Differentiable ℝ (f i)) (i : ι) (x : EuclideanSpace ℝ ι) :
    fderiv ℝ (coordinateProduct f) x (EuclideanSpace.basisFun ι ℝ i) =
      coordinateProduct (Function.update f i (deriv (f i))) x := by
  let e := EuclideanSpace.basisFun ι ℝ i
  let g (j : ι) (y : EuclideanSpace ℝ ι) := f j (y j)
  have hG (j : ι) : DifferentiableAt ℝ (g j) x := (hf j (x j)).comp x
    ((PiLp.proj 2 (fun _ : ι ↦ ℝ) j : EuclideanSpace ℝ ι →L[ℝ] ℝ).differentiableAt)
  have hder (j : ι) :
      fderiv ℝ (g j) x e = if j = i then deriv (f j) (x j) else 0 := by
    let Proj : EuclideanSpace ℝ ι →L[ℝ] ℝ := PiLp.proj 2 (fun _ : ι ↦ ℝ) j
    have h := ((hf j (x j)).hasDerivAt.comp_hasFDerivAt x Proj.hasFDerivAt).fderiv
    change fderiv ℝ (g j) x = deriv (f j) (x j) • Proj at h
    rw [h, smul_apply]
    change deriv (f j) (x j) * e j = _
    rw [show e = EuclideanSpace.single i 1 from EuclideanSpace.basisFun_apply (ι := ι) (𝕜 := ℝ) ..]
    rw [PiLp.single_apply]
    by_cases hj : j = i
    · subst j
      simp
    · simp [hj]
  change fderiv ℝ (fun y ↦ ∏ j ∈ Finset.univ, g j y) x e = _
  rw [fderiv_finsetProd (fun j _ ↦ hG j), sum_apply]
  simp only [smul_apply, smul_eq_mul, hder]
  rw [Finset.sum_eq_single i, ite_eq_left rfl, coordinateProduct_update]
  · intro j _ hj
    rw [ite_eq_right hj, mul_zero]
  · simp

theorem fderiv_fderiv_coordinateProduct [DecidableEq ι] {f : ι → ℝ → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (i : ι) (x : EuclideanSpace ℝ ι) :
    fderiv ℝ (fun y ↦ fderiv ℝ (coordinateProduct f) y (EuclideanSpace.basisFun ι ℝ i))
          x (EuclideanSpace.basisFun ι ℝ i) =
      coordinateProduct (Function.update f i (deriv (deriv (f i)))) x := by
  have hEq : (fun y ↦ fderiv ℝ (coordinateProduct f) y (EuclideanSpace.basisFun ι ℝ i)) =
      coordinateProduct (Function.update f i (deriv (f i))) :=
    funext (fderiv_coordinateProduct (fun j ↦ (hf j).differentiable (by simp)) i)
  rw [hEq, fderiv_coordinateProduct]
  · simp
  · intro j
    by_cases hji : j = i
    · subst j
      simpa only [Function.update_self] using
        ((contDiff_infty_iff_deriv.mp (hf i)).2.differentiable (by simp))
    · rw [Function.update_of_ne hji]
      exact (hf j).differentiable (by simp)

private theorem coordinate_mul_coordinateProduct [DecidableEq ι] (f : ι → ℝ → ℝ)
    (i : ι) (x : EuclideanSpace ℝ ι) :
    x i * coordinateProduct f x =
      coordinateProduct (Function.update f i (fun t ↦ t * f i t)) x := by
  rw [coordinateProduct_update, coordinateProduct,
    ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]
  ring

private theorem memLp_coordinateProduct_update [DecidableEq ι] {f : ι → ℝ → ℝ}
    (hc : ∀ j, Continuous (f j)) (hf : ∀ j, MemLp (f j) 2 volume)
    (i : ι) {g : ℝ → ℝ} (hgc : Continuous g) (hg : MemLp g 2 volume) :
    MemLp (coordinateProduct (Function.update f i g)) 2 volume := by
  apply memLp_coordinateProduct
  · intro j
    by_cases h : j = i
    · subst j
      simpa only [Function.update_self] using hgc
    · simpa only [Function.update_of_ne h] using hc j
  · intro j
    by_cases h : j = i
    · subst j
      simpa only [Function.update_self] using hg
    · simpa only [Function.update_of_ne h] using hf j

private theorem memLp_coordinate_mul_coordinateProduct {f : ι → ℝ → ℝ}
    (hc : ∀ j, Continuous (f j)) (hf : ∀ j, MemLp (f j) 2 volume)
    (i : ι) (hi : MemLp (fun t ↦ t * f i t) 2 volume) :
    MemLp (fun x ↦ x i * coordinateProduct f x) 2 volume := by
  classical
  simp_rw [coordinate_mul_coordinateProduct f i]
  exact memLp_coordinateProduct_update hc hf i (continuous_id.mul (hc i)) hi

end C187

namespace C187.PassB

private theorem memLp_sq_mul_hermiteOrbital (frequency : ℝ) (hω : 0 < frequency) (n : ℕ) :
    MemLp (fun x ↦ x ^ 2 * hermiteOrbital frequency n x) 2 volume := by
  let a := Real.sqrt (2 * frequency)
  let gauss := fun x : ℝ ↦ Real.exp ((-frequency / 2) * x ^ 2)
  change MemLp (fun x : ℝ ↦ x ^ 2 * (aeval (a * x) (hermite n) * gauss x)) 2 volume
  generalize hermite n = p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    convert hp.add hq using 1
    funext x
    simp only [map_add, Pi.add_apply]
    ring
  | monomial m c =>
    have hP : Continuous (fun x : ℝ ↦ aeval (a * x) (monomial m c)) :=
      (((monomial m c).contDiff_aeval ∞).comp (contDiff_const.mul contDiff_id)).continuous
    have hG : Continuous gauss := Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.pow 2))
    have hC : Continuous (fun x : ℝ ↦ x ^ 2 * (aeval (a * x) (monomial m c) * gauss x)) :=
      (continuous_id.pow 2).mul (hP.mul hG)
    apply (memLp_two_iff_integrable_sq hC.aestronglyMeasurable).2
    have hi := (integrable_rpow_mul_exp_neg_mul_sq hω
      (s := (((2 + m) * 2 : ℕ) : ℝ)) (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _))).const_mul
        ((algebraMap ℤ ℝ c) ^ 2 * (a ^ m) ^ 2)
    convert hi using 1
    funext x
    simp only [aeval_monomial, gauss, mul_pow, ← Real.exp_natCast_mul,
      Real.rpow_natCast, pow_mul, pow_add, Nat.cast_ofNat]
    rw [show (2 : ℝ) * (-frequency / 2 * x ^ 2) = -frequency * x ^ 2 by ring]
    ring

theorem normalizedHermiteOrbital_contDiff (frequency : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (normalizedHermiteOrbital frequency n) :=
  contDiff_const.mul (hermiteOrbital_contDiff frequency n)

private theorem normalizedHermiteOrbital_strong (frequency : ℝ) (hω : 0 < frequency)
    (n : ℕ) (x : ℝ) :
    -(1 / 2 : ℝ) * deriv (deriv (normalizedHermiteOrbital frequency n)) x +
      frequency ^ 2 * x ^ 2 / 2 * normalizedHermiteOrbital frequency n x =
        ((n : ℝ) + 1 / 2) * frequency * normalizedHermiteOrbital frequency n x := by
  have h := hermiteOrbital_oscillator frequency hω n x
  have hf := hermiteOrbital_contDiff frequency n
  let c := Real.sqrt (Real.sqrt frequency) /
    Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi)
  have h₁ : deriv (normalizedHermiteOrbital frequency n) =
      fun y ↦ c * deriv (hermiteOrbital frequency n) y := by
    funext y
    change deriv (fun z ↦ c * hermiteOrbital frequency n z) y = _
    exact deriv_const_mul c (hf.differentiable (by simp) y)
  have h₂ : Differentiable ℝ (deriv (hermiteOrbital frequency n)) :=
    (contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp)
  rw [h₁, deriv_const_mul c (h₂ x)]
  change -(1 / 2 : ℝ) * (c * deriv (deriv (hermiteOrbital frequency n)) x) +
      frequency ^ 2 * x ^ 2 / 2 * (c * hermiteOrbital frequency n x) =
        ((n : ℝ) + 1 / 2) * frequency * (c * hermiteOrbital frequency n x)
  linear_combination c * h

private theorem normalizedHermiteOrbital_mass_deriv_moment (frequency : ℝ)
    (hω : 0 < frequency) (n : ℕ) :
    MemLp (normalizedHermiteOrbital frequency n) 2 volume ∧
      MemLp (deriv (normalizedHermiteOrbital frequency n)) 2 volume ∧
      MemLp (deriv (deriv (normalizedHermiteOrbital frequency n))) 2 volume ∧
      MemLp (fun x ↦ x * normalizedHermiteOrbital frequency n x) 2 volume := by
  let f := hermiteOrbital frequency n
  let c := Real.sqrt (Real.sqrt frequency) /
    Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi)
  have hf := hermiteOrbital_form_memLp frequency hω n
  have hfc := hermiteOrbital_contDiff frequency n
  have hn : normalizedHermiteOrbital frequency n = fun x ↦ c * f x := rfl
  have hm : MemLp (normalizedHermiteOrbital frequency n) 2 volume := hn ▸ hf.1.const_mul c
  refine ⟨hm, ?_, ?_, ?_⟩
  · have he : deriv (normalizedHermiteOrbital frequency n) = fun x ↦ c * deriv f x := by
      funext x
      rw [hn, deriv_const_mul c (hfc.differentiable (by simp) x)]
    rw [he]
    exact hf.2.1.const_mul c
  · have hh : (fun x ↦ x ^ 2 * normalizedHermiteOrbital frequency n x) =
        fun x ↦ c * (x ^ 2 * f x) := by
      funext x
      rw [hn]
      ring
    have hw := (memLp_sq_mul_hermiteOrbital frequency hω n).const_mul c
    rw [← hh] at hw
    have he : deriv (deriv (normalizedHermiteOrbital frequency n)) =
        fun x ↦ 2 * ((frequency ^ 2 / 2) * (x ^ 2 * normalizedHermiteOrbital frequency n x) -
          (((n : ℝ) + 1 / 2) * frequency) * normalizedHermiteOrbital frequency n x) := by
      funext x
      linarith [normalizedHermiteOrbital_strong frequency hω n x]
    rw [he]
    exact ((hw.const_mul (frequency ^ 2 / 2)).sub
      (hm.const_mul (((n : ℝ) + 1 / 2) * frequency))).const_mul 2
  · convert hf.2.2.const_mul c using 1
    funext x
    rw [hn]
    ring

variable {N M : ℕ}

local notation "X" => Configuration N M
local notation "I" => (Fin (N + M) × Fin 2)
local notation "e" => EuclideanSpace.basisFun I ℝ

/-- The longitudinal and transverse frequencies in coordinate order. -/
def hermiteAxisFrequency (frequencyX frequencyY : ℝ) (axis : Fin 2) : ℝ :=
  if axis = 0 then frequencyX else frequencyY

/-- The normalized unsymmetrized tensor in the exact printed trap axes. -/
def hermiteOccupationTensor (frequencyX frequencyY : ℝ)
    (a : Fin (N + M) → C187.Occupation.Orbital) : X → ℝ :=
  occupationTensor (fun axis n ↦ normalizedHermiteOrbital
    (hermiteAxisFrequency frequencyX frequencyY axis) n) a

/-- The exact smoothness, derivative and trap-energy data for the raw tensor.
The pointwise eigenvalue is the sum of the physical one-body energies. -/
theorem hermiteOccupationTensor_oscillator_data {frequencyX frequencyY : ℝ}
    (hx : 0 < frequencyX) (hy : 0 < frequencyY)
    (a : Fin (N + M) → C187.Occupation.Orbital) :
    let F := hermiteOccupationTensor frequencyX frequencyY a
    ContDiff ℝ ∞ F ∧ MemLp F 2 volume ∧
      (∀ i : I, MemLp (fun x ↦ fderiv ℝ F x (e i)) 2 volume) ∧
      (∀ i : I, MemLp (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ F y (e i)) x (e i)) 2 volume) ∧
      WeightFinite (oscillatorWeight frequencyX frequencyY) F ∧
      ∀ x : X,
        -(1 / 2 : ℝ) * (∑ i : I, fderiv ℝ (fun y ↦ fderiv ℝ F y (e i)) x (e i)) +
          oscillatorWeight frequencyX frequencyY x * F x =
            (∑ p, C187.Occupation.orbitalEnergy frequencyX frequencyY (a p)) * F x := by
  let frequency := hermiteAxisFrequency frequencyX frequencyY
  let n (i : I) := occupationLevels a i
  let f (i : I) := normalizedHermiteOrbital (frequency i.2) (n i)
  let F := coordinateProduct f
  have hfrequency (axis : Fin 2) : 0 < frequency axis := by
    unfold frequency hermiteAxisFrequency
    split <;> assumption
  have hc (i : I) : ContDiff ℝ ∞ (f i) := normalizedHermiteOrbital_contDiff _ _
  have hc' (i : I) : ContDiff ℝ ∞ (deriv (f i)) := (contDiff_infty_iff_deriv.mp (hc i)).2
  have hc'' (i : I) : ContDiff ℝ ∞ (deriv (deriv (f i))) :=
    (contDiff_infty_iff_deriv.mp (hc' i)).2
  have hm (i : I) := normalizedHermiteOrbital_mass_deriv_moment
    (frequency i.2) (hfrequency i.2) (n i)
  have hfirst (i : I) :
      (fun x ↦ fderiv ℝ F x (e i)) = coordinateProduct (Function.update f i (deriv (f i))) :=
    funext (fderiv_coordinateProduct (fun j ↦ (hc j).differentiable (by simp)) i)
  have hsecond (i : I) :
      (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ F y (e i)) x (e i)) =
        coordinateProduct (Function.update f i (deriv (deriv (f i)))) :=
    funext (fderiv_fderiv_coordinateProduct hc i)
  have hmul (i : I) : MemLp (fun x ↦ x i * F x) 2 volume :=
    memLp_coordinate_mul_coordinateProduct (fun j ↦ (hc j).continuous) (fun j ↦ (hm j).1)
      i (hm i).2.2.2
  have hweight (x : X) : oscillatorWeight frequencyX frequencyY x =
      ∑ i : I, (frequency i.2) ^ 2 * (x i) ^ 2 / 2 := by
    rw [Fintype.sum_prod_type]
    unfold oscillatorWeight
    apply Finset.sum_congr rfl
    intro j _
    rw [Fin.sum_univ_two]
    simp [frequency, hermiteAxisFrequency]
    ring
  have henergy :
      (∑ i : I, ((n i : ℝ) + 1 / 2) * frequency i.2) =
        ∑ p, C187.Occupation.orbitalEnergy frequencyX frequencyY (a p) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    rw [Fin.sum_univ_two]
    have hz : n (j, 0) = (a j).1 := rfl
    have ho : n (j, 1) = (a j).2 := rfl
    simp [frequency, hermiteAxisFrequency, hz, ho, C187.Occupation.orbitalEnergy]
  change ContDiff ℝ ∞ F ∧ MemLp F 2 volume ∧
      (∀ i : I, MemLp (fun x ↦ fderiv ℝ F x (e i)) 2 volume) ∧
      (∀ i : I, MemLp (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ F y (e i)) x (e i)) 2 volume) ∧
      WeightFinite (oscillatorWeight frequencyX frequencyY) F ∧
      ∀ x : X,
        -(1 / 2 : ℝ) * (∑ i : I, fderiv ℝ (fun y ↦ fderiv ℝ F y (e i)) x (e i)) +
          oscillatorWeight frequencyX frequencyY x * F x =
            (∑ p, C187.Occupation.orbitalEnergy frequencyX frequencyY (a p)) * F x
  refine ⟨contDiff_coordinateProduct hc,
    memLp_coordinateProduct (fun j ↦ (hc j).continuous) (fun j ↦ (hm j).1), ?_, ?_, ?_, ?_⟩
  · intro i
    rw [hfirst]
    exact memLp_coordinateProduct_update (fun j ↦ (hc j).continuous) (fun j ↦ (hm j).1)
      i (hc' i).continuous (hm i).2.1
  · intro i
    rw [hsecond]
    exact memLp_coordinateProduct_update (fun j ↦ (hc j).continuous) (fun j ↦ (hm j).1)
      i (hc'' i).continuous (hm i).2.2.1
  · unfold WeightFinite
    have hsum (i : I) : Integrable (fun x ↦ ((frequency i.2) ^ 2 / 2) * (x i * F x) ^ 2) :=
      (hmul i).integrable_sq.const_mul _
    refine (integrable_finsetSum Finset.univ fun i _ ↦ hsum i).congr (ae_of_all _ ?_)
    intro x
    change (∑ i : I, (frequency i.2) ^ 2 / 2 * (x i * F x) ^ 2) =
      |oscillatorWeight frequencyX frequencyY x| * F x ^ 2
    rw [abs_of_nonneg (oscillatorWeight_nonneg _ _ x), hweight, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · intro x
    have hfE (i : I) :
        -(1 / 2 : ℝ) * coordinateProduct (Function.update f i (deriv (deriv (f i)))) x +
          (frequency i.2) ^ 2 * (x i) ^ 2 / 2 * F x =
            (((n i : ℝ) + 1 / 2) * frequency i.2) * F x := by
      have h := normalizedHermiteOrbital_strong (frequency i.2) (hfrequency i.2) (n i) (x i)
      change -(1 / 2 : ℝ) * deriv (deriv (f i)) (x i) +
          (frequency i.2) ^ 2 * (x i) ^ 2 / 2 * f i (x i) =
            (((n i : ℝ) + 1 / 2) * frequency i.2) * f i (x i) at h
      have hsplit : F x = (∏ j ∈ Finset.univ.erase i, f j (x j)) * f i (x i) := by
        exact (Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)).symm
      rw [coordinateProduct_update, hsplit]
      linear_combination (∏ j ∈ Finset.univ.erase i, f j (x j)) * h
    rw [hweight, ← henergy, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul,
        ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [show fderiv ℝ (fun y ↦ fderiv ℝ F y (e i)) x (e i) =
        coordinateProduct (Function.update f i (deriv (deriv (f i)))) x from congrFun (hsecond i) x]
    exact hfE i


end C187.PassB
