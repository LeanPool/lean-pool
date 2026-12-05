/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187HermiteTensorModes
public import LeanPool.C187.C187SignedOccupationWavefunction

/-!
# Scalar heat pairing on the native occupation tensors

The one-coordinate pairing is the input. The measure is the exact Euclidean
Lebesgue measure of the labeled configurations, and the population signs act
by the already defined finite signed permutation sum.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace C187

/-- The coordinate product of integrable functions is integrable in the Euclidean
Lebesgue measure used by the physical configuration space. -/
theorem integrable_coordinateProduct_of_integrable {ι : Type*} [Fintype ι]
    {f : ι → ℝ → ℝ} (hf : ∀ i, Integrable (f i) (volume : Measure ℝ)) :
    Integrable (coordinateProduct (ι := ι) f) (volume : Measure (EuclideanSpace ℝ ι)) := by
  let e : EuclideanSpace ℝ ι ≃ᵐ (ι → ℝ) := (MeasurableEquiv.toLp 2 (ι → ℝ)).symm
  have he : MeasurePreserving e (volume : Measure (EuclideanSpace ℝ ι))
      (volume : Measure (ι → ℝ)) := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι
  let F (x : ι → ℝ) := ∏ i, f i (x i)
  have hprod : Integrable F (Measure.pi (fun _ : ι => (volume : Measure ℝ))) :=
    Integrable.fintype_prod (f := f) (μ := fun _ : ι => (volume : Measure ℝ)) hf
  change Integrable (F ∘ e) (volume : Measure (EuclideanSpace ℝ ι))
  exact he.integrable_comp_of_integrable (g := F) hprod

end C187

namespace C187.PassB

variable {N M : ℕ}

local notation "X" => Configuration N M
local notation "I" => (Fin (N + M) × Fin 2)
local notation "P" => SpeciesPermutations N M

/-- The product of scalar kernels in the physical Euclidean coordinate order.
The scalar kernel's time parameter is fixed before forming this product. -/
def configurationAxisProductKernel (ωx ωy : ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (x y : X) : ℝ :=
  ∏ i : I, K (hermiteAxisFrequency ωx ωy i.2) (x i) (y i)

private theorem occupationAxisEnergy_sum (ωx ωy : ℝ)
    (a : Fin (N + M) → C187.Occupation.Orbital) :
    (∑ i : I, ((occupationLevels a i : ℝ) + 1 / 2) * hermiteAxisFrequency ωx ωy i.2) =
      labeledOccupationEnergy ωx ωy a := by
  rw [Fintype.sum_prod_type]
  unfold labeledOccupationEnergy
  apply Finset.sum_congr rfl
  intro j _
  rw [Fin.sum_univ_two]
  have hz : occupationLevels a (j, 0) = (a j).1 := rfl
  have ho : occupationLevels a (j, 1) = (a j).2 := rfl
  simp [hermiteAxisFrequency, hz, ho, C187.Occupation.orbitalEnergy]

/-- Scalar integrability and scalar eigenfunction pairing imply the actual
configuration-space pairing for the normalized labeled occupation tensor. -/
theorem configurationAxisProductKernel_hermiteOccupationTensor
    (ωx ωy T : ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (hScalar : ∀ (axis : Fin 2) (n : ℕ) (x : ℝ),
      let ω := hermiteAxisFrequency ωx ωy axis
      Integrable (fun y ↦ K ω x y * normalizedHermiteOrbital ω n y) volume ∧
        (∫ y, K ω x y * normalizedHermiteOrbital ω n y) =
          Real.exp (-T * (((n : ℝ) + 1 / 2) * ω)) * normalizedHermiteOrbital ω n x)
    (a : Fin (N + M) → C187.Occupation.Orbital) (x : X) :
    Integrable (fun y ↦ configurationAxisProductKernel ωx ωy K x y *
      hermiteOccupationTensor ωx ωy a y) volume ∧
      (∫ y, configurationAxisProductKernel ωx ωy K x y * hermiteOccupationTensor ωx ωy a y) =
        Real.exp (-T * labeledOccupationEnergy ωx ωy a) * hermiteOccupationTensor ωx ωy a x := by
  let ω (i : I) := hermiteAxisFrequency ωx ωy i.2
  let n (i : I) := occupationLevels a i
  let φ (i : I) := normalizedHermiteOrbital (ω i) (n i)
  let f (i : I) (y : ℝ) := K (ω i) (x i) y * φ i y
  have hf (i : I) : Integrable (f i) volume := (hScalar i.2 (n i) (x i)).1
  have hp : (fun y ↦ configurationAxisProductKernel ωx ωy K x y *
      hermiteOccupationTensor ωx ωy a y) = C187.coordinateProduct f := by
    funext y
    change (∏ i : I, K (ω i) (x i) (y i)) * (∏ i : I, φ i (y i)) =
      ∏ i : I, K (ω i) (x i) (y i) * φ i (y i)
    exact (Finset.prod_mul_distrib ..).symm
  rw [hp]
  refine ⟨C187.integrable_coordinateProduct_of_integrable hf, ?_⟩
  calc
    _ = ∏ i : I, ∫ y, f i y := C187.integral_coordinateProduct _
    _ = ∏ i : I, Real.exp (-T * (((n i : ℝ) + 1 / 2) * ω i)) * φ i (x i) :=
      Finset.prod_congr rfl fun i _ ↦ (hScalar i.2 (n i) (x i)).2
    _ = _ := by
      change (∏ i : I, Real.exp (-T * (((n i : ℝ) + 1 / 2) * ω i)) * φ i (x i)) =
        Real.exp (-T * labeledOccupationEnergy ωx ωy a) * (∏ i : I, φ i (x i))
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum,
        occupationAxisEnergy_sum ωx ωy a]

/-- The finite signed population sum has the same pairing and labeled energy
as each of its relabeled tensor terms. -/
theorem configurationAxisProductKernel_signedHermiteOccupation
    (ωx ωy T : ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (hScalar : ∀ (axis : Fin 2) (n : ℕ) (x : ℝ),
      let ω := hermiteAxisFrequency ωx ωy axis
      Integrable (fun y ↦ K ω x y * normalizedHermiteOrbital ω n y) volume ∧
        (∫ y, K ω x y * normalizedHermiteOrbital ω n y) =
          Real.exp (-T * (((n : ℝ) + 1 / 2) * ω)) * normalizedHermiteOrbital ω n x)
    (a : Fin (N + M) → C187.Occupation.Orbital) (x : X) :
    let φ := fun axis n ↦ normalizedHermiteOrbital (hermiteAxisFrequency ωx ωy axis) n
    Integrable (fun y ↦ configurationAxisProductKernel ωx ωy K x y *
      signedOccupationWavefunction φ a y) volume ∧
      (∫ y, configurationAxisProductKernel ωx ωy K x y * signedOccupationWavefunction φ a y) =
        Real.exp (-T * labeledOccupationEnergy ωx ωy a) * signedOccupationWavefunction φ a x := by
  intro φ
  let g (p : P) (y : X) :=
    configurationAxisProductKernel ωx ωy K x y *
      hermiteOccupationTensor ωx ωy (a ∘ particleRelabel p) y
  have hg (p : P) :=
    configurationAxisProductKernel_hermiteOccupationTensor ωx ωy T K hScalar
      (a ∘ particleRelabel p) x
  have heq : (fun y ↦ configurationAxisProductKernel ωx ωy K x y *
      signedOccupationWavefunction φ a y) =
      fun y ↦ ∑ p : P, permutationSign p * g p y := by
    funext y
    rw [signedOccupationWavefunction_eq_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    exact mul_left_comm _ _ _
  rw [heq]
  have hi (p : P) : Integrable (fun y ↦ permutationSign p * g p y) volume :=
    (hg p).1.const_mul _
  refine ⟨integrable_finsetSum Finset.univ fun p _ ↦ hi p, ?_⟩
  rw [integral_finsetSum Finset.univ (fun p _ ↦ hi p),
    signedOccupationWavefunction_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  change (∫ y, permutationSign p * g p y) =
    Real.exp (-T * labeledOccupationEnergy ωx ωy a) *
      (permutationSign p * hermiteOccupationTensor ωx ωy (a ∘ particleRelabel p) x)
  rw [integral_const_mul, (hg p).2, labeledOccupationEnergy_relabel]
  exact mul_left_comm _ _ _

end C187.PassB
