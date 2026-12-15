/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113JWBoundaryAttainment
public import LeanPool.FiniteStrictKMSLocality.C113JWLinear
public import LeanPool.FiniteStrictKMSLocality.C113PauliBasis

/-! Physical thermal eigenoperators and the full spin algebra. -/

@[expose] public section

open Matrix NormedSpace
open scoped Matrix Matrix.Norms.Operator

namespace C113.JW

noncomputable section

private def physicalMajoranaCombinationMap (n : ℕ) :
    (Fin (2 * n + 1 + 1) → ℂ) →ₗ[ℂ] SpinMatrix (n + 1) where
  toFun := majoranaCombination (physicalMajorana n)
  map_add' x y := by
    simp [majoranaCombination, add_smul, Finset.sum_add_distrib]
  map_smul' a x := by
    simp [majoranaCombination, Finset.smul_sum, smul_smul]

/-- The frequencies of conjugation by the Gibbs square root. -/
def physicalThermalFrequency {n : ℕ} (h : Fin (n + 1) → ℝ) (J : Fin n → ℝ) (β : ℝ)
    (i : Fin (2 * n + 1 + 1)) : ℂ :=
  Real.exp ((jacobi_isHermitian (physicalGamma h J) β).eigenvalues i)

/-- Physical matrix eigenoperators, in the same modal coordinates used for interpolation. -/
def physicalThermalEigenoperator {n : ℕ} (h : Fin (n + 1) → ℝ) (J : Fin n → ℝ) (β : ℝ)
    (i : Fin (2 * n + 1 + 1)) : SpinMatrix (n + 1) :=
  majoranaCombination (physicalMajorana n)
    ((physicalJacobiModes (physicalGamma h J) β).symm (Pi.single i 1))

theorem physicalThermalFrequency_injective {n : ℕ} (h : Fin (n + 1) → ℝ) (J : Fin n → ℝ)
    (β : ℝ) (hh : ∀ i, 0 < h i) (hJ : ∀ i, 0 < J i) (hβ : 0 < β) :
    Function.Injective (physicalThermalFrequency h J β) := by
  apply Complex.ofReal_injective.comp (Real.exp_injective.comp ?_)
  exact C113Jacobi.eigenvalues_injective
    (jacobi_isHermitian (physicalGamma h J) β)
    (fun _ _ _ hne => jacobi_entry_zero _ _ hne)
    (fun _ _ hne => (jacobi_entry_pos _ _ (physicalGamma_pos hh hJ) hβ (Or.inl hne)).ne')

theorem physicalThermalEigenoperator_gibbs {n : ℕ} (h : Fin (n + 1) → ℝ) (J : Fin n → ℝ)
    (β : ℝ) (i : Fin (2 * n + 1 + 1)) :
    let M := exp ((-β / 2 : ℝ) • physicalHamiltonian h J)
    M * physicalThermalEigenoperator h J β i * M⁻¹ =
      physicalThermalFrequency h J β i • physicalThermalEigenoperator h J β i := by
  let e := physicalJacobiModes (physicalGamma h J) β
  let v := e.symm (Pi.single i 1)
  have hv : exp (skewJacobi (physicalGamma h J) β) *ᵥ v = physicalThermalFrequency h J β i • v := by
    apply e.injective
    funext j
    have he := physicalJacobiModes_exp_mulVec (physicalGamma h J) β 1 v j
    simp only [one_smul, one_mul] at he
    change e (exp (skewJacobi (physicalGamma h J) β) *ᵥ v) j =
      (Real.exp ((jacobi_isHermitian (physicalGamma h J) β).eigenvalues j) : ℂ) * e v j at he
    change e (exp (skewJacobi (physicalGamma h J) β) *ᵥ v) j =
      e (physicalThermalFrequency h J β i • v) j
    rw [he, map_smul]
    simp only [v, LinearEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hj : j = i
    · subst j
      rfl
    · simp [hj]
  have he := physical_gibbs_linear h J β v
  rw [hv] at he
  change _ = physicalThermalFrequency h J β i • physicalMajoranaCombinationMap n v
  change _ = physicalMajoranaCombinationMap n (physicalThermalFrequency h J β i • v) at he
  rw [map_smul] at he
  exact he

/-- Expansion of any physical linear-Majorana jump in the actual Gibbs eigenoperators. -/
theorem physicalMajoranaCombination_modalExpansion {n : ℕ} (h : Fin (n + 1) → ℝ)
    (J : Fin n → ℝ) (β : ℝ) (v : Fin (2 * n + 1 + 1) → ℂ) :
    majoranaCombination (physicalMajorana n) v =
      ∑ i, physicalJacobiModes (physicalGamma h J) β v i •
        physicalThermalEigenoperator h J β i := by
  let e := physicalJacobiModes (physicalGamma h J) β
  have hs : (∑ i, e v i • e.symm (Pi.single i 1)) = v := by
    apply e.injective
    rw [map_sum]
    simp only [map_smul, LinearEquiv.apply_symm_apply, ← Pi.single_smul', smul_eq_mul, mul_one,
      Finset.univ_sum_single]
  calc
    majoranaCombination (physicalMajorana n) v = physicalMajoranaCombinationMap n v := rfl
    _ = physicalMajoranaCombinationMap n (∑ i, e v i • e.symm (Pi.single i 1)) := by rw [hs]
    _ = _ := by
      simp only [map_sum, map_smul]
      rfl

/-- The actual Gibbs eigenoperators generate the full spin matrix algebra. -/
theorem physicalThermalEigenoperators_generate {n : ℕ} (h : Fin (n + 1) → ℝ)
    (J : Fin n → ℝ) (β : ℝ) :
    Algebra.adjoin ℂ (Set.range (physicalThermalEigenoperator h J β)) = ⊤ := by
  classical
  let S := Algebra.adjoin ℂ (Set.range (physicalThermalEigenoperator h J β))
  have hi (i : Fin (2 * n + 1 + 1)) : physicalMajorana n i ∈ S := by
    have hsingle : majoranaCombination (physicalMajorana n) (Pi.single i (1 : ℂ)) =
        physicalMajorana n i := by
      simp [majoranaCombination, Pi.single_apply, eq_comm]
    rw [← hsingle, physicalMajoranaCombination_modalExpansion h J β]
    exact S.sum_mem (fun i _ => S.smul_mem (Algebra.subset_adjoin ⟨i, rfl⟩) _)
  have hj (r : Fin (2 * (n + 1))) : jwMajoranaMatrix (n + 1) r ∈ S := by
    let i := Fin.cast (by omega : 2 * (n + 1) = 2 * n + 1 + 1) r
    have he : physicalMajorana n i = jwMajoranaMatrix (n + 1) r := by
      simp [physicalMajorana, i]
    exact he ▸ hi i
  have hp (L : List (Fin (2 * (n + 1)))) : (L.map (jwMajoranaMatrix (n + 1))).prod ∈ S := by
    induction L with
    | nil => exact S.one_mem
    | cons r L ih => exact S.mul_mem (hj r) ih
  change S = ⊤
  apply top_unique
  intro X _
  rw [← (jwMonomialBasis (n + 1)).sum_repr X]
  apply S.sum_mem
  intro Q _
  rw [jwMonomialBasis_apply, jwMonomial]
  exact S.smul_mem (hp _) _

end

end C113.JW
