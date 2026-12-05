/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187ConfluentAlternant
public import LeanPool.C187.C187PhysicalDoubleSeamCofactor

/-! # Interpolated seam density -/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Nat Topology

namespace C187.PassB

noncomputable section

variable {n m : ℕ}

/-- The exact finite population kernel, as a linear function of the occupied cofactor vector. -/
def seamDensityFromCoefficients (ωx ωy t ξ ay by_ : ℝ)
    (c : Fin (n + 1) → ℝ) (r : KatoPlane) : ℝ :=
  (harmonicMehlerAxis ωx t ξ r.1 * normalizedHermiteOrbital ωy 0 r.2 /
    Real.sqrt ((n + 1).factorial : ℝ)) *
  (harmonicMehlerAxis ωy t by_ r.2 / normalizedHermiteOrbital ωy 0 by_ -
    harmonicMehlerAxis ωy t ay r.2 / normalizedHermiteOrbital ωy 0 ay) *
  ∑ j, c j * Real.exp (t * planarOccupiedEnergy ωx ωy j) * normalizedHermiteOrbital ωx j r.1

/-- The inverse longitudinal Gaussian factor outside the deleted row. -/
def spectatorGaussianInverse (ω : ℝ) (a : Fin (n + 1) → KatoPlane) (q : Fin (n + 1)) : ℝ :=
  Real.exp (ω * (∑ i : Fin n, (a (q.succAbove i)).1 ^ 2) / 2)

theorem interpolatedSeamDensity_eq_sum {p q : Fin (n + 1)}
    (ωx ωy t ξ : ℝ) (s : Fin n → ℝ) (y : Fin (n + 1) → ℝ) (α : Fin (n + 1) → ℝ)
    (hzero : ∃ i : Fin n, q.succAbove i = p ∧ s i = 0) (r : KatoPlane) :
    seamDensityFromCoefficients ωx ωy t ξ (y p) (y q)
      (interpolatedSeamCofactor ωx q ξ s y α) r =
      ∑ i, (seamInterpolationWeight α i *
        spectatorGaussianInverse ωx (affineSeamGeometry q ξ (α i) s y) q) *
          finiteCofactorDensity ωx ωy t (affineSeamGeometry q ξ (α i) s y) p q r := by
  let a (i : Fin (n + 1)) := affineSeamGeometry q ξ (α i) s y
  let c (i : Fin (n + 1)) := seamInterpolationWeight α i * spectatorGaussianInverse ωx (a i) q
  let P := (harmonicMehlerAxis ωx t ξ r.1 * normalizedHermiteOrbital ωy 0 r.2 /
    Real.sqrt ((n + 1).factorial : ℝ)) *
    (harmonicMehlerAxis ωy t (y q) r.2 / normalizedHermiteOrbital ωy 0 (y q) -
      harmonicMehlerAxis ωy t (y p) r.2 / normalizedHermiteOrbital ωy 0 (y p))
  have hD (i : Fin (n + 1)) :
      finiteCofactorDensity ωx ωy t (a i) p q r = P *
        ∑ j, finiteOccupiedCofactor ωx (a i) q j * Real.exp (t * planarOccupiedEnergy ωx ωy j) *
          normalizedHermiteOrbital ωx j r.1 := by
    have h := affineSeamGeometry_tie ξ (α i) s y hzero
    unfold finiteCofactorDensity P a
    rw [h.2.1, h.2.2.1, h.2.2.2]
  change P * (∑ j, interpolatedSeamCofactor ωx q ξ s y α j *
    Real.exp (t * planarOccupiedEnergy ωx ωy j) * normalizedHermiteOrbital ωx j r.1) =
    ∑ i, c i * finiteCofactorDensity ωx ωy t (a i) p q r
  simp only [hD, interpolatedSeamCofactor, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change P * (seamInterpolationWeight α i * scaledOccupiedCofactor ωx (a i) q j *
    Real.exp (t * planarOccupiedEnergy ωx ωy j) * normalizedHermiteOrbital ωx j r.1) =
    c i * (P * (finiteOccupiedCofactor ωx (a i) q j *
      Real.exp (t * planarOccupiedEnergy ωx ωy j) * normalizedHermiteOrbital ωx j r.1))
  unfold c scaledOccupiedCofactor spectatorGaussianInverse
  ring

/-- The contraction of the interpolated densities is an exact finite linear
combination of checked physical contractions, both spatially and in time. -/
theorem integrate_interpolatedSeamDensities {J K : Type*} [Fintype J] [Fintype K]
    (w : KatoPlane → ℝ) (C : J → ℝ) (D : K → ℝ)
    (F : J → ℝ → KatoPlane → ℝ) (G : K → ℝ → KatoPlane → ℝ)
    (hspace : ∀ i j t, 0 < t → Integrable (fun r : KatoPlane × KatoPlane =>
      w (r.1 - r.2) * (F i t r.1 * G j t r.2)))
    (htime : ∀ i j, IntegrableOn (fun t => ∫ r : KatoPlane × KatoPlane,
      w (r.1 - r.2) * (F i t r.1 * G j t r.2)) (Ioi (0 : ℝ))) :
    let H (t : ℝ) := ∫ r : KatoPlane × KatoPlane, w (r.1 - r.2) *
      ((∑ i, C i * F i t r.1) * (∑ j, D j * G j t r.2))
    IntegrableOn H (Ioi (0 : ℝ)) ∧
    (∫ t in Ioi (0 : ℝ), H t) =
      ∑ i, ∑ j, (C i * D j) * ∫ t in Ioi (0 : ℝ), ∫ r : KatoPlane × KatoPlane,
        w (r.1 - r.2) * (F i t r.1 * G j t r.2) := by
  classical
  intro H
  let T (i : J) (j : K) (t : ℝ) :=
    (C i * D j) * ∫ r : KatoPlane × KatoPlane, w (r.1 - r.2) * (F i t r.1 * G j t r.2)
  have hT (i : J) (j : K) : IntegrableOn (T i j) (Ioi (0 : ℝ)) := (htime i j).const_mul _
  have hTsum (i : J) : IntegrableOn (fun t => ∑ j, T i j t) (Ioi (0 : ℝ)) :=
    integrable_finsetSum _ fun j _ => hT i j
  have hEq : H =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t => ∑ i, ∑ j, T i j t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    unfold H
    have hpoint (r : KatoPlane × KatoPlane) :
        w (r.1 - r.2) * ((∑ i, C i * F i t r.1) * (∑ j, D j * G j t r.2)) =
          ∑ i, ∑ j, (C i * D j) * (w (r.1 - r.2) * (F i t r.1 * G j t r.2)) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    simp_rw [hpoint]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hspace i j t ht).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (hspace i j t ht).const_mul _]
    simp only [T, integral_const_mul]
  refine ⟨(integrable_finsetSum _ fun i _ => hTsum i).congr hEq.symm, ?_⟩
  rw [integral_congr_ae hEq, integral_finsetSum _ fun i _ => hTsum i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hT i j]
  simp only [T, integral_const_mul]

end

end C187.PassB
