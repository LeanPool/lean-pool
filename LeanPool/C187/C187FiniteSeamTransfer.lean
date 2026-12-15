/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187InterpolatedSeamDensity

/-! # Finite seam transfer -/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace C187.PassB

open C187.Occupation

noncomputable section

variable {n m : ℕ}
local notation "N" => (n + 1)
local notation "M" => (m + 1)
local notation "X" => Configuration N M

/-- The finite interpolation transfers a nonzero confluent contraction to an
actual finite configuration of any chosen adjacent-pair pattern. The time and
space integrability of every summand comes from the exact physical derivative. -/
theorem interpolatedSeams_integrable_and_nonzero_transfer {ωx ωy : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) {w : KatoPlane → ℝ}
    (hw : Measurable w) (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (c : ℝ) (drep : X → ℝ)
    (hEq11 : ∀ x : X,
      let E := sectorFillingEnergy ωx ωy (groundFilling N) (groundFilling M)
      let P t := @groundSubtractedMehlerRow N M ωx ωy w E c (zeroCouplingWavefunction ωx ωy) t x
      IntegrableOn P (Ioi (0 : ℝ)) ∧ drep x = -(∫ t in Ioi (0 : ℝ), P t))
    {p q : Fin N} (hpq : p ≠ q) {u v : Fin M} (huv : u ≠ v) (ξ ζ : ℝ)
    (s : Fin n → ℝ) (hs : Function.Injective s)
    (l : Fin m → ℝ) (hl : Function.Injective l)
    (hp : ∃ i : Fin n, q.succAbove i = p ∧ s i = 0)
    (hu : ∃ j : Fin m, v.succAbove j = u ∧ l j = 0)
    (y : Fin N → ℝ) (z : Fin M → ℝ)
    (α : Fin N → ℝ) (hα : ∀ i, α i ≠ 0) (β : Fin M → ℝ) (hβ : ∀ j, β j ≠ 0) :
    let C := interpolatedSeamCofactor ωx q ξ s y α
    let D := interpolatedSeamCofactor ωx v ζ l z β
    let F t := seamDensityFromCoefficients ωx ωy t ξ (y p) (y q) C
    let G t := seamDensityFromCoefficients ωx ωy t ζ (z u) (z v) D
    (∀ t, 0 < t → Integrable (fun r : KatoPlane × KatoPlane => w (r.1 - r.2) * (F t r.1 * G t
        r.2))) ∧
    ((∫ t in Ioi (0 : ℝ), ∫ r : KatoPlane × KatoPlane,
      w (r.1 - r.2) * (F t r.1 * G t r.2)) ≠ 0 →
    ∃ i j, drep ((configurationPopulationEquiv N M).symm
      (affineSeamGeometry q ξ (α i) s y, affineSeamGeometry v ζ (β j) l z)) ≠ 0) := by
  intro C D F G
  let A (i : Fin N) := affineSeamGeometry q ξ (α i) s y
  let B (j : Fin M) := affineSeamGeometry v ζ (β j) l z
  let a (i : Fin N) := seamInterpolationWeight α i * spectatorGaussianInverse ωx (A i) q
  let b (j : Fin M) := seamInterpolationWeight β j * spectatorGaussianInverse ωx (B j) v
  let x (i : Fin N) (j : Fin M) := (configurationPopulationEquiv N M).symm (A i, B j)
  have hcoord (i : Fin N) (j : Fin M) : configurationPopulationEquiv N M (x i j) = (A i, B j) :=
    (configurationPopulationEquiv N M).apply_symm_apply _
  have hFirst (i : Fin N) : (A i p).1 = (A i q).1 :=
    let h := affineSeamGeometry_tie ξ (α i) s y hp
    h.1.trans h.2.1.symm
  have hSecond (j : Fin M) : (B j u).1 = (B j v).1 :=
    let h := affineSeamGeometry_tie ζ (β j) l z hu
    h.1.trans h.2.1.symm
  have hΔA (i : Fin N) : longitudinalSpectatorVandermonde (A i) q ≠ 0 :=
    affineSeamGeometry_nonsingular ξ (hα i) hs y
  have hΔB (j : Fin M) : longitudinalSpectatorVandermonde (B j) v ≠ 0 :=
    affineSeamGeometry_nonsingular ζ (hβ j) hl z
  have hspace (i : Fin N) (j : Fin M) (t : ℝ) (ht : 0 < t) :
      Integrable (fun r : KatoPlane × KatoPlane => w (r.1 - r.2) *
        (finiteCofactorDensity ωx ωy t (A i) p q r.1 * finiteCofactorDensity ωx ωy t (B j) u v
            r.2)) := by
    have h := physicalMehler_doubleSeam_eq_finiteCofactors hx hy ht hw hKato (x i j) hpq huv
    simpa only [hcoord] using (show _ from (by
      rw [hcoord] at h
      exact (h (hFirst i) (hSecond j) (hΔA i) (hΔB j)).1))
  have htime (i : Fin N) (j : Fin M) :
      IntegrableOn (finiteCofactorContraction ωx ωy w (A i) (B j) p q u v) (Ioi (0 : ℝ)) ∧
        drep (x i j) / (finiteSeamPrefactor ωy (A i) q * finiteSeamPrefactor ωy (B j) v) =
          -(∫ t in Ioi (0 : ℝ), finiteCofactorContraction ωx ωy w (A i) (B j) p q u v t) := by
    have h := physicalDerivative_doubleSeam_eq_finiteCofactors hx hy hw hKato
      (x i j) hpq huv c (drep (x i j))
    rw [hcoord] at h
    exact h (hFirst i) (hSecond j) (hΔA i) (hΔB j) (hEq11 _).1 (hEq11 _).2
  have hF (t : ℝ) (r : KatoPlane) : F t r =
      ∑ i, a i * finiteCofactorDensity ωx ωy t (A i) p q r :=
    interpolatedSeamDensity_eq_sum ωx ωy t ξ s y α hp r
  have hG (t : ℝ) (r : KatoPlane) : G t r =
      ∑ j, b j * finiteCofactorDensity ωx ωy t (B j) u v r :=
    interpolatedSeamDensity_eq_sum ωx ωy t ζ l z β hu r
  refine ⟨?_, ?_⟩
  · intro t ht
    have hInt : Integrable (fun r : KatoPlane × KatoPlane => ∑ i, ∑ j, (a i * b j) *
        (w (r.1 - r.2) * (finiteCofactorDensity ωx ωy t (A i) p q r.1 *
          finiteCofactorDensity ωx ωy t (B j) u v r.2))) :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (hspace i j t ht).const_mul _
    apply hInt.congr
    refine ae_of_all _ fun r => ?_
    dsimp only
    simp only [hF, hG, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  intro hNon
  simp_rw [hF, hG] at hNon
  rw [(integrate_interpolatedSeamDensities w a b
    (fun i t => finiteCofactorDensity ωx ωy t (A i) p q)
    (fun j t => finiteCofactorDensity ωx ωy t (B j) u v)
    hspace (fun i j => (htime i j).1)).2] at hNon
  by_contra! hAll
  apply hNon
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have h := (htime i j).2
  change drep (x i j) / _ = _ at h
  change ∀ i j, drep (x i j) = 0 at hAll
  rw [hAll i j, zero_div] at h
  change (a i * b j) * (∫ t in Ioi (0 : ℝ),
    finiteCofactorContraction ωx ωy w (A i) (B j) p q u v t) = 0
  rw [neg_eq_zero.mp h.symm, mul_zero]

end

end C187.PassB
