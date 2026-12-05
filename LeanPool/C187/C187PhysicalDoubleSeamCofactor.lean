/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187DoubleSeamPairRow
public import LeanPool.C187.C187FiniteCofactorDensity
public import LeanPool.C187.C187Eq11SeamReadback

/-! # Physical double seam cofactor -/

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

theorem finiteSeamPrefactor_ne_zero {k : ℕ} {ωy : ℝ} (hy : 0 < ωy)
    {a : Fin (k + 1) → KatoPlane} {q : Fin (k + 1)}
    (hΔ : longitudinalSpectatorVandermonde a q ≠ 0) : finiteSeamPrefactor ωy a q ≠ 0 := by
  unfold finiteSeamPrefactor
  apply mul_ne_zero (mul_ne_zero (by positivity) hΔ)
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rw [normalizedHermiteOrbital_ground_eq_transverse ωy hy]
  unfold transverseOscillatorOrbital
  exact mul_ne_zero (Real.rpow_pos_of_pos (div_pos hy Real.pi_pos) _).ne' (Real.exp_ne_zero _)

/-- The interaction contraction of the two finite cofactor densities. -/
def finiteCofactorContraction (ωx ωy : ℝ) (w : KatoPlane → ℝ)
    (a : Fin N → KatoPlane) (b : Fin M → KatoPlane)
    (p q : Fin N) (u v : Fin M) (t : ℝ) : ℝ :=
  ∫ r : KatoPlane × KatoPlane, w (r.1 - r.2) *
    (finiteCofactorDensity ωx ωy t a p q r.1 * finiteCofactorDensity ωx ωy t b u v r.2)

/-- The exact positive-time row in Eq. (11) is the finite-cofactor contraction
at a physical double seam. All within-population interactions were included. -/
theorem physicalMehler_doubleSeam_eq_finiteCofactors {ωx ωy t : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (ht : 0 < t) {w : KatoPlane → ℝ}
    (hw : Measurable w) (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (x : X) {p q : Fin N} {u v : Fin M} (hpq : p ≠ q) (huv : u ≠ v) :
    let a := (configurationPopulationEquiv N M x).1
    let b := (configurationPopulationEquiv N M x).2
    (a p).1 = (a q).1 → (b u).1 = (b v).1 →
    longitudinalSpectatorVandermonde a q ≠ 0 → longitudinalSpectatorVandermonde b v ≠ 0 →
    let E := sectorFillingEnergy ωx ωy (groundFilling N) (groundFilling M)
    let A := finiteSeamPrefactor ωy a q * finiteSeamPrefactor ωy b v
    let G (r : KatoPlane × KatoPlane) := w (r.1 - r.2) *
      (finiteCofactorDensity ωx ωy t a p q r.1 * finiteCofactorDensity ωx ωy t b u v r.2)
    Integrable G ∧ Real.exp (t * E) *
      (∫ y : X, configurationHarmonicMehler ωx ωy t x y *
        (configurationPairWeight w y * zeroCouplingWavefunction ωx ωy y)) =
      A * finiteCofactorContraction ωx ωy w a b p q u v t := by
  intro a b hN hM hΔN hΔM E A G
  have hrow := physicalMehler_allPair_doubleSeam hx hy ht hw hKato x hpq huv hN hM
  let H (r : KatoPlane × KatoPlane) := w (r.1 - r.2) *
    ((∑ i, populationMehlerMarginal ωx ωy t a i r.1) *
     (∑ j, populationMehlerMarginal ωx ωy t b j r.2))
  have hpoint (r : KatoPlane × KatoPlane) : Real.exp (t * E) * H r = A * G r := by
    have hleft := reweighted_marginal_on_tie_eq_finiteCofactorDensity hx hy ht a hpq hN hΔN r.1
    have hright := reweighted_marginal_on_tie_eq_finiteCofactorDensity hx hy ht b huv hM hΔM r.2
    have hE : t * E = t * fillingEnergy ωx ωy (groundFilling N) +
        t * fillingEnergy ωx ωy (groundFilling M) := by unfold E sectorFillingEnergy; ring
    rw [hE, Real.exp_add]
    unfold H A G
    rw [show Real.exp (t * fillingEnergy ωx ωy (groundFilling N)) *
        Real.exp (t * fillingEnergy ωx ωy (groundFilling M)) *
          (w (r.1 - r.2) * ((∑ i, populationMehlerMarginal ωx ωy t a i r.1) *
            (∑ j, populationMehlerMarginal ωx ωy t b j r.2))) =
        w (r.1 - r.2) * ((Real.exp (t * fillingEnergy ωx ωy (groundFilling N)) *
            (∑ i, populationMehlerMarginal ωx ωy t a i r.1)) *
          (Real.exp (t * fillingEnergy ωx ωy (groundFilling M)) *
            (∑ j, populationMehlerMarginal ωx ωy t b j r.2))) by ring,
      hleft, hright]
    ring
  have hA : A ≠ 0 := mul_ne_zero (finiteSeamPrefactor_ne_zero hy hΔN)
    (finiteSeamPrefactor_ne_zero hy hΔM)
  have hscale : Integrable (fun r => A * G r) :=
    (hrow.1.const_mul (Real.exp (t * E))).congr (ae_of_all _ hpoint)
  refine ⟨(hscale.const_mul A⁻¹).congr (ae_of_all _ fun r => by
    change A⁻¹ * (A * G r) = G r
    rw [← mul_assoc, inv_mul_cancel₀ hA, one_mul]), ?_⟩
  rw [hrow.2]
  change Real.exp (t * E) * (∫ r, H r) = A * ∫ r, G r
  rw [← integral_const_mul, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ hpoint)

/-- The normalized physical derivative satisfies the exact improper integral in
the manuscript's finite double-seam equation. -/
theorem physicalDerivative_doubleSeam_eq_finiteCofactors {ωx ωy : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) {w : KatoPlane → ℝ}
    (hw : Measurable w) (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (x : X) {p q : Fin N} {u v : Fin M} (hpq : p ≠ q) (huv : u ≠ v) (c d : ℝ) :
    let a := (configurationPopulationEquiv N M x).1
    let b := (configurationPopulationEquiv N M x).2
    (a p).1 = (a q).1 → (b u).1 = (b v).1 →
    longitudinalSpectatorVandermonde a q ≠ 0 → longitudinalSpectatorVandermonde b v ≠ 0 →
    let E := sectorFillingEnergy ωx ωy (groundFilling N) (groundFilling M)
    let P t := @groundSubtractedMehlerRow N M ωx ωy w E c (zeroCouplingWavefunction ωx ωy) t x
    IntegrableOn P (Ioi (0 : ℝ)) → d = -(∫ t in Ioi (0 : ℝ), P t) →
    let B := finiteCofactorContraction ωx ωy w a b p q u v
    IntegrableOn B (Ioi (0 : ℝ)) ∧
      d / (finiteSeamPrefactor ωy a q * finiteSeamPrefactor ωy b v) =
        -(∫ t in Ioi (0 : ℝ), B t) := by
  intro a b hN hM hΔN hΔM E P hInt hEq B
  let A := finiteSeamPrefactor ωy a q * finiteSeamPrefactor ωy b v
  have hA : A ≠ 0 := mul_ne_zero (finiteSeamPrefactor_ne_zero hy hΔN)
    (finiteSeamPrefactor_ne_zero hy hΔM)
  have hWall : ¬ OffLongitudinalWalls x := by
    intro h
    apply hpq
    apply h.1
    simpa only [a, configurationPopulationEquiv_apply, labeledPositions,
      longitudinalFirst, trapAxis] using hN
  have h := eq11_on_longitudinal_wall hx hy w E c x hWall d ⟨hInt, hEq⟩
  let H t := Real.exp (t * E) * (∫ y : X, configurationHarmonicMehler ωx ωy t x y *
    (configurationPairWeight w y * zeroCouplingWavefunction ωx ωy y))
  have hAE : H =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t => A * B t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (physicalMehler_doubleSeam_eq_finiteCofactors hx hy ht hw hKato x hpq huv hN hM hΔN hΔM).2
  have hAB : IntegrableOn (fun t => A * B t) (Ioi (0 : ℝ)) := h.1.congr hAE
  refine ⟨(hAB.const_mul A⁻¹).congr (ae_of_all _ fun t => by
    change A⁻¹ * (A * B t) = B t
    rw [← mul_assoc, inv_mul_cancel₀ hA, one_mul]), ?_⟩
  have hd : d = -(∫ t in Ioi (0 : ℝ), H t) := h.2
  rw [hd, integral_congr_ae hAE, integral_const_mul]
  change -(A * (∫ t in Ioi (0 : ℝ), B t)) / A = _
  field_simp [hA]

end

end C187.PassB
