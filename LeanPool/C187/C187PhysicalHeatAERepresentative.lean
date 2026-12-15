/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import LeanPool.C187.C187UncutHeatL2
public import LeanPool.C187.C187BrownianPotentialAE
public import LeanPool.C187.C187PhysicalSymmetry
public import LeanPool.C187.C187KatoRepresentatives

/-! Eq. (9) is invariant under the measurable representative of the interaction. -/

@[expose] public section

open Filter MeasureTheory
open scoped InnerProductSpace NNReal Topology

namespace C187.PassB

variable {N M : ℕ} {ωx ωy : ℝ}
local notation "X" => Configuration N M
local notation "Z" => KatoConfiguration (N + M)
local notation "G" => oscillatorHilbertGraph N M ωx ωy
local notation "J" => oscillatorHilbertState N M ωx ωy
local notation "State" => ConfigurationL2 N M
local notation "Op" => State →L[ℝ] State

theorem labeledPairPotential_congr_ae {w v : KatoPlane → ℝ} (hwv : w =ᵐ[volume] v) :
    (pairPotential w : Z → ℝ) =ᵐ[volume] pairPotential v := by
  let E := particleAxisReindex (N + M)
  let e : X ≃ᵐ Z := E.toHomeomorph.toMeasurableEquiv.trans (katoEuclideanEquiv (N + M)).symm
  have he : MeasurePreserving e :=
    (volume_preserving_katoEuclideanEquiv (N + M)).symm.comp E.measurePreserving
  have hc (x : X) : e x = labeledPositions x := inverseKatoEuclidean_particleAxisReindex x
  have hX := @configurationPairWeight_congr_ae N M w v hwv
  have hZ := he.symm.quasiMeasurePreserving.ae_eq_comp hX
  filter_upwards [hZ] with a ha
  change pairPotential w (labeledPositions (e.symm a)) =
    pairPotential v (labeledPositions (e.symm a)) at ha
  rwa [← hc, e.apply_symm_apply] at ha

theorem even_ae_of_pairRepresentative {w v : KatoPlane → ℝ} (hwv : w =ᵐ[volume] v)
    (hEven : ∀ᵐ x ∂volume, w (-x) = w x) : ∀ᵐ x ∂volume, v (-x) = v x := by
  have hNeg := (Measure.measurePreserving_neg (volume : Measure
      KatoPlane)).quasiMeasurePreserving.ae_eq_comp hwv
  filter_upwards [hwv, hEven, hNeg] with x hx he hn
  exact hn.symm.trans (he.trans hx)

attribute [local irreducible] continuousConfigBrownianFeynmanKacValue
    physicalCompactHeat oscillatorHilbertState in
/-- The literal original potential can be Lebesgue measurable. The same exact
trapped graph and positive-time path formula are recovered through its Borel representative. -/
theorem exists_physical_uncut_heat_sector_ae_of_aemeasurable {w : KatoPlane → ℝ}
    (hw : AEMeasurable w volume) (heven : ∀ᵐ z ∂volume, w (-z) = w z)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hx : 0 < ωx) (hy : 0 < ωy) (g : ℝ) :
    ∃ s > (0 : ℝ), ∃ (A : G →L[ℝ] G →L[ℝ] ℝ) (T : State →L[ℝ] G) (R : Op)
      (hPos : R.IsPositive) (hCompact : IsCompactOperator R),
      R = (J).comp T ∧ @trappedGraphPair N M ωx ωy g w s A ∧
      (∀ f y, A (T f) y = ⟪f, J y⟫_ℝ) ∧
      ∀ (u : State), (∀ p : SpeciesPermutations N M,
        (fun x => u (relabel p x)) =ᵐ[volume] fun x => permutationSign p * u x) →
      ∀ F : Z → ℝ, ((u : X → ℝ) =ᵐ[volume] fun x => F (labeledPositions x)) →
      ∀ t : ℝ≥0, 0 < (t : ℝ) →
        (fun x : X => continuousConfigBrownianFeynmanKacValue (labeledPositions x) t
          (fun a => boundedCutoffPathTrap (N + M) ωx ωy a + g * pairPotential w a) F)
          =ᵐ[volume]
        (@physicalCompactHeat N M R hPos hCompact s t u : X → ℝ) := by
  let v := hw.mk w
  have hwv : w =ᵐ[volume] v := hw.ae_eq_mk
  have hvEven := even_ae_of_pairRepresentative hwv heven
  have hKatoV : Tendsto (planarKato v) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    hKato.congr (fun t => planarKato_congr hwv t)
  have hExists := @exists_physical_uncut_heat_sector_ae N M ωx ωy v hw.measurable_mk hvEven
      hKatoV hx hy g
  rcases hExists with ⟨s, hs, A, T, R, hPos, hCompact, hR, hA, hT, hPath⟩
  refine ⟨s, hs, A, T, R, hPos, hCompact, hR, ?_, hT, ?_⟩
  · intro x y
    exact (hA x y).trans (congrArg (· + s * ⟪J x, J y⟫_ℝ)
      (physicalForm_congr_ae hwv ωx ωy g (J x) (J y)).symm)
  · intro u hSec F hu t ht
    let U := boundedCutoffPathTrap (N + M) ωx ωy
    have hPot := (@labeledPairPotential_congr_ae N M w v hwv).mono fun x h =>
      congrArg (fun q : ℝ => U x + g * q) h
    have hPt :
        (fun x : X => continuousConfigBrownianFeynmanKacValue (labeledPositions x) t
          (fun a => U a + g * pairPotential w a) F) =ᵐ[volume]
        (fun x : X => continuousConfigBrownianFeynmanKacValue (labeledPositions x) t
          (fun a => U a + g * pairPotential v a) F) :=
      ae_of_all _ fun x =>
        continuousConfigBrownianFeynmanKacValue_congr_ae_potential (labeledPositions x) t hPot F
    exact hPt.trans (hPath u hSec F hu t ht)

end C187.PassB
