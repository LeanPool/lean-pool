/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PhysicalHeatAERepresentative
public import LeanPool.C187.C187BrownianL2SpatialContinuity

/-! The literal Eq. (9) defines the continuous heat representative. -/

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

private theorem memLp_of_labeled_terminal (u : State) {F : Z → ℝ}
    (hu : (u : X → ℝ) =ᵐ[volume] fun x => F (labeledPositions x)) : MemLp F 2 volume := by
  let E := particleAxisReindex (N + M)
  let e : X ≃ᵐ Z := E.toHomeomorph.toMeasurableEquiv.trans (katoEuclideanEquiv (N + M)).symm
  have he : MeasurePreserving e :=
    (volume_preserving_katoEuclideanEquiv (N + M)).symm.comp E.measurePreserving
  have hc (x : X) : e x = labeledPositions x := inverseKatoEuclidean_particleAxisReindex x
  have hZ := he.symm.quasiMeasurePreserving.ae_eq_comp hu
  have hMem : MemLp (fun a : Z => u (e.symm a)) 2 volume :=
    (Lp.memLp u).comp_measurePreserving he.symm
  refine (memLp_congr_ae ?_).mp hMem
  filter_upwards [hZ] with a ha
  change u (e.symm a) = F (labeledPositions (e.symm a)) at ha
  rwa [← hc, e.apply_symm_apply] at ha

theorem continuous_physical_uncut_path {w : KatoPlane → ℝ}
    (hw : AEMeasurable w volume) (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (ωx ωy g t : ℝ) (ht : 0 < t) (u : State) {F : Z → ℝ}
    (hF : (u : X → ℝ) =ᵐ[volume] fun x => F (labeledPositions x)) :
    Continuous (fun x : X => continuousConfigBrownianFeynmanKacValue (labeledPositions x) t
      (fun a => boundedCutoffPathTrap (N + M) ωx ωy a + g * pairPotential w a) F) := by
  let v := hw.mk w
  have hwv : w =ᵐ[volume] v := hw.ae_eq_mk
  have hKatoV : Tendsto (planarKato v) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    hKato.congr (fun r => planarKato_congr hwv r)
  let U := boundedCutoffPathTrap (N + M) ωx ωy
  have hMem := @memLp_of_labeled_terminal N M u F hF
  have hV := continuous_uncut_feynmanKac_of_memLp (L := N + M) hw.measurable_mk hKatoV
    (continuous_boundedCutoffPathTrap (N + M) ωx ωy)
    (boundedCutoffPathTrap_nonneg (N + M) ωx ωy) g t ht hMem
  have hPot := (@labeledPairPotential_congr_ae N M w v hwv).mono fun x h =>
      congrArg (fun q : ℝ => U x + g * q) h
  exact (hV.comp (continuous_labeledPositions (N := N) (M := M))).congr fun x =>
    (continuousConfigBrownianFeynmanKacValue_congr_ae_potential (labeledPositions x) t hPot F).symm

attribute [local irreducible] continuousConfigBrownianFeynmanKacValue
    physicalCompactHeat oscillatorHilbertState in
/-- For every physical L² terminal and positive time, the literal path
expectation is the continuous representative of the uncut trapped heat. -/
theorem exists_physical_uncut_heat_sector_continuous {w : KatoPlane → ℝ}
    (hw : AEMeasurable w volume) (heven : ∀ᵐ z ∂volume, w (-z) = w z)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hx : 0 < ωx) (hy : 0 < ωy) (g : ℝ) :
    ∃ s > (0 : ℝ), ∃ (A : G →L[ℝ] G →L[ℝ] ℝ) (T : State →L[ℝ] G) (R : Op)
      (hPos : R.IsPositive) (hCompact : IsCompactOperator R),
      R = (J).comp T ∧ @trappedGraphPair N M ωx ωy g w s A ∧ (∀ f y, A (T f) y = ⟪f, J y⟫_ℝ) ∧
      ∀ (u : State), (∀ p : SpeciesPermutations N M,
        (fun x => u (relabel p x)) =ᵐ[volume] fun x => permutationSign p * u x) →
      ∀ F : Z → ℝ, ((u : X → ℝ) =ᵐ[volume] fun x => F (labeledPositions x)) →
      ∀ t : ℝ≥0, 0 < (t : ℝ) →
        let P := fun x : X => continuousConfigBrownianFeynmanKacValue (labeledPositions x) t
          (fun a => boundedCutoffPathTrap (N + M) ωx ωy a + g * pairPotential w a) F
        Continuous P ∧ P =ᵐ[volume] (@physicalCompactHeat N M R hPos hCompact s t u : X → ℝ) := by
  have hResult := @exists_physical_uncut_heat_sector_ae_of_aemeasurable N M ωx ωy w hw heven
      hKato hx hy g
  rcases hResult with ⟨s, hs, A, T, R, hPos, hCompact, hR, hA, hT, hEq⟩
  refine ⟨s, hs, A, T, R, hPos, hCompact, hR, hA, hT, ?_⟩
  exact fun u hSec F hF t ht =>
    ⟨continuous_physical_uncut_path hw hKato ωx ωy g t ht u hF, hEq u hSec F hF t ht⟩

end C187.PassB
