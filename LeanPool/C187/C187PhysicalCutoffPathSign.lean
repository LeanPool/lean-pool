/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PhysicalCutoffWeakBridge
public import LeanPool.C187.C187CutoffPhysicalSymmetry
public import LeanPool.C187.C187BrownianPermutation

/-! The physical permutation sign of the bounded path evolutions. -/

@[expose] public section

open MeasureTheory

namespace C187.PassB

variable {N M : ℕ}
local notation "X" => Configuration N M
local notation "Z" => KatoConfiguration (N + M)

theorem labeledPositions_relabel (p : SpeciesPermutations N M) (x : X) :
    labeledPositions (relabel p x) = labeledPositions x ∘ (particleRelabel p).symm := rfl

/-- Planar path coordinates and physical wavefunction coordinates represent the same volume. -/
noncomputable def labeledPositionEquiv (N M : ℕ) : Configuration N M ≃ᵐ KatoConfiguration (N + M) :=
  (particleAxisReindex (N + M)).toMeasurableEquiv.trans (katoEuclideanEquiv (N + M)).symm

@[simp] theorem labeledPositionEquiv_apply (x : X) :
    labeledPositionEquiv N M x = labeledPositions x := inverseKatoEuclidean_particleAxisReindex x

theorem measurePreserving_labeledPositionEquiv :
    MeasurePreserving (labeledPositionEquiv N M) := by
  exact (volume_preserving_katoEuclideanEquiv (N + M)).symm.comp
    (particleAxisReindex (N + M)).measurePreserving

/-- The physical cutoff, represented on the literal Brownian configurations. -/
noncomputable def pathPhysicalCutoff (N M : ℕ) (ωx ωy g : ℝ) (w : KatoPlane → ℝ)
    (n : ℕ) : KatoConfiguration (N + M) → ℝ :=
  signedTrapPairCutoff (boundedCutoffPathTrap (N + M) ωx ωy) (pairPotential w) g n

theorem measurable_pathPhysicalCutoff {w : KatoPlane → ℝ} (hw : Measurable w)
    (ωx ωy g : ℝ) (n : ℕ) :
    Measurable (pathPhysicalCutoff N M ωx ωy g w n) :=
  measurable_signedTrapPairCutoff (continuous_boundedCutoffPathTrap _ _ _).measurable
    (measurable_pairPotential hw) _ _

theorem norm_pathPhysicalCutoff {w : KatoPlane → ℝ} (ωx ωy g : ℝ) (n : ℕ) (a : Z) :
    ‖pathPhysicalCutoff N M ωx ωy g w n a‖ ≤ (n : ℝ) + |g| * n :=
  norm_signedTrapPairCutoff_le_index g (boundedCutoffPathTrap_nonneg _ _ _) n a

theorem pathPhysicalCutoff_permute {w : KatoPlane → ℝ} (hw : Measurable w)
    (heven : ∀ᵐ z ∂volume, w (-z) = w z) (ωx ωy g : ℝ) (n : ℕ)
    (p : SpeciesPermutations N M) :
    (fun a : Z => pathPhysicalCutoff N M ωx ωy g w n (a ∘ (particleRelabel p).symm))
      =ᵐ[volume] pathPhysicalCutoff N M ωx ωy g w n := by
  let e := labeledPositionEquiv N M
  have hp := signedPhysicalCutoff_relabel hw heven p ωx ωy g n
  have hcomp := (measurePreserving_labeledPositionEquiv (N := N) (M := M)).symm
    |>.quasiMeasurePreserving.ae_eq_comp hp
  filter_upwards [hcomp] with a ha
  change signedTrapPairCutoff (oscillatorWeight ωx ωy) (configurationPairWeight w) g n
    (relabel p (e.symm a)) =
      signedTrapPairCutoff (oscillatorWeight ωx ωy) (configurationPairWeight w) g n
        (e.symm a) at ha
  rw [← signedTrapPairCutoff_labeledPositions, ← signedTrapPairCutoff_labeledPositions,
    labeledPositions_relabel, ← labeledPositionEquiv_apply, e.apply_symm_apply] at ha
  exact ha

/-- The bounded path evolution is separately antisymmetric on physical configurations. -/
theorem pathPhysicalCutoff_preserves_sign {w : KatoPlane → ℝ} (hw : Measurable w)
    (heven : ∀ᵐ z ∂volume, w (-z) = w z) (ωx ωy g : ℝ) (n : ℕ) (F : Z → ℝ)
    (hF : SeparatelyAntisymmetric (fun x : X => F (labeledPositions x))) (t : ℝ) :
    SeparatelyAntisymmetric (fun x : X =>
      continuousConfigBrownianFeynmanKacValue (labeledPositions x) t (pathPhysicalCutoff N M ωx
          ωy g w n) F) := by
  intro p x
  change continuousConfigBrownianFeynmanKacValue (labeledPositions (relabel p x)) t
      (pathPhysicalCutoff N M ωx ωy g w n) F =
    permutationSign p * continuousConfigBrownianFeynmanKacValue (labeledPositions x) t
      (pathPhysicalCutoff N M ωx ωy g w n) F
  rw [labeledPositions_relabel]
  have hF' (a : Z) : F (a ∘ (particleRelabel p).symm) = permutationSign p * F a := by
    let e := labeledPositionEquiv N M
    have h := hF p (e.symm a)
    change F (labeledPositions (relabel p (e.symm a))) =
      permutationSign p * F (labeledPositions (e.symm a)) at h
    rw [labeledPositions_relabel, ← labeledPositionEquiv_apply, e.apply_symm_apply] at h
    exact h
  exact continuousConfigBrownianFeynmanKacValue_permutation_sign
    (particleRelabel p).symm (labeledPositions x) t _ F (permutationSign p)
    (measurable_pathPhysicalCutoff hw _ _ _ _) (pathPhysicalCutoff_permute hw heven _ _ _ _ p) hF'

end C187.PassB
