/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PhysicalHeatContinuous
public import LeanPool.C187.C187WeakGroundHeatAction
public import LeanPool.C187.C187KatoGroundRayBranch

/-! The literal heat formula gives the oriented physical ground representative. -/

@[expose] public section

open Filter MeasureTheory
open scoped InnerProductSpace NNReal Topology

namespace C187.PassB

variable {N M : ℕ} {ωx ωy : ℝ}
local notation "X" => Configuration N M
local notation "Z" => KatoConfiguration (N + M)
local notation "State" => ConfigurationL2 N M
local notation "Labeled" => Lp ℝ 2 (volume : Measure Z)

/-- The measurable equivalence from the physical state coordinates to labeled positions. -/
noncomputable def physicalLabelEquiv (N M : ℕ) :
    Configuration N M ≃ᵐ KatoConfiguration (N + M) :=
  (particleAxisReindex (N + M)).toHomeomorph.toMeasurableEquiv.trans
    (katoEuclideanEquiv (N + M)).symm

theorem physicalLabelEquiv_volume (N M : ℕ) : MeasurePreserving (physicalLabelEquiv N M) :=
  (volume_preserving_katoEuclideanEquiv (N + M)).symm.comp
    (volume_preserving_particleAxisReindex (N + M))

/-- Reading a physical L² state on the labeling preserves its L² norm exactly. -/
noncomputable def physicalLabeledL2 (N M : ℕ) :
    ConfigurationL2 N M →ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure (KatoConfiguration (N + M))) :=
  Lp.compMeasurePreservingₗᵢ ℝ (physicalLabelEquiv N M).symm (physicalLabelEquiv_volume N M).symm

theorem ae_eq_physicalLabeledL2 (u : State) :
    (u : X → ℝ) =ᵐ[volume] fun a => physicalLabeledL2 N M u (labeledPositions a) := by
  let e := physicalLabelEquiv N M
  have he : MeasurePreserving e := physicalLabelEquiv_volume N M
  have hc (x : X) : e x = labeledPositions x := inverseKatoEuclidean_particleAxisReindex x
  have hRep := Lp.coeFn_compMeasurePreserving u he.symm
  have hLift := he.quasiMeasurePreserving.ae_eq_comp hRep
  filter_upwards [hLift] with a ha
  change physicalLabeledL2 N M u (e a) = u (e.symm (e a)) at ha
  rw [e.symm_apply_apply] at ha
  exact (congrArg (fun z : Z => physicalLabeledL2 N M u z) (hc a)).symm.trans ha |>.symm

theorem quadraticExpansion_physicalLabeledL2 {u : ℝ → State} {u₀ u₁ : State}
    (h : C187.HasQuadraticExpansion u u₀ u₁) :
    C187.HasQuadraticExpansion (fun g => physicalLabeledL2 N M (u g))
      (physicalLabeledL2 N M u₀) (physicalLabeledL2 N M u₁) := by
  let Q := physicalLabeledL2 N M
  unfold C187.HasQuadraticExpansion at h ⊢
  rcases h.exists_pos with ⟨C, _, hB⟩
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [hB.bound] with g hg
  change ‖Q (u g) - Q u₀ - g • Q u₁‖ ≤ _
  rw [← Q.map_smul, ← Q.map_sub, ← Q.map_sub, Q.norm_map]
  exact hg

attribute [local irreducible] continuousConfigBrownianFeynmanKacValue physicalCompactHeat in
/-- At positive time the native signed path formula, multiplied by the energy
factor, recovers the normalized weak ground vector almost everywhere. -/
theorem ae_eq_physical_weak_ground_path {w : KatoPlane → ℝ} (hw : Measurable w)
    (heven : ∀ᵐ z ∂volume, w (-z) = w z)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hRel : PhysicalRelativePairBound N M w) (hx : 0 < ωx) (hy : 0 < ωy)
    (g E : ℝ) (u : State) (hGround : IsGappedPhysicalGroundState ωx ωy g w E u)
    (t : ℝ≥0) (ht : 0 < (t : ℝ)) :
    (fun x : X => Real.exp ((t : ℝ) * E) *
      continuousConfigBrownianFeynmanKacValue (labeledPositions x) t
        (fun a => boundedCutoffPathTrap (N + M) ωx ωy a + g * pairPotential w a)
        (physicalLabeledL2 N M u)) =ᵐ[volume] (u : X → ℝ) := by
  have hH := @exists_physical_uncut_heat_sector_ae N M ωx ωy w hw heven hKato hx hy g
  rcases hH with ⟨s, _, A, T, R, hPos, hCompact, hR, hA, hT, hPath⟩
  have hSign : ∀ p : SpeciesPermutations N M,
      (fun x => u (relabel p x)) =ᵐ[volume] fun x => permutationSign p * u x :=
    hGround.1.2.2.2
  have hEq := hPath u hSign (physicalLabeledL2 N M u) (ae_eq_physicalLabeledL2 u) t ht
  have hEigen := physicalCompactHeat_apply_weakEigenvector (E := E) hRel
    hPos hCompact hR hA hT hGround.1 hGround.2.1 hGround.2.2.1
  have hScale := hEigen.2 t
  have hRep := Lp.coeFn_smul (Real.exp (-(t : ℝ) * E)) u
  filter_upwards [hEq, hRep] with a ha hr
  change _ * continuousConfigBrownianFeynmanKacValue (labeledPositions a) t
    (fun z => boundedCutoffPathTrap (N + M) ωx ωy z + g * pairPotential w z)
    (physicalLabeledL2 N M u) = u a
  rw [ha, hScale, hr, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Real.exp_add]
  rw [neg_mul, add_neg_cancel, Real.exp_zero, one_mul]

end C187.PassB
