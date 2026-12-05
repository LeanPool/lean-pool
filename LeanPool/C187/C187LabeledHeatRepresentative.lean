/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PhysicalCutoffWeakBridge
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Identification of the literal uncut path representative in physical coordinates. -/

@[expose] public section

open Filter MeasureTheory
open scoped ContDiff InnerProductSpace NNReal Topology

namespace C187.PassB

variable {N M : ℕ}

local notation "X" => Configuration N M
local notation "Z" => KatoConfiguration (N + M)
local notation "State" => ConfigurationL2 N M

/-- All integrable ambient probes identify an L² representative after the
volume-preserving change from labeled positions to physical coordinates. -/
theorem ae_eq_of_labeledPosition_pairings {P : Z → ℝ} (hP : MemLp P 2 volume)
    (u : State)
    (hpair : ∀ {ψ : Z → ℝ}, Integrable ψ → ∀ k : State,
      ((k : X → ℝ) =ᵐ[volume] fun x => ψ (labeledPositions x)) →
      (∫ a : Z, ψ a * P a) = ⟪u, k⟫_ℝ) :
    (fun x : X => P (labeledPositions x)) =ᵐ[volume] (u : X → ℝ) := by
  let R := particleAxisReindex (N + M)
  let M' := katoEuclideanEquiv (N + M)
  let e : X ≃ᵐ Z := R.toHomeomorph.toMeasurableEquiv.trans M'.symm
  have he : MeasurePreserving e :=
    (volume_preserving_katoEuclideanEquiv (N + M)).symm.comp R.measurePreserving
  have hcoord (x : X) : e x = labeledPositions x :=
    inverseKatoEuclidean_particleAxisReindex x
  have hp : MemLp (fun x : X => P (labeledPositions x)) 2 volume :=
    hP.comp_measurePreserving (measurePreserving_labeledPositions (N := N) (M := M))
  refine ae_eq_of_integral_contDiff_smul_eq (hp.locallyIntegrable (by norm_num))
    ((Lp.memLp u).locallyIntegrable (by norm_num)) ?_
  intro φ hφ hφc
  let ψ : Z → ℝ := fun a => φ (e.symm a)
  have hφ₂ : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hφc
  let k : State := hφ₂.toLp φ
  have hkφ : (k : X → ℝ) =ᵐ[volume] φ := hφ₂.coeFn_toLp
  have hψ : Integrable ψ :=
    (he.symm.integrable_comp_emb e.symm.measurableEmbedding).2
      (hφ.continuous.integrable_of_hasCompactSupport hφc)
  have hψe (x : X) : ψ (e x) = φ x := congrArg φ (e.symm_apply_apply x)
  have hk : (k : X → ℝ) =ᵐ[volume] fun x => ψ (labeledPositions x) := by
    refine hkφ.trans (ae_of_all _ fun x => ?_)
    exact (hψe x).symm.trans (congrArg ψ (hcoord x))
  calc
    (∫ x : X, φ x • P (labeledPositions x)) =
        ∫ x : X, ψ (e x) * P (e x) := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change φ x • P (labeledPositions x) = ψ (e x) * P (e x)
        rw [hψe x, hcoord x, smul_eq_mul]
    _ = ∫ a : Z, ψ a * P a :=
      he.integral_comp e.measurableEmbedding (fun a : Z => ψ a * P a)
    _ = ⟪u, k⟫_ℝ := hpair hψ k hk
    _ = ∫ x : X, φ x • u x := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hkφ] with x hx
      rw [Real.inner_apply, hx, smul_eq_mul]
      exact mul_comm _ _

end C187.PassB
