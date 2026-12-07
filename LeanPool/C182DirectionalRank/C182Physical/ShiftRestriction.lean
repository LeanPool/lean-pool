/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Physical.Restriction
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! An actual pullback by a measure-preserving shift sends the spatial
aperture inside the observed exterior. Thus its aperture norm is bounded
by the true exterior norm of the unshifted field. -/

@[expose] public section
noncomputable section
namespace C182TriadOp
open MeasureTheory Set
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem pullback_restrict_norm {μ : Measure X} {ν : Measure Y} {e : X → Y}
    (mp : MeasurePreserving e μ ν) (emb : MeasurableEmbedding e)
    (B : Set Y) (v : Lp ℂ 2 ν) (g : Lp ℂ 2 μ) (eq : ⇑g =ᵐ[μ] ⇑v ∘ e) :
    ‖restrictL2 μ (e ⁻¹' B) g‖=‖restrictL2 ν B v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [normSq_of_rep _ ((restrictL2_rep _ _ _).trans (ae_restrict_of_ae eq)),
      normSq_of_rep _ (restrictL2_rep _ _ _)]
  exact mp.setIntegral_preimage_emb emb (fun y => ‖v y‖^2) B

theorem shifted_aperture_le {μ : Measure X} {e : X → X}
    (mp : MeasurePreserving e μ μ) (emb : MeasurableEmbedding e) (B : Set X)
    (escape : Bᶜ ⊆ e ⁻¹' B) (v g : Lp ℂ 2 μ) (eq : ⇑g =ᵐ[μ] ⇑v ∘ e) :
    ‖restrictL2 μ Bᶜ g‖≤‖restrictL2 μ B v‖ := by
  rw [←pullback_restrict_norm mp emb B v g eq]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [normSq_of_rep _ (restrictL2_rep _ _ _),normSq_of_rep _ (restrictL2_rep _ _ _)]
  exact setIntegral_mono_set
    (((memLp_two_iff_integrable_sq_norm (Lp.memLp g).aestronglyMeasurable).mp (Lp.memLp
        g)).integrableOn)
    (.of_forall fun _ => sq_nonneg _) (.of_forall escape)

theorem aperture_plus_exterior (μ : Measure X) {B : Set X} (meas : MeasurableSet B) (f : Lp ℂ 2 μ) :
    ‖f‖≤‖restrictL2 μ Bᶜ f‖+‖restrictL2 μ B f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  nlinarith only [restrict_sq_add_compl μ meas f,
    mul_nonneg (norm_nonneg (restrictL2 μ B f)) (norm_nonneg (restrictL2 μ Bᶜ f))]

end C182TriadOp
