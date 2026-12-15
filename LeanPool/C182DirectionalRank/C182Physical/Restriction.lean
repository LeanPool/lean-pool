/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Physical.Pockets
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Restriction -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
namespace C182TriadOp

theorem normSq_of_rep {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (v : H2 μ) {g : X → ℂ} (h : ⇑v =ᵐ[μ] g) :
    ‖v‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
  rw [energy_L2]
  exact integral_congr_ae (h.mono (fun x hx => congrArg (fun z : ℂ => ‖z‖ ^ 2) hx))

/-- Actual norm-one restriction on the same measure-restricted representatives. -/
def restrictL2 {X : Type*} [MeasurableSpace X] (μ : Measure X) (B : Set X) :
    H2 μ →L[ℂ] H2 (μ.restrict B) :=
  let F : H2 μ →ₗ[ℂ] H2 (μ.restrict B) := {
    toFun := fun f => ((Lp.memLp f).restrict B).toLp f
    map_add' := fun f g => by
      rw [← MemLp.toLp_add]
      exact MemLp.toLp_congr _ _ (ae_restrict_of_ae (Lp.coeFn_add f g))
    map_smul' := fun a f => by
      rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
      exact MemLp.toLp_congr _ _ (ae_restrict_of_ae (Lp.coeFn_smul a f)) }
  F.mkContinuous 1 fun f => by
    rw [one_mul]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [normSq_of_rep (F f) ((Lp.memLp f).restrict B).coeFn_toLp, energy_L2 f]
    exact setIntegral_le_integral ((Lp.memLp f).integrable_norm_pow (p := 2) (by decide))
      (Eventually.of_forall (fun _ => sq_nonneg _))

theorem restrictL2_rep {X : Type*} [MeasurableSpace X] (μ : Measure X) (B : Set X)
    (f : H2 μ) : ⇑(restrictL2 μ B f) =ᵐ[μ.restrict B] (f : X → ℂ) :=
  ((Lp.memLp f).restrict B).coeFn_toLp

theorem restrict_norm_le {X : Type*} [MeasurableSpace X] (μ : Measure X) (B : Set X)
    (f : H2 μ) : ‖restrictL2 μ B f‖ ≤ ‖f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [normSq_of_rep _ (restrictL2_rep _ _ _), energy_L2 f]
  exact setIntegral_le_integral ((Lp.memLp f).integrable_norm_pow (p := 2) (by decide))
    (Eventually.of_forall (fun _ => sq_nonneg _))

theorem restrict_sq_add_compl {X : Type*} [MeasurableSpace X] (μ : Measure X) {B : Set X}
    (hB : MeasurableSet B) (v : H2 μ) :
    ‖restrictL2 μ B v‖^2+‖restrictL2 μ Bᶜ v‖^2=‖v‖^2 := by
  rw [normSq_of_rep _ (restrictL2_rep _ B v), normSq_of_rep _ (restrictL2_rep _ Bᶜ v), energy_L2 v]
  exact integral_add_compl hB ((Lp.memLp v).integrable_norm_pow (p := 2) (by decide))

end C182TriadOp
