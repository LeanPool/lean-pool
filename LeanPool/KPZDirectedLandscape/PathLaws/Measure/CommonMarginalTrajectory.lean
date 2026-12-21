/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.OrderedPathCouplingAux

/-! # Trajectories with prescribed common-marginal pair laws -/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Function Preorder

namespace PathLaws

/-- The Ionescu-Tulcea trajectory construction and disintegration glue a sequence of
pair laws with a common first marginal; see `Kernel.trajMeasure` and `Measure.disintegrate`. -/
theorem exists_commonMarginal_trajectory_dependent {X : ℕ → Type*}
    [∀ n, MeasurableSpace (X n)] [∀ n, StandardBorelSpace (X (n + 1))]
    [∀ n, Nonempty (X (n + 1))] (P : Measure (X 0)) [IsProbabilityMeasure P]
    (Γ : (n : ℕ) → Measure (X 0 × X (n + 1))) [∀ n, IsProbabilityMeasure (Γ n)]
    (hΓ : ∀ n, (Γ n).fst = P) :
    ∃ μ : Measure ((n : ℕ) → X n), IsProbabilityMeasure μ ∧
      ∀ n, μ.map (fun x => (x 0, x (n + 1))) = Γ n := by
  classical
  -- At each step, sample the next state from Γ n conditioned on coordinate zero
  -- of the finite history; this is the conditional law used by the trajectory kernel.
  let κ : (n : ℕ) → Kernel ((i : Finset.Iic n) → X i) (X (n + 1)) := fun n =>
    (Γ n).condKernel.comap (fun x => x ⟨0, mem_Iic.mpr (Nat.zero_le n)⟩) (by fun_prop)
  have : ∀ n, IsMarkovKernel (κ n) := fun n => by
    dsimp [κ]
    infer_instance
  let μ : Measure ((n : ℕ) → X n) := Kernel.trajMeasure P κ
  have : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  -- Restricting the trajectory to time zero recovers the initialized law.
  have hzero : μ.map (fun x => x 0) = P := by
    have h : μ.map (frestrictLe 0) = P.map (MeasurableEquiv.piUnique (fun i : Finset.Iic 0
      => X i)).symm := by
      dsimp [μ, Kernel.trajMeasure]
      rw [Measure.map_comp _ _ (measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
        Kernel.partialTraj_self, Measure.id_comp]
    have hm := congrArg (fun ν : Measure ((i : Finset.Iic 0) → X i) =>
      ν.map (fun x => x ⟨0, mem_Iic.mpr le_rfl⟩)) h
    rw [Measure.map_map (show Measurable (fun x : (i : Finset.Iic 0) → X i => x ⟨0, mem_Iic.mpr
      le_rfl⟩) from measurable_pi_apply _) (measurable_frestrictLe 0),
      Measure.map_map (show Measurable (fun x : (i : Finset.Iic 0) → X i => x ⟨0, mem_Iic.mpr
        le_rfl⟩) from measurable_pi_apply _) (MeasurableEquiv.piUnique _).symm.measurable] at hm
    simpa [Function.comp_def, MeasurableEquiv.piUnique, uniqueElim] using hm
  refine ⟨μ, inferInstance, fun n => ?_⟩
  -- The finite-history law has first coordinate P.
  let f : ((i : Finset.Iic n) → X i) → X 0 := fun x => x ⟨0, mem_Iic.mpr (Nat.zero_le n)⟩
  have hf : Measurable f := by fun_prop
  have hfirst : (μ.map (frestrictLe n)).map f = P := by
    rw [Measure.map_map hf (measurable_frestrictLe n)]
    exact hzero
  -- Map the history and next state, then disintegrate the prescribed pair law.
  have hpair := map_compProd_of_map_kernel_eq (μ.map (frestrictLe n)) (κ n)
    (Γ n).condKernel hf measurable_id (by simp [κ, f])
  rw [Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure] at hpair
  have hdis : P ⊗ₘ (Γ n).condKernel = Γ n := by
    rw [← hΓ n, (Γ n).disintegrate (Γ n).condKernel]
  rw [hfirst, hdis] at hpair
  rw [Measure.map_map (hf.prodMap measurable_id) (by fun_prop)] at hpair
  simpa [Function.comp_def, Prod.map, f, frestrictLe_apply] using hpair

/-- The constant-state specialization of `exists_commonMarginal_trajectory_dependent`. -/
theorem exists_commonMarginal_trajectory {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Nonempty S] (P : Measure S) [IsProbabilityMeasure P]
    (Γ : ℕ → Measure (S × S)) [∀ n, IsProbabilityMeasure (Γ n)]
    (hΓ : ∀ n, (Γ n).fst = P) :
    ∃ μ : Measure (ℕ → S), IsProbabilityMeasure μ ∧
      ∀ n, μ.map (fun x => (x 0, x (n + 1))) = Γ n :=
  exists_commonMarginal_trajectory_dependent (X := fun _ => S) P Γ hΓ

end PathLaws
