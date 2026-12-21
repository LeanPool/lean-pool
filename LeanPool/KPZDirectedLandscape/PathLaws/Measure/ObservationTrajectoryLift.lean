/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.CommonMarginalTrajectory

/-! # Lifting an observation trajectory to environments -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PathLaws

universe u

/-- Following the Skorokhod coupling before DOV L:sheet-lem, reconstruct actual
environments in Lean from the given joint readout law. The relation-preserving coupling lift
`exists_coupling_lift` and dependent `exists_commonMarginal_trajectory_dependent` supply this
conditional reconstruction. -/
theorem exists_observation_trajectory_lift {S : Type u} [MeasurableSpace S] [MeasurableEq S]
    [StandardBorelSpace (ℕ → S)] {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)]
    [∀ n, StandardBorelSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (f : (n : ℕ) → Ω n → S) (hf : ∀ n, Measurable (f n))
    (μ : Measure (ℕ → S)) [IsProbabilityMeasure μ]
    (hμ : ∀ n, μ.map (fun x => x (n + 1)) = (P n).map (f n)) :
    ∃ ρ : Measure ((ℕ → S) × ((n : ℕ) → Ω n)), IsProbabilityMeasure ρ ∧
      ρ.fst = μ ∧ (∀ n, ρ.map (fun x => x.2 n) = P n) ∧
      ∀ᵐ x ∂ρ, ∀ n, f n (x.2 n) = x.1 (n + 1) := by
  classical
  -- Lift the diagonal coupling of each readout to a pair law on full sources.
  have hlift (n : ℕ) : ∃ Γ : Measure ((ℕ → S) × Ω n),
      IsProbabilityMeasure Γ ∧ Γ.fst = μ ∧ Γ.snd = P n ∧
      ∀ᵐ x ∂Γ, f n x.2 = x.1 (n + 1) := by
    let π : Measure (S × S) := μ.map (fun x => (x (n + 1), x (n + 1)))
    have : IsProbabilityMeasure π := by dsimp [π]; infer_instance
    have hm : Measurable (fun x : ℕ → S => (x (n + 1), x (n + 1))) := by fun_prop
    have hp : π.fst = μ.map (fun x => x (n + 1)) := by
      simp only [π, Measure.fst, Measure.map_map measurable_fst hm, Function.comp_def]
    have hq : π.snd = (P n).map (f n) := by
      rw [← hμ n]
      simp only [π, Measure.snd, Measure.map_map measurable_snd hm, Function.comp_def]
    have hr : ∀ᵐ p ∂π, p ∈ {p : S × S | p.1 = p.2} := by
      apply (ae_map_iff (by fun_prop) (measurableSet_eq_fun measurable_fst measurable_snd)).2
      exact Filter.Eventually.of_forall (fun _ => rfl)
    obtain ⟨Γ, hprob, hfst, hsnd, hrel⟩ :=
      exists_coupling_lift μ (P n) (measurable_pi_apply (n + 1)) (hf n) π hp hq
        (measurableSet_eq_fun measurable_fst measurable_snd) hr
    exact ⟨Γ, hprob, hfst, hsnd, hrel.mono (fun _ h => h.symm)⟩
  choose Γ hprob hfst hsnd hrel using hlift
  -- Glue the pair laws over the complete observation trajectory.
  let X : ℕ → Type u := fun n => Nat.casesOn n (ℕ → S) Ω
  let mX : ∀ n, MeasurableSpace (X n) := fun n =>
    match n with
    | 0 => (inferInstance : MeasurableSpace (ℕ → S))
    | n + 1 => (inferInstance : MeasurableSpace (Ω n))
  let : ∀ n, MeasurableSpace (X n) := mX
  let : ∀ n, StandardBorelSpace (X (n + 1)) := fun n => by dsimp [X]; infer_instance
  let : ∀ n, Nonempty (X (n + 1)) := fun n => by
    dsimp [X]
    exact nonempty_of_isProbabilityMeasure (P n)
  have hglue := @exists_commonMarginal_trajectory_dependent X mX (inferInstance) (inferInstance) μ
    (inferInstanceAs (IsProbabilityMeasure μ)) Γ hprob
  obtain ⟨ν, hν, hpair⟩ := hglue hfst
  let : IsProbabilityMeasure ν := hν
  -- Separate time zero from later coordinates to repackage the glued trajectory.
  let F : ((n : ℕ) → X n) → (ℕ → S) × ((n : ℕ) → Ω n) :=
    fun x => (x 0, fun n => x (n + 1))
  let : MeasurableSpace ((n : ℕ) → X n) := @MeasurableSpace.pi ℕ X mX
  have hF : Measurable F := by fun_prop
  let ρ := ν.map F
  have : IsProbabilityMeasure ρ := by dsimp [ρ]; infer_instance
  -- This repackaging preserves each time-zero and successor pair law.
  have hpρ (n : ℕ) : ρ.map (fun x => (x.1, x.2 n)) = Γ n := by
    rw [show ρ = ν.map F from rfl, Measure.map_map (by fun_prop) hF]
    exact hpair n
  refine ⟨ρ, inferInstance, ?_, ?_, ?_⟩
  · -- First projections recover the observation trajectory law μ.
    have h := congrArg (fun m : Measure ((ℕ → S) × Ω 0) => m.fst) (hpρ 0)
    rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop)] at h
    exact h.trans (hfst 0)
  · -- Second projections recover each environment law P n.
    intro n
    have h := congrArg (fun m : Measure ((ℕ → S) × Ω n) => m.snd) (hpρ n)
    rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop)] at h
    exact h.trans (hsnd n)
  · -- Pull back each pair relation and intersect the countably many events.
    apply ae_all_iff.2
    intro n
    have h := hrel n
    rw [← hpρ n] at h
    exact (ae_map_iff (by fun_prop) (measurableSet_eq_fun ((hf n).comp measurable_snd)
      ((measurable_pi_apply (n + 1)).comp measurable_fst))).1 h

end PathLaws
