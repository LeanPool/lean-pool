/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetBrownianMarginals
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.SkorokhodFullRepresentation
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.ObservationTrajectoryLift

/-! # Airy sheet brownian joint limit -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace PathLaws.DL
open PathLaws.BrownianBridgeGibbs

local instance jointPolish : PolishSpace SheetJointSpace :=
  PathLaws.DL.instPolishSpaceSheetJointSpace

/-- DOV `L:sheet-lem` joint extraction, assuming `sheet_melon_jump_marginal_tight`
from task DL-PROVE-DOV-MELON-JUMP-TIGHTNESS. -/
theorem sheetBrownianJointLaw_exists_subseq_of_deps
    (β : ProbabilityMeasure SheetBrownianEnvironment)
    (hB : ∀ j : ℤ, IsTwoSidedBrownianReal (fun B : SheetBrownianEnvironment => B j) β.toMeasure)
    (hind : iIndepFun (fun j (B : SheetBrownianEnvironment) => B j) β.toMeasure)
    (h_sheet_melon_jump_marginal_tight : ∀ a : SheetJumpIndex,
      IsTightMeasureSet (range fun n : ℕ =>
        ((β.map (sheetBrownianJointReadout n)).map (fun q => q.2.2.1 a)).toMeasure))
    (P : ProbabilityMeasure LineEnsemble)
    (hP : Tendsto (fun n : ℕ => (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).map
      (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0)) atTop (𝓝 P))
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (hσ : Tendsto (fun n => β.map (fun B => preliminaryAirySheet (sheetBrownianRows (φ n) B)))
      atTop (𝓝 σ)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ Q : ProbabilityMeasure SheetJointSpace,
      Tendsto (fun n => β.map (sheetBrownianJointReadout (φ (ψ n)))) atTop (𝓝 Q) ∧
      Q.map Prod.fst = σ ∧ Q.map (fun q => q.2.1) = P := by
  -- The actual environment ensemble has the padded finite melon law.
  have hlaw n : β.map (sheetBrownianEnsemble n) =
      (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).map
        (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact sheetBrownianEnsemble_law β.toMeasure n (fun j B => B j) hB hind
  have hA : Tendsto (fun n => β.map (sheetBrownianEnsemble (φ n))) atTop (𝓝 P) := by
    simpa only [hlaw, Function.comp_def] using hP.comp hφ.tendsto_atTop
  -- Restrict each actual jump-coordinate tight family to the prescribed subsequence.
  have ht (a : SheetJumpIndex) : IsTightMeasureSet (range fun n : ℕ =>
      (β.map (fun B => sheetMelonJumpReadout (φ n) (sheetBrownianMelon (φ n) B) a)).toMeasure) := by
    apply (h_sheet_melon_jump_marginal_tight a).subset
    rintro _ ⟨n, rfl⟩
    refine ⟨φ n, ?_⟩
    apply congrArg ProbabilityMeasure.toMeasure
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    exact Measure.map_map (show Measurable (fun q : SheetJointSpace => q.2.2.1 a) from
      (measurable_pi_apply a).comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
      (measurable_sheetBrownianJointReadout (φ n))
  -- Joint compactness includes compactness of the Boolean product.
  obtain ⟨Q, ψ, hψ, hQ, hs, ha⟩ := sheetJointLaw_exists_subseq
    (fun _ => β)
    (fun n B => preliminaryAirySheet (sheetBrownianRows (φ n) B))
    (fun n => sheetBrownianEnsemble (φ n))
    (fun n B a => sheetMelonJumpReadout (φ n) (sheetBrownianMelon (φ n) B) a)
    (fun n B a => sheetMelonMeetingReadout (φ n) (sheetBrownianMelon (φ n) B) a)
    (fun n => (continuous_preliminaryAirySheet.comp (continuous_sheetBrownianRows (φ
      n))).measurable)
    (fun n => measurable_sheetBrownianEnsemble (φ n))
    (fun n => ((measurable_sheetMelonReadouts (φ n)).comp
      (continuous_sheetBrownianMelon (φ n)).measurable).fst)
    (fun n => ((measurable_sheetMelonReadouts (φ n)).comp
      (continuous_sheetBrownianMelon (φ n)).measurable).snd)
    σ P hσ hA ht
  exact ⟨ψ, hψ, Q, hQ, hs, ha⟩

/-- The full Skorokhod representation and `exists_observation_trajectory_lift`
lift the DOV `L:sheet-lem` joint sequence to its actual environments. -/
theorem sheetBrownianJointLaw_ae_lift
    (β : ProbabilityMeasure SheetBrownianEnvironment)
    (d : ℕ → ℕ) (Q : ProbabilityMeasure SheetJointSpace)
    (hQ : Tendsto (fun n => β.map (sheetBrownianJointReadout (d n))) atTop (𝓝 Q)) :
    ∃ Γ : ProbabilityMeasure ((ℕ → SheetJointSpace) × (ℕ → SheetBrownianEnvironment)),
      Γ.map (fun u => u.1 0) = Q ∧
      (∀ n, Γ.map (fun u => u.2 n) = β) ∧
      ∀ᵐ u ∂Γ.toMeasure,
        (∀ n, sheetBrownianJointReadout (d n) (u.2 n) = u.1 (n + 1)) ∧
        Tendsto (fun n => u.1 (n + 1)) atTop (𝓝 (u.1 0)) := by
  -- Represent the entire weakly convergent sequence on one trajectory.
  obtain ⟨μ, hμ, hμ0, hμn, hconv⟩ := PathLaws.exists_full_almostSure_representation hQ
  let : IsProbabilityMeasure μ := hμ
  -- Lift every successor coordinate through the literal measurable readout.
  obtain ⟨ρ, hρ, hρfst, hρn, hread⟩ := PathLaws.exists_observation_trajectory_lift
    (fun _ => β.toMeasure) (fun n => sheetBrownianJointReadout (d n))
    (fun n => measurable_sheetBrownianJointReadout (d n)) μ (fun n => hμn n)
  let Γ : ProbabilityMeasure _ := ⟨ρ, hρ⟩
  refine ⟨Γ, ?_, ?_, ?_⟩
  · apply ProbabilityMeasure.toMeasure_injective
    change ρ.map (fun u => u.1 0) = Q.toMeasure
    rw [← hμ0, ← hρfst, Measure.fst, Measure.map_map (measurable_pi_apply 0) measurable_fst]
    rfl
  · intro n
    apply ProbabilityMeasure.toMeasure_injective
    exact hρn n
  · change ∀ᵐ u ∂ρ, _
    have hc : ∀ᵐ u ∂ρ, Tendsto (fun n => u.1 (n + 1)) atTop (𝓝 (u.1 0)) := by
      rw [← hρfst, Measure.fst] at hconv
      exact (ae_map_iff measurable_fst.aemeasurable
        (measurableSet_tendsto_fun (fun n => measurable_pi_apply (n + 1))
          (measurable_pi_apply 0))).1 hconv
    exact hread.and hc


end PathLaws.DL
