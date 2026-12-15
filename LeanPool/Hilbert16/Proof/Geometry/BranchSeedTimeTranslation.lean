/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.BranchSeedPassage
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic.Linarith

/-! # Branch Seed Time Translation -/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.SeparatrixGap
open Hilbert16Target (Plane)

/-- Shift a saddle tail and finite passage from seed time zero to section-hit time zero.
Source: §2.3 lines 232–250; PROOF_ROUTE Section 2 items 3–4.
DAG node: G05D_BranchSeedTimeTranslation.

Proof: replace each curve f(t) by f(t+T). The derivative of the translation is one,
so the autonomous signed ODE is unchanged. The intervals become (-∞,-T] and [-T,0].
Translation preserves minus-infinity limits, and all confinement and avoidance
claims follow from the corresponding interval inequalities. The two curves are
kept separate; no gluing or uniqueness theorem is needed. -/
theorem branchSeedPassage_of_seed_time
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {U : Set Q} {V : Q → Plane → Plane} {Ω : Set (Q × Plane)} {S : SignedSection}
    (B : BranchRoute U V Ω S) (q : Q) (s ε T : ℝ)
    (hs : s ∈ Ioo (-S.radius) S.radius) (hT : T ∈ Ioo B.timeMin B.timeMax)
    (ζ η : ℝ → Plane)
    (hζ : ∀ t ≤ 0, HasDerivAt ζ (ε • V q (ζ t)) t)
    (hη : ∀ t ∈ Icc 0 T, HasDerivAt η (ε • V q (η t)) t)
    (hjoin : ζ 0 = η 0) (hhit : η T = S.parametrization s)
    (hlimit : Tendsto ζ atBot (𝓝 (B.equilibrium q)))
    (hray : Tendsto (fun t ↦ ‖ζ t - B.equilibrium q‖⁻¹ • (ζ t - B.equilibrium q))
      atBot (𝓝 (B.ray q)))
    (hball : ∀ t ≤ 0, ζ t ∈ Metric.ball (B.equilibrium q) B.radius ∧
      ζ t ≠ B.equilibrium q)
    (hcorridor : ∀ t ∈ Icc 0 T, η t ∈ B.corridor)
    (havoid : ∀ t ∈ Ico 0 T, η t ∉ S.image) :
    Nonempty (BranchSeedPassage B q s ε) := by
  have hshift (t : ℝ) : HasDerivAt (fun x : ℝ ↦ x + T) 1 t := by
    simpa using (hasDerivAt_id t).add_const T
  have hbot : Tendsto (fun t : ℝ ↦ t + T) atBot atBot :=
    tendsto_atBot_add_const_right _ T tendsto_id
  refine ⟨{
    coordinate_mem := hs
    time := T
    time_mem := hT
    tail := fun t ↦ ζ (t + T)
    passage := fun t ↦ η (t + T)
    tail_ode := ?_
    passage_ode := ?_
    join := by simpa using hjoin
    hit := by simpa using hhit
    tail_limit := hlimit.comp hbot
    tail_ray := hray.comp hbot
    tail_ball := ?_
    passage_corridor := ?_
    passage_avoids := ?_ }⟩
  · intro t ht
    have hd := (hζ (t + T) (by change t ≤ -T at ht; linarith)).scomp t (hshift t)
    simpa only [Function.comp_def, one_smul] using hd.hasDerivWithinAt
  · intro t ht
    have hd := (hη (t + T) ⟨by linarith [ht.1], by linarith [ht.2]⟩).scomp t (hshift t)
    simpa only [Function.comp_def, one_smul] using hd.hasDerivWithinAt
  · intro t ht
    exact hball (t + T) (by linarith)
  · intro t ht
    exact hcorridor (t + T) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · intro t ht
    exact havoid (t + T) ⟨by linarith [ht.1], by linarith [ht.2]⟩

end Hilbert16.SeparatrixGap
