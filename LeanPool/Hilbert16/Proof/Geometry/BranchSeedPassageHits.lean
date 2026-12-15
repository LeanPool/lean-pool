/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.BranchSeedPassage
public import LeanPool.Hilbert16.Proof.Analysis.HalfOrbitGluing
public import Mathlib.Analysis.ODE.Transform
public import Mathlib.Tactic.Linarith

/-! # Branch Seed Passage Hits -/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.SeparatrixGap
open Hilbert16Target (Plane)

/-- Separate saddle tails and finite regular passages certify physical section hits.
Source: §2.3 lines 232–250, the concatenation step of the branch continuation argument;
PROOF_ROUTE Section 2 items 3–4. DAG node: G05_BranchSeedPassageHits.

Proof: glue at the common seed using halfOrbitGluing. Equality on the backward tail
preserves its two limits, ball confinement and nonvanishing. On the finite piece retain
the hit, corridor and avoidance data; on the tail the ball's disjointness from the section
supplies avoidance. For sign one this is the unstable-hit certificate. For sign minus
one compose the glued curve with t↦-t. The chain rule cancels the sign of the field,
turns the backward domain into the forward domain, and transfers both limits and all
interval conditions. Thus the stable certificate solves the original physical field.
-/
theorem branchSeedPassageHits
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {U : Set Q} {V : Q → Plane → Plane} {Ω : Set (Q × Plane)} {S : SignedSection}
    (B : BranchRoute U V Ω S) (q : Q) (hq : q ∈ U) (s ε : ℝ)
    (D : BranchSeedPassage B q s ε) :
    (ε = 1 → IsUnstableHit B q s) ∧ (ε = -1 → IsStableHit B q s) := by
  have hT : 0 < D.time := lt_trans B.timeMin_pos D.time_mem.1
  obtain ⟨γ, hγ, htail, hpass⟩ := halfOrbitGluing
    (fun _ z ↦ ε • V q z) (-D.time) 0 (by linarith) D.tail D.passage
    D.tail_ode D.passage_ode D.join
  have heq : γ =ᶠ[atBot] D.tail :=
    (eventually_le_atBot (-D.time)).mono (fun t ht ↦ htail ht)
  have hlimit : Tendsto γ atBot (𝓝 (B.equilibrium q)) :=
    D.tail_limit.congr' heq.symm
  have hray : Tendsto (fun t ↦ ‖γ t - B.equilibrium q‖⁻¹ • (γ t - B.equilibrium q))
      atBot (𝓝 (B.ray q)) := by
    apply D.tail_ray.congr'
    filter_upwards [heq] with t ht
    rw [ht]
  have hball : ∀ t ≤ -D.time, γ t ∈ Metric.ball (B.equilibrium q) B.radius ∧
      γ t ≠ B.equilibrium q := by
    intro t ht
    rw [htail ht]
    exact D.tail_ball t ht
  have hcorridor : ∀ t ∈ Icc (-D.time) 0, γ t ∈ B.corridor := by
    intro t ht
    rw [hpass ht]
    exact D.passage_corridor t ht
  have hhit : γ 0 = S.parametrization s :=
    (hpass ⟨by linarith, le_rfl⟩).trans D.hit
  have havoid : ∀ t < 0, γ t ∉ S.image := by
    intro t ht
    by_cases h : t ≤ -D.time
    · exact Set.disjoint_left.mp (B.ball_avoids_section q hq) (hball t h).1
    · rw [hpass ⟨(not_le.mp h).le, ht.le⟩]
      exact D.passage_avoids t ⟨(not_le.mp h).le, ht⟩
  constructor
  · intro hε
    refine ⟨D.coordinate_mem, D.time, γ, D.time_mem, ?_, hhit, hlimit, hray,
      hball, hcorridor, havoid⟩
    simpa only [hε, one_smul] using hγ
  · intro hε
    refine ⟨D.coordinate_mem, D.time, (fun t ↦ γ (-t)), D.time_mem, ?_, ?_,
      hlimit.comp tendsto_neg_atTop_atBot, hray.comp tendsto_neg_atTop_atBot, ?_, ?_, ?_⟩
    · simpa [hε, Function.comp_def, IsIntegralCurveOn, Set.Ici, Set.Iic] using hγ.comp_mul (-1)
    · simpa only [neg_zero] using hhit
    · intro t ht
      exact hball (-t) (by linarith)
    · intro t ht
      exact hcorridor (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · intro t ht
      exact havoid (-t) (by linarith)

end Hilbert16.SeparatrixGap
