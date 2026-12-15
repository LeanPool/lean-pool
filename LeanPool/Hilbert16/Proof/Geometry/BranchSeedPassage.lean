/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixGap

/-! # Branch Seed Passage -/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.SeparatrixGap
open Hilbert16Target (Plane)

/-- Separate local saddle and finite regular pieces of one continued branch, before
concatenation. The clock is centered at the section hit; `ε = 1` describes an unstable
branch, and `ε = -1` describes a stable branch with reversed time. Both pieces solve
that same signed physical field. Their common endpoint is at `-time`.

Source: §2.3 lines 232–250 and PROOF_ROUTE Section 2 items 3–4. G09A supplies the tail
and G09E the finite passage, with translations of their time variables. The local
ball excludes section hits on the tail; only the finite passage needs a separate
avoidance certificate. This record asserts neither existence nor a glued trajectory.
DAG node: G05D_BranchSeedPassage. -/
structure BranchSeedPassage
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {U : Set Q} {V : Q → Plane → Plane} {Ω : Set (Q × Plane)} {S : SignedSection}
    (B : BranchRoute U V Ω S) (q : Q) (s ε : ℝ) where
  coordinate_mem : s ∈ Ioo (-S.radius) S.radius
  /-- Time variable for the segment or passage. -/
  time : ℝ
  time_mem : time ∈ Ioo B.timeMin B.timeMax
  /-- Portion of the trajectory tending to an endpoint equilibrium. -/
  tail : ℝ → Plane
  /-- Return or transition map in the chosen section coordinates. -/
  passage : ℝ → Plane
  tail_ode : IsIntegralCurveOn tail (fun _ z ↦ ε • V q z) (Iic (-time))
  passage_ode : IsIntegralCurveOn passage (fun _ z ↦ ε • V q z) (Icc (-time) 0)
  join : tail (-time) = passage (-time)
  hit : passage 0 = S.parametrization s
  tail_limit : Tendsto tail atBot (𝓝 (B.equilibrium q))
  tail_ray : Tendsto (fun t ↦ ‖tail t - B.equilibrium q‖⁻¹ • (tail t - B.equilibrium q))
    atBot (𝓝 (B.ray q))
  tail_ball : ∀ t ≤ -time, tail t ∈ Metric.ball (B.equilibrium q) B.radius ∧
    tail t ≠ B.equilibrium q
  passage_corridor : ∀ t ∈ Icc (-time) 0, passage t ∈ B.corridor
  passage_avoids : ∀ t ∈ Ico (-time) 0, passage t ∉ S.image

end Hilbert16.SeparatrixGap
