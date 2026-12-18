/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.ObstructionPull
public import LeanPool.OrdinaryChowla.Bipartition.Projected

/-!
# Horizontal obstruction from a graph of linked orbits

The input comparison complexity and the density of the input graph
have independent exponents. The output is simultaneous on the original
vertex type and has degree at most twice the original step.
-/

@[expose] public noncomputable section

open Filter Topology

namespace Chowla.PrimeTwist.Spectrum
open Finset

open Chowla.Terminal Chowla.Direct Chowla.MarkedGraph Chowla.Ladder Chowla.Levels
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Real
open scoped TensorProduct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

universe u

variable {a b B C : ℝ} {j : ℕ}

/-- In nonabelian geometry the linked niltests yield a quantitative obstruction. -/
def LinksObstruction (s d k l : ℕ) (D : Scene) : Prop :=
  ∀ {G : Geometry s d} {ι : Type u} [Fintype ι]
    {E : Chowla.Lift.Edges ι} {z : ι → ℕ} {f : ι → Word} (T : ι → Nil G),
    (∃ x y : G.L, ⁅x, y⁆ ≠ 0) → G.model.GeometryComplexityLE (log (rate D.x l)) →
    Graph E z f D.U D.X D.h D.Q (1 / rate D.x k) → Links D G z T E l →
    Obstructed D G z T (2 * s) (obstructionIndex (projectionCost k (l + 1)))

theorem eventually_links_obstructed_of (hb : 1000000 ≤ b) (s d k l : ℕ)
    (hp : LocalProjection s d) (hf : ∀ r ≤ d, Frequent.{u, 0} r (2 * s)) :
    ∀ᶠ D in scenes a b B C j, LinksObstruction.{u} s d k l D := by
  have hb' : 0 < b := by linarith
  by_cases hs : 2 ≤ s
  · let n := projectionCost k (l + 1)
    have hn : (l + 1 + 1) * 101 ≤ n := by unfold n projectionCost; omega
    have hn' : 1 ≤ n := by omega
    filter_upwards [projected_of_local.{u} s d k (l + 1) hs (by omega) hp,
      eventually_scene_geometries hb d (2 * s) n hn' hf,
      large_x.eventually (eventually_frame_rates (l + 1) n hn), scene_scale,
      rate_pow_card hb' 1 1, log_rad_tendsto.eventually_ge_atTop 1,
      rad_tendsto.eventually_ge_atTop 1] with D hproj hg hr hscale hN hlog hR
    intro G ι _ E z f T hna hgeom graph links
    have hmono := log_le_log (rate_pos ..) (rate_mono hlog (Nat.le_succ l))
    have hgeom' := GeometryComplexityLE.mono G.model hgeom hmono
    have hwidth : 0 < width D.h D.Q := zero_lt_one.trans_le hscale.wide
    have hlinks := links_increase links hwidth (log_nonneg (rate_ge_one hR _)) hmono
    have hu : 0 < D.U.card := Nat.cast_pos.mp ((pow_pos (rate_pos ..) _).trans_le hN)
    obtain ⟨F, hF⟩ := Chowla.Subdirect.two_step G.model.filtration.lowerCentralSeries_eq_bot
      hna hr.nonneg hgeom'.1 hgeom'.2.2.1
    have hsym := hproj F hF graph hlinks hu
    exact obstruction_of_symmetric hr hgeom'.1 hF (hg F.k F.hk.le) hsym
  filter_upwards [] with D
  intro G ι _ E z f T hna
  exact (hs (nonabelian_step hna)).elim

end Chowla.PrimeTwist.Spectrum
