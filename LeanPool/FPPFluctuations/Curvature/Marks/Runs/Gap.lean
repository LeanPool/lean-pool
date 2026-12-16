/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Runs.Marks
import LeanPool.FPPFluctuations.Curvature.Marks.Tubes.Geometry
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Move
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.API
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The old-field estimate on a gap, in channel units. -/

@[expose] public section

namespace FPPCurvature.TubeSetup

open CurvatureVariance FPPLattice SimpleGraph

variable (T : TubeSetup)

/-- Fluctuation scale of the channel. -/
noncomputable def channelQ : ℝ := scaleR T.μ T.r T.t
/-- The target scale for gap `m` in units of the channel fluctuation scale. -/
noncomputable def gapScale (m : ℕ) : ℝ := T.Qm m / T.channelQ

/-- Walk cost divided by the channel fluctuation scale. -/
noncomputable def scaledCost (ω : Config 1) {u v : Vertex 1} (p : ChannelWalk u v) : ℝ :=
  T.cost ω p / T.channelQ

/-- Rescaled longitudinal position of a vertex relative to the channel origin. -/
noncomputable def time (z : Vertex 1) : ℝ := channelTime T.L T.r T.i₀ z

/-- Rescaled transverse height of a vertex relative to the channel origin and slope. -/
noncomputable def height (z : Vertex 1) : ℝ := channelHeight T.μ T.t T.r T.L T.i₀ T.y₀ z

theorem runs_scaledCost_split (ω : Config 1) {u v : Vertex 1} (p : ChannelWalk u v)
    {a b d : ℕ} (hab : a ≤ b) (hbd : b ≤ d) :
    T.scaledCost ω (p.segment a d (hab.trans hbd)) =
      T.scaledCost ω (p.segment a b hab) + T.scaledCost ω (p.segment b d hbd) := by
  simp only [scaledCost, p.runs_segment_cost T ω hab hbd, add_div]

theorem runs_scaledCost_whole (ω : Config 1) {u v : Vertex 1} (p : ChannelWalk u v) :
    T.scaledCost ω (p.segment 0 p.length (Nat.zero_le _)) = T.scaledCost ω p := by
  rw [scaledCost, p.runs_whole_segment_cost, scaledCost]

theorem runs_old_scaled (hold : ChannelOldTests T.μ T.t T.L T.i₀ T.ℓ T.y₀ T.K
      T.D T.c₁ T.PK T.w T.R T.Qs T.Qm T.W T.ω)
    (hQ : 0 < T.channelQ) {a b : ℕ} (hab : a < b) (hb : b ≤ T.K)
    (hq : 0 < T.Qm (b - a)) {u v : Vertex 1} (p : ChannelWalk u v)
    (hp : IsLayeredWalk T.L (T.cut a) (T.cut b) p)
    (hbounded : |T.height u| ≤ T.D + 1 ∨ |T.height v| ≤ T.D + 1) :
    T.c₁ * |T.height v - T.height u| / T.gapScale (b - a) -
      T.PK * T.gapScale (b - a) ≤ T.scaledCost T.ω p := by
  have hW : T.W = T.channelQ ^ 2 := rfl
  have hwpos : 0 < T.W := by rw [hW]; positivity
  have hn : a + (b - a) = b := by omega
  have hheight (z : Vertex 1) : |T.height z| * T.W = |chanOffset T.t T.L T.i₀ T.y₀ z| := by
    change |chanOffset T.t T.L T.i₀ T.y₀ z / T.W| * T.W = _
    rw [abs_div, abs_of_pos hwpos, div_mul_cancel₀ _ hwpos.ne']
  have hb' : a + (b - a) ≤ T.K := by rw [hn]; exact hb
  have hp' : IsLayeredWalk T.L (T.cut a) (T.cut (a + (b - a))) p := by rwa [hn]
  have hor : |chanOffset T.t T.L T.i₀ T.y₀ u| ≤ (T.D + 1) * T.W ∨
      |chanOffset T.t T.L T.i₀ T.y₀ v| ≤ (T.D + 1) * T.W := by
    rcases hbounded with hu | hv
    · exact Or.inl (hheight u ▸ mul_le_mul_of_nonneg_right hu hwpos.le)
    · exact Or.inr (hheight v ▸ mul_le_mul_of_nonneg_right hv hwpos.le)
  have hc := div_le_div_of_nonneg_right
    (hold.2 (b - a) a (by omega) hb' u v p hp' hor) hQ.le
  have hoff : T.height v - T.height u = lineOffset T.t 0 (v - u) / T.W := by
    change chanOffset T.t T.L T.i₀ T.y₀ v / T.W - chanOffset T.t T.L T.i₀ T.y₀ u / T.W = _
    rw [← sub_div, chanOffset, encounter_lineOffset_sub T.t v u (cutSite T.L T.i₀ T.y₀)]
    unfold chanOffset
    ring
  rw [hoff, abs_div, abs_of_pos hwpos, hW]
  change _ ≤ T.cost T.ω p / T.channelQ at hc
  change _ ≤ T.cost T.ω p / T.channelQ
  convert hc using 1
  unfold gapScale
  field_simp

/-- A nonempty layered walk lies in its layer range. For a nil walk a single support vertex in the
range suffices. -/
theorem runs_support_cols_of_anchor {a b : ℤ} (hL : 1 ≤ T.L)
    {u v : Vertex 1} (p : ChannelWalk u v) (hp : IsLayeredWalk T.L a b p)
    (hanchor : ∃ z ∈ p.support, a * T.L ≤ z.1 ∧ z.1 ≤ b * T.L) :
    ∀ z ∈ p.support, a * T.L ≤ z.1 ∧ z.1 ≤ b * T.L := by
  cases p with
  | nil =>
    obtain ⟨z, hz, hz'⟩ := hanchor
    rw [Walk.support_nil, List.mem_singleton] at hz
    subst z
    simpa only [Walk.support_nil, List.mem_singleton, forall_eq] using hz'
  | @cons u x v h q =>
    have hd := hp.1 ⟨(u, x), h⟩ List.mem_cons_self
    have hc := ((inLayer_iff_mem_stripEdgeSet hL _ _).mp ⟨hd.1, rfl⟩).1 u (Sym2.mem_mk_left _ _)
    have hL₀ : (0 : ℤ) ≤ T.L := Int.natCast_nonneg _
    have hl := mul_le_mul_of_nonneg_right hd.2.1 hL₀
    have hu := mul_le_mul_of_nonneg_right (show layerOf T.L (tubesDartEdge ⟨(u, x), h⟩) + 1 ≤ b by
      exact Int.add_one_le_iff.mpr hd.2.2) hL₀
    exact fun z hz => tubes_walk_support_cols hL ⟨hl.trans hc.1, hc.2.trans hu⟩ hp hz

theorem runs_time_between_cuts (hK : 0 < T.K) (hr : 0 < T.r)
    (hlen : (shortLen T.L T.ℓ T.K : ℝ) * T.K = T.α * T.r)
    {a b : ℕ} {z : Vertex 1}
    (hz : T.cut a * T.L ≤ z.1 ∧ z.1 ≤ T.cut b * T.L) :
    (a : ℝ) * T.α / T.K ≤ T.time z ∧ T.time z ≤ (b : ℝ) * T.α / T.K := by
  obtain ⟨ha, hb⟩ := hz
  rw [T.tubes_cut_cols] at ha hb
  have hKr : (0 : ℝ) < T.K := by exact_mod_cast hK
  have hdiv (j : ℕ) : (j : ℝ) * T.α / T.K * T.r = j * shortLen T.L T.ℓ T.K := by
    field_simp
    linear_combination -(j : ℝ) * hlen
  change _ ≤ ((z.1 - T.i₀ * T.L : ℤ) : ℝ) / T.r ∧
    ((z.1 - T.i₀ * T.L : ℤ) : ℝ) / T.r ≤ _
  rw [le_div_iff₀ hr, div_le_iff₀ hr, hdiv a, hdiv b]
  exact ⟨by exact_mod_cast (show (a : ℤ) * shortLen T.L T.ℓ T.K ≤ z.1 - T.i₀ * T.L by omega),
    by exact_mod_cast (show z.1 - T.i₀ * T.L ≤ (b : ℤ) * shortLen T.L T.ℓ T.K by omega)⟩

end FPPCurvature.TubeSetup
