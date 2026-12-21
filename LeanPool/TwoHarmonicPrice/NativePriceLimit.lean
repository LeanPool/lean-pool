/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.C201PhysicalModel
public import LeanPool.TwoHarmonicPrice.NativePriceRegular

/-! # Native Price Limit -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped NNReal ENNReal Topology ContDiff

namespace C201.AppendixB
open _root_.C201.AppendixB.Path Path.Bridge
universe u

open Selector Selector.Common Selector.Common.Restart

theorem rates_in_epigraph {m : ℝ} {T : Plane} {e : ℝ} (h : e ∈ compatibleRates m T) :
    ((1 - T.1) / m, (1 - T.2) / m, e) ∈ frontierEpigraph := by
  obtain ⟨Ω, s, d, p, i, A, _, hm, h₁, h₂, rfl⟩ := h
  rw [← hm, ← h₁, ← h₂]
  exact A.epigraph.2

theorem bounded_rates (m : ℝ) (T : Plane) : BddBelow (compatibleRates m T) :=
  ⟨0, fun _ h => frontierEpigraph_energy_nonneg (rates_in_epigraph h)⟩

theorem realized_cost {m K : ℝ} {T : Plane} (hm : 0 < m) (H : PriceWitness m T K) :
    ∃ e ∈ compatibleRates m T, e ≤ K := by
  obtain ⟨I, f, n, R, a, _, _⟩ := H
  obtain ⟨reg, b, h₁, h₂, c⟩ := Actual.chosen R a
  let A := Actual.model R a
  refine ⟨A.σ / A.m, ⟨World I, inferInstance, 3, Actual.p, 0, A, reg, b, h₁, h₂, rfl⟩, ?_⟩
  change (Actual.model R a).σ / (Actual.model R a).m ≤ K
  rw [b]
  exact (div_le_iff₀ hm).mpr (c.trans_eq (mul_comm m _))

/-- A concrete upper witness and a universal lower bound, both for the
same cost set. The stronger lower inequality needs only the signed
periodic generator hypotheses, regardless of probability universe. -/
theorem compatible_uniform {r ε : ℝ} (hr : 0 < r) (hr4 : r < 4) (hε : 0 < ε) :
    ∃ δ : ℝ,
      0 < δ ∧
        ∀ m : ℝ,
          0 < m →
            m < δ →
              ∀ T : Plane,
                dist (normalized m T) (1, r) < δ →
                  (∀ e ∈ compatibleRates m T, (lowerFrontier r).toReal - ε ≤ e) ∧
                    (∃ e ∈ compatibleRates m T, e ≤ (lowerFrontier r).toReal + ε) := by
  obtain ⟨a, ha, A⟩ := frontier_uniform_lower (r := r) hε
  obtain ⟨_, b, hb, B⟩ := price_uniform.{0} hr hr4 hε
  refine ⟨min a b, lt_min ha hb, fun m hm hd T hT => ⟨fun e he => ?_, ?_⟩⟩
  · exact A (normalized m T) (hT.trans_le (min_le_left _ _)) e (rates_in_epigraph he)
  · exact
      realized_cost hm
        (B m hm (hd.trans_le (min_le_right _ _)) T (hT.trans_le (min_le_right _ _))).2

theorem price_tends {A : Type*} {f : Filter A} {m : A → ℝ} {T : A → Plane} {r : ℝ}
    (hr : 0 < r) (hr4 : r < 4) (hm : Tendsto m f (𝓝 0)) (hp : ∀ᶠ i in f, 0 < m i)
    (h : Tendsto (fun i => normalized (m i) (T i)) f (𝓝 (1, r))) :
    lowerFrontier r ≠ ⊤ ∧
      (∀ᶠ i in f,
          (compatibleRates (m i) (T i)).Nonempty ∧ BddBelow (compatibleRates (m i) (T i))) ∧
        Tendsto (fun i => compatiblePrice (m i) (T i)) f (𝓝 (lowerFrontier r).toReal) := by
  have H (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in f,
      (compatibleRates (m i) (T i)).Nonempty ∧
        (lowerFrontier r).toReal - ε ≤ compatiblePrice (m i) (T i) ∧
          compatiblePrice (m i) (T i) ≤ (lowerFrontier r).toReal + ε := by
    obtain ⟨δ, hδ, D⟩ := compatible_uniform hr hr4 he
    filter_upwards [hp, hm.eventually (gt_mem_nhds hδ), Metric.tendsto_nhds.mp h δ hδ] with i
      hi hδi hTi
    obtain ⟨lo, e, E, up⟩ := D _ hi hδi _ hTi
    exact ⟨⟨_, E⟩, le_csInf ⟨_, E⟩ lo, (csInf_le (bounded_rates _ _) E).trans up⟩
  refine
    ⟨lowerFrontier_interior_ne_top hr hr4,
      (H 1 one_pos).mono fun i a => ⟨a.1, bounded_rates _ _⟩, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  filter_upwards [H (ε / 2) (half_pos hε)] with i hi
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hi.2.1, hi.2.2]

end C201.AppendixB
