/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativePriceLimit

/-! # Native Price Appendix B -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped NNReal ENNReal Topology ContDiff

namespace C201.AppendixB
open _root_.C201.AppendixB.Path Path.Bridge
universe u

open Selector Selector.Common Selector.Common.Restart

theorem GeneratorLaw.torus {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {p : State d} {vis : Fin d}
    (A : GeneratorLaw Ω p vis) :
    CompactSpace (LiftedPathTorus p) ∧ ConnectedSpace (LiftedPathTorus p) := by
  let _ : ∀ i, Fact (0 < p i) := fun i => ⟨A.D.pp i⟩
  unfold LiftedPathTorus
  exact ⟨inferInstance, inferInstance⟩

/-- The universal price lower bound, including varying dimensions and
probability spaces, in the same model as the infimum. -/
theorem compatible_liminf {J : Type*} {f : Filter J} [NeBot f] [f.IsCountablyGenerated]
    {Ω : J → Type*} [∀ j, MeasurableSpace (Ω j)] {d : J → ℕ} {p : ∀ j, State (d j)}
    {vis : ∀ j, Fin (d j)} (A : ∀ j, GeneratorLaw (Ω j) (p j) (vis j)) {r : ℝ}
    (hm : Tendsto (fun j => (A j).m) f (𝓝 0)) (h₁ : ∀ᶠ j in f, (A j).C 1 = (1 + (A j).m)⁻¹)
    (h₂ : Tendsto (fun j => (1 - (A j).C 2) / (A j).m) f (𝓝 r)) :
    lowerFrontier r ≤ liminf (fun j => ENNReal.ofReal ((A j).σ / (A j).m)) f :=
  lowerFrontier_le_liminf_normalized_cost hm (Eventually.of_forall fun j => (A j).epigraph.1)
    h₁ h₂ (Eventually.of_forall fun j => (A j).epigraph.2)

/-- Appendix B in clock units. The measured values are prescribed, and
both the infimum and the witnesses use the same signed generator class.
The witness in the last clause is a single smooth three-torus process. -/
theorem appendixB_sharp_price {A : Type*} {f : Filter A} {m C₁ C₂ : A → ℝ} {r : ℝ}
    (hr : 0 < r) (hr4 : r < 4) (hm : Tendsto m f (𝓝 0)) (hp : ∀ᶠ i in f, 0 < m i)
    (hC₁ : ∀ᶠ i in f, C₁ i = (1 + m i)⁻¹)
    (hC₂ : Tendsto (fun i => (1 - C₂ i) / m i) f (𝓝 r)) :
    lowerFrontier r ≠ ⊤ ∧
      (∀ᶠ i in f,
          (compatibleRates (m i) (C₁ i, C₂ i)).Nonempty ∧
            BddBelow (compatibleRates (m i) (C₁ i, C₂ i))) ∧
        Tendsto (fun i => compatiblePrice (m i) (C₁ i, C₂ i)) f (𝓝 (lowerFrontier r).toReal) ∧
          ∀ ε : ℝ,
            0 < ε →
              ∀ᶠ i in f,
                ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Q : GeneratorLaw Ω Actual.p 0),
                  Q.Regular ∧
                    Q.m = m i ∧
                      Q.C 1 = C₁ i ∧
                        Q.C 2 = C₂ i ∧ Q.σ / Q.m ≤ (lowerFrontier r).toReal + ε := by
  have H := tendsto_normalized_prescribed hm hp hC₁ hC₂
  obtain ⟨fin, ne, lim⟩ := price_tends (T := fun i => (C₁ i, C₂ i)) hr hr4 hm hp H
  refine ⟨fin, ne, lim, fun ε hε => ?_⟩
  filter_upwards [hp, (price_prescribed.{0, _} hr hr4 hm hp hC₁ hC₂).2 ε hε] with i hi h
  obtain ⟨I, fI, n, R, a, _, _⟩ := h.2
  obtain ⟨reg, b, h₁', h₂', c⟩ := Actual.chosen R a
  refine ⟨World I, inferInstance, Actual.model R a, reg, b, h₁', h₂', ?_⟩
  rw [b]
  exact (div_le_iff₀ hi).mpr (c.trans_eq (mul_comm (m i) _))

end C201.AppendixB
