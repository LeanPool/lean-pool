/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativePeriodicFrontier
public import LeanPool.TwoHarmonicPrice.NativeSmoothDynkin

/-! # Native Appendix B Sharp -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped NNReal ENNReal Topology ContDiff

namespace C201.AppendixB
open Path.Bridge Path.Bridge.Bilateral Selector Selector.Common Selector.Common.Restart

universe u

/-- A neighbourhood estimate. Upward closure avoids any compactness
assumption on the set of possible prices or state dimensions. -/
theorem frontier_uniform_lower {r ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ,
      0 < δ ∧
        ∀ x : Plane,
          dist x (1, r) < δ →
            ∀ e : ℝ, (x.1, x.2, e) ∈ frontierEpigraph → (lowerFrontier r).toReal - ε ≤ e := by
  let b := (lowerFrontier r).toReal - ε
  let U : Set Plane := {x | (x.1, x.2, b) ∈ frontierEpigraph}
  have hc : IsClosed U :=
    (show IsClosed frontierEpigraph from isClosed_closedConvexHull).preimage
      (show Continuous (fun x : Plane => (x.1, x.2, b)) from
        continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have hn : ((1, r) : Plane) ∈ Uᶜ := by
    intro h
    change (1, r, b) ∈ frontierEpigraph at h
    have q := ENNReal.toReal_mono ENNReal.ofReal_ne_top (lowerFrontier_le_of_mem h)
    rw [ENNReal.toReal_ofReal (frontierEpigraph_energy_nonneg h)] at q
    exact (not_le.mpr (sub_lt_self _ hε)) q
  obtain ⟨δ, hδ, H⟩ := Metric.isOpen_iff.mp hc.isOpen_compl _ hn
  refine ⟨δ, hδ, fun x hx e he => ?_⟩
  change b ≤ e
  by_contra! h
  apply H (mem_ball.mpr hx)
  have h' := frontierEpigraph_add_cost he (sub_nonneg.mpr h.le)
  change (x.1, x.2, b) ∈ frontierEpigraph
  simpa using h'

/-- All actual competitors with the prescribed observations pay at least
this much per unit of mobility. The sample space may have any fixed universe. -/
def PriceFloor (m : ℝ) (T : Plane) (K : ℝ) : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] {d : ℕ} {p : State d} {D : Fields p} {vis : Fin d}
    {F G : Filtration ℝ≥0 mΩ} {P : ProbabilityMeasure Ω} {Z : Bilateral Ω d},
    Z.PeriodicModel P D vis F G →
      Z.mean P D vis = m →
        Z.corr P p vis 1 = T.1 → Z.corr P p vis 2 = T.2 → K ≤ Z.rate P D / m

/-- A single strictly elliptic stationary witness with its actual entropy integral. -/
def PriceWitness (m : ℝ) (T : Plane) (K : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (Q : Recipe I),
    Realizes Q m (m * K) T ∧
      (∀ f : CoverPt → ℂ,
          ContDiff ℝ ∞ f →
            (∀ x y, projectPt x = projectPt y → f x = f y) →
              Martingale
                (fun t x =>
                  f (Restart.X Q t x) -
                    ∫ u in (0 : ℝ)..(t : ℝ), Restart.operator Q f (Restart.X Q u.toNNReal x))
                (Restart.filtration Q) Q.ν) ∧
        (∫ x, fluxCost (Q.M (origin x)) (Q.v (origin x)) ∂Q.ν) / m ≤ K

/-- The universal bound and constructive upper bound hold for the *same*
target pair in one neighbourhood, even off the exact first-mode curve. -/
theorem price_uniform {r ε : ℝ} (hr : 0 < r) (hr4 : r < 4) (hε : 0 < ε) :
    lowerFrontier r ≠ ⊤ ∧
      ∃ δ : ℝ,
        0 < δ ∧
          ∀ m : ℝ,
            0 < m →
              m < δ →
                ∀ T : Plane,
                  dist (normalized m T) (1, r) < δ →
                    PriceFloor.{u} m T ((lowerFrontier r).toReal - ε) ∧
                      PriceWitness m T ((lowerFrontier r).toReal + ε) := by
  obtain ⟨a, ha, A⟩ := frontier_uniform_lower (r := r) hε
  obtain ⟨b, hb, B⟩ := generator_upper_uniform hr hr4 hε
  refine ⟨lowerFrontier_interior_ne_top hr hr4, min a b, lt_min ha hb, ?_⟩
  intro m hm hd T hT
  refine ⟨?_, ?_⟩
  · intro Ω ms d p D vis F G P Z H M C₁ C₂
    apply A _ (lt_of_lt_of_le hT (min_le_left _ _))
    simpa only [M, C₁, C₂, normalized] using H.epigraph.2
  · obtain ⟨I, f, n, Q, H⟩ :=
      B m hm (lt_of_lt_of_le hd (min_le_right _ _)) T (lt_of_lt_of_le hT (min_le_right _ _))
    exact
      ⟨I, f, n, Q, H, Smooth.generator_smooth Q H.probability,
        (div_le_iff₀ hm).mpr (H.entropy.trans_eq (mul_comm m _))⟩

/-- The prescribed first moment and the second deficit give joint convergence
of the normalized observations. -/
theorem tendsto_normalized_prescribed {A : Type*} {f : Filter A} {m C₁ C₂ : A → ℝ} {r : ℝ}
    (hm : Tendsto m f (𝓝 0)) (hp : ∀ᶠ i in f, 0 < m i) (hC₁ : ∀ᶠ i in f, C₁ i = (1 + m i)⁻¹)
    (hC₂ : Tendsto (fun i => (1 - C₂ i) / m i) f (𝓝 r)) :
    Tendsto (fun i => normalized (m i) (C₁ i, C₂ i)) f (𝓝 (1, r)) := by
  have h₁ : Tendsto (fun i => 1 / (1 + m i)) f (𝓝 1) := by
    simpa only [add_zero, div_one] using!
      (tendsto_const_nhds.div (tendsto_const_nhds.add hm) (by norm_num) :
        Tendsto (fun i => (1 : ℝ) / ((1 : ℝ) + m i)) f (𝓝 (1 / (1 + 0))))
  apply (h₁.prodMk_nhds hC₂).congr'
  filter_upwards [hp, hC₁] with i hi hCi
  refine Prod.ext ?_ rfl
  simp only [normalized, hCi]
  have hsum : 1 + m i ≠ 0 := ne_of_gt (by linarith)
  field_simp [hi.ne', hsum]
  ring

/-- Arbitrary prescribed second deficits, along any filter. No choice of a
subsequence, common mixing rate or dimension bound is used. -/
theorem price_prescribed {A : Type*} {f : Filter A} {m C₁ C₂ : A → ℝ} {r : ℝ} (hr : 0 < r)
    (hr4 : r < 4) (hm : Tendsto m f (𝓝 0)) (hp : ∀ᶠ i in f, 0 < m i)
    (hC₁ : ∀ᶠ i in f, C₁ i = (1 + m i)⁻¹)
    (hC₂ : Tendsto (fun i => (1 - C₂ i) / m i) f (𝓝 r)) :
    lowerFrontier r ≠ ⊤ ∧
      ∀ ε : ℝ,
        0 < ε →
          ∀ᶠ i in f,
            PriceFloor.{u} (m i) (C₁ i, C₂ i) ((lowerFrontier r).toReal - ε) ∧
              PriceWitness (m i) (C₁ i, C₂ i) ((lowerFrontier r).toReal + ε) := by
  have H := tendsto_normalized_prescribed hm hp hC₁ hC₂
  refine ⟨lowerFrontier_interior_ne_top hr hr4, fun ε hε => ?_⟩
  obtain ⟨_, δ, hδ, D⟩ := price_uniform.{u} hr hr4 hε
  filter_upwards [hp, hm.eventually (gt_mem_nhds hδ), Metric.tendsto_nhds.mp H δ hδ] with i hi
    hδi hTi
  exact D _ hi hδi _ hTi

end C201.AppendixB
