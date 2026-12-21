/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSelectorFamily

/-! Stationary selector flow and correlation of the unwrapped physical increment. -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped NNReal BoundedContinuousFunction Topology

namespace C201.AppendixB.Selector
open SpeedChange.OneSided

namespace Blend
variable {ι κ E T : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace T] [AddCommGroup T] [IsTopologicalAddGroup T] (D : Blend ι T) (J : ι → E)
  (σ : ι → κ → E) (q : E →+ T) (hq : Continuous q) (V : E →L[ℝ] ℝ)

/-- The operational selector flow at the chosen diffusivity and mixture parameter. -/
def flow (z : ℝ × Plane) : Flow ℝ≥0 (Sample ι κ T) :=
  selectorOperationalFlow z.1 D.a D.ha (D.w z.2) J σ q hq

/-- The chosen linear observation of the lifted operational displacement. -/
def visible (z : ℝ × Plane) (t : ℝ≥0) (x : Sample ι κ T) : ℝ :=
  V (jointDisplacement Prod.fst D.a D.ha (D.w ∘ Prod.snd) J σ z t x)

theorem flow_continuous :
    Continuous
      (fun z : ℝ≥0 × (ℝ × Plane) × Sample ι κ T => D.flow J σ q hq z.2.1 z.1 z.2.2) :=
  continuous_selectorOperationalFlow_parameter Prod.fst continuous_fst D.a D.ha
    (D.w ∘ Prod.snd) (D.hw.comp continuous_snd) J σ q hq

omit [AddCommGroup T] [IsTopologicalAddGroup T] in
theorem visible_continuous :
    Continuous
      (fun z : ℝ≥0 × (ℝ × Plane) × Sample ι κ T => D.visible J σ V z.2.1 z.1 z.2.2) :=
  V.continuous.comp
    (continuous_jointDisplacement Prod.fst continuous_fst D.a D.ha (D.w ∘ Prod.snd)
      (D.hw.comp continuous_snd) J σ)

/-- The cosine of the observed displacement after inversion of the physical clock. -/
def obs :=
  physicalCos (D.flow J σ q hq) (D.density κ) (mul_pos D.hp D.hl) D.density_lower
    (D.visible J σ V)

theorem obs_continuous (n : ℕ) (p : ℝ × Plane) : Continuous (D.obs J σ q hq V n p) := by
  have hw : Continuous (fun z : Sample ι κ T × ℝ => (p, z.1)) :=
    continuous_const.prodMk continuous_fst
  have ht :=
    (physicalTime_continuous _ (D.flow_continuous J σ q hq) (D.density κ) (mul_pos D.hp D.hl)
          D.density_lower).comp
      ((continuous_real_toNNReal.comp continuous_snd).prodMk hw)
  exact
    Real.continuous_cos.comp
      (((D.visible_continuous J σ V).comp (ht.prodMk hw)).const_mul (n : ℝ))

/-- An initial horizontal position, a bank of cell noise paths, and an observation time. -/
abbrev Draw (ι κ T : Type*) :=
  (T × BlockNoise ι κ) × ℝ

/-- The cosine of the observed cell displacement at the inverse physical time. -/
def cellObs (n : ℕ) (i : ι) (x : Draw ι κ T) : ℝ :=
  Real.cos
    (n *
      V
        ((cellPath J σ i x.1.2).1
          (cellTime J σ q hq (D.d i) D.hl (D.hd i) i x.2.toNNReal x.1.1 x.1.2)))

omit [Fintype ι] in
theorem cellObs_continuous_aux (d : T →ᵇ ℝ) {lo : ℝ} (hl : 0 < lo) (hd : ∀ t, lo ≤ d t)
    (i : ι) :
    Continuous
      (fun x : Draw ι κ T =>
        (cellPath J σ i x.1.2).1 (cellTime J σ q hq d hl hd i x.2.toNNReal x.1.1 x.1.2)) := by
  have hc : Continuous (fun x : Draw ι κ T => cellPath J σ i x.1.2) :=
    (cellPath_continuous J σ i).comp (continuous_snd.comp continuous_fst)
  have ht :=
    (inverseTime_continuous (halfLinePhysicalFlow q hq) (cellDensity d) hl
          (fun z => hd z.1)).comp
      ((continuous_real_toNNReal.comp continuous_snd).prodMk
        ((continuous_fst.comp continuous_fst).prodMk hc))
  exact continuous_eval.comp ((continuous_subtype_val.comp hc).prodMk ht)

theorem cellObs_continuous (n : ℕ) (i : ι) : Continuous (D.cellObs J σ q hq V n i) :=
  Real.continuous_cos.comp
    ((V.continuous.comp (cellObs_continuous_aux J σ q hq (D.d i) D.hl (D.hd i) i)).const_mul
      (n : ℝ))

theorem frozen_agrees (p : Plane) (n : ℕ) (i : ι) (s : SelectorState)
    (h : ∀ j, j ≠ i → D.a j s.1 = 0) (x : Draw ι κ T) :
    D.obs J σ q hq V n (0, p) ((x.1.1, s, x.1.2), x.2) = D.cellObs J σ q hq V n i x := by
  have e :=
    frozen_pure_physical D.a D.ha (D.w p) J σ q hq D.d (sliceDensity (D.density κ) (0, p))
      D.hl D.hd (mul_pos D.hp D.hl) (fun z => D.density_lower ((0, p), z)) (fun _ => rfl) i
      (x.1.1, s, x.1.2) h x.2.toNNReal
  exact congrArg (fun v => Real.cos (n * V v)) e

variable [MeasurableSpace T] (η : Measure T)

/-- Integrates the cell cosine observation against the cell-density-weighted draw law. -/
def cellResponse (n : ℕ) (i : ι) : ℝ :=
  ∫ x, D.d i x.1.1 * D.cellObs J σ q hq V n i x ∂drawLaw ι κ η

/-- The expected cosine response of the stationary blend at an exponential time. -/
def response :=
  physicalResponse (D.flow J σ q hq) (D.density κ) (mul_pos D.hp D.hl) D.density_lower
    (selectorOperationalLaw η) (D.visible J σ V)

variable [BorelSpace T] [SecondCountableTopology T] [IsProbabilityMeasure η]
  (md : ∀ i, (∫ y, D.d i y ∂η) = 1)

omit [SecondCountableTopology T] in
theorem response_continuous (n : ℕ) : Continuous (D.response J σ q hq V η n) :=
  physicalResponse_continuous _ (D.flow_continuous J σ q hq) _ _ _ _ _
    (D.visible_continuous J σ V) n

include md in
theorem stationary [η.IsAddRightInvariant] [HasOuterApproxClosed (Sample ι κ T)]
    (p : ℝ × Plane) :
    let μ := physicalLaw (D.density κ) (selectorOperationalLaw η) p
    IsProbabilityMeasure μ ∧
      ∀ t,
        MeasurePreserving
          (changedFlow (D.flow J σ q hq p) (sliceDensity (D.density κ) p) (mul_pos D.hp D.hl)
            (fun x => D.density_lower (p, x)) t)
          μ μ := by
  exact
    ⟨physicalLaw_mass _ (mul_pos D.hp D.hl) D.density_lower _ (D.density_mass η md) p,
      physicalLaw_stationary (D.flow J σ q hq) _ _ _ _ (D.density_mass η md)
        (fun z => measurePreserving_selectorOperationalFlow z.1 D.a D.ha (D.w z.2) J σ q hq η)
        p⟩

include md in
theorem frozen_error (p : Plane) (n : ℕ) (B : Set SelectorState) (hB : MeasurableSet B)
    {δ : ℝ} (mass : ∀ i, (∫ s in B, D.a i s.1 ∂selectorLaw) ≤ δ)
    (pure : ∀ i (s : SelectorState), s ∉ B → D.a i s.1 ≠ 0 → ∀ j, j ≠ i → D.a j s.1 = 0) :
    |D.response J σ q hq V η n (0, p) -
          ∑ i, (D.w p i : ℝ) * D.cellResponse J σ q hq V η n i| ≤
      2 * δ := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  let F (z : SelectorState × Draw ι κ T) := D.obs J σ q hq V n (0, p) (assemble z)
  have mf : Measurable F :=
    (D.obs_continuous J σ q hq V n (0, p)).measurable.comp assemble.measurable
  have e :=
    weighted_thin_overlap (fun i (s : SelectorState) => D.a i s.1)
      (fun i (x : Draw ι κ T) => D.d i x.1.1) (D.w p) D.rate_integrable
      (D.draw_integrable (κ := κ) η) (fun i s => D.ha i s.1)
      (fun i x => D.hl.le.trans (D.hd i x.1.1)) D.rate_mass (D.draw_mass η md) (D.mw p) B hB
      mass F (D.cellObs J σ q hq V n) mf
      (fun i => (D.cellObs_continuous J σ q hq V n i).measurable)
      (fun _ => Real.abs_cos_le_one _) (fun _ _ => Real.abs_cos_le_one _)
      (fun i s hs h => D.frozen_agrees J σ q hq V p n i s (pure i s hs h))
  unfold response
  rw [physicalResponse_integral]
  have A := assemble_preserves selectorLaw η (blockNoiseLaw (ι := ι) (κ := κ)) (expMeasure 1)
  unfold selectorOperationalLaw
  rw [← A.integral_comp']
  exact e

end Blend
end C201.AppendixB.Selector
