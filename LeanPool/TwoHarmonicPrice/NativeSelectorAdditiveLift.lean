/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSelectorClockedNoise

/-! # The actual additive XY torus lift of finitely many clocked blocks -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace C201.AppendixB.Selector

variable {Ω ι κ E T : Type*}
variable [TopologicalSpace Ω] [Fintype ι] [Fintype κ]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [TopologicalSpace T] [AddCommGroup T] [IsTopologicalAddGroup T]

variable (φ : Flow ℝ≥0 Ω) (C : ι → ℝ≥0 → Ω → ℝ≥0)
variable (hC : ∀ i, Continuous (Function.uncurry (C i)))
variable (hC0 : ∀ i x, C i 0 x = 0)
variable (hCadd : ∀ i s t x, C i (t + s) x = C i s x + C i t (φ s x))
variable (J : ι → E) (σ : ι → κ → E)

/-- The full real winding increment. To realize mobility A_i with the
convention [X,X]_t=2A_i t, use σ_i=sqrt(2) times a factor of A_i. -/
def clockedDisplacement (t : ℝ≥0) (p : Ω × BlockNoise ι κ) : E :=
  ∑ i, ((C i t p.1 : ℝ) • J i + ∑ j, ((p.2 (i, j)).1 (C i t p.1)) • σ i j)

include hC in
theorem clockedDisplacement_continuous :
    Continuous (Function.uncurry (clockedDisplacement C J σ)) := by
  apply continuous_finsetSum
  intro i _
  refine
    (((NNReal.continuous_coe.comp
              ((hC i).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).smul
          continuous_const).add
      ?_)
  apply continuous_finsetSum
  intro j _
  apply Continuous.smul _ continuous_const
  exact
    continuous_eval.comp
      ((continuous_subtype_val.comp
            ((continuous_apply (i, j)).comp (continuous_snd.comp continuous_snd))).prodMk
        ((hC i).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))))

omit [TopologicalSpace Ω] in
include hC0 in
@[simp]
theorem clockedDisplacement_zero (p : Ω × BlockNoise ι κ) :
    clockedDisplacement C J σ 0 p = 0 := by
  unfold clockedDisplacement
  apply Finset.sum_eq_zero
  intro i _
  simp only [hC0, NNReal.coe_zero, zero_smul, zero_add]
  apply Finset.sum_eq_zero
  intro j _
  rw [(p.2 (i, j)).2, zero_smul]

/-- Additivity is an equality on the actual retained future paths. -/
theorem clockedDisplacement_add (s t : ℝ≥0) (p : Ω × BlockNoise ι κ) :
    clockedDisplacement C J σ (t + s) p =
      clockedDisplacement C J σ s p +
        clockedDisplacement C J σ t (clockedNoiseFlow φ C hC hC0 hCadd s p) := by
  simp only [clockedDisplacement, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have noise (j : κ) :
    ((p.2 (i, j)).1 (C i (t + s) p.1)) • σ i j =
      ((p.2 (i, j)).1 (C i s p.1)) • σ i j +
        (((clockedNoiseFlow φ C hC hC0 hCadd s p).2 (i, j)).1 (C i t (φ s p.1))) • σ i j := by
    simp only [clockedNoiseFlow_block, halfLineIncrementShift_eval, hCadd, sub_smul]
    abel
  simp only [clockedNoiseFlow_base, noise, Finset.sum_add_distrib]
  simp only [hCadd, NNReal.coe_add, add_smul]
  abel

variable (q : E →+ T) (hq : Continuous q)

/-- The actual operational-time torus flow, including selector state and
the complete future of every independent Brownian block. -/
def clockedTorusFlow : Flow ℝ≥0 (T × (Ω × BlockNoise ι κ))
    where
  toFun t
    p := (p.1 + q (clockedDisplacement C J σ t p.2), clockedNoiseFlow φ C hC hC0 hCadd t p.2)
  cont' := by
    refine
      ((continuous_fst.comp continuous_snd).add (hq.comp ?_)).prodMk
        ((clockedNoiseFlow φ C hC hC0 hCadd).cont'.comp
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
    exact
      (clockedDisplacement_continuous C hC J σ).comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  map_zero'
    p := by
    apply Prod.ext
    · simp only [clockedDisplacement_zero C hC0, map_zero, add_zero]
    · exact (clockedNoiseFlow φ C hC hC0 hCadd).map_zero_apply p.2
  map_add' t s
    p := by
    apply Prod.ext
    · simp only [clockedDisplacement_add φ C hC hC0 hCadd J σ, map_add]
      abel
    · exact (clockedNoiseFlow φ C hC hC0 hCadd).map_add t s p.2

@[simp]
theorem clockedTorusFlow_position (t : ℝ≥0) (p : T × (Ω × BlockNoise ι κ)) :
    (clockedTorusFlow φ C hC hC0 hCadd J σ q hq t p).1 =
      p.1 + q (clockedDisplacement C J σ t p.2) :=
  rfl

variable [MeasurableSpace Ω] [BorelSpace Ω] [SecondCountableTopology Ω]
variable [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]

/-- Independent XY Haar absorbs the entire accumulated displacement.
The subsequent selector/noise shift preserves its genuine product law. -/
theorem measurePreserving_clockedTorusFlow (η : Measure T) [IsProbabilityMeasure η]
    [η.IsAddRightInvariant] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hφ : ∀ s, MeasurePreserving (φ s) μ μ) (s : ℝ≥0) :
    MeasurePreserving (clockedTorusFlow φ C hC hC0 hCadd J σ q hq s)
      (η.prod (μ.prod blockNoiseLaw)) (η.prod (μ.prod blockNoiseLaw)) := by
  let : SecondCountableTopology ScalarBrownianPath :=
    (Topology.IsInducing.subtypeVal (t := {g : C(ℝ≥0, ℝ) | g 0 = 0})).secondCountableTopology
  let f (p : Ω × BlockNoise ι κ) := q (clockedDisplacement C J σ s p)
  have hf : Measurable f :=
    (hq.comp
        ((clockedDisplacement_continuous C hC J σ).comp
          (continuous_const.prodMk continuous_id))).measurable
  have ht := measurePreserving_independentHaarTranslate η (μ.prod blockNoiseLaw) hf
  have hn := measurePreserving_clockedNoiseFlow (κ := κ) φ C hC hC0 hCadd μ hφ s
  have hs :
    MeasurePreserving (Prod.map id (clockedNoiseFlow φ C hC hC0 hCadd s))
      (η.prod (μ.prod (blockNoiseLaw (ι := ι) (κ := κ)))) (η.prod (μ.prod blockNoiseLaw)) := by
    refine ⟨measurable_id.prodMap hn.measurable, ?_⟩
    rw [← Measure.map_prod_map _ _ measurable_id hn.measurable, Measure.map_id, hn.map_eq]
  exact hs.comp ht

end C201.AppendixB.Selector
