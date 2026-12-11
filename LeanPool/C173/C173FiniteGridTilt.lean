/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173Call01VectorTilt
public import LeanPool.C173.C173GridTilt

/-! The normalized finite-grid likelihood and its corrected rectangle laws. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace C173.Call01

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

/-- Multiply the initial density by the predictable factors for the first `n` cells. -/
def gridWeight (r : Ω → ℝ≥0∞) (v : ℕ → ℝ≥0)
    (a Y : ℕ → Ω → Vec ι) : ℕ → Ω → ℝ≥0∞
  | 0 => r
  | n + 1 => fun ω ↦ gridWeight r v a Y n ω * weight (v n) (a n ω) (Y n ω)

/-- An initial event and a cylinder of corrected increments from the first `n` cells. -/
def gridEvent (A : Set Ω) (v : ℕ → ℝ≥0) (a Y : ℕ → Ω → Vec ι)
    (B : ℕ → Set (Vec ι)) : ℕ → Set Ω
  | 0 => A
  | n + 1 => gridEvent A v a Y B n ∩ (fun ω ↦ correct (v n) (a n ω) (Y n ω)) ⁻¹' B n

omit [MeasurableSpace Ω] in
/-- The density of each prefix is measurable at that prefix’s endpoint. -/
theorem gridWeight_measurable {r : Ω → ℝ≥0∞} {v : ℕ → ℝ≥0}
    {a Y : ℕ → Ω → Vec ι} {m : ℕ → MeasurableSpace Ω}
    (hm : Monotone m) (hr : Measurable[m 0] r)
    (ha : ∀ n, Measurable[m n] (a n)) (hY : ∀ n, Measurable[m (n + 1)] (Y n)) :
    ∀ n, Measurable[m n] (gridWeight r v a Y n) := by
  intro n
  induction n with
  | zero => exact hr
  | succ n ih =>
    have ha' : Measurable[m (n + 1)] (a n) := (ha n).mono (hm (Nat.le_succ n)) le_rfl
    have hf : Measurable[m (n + 1)] (fun ω ↦ weight (v n) (a n ω) (Y n ω)) :=
      @measurable_weight_apply ι _ Ω (m (n + 1)) _ _ (v n) ha' (hY n)
    exact (ih.mono (hm (Nat.le_succ n)) le_rfl).mul hf

omit [Fintype ι] [MeasurableSpace Ω] in
private theorem gridEvent_measurable {A : Set Ω} {v : ℕ → ℝ≥0}
    {a Y : ℕ → Ω → Vec ι} {B : ℕ → Set (Vec ι)} {m : ℕ → MeasurableSpace Ω}
    (hm : Monotone m) (hA : MeasurableSet[m 0] A) (hB : ∀ n, MeasurableSet (B n))
    (ha : ∀ n, Measurable[m n] (a n)) (hY : ∀ n, Measurable[m (n + 1)] (Y n)) :
    ∀ n, MeasurableSet[m n] (gridEvent A v a Y B n) := by
  intro n
  induction n with
  | zero => exact hA
  | succ n ih =>
    have ha' := (ha n).mono (hm (Nat.le_succ n)) le_rfl
    exact (hm (Nat.le_succ n) _ ih).inter
      (((measCorrect (v n)).comp (ha'.prodMk (hY n))) (hB n))

/-- Each prefix density is normalized. Its corrected increments have the independent
Gaussian rectangle probabilities, factoring from the initially tilted event. -/
theorem grid_rectangles {P : Measure Ω} {r : Ω → ℝ≥0∞}
    {v : ℕ → ℝ≥0} {a Y : ℕ → Ω → Vec ι} {m : ℕ → MeasurableSpace Ω}
    (hm : Monotone m) (hmP : ∀ n, m n ≤ (inferInstance : MeasurableSpace Ω))
    (hr : Measurable[m 0] r) (hr1 : P.withDensity r univ = 1)
    (ha : ∀ n, Measurable[m n] (a n)) (hY : ∀ n, Measurable[m (n + 1)] (Y n))
    (hi : ∀ n, Indep (m n) (.comap (Y n) inferInstance) P)
    (hl : ∀ n, HasLaw (Y n) (γ ι (v n)) P) :
    ∀ n, P.withDensity (gridWeight r v a Y n) univ = 1 ∧
      ∀ (A : Set Ω) (B : ℕ → Set (Vec ι)), MeasurableSet[m 0] A →
        (∀ j, MeasurableSet (B j)) →
        P.withDensity (gridWeight r v a Y n) (gridEvent A v a Y B n) =
          P.withDensity r A * ∏ j ∈ Finset.range n, γ ι (v j) (B j) := by
  intro n
  induction n with
  | zero => exact ⟨hr1, fun A B _ _ ↦ by simp [gridWeight, gridEvent]⟩
  | succ n ih =>
    let R := gridWeight r v a Y n
    let Q := P.withDensity R
    let f := fun ω ↦ weight (v n) (a n ω) (Y n ω)
    have hR : Measurable[m n] R := gridWeight_measurable hm hr ha hY n
    have hy : Measurable (Y n) := (hY n).mono (hmP (n + 1)) le_rfl
    have ha' : Measurable (a n) := (ha n).mono (hmP n) le_rfl
    have hf : Measurable f := measurable_weight_apply (v n) ha' hy
    have hle : MeasurableSpace.comap (Y n) inferInstance ≤
        (inferInstance : MeasurableSpace Ω) := hy.comap_le
    have hQi := RootDensity.indep_withDensity_past (hmP n) hle (hi n) hR ih.1
    have hQl : HasLaw (Y n) (γ ι (v n)) Q := by
      refine ⟨hy.aemeasurable, Measure.ext fun B hB ↦ ?_⟩
      rw [Measure.map_apply hy hB, ← (hl n).map_eq, Measure.map_apply hy hB]
      exact RootDensity.withDensity_past_future_event (hmP n) hle (hi n) hR ih.1
        (MeasurableSpace.measurableSet_comap.mpr ⟨B, hB, rfl⟩)
    have hstep {A : Set Ω} (hA : MeasurableSet[m n] A)
        {B : Set (Vec ι)} (hB : MeasurableSet B) :
        Q.withDensity f (A ∩ (fun ω ↦ correct (v n) (a n ω) (Y n ω)) ⁻¹' B) =
          Q A * γ ι (v n) B :=
      past_inter_corrected (hmP n) (ha n) hQi.symm hQl hA hB
    have hjoin : P.withDensity (gridWeight r v a Y (n + 1)) = Q.withDensity f :=
      withDensity_mul P (hR.mono (hmP n) le_rfl) hf
    rw [hjoin]
    refine ⟨?_, ?_⟩
    · have h := hstep (A := univ) MeasurableSet.univ (B := univ) MeasurableSet.univ
      have hQ : Q univ = 1 := ih.1
      simpa only [preimage_univ, inter_univ, measure_univ, mul_one, hQ] using h
    · intro A B hA hB
      change Q.withDensity f (gridEvent A v a Y B n ∩
        (fun ω ↦ correct (v n) (a n ω) (Y n ω)) ⁻¹' B n) = _
      rw [hstep (gridEvent_measurable hm hA hB ha hY n) (hB n)]
      change P.withDensity (gridWeight r v a Y n) (gridEvent A v a Y B n) * _ = _
      rw [ih.2 A B hA hB, Finset.prod_range_succ, mul_assoc]

end C173.Call01
