/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringDarkOddEvenCov

/-! # C173 Native Spring Dark Same Clock Stationary -/

public section
noncomputable section
open Matrix Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
namespace C173.SpringBridge
open C173.Pathwise C173.RootDensity C173.Call38 C173.Call43

private theorem occurrenceProduct_append_transport {L : Type} (z : L → ℝ) (l q : List L) :
    Call29.occurrenceProduct z (l++q) = Call29.occurrenceProduct z l *
      Call29.occurrenceProduct z q := by
  induction l with
  | nil => simp [Call29.occurrenceProduct]
  | cons i l ih => simp [Call29.occurrenceProduct, ih, mul_assoc]

theorem native_spring_dark_same_clock_monomial_second_stationary
    {Ω : Type*} {L : Type} [MeasurableSpace Ω] [Finite L]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : PairGraph) {α κ T : ℝ}
    (hK : (pairStiffness G α κ).PosDef) (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (pairStiffness G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (a : L → Fin 2) (i : L → Site) (l : List L) :
    let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H))
      (0 : Call34.BrightPath H)
    let J (t : Horizon (H : ℝ)) (z : StatePath Site H) :=
      Call29.occurrenceProduct (pairLabels G α κ a i (fun _ => t) z) l
    ∀ s t, MemLp (J s) 2 μ ∧ (∫ x, (J s x) ^ 2 ∂μ) = ∫ x, (J t x) ^ 2 ∂μ := by
  classical
  let : Fintype L := Fintype.ofFinite L
  let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H))
    (0 : Call34.BrightPath H)
  let J (t : Horizon (H : ℝ)) (z : StatePath Site H) :=
    Call29.occurrenceProduct (pairLabels G α κ a i (fun _ => t) z) l
  let v := Call17.wickFuel (fun _ : L => 0)
    (fun p q => darkCovEntry G α κ T 0 0 (a p) (a q) (i p) (i q))
    (l++l).length (l++l)
  have E (t : Horizon (H : ℝ)) : (∫ x, (J t x) ^ 2 ∂μ) = v := by
    have hw := native_pair_conditional_occurrence G hK hα hκ hT path hind hH
      (0 : Call34.BrightPath H) a i (fun _ => t) (l++l)
    simpa only [J, μ, v, occurrenceProduct_append_transport, pow_two,
      ContinuousMap.zero_apply, zero_div, mul_zero, darkCovEntry, temporal,
      sub_self, abs_zero, Real.exp_zero, mul_one] using hw
  change ∀ s t : Horizon (H : ℝ), MemLp (J s) 2 μ ∧
    (∫ x, (J s x) ^ 2 ∂μ) = ∫ x, (J t x) ^ 2 ∂μ
  intro s t
  refine ⟨?_, (E s).trans (E t).symm⟩
  exact native_spring_dark_occurrence_memLp_two G hK hT path hind hH a i
    (fun _ => s) l

end C173.SpringBridge
