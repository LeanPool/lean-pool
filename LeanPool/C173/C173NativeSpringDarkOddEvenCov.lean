/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringDarkParity
public import LeanPool.C173.C173NativeConditionalWick
import Mathlib.MeasureTheory.Function.L2Space
import Lean.Elab.Tactic.Omega

/-! # C173 Native Spring Dark Odd Even Cov -/

public section
noncomputable section
open Matrix Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace C173.SpringBridge

open C173.Pathwise C173.RootDensity C173.Call38 C173.Call43

private theorem occ_bound {L : Type} [Fintype L] (z : L → ℝ) (l : List L) :
    ‖Call29.occurrenceProduct z l‖ ≤ ‖z‖^l.length := by
  induction l with
  | nil => simp [Call29.occurrenceProduct]
  | cons j l ih =>
    rw [Call29.occurrenceProduct, norm_mul, List.length_cons, pow_succ']
    exact mul_le_mul (norm_le_pi_norm z j) ih (norm_nonneg _) (norm_nonneg _)

private theorem occ_measurable {L : Type} {S : Type*} [MeasurableSpace S]
    {μ : Measure S} {f : S → L → ℝ} (hf : AEMeasurable f μ) (l : List L) :
    AEMeasurable (fun x => Call29.occurrenceProduct (f x) l) μ := by
  induction l with
  | nil => exact aemeasurable_const
  | cons j l ih => exact ((measurable_pi_apply j).comp_aemeasurable hf).mul ih

private theorem occ_append {L : Type} (z : L → ℝ) (l q : List L) :
    Call29.occurrenceProduct z (l++q) = Call29.occurrenceProduct z l *
      Call29.occurrenceProduct z q := by
  induction l with
  | nil => simp [Call29.occurrenceProduct]
  | cons j l ih => simp [Call29.occurrenceProduct, ih, mul_assoc]

/-- Every chosen product of native dark legs has a second moment under
the original dark law. The estimate uses a finite genuine Gaussian
block, not independent site or time coordinates. -/
theorem native_spring_dark_occurrence_memLp_two
    {Ω : Type*} {L : Type} [MeasurableSpace Ω] [Finite L]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : PairGraph) {α κ T : ℝ}
    (hK : (pairStiffness G α κ).PosDef) (hT : 0 < T)
    (path : GibbsQuarticPath P (pairStiffness G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (a : L → Fin 2) (i : L → Site) (t : L → Horizon (H : ℝ)) (l : List L) :
    let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H))
      (0 : Call34.BrightPath H)
    MemLp (fun x => Call29.occurrenceProduct (pairLabels G α κ a i t x) l) 2 μ := by
  classical
  let : Fintype L := Fintype.ofFinite L
  let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H))
      (0 : Call34.BrightPath H)
  let D := pairLabels G α κ a i t
  have g : HasGaussianLaw D μ :=
    C173.native_harmonic_conditional_legs_gaussian _ hK hT path hind hH
      (0 : Call34.BrightPath H) (fun p => pairLegRow G α κ (a p) (i p)) t
  let _ : IsProbabilityMeasure μ := g.isProbabilityMeasure
  let n := l.length * 2
  have hm : MemLp D (n : ℝ≥0∞) μ := g.memLp (by simp)
  have mom : Integrable (fun x => ‖D x‖^n) μ := hm.integrable_norm_pow'
  have meas := (occ_measurable g.aemeasurable l).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq meas).mpr ?_
  refine mom.mono' (meas.pow 2) (Filter.Eventually.of_forall fun x => ?_)
  dsimp only [n]
  rw [norm_pow, pow_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (occ_bound (D x) l) 2

/-- At two arbitrary retained lists of original dark occurrences,
the exact y=0 shifted dark law has zero even/odd covariance. This
erases the total-bright-degree-three action remainder, including all
native time windows and transformed legs. -/
theorem native_spring_dark_odd_even_covariance
    {Ω : Type*} {L : Type} [MeasurableSpace Ω] [Finite L]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : PairGraph) {α κ T : ℝ}
    (hK : (pairStiffness G α κ).PosDef) (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (pairStiffness G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (a : L → Fin 2) (i : L → Site) (t : L → Horizon (H : ℝ))
    (l q : List L) (ho : l.length % 2 = 1) (he : q.length % 2 = 0) :
    let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H))
      (0 : Call34.BrightPath H)
    let D := pairLabels G α κ a i t
    cov[fun x => Call29.occurrenceProduct (D x) l,
      fun x => Call29.occurrenceProduct (D x) q;μ] = 0 := by
  classical
  let : Fintype L := Fintype.ofFinite L
  let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H))
      (0 : Call34.BrightPath H)
  let D := pairLabels G α κ a i t
  let f (x : StatePath Site H) := Call29.occurrenceProduct (D x) l
  let g (x : StatePath Site H) := Call29.occurrenceProduct (D x) q
  let _ : IsProbabilityMeasure μ :=
    (C173.native_harmonic_conditional_legs_gaussian _ hK hT path hind hH
      (0 : Call34.BrightPath H) (fun p => pairLegRow G α κ (a p) (i p)) t).isProbabilityMeasure
  have hf : MemLp f 2 μ := native_spring_dark_occurrence_memLp_two G hK hT path hind hH a i t l
  have hg : MemLp g 2 μ := native_spring_dark_occurrence_memLp_two G hK hT path hind hH a i t q
  have h₁ : (∫ x, f x ∂μ) = 0 :=
    native_spring_dark_odd_occurrences G hK hα hκ hT path hind hH a i t l ho
  have hN : (l++q).length%2=1 := by simp only [List.length_append]; omega
  have h₂ : (∫ x, (f * g) x ∂μ) = 0 := by
    change (∫ x, f x * g x ∂μ) = 0
    simp only [f, g, ← occ_append]
    exact native_spring_dark_odd_occurrences G hK hα hκ hT path hind hH a i t (l++q) hN
  change cov[f, g;μ] = 0
  rw [covariance_eq_sub hf hg, h₂, h₁, zero_mul, sub_zero]

end C173.SpringBridge
