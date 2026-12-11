/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileFourRegularProbeZero
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! # Products of original one-slot physical readout terms are invisible to four probes -/
@[expose] public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace C173.Call47

open Call35 Call40 Pathwise RootDensity Hierarchy

/-- A genuine original single-clock observed moment term, with clock
kind selecting the true unnormalized bulk or endpoint measure. -/
def nativeProfileClockPower {H : ℝ≥0} (k : VertexKind) (n : ℕ) (y : Call34.BrightPath H) : ℝ :=
  ∫ t, (y t) ^ n ∂vertexTimeMeasure H k

/-- A finite sum of physical single-clock terms. Constants use power
zero under a unit endpoint Dirac. -/
def NativeProfileClockPolynomial {H : ℝ≥0} (f : Call34.BrightPath H → ℝ) : Prop :=
  ∃ l : List (VertexKind × ℕ × ℝ),
    ∀ y, f y = sumRows (fun j ↦ j.2.2 * nativeProfileClockPower j.1 j.2.1 y) l

private theorem two_clock_repeat {D : Type} (f : D → ℝ) (d : D) (n : ℕ) :
    Call29.occurrenceProduct f (List.replicate n d) = (f d) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, Call29.occurrenceProduct, ih, pow_succ']

private theorem two_clock_append {D : Type} (f : D → ℝ) (l l' : List D) :
    Call29.occurrenceProduct f (l++l') = Call29.occurrenceProduct f l *
      Call29.occurrenceProduct f l' := by
  induction l with
  | nil => simp [Call29.occurrenceProduct]
  | cons a l ih => simp only [List.cons_append, Call29.occurrenceProduct, ih, mul_assoc]

/-- A product of two original one-clock monomial expectations is
annihilated under the original observed law. The independent product
is only that of the two deterministic physical time measures. -/
theorem nativeProfile_four_probe_two_clock_power_zero {ι Ω : Type}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T) (hRi : R.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (a b c : Fin 4 → Horizon (H : ℝ))
    (hab : ∀ i, (a i : ℝ) ≤ b i) (hbc : ∀ i, (b i : ℝ) ≤ c i)
    (hsep : ∀ i j, i < j → (c i : ℝ) ≤ a j)
    (k l : VertexKind) (n m : ℕ) :
    let ν := homogeneousObservedLaw (H := H) R
    let W := nativeProfileFourBridgeProbe α a b c
    NativeProbeZero ν W (fun y ↦ nativeProfileClockPower k n y * nativeProfileClockPower l m
      y) := by
  let X := Horizon (H : ℝ) × Horizon (H : ℝ)
  let μ := vertexTimeMeasure H k
  let ν := vertexTimeMeasure H l
  let : IsFiniteMeasure μ := Call44.vertex_time_finite H k
  let : IsFiniteMeasure ν := Call44.vertex_time_finite H l
  let d (i : Bool) (t : X) := if i then t.2 else t.1
  have hd (i : Bool) : Measurable (d i) := by
    cases i <;> first | exact measurable_fst | exact measurable_snd
  have hP := nativeProfile_four_probe_low_slot_clock_zero (τ := μ.prod ν)
    G h16 hα hκ hT R hRi hH a b c hab hbc hsep d hd
    (List.replicate n false ++ List.replicate m true) (by decide)
    (fun _ ↦ 1) measurable_const 1 (fun _ ↦ by simp)
  apply hP.ae_congr
  filter_upwards with y
  change (∫ t : X, 1 * Call29.occurrenceProduct (fun i ↦ y (d i t))
    (List.replicate n false ++ List.replicate m true) ∂μ.prod ν) = _
  simp only [one_mul, two_clock_append, two_clock_repeat, d, Bool.false_eq_true, ite_false,
    ite_true]
  exact integral_prod_mul (μ := μ) (ν := ν) (fun t : Horizon (H : ℝ) ↦ y t ^ n)
    (fun t : Horizon (H : ℝ) ↦ y t ^ m)

private theorem probe_two_clock_sum {X A : Type} [MeasurableSpace X] {μ : Measure X} {W : X → ℝ}
    (l : List A) (f : A → X → ℝ) (h : ∀ a ∈ l, NativeProbeZero μ W (f a)) :
    NativeProbeZero μ W (fun x ↦ sumRows (fun a ↦ f a x) l) := by
  induction l with
  | nil => exact ⟨(integrable_zero X ℝ μ).congr (Eventually.of_forall (fun _ ↦ by simp [sumRows])),
      by simp [sumRows]⟩
  | cons a l ih => exact (h a List.mem_cons_self).add (ih (fun b hb ↦ h b
    (List.mem_cons_of_mem a hb)))

private theorem two_clock_sum_mul {A : Type} (l : List A) (f : A → ℝ) (c : ℝ) :
    sumRows f l * c = sumRows (fun a ↦ f a * c) l := by
  induction l with
  | nil => simp [sumRows]
  | cons a l ih =>
    change (f a + sumRows f l) * c = f a * c + sumRows (fun b ↦ f b * c) l
    rw [add_mul, ih]

private theorem two_clock_mul_sum {A : Type} (l : List A) (f : A → ℝ) (c : ℝ) :
    c * sumRows f l = sumRows (fun a ↦ c * f a) l := by
  induction l with
  | nil => simp [sumRows]
  | cons a l ih =>
    change c * (f a + sumRows f l) = c * f a + sumRows (fun b ↦ c * f b) l
    rw [mul_add, ih]

/-- Product of any two genuine single-clock score polynomials has at
most two occupied clock slots and is exactly probe-null. -/
theorem nativeProfile_four_probe_clock_polynomial_product_zero {ι Ω : Type}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T) (hRi : R.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (a b c : Fin 4 → Horizon (H : ℝ))
    (hab : ∀ i, (a i : ℝ) ≤ b i) (hbc : ∀ i, (b i : ℝ) ≤ c i)
    (hsep : ∀ i j, i < j → (c i : ℝ) ≤ a j)
    {f g : Call34.BrightPath H → ℝ} (hf : NativeProfileClockPolynomial f)
    (hg : NativeProfileClockPolynomial g) :
    let ν := homogeneousObservedLaw (H := H) R
    let W := nativeProfileFourBridgeProbe α a b c
    NativeProbeZero ν W (fun y ↦ f y * g y) := by
  obtain ⟨l, hf⟩ := hf
  obtain ⟨m, hg⟩ := hg
  let E (i : VertexKind × ℕ × ℝ) (y : Call34.BrightPath H) :=
    i.2.2 * nativeProfileClockPower i.1 i.2.1 y
  have hPair (i j : VertexKind × ℕ × ℝ) :=
    (nativeProfile_four_probe_two_clock_power_zero G h16 hα hκ hT R hRi hH a b c hab hbc hsep
      i.1 j.1 i.2.1 j.2.1).const_mul (i.2.2 * j.2.2)
  have hInner (i : VertexKind × ℕ × ℝ) :
      NativeProbeZero (homogeneousObservedLaw (H := H) R) (nativeProfileFourBridgeProbe α a b c)
        (fun y ↦ sumRows (fun j ↦ E i y * E j y) m) :=
    probe_two_clock_sum m (fun j y ↦ E i y * E j y) (fun j _ ↦
      (hPair i j).ae_congr (Eventually.of_forall (fun y ↦ by unfold E; ring)))
  have hOuter := probe_two_clock_sum l (fun i y ↦ sumRows (fun j ↦ E i y * E j y) m) (fun i
    _ ↦ hInner i)
  apply hOuter.ae_congr
  filter_upwards with y
  rw [hf y, hg y, two_clock_sum_mul]
  unfold E
  simp_rw [two_clock_mul_sum]

/-- The original Eq. (E2) score consists entirely of true endpoint
and bulk single-clock moment terms, including its constant. -/
theorem nativeProfile_trap_score_clock_polynomial {H : ℝ≥0} (α T : ℝ) :
    NativeProfileClockPolynomial (H := H) (nativeProfileTrapScoreOnPath α T) := by
  refine ⟨[(.endpointZero, 0, 1/(2 * α) + (H : ℝ)/2), (.endpointZero, 2, -(1/(4 * 16 * T))),
    (.endpointHorizon, 2, -(1/(4 * 16 * T))), (.trace, 2, -α/(2 * 16 * T))], ?_⟩
  intro y
  simp [nativeProfileTrapScoreOnPath, nativeProfileTrapScore, nativeProfileClockPower, sumRows,
    vertexTimeMeasure, nativeProfileReadoutPower]
  ring

/-- The actual Eq. (E1) score is an affine polynomial of true one-clock
moments at any physical target spring, not merely at the chart center. -/
theorem nativeProfile_quartic_score_clock_polynomial {H : ℝ≥0} (α k T : ℝ) :
    NativeProfileClockPolynomial (H := H) (nativeProfileE1Score α k T) := by
  let v := nativeProfileDarkVariance α k T
  refine ⟨[(.endpointZero, 0, 3 * v/(2 * α) + 3 * T/(4 * 16 * α ^ 2) + 3 * v * (H : ℝ)/2),
    (.endpointZero, 4, -(1/(8 * T * 16 ^ 3))), (.endpointHorizon, 4, -(1/(8 * T * 16 ^ 3))),
    (.endpointZero, 2, -(3 * v/(4 * T * 16))), (.endpointHorizon, 2, -(3 * v/(4 * T * 16))),
    (.trace, 2, 3/(2 * 16 ^ 2)-3 * α * v/(2 * T * 16)), (.trace, 4, -α/(2 * T * 16 ^ 3))], ?_⟩
  intro y
  simp [nativeProfileE1Score, nativeProfileClockPower, sumRows,
    vertexTimeMeasure, nativeProfileReadoutPower, v]
  ring


/-- Constants and fixed affine changes preserve the actual single-clock
polynomial representation. -/
theorem NativeProfileClockPolynomial.affine {H : ℝ≥0} {f : Call34.BrightPath H → ℝ}
    (hf : NativeProfileClockPolynomial f) (d c : ℝ) :
    NativeProfileClockPolynomial (fun y ↦ d + c * f y) := by
  obtain ⟨l, hl⟩ := hf
  refine ⟨(.endpointZero, 0, d) :: l.map (fun j ↦ (j.1, j.2.1, c * j.2.2)), ?_⟩
  intro y
  change d + c * f y = _
  rw [hl y, two_clock_mul_sum]
  simp only [sumRows, List.map_cons, List.map_map, List.sum_cons, Function.comp_def,
    nativeProfileClockPower,
    pow_zero, vertexTimeMeasure, integral_const, probReal_univ, smul_eq_mul, mul_one]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  ring

end C173.Call47
