/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileFourObservedAnnihilation
public import LeanPool.C173.C173NativeProfileFourProbeFubini
public import LeanPool.C173.C173NativeProfileE1ExactWord
public import LeanPool.C173.C173NativeProfileE1LiteralShear
import LeanPool.C173.C173Call44NativeFubiniCandidate
import Mathlib.Tactic.Ring

/-! # Genuine regular path score annihilation by the four interior probes -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace C173.Call47

open Pathwise RootDensity Hierarchy Call40

/-- An exact integrable pairing vanishes under the actual original
reference observation law. Keeping integrability makes finite linear
combinations of native scores legitimate. -/
def NativeProbeZero {X : Type} [MeasurableSpace X] (ν : Measure X) (W f : X → ℝ) : Prop :=
  Integrable (fun x ↦ W x * f x) ν ∧ (∫ x, W x * f x ∂ν) = 0

theorem NativeProbeZero.add {X : Type} [MeasurableSpace X] {ν : Measure X} {W f g : X → ℝ}
    (hf : NativeProbeZero ν W f) (hg : NativeProbeZero ν W g) :
    NativeProbeZero ν W (fun x ↦ f x + g x) := by
  constructor
  · exact (hf.1.add hg.1).congr (Eventually.of_forall (fun x ↦ (mul_add (W x) (f x) (g x)).symm))
  · simp only [mul_add]
    rw [integral_add hf.1 hg.1, hf.2, hg.2, add_zero]

theorem NativeProbeZero.const_mul {X : Type} [MeasurableSpace X] {ν : Measure X} {W f : X → ℝ}
    (hf : NativeProbeZero ν W f) (d : ℝ) :
    NativeProbeZero ν W (fun x ↦ d * f x) := by
  constructor
  · simpa only [mul_left_comm] using hf.1.const_mul d
  · simp_rw [mul_left_comm (W _) d]
    rw [integral_const_mul, hf.2, mul_zero]

theorem NativeProbeZero.const {X : Type} [MeasurableSpace X] {ν : Measure X} {W : X → ℝ}
    (hW : Integrable W ν) (h0 : (∫ x, W x ∂ν) = 0) (d : ℝ) :
    NativeProbeZero ν W (fun _ ↦ d) := by
  exact ⟨hW.mul_const d, by rw [integral_mul_const, h0, zero_mul]⟩

theorem NativeProbeZero.ae_congr {X : Type} [MeasurableSpace X] {ν : Measure X} {W f g : X → ℝ}
    (hf : NativeProbeZero ν W f) (h : f =ᵐ[ν] g) : NativeProbeZero ν W g := by
  have he : (fun y ↦ W y * f y) =ᵐ[ν] fun y ↦ W y * g y := h.mono (fun y hy ↦ congrArg (W y * ·) hy)
  exact ⟨hf.1.congr he, (integral_congr_ae he).symm.trans hf.2⟩

theorem NativeProbeZero.sub {X : Type} [MeasurableSpace X] {ν : Measure X} {W f g : X → ℝ}
    (hf : NativeProbeZero ν W f) (hg : NativeProbeZero ν W g) :
    NativeProbeZero ν W (fun x ↦ f x - g x) := by
  exact (hf.add (hg.const_mul (-1))).ae_congr (Eventually.of_forall (fun x ↦ by ring))

/-- Any genuine bounded-weight joint clock monomial with fewer than
four possible observed dates pairs to zero. Repeated occurrences
at each date, arbitrary clock dependence, and Diracs are retained. -/
theorem nativeProfile_four_probe_low_slot_clock_zero {ι Ω D X : Type}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] [MeasurableSpace X]
    [Fintype D] {P : Measure Ω} [IsProbabilityMeasure P]
    {τ : Measure X} [IsFiniteMeasure τ]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T) (hRi : R.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (a b c : Fin 4 → Horizon (H : ℝ))
    (hab : ∀ i, (a i : ℝ) ≤ b i) (hbc : ∀ i, (b i : ℝ) ≤ c i)
    (hsep : ∀ i j, i < j → (c i : ℝ) ≤ a j)
    (d : D → X → Horizon (H : ℝ)) (hd : ∀ i, Measurable (d i)) (w : List D)
    (hD : Fintype.card D < 4) (C : X → ℝ) (hC : Measurable C)
    (M : ℝ) (hM : ∀ t, ‖C t‖ ≤ M) :
    let ν := homogeneousObservedLaw (H := H) R
    let W := nativeProfileFourBridgeProbe α a b c
    NativeProbeZero ν W (fun y ↦ ∫ t, C t * Call29.occurrenceProduct (fun i ↦ y (d i t)) w ∂τ) := by
  classical
  let ν := homogeneousObservedLaw (H := H) R
  let W := nativeProfileFourBridgeProbe α a b c
  let F t y := C t * (W y * Call29.occurrenceProduct (fun i ↦ y (d i t)) w)
  have hMul (y : Call34.BrightPath H) :
      W y * (∫ t, C t * Call29.occurrenceProduct (fun i ↦ y (d i t)) w ∂τ) =
        ∫ t, F t y ∂τ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall (fun t ↦ mul_left_comm _ _ _))
  have hI := nativeProfile_four_bridge_actual_joint_integrable (τ := τ) G h16 hα hκ hT R hRi
    hH a b c
    d hd w C hC M hM
  have hSwap := nativeProfile_four_bridge_actual_joint_Fubini (τ := τ) G h16 hα hκ hT R hRi hH a b c
    d hd w C hC M hM
  refine ⟨hI.integral_prod_left.congr (Eventually.of_forall (fun y ↦ (hMul y).symm)), ?_⟩
  change (∫ y, W y * (∫ t, C t * Call29.occurrenceProduct (fun i ↦ y (d i t)) w ∂τ) ∂ν) = 0
  simp_rw [hMul]
  have hSwap' : (∫ y, (∫ t, F t y ∂τ) ∂ν) = ∫ t, (∫ y, F t y ∂ν) ∂τ := hSwap
  rw [hSwap']
  calc
    _ = ∫ _ : X, (0 : ℝ) ∂τ := by
      apply integral_congr_ae
      filter_upwards with t
      unfold F
      rw [integral_const_mul]
      have hh : (∫ y, W y * Call29.occurrenceProduct (fun i ↦ y (d i t)) w ∂ν) = 0 :=
        nativeProfile_four_bridge_observed_annihilates_slots G h16 hα hκ hT R hRi hH a b c
          hab hbc hsep (fun i ↦ d i t) w hD
      rw [hh, mul_zero]
    _ = 0 := integral_zero _ _

private theorem repeat_slot_power (s : ℝ) (n : ℕ) :
    Call29.occurrenceProduct (fun _ : Unit ↦ s) (List.replicate n ()) = s ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, Call29.occurrenceProduct, ih, pow_succ']

/-- The two exact measured physical singletons (E2 trap, E1 quartic)
are annihilated by the four probes. These are the printed original
regular scores, including the original endpoint and partition terms. -/
theorem nativeProfile_four_probe_regular_scores_zero {ι Ω : Type}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T) (hRi : R.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (a b c : Fin 4 → Horizon (H : ℝ))
    (hab : ∀ i, (a i : ℝ) ≤ b i) (hbc : ∀ i, (b i : ℝ) ≤ c i)
    (hsep : ∀ i j, i < j → (c i : ℝ) ≤ a j) :
    let ν := homogeneousObservedLaw (H := H) R
    let W := nativeProfileFourBridgeProbe α a b c
    NativeProbeZero ν W (nativeProfileTrapScoreOnPath α T) ∧
      NativeProbeZero ν W (nativeProfileE1Score α κ T) := by
  let ν := homogeneousObservedLaw (H := H) R
  let W := nativeProfileFourBridgeProbe α a b c
  let : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  change NativeProbeZero ν W (nativeProfileTrapScoreOnPath α T) ∧
    NativeProbeZero ν W (nativeProfileE1Score α κ T)
  obtain ⟨hLp, hC⟩ := nativeProfile_four_bridge_observed_memLp_centered G h16 hα hκ hT R hRi
    hH a b c hab hbc hsep
  have hI : Integrable W ν := hLp.integrable (by norm_num)
  have hconst (d : ℝ) : NativeProbeZero ν W (fun _ ↦ d) := NativeProbeZero.const hI hC d
  have hEnd (p : Horizon (H : ℝ)) (n : ℕ) : NativeProbeZero ν W (fun y ↦ y p ^ n) := by
    have h := nativeProfile_four_probe_low_slot_clock_zero (τ := Measure.dirac ())
      G h16 hα hκ hT R hRi hH a b c hab hbc hsep
      (fun (_ : Unit) (_ : Unit) ↦ p) (fun _ ↦ measurable_const) (List.replicate n ())
      (by decide) (fun _ ↦ 1) measurable_const 1 (fun _ ↦ by simp)
    simpa only [repeat_slot_power, one_mul, integral_dirac] using h
  have hBulk (n : ℕ) : NativeProbeZero ν W (fun y ↦ nativeProfileReadoutPower y n) := by
    let : IsFiniteMeasure (vertexTimeMeasure H .trace) := Call44.vertex_time_finite H .trace
    have h := nativeProfile_four_probe_low_slot_clock_zero (τ := vertexTimeMeasure H .trace)
      G h16 hα hκ hT R hRi hH a b c hab hbc hsep
      (fun (_ : Unit) (t : Horizon (H : ℝ)) ↦ t) (fun _ ↦ measurable_id) (List.replicate n ())
      (by decide) (fun _ ↦ 1) measurable_const 1 (fun _ ↦ by simp)
    simpa only [repeat_slot_power, one_mul, nativeProfileReadoutPower] using h
  let e0 : Horizon (H : ℝ) := ⟨0, le_rfl, H.coe_nonneg⟩
  let eH : Horizon (H : ℝ) := ⟨H, H.coe_nonneg, le_rfl⟩
  let v := nativeProfileDarkVariance α κ T
  have h2 := (hEnd e0 2).add (hEnd eH 2)
  have h4 := (hEnd e0 4).add (hEnd eH 4)
  have hT0 := ((hconst (1/(2 * α) + (H : ℝ)/2)).add
    (h2.const_mul (-(1/(4 * 16 * T))))).add ((hBulk 2).const_mul (-α/(2 * 16 * T)))
  have hU0 := ((((hconst (3 * v/(2 * α) + 3 * T/(4 * 16 * α ^ 2) + 3 * v * (H : ℝ)/2)).add
    (h4.const_mul (-(1/(8 * T * 16 ^ 3))))).add (h2.const_mul (-(3 * v/(4 * T * 16))))).add
    ((hBulk 2).const_mul (3/(2 * 16 ^ 2)-3 * α * v/(2 * T * 16)))).add
    ((hBulk 4).const_mul (-α/(2 * T * 16 ^ 3)))
  constructor
  · convert hT0 using 2
    unfold nativeProfileTrapScoreOnPath nativeProfileTrapScore e0 eH
    ring
  · convert hU0 using 2
    unfold nativeProfileE1Score e0 eH v
    dsimp only
    ring

end C173.Call47
