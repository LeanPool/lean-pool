/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeOffDiagonalRootMoments
public import LeanPool.C173.C173JointHilbertContinuity
public import LeanPool.C173.C173ObservedStrongFirst
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! # Joint strong L² continuity of the actual mixed native root coefficients -/
@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal BigOperators Topology

namespace C173.Call47
open Pathwise RootDensity Call46
open Call45 (stiffnessShiftSize)

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}

omit [Fintype ι] in
private theorem measurable_state_interval {H : ℝ} (hH : 0 ≤ H)
    {f : (ι → ℝ) → ℝ} (hf : Continuous f) :
    Measurable (fun p : StatePath ι H ↦ ∫ t in 0..H, f (extendPath hH p t)) := by
  have hproj : Continuous (projIcc 0 H hH) := continuous_projIcc
  have hj : Continuous (fun z : StatePath ι H × ℝ ↦ f (extendPath hH z.1 z.2)) :=
    hf.comp (continuous_eval.comp (continuous_fst.prodMk (hproj.comp continuous_snd)))
  have hm := hj.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 H))
  simpa only [intervalIntegral.integral_of_le hH] using hm.measurable

private theorem measurable_linearScore {H : ℝ} (hH : 0 ≤ H)
    (K₀ K D : ι → ι → ℝ) (T u du : ℝ) :
    Measurable (fun p : StatePath ι H ↦
      mixedActionLinearScore K₀ K D T u du H (extendPath hH p)) := by
  have hW : Continuous (quarticPotential (fun _ : ι ↦ du) 0 D) := by
    unfold quarticPotential
    fun_prop
  have he (t : ℝ) : Continuous (fun p : StatePath ι H ↦ extendPath hH p t) :=
    continuous_eval_const (projIcc 0 H hH t)
  have hMass : Continuous (radiusSq : (ι → ℝ) → ℝ) := by unfold radiusSq; fun_prop
  have hProd : Continuous (fun x : ι → ℝ ↦ ∑ i, mixedDirectionalForce D du x i *
      (quarticForce K₀ 0 0 x i + extraForce K₀ K u x i)) := by
    unfold mixedDirectionalForce quarticForce extraForce Call33.deltaForce
    fun_prop
  exact (((((hW.comp (he 0)).measurable.add (hW.comp (he H)).measurable).neg.div_const
      (2 * T)).add measurable_const).add ((measurable_state_interval hH hMass).const_mul (3
        * du/2))).sub
      ((measurable_state_interval hH hProd).div_const (2 * T))

variable [DecidableEq ι] (G : SimpleGraph ι) [DecidableRel G.Adj]

private theorem measurable_nativeGraphPathMixedScore {H : ℝ} (hH : 0 ≤ H)
    (K₀ : ι → ι → ℝ) (T : ℝ) (θ : NativeGraphParams) (w : List NativeGraphParams) :
    Measurable (fun p : StatePath ι H ↦ nativeGraphPathMixedScore G hH p K₀ T w θ) := by
  have hS (v : NativeGraphParams) :
      Measurable (fun p : StatePath ι H ↦ nativeGraphActionSlope G hH p K₀ T θ v) :=
    measurable_linearScore hH K₀ (harmonicGraphMatrix G θ.1 θ.2.1)
      (harmonicGraphMatrix G v.1 v.2.1) T θ.2.2 v.2.2
  have hC (v w : NativeGraphParams) :
      Measurable (fun p : StatePath ι H ↦ nativeGraphActionCross G hH p T v w) := by
    have hf : Continuous (fun x : ι → ℝ ↦ ∑ i,
        mixedDirectionalForce (harmonicGraphMatrix G v.1 v.2.1) v.2.2 x i *
        mixedDirectionalForce (harmonicGraphMatrix G w.1 w.2.1) w.2.2 x i) := by
      unfold mixedDirectionalForce
      fun_prop
    exact (measurable_state_interval hH hf).neg.div_const (2 * T)
  have hEval (e : NativeMixedScorePoly) : Measurable (fun p : StatePath ι H ↦
      e.eval (nativeGraphActionSlope G hH p K₀ T θ) (nativeGraphActionCross G hH p T)
        (fun j ↦ nativeGraphPartitionRatio G T j θ)) := by
    induction e with
    | coeff _ | ratio _ => exact measurable_const
    | slope v => exact hS v
    | cross v w => exact hC v w
    | neg _ he => exact he.neg
    | add _ _ he hf => exact he.add hf
    | mul _ _ he hf => exact he.mul hf
  exact hEval (NativeMixedScorePoly.score w)

private theorem measurable_nativeGraphPathDensity {H : ℝ} (hH : 0 ≤ H)
    (K₀ : ι → ι → ℝ) (T : ℝ) (θ : NativeGraphParams) :
    Measurable (fun p : StatePath ι H ↦ nativeGraphPathDensity G hH p K₀ T θ) :=
  ((Real.continuous_exp.comp (continuous_mixedFullAction hH K₀
    (harmonicGraphMatrix G θ.1 θ.2.1) T θ.2.2)).const_mul
    (gibbsNormalizer 0 0 K₀ T/gibbsNormalizer (fun _ ↦ θ.2.2) 0
      (harmonicGraphMatrix G θ.1 θ.2.1) T)).measurable

/-- The actual mixed observed root coefficients are jointly continuous
in (L^2) throughout the original compact physical chart. Along any
physical affine segment, the strong derivative of a coefficient
inserts the actual new direction, without replacing the reference law.
Outside the chart the representatives are set to zero only to state
relative derivatives of total Lean functions. -/
theorem nativeGraphConditionalMixedRootJet_strong_joint [IsProbabilityMeasure P]
    {α κ T amin U ρmax : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (hmin : 0 < amin) (hU : 0 ≤ U) (hρmax : 0 ≤ ρmax)
    {H : ℝ≥0} (hH : 0 < H) {s : Set NativeGraphParams}
    (hsk : IsCompact s) (hsn : s.Nonempty)
    (hBox : ∀ θ ∈ s, amin ≤ θ.1 ∧ 0 ≤ θ.2.1 ∧ 0 ≤ θ.2.2 ∧ θ.2.2 ≤ U)
    (hNear : ∀ θ ∈ s, stiffnessShiftSize (harmonicGraphMatrix G α κ)
      (harmonicGraphMatrix G θ.1 θ.2.1) ≤ ρmax)
    (hMoment : 2 * (((ρmax + 2 * absEntries (harmonicGraphMatrix G α κ) * ρmax + ρmax ^
      2) / (4 * T)) *
      ((H : ℝ) + 2)) < α / (2 * T))
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) :
    let K₀ := harmonicGraphMatrix G α κ
    let μ := P.map (path.stateSegment H)
    let _ : IsFiniteMeasure μ := Measure.isFiniteMeasure_map P _
    let obs : StatePath ι H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
    let ν := μ.map obs
    let Q (w : List NativeGraphParams) (θ : NativeGraphParams) (y : C(Horizon H, ℝ)) : ℝ := by
      classical
      exact if θ ∈ s then nativeGraphConditionalMixedRootJet G H.coe_nonneg μ K₀ T w θ y else 0
    ∃ hQ : ∀ w θ, MemLp (Q w θ) 2 ν,
      (∀ w, ContinuousOn (fun θ ↦ (hQ w θ).toLp (Q w θ)) s) ∧
      ∀ (w : List NativeGraphParams) (a v : NativeGraphParams) (q : Set ℝ), Convex ℝ q →
        (∀ t ∈ q, a + t • v ∈ s) → ∀ t ∈ q,
        HasDerivWithinAt (fun z : ℝ ↦ (hQ w (a + z • v)).toLp (Q w (a + z • v)))
          ((hQ (v::w) (a + t • v)).toLp (Q (v::w) (a + t • v))) q t := by
  classical
  let K₀ := harmonicGraphMatrix G α κ
  let μ := P.map (path.stateSegment H)
  let : IsFiniteMeasure μ := Measure.isFiniteMeasure_map P _
  let obs : StatePath ι H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
  let η := condDistrib id obs μ
  let ν := μ.map obs
  let R (θ : NativeGraphParams) (p : StatePath ι H) := nativeGraphPathDensity G H.coe_nonneg
    p K₀ T θ
  let J (w : List NativeGraphParams) (θ : NativeGraphParams) (p : StatePath ι H) :=
    nativeGraphPathMixedScore G H.coe_nonneg p K₀ T w θ
  let r := nativeGraphConditionalMixedJet G H.coe_nonneg μ K₀ T
  let A := nativeGraphConditionalMixedRootJet G H.coe_nonneg μ K₀ T
  let Q (w : List NativeGraphParams) (θ : NativeGraphParams) (y : C(Horizon H, ℝ)) :=
    if θ ∈ s then A w θ y else 0
  let b := (ρmax + 2 * absEntries K₀ * ρmax + ρmax ^ 2)/(4 * T)
  let W (p : StatePath ι H) := 1 + physicalEnergyPower H 3 p
  have hWm : Measurable W := measurable_const.add (measurable_physicalEnergyPower H 3)
  have hW (p : StatePath ι H) : 1 ≤ W p := by
    have hr (v : ι → ℝ) : 0 ≤ radiusSq v := sum_nonneg (fun _ _ ↦ sq_nonneg _)
    unfold W physicalEnergyPower
    exact le_add_of_nonneg_right (add_nonneg (add_nonneg (pow_nonneg (hr _) _) (pow_nonneg
      (hr _) _))
      (intervalIntegral.integral_nonneg H.coe_nonneg (fun _ _ ↦ pow_nonneg (hr _) _)))
  obtain ⟨c, _, hClock⟩ := nativeGraphPathDensity_joint_clock_envelope G hα hκ hT hmin hU hρmax
    hH hsk hsn hBox hNear hMoment path hind
  let E (n : ℕ) (p : StatePath ι H) := c * (Real.exp (b * physicalEnergyPower H 1 p) * (W p) ^ n)
  let m (n : ℕ) (y : C(Horizon H, ℝ)) := ∫ p, E n p ∂η y
  have hEm (n : ℕ) : Measurable (E n) := (hClock n).1
  have hEi (n : ℕ) : Integrable (E n) μ := (hClock n).2.1
  have hGe (w : List NativeGraphParams) := nativeGraphPathMixedScore_compact_growth G K₀ hT hmin H
    w hsk hsn (fun θ hθ ↦ ⟨(hBox θ hθ).1, (hBox θ hθ).2.1, (hBox θ hθ).2.2.1⟩)
  choose C hC hGrowth using hGe
  let : CompleteSpace (StatePath ι H) :=
    (ContinuousMap.isometryEquivBoundedOfCompact (Horizon H) (ι → ℝ)).completeSpace
  let : PolishSpace (StatePath ι H) := inferInstance
  have hobs : Measurable obs := (ContinuousMap.continuous_postcomp unweightedReadout).measurable
  have hmI (n : ℕ) : Integrable (m n) ν := integrable_observed_root_majorant μ (E n) (hEm n) (hEi n)
  have hCond : ∀ᵐ y ∂ν, ∀ k : ℕ, Integrable (E k) (η y) := by
    rw [ae_all_iff]
    intro k
    have hp : Integrable (fun z : C(Horizon H, ℝ) × StatePath ι H ↦ E k z.2)
        (μ.map (fun p ↦ (obs p, id p))) :=
      (integrable_map_measure ((hEm k).comp measurable_snd).aestronglyMeasurable
        (hobs.prodMk measurable_id).aemeasurable).2 (hEi k)
    exact ((hp.aestronglyMeasurable.ae_integrable_condDistrib_map_iff
      hobs.aemeasurable aemeasurable_id).2 hp).1
  have hPos (θ : NativeGraphParams) (hθ : θ ∈ s) (p : StatePath ι H) : 0 < R θ p :=
    ((hClock 0).2.2 θ hθ p).1
  have hm₀ (n : ℕ) (y : C(Horizon H, ℝ)) : 0 ≤ m n y := by
    obtain ⟨t, ht⟩ := hsn
    apply integral_nonneg
    intro p
    exact (mul_nonneg (hPos t ht p).le (pow_nonneg (le_trans zero_le_one (hW p)) _)).trans
      ((hClock n).2.2 t ht p).2
  have hIRW (n : ℕ) (θ : NativeGraphParams) (hθ : θ ∈ s) (y : C(Horizon H, ℝ))
      (hy : ∀ k, Integrable (E k) (η y)) : Integrable (fun p ↦ R θ p * (W p) ^ n) (η y) :=
    (hy n).mono' ((measurable_nativeGraphPathDensity G H.coe_nonneg K₀ T θ).mul
      (hWm.pow_const n)).aestronglyMeasurable (Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hPos θ hθ p).le (pow_nonneg
          (le_trans zero_le_one (hW p)) _))]
        exact ((hClock n).2.2 θ hθ p).2)
  have hRnil (θ : NativeGraphParams) (y : C(Horizon H, ℝ)) : r [] θ y = ∫ p, R θ p ∂η y := by
    unfold r nativeGraphConditionalMixedJet
    change (∫ p, R θ p * (1 : ℝ) ∂η y) = _
    simp only [mul_one]
  have hRaw := nativeGraphConditionalMixedJet_joint G hα hκ hT hmin hU hρmax
    hH hsk hsn hBox hNear hMoment path hind
  have hRoot := nativeGraphConditionalMixedRootJet_joint G hα hκ hT hmin hU hρmax
    hH hsk hsn hBox hNear hMoment path hind
  have hpointwise (w : List NativeGraphParams) (θ : NativeGraphParams)
      (y : C(Horizon H, ℝ)) (hθ : θ ∈ s) : Q w θ y = A w θ y := ite_eq_left hθ
  have hSq (w : List NativeGraphParams) : ∃ B ≥ 0, ∀ᵐ y ∂ν, ∀ θ ∈ s,
      (Q w θ y) ^ 2 ≤ B * m (2 * w.length) y := by
    cases w with
    | nil =>
      refine ⟨1, zero_le_one, ?_⟩
      filter_upwards [hCond, hRaw] with y hy hraw
      intro θ hθ
      have hp : 0 ≤ r [] θ y := (hraw.1 θ hθ).le
      have hi : Integrable (R θ) (η y) := by simpa only [pow_zero, mul_one] using hIRW 0 θ hθ y hy
      have hmono : (∫ p, R θ p ∂η y) ≤ m 0 y :=
        integral_mono hi (hy 0) (fun p ↦ by
          have hh : R θ p * (W p) ^ 0 ≤ E 0 p := ((hClock 0).2.2 θ hθ p).2
          simpa only [pow_zero, mul_one] using hh)
      have hQA : Q [] θ y = √(r [] θ y) := (hpointwise [] θ y hθ).trans
        (nativeGraphConditionalMixedRootJet_nil G H.coe_nonneg μ K₀ T θ y)
      rw [hQA, Real.sq_sqrt hp, hRnil, List.length_nil, Nat.mul_zero, one_mul]
      exact hmono
    | cons v w =>
      obtain ⟨B, hB, hBnd⟩ := sq_offDiagonalRootScore_le_weighted_fibre_moment (v::w)
        (by simp only [List.length_cons, Nat.zero_lt_succ]) C hC
      refine ⟨B, hB, ?_⟩
      filter_upwards [hCond, hRaw] with y hy hraw
      intro θ hθ
      have hi : Integrable (R θ) (η y) := by simpa only [pow_zero, mul_one] using hIRW 0 θ hθ y hy
      have hp : 0 < ∫ p, R θ p ∂η y := hRnil θ y ▸ hraw.1 θ hθ
      have hj := hBnd (η y) (R θ) W (fun w ↦ J w θ)
        (measurable_nativeGraphPathDensity G H.coe_nonneg K₀ T θ) hWm hW
        (fun p ↦ (hPos θ hθ p).le) hi hp (hIRW _ θ hθ y hy)
        (fun w _ ↦ measurable_nativeGraphPathMixedScore G H.coe_nonneg K₀ T θ w)
        (fun w _ ↦ hGrowth w θ hθ)
      have hmono : (∫ p, R θ p * (W p) ^ (2 * (v::w).length) ∂η y) ≤ m (2 * (v::w).length) y :=
        integral_mono (hIRW _ θ hθ y hy) (hy _) (fun p ↦ ((hClock _).2.2 θ hθ p).2)
      have hj' := hj.trans (mul_le_mul_of_nonneg_left hmono hB)
      change (√(∫ p, R θ p ∂η y) * (NativeMixedScorePoly.observedScore (v::w)).eval (fun _ ↦ 0)
        (fun _ _ ↦ 0) (fun j ↦ r j θ y/(∫ p, R θ p ∂η y))) ^ 2 ≤ _ at hj'
      rw [hpointwise (v::w) θ y hθ]
      change (√(r [] θ y) * (NativeMixedScorePoly.observedScore (v::w)).eval (fun _ ↦ 0)
        (fun _ _ ↦ 0) (fun j ↦ r j θ y/r [] θ y)) ^ 2 ≤ _
      rw [hRnil]
      exact hj'
  choose B hB hSq' using hSq
  have hQm (w : List NativeGraphParams) (θ : NativeGraphParams) : Measurable (Q w θ) := by
    by_cases ht : θ ∈ s
    · simpa only [Q, ite_eq_left ht] using
        measurable_nativeGraphConditionalMixedRootJet G H.coe_nonneg μ K₀ T w θ
    · simpa only [Q, ite_eq_right ht] using (measurable_const (a := (0 : ℝ)))
  have hQ (w : List NativeGraphParams) (θ : NativeGraphParams) : MemLp (Q w θ) 2 ν := by
    by_cases ht : θ ∈ s
    · apply (memLp_two_iff_integrable_sq (hQm w θ).aestronglyMeasurable).2
      refine ((hmI (2 * w.length)).const_mul (B w)).mono' ((hQm w θ).pow_const
        2).aestronglyMeasurable ?_
      filter_upwards [hSq' w] with y hy
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hy θ ht
    · simpa only [Q, ite_eq_right ht] using (MemLp.zero' (μ := ν) (p := 2) (ε := ℝ))
  refine ⟨hQ, ?_, ?_⟩
  · intro w
    apply continuousOn_toL2_of_joint_dominated_sq (hQ w) ((hmI (2 * w.length)).const_mul (B w))
    filter_upwards [hRoot, hSq' w] with y hy hy'
    have hh : ContinuousOn (fun θ ↦ A w θ y) s := hy.1 w
    exact ⟨hh.congr (fun θ hθ ↦ hpointwise w θ y hθ), hy'⟩
  · intro w a v q hq hLine t ht
    let k := 2 * (v::w).length
    let D (y : C(Horizon H, ℝ)) := √(B (v::w) * m k y)
    have hBM (y : C(Horizon H, ℝ)) : 0 ≤ B (v::w) * m k y := mul_nonneg (hB _) (hm₀ _ _)
    have hDom : Integrable (fun y ↦ (2 * D y) ^ 2) ν := by
      have hEq : (fun y ↦ (2 * D y) ^ 2) = fun y ↦ 4 * (B (v::w) * m k y) := by
        funext y
        unfold D
        rw [mul_pow, Real.sq_sqrt (hBM y)]
        norm_num
      rw [hEq]
      exact ((hmI k).const_mul (B (v::w))).const_mul 4
    apply hasDerivWithinAt_toL2_of_derivative_majorant hq ht
      (fun z ↦ hQ w (a + z • v)) (hQ (v::w) (a + t • v)) hDom
    filter_upwards [hRoot, hSq' (v::w)] with y hy hy'
    intro z hz
    have hd : HasDerivWithinAt (fun u ↦ A w (a + u • v) y) (A (v::w) (a + z • v) y) q z :=
      hy.2 w a v q hq hLine z hz
    refine ⟨?_, ?_⟩
    · change HasDerivWithinAt (fun u ↦ Q w (a + u • v) y) (Q (v::w) (a + z • v) y) q z
      rw [hpointwise (v::w) (a + z • v) y (hLine z hz)]
      exact hd.congr (fun u hu ↦ hpointwise w (a + u • v) y (hLine u hu))
        (hpointwise w (a + z • v) y (hLine z hz))
    · rw [Real.norm_eq_abs]
      have hh := hy' (a + z • v) (hLine z hz)
      have hD : D y ^ 2 = B (v::w) * m k y := Real.sq_sqrt (hBM y)
      have hD₀ : 0 ≤ D y := Real.sqrt_nonneg _
      nlinarith only [hh, hD, hD₀, sq_abs (Q (v::w) (a + z • v) y), abs_nonneg (Q (v::w) (a
        + z • v) y)]

end C173.Call47
