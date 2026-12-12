/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173Call45NativeMixedGridMoment
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # Exact finite native mixed input and the target Euler readout -/
@[expose] public section
noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators

namespace C173.Call46
open Call30 (nativeInitialWeight)
open Call33 (mixedStoppedHeight)
open Call45 (mixedGridDensity)
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
variable {P : Measure Ω} {K₀ : ι → ι → ℝ} {T : ℝ}

/-- The corrected original noise increment, with the strict predictable
mixed height at the actual native state. -/
def mixedCorrectedIncrement (path : GibbsQuarticPath P K₀ 0 0 T)
    (K : ι → ι → ℝ) (u R τ : ℝ) (t : ℕ → ℝ≥0) (j : ℕ) (w : Ω) : ι → ℝ :=
  Call01.correct (t (j + 1)-t j)
    (mixedStoppedHeight path K u R τ (t j) (t j).coe_nonneg w)
    (Call01.rawIncrement path (t j) (t (j + 1)) w)

/-- Zero is the actual initial draw and (j+1) is the corrected increment
of cell (j). The Gaussian coordinates use the original grid widths. -/
def nativeInputArray (path : GibbsQuarticPath P K₀ 0 0 T)
    (K : ι → ι → ℝ) (u R τ : ℝ) (t : ℕ → ℝ≥0) (n : ℕ) (w : Ω) :
    Fin (n + 1) → (ι → ℝ) :=
  Fin.cases (path.state 0 w) (fun j ↦ mixedCorrectedIncrement path K u R τ t j w)

/-- The canonical initial-and-increment product factors: actual target Gibbs
at index zero, and exact centered vector Gaussians at the remaining indices. -/
def targetInputFactors (K : ι → ι → ℝ) (u T : ℝ) (t : ℕ → ℝ≥0) (n : ℕ)
    (i : Fin (n + 1)) : Measure (ι → ℝ) :=
  Fin.cases (gibbsMeasure (fun _ ↦ u) 0 K T)
    (fun j : Fin n ↦ Call01.γ ι (t (j.val + 1)-t j.val)) i

/-- The path-corrected finite array is a.e. measurable under the original
reference measure, and hence under any of its absolutely continuous tilts. -/
theorem native_input_array_aemeasurable (path : GibbsQuarticPath P K₀ 0 0 T)
    (K : ι → ι → ℝ) (u R τ : ℝ) (t : ℕ → ℝ≥0) (n : ℕ) :
    AEMeasurable (nativeInputArray path K u R τ t n) P := by
  refine aemeasurable_pi_iff.mpr fun j ↦ ?_
  refine Fin.cases ?_ (fun j ↦ ?_) j
  · simpa only [nativeInputArray, Fin.cases_zero] using (path.state_measurable 0
    le_rfl).aemeasurable
  · simp only [nativeInputArray, Fin.cases_succ]
    refine aemeasurable_pi_iff.mpr fun i ↦ ?_
    have hH : Measurable (fun w ↦ mixedStoppedHeight path K u R τ (t j) (t j).coe_nonneg w i) :=
      (measurable_pi_apply i).comp
        ((Call33.measurable_mixedStoppedHeight path K (t j).coe_nonneg).mono
          (path.past_le _ (t j).coe_nonneg) le_rfl)
    have hB (l : ℕ) : AEMeasurable (path.noise i (t l)) P :=
      ((path.brownian i).hasLaw_eval (t l)).aemeasurable
    exact ((hB (j + 1)).sub (hB j)).sub (aemeasurable_const.mul hH.aemeasurable)

omit [Fintype ι] [MeasurableSpace Ω] in
private theorem mem_gridEvent_iff {A : Set Ω} {v : ℕ → ℝ≥0}
    {a Y : ℕ → Ω → (ι → ℝ)} {B : ℕ → Set (ι → ℝ)} (w : Ω) (n : ℕ) :
    w ∈ Call01.gridEvent A v a Y B n ↔
      w ∈ A ∧ ∀ j<n, Call01.correct (v j) (a j w) (Y j w) ∈ B j := by
  induction n with
  | zero => simp [Call01.gridEvent]
  | succ n ih =>
    simp only [Call01.gridEvent, Set.mem_inter_iff, Set.mem_preimage, ih]
    constructor
    · rintro ⟨⟨ha, hlt⟩, heq⟩
      refine ⟨ha, fun j hj ↦ ?_⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
      · exact hlt j hj'
      · exact heq
    · rintro ⟨ha, hall⟩
      exact ⟨⟨ha, fun j hj ↦ hall j (hj.trans (Nat.lt_succ_self n))⟩, hall n (Nat.lt_succ_self n)⟩

/-- The finite rectangle identity gives the full product law, with the
initial and increment marginals seated under their original measures. -/
theorem finite_input_product_of_rectangles {Q Q₀ : Measure Ω} {μ₀ : Measure (ι → ℝ)}
    [IsProbabilityMeasure μ₀] (S₀ : Ω → (ι → ℝ)) (hS₀ : Measurable S₀) (hInit : Q₀.map S₀ = μ₀)
    (v : ℕ → ℝ≥0) (a Y : ℕ → Ω → (ι → ℝ)) (n : ℕ)
    (hX : AEMeasurable (fun w ↦ Fin.cases (motive := fun _ : Fin (n + 1) ↦ ι → ℝ) (S₀ w)
      (fun j : Fin n ↦ Call01.correct (v j) (a j w) (Y j w))) Q)
    (hRect : ∀ (C : Set (ι → ℝ)) (B : ℕ → Set (ι → ℝ)), MeasurableSet C →
      (∀ j, MeasurableSet (B j)) →
      Q (Call01.gridEvent (S₀ ⁻¹' C) v a Y B n) =
        Q₀ (S₀ ⁻¹' C) * ∏ j ∈ range n, Call01.γ ι (v j) (B j)) :
    HasLaw (fun w ↦ Fin.cases (motive := fun _ : Fin (n + 1) ↦ ι → ℝ) (S₀ w) (fun j : Fin n
      ↦ Call01.correct (v j) (a j w) (Y j w)))
      (Measure.pi (fun i : Fin (n + 1) ↦ Fin.cases (motive := fun _ : Fin (n + 1) ↦ Measure
        (ι → ℝ)) μ₀ (fun j ↦ Call01.γ ι (v j)) i)) Q := by
  classical
  let X (w : Ω) := Fin.cases (motive := fun _ : Fin (n + 1) ↦ ι → ℝ) (S₀ w) (fun j : Fin n ↦
    Call01.correct (v j) (a j w) (Y j w))
  let μ (i : Fin (n + 1)) := Fin.cases (motive := fun _ : Fin (n + 1) ↦ Measure (ι → ℝ)) μ₀
    (fun j ↦ Call01.γ ι (v j)) i
  let : ∀ i : Fin (n + 1), IsProbabilityMeasure (μ i) := by
    intro i
    refine Fin.cases (motive := fun j ↦ IsProbabilityMeasure (μ j)) ?_ (fun j ↦ ?_) i
    · change IsProbabilityMeasure μ₀
      infer_instance
    · change IsProbabilityMeasure (Call01.γ ι (v j))
      infer_instance
  refine ⟨hX, (Measure.pi_eq (μ := μ) (μ' := Q.map X) ?_).symm⟩
  intro S hS
  let B (j : ℕ) : Set (ι → ℝ) := if hj : j < n then S (Fin.succ ⟨j, hj⟩) else univ
  have hB (j : ℕ) : MeasurableSet (B j) := by
    by_cases hj : j < n
    · simpa only [B, dite_eq_left hj] using hS (Fin.succ ⟨j, hj⟩)
    · simp [B, hj]
  have hpre : X ⁻¹' Set.pi univ S = Call01.gridEvent (S₀ ⁻¹' S 0) v a Y B n := by
    ext w
    change (∀ i ∈ (Set.univ : Set (Fin (n + 1))), X w i ∈ S i) ↔
      w ∈ Call01.gridEvent (S₀ ⁻¹' S 0) v a Y B n
    rw [mem_gridEvent_iff]
    constructor
    · intro h
      refine ⟨h 0 (Set.mem_univ 0), fun j hj ↦ ?_⟩
      have hh := h (Fin.succ ⟨j, hj⟩) (Set.mem_univ _)
      change Call01.correct (v j) (a j w) (Y j w) ∈ S (Fin.succ ⟨j, hj⟩) at hh
      simpa only [B, dite_eq_left hj] using hh
    · rintro ⟨h₀, h⟩ i _
      refine Fin.cases (motive := fun i ↦ X w i ∈ S i) h₀ (fun j ↦ ?_) i
      change Call01.correct (v j) (a j w) (Y j w) ∈ S j.succ
      simpa only [B, dite_eq_left j.isLt] using h j j.isLt
  rw [Measure.map_apply_of_aemeasurable hX (MeasurableSet.pi countable_univ (fun j _ ↦ hS j)), hpre,
    hRect _ B (hS 0) hB]
  have hi : Q₀ (S₀ ⁻¹' S 0) = μ 0 (S 0) := by
    change _ = μ₀ (S 0)
    rw [← hInit, Measure.map_apply hS₀ (hS 0)]
  rw [hi, Fin.prod_univ_succ, Finset.prod_fin_eq_prod_range]
  apply congrArg (fun z ↦ μ 0 (S 0) * z)
  apply prod_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  simp [B, hj', μ]

/-- The original tilted native grid has the exact product law of the
target Gibbs initial draw and independent physical-size Gaussian cells.
This is equality of the full finite input-array laws, not just cylinders. -/
theorem native_mixed_input_array_law (path : GibbsQuarticPath P K₀ 0 0 T)
    (K : ι → ι → ℝ) (hT : 0 < T) (u R τ : ℝ)
    {t : ℕ → ℝ≥0} (ht : StrictMono t) (ht0 : t 0 = 0) (n : ℕ)
    (hStart : P.withDensity (nativeInitialWeight path K u) univ = 1)
    (hInit : (P.withDensity (nativeInitialWeight path K u)).map (path.state 0) =
      gibbsMeasure (fun _ ↦ u) 0 K T) :
    HasLaw (nativeInputArray path K u R τ t n)
      (Measure.pi (targetInputFactors K u T t n))
      (P.withDensity (mixedGridDensity path K u R τ t n)) := by
  have hμ0 : IsProbabilityMeasure (gibbsMeasure (fun _ : ι ↦ u) 0 K T) := by
    constructor
    rw [← hInit, Measure.map_apply (path.state_measurable 0 le_rfl) MeasurableSet.univ,
      Set.preimage_univ]
    exact hStart
  let : IsProbabilityMeasure (gibbsMeasure (fun _ : ι ↦ u) 0 K T) := hμ0
  apply finite_input_product_of_rectangles (path.state 0) (path.state_measurable 0 le_rfl) hInit
    (fun j ↦ t (j + 1)-t j) (fun j ↦ mixedStoppedHeight path K u R τ (t j) (t j).coe_nonneg)
    (fun j ↦ Call01.rawIncrement path (t j) (t (j + 1))) n
    ((native_input_array_aemeasurable path K u R τ t n).mono_ac
      (withDensity_absolutelyContinuous _ _))
  intro C B hC hB
  have hA : MeasurableSet[path.past (t 0)] ((path.state 0) ⁻¹' C) := by
    rw [show (t 0 : ℝ) = 0 by exact_mod_cast ht0]
    exact (path.adapted 0 le_rfl) hC
  exact (Call45.native_mixed_grid_rectangles path K hT u R τ ht ht0 n hStart).2 _ B hA hB

/-- Uncorrected actual target input array, from the true target Gibbs
initial path and its own noise, with no assumed independence outside the
native past/future increment theorem. -/
def targetRawInputArray {u : ℝ} (target : GibbsQuarticPath P K₀ (fun _ ↦ u) 0 T)
    (t : ℕ → ℝ≥0) (n : ℕ) (w : Ω) : Fin (n + 1) → (ι → ℝ) :=
  Fin.cases (target.state 0 w)
    (fun j : Fin n ↦ Call01.rawIncrement target (t j.val) (t (j.val + 1)) w)

/-- The actual target realization has the same grid-input product as the
corrected original native array. -/
theorem native_target_raw_input_law [IsProbabilityMeasure P] (K : ι → ι → ℝ)
    (u : ℝ) (target : GibbsQuarticPath P K (fun _ ↦ u) 0 T)
    (hT : 0 < T) {t : ℕ → ℝ≥0} (ht : StrictMono t) (ht0 : t 0 = 0) (n : ℕ) :
    HasLaw (targetRawInputArray target t n) (Measure.pi (targetInputFactors K u T t n)) P := by
  let v (j : ℕ) := t (j + 1)-t j
  let Z (j : ℕ) := Call01.rawIncrement target (t j) (t (j + 1))
  let a : ℕ → Ω → (ι → ℝ) := fun _ _ ↦ 0
  have hCorr (j : ℕ) (w : Ω) : Call01.correct (v j) (a j w) (Z j w) = Z j w := by
    funext i
    simp only [Call01.correct, a, Pi.zero_apply, mul_zero, sub_zero]
  let : IsProbabilityMeasure (gibbsMeasure (fun _ : ι ↦ u) 0 K T) :=
    target.state_initial.isProbabilityMeasure_iff.mp inferInstance
  have hX : AEMeasurable (targetRawInputArray target t n) P := by
    refine aemeasurable_pi_iff.mpr fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i
    · simpa only [targetRawInputArray, Fin.cases_zero] using (target.state_measurable 0
      le_rfl).aemeasurable
    · simp only [targetRawInputArray, Fin.cases_succ]
      refine aemeasurable_pi_iff.mpr fun l ↦ ?_
      exact (((target.brownian l).hasLaw_eval (t (j.val + 1))).aemeasurable).sub
        (((target.brownian l).hasLaw_eval (t j.val)).aemeasurable)
  have hEq : (fun w ↦ Fin.cases (motive := fun _ : Fin (n + 1) ↦ ι → ℝ) (target.state 0 w)
      (fun j : Fin n ↦ Call01.correct (v j) (a j w) (Z j w))) = targetRawInputArray target t n := by
    funext w j
    refine Fin.cases rfl (fun j ↦ ?_) j
    exact hCorr j w
  have hWeight (j : ℕ) (w : Ω) : Call01.weight (v j) (a j w) (Z j w) = 1 := by
    simp only [Call01.weight, a, Pi.zero_apply, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0),
      mul_zero, zero_div, sub_zero, Real.exp_zero, ENNReal.ofReal_one, prod_const_one]
  have hGrid (m : ℕ) (w : Ω) : Call01.gridWeight (fun _ ↦ (1 : ℝ≥0∞)) v a Z m w = 1 := by
    induction m with
    | zero => rfl
    | succ m ih => simp only [Call01.gridWeight, ih, hWeight, mul_one]
  have hρ : P.withDensity (fun _ ↦ (1 : ℝ≥0∞)) = P := by rw [withDensity_const, one_smul]
  have hNorm : P.withDensity (fun _ ↦ (1 : ℝ≥0∞)) univ = 1 := by rw [hρ, measure_univ]
  have hRect := (Call01.native_grid_rectangles target hT ht
    (show Measurable[target.past (t 0)] (fun _ ↦ (1 : ℝ≥0∞)) from measurable_const)
    hNorm (show ∀ j, Measurable[target.past (t j)] (a j) from fun _ ↦ measurable_const) n).2
  rw [show Call01.gridWeight (fun _ ↦ (1 : ℝ≥0∞)) v a Z n = fun _ ↦ 1 from funext (hGrid n),
    hρ] at hRect
  rw [← hEq]
  apply finite_input_product_of_rectangles (target.state 0) (target.state_measurable 0 le_rfl)
    target.state_initial.map_eq v a Z n (hEq.symm ▸ hX)
  intro C B hC hB
  have hp : MeasurableSet[target.past (t 0)] ((target.state 0) ⁻¹' C) := by
    rw [show (t 0 : ℝ) = 0 by exact_mod_cast ht0]
    exact (target.adapted 0 le_rfl) hC
  exact hRect _ B hp hB

/-- One Euler step of the original target quartic drift with physical
single-site noise; no replacement of the target stiffness or observation. -/
def targetEulerStep (K : ι → ι → ℝ) (u T dt : ℝ) (x z : ι → ℝ) : ι → ℝ :=
  fun i ↦ x i + Real.sqrt (2 * T) * z i - dt * quarticForce K (fun _ ↦ u) 0 x i

/-- The finite target Euler reconstruction from an initial value and
successive unscaled noise increments. -/
def targetEuler (K : ι → ι → ℝ) (u T : ℝ) (v : ℕ → ℝ≥0)
    (x : ι → ℝ) (z : ℕ → ι → ℝ) : ℕ → ι → ℝ
  | 0 => x
  | j + 1 => targetEulerStep K u T (v j) (targetEuler K u T v x z j) (z j)

/-- The finite target Euler observation uses exactly the original scalar
readout, the unweighted sum of physical site coordinates. -/
def targetEulerObservation (K : ι → ι → ℝ) (u T : ℝ) (t : ℕ → ℝ≥0) (n : ℕ)
    (y : Fin (n + 1) → (ι → ℝ)) (j : Fin (n + 1)) : ℝ :=
  ObservedWords.scalarReadout (targetEuler K u T (fun l ↦ t (l + 1)-t l) (y 0)
    (fun l ↦ if hl : l<n then y (Fin.succ ⟨l, hl⟩) else 0) j)

/-- The deterministic target Euler observation is a measurable function
of the finite product input. -/
theorem measurable_target_euler_observation (K : ι → ι → ℝ) (u T : ℝ)
    (t : ℕ → ℝ≥0) (n : ℕ) :
    Measurable (targetEulerObservation K u T t n) := by
  classical
  let v := fun l ↦ t (l + 1)-t l
  let z (y : Fin (n + 1) → ι → ℝ) (l : ℕ) := if hl : l<n then y (Fin.succ ⟨l, hl⟩) else 0
  have hz (l : ℕ) : Measurable (fun y ↦ z y l) := by
    by_cases hl : l<n
    · simpa only [z, dite_eq_left hl] using (measurable_pi_apply (Fin.succ ⟨l, hl⟩) :
        Measurable (fun y : Fin (n + 1) → ι → ℝ ↦ y (Fin.succ ⟨l, hl⟩)))
    · simp only [z, dite_eq_right hl]
      exact measurable_const
  have hstep (l : ℕ) :
      Measurable (fun y ↦ targetEuler K u T v (y 0) (z y) l) := by
    induction l with
    | zero => exact measurable_pi_apply 0
    | succ l ih =>
      have htwo : Measurable (fun p : (ι → ℝ) × (ι → ℝ) ↦
          targetEulerStep K u T (v l) p.1 p.2) := by
        unfold targetEulerStep quarticForce
        fun_prop
      exact htwo.comp (ih.prodMk (hz l))
  refine measurable_pi_iff.mpr fun j ↦ ?_
  have hr : Measurable (ObservedWords.scalarReadout : (ι → ℝ) → ℝ) := by
    unfold ObservedWords.scalarReadout
    fun_prop
  exact hr.comp (hstep j)

/-- The actual corrected native input realizes the exact canonical
target Euler observation law for every finite grid. This is not a
claim that raw native grid states satisfy Euler without a defect. -/
theorem native_target_euler_readout_law (path : GibbsQuarticPath P K₀ 0 0 T)
    (K : ι → ι → ℝ) (hT : 0 < T) (u R τ : ℝ)
    {t : ℕ → ℝ≥0} (ht : StrictMono t) (ht0 : t 0 = 0) (n : ℕ)
    (hStart : P.withDensity (nativeInitialWeight path K u) univ = 1)
    (hInit : (P.withDensity (nativeInitialWeight path K u)).map (path.state 0) =
      gibbsMeasure (fun _ ↦ u) 0 K T) :
    HasLaw (targetEulerObservation K u T t n ∘ nativeInputArray path K u R τ t n)
      ((Measure.pi (targetInputFactors K u T t n)).map (targetEulerObservation K u T t n))
      (P.withDensity (mixedGridDensity path K u R τ t n)) := by
  have hi := native_mixed_input_array_law path K hT u R τ ht ht0 n hStart hInit
  have hm := measurable_target_euler_observation K u T t n
  exact (show HasLaw (targetEulerObservation K u T t n)
      ((Measure.pi (targetInputFactors K u T t n)).map (targetEulerObservation K u T t n))
      (Measure.pi (targetInputFactors K u T t n)) from ⟨hm.aemeasurable, rfl⟩).comp hi

end C173.Call46
