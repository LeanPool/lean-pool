/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173PastIncrement
public import LeanPool.C173.C173InitialTilt
public import LeanPool.C173.C173PhysicalObservation
public import Mathlib.Topology.Order.Compact

/-! # Predictable stopped heights and Gibbs initialization -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped BigOperators ENNReal NNReal Topology

namespace C173.Call11

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
variable {K : ι → ι → ℝ} {g h : ι → ℝ} {T : ℝ}

/-- A dense sequence in the closed time prefix. -/
def prefixSample (t : ℝ) (ht : 0 ≤ t) : ℕ → Icc (0 : ℝ) t := by
  letI : Nonempty (Icc (0 : ℝ) t) := ⟨⟨0, ⟨le_rfl, ht⟩⟩⟩
  exact denseSeq _

/-- Countable observation of a uniform strict margin before the right endpoint.
The explicit endpoint clause bounds the height even on exceptional paths. -/
def alive (path : GibbsQuarticPath P K g h T) (R τ t : ℝ) (ht : 0 ≤ t) : Set Ω :=
  if t < τ then
    ⋃ m : ℕ, ({w | ‖path.state t w‖ ≤ R - 1 / ((m : ℝ) + 1)} ∩
      ⋂ n : ℕ, {w | ‖path.state (prefixSample t ht n).val w‖ ≤ R - 1 / ((m : ℝ) + 1)})
  else ∅

/-- The strict margin event depends only on the sigma algebra at its left endpoint. -/
theorem measurable_alive (path : GibbsQuarticPath P K g h T) {R τ t : ℝ} (ht : 0 ≤ t) :
    MeasurableSet[path.past t] (alive path R τ t ht) := by
  have hstate (s : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) : Measurable[path.past t] (path.state s) :=
    (path.adapted s hs).mono (path.past_mono hs ht hst) le_rfl
  let _ : MeasurableSpace Ω := path.past t
  unfold alive
  split
  · apply MeasurableSet.iUnion
    intro m
    apply MeasurableSet.inter
    · exact measurableSet_le (hstate t ht le_rfl).norm measurable_const
    · apply MeasurableSet.iInter
      intro n
      let s := prefixSample t ht n
      exact measurableSet_le (hstate s.val s.property.1 s.property.2).norm measurable_const
  · exact MeasurableSet.empty

/-- On a continuous trajectory the countable event is exactly strict safety
on the closed prefix. Strictness is uniform by compactness. -/
theorem mem_alive_iff_prefix (path : GibbsQuarticPath P K g h T)
    {R τ t : ℝ} (ht : 0 ≤ t) {w : Ω}
    (hc : ContinuousOn (fun s ↦ path.state s w) (Icc 0 t)) :
    w ∈ alive path R τ t ht ↔ t < τ ∧ ∀ s ∈ Icc (0 : ℝ) t, ‖path.state s w‖ < R := by
  classical
  by_cases hl : t < τ
  · have hiff : w ∈ alive path R τ t ht ↔ ∃ m : ℕ,
        ‖path.state t w‖ ≤ R - 1 / ((m : ℝ) + 1) ∧
        ∀ n, ‖path.state (prefixSample t ht n).val w‖ ≤ R - 1 / ((m : ℝ) + 1) := by
      simp [alive, hl]
    rw [hiff]
    constructor
    · rintro ⟨m, _, hm⟩
      refine ⟨hl, ?_⟩
      intro s hs
      let _ : Nonempty (Icc (0 : ℝ) t) := ⟨⟨0, ⟨le_rfl, ht⟩⟩⟩
      let D : Set (Icc (0 : ℝ) t) := {v | ‖path.state v.val w‖ ≤ R - 1 / ((m : ℝ) + 1)}
      have hD : IsClosed D := isClosed_Iic.preimage
        (continuousOn_iff_continuous_domRestrict.mp hc).norm
      have hDense : DenseRange (prefixSample t ht) := denseRange_denseSeq _
      have hsub : range (prefixSample t ht) ⊆ D := by
        rintro _ ⟨n, rfl⟩
        exact hm n
      have hw : (⟨s, hs⟩ : Icc (0 : ℝ) t) ∈ D :=
        closure_minimal hsub hD (by rw [hDense.closure_range]; exact mem_univ _)
      exact lt_of_le_of_lt hw (sub_lt_self _ (by positivity))
    · rintro ⟨_, hsafe⟩
      obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, ht⟩⟩ hc.norm
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr (hsafe s hs))
      have hmargin : ∀ v ∈ Icc (0 : ℝ) t, ‖path.state v w‖ ≤ R - 1 / ((m : ℝ) + 1) := by
        intro v hv
        exact (hmax hv).trans (by linarith)
      exact ⟨m, hmargin t ⟨ht, le_rfl⟩, fun n ↦ hmargin _ (prefixSample t ht n).property⟩
  · simp [alive, hl]

/-- Native state-dependent stopped height in physical units. -/
def stoppedHeight (path : GibbsQuarticPath P K g h T) (u R τ t : ℝ) (ht : 0 ≤ t) :
    Ω → (ι → ℝ) := by
  classical
  exact fun w ↦ if w ∈ alive path R τ t ht then
    fun i ↦ -(u / Real.sqrt (2*T)) * (path.state t w i)^3
  else 0

/-- This predictable version is measurable even without completing the past. -/
theorem measurable_stoppedHeight (path : GibbsQuarticPath P K g h T)
    {u R τ t : ℝ} (ht : 0 ≤ t) :
    Measurable[path.past t] (stoppedHeight path u R τ t ht) := by
  classical
  have hx := path.adapted t ht
  have hEvent := measurable_alive path (R := R) (τ := τ) ht
  have hCube : Measurable (fun x : ι → ℝ ↦ fun i ↦ -(u / Real.sqrt (2*T)) * (x i)^3) := by
    fun_prop
  let _ : MeasurableSpace Ω := path.past t
  exact (hCube.comp hx).piecewise hEvent measurable_const

/-- The radius bound is pointwise for the predictable version, not just a.e. -/
theorem stoppedHeight_sq_bound (path : GibbsQuarticPath P K g h T) (hT : 0 < T)
    {u R τ t : ℝ} (ht : 0 ≤ t) (hR : 0 < R) (w : Ω) :
    (∑ i, (stoppedHeight path u R τ t ht w i)^2) ≤
      (Fintype.card ι : ℝ) * u^2 * R^6 / (2*T) := by
  classical
  have hσ : Real.sqrt (2*T)^2 = 2*T := Real.sq_sqrt (by positivity)
  have hpoint (i : ι) :
      (stoppedHeight path u R τ t ht w i)^2 ≤ u^2 * R^6 / (2*T) := by
    by_cases hw : w ∈ alive path R τ t ht
    · have hb : ‖path.state t w‖ ≤ R := by
        unfold alive at hw
        split at hw
        · obtain ⟨m, hm⟩ := mem_iUnion.mp hw
          have hmargin := hm.1
          exact hmargin.trans (sub_le_self _ (by positivity))
        · simp only [notMem_empty] at hw
      have hcoord : ‖path.state t w i‖ ≤ ‖path.state t w‖ :=
        norm_le_pi_norm (path.state t w) i
      have hxi : |path.state t w i| ≤ R := by
        rw [← Real.norm_eq_abs]
        exact hcoord.trans hb
      have hsquare := sq_le_sq.mpr (hxi.trans_eq (abs_of_pos hR).symm)
      have hpow := pow_le_pow_left₀ (sq_nonneg _) hsquare 3
      have hmul := mul_le_mul_of_nonneg_left hpow (sq_nonneg (u / Real.sqrt (2*T)))
      simp only [stoppedHeight, ite_eq_left hw, mul_pow, neg_sq, div_pow, hσ]
      convert hmul using 1 <;> rw [div_pow, hσ] <;> ring
    · simp only [stoppedHeight, ite_eq_right hw, Pi.zero_apply, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      positivity
  calc
    _ ≤ ∑ _ : ι, u^2 * R^6 / (2*T) := Finset.sum_le_sum (fun i _ ↦ hpoint i)
    _ = _ := by simp [nsmul_eq_mul]; ring

/-- Exact Gibbs start of the native harmonic realization, using its time-zero state. -/
def initialWeight (path : GibbsQuarticPath P K 0 0 T) (u : ℝ) : Ω → ℝ≥0∞ := fun w ↦
  ENNReal.ofReal ((gibbsNormalizer 0 0 K T / gibbsNormalizer (fun _ ↦ u) 0 K T) *
    Real.exp (-(u * ∑ i, (path.state 0 w i)^4) / (4*T)))

/-- The Gibbs factor is measurable at time zero. -/
theorem measurable_initialWeight (path : GibbsQuarticPath P K 0 0 T) (u : ℝ) :
    Measurable[path.past 0] (initialWeight path u) := by
  have hw : Measurable (fun x : ι → ℝ ↦ ENNReal.ofReal
      ((gibbsNormalizer 0 0 K T / gibbsNormalizer (fun _ ↦ u) 0 K T) *
        Real.exp (-(u * ∑ i, (x i)^4) / (4*T)))) := by
    fun_prop
  exact hw.comp (path.adapted 0 le_rfl)

private theorem push_pull_tilt {E : Type*} [MeasurableSpace E]
    {X : Ω → E} (hX : Measurable X) {r : E → ℝ≥0∞} (hr : Measurable r) :
    (P.withDensity (r ∘ X)).map X = (P.map X).withDensity r := by
  ext s hs
  rw [Measure.map_apply hX hs, withDensity_apply _ (hX hs), withDensity_apply _ hs,
    ← lintegral_indicator (hX hs), ← lintegral_indicator hs, lintegral_map (hr.indicator hs) hX]
  apply lintegral_congr
  intro w
  by_cases hw : X w ∈ s <;> simp [hw]

/-- Pushing the tilted sample-space measure forward by the native initial
state gives exactly the printed nonlinear Gibbs initial law. -/
theorem initialWeight_map (path : GibbsQuarticPath P K 0 0 T)
    {a u : ℝ} (ha : 0 < a) (hT : 0 < T) (hu : 0 ≤ u)
    (hco : ∀ x, a * radiusSq x ≤ quarticPotential 0 0 K x) :
    (P.withDensity (initialWeight path u)).map (path.state 0) =
      gibbsMeasure (fun _ ↦ u) 0 K T := by
  let r (x : ι → ℝ) := ENNReal.ofReal
    ((gibbsNormalizer 0 0 K T / gibbsNormalizer (fun _ ↦ u) 0 K T) *
      Real.exp (-(u * ∑ i, (x i)^4) / (4*T)))
  have hr : Measurable r := by unfold r; fun_prop
  change (P.withDensity (r ∘ path.state 0)).map (path.state 0) = _
  rw [push_pull_tilt (path.state_measurable 0 le_rfl) hr, path.state_initial.map_eq]
  exact (RootDensity.initial_gibbs_tilt ha hT hu K hco).symm

/-- The exact Gibbs start normalizes the sample-space tilt, including zero coupling. -/
theorem initialWeight_normalized [IsProbabilityMeasure P]
    (path : GibbsQuarticPath P K 0 0 T) {a u : ℝ} (ha : 0 < a) (hT : 0 < T)
    (hu : 0 ≤ u) (hco : ∀ x, a * radiusSq x ≤ quarticPotential 0 0 K x) :
    P.withDensity (initialWeight path u) univ = 1 := by
  have hm := congrArg (fun Q : Measure (ι → ℝ) ↦ Q univ)
    (initialWeight_map path ha hT hu hco)
  rw [Measure.map_apply (path.state_measurable 0 le_rfl) MeasurableSet.univ, preimage_univ] at hm
  rw [hm]
  rcases hu.eq_or_lt with hzero | hpos
  · subst u
    have hm0 := congrArg (fun Q : Measure (ι → ℝ) ↦ Q univ) path.state_initial.map_eq
    rw [Measure.map_apply (path.state_measurable 0 le_rfl) MeasurableSet.univ, preimage_univ] at hm0
    change gibbsMeasure 0 0 K T univ = 1
    exact hm0.symm.trans measure_univ
  · let : IsProbabilityMeasure (gibbsMeasure (fun _ : ι ↦ u) 0 K T) :=
      isProbabilityMeasure_gibbsMeasure _ _ _ (fun _ ↦ hpos) hT
    exact measure_univ

/-- Two instances of the checked original-grid rectangle theorem, both
with the literal Gibbs start; the second normalizes the doubled heights. -/
theorem stopped_grid_with_doubled [IsProbabilityMeasure P]
    (path : GibbsQuarticPath P K 0 0 T) {a u R τ : ℝ} (ha : 0 < a) (hT : 0 < T)
    (hu : 0 ≤ u) (hco : ∀ x, a * radiusSq x ≤ quarticPotential 0 0 K x)
    {t : ℕ → ℝ≥0} (ht : StrictMono t) (ht0 : t 0 = 0) (n : ℕ) :
    let r := initialWeight path u
    let θ := fun j ↦ stoppedHeight path u R τ (t j : ℝ) (t j).coe_nonneg
    let θ₂ := fun j w i ↦ 2 * θ j w i
    let v := fun j ↦ t (j + 1) - t j
    let Z := fun j ↦ Call01.rawIncrement path (t j) (t (j + 1))
    (P.withDensity (Call01.gridWeight r v θ Z n) univ = 1 ∧
      ∀ (A : Set Ω) (B : ℕ → Set (ι → ℝ)), MeasurableSet[path.past (t 0)] A →
        (∀ j, MeasurableSet (B j)) →
        P.withDensity (Call01.gridWeight r v θ Z n) (Call01.gridEvent A v θ Z B n) =
          P.withDensity r A * ∏ j ∈ Finset.range n, Call01.γ ι (v j) (B j)) ∧
      P.withDensity (Call01.gridWeight r v θ₂ Z n) univ = 1 := by
  dsimp only
  let θ := fun j ↦ stoppedHeight path u R τ (t j : ℝ) (t j).coe_nonneg
  let θ₂ := fun j w i ↦ 2 * θ j w i
  have hr : Measurable[path.past (t 0)] (initialWeight path u) := by
    rw [show (t 0 : ℝ) = 0 by exact_mod_cast ht0]
    exact measurable_initialWeight path u
  have hr1 := initialWeight_normalized path ha hT hu hco
  have hθ (j : ℕ) : Measurable[path.past (t j)] (θ j) :=
    measurable_stoppedHeight path (t j).coe_nonneg
  have hθ₂ (j : ℕ) : Measurable[path.past (t j)] (θ₂ j) := by
    let _ : MeasurableSpace Ω := path.past (t j)
    exact measurable_pi_iff.mpr fun i ↦ measurable_const.mul ((measurable_pi_apply i).comp (hθ j))
  exact ⟨Call01.native_grid_rectangles path hT ht hr hr1 hθ n,
    (Call01.native_grid_rectangles path hT ht hr hr1 hθ₂ n).1⟩

end C173.Call11
