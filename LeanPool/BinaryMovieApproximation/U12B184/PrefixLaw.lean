/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B184.GapKernel

/-! Finite chronological prefixes of the same native microscopic
movie, retaining every holding gap, every state, and the whole
actual remaining ray. The law iterates the verified measured splice. -/

@[expose] public section
namespace U12B184
open A62U12.Ideal A62U12.Path U12B172 U12B176 U12B179 U12B182 MeasureTheory Set Filter
open scoped ENNReal Topology Function
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- An ordered record of `n` pairs of held states and real durations. -/
abbrev HeldPrefix (X : Type*) (n : ℕ) := Fin n→X×ℝ
/-- A held prefix paired with the positive ray that follows it. -/
abbrev MarkedPrefix (X : Type*) (n : ℕ) := HeldPrefix X n×PositiveRay X

/-- Read the first waiting time, destination and residual ray from a state–ray pair. -/
def jointFirst (p : X × PositiveRay X) := firstRec p.1 p.2

theorem jointFirst_meas : Measurable (jointFirst (X:=X)) := by
  apply measurable_from_prod_countable_right
  intro x
  exact firstRec_meas x

/-- Perform one first-jump read using the ray's own state at zero. -/
def step (m : PositiveRay X) := jointFirst (stateZero m,m)


theorem step_meas : Measurable (step (X:=X)) := by
  have m : Measurable (fun z : PositiveRay X=>(stateZero
    z,z)) := stateZero_meas.prodMk measurable_id
  exact (jointFirst_meas (X:=X)).comp m

/-- Read successive state–holding-time pairs and return the residual ray after the last read. -/
def readPrefix : (n : ℕ)→PositiveRay X→MarkedPrefix X n
  | 0,m => (Fin.elim0,m)
  | n+1,m =>
    let q := step m
    let z := readPrefix n q.2.2
    (Fin.cons (stateZero m,q.1) z.1,z.2)

/-- Prepend one state and waiting time to a marked prefix, leaving its residual ray unchanged. -/
def consPrefix {n : ℕ} (x : X) (q : ℝ × MarkedPrefix X n) : MarkedPrefix X (n+1) :=
  (Fin.cons (x,q.1) q.2.1,q.2.2)

omit [Fintype X] [DecidableEq X] [MeasurableSingletonClass X] in
theorem consPrefix_meas (x : X) (n : ℕ) : Measurable (consPrefix (n:=n) x) := by
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · exact measurable_const.prodMk measurable_fst
    · exact (measurable_pi_apply j).comp measurable_snd.fst
  · exact measurable_snd.snd

theorem prefix_meas (n : ℕ) : Measurable (readPrefix (X:=X) n) := by
  induction n with
  | zero => exact measurable_const.prodMk measurable_id
  | succ n ih =>
    apply Measurable.prodMk
    · apply Measurable.of_eval
      intro i
      refine Fin.cases ?_ (fun j=>?_) i
      · exact stateZero_meas.prodMk step_meas.fst
      · exact (measurable_pi_apply j).comp (ih.comp step_meas.snd.snd).fst
    · exact (ih.comp step_meas.snd.snd).snd

variable (C : Rival X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

omit [IsProbabilityMeasure P] in
omit [DecidableEq X] in
theorem pinned_start (x : X) : ∀ᵐ m ∂pinnedFuture C P x,stateZero m=x := by
  classical
  rw [pinnedFuture,ae_map_iff wholeMovie_meas.aemeasurable
    (measurableSet_eq_fun stateZero_meas measurable_const)]
  change ∀ᵐ f ∂pinned C P 0 x,f∈regPin 0 x
  rw [pinned]
  exact Measure.ae_smul_measure (ae_restrict_mem (regPin_meas 0 x)) _

include law in
theorem native_step_integral (x : X) {F : (ℝ × X × PositiveRay X) → ℝ≥0∞}
    (mF : Measurable F) :
    (∫⁻ z, F (firstRec x z) ∂pinnedFuture C P x) =
      ∑ e, ∫⁻ t, ∫⁻ z, F (t, e, z) ∂pinnedFuture C P e ∂gapLaw C x e := by
  rw [← lintegral_map mF (firstRec_meas x), ← realFirst, native_first_kernel C P law, kernel,
    lintegral_finsetSum_measure]
  apply Finset.sum_congr rfl
  intro e _
  let _ : IsProbabilityMeasure (pinnedFuture C P e) := pinnedFuture_probability C P law e
  rw [lintegral_prod _ mF.aemeasurable]
  apply lintegral_congr
  intro t
  exact
    lintegral_map (mF.comp (measurable_prodMk_left (x := t)))
      (measurable_prodMk_left (x := e))

include law in
theorem native_prefix_step (n : ℕ) (x : X) {F : MarkedPrefix X (n + 1) → ℝ≥0∞} (mF : Measurable F) :
    (∫⁻ z,F (readPrefix (n+1) z) ∂pinnedFuture C P x)=
      ∑ e,∫⁻ t,∫⁻ z,F (consPrefix x (t,readPrefix n z)) ∂pinnedFuture C P e ∂gapLaw C x e := by
  let v (p : ℝ×X×PositiveRay X) := F (consPrefix x (p.1,readPrefix n p.2.2))
  have mv : Measurable v := mF.comp ((consPrefix_meas x n).comp
    (measurable_fst.prodMk ((prefix_meas n).comp measurable_snd.snd)))
  have u := native_step_integral C P law x mv
  calc
    _=(∫⁻ z,v (firstRec x z) ∂pinnedFuture C P x) := by
      apply lintegral_congr_ae
      filter_upwards [pinned_start C P x] with z pin
      simp only [readPrefix,step,jointFirst,consPrefix,v,pin]
    _=_ := u

/-- Integrate a prefix payoff by iterating destination-specific gap laws before sampling the
terminal future. -/
def iteratedPay (C : Rival X) (P : Measure (RegularPath X)) :
    (n : ℕ) → X → (MarkedPrefix X n→ℝ≥0∞) → ℝ≥0∞
  | 0,x,F => ∫⁻ z,F (Fin.elim0,z) ∂pinnedFuture C P x
  | n+1,x,F => ∑ e,∫⁻ t,iteratedPay C P n e (fun z=>F (consPrefix x (t,z))) ∂gapLaw C x e

include law in
/-- Measured arbitrary finite microscopic readPrefix, with remaining
actual future test retained. Every step uses gap-law × native pin. -/
theorem native_prefix_law (n : ℕ) (x : X) {F : MarkedPrefix X n → ℝ≥0∞} (mF : Measurable F) :
    (∫⁻ z,F (readPrefix n z) ∂pinnedFuture C P x)=iteratedPay C P n x F := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [native_prefix_step C P law n x mF,iteratedPay]
    apply Finset.sum_congr rfl
    intro e _
    exact lintegral_congr (fun t=>ih e (mF.comp
      ((consPrefix_meas x n).comp measurable_prodMk_left)))

end
end U12B184
