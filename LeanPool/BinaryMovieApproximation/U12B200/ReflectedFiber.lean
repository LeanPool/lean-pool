/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B200.CentralSplice

/-! Exact arbitrary-selector factorization on each measured three-cut
fiber of the original chronological reference. After reflection
both sides use a single family of outward gated vectors. -/

@[expose] public section
namespace U12B200
open Set MeasureTheory A62U12.Ideal U12B161 U12B169
open scoped ENNReal
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

open scoped Classical in
/-- Both endpoints lie inside the gate and the flank has `l - 1` changes of label. -/
def flankEligible (d : X → Bool) (l : ℕ) {n : ℕ} (z : Trace X n) :=
  d (z 0).1=true ∧ d (z (Fin.last n)).1=true ∧ phases d z=l-1

open scoped Classical in
/-- Every state of the middle trace lies outside the gate. -/
def midEligible (d : X → Bool) {n : ℕ} (z : Trace X n) :=
  ∀ i,d (z i).1=false

open scoped Classical in
omit [Fintype X] in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
theorem flank_eligible_rev [Finite X] (d : X → Bool) (l : ℕ) {n : ℕ} (z : Trace X n) :
    flankEligible d l (revE n z)↔flankEligible d l z := by
  let : Fintype X := Fintype.ofFinite X
  unfold flankEligible
  rw [phases_reverse,rev_apply,rev_apply,Fin.rev_zero,Fin.rev_last]
  tauto

open scoped Classical in
omit [Fintype X] in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
theorem layout_independent_guards [Finite X] (d : X → Bool) (l : ℕ) {a m b : ℕ}
    (u : Trace X a) (v : Trace X m) (w : Trace X b) :
    Layout d l u v w↔flankEligible d l (revE a u) ∧ midEligible d v ∧ flankEligible d l w := by
  let : Fintype X := Fintype.ofFinite X
  rw [flank_eligible_rev]
  exact ⟨fun h=>⟨⟨h.outerLeft,h.innerLeft,h.countLeft⟩,h.middle,
    ⟨h.innerRight,h.outerRight,h.countRight⟩⟩,
    fun ⟨⟨u0,u1,uc⟩,mv,⟨w0,w1,wc⟩⟩=>⟨u0,u1,mv,w0,w1,uc,wc⟩⟩

open scoped Classical in
omit [DecidableEq X] in
omit [Fintype X] in
theorem color_coordinate_meas [Finite X] {n : ℕ} (d : X → Bool) (i : Fin (n + 1)) (p : Bool) :
    MeasurableSet {z : Trace X n | d (z i).1=p} := by
  classical
  let := Fintype.ofFinite X
  exact
    measurableSet_eq_fun ((measurable_of_countable d).comp
        (measurable_pi_apply i).fst) measurable_const

open scoped Classical in
omit [DecidableEq X] in
omit [Fintype X] in
theorem flank_eligible_meas [Finite X] (d : X → Bool) (l n : ℕ) :
    MeasurableSet {z : Trace X n | flankEligible d l z} := by
  classical
  let := Fintype.ofFinite X
  exact
    (color_coordinate_meas d 0 true).inter ((color_coordinate_meas d (Fin.last n) true).inter
        ((phases_measurable d) (measurableSet_singleton _)))

open scoped Classical in
omit [Fintype X] in
omit [DecidableEq X] in
theorem middle_eligible_meas [Finite X] (d : X → Bool) (n : ℕ) :
    MeasurableSet {z : Trace X n | midEligible d z} := by
  let : Fintype X := Fintype.ofFinite X
  unfold midEligible
  simp only [ofPred_forall]
  exact MeasurableSet.iInter (fun i=>color_coordinate_meas d i false)

open scoped Classical in
omit [DecidableEq X] in
omit [Fintype X] in
theorem flank_clock_meas [Finite X] (d : X → Bool) (l n : ℕ) : Measurable (flankClock (n := by
  classical
  letI := Fintype.ofFinite X
  exact
    n) d l) :=
      Measurable.of_eval (fun i=>duration_measurable d i.val)

open scoped Classical in
omit [Fintype X] [DecidableEq X] [MeasurableSingletonClass X] in
theorem total_hold_meas (n : ℕ) : Measurable (totalHold (X:=X) (n:=n)) :=
  Finset.measurable_sum _ fun i _=>(measurable_pi_apply i).snd

open scoped Classical in
omit [DecidableEq X] in
theorem core_weight_meas (C : Rival X) (n : ℕ) : Measurable (coreWeight (n:=n) C) := by
  have hf (i : Fin (n+1)) : Measurable (fun z : Trace X n=>(z i).1) := (measurable_pi_apply i).fst
  have ht (i : Fin (n+1)) : Measurable (fun z : Trace X n=>(z i).2) := (measurable_pi_apply i).snd
  exact (Finset.measurable_prod _ (fun i _=>(((measurable_of_countable (fun x=> -exits C x)).comp
    (hf i)).mul (ht i)).exp)).mul (Finset.measurable_prod _ fun (i : Fin n) _=>
      (measurable_of_countable (Function.uncurry (symRate C))).comp
        ((hf i.castSucc).prodMk (hf i.succ)))

open scoped Classical in
omit [DecidableEq X] in
theorem flank_weight_meas (C : Rival X) (d : X → Bool) (e : X) (n : ℕ) :
    Measurable (flankWeight (n:=n) C d e) :=
  (((measurable_of_countable (symRate C e)).comp (measurable_pi_apply 0).fst).mul
    (core_weight_meas C n)).mul
    ((measurable_of_countable (geometricEndpoint C d)).comp (measurable_pi_apply (Fin.last n)).fst)

open scoped Classical in
/-- Weight an eligible flank attached to `e` when its phase-duration vector meets the test. -/
def outwardPay (C : Rival X) (d : X → Bool) (l : ℕ) (G : Set (Fin l → ℝ)) (e : X) {n : ℕ}
    (z : Trace X n) : ℝ≥0∞ :=
  if flankEligible d l z ∧ flankClock d l z∈G then ENNReal.ofReal (flankWeight C d e z) else 0

open scoped Classical in
/-- Core weight of an all-outside middle trace whose total holding time meets the duration test. -/
def middlePay (C : Rival X) (d : X → Bool) (D : Set ℝ) {n : ℕ} (z : Trace X n) : ℝ≥0∞ :=
  if midEligible d z ∧ totalHold z∈D then ENNReal.ofReal (coreWeight C z) else 0

open scoped Classical in
omit [DecidableEq X] in
theorem outward_pay_meas (C : Rival X) (d : X → Bool) (l n : ℕ) {G : Set (Fin l → ℝ)}
    (mG : MeasurableSet G) (e : X) : Measurable (outwardPay (n:=n) C d l G e) :=
  Measurable.ite ((flank_eligible_meas d l n).inter ((flank_clock_meas d l n) mG))
    (flank_weight_meas C d e n).ennreal_ofReal measurable_const

open scoped Classical in
omit [DecidableEq X] in
theorem middle_pay_meas (C : Rival X) (d : X → Bool) (n : ℕ) {D : Set ℝ}
    (mD : MeasurableSet D) : Measurable (middlePay (n:=n) C d D) :=
  Measurable.ite ((middle_eligible_meas d n).inter ((total_hold_meas n) mD))
    (core_weight_meas C n).ennreal_ofReal measurable_const

open scoped Classical in
/-- Split a concatenated trace at the two specified cuts into left, middle, and right pieces. -/
def parseThree (a m b : ℕ) (z : Trace X (joined (joined a m) b)) : Trace X a×Trace X m×Trace X b :=
  let p := (joinE (joined a m) b).symm z
  let q := (joinE a m).symm p.1
  (q.1,q.2,p.2)

open scoped Classical in
omit [DecidableEq X] [Fintype X] [MeasurableSingletonClass X] in
theorem parse_three_meas (a m b : ℕ) : Measurable (parseThree (X:=X) a m b) := by
  let p := (joinE (X:=X) (joined a m) b).symm
  let q := (joinE (X:=X) a m).symm
  have mp := p.measurable
  have mq := q.measurable.comp mp.fst
  exact mq.fst.prodMk (mq.snd.prodMk mp.snd)

open scoped Classical in
omit [Fintype X] [DecidableEq X] [MeasurableSingletonClass X] in
theorem parse_three_join {a m b : ℕ} (u : Trace X a) (v : Trace X m) (w : Trace X b) :
    parseThree a m b (joinThree u v w)=(u,v,w) := by
  simp only [parseThree,joinThree,←join_equiv_apply,MeasurableEquiv.symm_apply_apply]

open scoped Classical in
/-- Traces whose three pieces at the specified cuts satisfy the flank and middle layout. -/
def cutEvent (d : X → Bool) (l a m b : ℕ) : Set (Trace X (joined (joined a m) b)) :=
  {z | Layout d l (parseThree a m b z).1 (parseThree a m b z).2.1 (parseThree a m b z).2.2}

open scoped Classical in
omit [DecidableEq X] [Fintype X] in
theorem cut_event_meas [Finite X] (d : X → Bool) (l a m b : ℕ) : MeasurableSet
    (cutEvent d l a m b) := by
  classical
  let := Fintype.ofFinite X
  have mp := parse_three_meas (X:=X) a m b
  have h : cutEvent d l a m b={z | flankEligible d l (revE a (parseThree a m b z).1) ∧
      midEligible d (parseThree a m b z).2.1 ∧ flankEligible d l (parseThree a m b z).2.2} := by
    ext z
    exact layout_independent_guards d l _ _ _
  rw [h]
  exact ((flank_eligible_meas d l a).preimage ((revE a).measurable.comp mp.fst)).inter
    (((middle_eligible_meas d m).preimage mp.snd.fst).inter
      ((flank_eligible_meas d l b).preimage mp.snd.snd))

open scoped Classical in
/-- Geometric density on selected traces whose central duration lies in the test set, and zero
elsewhere. -/
def rawGeometricTest (C : Rival X) (d : X → Bool) (k : ℕ) (G : Set (Fin (2 * k - 1) → ℝ))
    (D : Set ℝ) (z : AllTraces X) : ℝ≥0∞ :=
  if z ∈ chosen d k G ∧ center d k z ∈ D then ENNReal.ofReal (geometricDensity C d k z) else 0

open scoped Classical in
omit [DecidableEq X] in
theorem raw_geometric_test_meas (C : Rival X) (d : X → Bool) (k : ℕ)
    {G : Set (Fin (2 * k - 1) → ℝ)} {D : Set ℝ} (mG : MeasurableSet G)
    (mD : MeasurableSet D) : Measurable (rawGeometricTest C d k G D) := by
  classical
  have mw : Measurable (geometricDensity C d k) := by
    have e : geometricDensity C d k = rootWeight C d k :=
      funext fun z => (literal_affinity_density C d k z).symm
    rw [e]
    exact rootWeight_measurable C d k
  exact
    Measurable.ite ((chosen_measurable d k mG).inter ((center_measurable d k) mD))
      mw.ennreal_ofReal measurable_const

open scoped Classical in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
theorem exact_guarded_product (C : Rival X) (d : X → Bool) {k a m b : ℕ} (kp : 0 < k)
    (G : Set (Fin (2 * k - 1) → ℝ)) (D : Set ℝ) (u : Trace X a) (v : Trace X m)
    (w : Trace X b) :
    (cutEvent d (2 * k - 1) a m b).indicator (fun z => rawGeometricTest C d k G D ⟨_, z⟩)
        (joinThree u v w) =
      outwardPay C d (2 * k - 1) G (v 0).1 (revE a u) * middlePay C d D v *
        outwardPay C d (2 * k - 1) G (v (Fin.last m)).1 w := by
  classical
  have eq : joinThree u v w ∈ cutEvent d (2 * k - 1) a m b ↔ Layout d (2 * k - 1) u v w := by
    change
      Layout d (2 * k - 1) (parseThree a m b (joinThree u v w)).1
          (parseThree a m b (joinThree u v w)).2.1 (parseThree a m b (joinThree u v w)).2.2 ↔
        _
    rw [parse_three_join]
  have guard := layout_independent_guards d (2 * k - 1) u v w
  by_cases ok : Layout d (2 * k - 1) u v w
  · rw [Set.indicator_of_mem (eq.mpr ok)]
    obtain ⟨uok, vok, wok⟩ := guard.mp ok
    simpa only [rawGeometricTest, outwardPay, middlePay, uok, vok, wok, true_and] using
      geometric_selected_three C d kp ok G D
  · rw [Set.indicator_of_notMem (fun f => ok (eq.mp f))]
    by_cases ul : flankEligible d (2 * k - 1) (revE a u)
    · by_cases vm : midEligible d v
      · have wr : ¬flankEligible d (2 * k - 1) w := fun h => ok (guard.mpr ⟨ul, vm, h⟩)
        simp [outwardPay, wr]
      · simp [middlePay, vm]
    · simp [outwardPay, ul]

open scoped Classical in
/-- Integrate the outward flank weight for a fixed trace length and attachment state. -/
def flankVector (C : Rival X) (d : X → Bool) (l : ℕ) (G : Set (Fin l → ℝ)) (n : ℕ) (e : X) : ℝ≥0∞ :=
  ∫⁻ z,outwardPay C d l G e z ∂ref n

open scoped Classical in
omit [DecidableEq X] in
theorem vector_reflects (C : Rival X) (d : X → Bool) (l n : ℕ) (G : Set (Fin l → ℝ)) (e : X) :
    (∫⁻ z,outwardPay C d l G e (revE n z) ∂ref n)=flankVector C d l G n e :=
  ((ref_preserving (X:=X) n).lintegral_map_equiv _ (revE n)).symm

open scoped Classical in
omit [DecidableEq X] in
/-- On the original fixed cut fiber, the exact measured selected
overlap has the same outward vector function on its two flanks.
Lengths on the two sides are still arbitrary and may differ. -/
theorem fixed_reflected_fiber (C : Rival X) (d : X → Bool) {k a m b : ℕ} (kp : 0 < k)
    {G : Set (Fin (2 * k - 1) → ℝ)} {D : Set ℝ} (mG : MeasurableSet G)
    (mD : MeasurableSet D) :
    (∫⁻ z in cutEvent d (2 * k - 1) a m b,
        rawGeometricTest C d k G D ⟨_, z⟩ ∂ref (joined (joined a m) b)) =
      ∫⁻ v,
        flankVector C d (2 * k - 1) G a (v 0).1 * middlePay C d D v *
          flankVector C d (2 * k - 1) G b (v (Fin.last m)).1 ∂ref m := by
  classical
  let l := 2 * k - 1
  have H := cut_event_meas (X := X) d l a m b
  rw [← lintegral_indicator H]
  have F :
    Measurable
      ((cutEvent d l a m b).indicator (fun z => rawGeometricTest C d k G D ⟨_, z⟩)) :=
    ((raw_geometric_test_meas C d k mG mD).comp (measurable_fiber _)).indicator H
  rw [three_ref_integral F]
  have pt (u : Trace X a) (v : Trace X m) (w : Trace X b) :
    (cutEvent d l a m b).indicator (fun z => rawGeometricTest C d k G D ⟨_, z⟩)
        (joinThree u v w) =
      outwardPay C d l G (v 0).1 (revE a u) * middlePay C d D v *
        outwardPay C d l G (v (Fin.last m)).1 w :=
    exact_guarded_product C d kp G D u v w
  simp_rw [pt]
  simp_rw [lintegral_const_mul _ (outward_pay_meas C d l b mG _)]
  let A (x : Trace X a) (v : Trace X m) := outwardPay C d l G (v 0).1 (revE a x)
  let B (v : Trace X m) := middlePay C d D v * flankVector C d l G b (v (Fin.last m)).1
  have ma : Measurable (Function.uncurry A) := by
    have m0 : Measurable (fun p : Trace X a × X => outwardPay C d l G p.2 (revE a p.1)) := by
      apply measurable_from_prod_countable_left
      intro x
      exact (outward_pay_meas C d l a mG x).comp (revE a).measurable
    have c0 : Measurable (fun v : Trace X m => (v 0).1) := (measurable_pi_apply 0).fst
    exact m0.comp (measurable_fst.prodMk (c0.comp measurable_snd))
  have mb : Measurable B :=
    (middle_pay_meas C d m mD).mul
      ((measurable_of_countable (flankVector C d l G b)).comp
        (measurable_pi_apply (Fin.last m)).fst)
  have mAB : Measurable (Function.uncurry (fun x v => A x v * B v)) :=
    ma.mul (mb.comp measurable_snd)
  simp only [mul_assoc]
  change (∫⁻ x, ∫⁻ v, A x v * B v ∂ref m ∂ref a) = _
  rw [lintegral_lintegral_swap mAB.aemeasurable]
  apply lintegral_congr
  intro v
  have aa : Measurable (fun x : Trace X a => A x v) :=
    (outward_pay_meas C d l a mG (v 0).1).comp (revE a).measurable
  rw [lintegral_mul_const (B v) aa]
  change (∫⁻ x, outwardPay C d l G (v 0).1 (revE a x) ∂ref a) * B v = _
  rw [vector_reflects]

end
end U12B200
