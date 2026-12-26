/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzhMarkovPast

/-! Joint measurability of the shift flow in time and path, the full
deterministic-time past identity, and the infinitesimal physical generator. -/

@[expose] public section
noncomputable section


namespace A62U12.Path
open MeasureTheory Set Filter A62U12.Flow A62U12.Palm A62U12.Physical Matrix NormedSpace
open scoped ENNReal Matrix.Norms.Operator
variable {S : Type*} [MeasurableSpace S] [Fintype S] [MeasurableSingletonClass S]
omit [Fintype S] in
theorem eval_joint_meas [Finite S] : Measurable (fun z : ℝ × RegularPath S => z.2.val z.1) := by
  let : Fintype S := Fintype.ofFinite S
  classical
  apply measurable_to_countable'; intro y
  have germ (f : RegularPath S) (a : ℝ) : rightGerm f.val a (f.val a) := by
    obtain ⟨b, ab, h⟩ := (f.property a).1
    obtain ⟨q, aq, qb⟩ := exists_rat_btwn ab
    exact ⟨q, aq, fun r ar rq => h r ar.le (lt_trans (by exact_mod_cast rq) qb)⟩
  have e :
    (fun z : ℝ × RegularPath S => z.2.val z.1) ⁻¹' { y } = {z | rightGerm z.2.val z.1 y} := by
    ext z;
    exact
      ⟨fun h => (show z.2.val z.1 = y from h) ▸ germ z.2 z.1, fun h =>
        right_unique (germ z.2 z.1) h⟩
  rw [e, measurableSet_setOfPred]
  apply Measurable.exists; intro b
  have ltq (r : ℚ) : Measurable (fun z : ℝ × RegularPath S => z.1 < (r : ℝ)) :=
    measurableSet_setOfPred.mp (measurable_fst measurableSet_Iio)
  apply (ltq b).and; apply Measurable.forall; intro q
  have ev : Measurable (fun z : ℝ × RegularPath S => z.2.val (q : ℝ)) :=
    ((measurable_pi_apply (X := fun _ : ℝ => S) (q : ℝ)).comp
          (measurable_subtypeVal (p := stepRegular))).comp
      measurable_snd
  exact (ltq q).imp (measurable_const.imp (ev.eq_const y))
omit [Fintype S] in
theorem shift_flow_meas [Finite S]
    : Measurable (fun z : ℝ × RegularPath S => timeShift z.1 z.2) := by
  let : Fintype S := Fintype.ofFinite S
  apply Measurable.subtype_mk;apply Measurable.of_eval;intro t
  exact eval_joint_meas.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)
variable {W M L : Type*} [Fintype W] [DecidableEq W] [Fintype M] [DecidableEq M] [Fintype L]
  [DecidableEq L] {X : M → L → Type*} [∀ m l, Fintype (X m l)] [∀ m l, DecidableEq (X m l)]
  (A : Machine W M L X)
theorem infinitesimal_generator (x y : Site A) :
    HasDerivWithinAt (fun t => forward A t x y) (full A x y) (Ici 0) 0 := by
  have hd := tested_deriv (full A) (fun z => if z=y then 1 else 0) x 0
  simpa [forward,testM,Matrix.one_apply,ite_mul] using hd.hasDerivWithinAt (s:=Ici 0)
variable [MeasurableSpace (Site A)] [MeasurableSingletonClass (Site A)]
theorem cadlag_markov_past (nm : (∑ x,
    rho A x) = 1) {P : Measure (RegularPath (Site A))} [IsProbabilityMeasure P]
    (law : hiddenLaw (physicalSkeleton A nm) (P.map Subtype.val))
    (a b : ℝ) (ab : a ≤ b) (B : Set (Site A)) (E : Set (Iic a → Site A)) (mE : MeasurableSet E) :
    P {f | pastPath a f.val∈E ∧ f.val b∈B} =
      ∑ x,transit (physicalSkeleton A nm) a b B x * P {f | pastPath a f.val∈E ∧ f.val a=x} := by
  classical
  have h := markov_past _ law (fun t x y
    => by by_cases e : x=y <;> simp [physical_instant A nm,e]) a b ab B E mE
  have m := (pastPath_meas a) mE
  have e1 : MeasurableSet {f : ℝ→Site A | f b∈B} := (measurable_pi_apply b) (Set.toFinite
    B).measurableSet
  have e2 (x : Site A) : MeasurableSet {f :
    ℝ→Site A | f a=x} := measurableSet_eq_fun (measurable_pi_apply a) measurable_const
  rw [Measure.map_apply (μ:=P) measurable_subtypeVal (m.inter e1)] at h
  simp_rw [fun x => Measure.map_apply (μ:=P) measurable_subtypeVal (m.inter (e2 x))] at h
  exact h
end A62U12.Path
