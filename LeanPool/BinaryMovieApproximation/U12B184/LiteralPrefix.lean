/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B184.PrefixLaw

/-! The chronological array really consists of the literal first
microscopic jumps of the same physical ray. Default values of the
measurable reader are almost surely not used, at any finite depth. -/

@[expose] public section
namespace U12B184
open A62U12.Ideal A62U12.Path U12B172 U12B176 U12B179 U12B182 MeasureTheory Set Filter
open scoped ENNReal Topology Function
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- The first `n` successive reads of a ray all return strictly positive waiting times. -/
def ready : ℕ→PositiveRay X→Prop
  | 0,_ => True
  | n+1,z => 0<(step z).1 ∧ ready n (step z).2.2

theorem ready_meas (n : ℕ) : MeasurableSet {z : PositiveRay X | ready n z} := by
  induction n with
  | zero => simp [ready]
  | succ n ih =>
    exact (measurableSet_lt measurable_const step_meas.fst).inter (ih.preimage step_meas.snd.snd)

/-- The record consists of actual successive first jumps, followed by the remaining movie of the
shifted path. -/
def literal : (n : ℕ)→RegularPath X→MarkedPrefix X n→Prop
  | 0,f,z => z.2=wholeMovie f
  | n+1,f,z => ∃ t e,First f 0 (t+1) (f.val 0) e t ∧
    z.1 0=(f.val 0,t) ∧ literal n (timeShift t f) (Fin.tail z.1,z.2)

open Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem step_native_of_pos (f : RegularPath X) (pos : 0 < (step (wholeMovie f)).1) :
    ∃ t e,First f 0 (t+1) (f.val 0) e t ∧ step (wholeMovie f)=(t,(e,wholeAfter t f)) := by
  change 0<waitGap (f.val 0) (wholeMovie f) at pos
  have h : hasJump (f.val 0) (wholeMovie f) := by
    by_contra v
    rw [waitGap,ite_eq_right v] at pos
    exact (lt_irrefl _ pos)
  obtain ⟨t,e,g⟩:=(seen_native _ (Nat.find h) f rfl).mp (Nat.find_spec h)
  exact ⟨t,e,first_restrict g le_rfl g.1.1 (by linarith),firstRec_native _ f g⟩

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem literal_prefix (n : ℕ) (f : RegularPath X) (h : ready n (wholeMovie f)) :
    literal n f (readPrefix n (wholeMovie f)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    obtain ⟨t,e,ft,read⟩:=step_native_of_pos f h.1
    have sub : ready n (wholeMovie (timeShift t f)) := by
      have p := h.2
      rw [read] at p
      exact p
    have v := ih (timeShift t f) sub
    refine ⟨t,e,ft,?_⟩
    rw [readPrefix,read]
    simp only [Fin.cons_zero,Fin.tail_cons,Prod.eta,wholeAfter]
    exact ⟨rfl,v⟩

variable (C : Rival X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

omit [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem gapLaw_positive (x e : X) : ∀ᵐ t ∂gapLaw C x e,0<t := by
  unfold gapLaw
  exact (ae_restrict_mem measurableSet_Ioi).filter_mono
    (withDensity_absolutelyContinuous _ _).ae_le

include law in
theorem step_map (x : X) : (pinnedFuture C P x).map step=kernel C P x := by
  rw [←native_first_kernel C P law x,realFirst]
  apply Measure.map_congr
  exact (pinned_start C P x).mono (fun z h=>by simp [step,jointFirst,h])

include law in
theorem step_safe (x : X) {G : Set (PositiveRay X)} (mG : MeasurableSet G)
    (aG : ∀ e, ∀ᵐ z ∂pinnedFuture C P e, z ∈ G) :
    ∀ᵐ z ∂pinnedFuture C P x,0<(step z).1 ∧ (step z).2.2∈G := by
  let Q : Set (ℝ×X×PositiveRay X) := {p | 0<p.1 ∧ p.2.2∈G}
  have mQ : MeasurableSet Q :=
    (measurableSet_lt measurable_const measurable_fst).inter (mG.preimage measurable_snd.snd)
  change ∀ᵐ z ∂pinnedFuture C P x,step z∈Q
  rw [←ae_map_iff step_meas.aemeasurable (p:=fun p=>p∈Q) mQ,step_map C P law x,kernel,
    ae_finsetSum_measure_iff]
  intro e _
  let _ : IsProbabilityMeasure (pinnedFuture C P e) := pinnedFuture_probability C P law e
  apply (Measure.ae_prod_mem_iff_ae_ae_mem mQ).mpr
  filter_upwards [gapLaw_positive C x e] with t t0
  rw [ae_map_iff measurable_prodMk_left.aemeasurable
    ((measurable_prodMk_left (x:=t)) mQ)]
  exact (aG e).mono (fun z p=>⟨t0,p⟩)

include law in
theorem ready_ae (n : ℕ) (x : X) : ∀ᵐ z ∂pinnedFuture C P x,ready n z := by
  induction n generalizing x with
  | zero => exact ae_of_all _ (fun _=>trivial)
  | succ n ih => exact step_safe C P law x (ready_meas n) ih

include law in
/-- Each finite native readPrefix under the actual pin has an exact
chronological realization, including its whole shifted remainder. -/
theorem literal_prefix_pinned_ae (n : ℕ) (x : X) :
    ∀ᵐ f ∂pinned C P 0 x,literal n f (readPrefix n (wholeMovie f)) := by
  have v := ready_ae C P law n x
  rw [pinnedFuture,ae_map_iff wholeMovie_meas.aemeasurable (ready_meas n)] at v
  exact v.mono (literal_prefix n)

end
end U12B184
