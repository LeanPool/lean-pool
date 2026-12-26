/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzyPinnedSplice

/-! Supports the binary-movie formalization, beginning with `exitClock`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology ENNReal NNReal

variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
variable {Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] (C : Rival X) (d :
    X → Bool)
/-- Measure of possible exit times with the specified destination, normalized by its stationary
weight. -/
def exitClock (a T : ℝ) (x : Inside d) (e : X) := (volume.restrict (Ioc a T)).withDensity
    (fun s => ENNReal.ofReal (escapeK C d (s-a) x e)*(ENNReal.ofReal (C.π e))⁻¹)
/-- Couple the exit-time clock and path law, restricting to paths at the destination at exit. -/
def joined (P : Measure (RegularPath X)) (a T : ℝ) (x : Inside d) (e : X) :=
  ((exitClock C d a T x e).prod P).restrict {q : ℝ×RegularPath X | q.2.val q.1=e}
/-- Distribution of the spliced marked movie over the observation interval. -/
def markedBranch (P : Measure (RegularPath X)) (c : X → Y) (y : Y) (a T : ℝ) (x : Inside d) (e :
    X) :=
  (joined C d P a T x e).map (fun p => ray (Icc a T) (spliceRead c y p.1 p.2))
omit [DecidableEq X] in
theorem pinned_section_meas (P : Measure (RegularPath X)) [IsFiniteMeasure P]
    {H : Set (ℝ × RegularPath X)} (mH : MeasurableSet H) (e : X) :
    Measurable (fun s => pinned C P s e (Prod.mk s ⁻¹' H)) := by
  classical
  let D := {p : ℝ × RegularPath X | p.2.val p.1 = e}
  have eq (s : ℝ) :
    pinned C P s e (Prod.mk s ⁻¹' H) =
      (ENNReal.ofReal (C.π e))⁻¹ * P (Prod.mk s ⁻¹' (H ∩ D)) := by
    rw [pinned, _root_.smul_apply, smul_eq_mul,
      Measure.restrict_apply (mH.preimage measurable_prodMk_left)];
    rfl
  simp_rw [eq];
  exact measurable_const.mul (measurable_measure_prodMk_left (mH.inter (joint_regPin e)))
theorem joined_value (P : Measure (RegularPath X)) [IsFiniteMeasure P] (a T : ℝ)
    (x : Inside d) (e : X) {H : Set (ℝ × RegularPath X)} (mH : MeasurableSet H) :
    joined C d P a T x e H =
      ∫⁻ s in Ioc a T,
        ENNReal.ofReal (escapeK C d (s - a) x e) * pinned C P s e (Prod.mk s ⁻¹' H) := by
  let D := {p : ℝ × RegularPath X | p.2.val p.1 = e}
  have md : MeasurableSet D := joint_regPin e
  rw [joined, Measure.restrict_apply mH, Measure.prod_apply (mH.inter md)]
  have mdens :
    Measurable
      (fun s : ℝ => ENNReal.ofReal (escapeK C d (s - a) x e) * (ENNReal.ofReal (C.π e))⁻¹) :=
    (((escape_cont C d x e).comp
          (continuous_id.sub continuous_const)).measurable.ennreal_ofReal.mul
      measurable_const)
  unfold exitClock;
  rw [lintegral_withDensity_eq_lintegral_mul _ mdens
      (measurable_measure_prodMk_left (ν := P) (mH.inter md))]
  apply lintegral_congr; intro s
  rw [pinned, _root_.smul_apply, smul_eq_mul,
    Measure.restrict_apply (mH.preimage measurable_prodMk_left), Pi.mul_apply, mul_assoc];
  rfl
omit [Fintype Y] in
omit [MeasurableSingletonClass Y] in
theorem branches_value (P : Measure (RegularPath X)) [IsFiniteMeasure P]
    (c : X → Y) (y : Y) (a T :
    ℝ) (x : Inside d)
    {E : Set (Icc a T → Y)} (mE : MeasurableSet E) :
    (∑ e,markedBranch C d P c y a T x e) E =
    fluxInt C d a a T x (fun s e => pinned C P s e ((fun f => ray (Icc a T)
      (spliceRead c y s f)) ⁻¹' E)) := by
  classical
  let H:= (fun p : ℝ×RegularPath X => ray (Icc a T) (spliceRead c y p.1 p.2)) ⁻¹' E
  have ms:Measurable (fun p : ℝ×RegularPath X => ray (Icc a T)
    (spliceRead c y p.1 p.2)) := (ray_meas _).comp (spliceRead_meas _ _)
  have mh : MeasurableSet H:=mE.preimage ms
  simp only [_root_.sum_apply,markedBranch,Measure.map_apply ms mE]
  change (∑ e,joined C d P a T x e H)=_
  simp_rw [joined_value C d P a T x _ mh]
  symm;apply lintegral_finsetSum;intro e _
  exact (((escape_cont C d x e).comp (continuous_id.sub
    continuous_const)).measurable.ennreal_ofReal).mul (pinned_section_meas C P mh e)
omit [Fintype Y] in
/-- Equality on the full observation sigma-algebra. The finite-clock branch restarts
from the ACTUAL pinned native path at its splice time, in its arrival microstate;
the remaining component is the atom of an unbroken-color movie. -/
theorem actual_ray_law [Finite Y] (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
    (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val)) (c : X → Y) (y : Y)
    (hc : ∀ j : Inside d,c j=y) (a T : ℝ) (at' : a≤T) (x : Inside d) :
    (pinned C P a (x:X)).map (ray (Icc a T) ∘ observeReg c)=
    ENNReal.ofReal (mix C d a T x (fun _ => 1)) • Measure.dirac (fun _ : Icc a T => y)+
    ∑ e,markedBranch C d P c y a T x e := by
  classical
  let := Fintype.ofFinite Y
  let _ : IsProbabilityMeasure (pinned C P a (x:X)):=⟨pinned_mass C P law ..⟩
  apply atom_ext;intro J v
  let l:=observations J v
  obtain ⟨ord,range,eq⟩:=obs_info J v
  have lo q (hq : q∈l) : a≤q.1:=(range q hq).1
  have hi q (hq : q∈l) : q.1≤T:=(range q hq).2
  have eq1 : (ray (Icc a T) ∘ observeReg
    c) ⁻¹' atom J v=observeReg c ⁻¹' traceEvent l := by rw [Set.preimage_comp,eq]
  have eq2 (s : ℝ) : (fun f => ray (Icc a T)
    (spliceRead c y s f)) ⁻¹' atom J v=spliceRead c y s ⁻¹' traceEvent l := by
    change (ray (Icc a T) ∘ spliceRead c y s) ⁻¹' _=_;rw [Set.preimage_comp,eq]
  have constantPathCondition : (fun _ : Icc a T => y)∈atom J v ↔ stays y l := by
    change (fun _ : ℝ => y) ∈ ray (Icc a T) ⁻¹' atom J v ↔ _;rw [eq];rfl
  rw [Measure.map_apply ((ray_meas _).comp
    (observeReg_meas c)) (atom_meas ..),eq1,actual_frames C P law c a x l ord lo,
    _root_.add_apply,branches_value C d P c y a T x (atom_meas
      ..),_root_.smul_apply,smul_eq_mul,Measure.dirac_apply' _ (atom_meas ..)]
  simp_rw [eq2,actual_cut_frames C P law c y _ _ l ord]
  have h:=cylinder_first_split C d c y hc x a T a l le_rfl at' ord lo hi
  rw [mix_zero] at h;rw [h]
  by_cases ok : stays y l
  · simp [ok,Set.indicator_of_mem (constantPathCondition.mpr ok)]
  · simp [ok,Set.indicator_of_notMem (mt constantPathCondition.mp ok)]

end A62U12.Ideal
