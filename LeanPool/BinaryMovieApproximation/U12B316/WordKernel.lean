/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B303.Clock
public import LeanPool.BinaryMovieApproximation.A62U12.QRefresh

/-! The original order-m sampled-word chain, on its actual positive
mass states. Its entries are computed from the true stationary grid
law rather than an abstract proposed kernel. -/

@[expose] public section
namespace U12B316
open Set Function Filter MeasureTheory A62U12.Ideal U12B206 U12B303
open scoped ENNReal NNReal Topology
noncomputable section



/-- Boolean word with a fixed finite number of positions. -/
abbrev WindowWord (m : ℕ) := Fin m→Bool

/-- Read a consecutive block of the bi-infinite word starting at the specified integer site. -/
def wordRead (m : ℕ) (s : ℤ) (v : GridWord) : WindowWord m :=
  fun j=>v (s+(j.val:ℤ))

theorem word_read_meas (m : ℕ) (s : ℤ) : Measurable (wordRead m s) :=
  Measurable.of_eval fun j=>measurable_pi_apply (s+(j.val:ℤ))

/-- Law of the length-`m` word observed at the origin. -/
def wordMarginal (P : Measure GridWord) (m : ℕ) : Measure (WindowWord m) :=
  P.map (wordRead m 0)

/-- Joint law of two overlapping length-`m` windows starting at sites zero and one. -/
def wordJoint (P : Measure GridWord) (m : ℕ) : Measure (WindowWord m×WindowWord m) :=
  P.map (fun w=>(wordRead m 0 w,wordRead m 1 w))

private theorem word_pair_meas (m : ℕ) : Measurable (fun w=>(wordRead m 0 w,wordRead m 1 w)) :=
  (word_read_meas m 0).prodMk (word_read_meas m 1)

instance word_marginal_prob (P : Measure GridWord) [IsProbabilityMeasure P] (m : ℕ) :
    IsProbabilityMeasure (wordMarginal P m) :=
  (Measure.isProbabilityMeasure_map_iff (word_read_meas m 0).aemeasurable).mpr inferInstance

instance word_joint_prob (P : Measure GridWord) [IsProbabilityMeasure P] (m : ℕ) :
    IsProbabilityMeasure (wordJoint P m) :=
  (Measure.isProbabilityMeasure_map_iff (word_pair_meas m).aemeasurable).mpr inferInstance

private theorem word_joint_fst (P : Measure GridWord) (m : ℕ) :
    (wordJoint P m).map Prod.fst=wordMarginal P m := by
  rw [wordJoint,Measure.map_map measurable_fst (word_pair_meas m)]
  rfl

private theorem word_joint_snd (P : Measure GridWord) (st : stationaryGrid P) (m : ℕ) :
    (wordJoint P m).map Prod.snd=wordMarginal P m := by
  rw [wordJoint,Measure.map_map measurable_snd (word_pair_meas m)]
  have e : (Prod.snd ∘ fun w=>(wordRead m 0 w,wordRead m 1 w))=wordRead m 0 ∘ translate 1 := by
    funext w j
    change w (1+(j.val:ℤ))=w ((0+(j.val:ℤ))+1)
    congr 1
    omega
  rw [e,←Measure.map_map (word_read_meas _ _) (st 1).measurable,(st 1).map_eq]
  rfl

/-- Real mass of a specified word under the finite-window marginal. -/
def wordWeight (P : Measure GridWord) (m : ℕ) (u : WindowWord m) : ℝ :=
  (wordMarginal P m).real {u}

/-- Real mass of a specified pair of successive overlapping windows. -/
def appendFlow (P : Measure GridWord) (m : ℕ) (u v : WindowWord m) : ℝ :=
  (wordJoint P m).real {(u,v)}

private theorem finite_atoms {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : Measure X) [IsFiniteMeasure μ] (s : Finset X) :
    (∑ x∈s,μ.real {x})=μ.real (s:Set X) := by
  have h := congrArg ENNReal.toReal (sum_measure_singleton (μ:=μ) (s:=s))
  simpa only [Measure.real,ENNReal.toReal_sum (fun x _=>measure_ne_top _ _)] using h

theorem word_weight_total (P : Measure GridWord) [IsProbabilityMeasure P] (m : ℕ) :
    (∑ u,wordWeight P m u)=1 := by
  rw [show (∑ u,wordWeight P m u)=(∑ u∈Finset.univ,(wordMarginal P m).real {u}) from rfl,
    finite_atoms,Finset.coe_univ]
  simp [Measure.real]

/-- The two margins of the literal consecutive-word flow, in real units. -/
theorem append_flow_row (P : Measure GridWord) [IsProbabilityMeasure P] (m : ℕ) (u : WindowWord m) :
    (∑ v,appendFlow P m u v)=wordWeight P m u := by
  let s := Finset.univ.image (fun v : WindowWord m=>(u,v))
  have e : (s:Set (WindowWord m×WindowWord m))=Prod.fst ⁻¹' {u} := by
    ext v;cases v; simp [s,eq_comm]
  have inj : Set.InjOn (fun v : WindowWord m=>(u,v)) (↑(Finset.univ : Finset (WindowWord m))) :=
    fun _ _ _ _ h=>congrArg Prod.snd h
  unfold appendFlow wordWeight
  rw [←Finset.sum_image (f:=fun z : WindowWord m×WindowWord m=>(wordJoint P m).real
    {z}) inj,finite_atoms,e]
  unfold Measure.real
  rw [←Measure.map_apply measurable_fst (measurableSet_singleton _),word_joint_fst]

theorem append_flow_col (P : Measure GridWord) [IsProbabilityMeasure P] (st : stationaryGrid P)
    (m : ℕ) (v : WindowWord m) :
    (∑ u,appendFlow P m u v)=wordWeight P m v := by
  let s := Finset.univ.image (fun u : WindowWord m=>(u,v))
  have e : (s:Set (WindowWord m×WindowWord m))=Prod.snd ⁻¹' {v} := by
    ext u;cases u; simp [s,eq_comm]
  have inj : Set.InjOn (fun u : WindowWord m=>(u,v)) (↑(Finset.univ : Finset (WindowWord m))) :=
    fun _ _ _ _ h=>congrArg Prod.fst h
  unfold appendFlow wordWeight
  rw [←Finset.sum_image (f:=fun z : WindowWord m×WindowWord m=>(wordJoint P m).real
    {z}) inj,finite_atoms,e]
  unfold Measure.real
  rw [←Measure.map_apply measurable_snd (measurableSet_singleton _),word_joint_snd _ st]

/-- No padded or zero-mass word states appear in the native chain. -/
abbrev PositiveWord (P : Measure GridWord) (m : ℕ) :=
  {u : WindowWord m // 0<wordWeight P m u}

private theorem weight_zero_outside {P : Measure GridWord} {m : ℕ} {w : WindowWord m}
    (out : ¬0<wordWeight P m w) : wordWeight P m w=0 :=
  le_antisymm (le_of_not_gt out) ENNReal.toReal_nonneg

private theorem sum_used (P : Measure GridWord) (m : ℕ) (f : WindowWord m → ℝ)
    (zero : ∀ w,¬0<wordWeight P m w → f w = 0) :
    (∑ w : PositiveWord P m,f w.val)=∑ w,f w := by
  rw [←Finset.sum_subtype (Finset.univ.filter (fun w=>0<wordWeight P m w)) (by simp) f]
  apply Finset.sum_subset (Finset.filter_subset ..)
  intro i _ hi
  exact zero i (fun e=>hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩))

/-- Stationary marginal mass assigned to a positive-mass word state. -/
def wordPi (P : Measure GridWord) (m : ℕ) (u : PositiveWord P m) : ℝ := wordWeight P m u

/-- Conditional transition probability to the next overlapping word, normalized by the initial
word mass. -/
def appendKernel (P : Measure GridWord) (m : ℕ) (u v : PositiveWord P m) : ℝ :=
  appendFlow P m u v/wordPi P m u

theorem word_pi_pos (P : Measure GridWord) (m : ℕ) (u : PositiveWord P m) :
    0<wordPi P m u := u.property

theorem word_pi_total (P : Measure GridWord) [IsProbabilityMeasure P] (m : ℕ) :
    (∑ u,wordPi P m u)=1 := by
  unfold wordPi
  rw [sum_used P m _ (fun _ h=>weight_zero_outside h),word_weight_total]

private theorem append_flow_nonneg (P : Measure GridWord) (m : ℕ) (u v : WindowWord m) :
    0≤appendFlow P m u v := ENNReal.toReal_nonneg

private theorem append_flow_out_right (P : Measure GridWord) [IsProbabilityMeasure P]
    (st : stationaryGrid P) (m : ℕ) (u v : WindowWord m) (out : ¬0<wordWeight P m v) :
    appendFlow P m u v=0 := by
  have small := Finset.single_le_sum (s:=Finset.univ) (f:=fun i=>appendFlow P m i v)
    (fun _ _=>append_flow_nonneg ..) (Finset.mem_univ u)
  rw [append_flow_col P st,weight_zero_outside out] at small
  exact le_antisymm small (append_flow_nonneg ..)

private theorem append_flow_out_left (P : Measure GridWord) [IsProbabilityMeasure P]
    (m : ℕ) (u v : WindowWord m) (out : ¬0<wordWeight P m u) :
    appendFlow P m u v=0 := by
  have small := Finset.single_le_sum (s:=Finset.univ) (f:=fun j=>appendFlow P m u j)
    (fun _ _=>append_flow_nonneg ..) (Finset.mem_univ v)
  rw [append_flow_row,weight_zero_outside out] at small
  exact le_antisymm small (append_flow_nonneg ..)

theorem append_kernel_nonneg (P : Measure GridWord) (m : ℕ) (u v : PositiveWord P m) :
    0≤appendKernel P m u v :=
  div_nonneg (append_flow_nonneg ..) u.property.le

/-- Actual conditional shift-and-append normalizes on precisely the
positive-mass states, with no lost conditional mass. -/
theorem append_kernel_row (P : Measure GridWord) [IsProbabilityMeasure P] (st : stationaryGrid P)
    (m : ℕ) (u : PositiveWord P m) :
    (∑ v,appendKernel P m u v)=1 := by
  unfold appendKernel wordPi
  rw [←Finset.sum_div,sum_used P m _ (fun _ h=>append_flow_out_right P st m _ _ h),append_flow_row,
    div_self u.property.ne']

theorem append_kernel_stationary (P : Measure GridWord) [IsProbabilityMeasure P] (st :
    stationaryGrid P)
    (m : ℕ) (v : PositiveWord P m) :
    (∑ u,wordPi P m u*appendKernel P m u v)=wordPi P m v := by
  have h (u : PositiveWord P m) : wordPi P m u*appendKernel P m u v=appendFlow P m u v := by
    unfold appendKernel
    field_simp [(word_pi_pos P m u).ne']
  simp_rw [h]
  rw [sum_used P m _ (fun _ h=>append_flow_out_left P m _ _ h),append_flow_col P st]
  rfl

/-- A positive transition is exactly a possible observed consecutive
word pair, hence cannot violate shift-and-append geometry. -/
theorem append_kernel_overlap (P : Measure GridWord) (m : ℕ) {u v : PositiveWord P m}
    (h : 0 < appendKernel P m u v) {j : ℕ} (hj : j + 1 < m) :
    u.val ⟨j+1,hj⟩=v.val ⟨j,by omega⟩ := by
  by_contra bad
  have e : (fun w=>(wordRead m 0 w,wordRead m 1 w)) ⁻¹'
       ({(u.val,v.val)}:Set (WindowWord m×WindowWord m))=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro w hw
    have q : (wordRead m 0 w,wordRead m 1 w)=(u.val,v.val) := hw
    have l := congrFun (congrArg Prod.fst q) ⟨j+1,hj⟩
    have r := congrFun (congrArg Prod.snd q) ⟨j,by omega⟩
    have z : wordRead m 0 w ⟨j+1,hj⟩=wordRead m 1 w ⟨j,by omega⟩ := by
      unfold wordRead
      congr 1
      simp only [Int.natCast_succ,zero_add]
      omega
    exact bad ((l.symm.trans z).trans r)
  unfold appendKernel appendFlow Measure.real wordJoint at h
  rw [Measure.map_apply (word_pair_meas m) (measurableSet_singleton _),e,measure_empty,
    ENNReal.toReal_zero,zero_div] at h
  exact (lt_irrefl _ h)

/-- Positive observed mass of a first label produces an actual used
word state carrying that label, not a dummy support point. -/
theorem word_head_used (P : Measure GridWord) [IsProbabilityMeasure P]
    {m : ℕ} (hm : 0 < m) (b : Bool) (pos : 0 < P.real {w | w 0=b}) :
    ∃ u : PositiveWord P m,u.val ⟨0,hm⟩=b := by
  let H : Set (WindowWord m) := {u | u ⟨0,hm⟩=b}
  have mH : MeasurableSet H := measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  have mass : 0<(wordMarginal P m).real H := by
    unfold Measure.real wordMarginal
    have eq : wordRead m 0 ⁻¹' H={w | w 0=b} := by
      ext w
      change w (0+((0:ℕ):ℤ))=b ↔ w 0=b
      simp
    rw [Measure.map_apply (word_read_meas _ _) mH,eq]
    exact pos
  by_contra! no
  let D := Finset.univ.filter (fun u : WindowWord m=>u ⟨0,hm⟩=b)
  have e : (D:Set (WindowWord m))=H := by ext u; simp [H,D]
  have z (u) (hu : u∈D) : (wordMarginal P m).real {u}=0 :=
    weight_zero_outside (P:=P) (m:=m) (w:=u) (fun h=>no ⟨u,h⟩ ((Finset.mem_filter.mp hu).2))
  have q := Finset.sum_eq_zero (s:=D) z
  rw [finite_atoms,e] at q
  exact mass.ne' q

/-- The sampled binary law is literally the stationary original movie
on the h-grid, not a fitted empirical grid. -/
def idealGrid (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c) (h : ℝ) : Measure GridWord :=
  (idealPath k c hc).map (sample h)

instance ideal_grid_prob (k c hc h) : IsProbabilityMeasure (idealGrid k c hc h) :=
  (Measure.isProbabilityMeasure_map_iff (sample_measurable h).aemeasurable).mpr inferInstance

theorem ideal_grid_stationary (k c hc h) : stationaryGrid (idealGrid k c hc h) :=
  grid_stationary_of_line _ (ideal_native_stationary k c hc) h

end
end U12B316
