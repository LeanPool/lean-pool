/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B182.NativeCounting

/-! Bilateral recurrence of the actual stationary physical colour
entrances, without ergodicity, renewal or independent visits. -/

@[expose] public section
namespace U12B182
open A62U12.Ideal A62U12.Path U12B172 U12B176 U12B179 Set MeasureTheory Filter
open scoped ENNReal Topology Function
noncomputable section



variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

omit [Fintype X] in
omit [DecidableEq X] in
theorem ingress_exists_meas [Finite X] {Y : Type*} [MeasurableSpace Y] (d : X → Bool)
    {F : Y → RegularPath X} (mF : Measurable F) {H : Set (ℝ × Y)} (mH : MeasurableSet H) :
    MeasurableSet {p : Y | ∃ s,ingress d (F p) s ∧ (s,p)∈H} := by
  classical
  let : Fintype X := Fintype.ofFinite X
  let hit (x e : X) (a b : ℚ) := {p : Y | (d x=false ∧ d e=true) ∧
    F p∈fired a b x e ∧ (clock a b x (F p),p)∈H}
  have eq : {p : Y | ∃ s,ingress d (F p) s ∧ (s,p)∈H}=⋃ x,⋃ e,⋃ a,⋃ b,hit x e a b := by
    ext p
    simp only [mem_ofPred_eq,mem_iUnion]
    constructor
    · rintro ⟨s,⟨x,e,hx,he,g⟩,h⟩
      obtain ⟨a,b,v,eq⟩:=(jump_clock_iff (F p) x e s).mp g
      exact ⟨x,e,a,b,⟨hx,he⟩,v,eq.symm ▸ h⟩
    · rintro ⟨x,e,a,b,⟨hx,he⟩,v,g⟩
      exact ⟨_,⟨x,e,hx,he,(jump_clock_iff _ _ _ _).mpr ⟨a,b,v,rfl⟩⟩,g⟩
  rw [eq]
  exact MeasurableSet.iUnion (fun x=>MeasurableSet.iUnion (fun e=>MeasurableSet.iUnion (fun a=>
    MeasurableSet.iUnion (fun b=>(MeasurableSet.const _).inter
      (((fired_meas _ _ x e).preimage mF).inter
        (mH.preimage (((clock_meas _ _ x).comp mF).prodMk measurable_id)))))))

/-- Strict temporal ordering in the selected forward or backward direction. -/
def moves (fw : Bool) (t s : ℝ) := if fw then t<s else s<t

theorem moves_shift (fw : Bool) (a t s : ℝ) :
    moves fw (a+t) (a+s)↔moves fw t s := by cases fw <;> simp [moves]

/-- An entrance exists strictly beyond the indicated time in the chosen direction. -/
def ahead (d : X → Bool) (fw : Bool) (f : RegularPath X) (t : ℝ) :=
  ∃ s,ingress d f s ∧ moves fw t s

omit [Fintype X] in
omit [DecidableEq X] in
theorem ahead_joint_meas [Finite X] (d : X → Bool) (fw : Bool) :
    MeasurableSet {p : ℝ×RegularPath X | ahead d fw p.2 p.1} := by
  classical
  let : Fintype X := Fintype.ofFinite X
  have h : MeasurableSet {z : ℝ×(ℝ×RegularPath X) | moves fw z.2.1 z.1} := by
    cases fw
    · exact measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd)
    · exact measurableSet_lt (measurable_fst.comp measurable_snd) measurable_fst
  exact ingress_exists_meas d measurable_snd h

omit [Fintype X] in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem ahead_shift [Finite X] (d : X → Bool) (fw : Bool) (f : RegularPath X) (a t : ℝ) :
    ahead d fw (timeShift a f) t↔ahead d fw f (a+t) := by
  classical
  let : Fintype X := Fintype.ofFinite X
  unfold ahead
  constructor
  · rintro ⟨s,v,w⟩
    exact ⟨a+s,(ingress_shift d f a s).mp v,(moves_shift fw a t s).mpr w⟩
  · rintro ⟨s,v,w⟩
    have z : a+(s-a)=s := by ring
    exact ⟨s-a,(ingress_shift d f a (s-a)).mpr (z.symm ▸ v),
      (moves_shift fw a t (s-a)).mp (z.symm ▸ w)⟩

/-- Paths with an entrance in the unit cell but no subsequent entrance in the specified
direction. -/
def terminalCell (d : X → Bool) (fw : Bool) (a : ℝ) :=
  {f : RegularPath X | ∃ t,ingress d f t ∧ t∈unitCell a ∧ ¬ahead d fw f t}

omit [DecidableEq X] in
omit [Fintype X] in
theorem terminalCell_meas (d : X → Bool) (fw : Bool) (a : ℝ) [Finite X] :
    MeasurableSet (terminalCell d fw a) := by
  classical
  let := Fintype.ofFinite X
  exact
    ingress_exists_meas d measurable_id
        ((measurableSet_Ico.preimage measurable_fst).inter (ahead_joint_meas d fw).compl)

omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem terminal_unique {d : X → Bool} {fw : Bool} {f : RegularPath X} {t s : ℝ}
    (p : ingress d f t) (q : ingress d f s) (hp : ¬ahead d fw f t) (hq : ¬ahead d fw f s) :
    t=s := by
  by_contra h
  obtain lt|gt:=lt_or_gt_of_ne h
  · cases fw
    · exact hq ⟨t,p,lt⟩
    · exact hp ⟨s,q,lt⟩
  · cases fw
    · exact hp ⟨s,q,gt⟩
    · exact hq ⟨t,p,gt⟩

theorem cell_floor {t : ℝ} {i : ℤ} : t∈unitCell (i:ℝ)↔⌊t⌋=i :=
  Int.floor_eq_iff.symm

omit [DecidableEq X] [Fintype X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem terminal_disjoint (d : X → Bool) (fw : Bool) :
    Pairwise (Disjoint on (fun i : ℤ=>terminalCell (X:=X) d fw (i:ℝ))) := by
  intro i j ne
  apply disjoint_left.mpr
  rintro f ⟨t,p,ti,hp⟩ ⟨s,q,sj,hq⟩
  have z := terminal_unique p q hp hq
  subst s
  exact ne ((cell_floor.mp ti).symm.trans (cell_floor.mp sj))

omit [Fintype X] in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem terminal_shift [Finite X] (d : X → Bool) (fw : Bool) (a : ℝ) :
    timeShift a ⁻¹' terminalCell d fw 0=terminalCell d fw a := by
  classical
  let : Fintype X := Fintype.ofFinite X
  ext f
  constructor
  · rintro ⟨t,h,ht,no⟩
    exact ⟨a+t,(ingress_shift d f a t).mp h,
      ⟨by have l:=ht.1; linarith,by have u:=ht.2;linarith⟩,
      fun q=>no ((ahead_shift d fw f a t).mpr q)⟩
  · rintro ⟨t,h,ht,no⟩
    have z : a+(t-a)=t := by ring
    exact ⟨t-a,(ingress_shift d f a _).mpr (z.symm ▸ h),
      ⟨by have l:=ht.1;linarith,by have u:=ht.2;linarith⟩,
      fun q=>no (z ▸ (ahead_shift d fw f a _).mp q)⟩

variable (C : Rival X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

include law in
theorem terminal_mass_zero (seed : X) (d : X → Bool) (fw : Bool) (a : ℝ) :
    P (terminalCell d fw a)=0 := by
  have trans (b : ℝ) : P (terminalCell d fw b)=P (terminalCell d fw 0) := by
    rw [←terminal_shift d fw b]
    exact (native_time_shift C P law seed b).measure_preimage
      (terminalCell_meas d fw 0).nullMeasurableSet
  rw [trans a]
  by_contra h
  have small : P (⋃ i : ℤ,terminalCell d fw (i:ℝ))≤1 := by
    simpa using (measure_mono (μ:=P) (subset_univ (⋃ i : ℤ,terminalCell d fw (i:ℝ))))
  rw [measure_iUnion (terminal_disjoint d fw) (fun i=>terminalCell_meas d fw (i:ℝ))] at small
  simp_rw [trans] at small
  rw [ENNReal.tsum_const_eq_top_of_ne_zero h] at small
  exact (not_le_of_gt ENNReal.one_lt_top) small

include law in
/-- A stationary native active entrance set is unbounded on both
sides of each of its actual entrances. Constant components are allowed. -/
theorem native_recurrent (seed : X) (d : X → Bool) (fw : Bool) :
    ∀ᵐ f ∂P,∀ t,ingress d f t→ahead d fw f t := by
  rw [ae_iff]
  have sub : {f : RegularPath X | ¬∀ t,ingress d f t→ahead d fw f t}⊆
      ⋃ i : ℤ,terminalCell d fw (i:ℝ) := by
    intro f hf
    push Not at hf
    obtain ⟨t,h,v⟩:=hf
    exact mem_iUnion.mpr ⟨⌊t⌋,t,h,cell_floor.mpr rfl,v⟩
  apply measure_mono_null sub
  rw [measure_iUnion_null_iff]
  intro i
  exact terminal_mass_zero C P law seed d fw (i:ℝ)

end
end U12B182
