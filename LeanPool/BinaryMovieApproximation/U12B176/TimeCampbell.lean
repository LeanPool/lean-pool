/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B176.TimedCells

/-! Native physical Campbell intensity for every measurable subset
of a unit time cell, retaining the true ordered microscopic edge.
This theorem is on time and edge, not on a displaced future/past path. -/

@[expose] public section
namespace U12B176
open A62U12.Ideal A62U12.Path U12B172 Set MeasureTheory Filter
open scoped ENNReal Topology Function
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Open time interval between the two dyadic cell endpoints. -/
def cellTime (n i : ℕ) := Ioo (beginning n i) (ending n i)

theorem cellTime_subset (n : ℕ) (i : Fin (2 ^ n)) : cellTime n i.val⊆Ioo 0 1 := by
  intro t h
  have a0 : 0≤beginning n i.val := mul_nonneg (Nat.cast_nonneg _) (mesh_pos n).le
  have ib : ((i.val+1 : ℕ):ℝ)≤(2:ℝ)^n := by exact_mod_cast i.isLt
  have b1 : ending n i.val≤1 := by
    rw [ending_next,beginning,mesh]
    have h : 0<(2:ℝ)^n := by positivity
    rwa [mul_one_div,div_le_one h]
  exact ⟨a0.trans_lt h.1,h.2.trans_le b1⟩

theorem cellTime_disjoint (n : ℕ) :
    Pairwise (Disjoint on (fun i : Fin (2 ^ n) => cellTime n i.val)) := by
  have cut {i j : Fin (2 ^ n)} (lt : i < j) :
    Disjoint (cellTime n i.val) (cellTime n j.val) := by
    apply disjoint_left.mpr
    intro t hi hj
    have w : ending n i.val ≤ beginning n j.val := by
      rw [ending_next]
      exact
        mul_le_mul_of_nonneg_right (by exact_mod_cast (show i.val + 1 ≤ j.val from lt))
          (mesh_pos n).le
    exact (hi.2.trans (w.trans_lt hj.1)).false
  intro i j ne
  rcases lt_or_gt_of_ne ne with h | h
  · exact cut h
  · exact (cut h).symm

theorem cellTime_partition (n : ℕ) {E : Set ℝ} (mE : MeasurableSet E) :
    (∑ i : Fin (2^n),volume (E∩cellTime n i.val))=volume (E∩Ioo 0 1) := by
  let B (i : Fin (2^n)) := E∩cellTime n i.val
  have h : (⋃ i,B i)⊆E∩Ioo 0 1 := by
    rintro t ht
    obtain ⟨i,hi⟩:=mem_iUnion.mp ht
    exact ⟨hi.1,cellTime_subset n i hi.2⟩
  have cut : (E∩Ioo 0 1) \ (⋃ i,B i)⊆range (fun i : Fin (2^n)=>beginning n i.val) := by
    rintro t ⟨⟨he,ht⟩,hn⟩
    obtain ⟨i,lo,hi⟩:=dyad_locate ht n
    refine ⟨i,le_antisymm lo ?_⟩
    by_contra p
    exact hn (mem_iUnion.mpr ⟨i,he,lt_of_not_ge p,hi⟩)
  have nul : volume ((E∩Ioo 0 1) \ (⋃ i,B i))=0 :=
    measure_mono_null cut ((finite_range _).countable.measure_zero _)
  change (∑ i,volume (B i))=_
  calc
    _=(∑' i : Fin (2^n),volume (B i)) := (tsum_fintype (fun i : Fin (2^n)=>volume (B i))).symm
    _=volume (⋃ i,B i) := (measure_iUnion (μ:=volume) (f:=B)
      (fun _ _ ne=>(cellTime_disjoint n ne).mono inter_subset_right inter_subset_right)
      (fun _=>mE.inter measurableSet_Ioo)).symm
    _=_ := measure_eq_measure_of_null_sdiff h nul

theorem relative_cell_volume (n i : ℕ) {E : Set ℝ} (mE : MeasurableSet E) :
    volume (relative (beginning n i) E∩Ioo 0 (mesh n))=volume (E∩cellTime n i) := by
  have hs : MeasurableSet (E∩cellTime n i) := mE.inter measurableSet_Ioo
  have mp := measurePreserving_add_left volume (beginning n i)
  have eq : relative (beginning n i) E∩Ioo 0 (mesh n)=
      (fun s=>beginning n i+s) ⁻¹' (E∩cellTime n i) := by
    ext s
    change (beginning n i+s∈E ∧ 0<s ∧ s<mesh n)↔
      beginning n i+s∈E ∧ beginning n i<beginning n i+s ∧
      beginning n i+s<beginning n i+mesh n
    simp
  rw [eq]
  exact mp.measure_preimage hs.nullMeasurableSet

variable (C : Rival X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

/-- Stationary flux of jumps directed from `x` to `e`, as an extended nonnegative real. -/
def directedFlux (x e : X) : ℝ≥0∞ := ENNReal.ofReal (C.π x*C.rate x e)

/-- No-jump survival factor for a whole dyadic cell at state `x`. -/
def floorFactor (n : ℕ) (x : X) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-exits C x*mesh n))

include law in
theorem native_marked_cell_bounds (n i : ℕ) (x e : X) {E : Set ℝ} (mE : MeasurableSet E) :
    floorFactor C n x*directedFlux C x e*volume (E∩cellTime n i)≤P (markedCell n i x e E) ∧
    P (markedCell n i x e E)≤directedFlux C x e*volume (E∩cellTime n i) := by
  let E' := relative (beginning n i) E
  let A := E'∩Ioo 0 (mesh n)
  have mm : MeasurableSet E' := (measurable_const.add measurable_id) mE
  have stat := native_time_shift C P law x (beginning n i)
  have p : P (markedCell n i x e E)=P (firstMarked (mesh n) x e E') :=
    stat.measure_preimage (firstMarked_meas _ _ _ mm).nullMeasurableSet
  rw [p,native_marked_first_mass C P law (mesh n) (mesh_pos n).le x e mm,
    ←relative_cell_volume n i mE]
  have lo (t : ℝ) (ht : t∈A) : floorFactor C n x*ENNReal.ofReal (C.rate x e)≤
      ENNReal.ofReal (nativeRace C x e t) := by
    rw [floorFactor,←ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
      have z := mul_le_mul_of_nonpos_left ht.2.2.le (neg_nonpos.mpr (C.live x).le)
      exact z)) (C.nonneg ..)
  have hi (t : ℝ) (ht : t∈A) : ENNReal.ofReal (nativeRace C x e t)≤ENNReal.ofReal (C.rate x e) := by
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_of_le_one_left (C.nonneg ..)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
        (C.live x).le) ht.2.1.le))
  have mA : MeasurableSet A := mm.inter measurableSet_Ioo
  have loI := setLIntegral_mono' (μ:=volume) mA lo
  have hiI := setLIntegral_mono' (μ:=volume) mA hi
  rw [setLIntegral_const] at loI hiI
  have π : ENNReal.ofReal (C.π x)*ENNReal.ofReal (C.rate x e)=directedFlux C x e :=
    (ENNReal.ofReal_mul (C.positive x).le).symm
  constructor
  · calc
      _=ENNReal.ofReal (C.π x) * ((floorFactor C n x * ENNReal.ofReal (C.rate x e))*volume A) := by
        rw [←π]
        ac_rfl
      _≤_ := mul_le_mul_right loI _
  · calc
      _≤ENNReal.ofReal (C.π x) * (ENNReal.ofReal (C.rate x e)*volume A) := mul_le_mul_right hiI _
      _=_ := by rw [←mul_assoc,π]

include law in
theorem native_marked_lower_upper (n : ℕ) (x e : X) {E : Set ℝ} (mE : MeasurableSet E) :
    floorFactor C n x*(directedFlux C x e*volume (E∩Ioo 0 1))≤
      (∫⁻ f,observedMarked n x e E f ∂P) ∧
    (∫⁻ f,observedMarked n x e E f ∂P)≤directedFlux C x e*volume (E∩Ioo 0 1) := by
  unfold observedMarked
  rw [lintegral_finsetSum _ (fun i _=>measurable_const.indicator (marked_cell_meas n i.val x e mE))]
  have v (i : Fin (2^n)) :
      (∫⁻ f,(markedCell n i.val x e E).indicator (fun _=>1) f ∂P)=P (markedCell n i.val x e E) := by
    rw [lintegral_indicator (marked_cell_meas n i.val x e mE),setLIntegral_one]
  simp_rw [v]
  rw [←cellTime_partition n mE]
  simp only [Finset.mul_sum,←mul_assoc,Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum (fun i _=>(native_marked_cell_bounds C P law n i.val x e mE).1)
  · exact Finset.sum_le_sum (fun i _=>(native_marked_cell_bounds C P law n i.val x e mE).2)

include law in
theorem native_marked_flux_limit (x e : X) {E : Set ℝ} (mE : MeasurableSet E) :
    Tendsto (fun n => ∫⁻ f, observedMarked n x e E f ∂P) atTop
      (𝓝 (directedFlux C x e * volume (E ∩ Ioo 0 1))) := by
  have f : Tendsto (fun n => floorFactor C n x) atTop (𝓝 1) := by
    have rr :=
      (Real.continuous_exp.continuousAt.tendsto.comp ((mesh_lim).const_mul (-exits C x)))
    simpa [floorFactor, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp rr
  let A := directedFlux C x e * volume (E ∩ Ioo 0 1)
  have low : Tendsto (fun n => floorFactor C n x * A) atTop (𝓝 A) := by
    simpa using ENNReal.Tendsto.mul_const (b := A) f (Or.inl one_ne_zero)
  exact
    tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds
      (fun n => (native_marked_lower_upper C P law n x e mE).1)
      (fun n => (native_marked_lower_upper C P law n x e mE).2)

include law in
/-- Exact stationary physical Campbell intensity of all true directed
microjumps in every measurable time subset of the unit cell. -/
theorem native_time_campbell (x e : X) {E : Set ℝ} (mE : MeasurableSet E) :
    (∫⁻ f,((jumpSet f x e∩E).ncard:ℝ≥0∞) ∂P)=directedFlux C x e*volume (E∩Ioo 0 1) := by
  have hA := good_ae C P law x e
  calc
    _=(∫⁻ f,⨆ n,observedMarked n x e E f ∂P) :=
      lintegral_congr_ae (hA.mono (fun _ h=>(marked_count_sup h E).symm))
    _=⨆ n,∫⁻ f,observedMarked n x e E f ∂P := by
      apply lintegral_iSup_ae (fun n=>observedMarked_meas n x e mE)
      intro n
      exact hA.mono (fun _ h=>marked_count_mono h E (Nat.le_succ n))
    _=_ := iSup_eq_of_tendsto
      (fun _ _ h=>lintegral_mono_ae (hA.mono (fun _ g=>marked_count_mono g E h)))
      (native_marked_flux_limit C P law x e mE)

end
end U12B176
