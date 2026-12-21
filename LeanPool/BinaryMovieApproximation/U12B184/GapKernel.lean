/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B184.WindowKernel

/-! The exact joint full microscopic gap, successor, and actual
postjump future kernel under a native state-at-zero pin. -/

@[expose] public section
namespace U12B184
open A62U12.Ideal A62U12.Path U12B172 U12B176 U12B179 U12B182 MeasureTheory Set Filter
open scoped ENNReal Topology Function
noncomputable section



variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Holding-time measure for a jump from `x` to `e`, with native race density on positive times. -/
def gapLaw (C : Rival X) (x e : X) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun t=>ENNReal.ofReal (nativeRace C x e t))

omit [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem gapLaw_apply (C : Rival X) (x e : X) {E : Set ℝ} (mE : MeasurableSet E) :
    gapLaw C x e E=∫⁻ t in E∩Ioi 0,ENNReal.ofReal (nativeRace C x e t) := by
  rw [gapLaw,withDensity_apply _ mE,Measure.restrict_restrict mE]

omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem gapLaw_mass (C : Rival X) (x e : X) :
    gapLaw C x e univ=ENNReal.ofReal (C.rate x e/exits C x) := by
  rw [gapLaw_apply C x e MeasurableSet.univ,univ_inter,←ofReal_integral_eq_lintegral_ofReal,
    entire_race_mass C x e]
  · exact race_integrable C x e
  · exact ae_of_all _ (fun _=>mul_nonneg (Real.exp_pos _).le (C.nonneg ..))

omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem gapLaw_finite (C : Rival X) (x e : X) : IsFiniteMeasure (gapLaw C x e) :=
  ⟨by rw [gapLaw_mass]; exact ENNReal.ofReal_lt_top⟩

omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem gapLaw_mass_sum (C : Rival X) (x : X) : (∑ e,gapLaw C x e univ)=1 := by
  simp_rw [gapLaw_mass]
  rw [←ENNReal.ofReal_sum_of_nonneg (s:=Finset.univ) (f:=fun e=>C.rate x e/exits C x)
    (fun e _=>div_nonneg (C.nonneg x e) (C.live x).le),
    ←Finset.sum_div]
  change ENNReal.ofReal (exits C x/exits C x)=1
  have n : exits C x≠0 := (show 0<exits C x from C.live x).ne'
  rw [div_self n,ENNReal.ofReal_one]

variable (C : Rival X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

/-- Law of the first waiting time, destination, and residual movie under the pinned future. -/
def realFirst (x : X) : Measure (ℝ×(X×PositiveRay X)) := (pinnedFuture C P x).map (firstRec x)

include law in
omit [IsProbabilityMeasure P] in
theorem realFirst_probability (x : X) : IsProbabilityMeasure (realFirst C P x) := by
  constructor
  rw [realFirst,Measure.map_apply (firstRec_meas x) MeasurableSet.univ,preimage_univ]
  exact (pinnedFuture_probability C P law x).measure_univ

include law in
theorem realFirst_window (x e : X) (h : ℝ) (hh : 0 < h) {E : Set ℝ} (mE : MeasurableSet E)
    {B : Set (PositiveRay X)} (mB : MeasurableSet B) :
    realFirst C P x ((E∩Ioo 0 h) ×ˢ ({e} ×ˢ B)) =
      gapLaw C x e (E∩Ioo 0 h)*pinnedFuture C P e B := by
  rw [realFirst,Measure.map_apply (firstRec_meas x) ((mE.inter measurableSet_Ioo).prod
    ((measurableSet_singleton e).prod mB)),←windowLaw_apply C P x e h E mB,
    exact_window_ray C P law x e h hh mE,_root_.smul_apply,smul_eq_mul,
    gapLaw_apply C x e (mE.inter measurableSet_Ioo),
    inter_eq_left.mpr (inter_subset_right.trans Ioo_subset_Ioi_self)]

include law in
theorem realFirst_pos_rect (x e : X) {E : Set ℝ} (mE : MeasurableSet E)
    {B : Set (PositiveRay X)} (mB : MeasurableSet B) :
    realFirst C P x ((E∩Ioi 0) ×ˢ ({e} ×ˢ B))=gapLaw C x e E*pinnedFuture C P e B := by
  let D (n : ℕ) := E∩Ioo 0 (horizon n)
  have mono : Monotone D := by
    intro i j h
    have q : (i:ℝ)≤(j:ℝ) := by exact_mod_cast h
    exact inter_subset_inter_right _ (Ioo_subset_Ioo_right (by unfold horizon;linarith))
  have covers : (⋃ n,D n)=E∩Ioi 0 := by
    ext t
    constructor
    · intro m
      obtain ⟨n,te,th⟩:=mem_iUnion.mp m
      exact ⟨te,th.1⟩
    · rintro ⟨te,t0⟩
      obtain ⟨n,nt⟩:=exists_nat_gt t
      exact mem_iUnion.mpr ⟨n,te,t0,by unfold horizon;linarith⟩
  have mc : Monotone (fun n=>D n ×ˢ ({e} ×ˢ B)) := fun _ _ h=>prod_mono (mono h) Subset.rfl
  have mass : gapLaw C x e (E∩Ioi 0)=gapLaw C x e E := by
    rw [gapLaw_apply C x e (mE.inter measurableSet_Ioi),gapLaw_apply C x e
      mE,inter_assoc,inter_self]
  rw [←covers,iUnion_prod_const,mc.measure_iUnion]
  have eq (n : ℕ) : realFirst C P x (D n ×ˢ ({e} ×ˢ B))=gapLaw C x e (D n)*pinnedFuture C P e B :=
    realFirst_window C P law x e (horizon n) (horizon_pos n) mE mB
  simp_rw [eq]
  rw [←ENNReal.iSup_mul,←mono.measure_iUnion,covers,mass]

/-- Mix the holding-time law for each destination with its independent pinned future. -/
def kernel (x : X) : Measure (ℝ×(X×PositiveRay X)) :=
  ∑ e,(gapLaw C x e).prod ((pinnedFuture C P e).map (Prod.mk e))

include law in
omit [IsProbabilityMeasure P] in
theorem kernel_rect (x e : X) {E : Set ℝ} (_mE : MeasurableSet E)
    {B : Set (PositiveRay X)} (mB : MeasurableSet B) :
    kernel C P x (E ×ˢ ({e} ×ˢ B))=gapLaw C x e E*pinnedFuture C P e B := by
  have one (j : X) : ((gapLaw C x j).prod ((pinnedFuture C P j).map (Prod.mk j)))
      (E ×ˢ ({e} ×ˢ B))=if j=e then gapLaw C x j E*pinnedFuture C P j B else 0 := by
    let _ : IsProbabilityMeasure (pinnedFuture C P j) := pinnedFuture_probability C P law j
    rw [Measure.prod_prod,Measure.map_apply measurable_prodMk_left
      ((measurableSet_singleton e).prod mB)]
    by_cases ne : j=e
    · rw [ite_eq_left ne,show Prod.mk j ⁻¹' ({e}×ˢ B)=B by ext f;simp [ne]]
    · rw [ite_eq_right ne,show Prod.mk j ⁻¹' ({e}×ˢ B)=∅ by ext f;simp [ne],measure_empty,mul_zero]
  rw [kernel,_root_.sum_apply (Finset.univ : Finset X) _ _]
  simp [one]

include law in
omit [IsProbabilityMeasure P] in
theorem kernel_total (x : X) : kernel C P x univ = 1 := by
  rw [kernel, _root_.sum_apply (Finset.univ : Finset X) _ _]
  have h (e : X) :
    ((gapLaw C x e).prod ((pinnedFuture C P e).map (Prod.mk e))) univ = gapLaw C x e univ := by
    let _ : IsProbabilityMeasure (pinnedFuture C P e) := pinnedFuture_probability C P law e
    rw [← univ_prod_univ, Measure.prod_prod,
      Measure.map_apply measurable_prodMk_left MeasurableSet.univ, preimage_univ,
      (pinnedFuture_probability C P law e).measure_univ, mul_one]
  simp_rw [h]
  exact gapLaw_mass_sum C x

include law in
/-- Exact probability law of the literal first positive gap, its
read state, and the whole physical shifted future under the native pin. -/
theorem native_first_kernel (x : X) : realFirst C P x=kernel C P x := by
  let _ : IsProbabilityMeasure (realFirst C P x) := realFirst_probability C P law x
  let S : Set (ℝ×(X×PositiveRay X)) := Prod.fst ⁻¹' Ioi 0
  have rest : (realFirst C P x).restrict S=kernel C P x := by
    apply Measure.ext_prod₃
    intro E L B mE mL mB
    let A (e : L) := E ×ˢ ({(e:X)} ×ˢ B)
    have ex : E ×ˢ (L ×ˢ B)=⋃ e : L,A e := by
      ext p
      constructor
      · intro hp
        exact mem_iUnion.mpr ⟨⟨p.2.1,hp.2.1⟩,hp.1,mem_singleton _,hp.2.2⟩
      · intro hp
        obtain ⟨e,he⟩:=mem_iUnion.mp hp
        exact ⟨he.1,(mem_singleton_iff.mp he.2.1).symm ▸ e.property,he.2.2⟩
    have dis : Pairwise (Disjoint on A) := fun e j ne=>disjoint_left.mpr (fun p he hj=>
      ne (Subtype.ext ((mem_singleton_iff.mp he.2.1).symm.trans (mem_singleton_iff.mp hj.2.1))))
    have mA (e : L) : MeasurableSet (A e) := mE.prod ((measurableSet_singleton _).prod mB)
    rw [ex,measure_iUnion dis mA,measure_iUnion dis mA]
    apply tsum_congr
    intro e
    rw [Measure.restrict_apply (mA e),show A e∩S=(E∩Ioi 0) ×ˢ ({(e:X)} ×ˢ B) by
      ext z; simp only [A,S,mem_inter_iff,mem_prod,mem_preimage];tauto,
      realFirst_pos_rect C P law x (e:X) mE mB,kernel_rect C P law x (e:X) mE mB]
  have eq := Measure.eq_of_le_of_measure_univ_eq
    (Measure.restrict_le_self (μ:=realFirst C P x)
      (s:=S)) (by rw [rest,kernel_total C P law,measure_univ])
  exact eq.symm.trans rest

end
end U12B184
