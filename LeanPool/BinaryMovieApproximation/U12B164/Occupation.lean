/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B155.NativeTail
public import LeanPool.BinaryMovieApproximation.U12B161.BoundaryBlock

/-! The real complete-excursion Green row at unrestricted stationary
entrance. It is an intensity measure, not a probability normalized to
an event on the observed duration. -/

@[expose] public section
namespace U12B164
open A62U12.Ideal Set Filter MeasureTheory
open A62U12.Path hiding flux
open scoped Topology
noncomputable section



variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X) (d : X → Bool)

/-- Palm entrance passage without thinning the entering edges. -/
def palm (C : Rival X) (d : X → Bool) :=
  palmPass C d (fun _ _=>1) (fun _ _=>⟨zero_le_one,le_rfl⟩)

omit [DecidableEq X] in
theorem palm_initial (i : Inside d) : (palm C d).a i=entering C d i := by
  simp [palm,palmPass,entering,colorPassage]

theorem palm_age_initial (i : Inside d) : ageRow (palm C d) 0 i=entering C d i := by
  rw [age_initial,palm_initial]

theorem palm_age_cont (i : Inside d) : Continuous (fun t=>ageRow (palm C d) t i) :=
  continuous_iff_continuousAt.mpr fun t=>(age_forward (palm C d) t i).continuousAt

theorem palm_age_integrable (i : Inside d) :
    IntegrableOn (fun t=>ageRow (palm C d) t i) (Ioi 0) := by
  apply integrableOn_Ioi_of_intervalIntegral_norm_bounded (C.π i) 0
    (b:=id) (l:=atTop) (fun t=>(palm_age_cont C d i).intervalIntegrable 0 t |>.1) tendsto_id
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  have eq : (∫ s in 0..t, ‖ageRow (palm C d) s i‖)=(∫ s in 0..t, ageRow (palm C d) s i) :=
    intervalIntegral.integral_congr (fun s hs=>Real.norm_of_nonneg
      (age_nonneg _ _ ((uIcc_of_le ht) ▸ hs).1 i))
  change (∫ s in 0..t, ‖ageRow (palm C d) s i‖)≤C.π i
  rw [eq]
  exact occupation_le_pi C d _ _ t ht i

/-- Positive-age integral of the Palm entrance row at the specified interior state. -/
def occ (i : Inside d) : ℝ := ∫ t in Ioi (0:ℝ),ageRow (palm C d) t i

theorem occ_bounds (i : Inside d) : occ C d i∈Icc 0 (C.π i) := by
  refine ⟨setIntegral_nonneg measurableSet_Ioi (fun t ht=>age_nonneg _ _ ht.le i),?_⟩
  apply le_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0
    (palm_age_integrable C d i) tendsto_id)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact occupation_le_pi C d _ _ t ht i

theorem finite_green (t : ℝ) (i : Inside d) :
    (∑ j : Inside d,(∫ s in 0..t,ageRow (palm C d) s j)*C.rate j i) -
      (∫ s in 0..t,ageRow (palm C d) s i)*exits C i=
      ageRow (palm C d) t i-entering C d i := by
  let f (j : Inside d) (s : ℝ) := ageRow (palm C d) s j*C.rate j i
  let g (s : ℝ) := ageRow (palm C d) s i*exits C i
  have fc (j) : Continuous (f j) := (palm_age_cont C d j).mul continuous_const
  have gc : Continuous g := (palm_age_cont C d i).mul continuous_const
  have sumc : Continuous (fun s=>∑ j,f j s) := continuous_finsetSum _ fun j _=>fc j
  have hd (s : ℝ) : HasDerivAt (fun s=>ageRow (palm C d) s i) ((∑ j,f j s)-g s) s := by
    have h := age_forward (palm C d) s i
    have eq : loss (palm C d) i=exits C i := color_loss C d _ _ i
    rw [eq] at h
    exact h
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=t)
    (fun s _=>hd s) ((sumc.sub gc).intervalIntegrable ..)
  rw [intervalIntegral.integral_sub (sumc.intervalIntegrable ..) (gc.intervalIntegrable ..),
    intervalIntegral.integral_finsetSum (fun j _=>(fc j).intervalIntegrable ..),
    palm_age_initial] at h
  simpa only [f,g,intervalIntegral.integral_mul_const] using h

/-- The exact untruncated balance of true killed occupation, including
the case of stationary single-color components. -/
theorem complete_green (i : Inside d) :
    (∑ j : Inside d,occ C d j*C.rate j i)-occ C d i*exits C i= -entering C d i := by
  have h (j : Inside d) : Tendsto (fun t=>(∫ s in 0..t,ageRow (palm C d) s j)) atTop
      (𝓝 (occ C d j)) :=
    intervalIntegral_tendsto_integral_Ioi 0 (palm_age_integrable C d j) tendsto_id
  have lhs := (tendsto_finsetSum (s:=Finset.univ) (fun j _=>(h j).mul_const (C.rate j i))).sub
    ((h i).mul_const (exits C i))
  simp_rw [finite_green C d] at lhs
  exact tendsto_nhds_unique lhs (by
    simpa only [zero_sub,palm] using (U12B155.native_age_tendsto C d (fun _ _=>1) _ i).sub_const
      (entering C d i))

/-- Stationary state mass minus the mass accounted for by integrated Palm visits. -/
def residue (i : Inside d) : ℝ := C.π i-occ C d i

theorem residue_nonneg (i : Inside d) : 0≤residue C d i := sub_nonneg.mpr (occ_bounds C d i).2

theorem residue_killed (i : Inside d) :
    (∑ j : Inside d,residue C d j*C.rate j i)=residue C d i*exits C i := by
  have st : (∑ j : Inside d,C.π j*C.rate j i)-C.π i*exits C i= -entering C d i := by
    have z := entrance_stationary C d (fun _ _=>1) (fun _ _=>⟨zero_le_one,le_rfl⟩) i
    change (∑ j : Inside d,C.π j*killedQ (palm C d) j i)=_ at z
    have ee (j : Inside d) : loss (palm C d) j=exits C j := color_loss C d _ _ j
    have q (j : Inside d) : (palm C d).q j i=C.rate j i := rfl
    simpa only [killedQ,ee,q,mul_sub,mul_ite,mul_zero,Finset.sum_sub_distrib,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true] using z
  simp only [residue,sub_mul,Finset.sum_sub_distrib]
  linarith only [st,complete_green C d i]

omit [DecidableEq X] in
theorem split_total_exit (i : Inside d) :
    (∑ j : Inside d,C.rate i j)+U12B161.totalExit C d i=exits C i :=
  palette_sum d (C.rate i)

theorem residue_cross_zero (i : Inside d) :
    residue C d i*U12B161.totalExit C d i=0 := by
  have hh : (∑ j : Inside d,∑ k : Inside d,residue C d k*C.rate k j)=
      ∑ j : Inside d,residue C d j*exits C j :=
    Finset.sum_congr rfl (fun j _=>residue_killed C d j)
  rw [Finset.sum_comm] at hh
  simp_rw [←Finset.mul_sum] at hh
  conv at hh => rhs; arg 2; ext j; rw [←split_total_exit C d j,mul_add]
  rw [Finset.sum_add_distrib] at hh
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _=>mul_nonneg (residue_nonneg C d j)
    (U12B161.totalExit_nonneg C d j))).mp (by linarith only [hh]) i (Finset.mem_univ i)

theorem complete_cross_source (i : Inside d) (j : X) (hj : d j = false) :
    occ C d i*C.rate i j = flux C i j := by
  have hle : C.rate i j ≤ U12B161.totalExit C d i := by
    have h := Finset.single_le_sum (s:=Finset.univ) (f:=fun e=>if d e then 0 else C.rate i e)
      (fun e _=>by split <;> first | exact le_rfl | exact C.nonneg _ _) (Finset.mem_univ j)
    simpa [hj,U12B161.totalExit] using h
  have zz : residue C d i*C.rate i j=0 :=
    le_antisymm ((mul_le_mul_of_nonneg_left hle (residue_nonneg C d i)).trans
      (residue_cross_zero C d i).le) (mul_nonneg (residue_nonneg C d i) (C.nonneg ..))
  simp only [residue,sub_mul] at zz
  unfold flux
  linarith only [zz]

end
end U12B164
