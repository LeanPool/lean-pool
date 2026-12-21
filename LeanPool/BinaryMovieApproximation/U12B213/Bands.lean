/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B213.Stream
public import Mathlib.MeasureTheory.Integral.Prod

/-! Stationary grid crossing intensities on deterministic rank bands.
Both directions are counted and no hidden microscopic rate appears. -/

@[expose] public section
namespace U12B213
open Set Filter MeasureTheory U12B206 U12B209 U12B136 U12B143
open A62U12.Ideal (Epochs epochLaw ticks ticks_end index_meas)
open scoped Topology ENNReal
noncomputable section



open scoped Classical in
/-- Grid indices whose physical times lie within the specified tolerance of a boundary, for
positive mesh. -/
def gridBand (h t δ : ℝ) : Finset ℤ :=
  Finset.Icc ⌈(t-δ)/h⌉ ⌊(t+δ)/h⌋

open scoped Classical in
theorem band_mem {h t δ : ℝ} (h0 : 0 < h) (j : ℤ) :
    j∈gridBand h t δ ↔ |(j:ℝ)*h-t|≤δ := by
  simp only [gridBand,Finset.mem_Icc,Int.ceil_le,Int.le_floor,div_le_iff₀ h0,le_div_iff₀ h0,abs_le]
  constructor <;> rintro ⟨p,q⟩ <;> exact ⟨by linarith,by linarith⟩

open scoped Classical in
theorem band_card (h t δ : ℝ) (h0 : 0 < h) (dn : 0 ≤ δ) :
    (gridBand h t δ).card*h≤2*δ+h := by
  let l : ℤ := ⌈(t-δ)/h⌉
  let u : ℤ := ⌊(t+δ)/h⌋
  change (Finset.Icc l u).card*h≤_
  by_cases he : l≤u+1
  · have c : ((Finset.Icc l u).card:ℝ)=(u:ℝ)+1-(l:ℝ) := by
      exact_mod_cast Int.card_Icc_of_le l u he
    rw [c]
    have a : t-δ≤(l:ℝ)*h := (div_le_iff₀ h0).mp (Int.le_ceil _)
    have b : (u:ℝ)*h≤t+δ := (le_div_iff₀ h0).mp (Int.floor_le _)
    nlinarith
  · have e : Finset.Icc l u=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      have q := Finset.mem_Icc.mp hz
      omega
    rw [e]
    simp only [Finset.card_empty,Nat.cast_zero,zero_mul]
    linarith

open scoped Classical in
theorem ioc_same_off_bands {a b s u δ : ℝ} (drift : |b - a| ≤ δ)
    (sfar : ¬ |a-s|≤δ) (ufar : ¬ |a-u|≤δ) :
    a∈Ioc s u↔b∈Ioc s u := by
  have D := abs_le.mp drift
  have d0 := (abs_nonneg (b-a)).trans drift
  have left : s<a↔s<b := by
    rw [not_le,lt_abs] at sfar
    rcases sfar with h|h
    · exact iff_of_true (by linarith) (by linarith [D.1])
    · exact iff_of_false (by linarith) (by linarith [D.2])
  have right : a≤u↔b≤u := by
    rw [not_le,lt_abs] at ufar
    rcases ufar with h|h
    · exact iff_of_false (by linarith) (by linarith [D.1])
    · exact iff_of_true (by linarith) (by linarith [D.2])
  exact and_congr left right

open scoped Classical in
/-- Grid words changing from true just before zero to false at zero. -/
def descent : Set GridWord := {x | x (-1)=true ∧ x 0=false}
open scoped Classical in
/-- Words that change symbol at the specified integer index. -/
def edgeEvent (j : ℤ) : Set GridWord := {x | changes x j}

open scoped Classical in
theorem edge_measurable (j : ℤ) : MeasurableSet (edgeEvent j) := changes_measurable j

open scoped Classical in
theorem down_measurable : MeasurableSet descent :=
  (measurableSet_eq_fun (measurable_pi_apply (-1)) measurable_const).inter
    (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)

open scoped Classical in
theorem edge_partition : edgeEvent 0=ingress∪descent := by
  ext x
  change (x (-1)≠x 0) ↔ (x (-1)=false ∧ x 0=true) ∨ (x (-1)=true ∧ x 0=false)
  cases x (-1) <;> cases x 0 <;> decide

open scoped Classical in
theorem down_eq_up (P : Measure GridWord) [IsFiniteMeasure P] (st : stationaryGrid P) :
    P.real descent=P.real ingress := by
  let Now : Set GridWord := {x | x 0=true}
  let Before : Set GridWord := {x | x (-1)=true}
  let Both : Set GridWord := Now∩Before
  have same : P.real Before=P.real Now := by
    have m : MeasurableSet Now := measurableSet_eq_fun (measurable_pi_apply _) measurable_const
    have Eq : Before=(translate (-1))⁻¹' Now := by ext x; simp [Now,Before,translate]
    rw [Eq,(st _).measureReal_preimage m.nullMeasurableSet]
  have b : Before=descent∪Both := by
    ext x
    change x (-1)=true ↔ (x (-1)=true∧x 0=false)∨(x 0=true∧x (-1)=true)
    cases x (-1) <;> cases x 0 <;> decide
  have n : Now=ingress∪Both := by
    ext x
    change x 0=true ↔ (x (-1)=false∧x 0=true)∨(x 0=true∧x (-1)=true)
    cases x (-1) <;> cases x 0 <;> decide
  have md : Disjoint descent Both := by
    apply Set.disjoint_left.mpr
    rintro x ⟨_,h⟩ ⟨k,_⟩
    exact Bool.false_ne_true (h.symm.trans k)
  have mu : Disjoint ingress Both := by
    apply Set.disjoint_left.mpr
    rintro x ⟨h,_⟩ ⟨_,k⟩
    exact Bool.false_ne_true (h.symm.trans k)
  have mb : MeasurableSet Both :=
    (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).inter
      (measurableSet_eq_fun (measurable_pi_apply (-1)) measurable_const)
  rw [b,n,measureReal_union md mb,measureReal_union mu mb] at same
  linarith

open scoped Classical in
theorem stationary_edge_mass (P : Measure GridWord) [IsFiniteMeasure P] (st : stationaryGrid P)
    (j : ℤ) : P.real (edgeEvent j)=2*P.real ingress := by
  have e : edgeEvent j=(translate j)⁻¹' edgeEvent 0 := by
    ext x
    change x (j-1)≠x j ↔ x (-1+j)≠x (0+j)
    rw [zero_add,show -1+j=j-1 by omega]
  have dij : Disjoint ingress descent := by
    apply Set.disjoint_left.mpr
    exact fun _ h k=>Bool.false_ne_true (h.1.symm.trans k.1)
  rw [e,(st _).measureReal_preimage (edge_measurable 0).nullMeasurableSet,edge_partition,
    measureReal_union dij down_measurable,down_eq_up P st]
  ring

open scoped Classical in
theorem candidate_sum (x : GridWord) (S : Finset ℤ) :
    candidate x S=∑ j∈S,(edgeEvent j).indicator (fun _=>(1:ℝ)) x := by
  simp only [candidate,Finset.card_filter,Nat.cast_sum,Set.indicator_apply,edgeEvent,
      Set.mem_ofPred_eq]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> norm_num

open scoped Classical in
theorem candidate_measurable (S : Finset ℤ) : Measurable (fun x=>candidate x S) := by
  simp_rw [candidate_sum]
  exact Finset.measurable_fun_sum S (fun j _=>measurable_const.indicator (edge_measurable j))

open scoped Classical in
theorem candidate_integrable (P : Measure GridWord) [IsFiniteMeasure P] (S : Finset ℤ) :
    Integrable (fun x=>candidate x S) P := by
  simp_rw [candidate_sum]
  exact integrable_finsetSum _ (fun j _=>(integrable_const _).indicator (edge_measurable j))

open scoped Classical in
theorem expected_candidates (P : Measure GridWord) [IsFiniteMeasure P] (st : stationaryGrid P)
    (S : Finset ℤ) : ∫ x,candidate x S ∂P=(S.card:ℝ)*(2*P.real ingress) := by
  simp_rw [candidate_sum]
  rw [integral_finsetSum _ (fun j _=>(integrable_const _).indicator (edge_measurable j))]
  simp_rw [integral_indicator_const (1:ℝ)
    (edge_measurable _),smul_eq_mul,mul_one,stationary_edge_mass P st]
  simp [nsmul_eq_mul]

end
end U12B213
