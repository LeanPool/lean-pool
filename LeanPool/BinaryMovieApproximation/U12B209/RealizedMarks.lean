/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B209.Exhaustion
public import Mathlib.MeasureTheory.Integral.Prod

/-! Exact realized native joint mark count and Fubini on the film times
literal Poisson-epoch product. The deterministic retimed mark is
measured on the same playback used by the underlying native law. -/

@[expose] public section
namespace U12B209
open Set Filter MeasureTheory U12B206 U12B176 U12B136 A62U12.Bridge
open A62U12.Ideal (Epochs epochLaw fullPlay index_meas)
open scoped Topology ENNReal
noncomputable section




open scoped Classical in
/-- Scanned ranks in a center's block, measured from the left endpoint of the box. -/
def boxedRanks (n : ℕ) (a b : ℤ) (l r i : ℕ) (f : Film) : Fin (l+r+1)→ℤ :=
  fun j=>gridBlock n a b l r i f j-aligned n a

open scoped Classical in
/-- Number of eligible scanned centers whose rank packets pass the test for this clock sample. -/
def realizedMarks (n : ℕ) (a b : ℤ) (l r : ℕ) (G : Set (Fin (l + r) → ℝ)) (p : Film × Epochs) : ℝ :=
  ∑ i ∈ gridCenters n a b l r p.1,
    if p.2∈packetEvent ((b:ℝ)-(a:ℝ)) G (boxedRanks n a b l r i p.1) then 1 else 0

open scoped Classical in
theorem boxedRanks_measurable (n : ℕ) (a b : ℤ) (l r i : ℕ) :
    Measurable (boxedRanks n a b l r i) :=
  Measurable.of_eval fun _=>(measurable_of_countable (fun j : ℤ=>j-aligned n a)).comp
    (scanRank_measurable n a b _)

open scoped Classical in
theorem realized_measurable (n : ℕ) (a b : ℤ) (l r : ℕ) {G : Set (Fin (l + r) → ℝ)}
    (mG : MeasurableSet G) : Measurable (realizedMarks n a b l r G) := by
  let C (i : ℕ) : Set Film := {f |
    l ≤ i ∧ i+r < scanN n a b f ∧ scanRank n a b i f∈Finset.Ioc (aligned n 0) (aligned n 1)
      ∧ scanAfter n a b i f=true}
  have cm (i : ℕ) : MeasurableSet (C i) :=
    (MeasurableSet.const _).inter ((measurableSet_lt measurable_const
      (scanN_measurable n a b)).inter
      (((Set.to_countable (↑(Finset.Ioc (aligned n 0) (aligned n 1)) :
        Set ℤ)).measurableSet.preimage
        (scanRank_measurable n a b i)).inter
        (measurableSet_eq_fun (scanAfter_measurable n a b i) measurable_const)))
  have pay (i : ℕ) : Measurable (fun p : Film×Epochs=>
      if p.2∈packetEvent ((b:ℝ)-(a:ℝ)) G (boxedRanks n a b l r i p.1) then (1:ℝ) else 0) := by
    let K : (Fin (l+r+1)→ℤ)×Epochs→ℝ := fun p=>
      if p.2∈packetEvent ((b:ℝ)-(a:ℝ)) G p.1 then 1 else 0
    have kM : Measurable K := measurable_from_prod_countable_right fun s=>
      Measurable.ite (packetEvent_measurable _ mG s) measurable_const measurable_const
    exact kM.comp (((boxedRanks_measurable n a b l r i).comp measurable_fst).prodMk measurable_snd)
  unfold realizedMarks gridCenters
  simp_rw [Finset.sum_filter]
  apply index_meas (g:=fun m p=>∑ i∈Finset.range m,if p.1∈C i then
    (if p.2∈packetEvent ((b:ℝ)-(a:ℝ)) G (boxedRanks n a b l r i p.1) then (1:ℝ) else 0) else 0)
    ((scanN_measurable n a b).comp measurable_fst)
  intro m
  exact Finset.measurable_fun_sum _ fun i _=>
    Measurable.ite ((cm i).preimage measurable_fst) (pay i) measurable_const

open scoped Classical in
theorem realized_count_domination (n : ℕ) (a b : ℤ) (l r : ℕ) (G : Set (Fin (l + r) → ℝ))
    (p : Film × Epochs) : 0≤realizedMarks n a b l r G p ∧ realizedMarks n a b l r G
        p≤trueCount p.1 := by
  unfold realizedMarks
  constructor
  · exact Finset.sum_nonneg fun _ _=>by split_ifs <;> norm_num
  · calc
      _≤∑ _i ∈ gridCenters n a b l r p.1,(1:ℝ) := by
        exact Finset.sum_le_sum fun _ _=>by split_ifs <;> norm_num
      _≤trueCount p.1 := by
        simp only [Finset.sum_const,nsmul_eq_mul,mul_one,trueCount]
        exact_mod_cast gridCenters_card_bound p.1 n a b l r

open scoped Classical in
theorem actual_conditional_clockMarks (n : ℕ) (a b : ℤ) (l r : ℕ) {G : Set (Fin (l + r) → ℝ)}
    (mG : MeasurableSet G) (f : Film) :
    ∫ ω,realizedMarks n a b l r G (f,ω) ∂epochLaw (((b:ℝ)-(a:ℝ))/mesh n).toNNReal=
      clockMarks n a b l r G f := by
  let μ := epochLaw (((b:ℝ)-(a:ℝ))/mesh n).toNNReal
  let S := gridCenters n a b l r f
  let E := fun i=>packetEvent ((b:ℝ)-(a:ℝ)) G (boxedRanks n a b l r i f)
  have M (i : ℕ) : MeasurableSet (E i) := packetEvent_measurable _ mG _
  change (∫ ω,∑ i∈S,if ω∈E i then (1:ℝ) else 0 ∂μ)=∑ i∈S,μ.real (E i)
  simp_rw [←Set.indicator_apply (f:=fun _ : Epochs=>(1:ℝ))]
  rw [integral_finsetSum _ (fun i _=>(integrable_const _).indicator (M i))]
  exact Finset.sum_congr rfl fun i _=>integral_indicator_one (M i)

open scoped Classical in
theorem realized_product_clockMarks (P : Measure Film) [IsFiniteMeasure P] (finite :
    Integrable trueCount P)
    (n : ℕ) (a b : ℤ) (l r : ℕ) {G : Set (Fin (l + r) → ℝ)} (mG : MeasurableSet G) :
    ∫ p,realizedMarks n a b l r G p ∂P.prod (epochLaw (((b:ℝ)-(a:ℝ))/mesh n).toNNReal)=
      ∫ f,clockMarks n a b l r G f ∂P := by
  let μ := epochLaw (((b:ℝ)-(a:ℝ))/mesh n).toNNReal
  have mg : Integrable (fun p : Film×Epochs=>trueCount p.1) (P.prod μ) := by
    have a : Integrable trueCount ((P.prod μ).map Prod.fst) := by
      rw [Measure.map_fst_prod,measure_univ,one_smul]
      exact finite
    exact a.comp_measurable measurable_fst
  have dom (p : Film×Epochs) := realized_count_domination n a b l r G p
  have mf : Integrable (realizedMarks n a b l r G) (P.prod μ) :=
    mg.mono' (realized_measurable n a b l r mG).aestronglyMeasurable
      (Eventually.of_forall fun p=>by rw [Real.norm_eq_abs,abs_of_nonneg (dom p).1];exact (dom p).2)
  rw [integral_prod _ mf]
  exact integral_congr_ae (Eventually.of_forall (actual_conditional_clockMarks n a b l r mG))

open scoped Classical in
/-- The bounded-box limit is of the exact measured product observable,
not a formal sum of independent physical visits. -/
theorem actual_product_mark_expectation (P : Measure Film) [IsFiniteMeasure P]
    (st : lineStationary P) (finite : Integrable trueCount P)
    {a b : ℤ} (ab : a < b) (l r : ℕ) {G : Set (Fin (l + r) → ℝ)} (mG : MeasurableSet G)
    (boundary : ∀ᵐ f ∂P, ∀ i ∈ physicalCenters a b l r f,
      blockDurations (physicalBlock a b l r i f) ∉ frontier G) :
    Tendsto (fun n=>∫ p,realizedMarks n a b l r G p ∂P.prod
      (epochLaw (((b:ℝ)-(a:ℝ))/mesh n).toNNReal)) atTop
      (𝓝 (∫ f,nativeMarks a b l r G f ∂P)) := by
  simp_rw [realized_product_clockMarks P finite _ a b l r mG]
  exact bounded_native_marked_expectation P st finite ab l r mG boundary

open scoped Classical in
theorem scannedSort_strict (f : Film) (n : ℕ) (a b : ℤ) :
    (scannedSort f n a b).Pairwise (·<·) := by
  let s := (scannedTicks f n a b).sort (fun a b : ℤ=>a≤b)
  have p : s.Pairwise (·≤·) := Finset.pairwise_sort _ _
  have nd : s.Nodup := Finset.sort_nodup _ _
  change s.Pairwise (·<·)
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj ij
  have le := List.pairwise_iff_getElem.mp p i j hi hj ij
  exact le.lt_of_ne (fun e=>ij.ne (List.Nodup.getElem_inj_iff nd |>.mp e))

open scoped Classical in
theorem literal_neighboring_sample (f : Film) (n : ℕ) (a b : ℤ) {j : ℕ}
    (bound : j + 1 < scanN n a b f) :
    let u := scanRank n a b j f
    let v := scanRank n a b (j+1) f
    u<v ∧ changes (sample (mesh n) f) v ∧
      ∀ z : ℤ,u<z → z<v → ¬changes (sample (mesh n) f) z := by
  let S := scannedSort f n a b
  have e : j+1<S.length := bound
  have jS : j<S.length := by omega
  have uv : S[j]<S[j+1] := List.pairwise_iff_getElem.mp (scannedSort_strict f n a
    b) j (j+1) jS e (by omega)
  have mem (k : ℕ) (h : k<S.length) : S[k]∈scannedTicks f n a b :=
    (Finset.mem_sort _).mp (List.getElem_mem h)
  change S.getD j 0<S.getD (j+1) 0 ∧ changes (sample (mesh n) f) (S.getD (j+1) 0) ∧ _
  simp only [scanRank,show scannedSort f n a b=S by rfl,List.getD_eq_getElem _ _ jS,
    List.getD_eq_getElem _ _ e]
  refine ⟨uv,(Finset.mem_filter.mp (mem _ e)).2,?_⟩
  intro z zu vz flip
  have a0 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (mem _ jS)).1).1
  have b0 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (mem _ e)).1).2
  have sm : z∈S := (Finset.mem_sort _).mpr (Finset.mem_filter.mpr
    ⟨Finset.mem_Ioc.mpr ⟨a0.trans zu,vz.le.trans b0⟩,flip⟩)
  have hx : ∃ k,∃ h : k<S.length,S[k]=z := by
    obtain ⟨i,hi,eq⟩:=(List.exists_mem_iff_getElem (p:=fun u=>z=u)).mp ⟨z,sm,rfl⟩
    exact ⟨i,hi,eq.symm⟩
  obtain ⟨k,hk,eq⟩:=hx
  have nd := scannedSort_strict f n a b
  by_cases q : k<j
  · have ll := List.pairwise_iff_getElem.mp nd k j hk jS q
    rw [eq] at ll
    exact zu.not_ge ll.le
  · have q' : k=j ∨ j+1≤k := by omega
    rcases q' with rfl|q'
    · exact zu.ne eq
    · rcases q'.eq_or_lt with ek|ek
      · subst k
        exact vz.ne eq.symm
      · have ll := List.pairwise_iff_getElem.mp nd (j+1) k e hk ek
        rw [eq] at ll
        exact vz.not_ge ll.le

open scoped Classical in
/-- Grid sampling of the film with index zero shifted to the left endpoint of the box. -/
def shiftedTape (n : ℕ) (a : ℤ) (f : Film) : GridWord :=
  fun j=>sample (mesh n) f (j+aligned n a)

open scoped Classical in
/-- At each constituent index of an admitted bounded packet,
the measured literal native playback holds the sampled color until
the next actual flipped rank. These are complete contiguous observed
holds, not time values from a separate delay model. -/
theorem realized_packet_is_native_playback (f : Film) (n : ℕ) (a b : ℤ) (l r : ℕ)
    {i : ℕ} (hi : i ∈ gridCenters n a b l r f) (w : Fin (l + r)) (ω : Epochs)
    {G : Set (Fin (l + r) → ℝ)}
    (member : ω ∈ packetEvent ((b : ℝ) - (a : ℝ)) G (boxedRanks n a b l r i f))
    (s : Icc (0 : ℝ) ((b : ℝ) - (a : ℝ)))
    (lower : epochAt ((b : ℝ) - (a : ℝ)) ω (boxedRanks n a b l r i f w.castSucc) ≤ s)
    (upper : (s : ℝ) < epochAt ((b : ℝ) - (a : ℝ)) ω (boxedRanks n a b l r i f w.succ)) :
    fullPlay ((b:ℝ)-(a:ℝ)) ((fun j : ℕ=>shiftedTape n a f j),ω) s=
      shiftedTape n a f (boxedRanks n a b l r i f w.castSucc) ∧
      shiftedTape n a f (boxedRanks n a b l r i f w.succ)≠
      shiftedTape n a f (boxedRanks n a b l r i f w.castSucc) := by
  let q := i-l+w.val
  have B := (Finset.mem_filter.mp hi).2.2.1
  have Li := (Finset.mem_filter.mp hi).2.1
  have wm := w.isLt
  have jN : q+1<scanN n a b f := by dsimp [q];omega
  have H := literal_neighboring_sample f n a b jN
  dsimp only at H
  let T := (b:ℝ)-(a:ℝ)
  let u := boxedRanks n a b l r i f w.castSucc
  let v := boxedRanks n a b l r i f w.succ
  have ue : u+aligned n a=scanRank n a b q f := by simp [u,boxedRanks,gridBlock,q]
  have ve : v+aligned n a=scanRank n a b (q+1) f := by simp [v,boxedRanks,gridBlock,q,add_assoc]
  have uv : u<v := by omega
  have sh (j : ℤ) : changes (shiftedTape n a f) j ↔ changes (sample
    (mesh n) f) (j+aligned n a) := by
    unfold changes shiftedTape
    rw [show j-1+aligned n a=j+aligned n a-1 by omega]
  have finv : ω∈rankValid T v := member.1 w.succ
  have finu : ω∈rankValid T u := member.1 w.castSucc
  apply playback_between_retained_ranks (shiftedTape n a f) finu.2.1 uv _ _ finv.1 finv.2.2
    s lower upper
  · intro j uj jv jp
    apply H.2.2 (j+aligned n a) (by omega) (by omega)
    exact (sh j).mp jp
  · apply (sh v).mpr
    rw [ve]
    exact H.2.1

open scoped Classical in
/-- Positive native crossing normalization on both stages of box
exhaustion. The final right-hand side is precisely the global
count-normalized target expectation of the selected physical visits;
the left is the exact grid-anchored measured clock observable. -/
theorem normalized_target_selected_transfer (P : Measure Film) [IsFiniteMeasure P]
    (st : lineStationary P) (finite : Integrable trueCount P)
    (positive : 0 < ∫ f, trueCount f ∂P) (l r : ℕ) {G : Set (Fin (l + r) → ℝ)}
    (mG : MeasurableSet G)
    (boundary : ∀ m : ℕ,∀ᵐ f ∂P,∀ i∈physicalCenters (boxLo m) (boxHi m) l r f,
      blockDurations (physicalBlock (boxLo m) (boxHi m) l r i f)∉frontier G) :
    let rate := ∫ f,trueCount f ∂P
    let rateGrid (n : ℕ) := (P.map (sample (mesh n))).real ingress/mesh n
    (∀ m : ℕ,Tendsto
      (fun n=>(∫ p,realizedMarks n (boxLo m) (boxHi m) l r G p ∂P.prod
        (epochLaw ((((boxHi m:ℤ):ℝ)-((boxLo m:ℤ):ℝ))/mesh n).toNNReal))/rateGrid n)
      atTop (𝓝 ((∫ f,nativeMarks (boxLo m) (boxHi m) l r G f ∂P)/rate))) ∧
    Tendsto (fun m=>(∫ f,nativeMarks (boxLo m) (boxHi m) l r G f ∂P)/rate)
      atTop (𝓝 ((∫ f,fullNativeMarks l r G f ∂P)/rate)) := by
  dsimp only
  constructor
  · intro m
    have ab : boxLo m<boxHi m := by unfold boxLo boxHi;omega
    exact (actual_product_mark_expectation P st finite ab l r mG (boundary m)).div
      (native_dyadic_intensity P st finite) positive.ne'
  · exact (physical_expectation_exhaustion P finite l r mG).div_const _

end
end U12B209
