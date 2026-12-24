/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B213.ClockAverage

/-! The clock and finite-prefix corrections vanish in mean, uniformly
over every measurable chosen complete-visit gate. -/

@[expose] public section
namespace U12B213
open Set Filter MeasureTheory U12B206 U12B209 U12B136 U12B143
open A62U12.Ideal (Epochs epochLaw index_meas)
open scoped Topology ENNReal NNReal
noncomputable section




open scoped Classical in
theorem prefix_flip_scope (m : ℕ) {x y : GridWord}
    (same : ∀ j ∈ Finset.Icc 0 (m : ℤ), x j = y j) : flips x m=flips y m := by
  unfold flips
  congr 1
  ext j
  simp only [Windowed,Finset.mem_filter]
  refine and_congr_right (fun h=>?_)
  obtain ⟨lo,hi⟩:=Finset.mem_Ioc.mp h
  rw [changes,changes,same j (Finset.mem_Icc.mpr ⟨lo.le,hi⟩),
    same (j-1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)]

open scoped Classical in
theorem fixed_prefix_kernel_scope (m : ℕ) {x y : GridWord}
    (same : ∀ j ∈ Finset.Icc 0 (m : ℤ), x j = y j) (l r : ℕ)
    (T : ℝ) (G : Set (Fin (l + r) → ℝ)) (ω : Epochs) (cut : ℤ → Prop) :
    packets x (flips x m) l r T G ω cut=packets y (flips y m) l r T G ω cut := by
  have eq := prefix_flip_scope m same
  unfold packets
  rw [eq]
  apply congrArg (fun s : Finset ℕ=>(s.card:ℝ))
  ext i
  simp only [kept,Finset.mem_filter]
  refine and_congr_right (fun h=>?_)
  have b := Finset.mem_range.mp h
  have v : rankAt (flips y m) i∈Finset.Icc 0 (m:ℤ) := by
    have s : rankAt (flips y m) i∈flips y m := by
      rw [rankAt,List.getD_eq_getElem _ _ b];exact List.getElem_mem _
    obtain ⟨z,q⟩:=Finset.mem_Ioc.mp (Finset.mem_filter.mp ((Finset.mem_sort _).mp s)).1
    exact Finset.mem_Icc.mpr ⟨z.le,q⟩
  simp only [packetClaim,same _ v]

open scoped Classical in
theorem fixed_prefix_kernel_measurable (m l r : ℕ) (T : ℝ) {G : Set (Fin (l + r) → ℝ)}
    (mG : MeasurableSet G) (cut : Epochs → ℤ → Prop)
    (mCut : ∀ j, MeasurableSet {ω | cut ω j}) :
    Measurable (fun p : GridWord×Epochs=>packets p.1 (flips p.1 m) l r T G p.2 (cut p.2)) := by
  let S := Finset.Icc (0:ℤ) (m:ℤ)
  let read (x : GridWord) (i : S) := x i
  let extn (o : S→Bool) : GridWord := fun i=>if hi : i∈S then o ⟨i,hi⟩ else false
  have mr : Measurable read := Measurable.of_eval (fun i=>measurable_pi_apply (i:ℤ))
  let H : (S→Bool)×Epochs→ℝ := fun p=>
    packets (extn p.1) (flips (extn p.1) m) l r T G p.2 (cut p.2)
  have hm : Measurable H := by
    apply measurable_from_prod_countable_right
    intro w
    let x := extn w
    let L := flips x m
    change Measurable (fun ω=>packets x L l r T G ω (cut ω))
    simp only [packets,kept,Finset.card_filter,Nat.cast_sum]
    apply Finset.measurable_fun_sum
    intro i _
    have a : MeasurableSet {ω : Epochs | packetClaim x L l r T G ω i ∧ cut ω (rankAt L i)} := by
      unfold packetClaim
      exact ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter
        ((MeasurableSet.const _).inter (packetEvent_measurable _ mG _)))).inter (mCut _)
    simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    exact Measurable.ite a measurable_const measurable_const
  have eq : (fun p : GridWord×Epochs=>packets p.1 (flips p.1 m) l r T G p.2 (cut p.2)) =
      H ∘ (fun p : GridWord×Epochs=>(read p.1,p.2)) := by
    funext p
    exact fixed_prefix_kernel_scope m (fun j
      hj=>by have js : j∈S := hj; simp only [extn,dite_eq_left js,read]) l r T G p.2 (cut p.2)
  rw [eq]
  exact hm.comp ((mr.comp measurable_fst).prodMk measurable_snd)

open scoped Classical in
theorem fullTimed_measurable (T s u : ℝ) (l r : ℕ) {G : Set (Fin (l + r) → ℝ)}
    (mG : MeasurableSet G) : Measurable (fullTimed T s u l r G) :=
  index_meas (g:=fun (n : ℕ) (p : GridWord×Epochs)=>packets p.1 (flips p.1 n) l r T G p.2
    (timeCut T s u p.2))
    (measurable_fst.comp measurable_snd) (fun n=>fixed_prefix_kernel_measurable n l r T mG _
      (fun j=>measurableSet_Ioc.preimage (epochAt_measurable T j)))


open scoped Classical in
theorem boxedGrid_measurable (h T s u : ℝ) (m l r : ℕ) {G : Set (Fin (l + r) → ℝ)}
    (mG : MeasurableSet G) : Measurable (boxedGrid h T s u m l r G) := by
  let N : GridWord×Epochs→ℕ := fun p=>p.2.1
  have mN : Measurable N := measurable_fst.comp measurable_snd
  let idx : GridWord×Epochs→ℕ := fun p=>min m (N p)
  have I : Measurable idx := (measurable_of_countable (fun j : ℕ=>min m j)).comp mN
  let K (n : ℕ) (p : GridWord×Epochs) :=
    packets p.1 (flips p.1 n) l r T G p.2 (gridCut h s u)
  have M (n : ℕ) : Measurable (K n) :=
    fixed_prefix_kernel_measurable n l r T mG (fun _=>gridCut h s u)
      (fun j=>MeasurableSet.const (gridCut h s u j))
  have v : Measurable (fun p=>K (idx p) p) := index_meas I M
  exact v

open scoped Classical in
theorem jointly_count_integrable (P : Measure GridWord) [IsProbabilityMeasure P]
    {T h : ℝ} (T0 : 0 < T) (h0 : 0 < h) :
    Integrable (fun p : GridWord×Epochs=>clockNumber p.2) (P.prod (epochLaw (T/h).toNNReal)) := by
  have i : Integrable clockNumber ((P.prod (epochLaw (T/h).toNNReal)).map Prod.snd) := by
    rw [Measure.map_snd_prod,measure_univ,one_smul]
    exact finite_clockNumber T0 h0
  exact i.comp_measurable measurable_snd

open scoped Classical in
theorem prefix_upper_clockNumber (x : GridWord) (N m : ℕ) (h : m ≤ N) :
    ((flips x m).length:ℝ)≤N := by
  rw [flips_length_eq]
  unfold candidate
  have c := Finset.card_le_card (Finset.filter_subset (changes x) (s:=Finset.Ioc 0 (m:ℤ)))
  have q : (Finset.Ioc (0:ℤ) (m:ℤ)).card=m := by simp [Int.card_Ioc]
  exact_mod_cast (c.trans (q.le.trans h))

open scoped Classical in
theorem fullTimed_integrable (P : Measure GridWord) [IsProbabilityMeasure P]
    {T h : ℝ} (T0 : 0 < T) (h0 : 0 < h) (s u : ℝ) (l r : ℕ) {G : Set (Fin (l + r) → ℝ)}
    (mG : MeasurableSet G) :
    Integrable (fullTimed T s u l r G) (P.prod (epochLaw (T/h).toNNReal)) := by
  apply (jointly_count_integrable P T0 h0).mono' (fullTimed_measurable _ _ _ _ _
    mG).aestronglyMeasurable
  exact Eventually.of_forall fun p=>by
    unfold fullTimed
    have H := packets_bounds p.1 (flips p.1 p.2.1) l r T G p.2 (timeCut T s u p.2)
    rw [Real.norm_eq_abs,abs_of_nonneg H.1]
    exact H.2.trans (prefix_upper_clockNumber _ _ _ le_rfl)

open scoped Classical in
theorem boxedGrid_integrable (P : Measure GridWord) [IsProbabilityMeasure P]
    {T h : ℝ} (T0 : 0 < T) (h0 : 0 < h) (s u : ℝ) (m l r : ℕ) {G : Set (Fin (l + r) → ℝ)}
    (mG : MeasurableSet G) :
    Integrable (boxedGrid h T s u m l r G) (P.prod (epochLaw (T/h).toNNReal)) := by
  apply (jointly_count_integrable P T0 h0).mono' (boxedGrid_measurable _ _ _ _ _ _ _
    mG).aestronglyMeasurable
  exact Eventually.of_forall fun p=>by
    unfold boxedGrid
    have H := packets_bounds p.1 (flips p.1 (min m p.2.1)) l r T G p.2 (gridCut h s u)
    rw [Real.norm_eq_abs,abs_of_nonneg H.1]
    exact H.2.trans (prefix_upper_clockNumber _ _ _ (min_le_right ..))

open scoped Classical in
theorem candidate_prod_int (P : Measure GridWord) [IsProbabilityMeasure P] (q : ℝ≥0)
    (S : Finset ℤ) : Integrable (fun p : GridWord×Epochs=>candidate p.1 S) (P.prod
      (epochLaw q)) := by
  have A : Integrable (fun x=>candidate x S) ((P.prod (epochLaw q)).map Prod.fst) := by
    rw [Measure.map_fst_prod,measure_univ,one_smul]
    exact candidate_integrable P S
  exact A.comp_measurable measurable_fst

open scoped Classical in
theorem candidate_prod_mean (P : Measure GridWord) [IsProbabilityMeasure P] (st : stationaryGrid P)
    (q : ℝ≥0) (S : Finset ℤ) :
    ∫ p : GridWord×Epochs,candidate p.1 S ∂P.prod (epochLaw q)=S.card*(2*P.real ingress) := by
  rw [integral_prod _ (candidate_prod_int P q S)]
  simp only [integral_const,probReal_univ,one_smul]
  exact expected_candidates P st S

open scoped Classical in
/-- Exact integrated uniform cutoff and overflow error. There is no
dependence on the gate or the number of selected visits. -/
theorem actual_swap_mean_bound (P : Measure GridWord) [IsProbabilityMeasure P] (st :
    stationaryGrid P)
    {T h δ : ℝ} (T0 : 0 < T) (h0 : 0 < h) (dp : 0 < δ) (s u : ℝ) {m : ℕ} (mh : (m : ℝ) * h = T)
    (l r : ℕ) {G : Set (Fin (l + r) → ℝ)} (mG : MeasurableSet G) :
    let μ := P.prod (epochLaw (T/h).toNNReal)
    (∫ p, |fullTimed T s u l r G p-boxedGrid h T s u m l r G p| ∂μ)≤
      (2*P.real ingress/h)*(6*δ+3*h+T*(T*h/δ^2)+2*Real.sqrt (T*h)) := by
  let q := (T/h).toNNReal
  let S := gridBand h s δ∪gridBand h u δ
  let R := gridBand h T δ
  have a := candidate_prod_int P q S
  have b := candidate_prod_int P q R
  have c := tailCandidate_integrable P T0 h0 δ
  have f := ((fullTimed_integrable P T0 h0 s u l r mG).sub
      (boxedGrid_integrable P T0 h0 s u m l r mG)).abs
  have good : ∀ᵐ p ∂P.prod (epochLaw q),strictEpochs T p.2 :=
    (Measure.quasiMeasurePreserving_snd (μ:=P) (ν:=epochLaw q)).ae (strict_epoch_ae T0 q)
  have up := integral_mono_ae f ((a.add b).add c)
    (good.mono (fun p hp=>absolute_swap_pointwise T0.le h0 mh l r G p.1 p.2 hp))
  change (∫ p,|fullTimed T s u l r G p-boxedGrid h T s u m l r G p| ∂P.prod (epochLaw q))≤
      (∫ p,(candidate p.1 S+candidate p.1 R)+tailCandidate T h δ p ∂P.prod (epochLaw q)) at up
  have sep : (∫ p : GridWord×Epochs,candidate p.1 S+candidate p.1 R+tailCandidate T h δ p
      ∂P.prod (epochLaw q)) =
      (S.card:ℝ)*(2*P.real ingress)+(R.card:ℝ)*(2*P.real ingress)+
        (2*P.real ingress)*(∫ ω,(clockBad T h δ).indicator clockNumber ω ∂epochLaw q) := calc
    _= (∫ p : GridWord×Epochs,candidate p.1 S+candidate p.1 R ∂P.prod (epochLaw q))+
        ∫ p,tailCandidate T h δ p ∂P.prod (epochLaw q) := integral_add (a.add b) c
    _= _ := by
      have eq : (∫ p : GridWord×Epochs,candidate p.1 S+candidate p.1 R ∂P.prod (epochLaw q)) =
          (∫ p : GridWord×Epochs,candidate p.1 S ∂P.prod (epochLaw q))+
          ∫ p : GridWord×Epochs,candidate p.1 R ∂P.prod (epochLaw q) := integral_add a b
      rw [eq,candidate_prod_mean P st q S,candidate_prod_mean P st q R,expected_tailCandidate P st
        T0 h0 δ]
  rw [sep] at up
  have nn : 0≤2*P.real ingress := mul_nonneg (by norm_num) ENNReal.toReal_nonneg
  have bands : ((S.card:ℝ)+(R.card:ℝ))*h≤6*δ+3*h := by
    have u0 : (S.card:ℝ)≤(gridBand h s δ).card+(gridBand h u δ).card := by
      exact_mod_cast Finset.card_union_le (gridBand h s δ) (gridBand h u δ)
    have s0 := mul_le_mul_of_nonneg_right u0 h0.le
    have a := band_card h s δ h0 dp.le
    have b := band_card h u δ h0 dp.le
    have c := band_card h T δ h0 dp.le
    dsimp only [R]
    nlinarith
  have clock := tilted_count_bound T0 h0 dp
  have one : (S.card:ℝ)+(R.card:ℝ)+(∫ ω,(clockBad T h δ).indicator clockNumber ω ∂epochLaw q)≤
      (6*δ+3*h+T*(T*h/δ^2)+2*Real.sqrt (T*h))/h := by
    apply (le_div_iff₀ h0).mpr
    dsimp only [q]
    nlinarith
  refine up.trans ?_
  calc
    _=(2*P.real ingress)*((S.card:ℝ)+(R.card:ℝ)+(∫ ω,(clockBad T h δ).indicator clockNumber ω
      ∂epochLaw q)) := by ring
    _≤(2*P.real ingress)*((6*δ+3*h+T*(T*h/δ^2)+2*Real.sqrt (T*h))/h) :=
      mul_le_mul_of_nonneg_left one nn
    _=_ := by ring

end
end U12B213
