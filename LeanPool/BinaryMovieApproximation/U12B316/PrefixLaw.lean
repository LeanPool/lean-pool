/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B316.RefreshedCTMC

/-! Exact finite unrefreshed recorded blocks of the actual order-m
sampled-word chain. This is not a continuous-time coupling. -/

@[expose] public section
namespace U12B316
open Set Function MeasureTheory A62U12.Ideal U12B206
noncomputable section



open scoped Classical ENNReal NNReal in
/-- Product of successive transition weights along a tail with the specified initial state. -/
def conditionalPath {X : Type*} (K : X → X → ℝ) (n : ℕ) (u : X) (tail : Fin n → X) : ℝ :=
  ∏ j : Fin n,K ((Fin.cons (α:=fun _ : Fin (n+1)=>X) u tail) j.castSucc) (tail j)

open scoped Classical ENNReal NNReal in
private theorem conditional_path_nonneg {X : Type*} (K : X → X → ℝ) (nn : ∀ x y, 0 ≤ K x y)
    (n : ℕ) (u : X) (tail : Fin n → X) : 0≤conditionalPath K n u tail :=
  Finset.prod_nonneg fun _ _=>nn _ _

open scoped Classical ENNReal NNReal in
private theorem conditional_path_succ {X : Type*} (K : X → X → ℝ) (n : ℕ) (u v : X)
    (tail : Fin n → X) :
    conditionalPath K (n+1) u (Fin.cons v tail)=K u v*conditionalPath K n v tail := by
  unfold conditionalPath
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.castSucc_zero,Fin.castSucc_succ,Fin.cons_succ]

open scoped Classical ENNReal NNReal in
private theorem conditional_path_total {X : Type*} [Fintype X] (K : X → X → ℝ)
    (sumK : ∀ x, ∑ y, K x y = 1) (n : ℕ) (u : X) :
    (∑ tail : Fin n→X,conditionalPath K n u tail)=1 := by
  induction n generalizing u with
  | zero => simp [conditionalPath]
  | succ n ih =>
    rw [←(Fin.consEquiv (fun _ : Fin (n+1)=>X)).sum_comp]
    rw [Fintype.sum_prod_type]
    change (∑ v,∑ tail : Fin n→X,conditionalPath K (n+1) u (Fin.cons v tail))=_
    simp_rw [conditional_path_succ,←Finset.mul_sum,ih,mul_one]
    exact sumK u

open scoped Classical ENNReal NNReal in
/-- Actual finite chronological distribution on the word states with
initial distribution pi. N counts transitions, so there are N+1 states. -/
def pathWeight (P : Measure GridWord) (m n : ℕ) (z : Fin (n + 1) → PositiveWord P m) : ℝ :=
  wordPi P m (z 0)*conditionalPath (appendKernel P m) n (z 0) (Fin.tail z)

open scoped Classical ENNReal NNReal in
private theorem path_weight_nonneg (P : Measure GridWord) (m n : ℕ) (z : Fin
    (n + 1) → PositiveWord P m) :
    0≤pathWeight P m n z :=
  mul_nonneg (word_pi_pos P m _).le
    (conditional_path_nonneg _ (append_kernel_nonneg P m) _ _ _)

open scoped Classical ENNReal NNReal in
private theorem path_weight_head (P : Measure GridWord) [IsProbabilityMeasure P] (st :
    stationaryGrid P)
    (m n : ℕ) (u : PositiveWord P m) :
    (∑ tail : Fin n→PositiveWord P m,pathWeight P m n (Fin.cons u tail))=wordPi P m u := by
  simp only [pathWeight,Fin.cons_zero,Fin.tail_cons,←Finset.mul_sum,
    conditional_path_total _ (append_kernel_row P st m),mul_one]

open scoped Classical ENNReal NNReal in
/-- Atomic law on finite paths of positive-mass words, assigning each path its path weight. -/
def wordPathLaw (P : Measure GridWord) (m n : ℕ) : Measure (Fin (n+1)→PositiveWord P m) :=
  Measure.sum (fun z=>ENNReal.ofReal (pathWeight P m n z) • Measure.dirac z)

open scoped Classical ENNReal NNReal in
private theorem word_path_probability (P : Measure GridWord) [IsProbabilityMeasure P]
    (st : stationaryGrid P) (m n : ℕ) : IsProbabilityMeasure (wordPathLaw P m n) := by
  refine ⟨?_⟩
  rw [wordPathLaw,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  simp only [_root_.smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem (Set.mem_univ _),mul_one]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun z _=>path_weight_nonneg P m n z),
    ←(Fin.consEquiv (fun _ : Fin (n+1)=>PositiveWord P m)).sum_comp,Fintype.sum_prod_type]
  change ENNReal.ofReal (∑ u,∑ tail : Fin n→PositiveWord P m,pathWeight P m n (Fin.cons u tail))=_
  simp_rw [path_weight_head P st m n]
  rw [word_pi_total P m,ENNReal.ofReal_one]

open scoped Classical ENNReal NNReal in
private theorem path_weight_edges (P : Measure GridWord) (m n : ℕ)
    (s : Fin (n + 1) → PositiveWord P m) (h : 0 < pathWeight P m n s) (j : Fin n) :
    0<appendKernel P m (s j.castSucc) (s j.succ) := by
  by_contra! no
  have zero : appendKernel P m (s j.castSucc) (s j.succ)=0 :=
    le_antisymm no (append_kernel_nonneg ..)
  have e : Fin.cons (s 0) (Fin.tail s)=s := Fin.cons_self_tail s
  unfold pathWeight conditionalPath at h
  rw [e,Finset.prod_eq_zero (Finset.mem_univ j) zero,mul_zero] at h
  exact lt_irrefl _ h

open scoped Classical ENNReal NNReal in
private theorem overlap_read (P : Measure GridWord) {m n : ℕ}
    {s : Fin (n + 1) → PositiveWord P m} (pos : 0 < pathWeight P m n s)
    (j d : ℕ) (hj : j < n + 1) (jd : j + d < m) :
    (s ⟨j,hj⟩).val ⟨d,by omega⟩=(s 0).val ⟨j+d,jd⟩ := by
  induction j generalizing d with
  | zero => simp
  | succ j ih =>
    have jp : j<n := by omega
    have p := path_weight_edges P m n s pos ⟨j,jp⟩
    have w := append_kernel_overlap P m p (j:=d) (by omega)
    have v := ih (d+1) (by omega) (by omega)
    calc
      _=(s ⟨j,by omega⟩).val ⟨d+1,by omega⟩ := w.symm
      _=(s 0).val ⟨j+(d+1),by omega⟩ := v
      _=_ := by
        apply congrArg (s 0).val
        apply Fin.ext
        simp [Nat.add_comm,Nat.add_left_comm]

open scoped Classical ENNReal NNReal in
/-- Read the first symbol from each positive word along a path of windows. -/
def firstLabels (P : Measure GridWord) {m : ℕ} (hm : 0 < m)
    (n : ℕ) (z : Fin (n + 1) → PositiveWord P m) : WindowWord (n+1) :=
  fun j=>(z j).val ⟨0,hm⟩

open scoped Classical ENNReal NNReal in
/-- Restrict a finite word to its first `q` coordinates. -/
def wordPrefix {m q : ℕ} (h : q ≤ m) (w : WindowWord m) : WindowWord q :=
  fun j=>w ⟨j.val,j.isLt.trans_le h⟩

open scoped Classical ENNReal NNReal in
private theorem path_positive_read (P : Measure GridWord) {m n : ℕ} (fit : n + 1 ≤ m)
    (z : Fin (n + 1) → PositiveWord P m) (pos : 0 < pathWeight P m n z) :
    firstLabels P (by omega) n z=wordPrefix fit (z 0).val := by
  funext j
  have h := overlap_read P pos j.val 0 j.isLt (by have v:=j.isLt;omega)
  simpa only [firstLabels,wordPrefix,Nat.add_zero] using h

open scoped Classical ENNReal NNReal in
/-- An ordered stationary-grid target's actual m-word marginal,
projected to the first q positions, is exactly its genuine q-word
marginal. This keeps the chronology and exact finite word lengths. -/
theorem word_prefix_marginal (P : Measure GridWord) {m q : ℕ} (h : q ≤ m) :
    (wordMarginal P m).map (wordPrefix h)=wordMarginal P q := by
  have mp : Measurable (wordPrefix h) := Measurable.of_eval fun _=>measurable_pi_apply _
  rw [wordMarginal,Measure.map_map mp (word_read_meas _ _)]
  rfl

open scoped Classical ENNReal NNReal in
/-- The actual unrefreshed stationary word experiment has exactly
the original visible block of any length at most m. Its formal
finite path weight is normalized and overlap-consistent. -/
theorem word_path_exact_labels (P : Measure GridWord) [IsProbabilityMeasure P] (st :
    stationaryGrid P)
    {m n : ℕ} (fit : n + 1 ≤ m) :
    IsProbabilityMeasure (wordPathLaw P m n) ∧
    (wordPathLaw P m n).map (firstLabels P (by omega) n)=wordMarginal P (n+1) := by
  refine ⟨word_path_probability P st m n,?_⟩
  have meas : Measurable (firstLabels P (by omega : 0<m) n) := measurable_of_countable _
  have mpre : Measurable (wordPrefix fit) := measurable_of_countable _
  rw [←word_prefix_marginal P fit]
  apply Measure.ext
  intro E mE
  rw [Measure.map_apply meas mE,Measure.map_apply mpre mE]
  rw [wordPathLaw,Measure.sum_apply _ (meas mE),tsum_fintype]
  have eq (z : Fin (n+1)→PositiveWord P m) :
      (ENNReal.ofReal (pathWeight P m n z) • Measure.dirac z) (firstLabels P (by omega) n ⁻¹' E)=
      ENNReal.ofReal (if wordPrefix fit (z 0).val∈E then pathWeight P m n z else 0) := by
    rw [_root_.smul_apply,Measure.dirac_apply' _ (meas mE)]
    by_cases pos : 0<pathWeight P m n z
    · have h := path_positive_read P fit z pos
      by_cases j : wordPrefix fit (z 0).val∈E <;> simp [Set.indicator,mem_preimage,h,j]
    · have e := le_antisymm (le_of_not_gt pos) (path_weight_nonneg P m n z)
      simp [e]
  simp_rw [eq]
  have nn (z : Fin (n+1)→PositiveWord P m) :
      0 ≤ if wordPrefix fit (z 0).val∈E then pathWeight P m n z else 0 := by
    split_ifs <;> first | exact path_weight_nonneg .. | exact le_rfl
  rw [←ENNReal.ofReal_sum_of_nonneg (fun z _=>nn z),
    ←(Fin.consEquiv (fun _ : Fin (n+1)=>PositiveWord P m)).sum_comp,Fintype.sum_prod_type]
  have e (u : PositiveWord P m) :
      (∑ tail : Fin n→PositiveWord P m,if wordPrefix fit u.val∈E then pathWeight P m n
        (Fin.cons u tail) else 0)=
      if wordPrefix fit u.val∈E then wordPi P m u else 0 := by
    by_cases h : wordPrefix fit u.val∈E <;> simp [h,path_weight_head P st m n]
  change ENNReal.ofReal (∑ u,∑ tail : Fin n→PositiveWord P m,
    if wordPrefix fit u.val∈E then pathWeight P m n (Fin.cons u tail) else 0)=_
  simp_rw [e]
  have z (u : WindowWord m) (h : ¬0<wordWeight P m u) :
      wordWeight P m u=0 := le_antisymm (le_of_not_gt h) ENNReal.toReal_nonneg
  have s (F : WindowWord m→ℝ) (h : ∀ u,¬0<wordWeight P m u→F u=0) :
      (∑ u : PositiveWord P m,F u.val)=∑ u,F u := by
    rw [←Finset.sum_subtype (Finset.univ.filter (fun u=>0<wordWeight P m u)) (by simp) F]
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro u _ hn
    exact h u (fun hp=>hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩))
  have a := s (fun u=>if wordPrefix fit u∈E then wordWeight P m u else 0)
    (fun u h=>by simp [z u h])
  change ENNReal.ofReal (∑ u : PositiveWord P m,if wordPrefix fit u.val∈E then wordWeight P m u.val
    else 0)=_
  rw [a]
  let D := Finset.univ.filter (fun u : WindowWord m=>wordPrefix fit u∈E)
  have d : (D:Set (WindowWord m))=wordPrefix fit ⁻¹' E := by
    ext u
    simp [D]
  rw [←Finset.sum_filter]
  change ENNReal.ofReal (∑ u∈D,(wordMarginal P m).real {u})=_
  have h := sum_measure_singleton (μ:=wordMarginal P m) (s:=D)
  change ENNReal.ofReal (∑ u∈D,((wordMarginal P m) {u}).toReal)=_
  rw [←ENNReal.toReal_sum (fun u _=>measure_ne_top _ _),h,
    ENNReal.ofReal_toReal (measure_ne_top _ _),d]

open scoped Classical ENNReal NNReal in
/-- Weight a finite path by its initial word mass and the transitions of the refreshed word
kernel. -/
def refreshedPathWeight (P : Measure GridWord) (m n : ℕ) (δ : ℝ)
    (z : Fin (n + 1) → PositiveWord P m) : ℝ :=
  wordPi P m (z 0)*conditionalPath (refreshedWord P m δ) n (z 0) (Fin.tail z)

open scoped Classical ENNReal NNReal in
/-- The exact finite experiment for the refreshed word kernel. -/
def refreshedPathLaw (P : Measure GridWord) (m n : ℕ) (δ : ℝ) :
    Measure (Fin (n+1)→PositiveWord P m) :=
  Measure.sum (fun z=>ENNReal.ofReal (refreshedPathWeight P m n δ z) • Measure.dirac z)

open scoped Classical ENNReal NNReal in
private theorem refreshed_path_nonnegative (P : Measure GridWord) (m n : ℕ) {δ : ℝ}
    (hp : 0 < δ) (hc : δ ≤ 1) (z : Fin (n + 1) → PositiveWord P m) :
    0≤refreshedPathWeight P m n δ z :=
  mul_nonneg (word_pi_pos P m _).le
    (conditional_path_nonneg _ (fun x y=>(refreshed_word_positive P m hp hc x y).le) _ _ _)

open scoped Classical ENNReal NNReal in
theorem refreshed_path_probability (P : Measure GridWord) [IsProbabilityMeasure P] (st :
    stationaryGrid P)
    (m n : ℕ) {δ : ℝ} (hp : 0 < δ) (hc : δ ≤ 1) :
    IsProbabilityMeasure (refreshedPathLaw P m n δ) := by
  refine ⟨?_⟩
  rw [refreshedPathLaw,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  simp only [_root_.smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem (Set.mem_univ _),mul_one]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun z _=>refreshed_path_nonnegative P m n hp hc z),
    ←(Fin.consEquiv (fun _ : Fin (n+1)=>PositiveWord P m)).sum_comp,Fintype.sum_prod_type]
  change ENNReal.ofReal (∑ u,∑ v : Fin n→PositiveWord P m,
    refreshedPathWeight P m n δ (Fin.cons u v))=_
  simp only [refreshedPathWeight,Fin.cons_zero,Fin.tail_cons,←Finset.mul_sum,
    conditional_path_total _ (refreshed_word_row P st m δ),mul_one,word_pi_total,ENNReal.ofReal_one]

open scoped Classical ENNReal NNReal in
private theorem nonrefresh_component (P : Measure GridWord) (m n : ℕ) {δ : ℝ}
    (hp : 0 < δ) (hc : δ ≤ 1) (z : Fin (n + 1) → PositiveWord P m) :
    (1-δ)^n*pathWeight P m n z≤refreshedPathWeight P m n δ z := by
  unfold pathWeight refreshedPathWeight conditionalPath
  rw [←mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (word_pi_pos P m _).le
  have e : (1-δ)^n *
      (∏ j : Fin n,appendKernel P m
        ((Fin.cons (z 0) (Fin.tail z)) j.castSucc) (Fin.tail z j))=
      ∏ j : Fin n,(1-δ)*appendKernel P m
        ((Fin.cons (z 0) (Fin.tail z)) j.castSucc) (Fin.tail z j) := by
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [e]
  apply Finset.prod_le_prod₀
  · intro j _
    exact mul_nonneg (sub_nonneg.mpr hc) (append_kernel_nonneg P m _ _)
  · intro j _
    unfold refreshedWord A62U12.refresh
    exact le_add_of_nonneg_right (mul_nonneg hp.le (word_pi_pos P m _).le)

open scoped Classical ENNReal NNReal in
/-- The common no-refresh component survives with its actual exact
factor (1-delta)^N; strong enough for a finite-path event-TV bound. -/
theorem refreshed_no_cut_domination (P : Measure GridWord) (m n : ℕ)
    {δ : ℝ} (hp : 0 < δ) (hc : δ ≤ 1)
    {E : Set (Fin (n + 1) → PositiveWord P m)} (mE : MeasurableSet E) :
    ENNReal.ofReal ((1-δ)^n)*wordPathLaw P m n E≤refreshedPathLaw P m n δ E := by
  rw [wordPathLaw,refreshedPathLaw,Measure.sum_apply _ mE,Measure.sum_apply _
    mE,←ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro z
  simp only [_root_.smul_apply,smul_eq_mul,←mul_assoc,
    ←ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr hc) n)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (nonrefresh_component P m n hp hc z)) le_rfl

open scoped Classical ENNReal NNReal in
/-- Finite path refresh price on every event of the actual word-state
experiment, and hence on any measurable label event. -/
theorem refreshed_finite_event_error (P : Measure GridWord) [IsProbabilityMeasure P] (st :
    stationaryGrid P)
    (m n : ℕ) {δ : ℝ} (hp : 0 < δ) (hc : δ ≤ 1)
    {E : Set (Fin (n + 1) → PositiveWord P m)} (mE : MeasurableSet E) :
    |(refreshedPathLaw P m n δ).real E-(wordPathLaw P m n).real E|≤(n:ℝ)*δ := by
  let μ := wordPathLaw P m n
  let ν := refreshedPathLaw P m n δ
  let α := (1-δ)^n
  let _ : IsProbabilityMeasure μ := word_path_probability P st m n
  let _ : IsProbabilityMeasure ν := refreshed_path_probability P st m n hp hc
  have α0 : 0≤α := pow_nonneg (sub_nonneg.mpr hc) _
  have α1 : α≤1 := pow_le_one₀ (sub_nonneg.mpr hc) (sub_le_self _ hp.le)
  have a (B : Set (Fin (n+1)→PositiveWord P m)) (mB : MeasurableSet B) : α*μ.real B≤ν.real B := by
    have h := refreshed_no_cut_domination P m n hp hc mB
    have h' := ENNReal.toReal_mono (measure_ne_top ν B) h
    change (ENNReal.ofReal α*μ B).toReal≤(ν B).toReal at h'
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal α0] at h'
    exact h'
  have u := a E mE
  have v := a Eᶜ mE.compl
  rw [measureReal_compl mE,measureReal_compl mE,probReal_univ,probReal_univ] at v
  have u1 : μ.real E≤1 := (measureReal_mono (subset_univ E)).trans_eq probReal_univ
  have up : (1-α)*μ.real E≤(1-α) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left u1 (sub_nonneg.mpr α1)
  have u0 : 0≤(1-α)*μ.real E := mul_nonneg (sub_nonneg.mpr α1) measureReal_nonneg
  have bf : 1-α≤(n:ℝ)*δ := by
    have h := one_add_mul_sub_le_pow (a:=1-δ) (by linarith) n
    dsimp [α]
    linarith only [h]
  change |ν.real E-μ.real E|≤_
  apply (abs_le.mpr ?_).trans bf
  constructor <;> nlinarith only [u,v,up,u0]

open scoped Classical ENNReal NNReal in
/-- Exact observable finite-grid error of the actual refreshed word
law at every prefix fitting inside the original m-word. -/
theorem refreshed_visible_prefix_error (P : Measure GridWord) [IsProbabilityMeasure P]
    (st : stationaryGrid P) {m n : ℕ} (fit : n + 1 ≤ m)
    {δ : ℝ} (hp : 0 < δ) (hc : δ ≤ 1) {E : Set (WindowWord (n + 1))} (mE : MeasurableSet E) :
    |((refreshedPathLaw P m n δ).map (firstLabels P (by omega) n)).real E-
      (wordMarginal P (n+1)).real E|≤(n:ℝ)*δ := by
  have e := (word_path_exact_labels P st fit).2
  rw [←e]
  have mm : Measurable (firstLabels P (by omega : 0<m) n) := measurable_of_countable _
  unfold Measure.real
  rw [Measure.map_apply mm mE,Measure.map_apply mm mE]
  exact refreshed_finite_event_error P st m n hp hc (mm mE)

open scoped Classical ENNReal NNReal in
/-- At the literal original scale, any discrete window of n ticks
with n*h≤T fitting inside the m-word loses at most T*h in event TV. -/
theorem actual_dyadic_prefix_error (k c hc) (j n : ℕ) {T : ℝ}
    (fit : n + 1 ≤ approximationLength j) (clock : (n : ℝ) * approximationStep j ≤ T)
    {E : Set (WindowWord (n + 1))} (mE : MeasurableSet E) :
    let h := approximationStep j
    let m := approximationLength j
    let V := idealGrid k c hc h
    |((refreshedPathLaw V m n (h^2)).map (firstLabels V (by omega) n)).real E-
      (wordMarginal V (n+1)).real E|≤T*h := by
  dsimp only
  have hp := approximation_step_pos j
  have hc' := approximation_step_le_one j
  apply (refreshed_visible_prefix_error _ (ideal_grid_stationary k c hc _) fit
    (show 0<approximationStep j^2 by positivity) (pow_le_one₀ hp.le hc') mE).trans
  rw [pow_two,←mul_assoc]
  exact mul_le_mul_of_nonneg_right clock hp.le

end
end U12B316
