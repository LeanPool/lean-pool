/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B206.RetainedRuns
public import LeanPool.BinaryMovieApproximation.U12B143.ClockMax

/-! Uniform retiming of the actually scanned complete visits on any
bounded enclosing interval. The stochastic exceptional event is on
the original finite count-plus-ordered-uniform Poisson clock. -/

@[expose] public section
namespace U12B206
open Set Filter MeasureTheory A62U12.Ideal A62U12.Bridge U12B136 U12B143 U12B176
open scoped Topology ENNReal
noncomputable section




open scoped Classical in
/-- Time of a one-based sorted clock epoch, with zero outside the valid strict-epoch ranks. -/
def epochAt (T : ℝ) (ω : Epochs) (j : ℤ) : ℝ :=
  if g : strictEpochs T ω ∧ 0<j ∧ j≤ω.1 then
    sortedTick T ω g.1 ⟨j.toNat-1,by
      have J : j.toNat≤ω.1 := Int.toNat_le.mpr g.2.2
      have P : 0<j.toNat := by have hp := g.2.1; omega
      omega⟩ else 0

open scoped Classical in
theorem epochAt_dev {T h : ℝ} {ω : Epochs} (T0 : 0 ≤ T) (h0 : 0 ≤ h)
    {j : ℤ} (good : strictEpochs T ω) (jp : 0 < j) (jb : j ≤ ω.1) :
    |epochAt T ω j-(j:ℝ)*h|≤(clockSup T h ω).toReal := by
  let i : Fin ω.1 := ⟨j.toNat-1,by
    have J : j.toNat≤ω.1 := Int.toNat_le.mpr jb
    have P : 0<j.toNat := by omega
    omega⟩
  have dev := deviation_control T0 h0 ω _ (Ioo_subset_Icc_self (sortedTick_inside T ω good i))
  have count : ((i.val+1:ℕ):ℝ)=(j:ℝ) := by
    have ep : i.val+1=j.toNat := by dsimp [i]; omega
    rw [ep,←Int.cast_natCast,Int.toNat_of_nonneg jp.le]
  unfold deviationAt at dev
  rw [ticks_at_sorted T ω good i,count,abs_sub_comm] at dev
  simpa only [epochAt,dite_eq_left (And.intro good (And.intro jp jb))] using dev

open scoped Classical in
theorem enough_ticks {T h δ : ℝ} (T0 : 0 ≤ T) (hp : 0 < h) {ω : Epochs}
    (small : (clockSup T h ω).toReal ≤ δ) (j : ℤ)
    (interior : (j : ℝ) * h ≤ T - δ) : j≤ω.1 := by
  have good := deviation_control T0 hp.le ω T ⟨T0,le_rfl⟩
  unfold deviationAt at good
  rw [ticks_end T0] at good
  have lb := (abs_le.mp (good.trans small)).1
  have a : (j:ℝ)*h≤(ω.1:ℝ)*h := by linarith
  exact_mod_cast (le_of_mul_le_mul_right a hp)

open scoped Classical in
theorem retimed_length_error {n : ℕ} {t u T δ : ℝ} {ω : Epochs}
    (T0 : 0 ≤ T) (t0 : 0 < t) (u0 : 0 < u) (gt : gridRound n t ≤ T - δ) (gu : gridRound n u ≤ T - δ)
    (strict : strictEpochs T ω) (small : (clockSup T (mesh n) ω).toReal ≤ δ) :
    |(epochAt T ω (gridIndex n u)-epochAt T ω (gridIndex n t))-(u-t)|<mesh n+2*δ := by
  have pos {t : ℝ} (ht : 0<t) : 0<gridIndex n t := by
    have H := ht.trans_le (round_cell n t).2.1
    change 0<((gridIndex n t:ℤ):ℝ)*mesh n at H
    exact_mod_cast (pos_of_mul_pos_left H (mesh_pos n).le)
  have ev (s : ℝ) (hp : 0<s) (hs : gridRound n s≤T-δ) :
      |epochAt T ω (gridIndex n s)-gridRound n s|≤δ :=
    (epochAt_dev T0 (mesh_pos n).le strict (pos hp)
          (enough_ticks T0 (mesh_pos n) small (gridIndex n s) hs)).trans small
  have tt := abs_le.mp (ev t t0 gt)
  have uu := abs_le.mp (ev u u0 gu)
  have scan := abs_lt.mp (exact_rounding_error n t u)
  have sc : scannedLength n t u=gridRound n u-gridRound n t := by
    simp only [scannedLength,gridRound,gridTime,Int.cast_sub,sub_mul]
  rw [sc] at scan
  rw [abs_lt]
  constructor <;> linarith only [tt.1,tt.2,uu.1,uu.2,scan.1,scan.2]

open scoped Classical in
/-- For each fixed bounded genuine block and each desired accuracy,
the *actual* Poissonized visit durations converge in probability,
with a literal T h / δ² bound on the common exceptional event. A
single clock controls the entire block; no independence of the
visible flanks is used. -/
theorem actual_retimed_block_tail {k : ℕ} (t : Fin (k + 1) → ℝ) {T ε : ℝ}
    (ins : ∀ i, t i ∈ Ioo 0 T) (T0 : 0 < T) (ε0 : 0 < ε) :
    ∃ δ : ℝ,0<δ ∧ ∀ᶠ n in atTop,
      (epochLaw (T/mesh n).toNNReal)
        {ω | ∃ i : Fin k, ε≤
          |(epochAt T ω (gridIndex n (t i.succ))-epochAt T ω (gridIndex n (t i.castSucc)))
             -(t i.succ-t i.castSucc)|}≤ENNReal.ofReal (T*mesh n/δ^2) := by
  let m := Finset.univ.sup' (Finset.univ_nonempty (α:=Fin (k+1))) t
  have mt : m<T := (Finset.sup'_lt_iff _).mpr (fun i _=>(ins i).2)
  let δ := min (ε/4) ((T-m)/4)
  have d0 : 0<δ := lt_min (by linarith) (by linarith)
  have dε : δ≤ε/4 := min_le_left _ _
  have dm : δ≤(T-m)/4 := min_le_right _ _
  refine ⟨δ,d0,?_⟩
  filter_upwards [mesh_lim.eventually (Iio_mem_nhds d0)] with n hn
  let μ := epochLaw (T/mesh n).toNNReal
  let E := {ω : Epochs | ∃ i : Fin k,ε≤
    |(epochAt T ω (gridIndex n (t i.succ))-epochAt T ω (gridIndex n (t i.castSucc)))
      -(t i.succ-t i.castSucc)|}
  have inc : E⊆{ω | δ<(clockSup T (mesh n) ω).toReal}∪{ω | ¬strictEpochs T ω} := by
    rintro ω ⟨i,hi⟩
    by_cases bad : δ<(clockSup T (mesh n) ω).toReal
    · exact Or.inl bad
    · by_cases st : strictEpochs T ω
      · exfalso
        have h (i : Fin (k+1)) : gridRound n (t i)≤T-δ := by
          have tk : t i≤m := Finset.le_sup' t (Finset.mem_univ i)
          linarith only [tk,(round_cell n (t i)).2.2,hn,dm,mt]
        have v := retimed_length_error T0.le (ins i.castSucc).1 (ins i.succ).1
          (h i.castSucc) (h i.succ) st (le_of_not_gt bad)
        linarith only [v,hi,hn,dε,ε0]
      · exact Or.inr st
  have z : μ {ω | ¬strictEpochs T ω}=0 := by
    simpa only [ae_iff,not_not] using strict_epoch_ae T0 (T/mesh n).toNNReal
  calc
    μ E≤μ ({ω | δ<(clockSup T (mesh n) ω).toReal}∪{ω | ¬strictEpochs T ω}) := measure_mono inc
    _≤μ {ω | δ<(clockSup T (mesh n) ω).toReal} + μ {ω | ¬strictEpochs T ω} := measure_union_le _ _
    _≤ENNReal.ofReal (T*mesh n/δ^2) := by
      rw [z,add_zero]
      exact clockSup_tail T0 (mesh_pos n) d0

open scoped Classical in
theorem epochAt_threshold {T : ℝ} {ω : Epochs} {j : ℤ}
    (g : strictEpochs T ω) (jp : 0 < j) (jb : j ≤ ω.1) (s : ℝ) :
    epochAt T ω j≤s ↔ j≤(ticks T s ω:ℤ) := by
  let i : Fin ω.1 := ⟨j.toNat-1,by
    have J : j.toNat≤ω.1 := Int.toNat_le.mpr jb
    omega⟩
  have eq : i.val+1=j.toNat := by dsimp [i]; omega
  have h := ticks_sorted_threshold T s ω g i
  rw [eq,Int.toNat_le] at h
  simpa only [epochAt,dite_eq_left (And.intro g (And.intro jp jb))] using h

open scoped Classical in
theorem read_constant_between_grid_jumps (x : GridWord) {a j b : ℤ} (aj : a ≤ j) (jb : j < b)
    (none : ∀ i : ℤ, a < i → i < b → ¬ changes x i) : x j=x a := by
  have h (d : ℕ) (dab : a+(d:ℤ)<b) : x (a+(d:ℤ))=x a := by
    induction d with
    | zero => simp
    | succ d ih =>
      have q := none (a+((d+1:ℕ):ℤ)) (by omega) dab
      unfold changes at q
      have eq : a+((d+1:ℕ):ℤ)-1=a+(d:ℤ) := by omega
      rw [eq] at q
      exact (not_not.mp q).symm.trans (ih (by omega))
  let k := (j-a).toNat
  have eq : a+(k:ℤ)=j := by dsimp [k]; omega
  simpa only [eq] using h k (eq.symm ▸ jb)

open scoped Classical in
/-- Between the two retained ranks the literal native clock playback
has exactly the sampled central color; the following rank ends it.
Thus differences of these epochs are actual complete observed holds. -/
theorem playback_between_retained_ranks (x : GridWord) {a b : ℤ} (ap : 0 < a) (ab : a < b)
    (none : ∀ j : ℤ, a < j → j < b → ¬ changes x j) (flip : changes x b)
    {T : ℝ} {ω : Epochs} (g : strictEpochs T ω) (haveB : b≤ω.1)
    (v : Icc 0 T) (vstart : epochAt T ω a≤v) (vend : (v:ℝ)<epochAt T ω b) :
    fullPlay T ((fun j : ℕ=>x j),ω) v=x a ∧ x b≠x a := by
  have h₁ := (epochAt_threshold g ap (ab.le.trans haveB) _).mp vstart
  have h₂ : (ticks T v ω:ℤ)<b := by
    by_contra np
    exact vend.not_ge ((epochAt_threshold g (ap.trans ab) haveB _).mpr (le_of_not_gt np))
  refine ⟨read_constant_between_grid_jumps x h₁ h₂ none,?_⟩
  have e := read_constant_between_grid_jumps x (j:=b-1) (by omega) (by omega) none
  exact fun h=>flip (e.trans h.symm)

open scoped Classical in
/-- Successive differences of a vector of ordered observation times. -/
def blockDurations {k : ℕ} (t : Fin (k + 1) → ℝ) : Fin k→ℝ := fun i=>t i.succ-t i.castSucc
open scoped Classical in
/-- Successive differences after replacing each observation time by the clock epoch at its
rounded grid index. -/
def playedDurations {k : ℕ} (n : ℕ) (t : Fin (k + 1) → ℝ) (T : ℝ) (ω : Epochs) : Fin k→ℝ :=
  fun i=>epochAt T ω (gridIndex n (t i.succ))-epochAt T ω (gridIndex n (t i.castSucc))

open scoped Classical in
/-- The exact boundary-null rule, applied conditionally to each
actual finite block. This gate can combine both outward selectors
and a central bin; no continuity of the indicator away from the
true vector is required. -/
theorem actual_retimed_gate_tail {k : ℕ} (t : Fin (k + 1) → ℝ) {T : ℝ}
    (ins : ∀ i, t i ∈ Ioo 0 T) (T0 : 0 < T)
    (G : Set (Fin k → ℝ)) (nb : blockDurations t ∉ frontier G) :
    ∃ δ : ℝ,0<δ ∧ ∀ᶠ n in atTop,
      (epochLaw (T/mesh n).toNNReal)
        {ω | ¬(playedDurations n t T ω∈G ↔ blockDurations t∈G)}≤
        ENNReal.ofReal (T*mesh n/δ^2) := by
  let v := blockDurations t
  let S := {w : Fin k→ℝ | w∈G ↔ v∈G}
  have N : S∈𝓝 v := by
    by_cases h : v∈G
    · have hi : v∈interior G := by
        by_contra ne
        exact nb ⟨subset_closure h,ne⟩
      have ev : ∀ᶠ w in 𝓝 v,w∈G := mem_interior_iff_mem_nhds.mp hi
      exact ev.mono (fun _ hg=>iff_of_true hg h)
    · have ho : v∈interior Gᶜ := by
        rw [interior_compl]
        intro hc
        exact nb ⟨hc,fun hi=>h (interior_subset hi)⟩
      have ev : ∀ᶠ w in 𝓝 v,w∈Gᶜ := mem_interior_iff_mem_nhds.mp ho
      exact ev.mono (fun _ hg=>iff_of_false hg h)
  obtain ⟨ε,εp,eS⟩ := Metric.mem_nhds_iff.mp N
  obtain ⟨δ,δp,he⟩ := actual_retimed_block_tail t ins T0 εp
  refine ⟨δ,δp,he.mono (fun n hn=>?_ )⟩
  apply (measure_mono ?_).trans hn
  intro ω hw
  change ∃ i : Fin k,ε≤|playedDurations n t T ω i-v i|
  by_contra h
  have all (i : Fin k) : |playedDurations n t T ω i-v i|<ε :=
    lt_of_not_ge (fun no=>h ⟨i,no⟩)
  exact hw (eS ((dist_pi_lt_iff εp).mpr (fun i=>by simpa only [Real.dist_eq] using all i)))

open scoped Classical in
theorem actual_retimed_gate_convergence {k : ℕ} (t : Fin (k + 1) → ℝ) {T : ℝ}
    (ins : ∀ i, t i ∈ Ioo 0 T) (T0 : 0 < T)
    (G : Set (Fin k → ℝ)) (nb : blockDurations t ∉ frontier G) :
    Tendsto (fun n=>(epochLaw (T/mesh n).toNNReal)
      {ω | ¬(playedDurations n t T ω∈G ↔ blockDurations t∈G)}) atTop (𝓝 0) := by
  obtain ⟨δ,_,bd⟩:=actual_retimed_gate_tail t ins T0 G nb
  have up : Tendsto (fun n=>ENNReal.ofReal (T*mesh n/δ^2)) atTop (𝓝 0) := by
    have v := (mesh_lim.const_mul T).div_const (δ^2)
    simpa only [Function.comp_def,mul_zero,zero_div,ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp v
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up
    (Eventually.of_forall (fun _=>zero_le)) bd

end
end U12B206
