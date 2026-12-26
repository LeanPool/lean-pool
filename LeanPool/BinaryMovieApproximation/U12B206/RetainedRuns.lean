/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B206.TargetRate

/-! On the fixed target, every genuine adjacent complete visit in a
finite selected block has the actual adjacent sampled run at all fine
meshes; round only the two true crossing times, not a hidden oracle. -/

@[expose] public section
namespace U12B206
open Set Filter MeasureTheory A62U12.Path U12B176
open scoped Topology
noncomputable section



open scoped Classical in
/-- Index of the first grid time at or above the specified real time. -/
def gridIndex (n : ℕ) (t : ℝ) : ℤ := ⌈t/mesh n⌉
open scoped Classical in
/-- Physical time represented by the integer site at this mesh. -/
def gridTime (n : ℕ) (j : ℤ) : ℝ := (j:ℝ)*mesh n
open scoped Classical in
/-- Round a real time upward to the observation grid. -/
def gridRound (n : ℕ) (t : ℝ) := gridTime n (gridIndex n t)

open scoped Classical in
theorem round_cell (n : ℕ) (t : ℝ) :
    gridTime n (gridIndex n t-1)<t ∧ t≤gridRound n t ∧ gridRound n t<t+mesh n := by
  have p := mesh_pos n
  have le := (div_le_iff₀ p).mp (Int.le_ceil (t/mesh n))
  have hi := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (t/mesh n)) p
  have ex : t/mesh n*mesh n=t := div_mul_cancel₀ _ p.ne'
  rw [add_mul,one_mul,ex] at hi
  refine ⟨?_,le,hi⟩
  simp only [gridTime,Int.cast_sub,Int.cast_one,sub_mul,one_mul]
  change (((⌈t/mesh n⌉):ℤ):ℝ)*mesh n-mesh n<t
  linarith

open scoped Classical in
theorem round_tendsto (t : ℝ) : Tendsto (fun n=>gridRound n t) atTop (𝓝 t) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (by simpa only [add_zero] using (tendsto_const_nhds (x:=t)).add mesh_lim)
  · exact Eventually.of_forall (fun n=>(round_cell n t).2.1)
  · exact Eventually.of_forall (fun n=>(round_cell n t).2.2.le)

open scoped Classical in
theorem gridTime_strict (n : ℕ) : StrictMono (gridTime n) := by
  intro j k jk
  exact mul_lt_mul_of_pos_right (by exact_mod_cast jk) (mesh_pos n)

open scoped Classical in
theorem gridIndex_mono (n : ℕ) : Monotone (gridIndex n) :=
  fun _ _ hs=>Int.ceil_mono (div_le_div_of_nonneg_right hs (mesh_pos n).le)

open scoped Classical in
theorem actual_jump_seen (f : Film) {t : ℝ} {x e : Bool} (jt : Jump f x e t) :
    ∀ᶠ n in atTop,(sample (mesh n) f) (gridIndex n t-1)=x ∧
      (sample (mesh n) f) (gridIndex n t)=e := by
  filter_upwards [resolved_tick f jt] with n hn
  have z := round_cell n t
  have s := hn (gridTime n (gridIndex n t-1)) (gridRound n t) z.1 z.2.1 (by
    unfold gridRound gridTime
    push_cast
    ring_nf; linarith)
  exact ⟨s.1,s.2.1⟩

open scoped Classical in
/-- An intervening observed grid flip between two actually adjacent
physical jumps is impossible. The width is not assumed comparable to
any global minimum spacing; it shrinks around these two true jumps. -/
theorem actual_adjacent_run (f : Film) {t u : ℝ} {x e y z : Bool} (tu : t < u)
    (jt : Jump f x e t) (ju : Jump f y z u)
    (adj : ∀ s ∈ Ioo t u, ∀ a b,¬Jump f a b s) :
    ∀ᶠ n in atTop,
      gridIndex n t<gridIndex n u ∧
      changes (sample (mesh n) f) (gridIndex n t) ∧
      changes (sample (mesh n) f) (gridIndex n u) ∧
      ∀ j,gridIndex n t<j→j<gridIndex n u→¬changes (sample (mesh n) f) j := by
  have sep := (round_tendsto t).eventually (Iio_mem_nhds tu)
  filter_upwards [actual_jump_seen f jt,actual_jump_seen f ju,sep] with n ht hu hn
  have ix : gridIndex n t<gridIndex n u := by
    by_contra nt
    exact hn.not_ge ((round_cell n u).2.1.trans ((gridTime_strict n).monotone (le_of_not_gt nt)))
  refine ⟨ix,?_,?_,?_⟩
  · simpa only [changes,ht.1,ht.2] using jt.1
  · simpa only [changes,hu.1,hu.2] using ju.1
  · intro j lj ju' hh
    have jj : gridTime n (j-1)<gridTime n j := gridTime_strict n (by omega)
    change f.val (gridTime n (j-1))≠f.val (gridTime n j) at hh
    obtain ⟨v,hv,jv⟩:=first_change_Ioc (f:=f) jj hh.symm
    have tv : t<v := (round_cell n t).2.1.trans_lt
      (((gridTime_strict n).monotone (show gridIndex n t≤j-1 by omega)).trans_lt hv.1)
    have vu : v<u := hv.2.trans_lt (((gridTime_strict n).monotone
      (show j≤gridIndex n u-1 by omega)).trans_lt (round_cell n u).1)
    exact adj v ⟨tv,vu⟩ _ _ jv

open scoped Classical in
/-- Duration inferred from the difference of the upward-rounded grid indices. -/
def scannedLength (n : ℕ) (t u : ℝ) : ℝ := ((gridIndex n u-gridIndex n t:ℤ):ℝ)*mesh n

open scoped Classical in
theorem exact_rounding_error (n : ℕ) (t u : ℝ) :
    |scannedLength n t u-(u-t)|<mesh n := by
  have v := round_cell n t
  have w := round_cell n u
  have e : scannedLength n t u=gridRound n u-gridRound n t := by
    simp only [scannedLength,gridRound,gridTime,Int.cast_sub,sub_mul]
  rw [e,abs_lt]
  exact ⟨by linarith [v.2.2,w.2.1],by linarith [v.2.1,w.2.2]⟩

open scoped Classical in
theorem scannedLength_limit (t u : ℝ) : Tendsto (fun n=>scannedLength n t u) atTop (𝓝 (u-t)) := by
  have H := (round_tendsto u).sub (round_tendsto t)
  apply H.congr
  intro n
  simp only [scannedLength,gridRound,gridTime,Int.cast_sub,sub_mul]

open scoped Classical in
/-- Generic finite block of consecutive genuine visits, with no
assumption of independence across the visits. Thus any measurable
selection whose duration boundary is absent on that block stabilizes
on the actual unretimed grid. -/
theorem complete_block_scan (f : Film) {k : ℕ} (t : Fin (k + 1) → ℝ)
    (colors : Fin (k + 1) → Bool) (source : Fin (k + 1) → Bool)
    (jumps : ∀ i, Jump f (source i) (colors i) (t i))
    (proper : ∀ i : Fin k,t i.castSucc<t i.succ)
    (adj : ∀ i : Fin k,∀ s∈Ioo (t i.castSucc) (t i.succ),∀ x e,¬Jump f x e s) :
    (∀ᶠ n in atTop,∀ i : Fin k,
      gridIndex n (t i.castSucc)<gridIndex n (t i.succ) ∧
      changes (sample (mesh n) f) (gridIndex n (t i.castSucc)) ∧
      changes (sample (mesh n) f) (gridIndex n (t i.succ)) ∧
      ∀ j,gridIndex n (t i.castSucc)<j→j<gridIndex n (t i.succ)→
        ¬changes (sample (mesh n) f) j) ∧
    Tendsto (fun n (i : Fin k)=>scannedLength n (t i.castSucc) (t i.succ)) atTop
      (𝓝 (fun i=>t i.succ-t i.castSucc)) :=
  ⟨(eventually_all_finite (Set.finite_univ : (Set.univ : Set (Fin k)).Finite)).mpr
      (fun i _=>actual_adjacent_run f (proper i) (jumps _) (jumps _) (adj i))
      |>.mono (fun _ h i=>h i (mem_univ _)),
    tendsto_pi_nhds.mpr (fun _=>scannedLength_limit _ _)⟩

open scoped Classical in
theorem scan_gate_boundary_free {k : ℕ} {G : Set (Fin k → ℝ)} {v : Fin k → ℝ}
    {A : ℕ → Fin k → ℝ} (a : Tendsto A atTop (𝓝 v)) (nb : v ∉ frontier G) :
    ∀ᶠ n in atTop,(A n∈G ↔ v∈G) := by
  by_cases h : v∈G
  · have hi : v∈interior G := by
      by_contra ne
      exact nb ⟨subset_closure h,ne⟩
    exact (a.eventually (mem_interior_iff_mem_nhds.mp hi)).mono fun _ h' => iff_of_true h' h
  · have ho : v∈interior Gᶜ := by
      rw [interior_compl]
      intro hc
      exact nb ⟨hc,fun hi=>h (interior_subset hi)⟩
    exact (a.eventually (mem_interior_iff_mem_nhds.mp ho)).mono fun _ h' => iff_of_false h' h

end
end U12B206
