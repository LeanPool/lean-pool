/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B194.SignedVisits

/-! The color cuts of a literal microscopic prefix are exactly the
true stationary reindex points, including the original terminal cut. -/

@[expose] public section
namespace U12B194
open Set MeasureTheory Filter A62U12.Ideal U12B169 U12B172 U12B176 U12B179 U12B182 U12B184 U12B188
open U12B191
open A62U12.Path hiding flux density
open scoped ENNReal
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

open scoped Classical in
/-- Least microscopic step by which the requested number of gate switches has occurred. -/
def cut (d : X → Bool) (m : PositiveRay X) (h : ∀ j, ∃ n, j ≤ switches d m n) (j : ℕ) :=
  Nat.find (h j)

open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem cut_zero (d : X → Bool) (m : PositiveRay X) (h : ∀ j, ∃ n, j ≤ switches d m n) :
    cut d m h 0=0 := by
  exact Nat.eq_zero_of_le_zero (Nat.find_min' (h 0) (Nat.zero_le _))

open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem cut_before (d : X → Bool) (m : PositiveRay X) (h : ∀ j, ∃ n, j ≤ switches d m n)
    {i j : ℕ} (ij : i < cut d m h j) : switches d m i<j :=
  lt_of_not_ge (Nat.find_min (h j) ij)

open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem cut_at (d : X → Bool) (m : PositiveRay X) (h : ∀ j, ∃ n, j ≤ switches d m n) (j : ℕ) :
    switches d m (cut d m h j)=j := by
  have hj := Nat.find_spec (h j)
  change j≤switches d m (cut d m h j) at hj
  rcases Nat.eq_zero_or_pos (cut d m h j) with e|pos
  · rw [e] at hj ⊢
    simp only [switches,Finset.range_zero,Finset.sum_empty] at hj ⊢
    omega
  · obtain ⟨n,e⟩:=Nat.exists_eq_succ_of_ne_zero pos.ne'
    have bp : switches d m n<j := cut_before d m h (show n<cut d m h j by omega)
    have hq := switches_succ d m n
    have fb := flip_le d m n
    have E : cut d m h j=n+1 := e
    rw [E] at hj ⊢
    omega

open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem cut_strict (d : X → Bool) (m : PositiveRay X) (h : ∀ j, ∃ n, j ≤ switches d m n) :
    StrictMono (cut d m h) := by
  intro i j ij
  by_contra! bad
  have s := switches_mono d m bad
  rw [cut_at,cut_at] at s
  omega

open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem cut_prev (d : X → Bool) (m : PositiveRay X) (h : ∀ j, ∃ n, j ≤ switches d m n)
    {i j : ℕ} (eq : cut d m h (j + 1) = i + 1) : switches d m i=j := by
  have u := cut_before d m h (show i<cut d m h (j+1) by omega)
  have v := cut_at d m h (j+1)
  rw [eq,switches_succ] at v
  have w := flip_le d m i
  omega

open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem atState_cut_color (d : X → Bool) (m : PositiveRay X) (h : ∀ j, ∃ n, j ≤ switches d m n)
    (start : d (atState 0 m) = true) (j : ℕ) :
    (d (atState (cut d m h j) m)).toNat=1-j%2 := by
  have q := switch_parity d m start (cut d m h j)
  rw [cut_at] at q
  cases v : d (atState (cut d m h j) m) <;> simp [v] at * <;> omega

open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem same_rank_clock (d : X → Bool) (f : RegularPath X) (h : fullReady (wholeMovie f))
    (start : d (f.val 0) = true) (n : ℕ) :
    2*(intervalIngress d f 0 (clockTime (wholeMovie f) n)).ncard+
      ((opp d) (atState n (wholeMovie f))).toNat=switches d (wholeMovie f) n := by
  induction n with
  | zero =>
    have eq : intervalIngress d f 0 0=∅ := by simp [intervalIngress]
    simp [clockTime,switches,U12B188.atState,restRay,readPrefix,wholeMovie,stateZero,
        ray,observeReg,eq,start,opp]
  | succ n ih =>
    rw [interval_at_step d f h n,switches_succ,ingress_clock_iff d f h n]
    cases a : d (atState n (wholeMovie f)) <;> cases b : d (atState (n+1) (wholeMovie f)) <;>
      simp [opp,a,b,flipCount] at ih ⊢ <;> omega

open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem atState_zero_color (d : X → Bool) (f : RegularPath X) (p : ingress d f 0) :
    d (atState 0 (wholeMovie f))=true := ingress_right d p

open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem even_cut_native (d : X → Bool) (f : RegularPath X) (r : fullReady (wholeMovie f))
    (bd : Bilateral d f) (p : ingress d f 0)
    (h : ∀ j, ∃ n, j ≤ switches d (wholeMovie f) n) (i : ℕ) :
    clockTime (wholeMovie f) (cut d (wholeMovie f) h (2*i))=walk d true i (0,f) := by
  rcases i.eq_zero_or_pos with z|ip
  · subst i
    simp [cut_zero,clockTime,U12B182.walk]
  let m := wholeMovie f
  let j := cut d m h (2*i)
  let t := clockTime m j
  let w := walk d true i (0,f)
  have cj : 0<j := by
    have e := cut_strict d m h (show 0<2*i by omega)
    rw [cut_zero] at e
    exact e
  obtain ⟨n,hn0⟩ := Nat.exists_eq_succ_of_ne_zero cj.ne'
  have hn : j=n+1 := hn0
  have hj : switches d m j=2*i := cut_at d m h _
  have hj0 : switches d m n=2*i-1 := by
    have hh : cut d m h ((2*i-1)+1)=n+1 := by
      rw [show 2*i-1+1=2*i by omega]
      exact hn
    exact cut_prev d m h hh
  have ps := switch_parity d m (atState_zero_color d f p) j
  have pr := switch_parity d m (atState_zero_color d f p) n
  have color : d (atState j m)=true := by
    rw [hj] at ps
    cases u : d (atState j m) <;> simp [u] at ps ⊢
  have pre : d (atState n m)=false := by
    rw [hj0] at pr
    cases u : d (atState n m) <;> simp [u] at pr ⊢; omega
  have tp : ingress d f t := by
    change ingress d f (clockTime m j)
    rw [hn,ingress_clock_iff d f r n]
    have c : d (atState (n+1) m)=true := by rwa [←hn]
    exact ⟨pre,c⟩
  have rank := same_rank_clock d f r (ingress_right d p) j
  change 2*(intervalIngress d f 0 t).ncard+((opp d) (atState j m)).toNat=switches d m j at rank
  have cnt : (intervalIngress d f 0 t).ncard=i := by
    simp [opp,color,hj] at rank
    omega
  have cw := walk_interval_count d i f bd le_rfl p
  have ce : intervalIngress d f 0 0=∅ := by simp [intervalIngress]
  rw [ce,ncard_empty,zero_add] at cw
  apply rank_injective d f (clock_strict m r cj) ((walk_literal d i f bd p).2 ip) tp
    ((walk_literal d i f bd p).1)
  exact cnt.trans cw.symm

open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem odd_cut_native (d : X → Bool) (f : RegularPath X) (r : fullReady (wholeMovie f))
    (bd : Bilateral d f) (be : Bilateral (opp d) f) (p : ingress d f 0)
    (h : ∀ j, ∃ n, j ≤ switches d (wholeMovie f) n) (i : ℕ) :
    clockTime (wholeMovie f) (cut d (wholeMovie f) h (2*i+1))=toCentral d i (0,f) := by
  let m := wholeMovie f
  let j := cut d m h (2*i+1)
  let t := clockTime m j
  let w := toCentral d i (0,f)
  have cj : 0<j := by
    have e := cut_strict d m h (show 0<2*i+1 by omega)
    rw [cut_zero] at e
    exact e
  obtain ⟨n,hn0⟩ := Nat.exists_eq_succ_of_ne_zero cj.ne'
  have hn : j=n+1 := hn0
  have hj : switches d m j=2*i+1 := cut_at d m h _
  have hh : cut d m h (2*i+1)=n+1 := hn
  have hj0 := cut_prev d m h hh
  have ps := switch_parity d m (atState_zero_color d f p) j
  have pr := switch_parity d m (atState_zero_color d f p) n
  have color : d (atState j m)=false := by
    rw [hj] at ps
    cases u : d (atState j m) <;> simp [u] at ps ⊢; omega
  have pre : d (atState n m)=true := by
    rw [hj0] at pr
    cases u : d (atState n m) <;> simp [u] at pr ⊢
  have tp : ingress (opp d) f t := by
    change ingress (opp d) f (clockTime m j)
    rw [hn,ingress_clock_iff (opp d) f r n]
    have e : d (atState (n+1) m)=false := by rwa [←hn]
    change (opp d) (atState n m)=false ∧ (opp d) (atState (n+1) m)=true
    exact ⟨by simp [opp,pre],by simp [opp,e]⟩
  have rank := opposite_rank_clock d f r (ingress_right d p) j
  change 2*(intervalIngress (opp d) f 0 t).ncard+(d (atState j m)).toNat=switches d m j+1 at rank
  have cnt : (intervalIngress (opp d) f 0 t).ncard=i+1 := by
    simp [color,hj] at rank
    omega
  have cw : (intervalIngress (opp d) f 0 w).ncard=i+1 := central_exact_rank d i f bd be p
  have pw : ingress (opp d) f w := ((physical_reroot_match d i f bd be).forward 0 p).1
  have w0 : 0<w := by
    by_contra! no
    have z : intervalIngress (opp d) f 0 w=∅ :=
      eq_empty_iff_forall_notMem.mpr (fun _ q=>q.1.1.not_ge (q.1.2.trans no))
    rw [z,ncard_empty] at cw
    omega
  exact rank_injective (opp d) f (clock_strict m r cj) w0 tp pw (cnt.trans cw.symm)

open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem cuts_end_at_stop (d : X → Bool) (m : PositiveRay X) (h : ∀ j, ∃ n, j ≤ switches d m n)
    {k n : ℕ} (p : m ∈ observedStop d k n univ) :
    cut d m h (2*(2*k-1)+1)=n+1 := by
  obtain ⟨u,v⟩:=stop_hit_succ d m p
  apply le_antisymm
  · exact Nat.find_min' (h _) v.ge
  · by_contra! e
    have w := switches_mono d m (show cut d m h (2*(2*k-1)+1)≤n by omega)
    rw [cut_at,u] at w
    omega

end
end U12B194
