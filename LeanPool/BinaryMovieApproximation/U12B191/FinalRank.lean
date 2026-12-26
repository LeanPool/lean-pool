/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B191.PhysicalCross

/-! The literal terminal state of the tagged held record is the
pre-jump state at the physically indexed final A-to-B arrival. -/

@[expose] public section
namespace U12B191
open A62U12.Ideal A62U12.Path U12B169 U12B172 U12B176 U12B179 U12B182 U12B184 U12B188
  MeasureTheory Set Filter
open scoped ENNReal Topology Function
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem ingress_clock_iff (d : X → Bool) (f : RegularPath X) (h : fullReady (wholeMovie f)) (n :
    ℕ) :
    ingress d f (clockTime (wholeMovie f) (n+1))↔
      d (atState n (wholeMovie f))=false ∧ d (atState (n+1) (wholeMovie f))=true := by
  let a := clockTime (wholeMovie f) n
  let b := clockTime (wholeMovie f) (n+1)
  have j : Jump f (f.val a) (f.val b) b := first_is_jump (step_native_clock f h n)
  rw [atState_native f h n,atState_native f h (n+1)]
  constructor
  · rintro ⟨x,e,hx,he,ja⟩
    obtain ⟨x',e'⟩:=jump_labels_unique j ja
    exact ⟨x'.symm ▸ hx,e'.symm ▸ he⟩
  · rintro ⟨hx,he⟩
    exact ⟨_,_,hx,he,j⟩

open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem interval_at_step (d : X → Bool) (f : RegularPath X) (h : fullReady (wholeMovie f)) (n : ℕ) :
    let a := clockTime (wholeMovie f) n
    let b := clockTime (wholeMovie f) (n+1)
    (intervalIngress d f 0 b).ncard=(intervalIngress d f 0 a).ncard+
      (if ingress d f b then 1 else 0) := by
  let a := clockTime (wholeMovie f) n
  let b := clockTime (wholeMovie f) (n+1)
  have st := clock_strict (wholeMovie f) h
  have ab : a<b := st (Nat.lt_succ_self n)
  have a0 : 0≤a := st.monotone (Nat.zero_le n)
  have skip {t : ℝ} (at' : a<t) (tb : t<b) (z : ingress d f t) : False := by
    obtain ⟨x,e,_,_,j⟩:=z
    exact no_jump_inside_first (step_native_clock f h n) at' tb j
  change (intervalIngress d f 0 b).ncard=(intervalIngress d f 0 a).ncard+_
  by_cases hb : ingress d f b
  · have eq : intervalIngress d f 0 b=insert b (intervalIngress d f 0 a) := by
      ext t
      constructor
      · intro p
        by_cases z : t=b
        · exact mem_insert_iff.mpr (Or.inl z)
        · have z' : t≤a := le_of_not_gt (fun at'=>skip at' (p.1.2.lt_of_ne z) p.2)
          exact mem_insert_of_mem _ ⟨⟨p.1.1,z'⟩,p.2⟩
      · rintro p
        rcases mem_insert_iff.mp p with rfl|p
        · exact ⟨⟨a0.trans_lt ab,le_rfl⟩,hb⟩
        · exact ⟨⟨p.1.1,p.1.2.trans ab.le⟩,p.2⟩
    have out : b ∉ intervalIngress d f 0 a := fun p => ab.not_ge p.1.2
    rw [ite_eq_left hb,eq,ncard_insert_of_notMem out (intervalIngress_finite d f 0 a)]
  · have eq : intervalIngress d f 0 b=intervalIngress d f 0 a := by
      ext t
      constructor
      · intro p
        have z : t≠b := fun k=>hb (k ▸ p.2)
        exact ⟨⟨p.1.1,le_of_not_gt (fun at'=>skip at' (p.1.2.lt_of_ne z) p.2)⟩,p.2⟩
      · exact fun p=>⟨⟨p.1.1,p.1.2.trans ab.le⟩,p.2⟩
    rw [ite_eq_right hb,eq,add_zero]

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
/-- Exact count of physical A→B ingresses and all color changes
at every chronological microscopic prefix. -/
theorem opposite_rank_clock (d : X → Bool) (f : RegularPath X) (h : fullReady (wholeMovie f))
    (start : d (f.val 0) = true) (n : ℕ) :
    2 * (intervalIngress (opp d) f 0 (clockTime (wholeMovie f) n)).ncard +
        (d (atState n (wholeMovie f))).toNat =
      switches d (wholeMovie f) n + 1 := by
  induction n with
  | zero =>
    have eq : intervalIngress (opp d) f 0 0 = ∅ := by simp [intervalIngress]
    simp [clockTime, switches, U12B188.atState, restRay, readPrefix, wholeMovie, stateZero,
      ray, observeReg, eq, start]
  | succ n
    ih =>
    rw [interval_at_step (opp d) f h n, switches_succ, ingress_clock_iff (opp d) f h n]
    cases a : d (atState n (wholeMovie f)) <;>
          cases b : d (atState (n + 1) (wholeMovie f)) <;>
        simp [opp, a, b, flipCount] at ih ⊢ <;>
      omega

omit [Fintype X] in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem rank_injective [Finite X] (d : X → Bool) (f : RegularPath X) {a b : ℝ}
    (a0 : 0 < a) (b0 : 0 < b) (pa : ingress d f a) (pb : ingress d f b)
    (eq : (intervalIngress d f 0 a).ncard = (intervalIngress d f 0 b).ncard) : a=b := by
  classical
  let : Fintype X := Fintype.ofFinite X
  have cut {s t : ℝ} (lt : s<t) (t0 : 0<t) (pt : ingress d f t) :
      (intervalIngress d f 0 s).ncard<(intervalIngress d f 0 t).ncard := by
    apply Set.ncard_lt_ncard ?_ (intervalIngress_finite d f 0 t)
    apply ssubset_of_subset_of_ne (fun q p=>⟨⟨p.1.1,p.1.2.trans lt.le⟩,p.2⟩)
    intro impossible
    have yes : t∈intervalIngress d f 0 t := ⟨⟨t0,le_rfl⟩,pt⟩
    have no : t∈intervalIngress d f 0 s := impossible.symm ▸ yes
    exact lt.not_ge no.1.2
  rcases lt_trichotomy a b with lt|law|gt
  · exact ((cut lt b0 pb).ne eq).elim
  · exact law
  · exact ((cut gt a0 pa).ne eq.symm).elim

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem terminal_matches_rank (d : X → Bool) (f : RegularPath X) (hr : fullReady (wholeMovie f))
    (a : Bilateral d f) (b : Bilateral (opp d) f) (root : ingress d f 0)
    {k n : ℕ} (k0 : 0 < k) (end' : wholeMovie f ∈ observedStop d k n univ) :
    clockTime (wholeMovie f) (n+1)=toCentral d (2*k-1) (0,f) := by
  let m := wholeMovie f
  let t := clockTime m (n+1)
  let u := toCentral d (2*k-1) (0,f)
  have rankT := opposite_rank_clock d f hr (ingress_right d root) (n+1)
  have bits := (stop_iff_rank d k n m).mp end'
  have stop := (stop_hit_succ d m end').2
  rw [stop,bits.2.2] at rankT
  have ct : (intervalIngress (opp d) f 0 t).ncard=2*k := by
    change 2*(intervalIngress (opp d) f 0 t).ncard+0=2*(2*k-1)+1+1 at rankT
    omega
  have cu : (intervalIngress (opp d) f 0 u).ncard=2*k := by
    have h := central_exact_rank d (2*k-1) f a b root
    change (intervalIngress (opp d) f 0 u).ncard=2*k-1+1 at h
    omega
  have p1 : d (U12B188.atState n (wholeMovie f))=true := bits.2.1
  have p2 : d (U12B188.atState (n+1) (wholeMovie f))=false := bits.2.2
  have it : ingress (opp d) f t := (ingress_clock_iff (opp d) f hr n).mpr
    ⟨by simp [opp,p1],by simp [opp,p2]⟩
  have iu : ingress (opp d) f u := ((physical_reroot_match d (2*k-1) f a b).forward 0 root).1
  have t0 : 0<t := clock_strict m hr (Nat.zero_lt_succ n)
  have u0 : 0<u := by
    by_contra! no
    have z : intervalIngress (opp d) f 0 u=∅ := by
      ext s
      exact ⟨fun p=>(p.1.1.not_ge (p.1.2.trans no)).elim,fun p=>p.elim⟩
    rw [z,ncard_empty] at cu
    omega
  exact rank_injective (opp d) f t0 u0 it iu (ct.trans cu.symm)

end
end U12B191
