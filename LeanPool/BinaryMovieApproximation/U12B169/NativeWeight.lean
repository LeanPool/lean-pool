/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B169.HeldWeight

/-! The vector chart of the complete held law uses the original native
microscopic clock factors. There is no auxiliary or discretized clock. -/

@[expose] public section
namespace U12B169
open A62U12.Ideal U12B161 U12B164 Set
open A62U12.Path hiding flux
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
variable (C : Rival X) (d : X → Bool)

/-- List each nonterminal holding time together with the state reached by the following jump. -/
def nativeGaps {n : ℕ} (z : Trace X n) : List (ℝ×X) :=
  List.ofFn (fun i : Fin n=>((z i.castSucc).2,(z i.succ).1))

omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem nativeGaps_succ (n : ℕ) (z : Trace X (n + 1)) :
    nativeGaps z=((z 0).2,(z 1).1)::nativeGaps (fun i : Fin (n+1)=>z i.succ) := by
  unfold nativeGaps
  rw [List.ofFn_succ]
  simp [Fin.castSucc_succ]

omit [Fintype X] in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem nativeGaps_last [Finite X] {n : ℕ} (z : Trace X n) :
    lastState (z 0).1 (nativeGaps z)=(z (Fin.last n)).1 := by
  let : Fintype X := Fintype.ofFinite X
  induction n with
  | zero =>
    simp [nativeGaps,lastState,Fin.last_zero]
  | succ n ih =>
    rw [nativeGaps_succ]
    change lastState ((fun i : Fin (n+1)=>z i.succ) 0).1
      (nativeGaps (fun i : Fin (n+1)=>z i.succ))=_
    have h := ih (fun i : Fin (n+1)=>z i.succ)
    simpa only [Fin.succ_last] using h

omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem native_hold_product {n : ℕ} (z : Trace X n) :
    horizonD C 0 (z (Fin.last n)).2 (z 0).1 (nativeGaps z)=
      holdProd C z*stepProd C.rate z := by
  induction n with
  | zero => simp [nativeGaps,horizonD,holdProd,stepProd,Fin.last_zero]
  | succ n ih =>
    let w : Trace X n := fun i=>z i.succ
    have e : (z (Fin.last (n+1))).2=(w (Fin.last n)).2 := by simp [w]
    rw [nativeGaps_succ, e]
    simp only [horizonD,zero_mul,add_zero,perturbed,mul_one]
    change Real.exp (-exits C (z 0).1*(z 0).2)*C.rate (z 0).1 (z 1).1*
      horizonD C 0 (w (Fin.last n)).2 (w 0).1 (nativeGaps w)=_
    rw [ih]
    have hh : holdProd C z=Real.exp (-exits C (z 0).1*(z 0).2)*holdProd C w :=
      Fin.prod_univ_succ _
    have ss : stepProd C.rate z=C.rate (z 0).1 (z 1).1*stepProd C.rate w := by
      unfold stepProd
      exact (Fin.prod_univ_succ _).trans (by simp [w,Fin.castSucc_succ])
    rw [hh,ss]
    ring

omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
/-- The forward density of the selected complete color block is
exactly the preexisting native held-path density, including the
same stationary entrance and final boundary hazard. -/
theorem forward_is_native {n : ℕ} (z : Trace X n)
    (ha : d (z 0).1 = true) (hb : d (z (Fin.last n)).1 = true) :
    forward C d z=
      blockTraceDensity C d ⟨(z 0).1,ha⟩ ⟨(z (Fin.last n)).1,hb⟩
        (z (Fin.last n)).2 (nativeGaps z) := by
  simp [forward,blockTraceDensity,entrance,departure,ha,hb,native_hold_product,mul_assoc]

omit [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem entrance_pos_iff (i : X) : 0<entrance C d i↔0<departure C d i := by
  by_cases h : d i=true
  · simpa [entrance,departure,h] using endpoint_support C d ⟨i,h⟩
  · simp [entrance,departure,h]

omit [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem step_prod_pos {n : ℕ} (z : Trace X n) :
    0<stepProd C.rate z↔∀ i : Fin n,0<C.rate (z i.castSucc).1 (z i.succ).1 := by
  unfold stepProd
  refine ⟨fun h i=>?_,fun h=>Finset.prod_pos fun i _=>h i⟩
  by_contra h0
  have zz := (le_of_not_gt h0).antisymm (C.nonneg ..)
  exact h.ne' (Finset.prod_eq_zero (Finset.mem_univ i) zz) |>.elim

omit [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem step_prod_other_pos {n : ℕ} (z : Trace X n) :
    0<stepProd (fun i j=>C.rate j i) z↔∀ i : Fin n,0<C.rate (z i.succ).1 (z i.castSucc).1 := by
  unfold stepProd
  refine ⟨fun h i=>?_,fun h=>Finset.prod_pos fun i _=>h i⟩
  by_contra h0
  have zz := (le_of_not_gt h0).antisymm (C.nonneg ..)
  exact h.ne' (Finset.prod_eq_zero (Finset.mem_univ i) zz) |>.elim

omit [DecidableEq X] [MeasurableSingletonClass X] in
theorem swapped_support {n : ℕ} (z : Trace X n) :
    0<forward C d (revE n z)↔0<forward C d z := by
  unfold forward
  rw [hold_reverse,step_reverse]
  simp only [rev_apply,Fin.rev_zero,Fin.rev_last]
  have hold : 0<holdProd C z := Finset.prod_pos fun _ _=>(Real.exp_pos _)
  have p1 : 0≤stepProd C.rate z := Finset.prod_nonneg fun _ _=>C.nonneg ..
  have p2 : 0≤stepProd (fun i j=>C.rate j i) z := Finset.prod_nonneg fun _ _=>C.nonneg ..
  have split (i j : X) (p : ℝ) (hp : 0≤p) :
      0<entrance C d i*holdProd C z*p*departure C d j↔
        0<entrance C d i ∧ 0<p ∧ 0<departure C d j := by
    constructor
    · intro h
      have e := pos_of_mul_pos_left h (departure_nn C d j)
      exact ⟨pos_of_mul_pos_left (pos_of_mul_pos_left e hp) hold.le,
        pos_of_mul_pos_right e (mul_nonneg (entrance_nn C d i) hold.le),
        pos_of_mul_pos_right h (mul_nonneg (mul_nonneg (entrance_nn C d i) hold.le) hp)⟩
    · exact fun ⟨u,w,v⟩=>mul_pos (mul_pos (mul_pos u hold) w) v
  rw [split _ _ _ p1,split _ _ _ p2,step_prod_pos,step_prod_other_pos,
    entrance_pos_iff C d,entrance_pos_iff C d]
  constructor
  · rintro ⟨a,h,b⟩
    exact ⟨b,fun i=>C.reciprocal _ _ (h i),a⟩
  · rintro ⟨a,h,b⟩
    exact ⟨b,fun i=>C.reciprocal _ _ (h i),a⟩

omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
theorem held_support {n : ℕ} (k : ℕ) (z : Trace X n) :
    0<heldDensity C d k (revE n z)↔0<heldDensity C d k z := by
  classical
  by_cases h : z∈accepted d k
  · simp [heldDensity,h,(accepted_reverse d k z).mpr h,swapped_support]
  · simp [heldDensity,h,mt (accepted_reverse d k z).mp h]

/-- Sum stationary flux affinities over all directed edges traversed by the trace. -/
def edgeScore {n : ℕ} (z : Trace X n) :=
  ∑ i : Fin n,affinityQ C (z i.castSucc).1 (z i.succ).1

/-- Ratio of incoming entrance flux to stationary mass times the outside departure rate. -/
def edgeEndpoint (i : X) := entrance C d i/(C.π i*departure C d i)

/-- Edge-affinity sum corrected by the initial and terminal log boundary ratios. -/
def heldScore {n : ℕ} (z : Trace X n) :=
  edgeScore C z+(Real.log (edgeEndpoint C d (z 0).1)-Real.log (edgeEndpoint C d (z (Fin.last n)).1))

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
omit [DecidableEq X] in
theorem step_tilt {n : ℕ} (z : Trace X n) :
    Real.exp (edgeScore C z)*stepProd (reversedRival C).rate z=stepProd C.rate z := by
  classical
  unfold edgeScore stepProd
  rw [Real.exp_sum,←Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _=>rate_tilt_exact C _ _)

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
omit [DecidableEq X] in
/-- True microscopic log ratio on the held coordinate chart, with all
full holding rates cancelled and both physical endpoint signs. -/
theorem heldScore_exact {n : ℕ} (z : Trace X n) (h : 0 < forward C d z) :
    Real.log (forward C d z/forward (reversedRival C) d z)=heldScore C d z := by
  let a := (z 0).1
  let b := (z (Fin.last n)).1
  let H := holdProd C z
  let W := stepProd C.rate z
  let V := stepProd (reversedRival C).rate z
  have H0 : 0≤H := Finset.prod_nonneg fun _ _=>(Real.exp_pos _).le
  have W0 : 0≤W := Finset.prod_nonneg fun _ _=>C.nonneg ..
  change 0<entrance C d a*H*W*departure C d b at h
  have fst := pos_of_mul_pos_left h (departure_nn C d b)
  have ia := pos_of_mul_pos_left (pos_of_mul_pos_left fst W0) H0
  have Hb := pos_of_mul_pos_right (pos_of_mul_pos_left fst W0) (entrance_nn C d a)
  have Wp := pos_of_mul_pos_right fst (mul_nonneg (entrance_nn C d a) H0)
  have WV : Real.exp (edgeScore C z)*V=W := step_tilt C z
  have Vp : 0<V := by
    rw [←WV] at Wp
    exact pos_of_mul_pos_right Wp (Real.exp_pos _).le
  have jb := pos_of_mul_pos_right h (mul_nonneg (mul_nonneg (entrance_nn C d a) H0) W0)
  have aE := (entrance_pos_iff C d a).mp ia
  have bI := (entrance_pos_iff C d b).mpr jb
  have pos (i : X) (hi : 0<entrance C d i) (he : 0<departure C d i) :
      0<edgeEndpoint C d i := div_pos hi (mul_pos (C.positive _) he)
  unfold forward
  rw [rev_entrance,rev_departure,holding_of_reverse_rival,←step_tilt C z]
  change Real.log ((entrance C d a*H*(Real.exp (edgeScore C z)*V)*departure C d b)/
    (C.π a*departure C d a*H*V*(entrance C d b/C.π b)))=_
  rw [show (entrance C d a*H*(Real.exp (edgeScore C z)*V)*departure C d b)/
      (C.π a*departure C d a*H*V*(entrance C d b/C.π b))=
      Real.exp (edgeScore C z)*(edgeEndpoint C d a/edgeEndpoint C d b) by
    unfold edgeEndpoint
    field_simp [(C.positive a).ne',(C.positive b).ne',Hb.ne',Vp.ne',aE.ne',bI.ne',jb.ne']]
  rw [Real.log_mul (Real.exp_pos _).ne' (div_pos (pos a ia aE) (pos b bI jb)).ne',
    Real.log_exp,Real.log_div (pos a ia aE).ne' (pos b bI jb).ne']
  rfl

end
end U12B169
