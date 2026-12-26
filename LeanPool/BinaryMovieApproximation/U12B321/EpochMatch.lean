/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B232.RoundedFilm
public import LeanPool.BinaryMovieApproximation.U12B213.ProxyMovie
public import LeanPool.BinaryMovieApproximation.U12B143.ClockMax

/-! A finite signed time change for the actual retained epochs: align
real visible jumps, not the stationary word chain's self-loops. -/

@[expose] public section
namespace U12B321
open Set Filter Function MeasureTheory A62U12.Path
  U12B136 U12B143 U12B176 U12B206 U12B213 U12B229 U12B232
open A62U12.Ideal (Epochs ticks ticks_end)
noncomputable section



open scoped Topology Classical ENNReal NNReal BigOperators in
private theorem interpolate_clock (S : Finset ℝ) {a b r u : ℝ} (rp : 0 < r) (u0 : 0 ≤ u)
    (Ends : ∀ t ∈ S, r ≤ |a - t| ∧ r ≤ |b - t|)
    (Sep : ∀ t ∈ S, ∀ s ∈ S, s ≠ t → r ≤ |s - t|)
    (small : (S.card : ℝ) * u / r < 1)
    (D : ℝ → ℝ) (bD : ∀ t ∈ S, |D t| ≤ u) :
    ∃ c : ℝ ≃o ℝ,c a=a ∧ c b=b ∧ (∀ t,|c t-t|≤(S.card:ℝ)*u) ∧
      ∀ t∈S,c t=t+D t := by
  let F (x : ℝ) := ∑ t∈S,D t*hat r t x
  let q (x : ℝ) := x+F x
  have bound (x : ℝ) : |F x|≤(S.card:ℝ)*u := calc
    _ ≤ ∑ t∈S,|D t*hat r t x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t∈S,u := Finset.sum_le_sum fun t ht=>by
      rw [abs_mul,abs_of_nonneg (hat_bounds rp t x).1]
      exact (mul_le_mul_of_nonneg_left (hat_bounds rp t x).2 (abs_nonneg _)).trans
        (by simpa only [mul_one] using bD t ht)
    _ = _ := by simp
  have FD (x y : ℝ) : |F y-F x|≤((S.card:ℝ)*u/r)*|y-x| := by
    unfold F
    rw [←Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ t∈S,|D t*hat r t y-D t*hat r t x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t∈S,u*(|y-x|/r) := Finset.sum_le_sum fun t ht=>by
        rw [←mul_sub,abs_mul]
        exact (mul_le_mul_of_nonneg_left (hat_diff rp t x y) (abs_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (bD t ht) (div_nonneg (abs_nonneg _) rp.le))
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul];ring
  have qm : StrictMono q := by
    intro x y xy
    have v := FD x y
    rw [abs_of_pos (sub_pos.mpr xy)] at v
    have e := (abs_le.mp v).1
    have le := mul_lt_mul_of_pos_right small (sub_pos.mpr xy)
    dsimp only [q]
    linarith
  have qC : Continuous q := by
    have fc : Continuous F := continuous_finsetSum _ (fun i _=>by
      have C : Continuous (hat r i) := by unfold hat;fun_prop
      exact continuous_const.mul C)
    exact continuous_id.add fc
  have onto : Function.Surjective q := by
    intro y
    let l := y-(S.card:ℝ)*u-1
    let b := y+(S.card:ℝ)*u+1
    have lb : l≤b := by dsimp [l,b];linarith [mul_nonneg (Nat.cast_nonneg S.card) u0]
    have ql : q l≤y := by dsimp only [q,l];linarith [(abs_le.mp (bound l)).2]
    have qb : y≤q b := by dsimp only [q,b];linarith [(abs_le.mp (bound b)).1]
    obtain ⟨x,_,e⟩:=intermediate_value_Icc lb qC.continuousOn (show y∈Icc (q l) (q b) from ⟨ql,qb⟩)
    exact ⟨x,e⟩
  let c := StrictMono.orderIsoOfSurjective q qm onto
  refine ⟨c,?_,?_,fun t=>?_,fun t ht=>?_⟩
  · change a+F a=a
    rw [show F a=0 from Finset.sum_eq_zero
      (fun t ht=>by rw [hat_zero rp (Ends t ht).1,mul_zero]),add_zero]
  · change b+F b=b
    rw [show F b=0 from Finset.sum_eq_zero
      (fun t ht=>by rw [hat_zero rp (Ends t ht).2,mul_zero]),add_zero]
  · change |t+F t-t|≤_
    rw [add_sub_cancel_left]
    exact bound t
  · change t+F t=t+D t
    rw [show F t=D t from by
      unfold F
      rw [Finset.sum_eq_single_of_mem t ht (fun s hs ne=>by
        rw [hat_zero rp (Sep s hs t ht ne.symm),mul_zero]),hat_center,mul_one]]

open scoped Topology Classical ENNReal NNReal BigOperators in
private theorem ordinal_threshold {t h : ℝ} (hp : 0 < h) (x : ℕ) :
    t≤(x:ℝ)*h ↔ ⌈t/h⌉≤(x:ℤ) := by
  rw [Int.ceil_le,Int.cast_natCast,div_le_iff₀ hp]

open scoped Topology Classical ENNReal NNReal BigOperators in
/-- The native epoch-retimed sampled target, on a true continuity
window, has an endpoint-fixed visible matching clock. The small mesh
and clock tolerance depend on the actual film, not a uniform bound on
its number of jumps. There is no need to match extra silent epochs. -/
theorem actual_epoch_window_match (f : U12B206.Film) {T ε : ℝ} (T0 : 0 < T) (ep : 0 < ε)
    (no : f ∉ breakAt T) :
    ∃ δ>0,∀ {h : ℝ},0<h→h<δ→∀ ω : Epochs,strictEpochs T ω →
      (∀ s∈Icc 0 T,|(ticks T s ω:ℝ)*h-s|≤δ) →
      playbackLine T (sample h f,ω) ∈ windowMatch f 0 T ε := by
  let S := (allJumps_finite f 0 (T+1)).toFinset
  have mem (t : ℝ) : t∈S ↔ t∈allJumps f 0 (T+1) := (allJumps_finite f 0 (T+1)).mem_toFinset
  have n0 : (0:ℝ)∉S := fun e=>((mem 0).mp e).1.1.false
  have nT : T∉S := fun e=>no ((mem T).mp e).2
  obtain ⟨r,rp,Ends,Sep⟩:=separated_radius S n0 nT
  let M : ℝ := (S.card:ℝ)+1
  let δ := min (min ε r) 1/(4*M)
  have M1 : 1≤M := by dsimp [M]; linarith [Nat.cast_nonneg (α:=ℝ) S.card]
  have Mp : 0<M := zero_lt_one.trans_le M1
  have δp : 0<δ := div_pos (lt_min (lt_min ep rp) zero_lt_one) (by positivity)
  have δmul : 4*M*δ=min (min ε r) 1 := by dsimp [δ];field_simp
  have rδ : 2*δ<r := by
    have a := min_le_left (min ε r) 1
    have b := min_le_right ε r
    nlinarith [mul_le_mul_of_nonneg_right M1 δp.le]
  have δ1 : δ<1 := by
    have a := min_le_right (min ε r) 1
    nlinarith [mul_le_mul_of_nonneg_right M1 δp.le]
  have sm : (S.card:ℝ)*(2*δ)<min ε r := by
    have a := min_le_left (min ε r) 1
    dsimp only [M] at δmul
    nlinarith [mul_nonneg (Nat.cast_nonneg S.card : 0≤(S.card:ℝ)) δp.le]
  refine ⟨δ,δp,fun {h} hp hδ ω good cBound=>?_⟩
  let b : ℝ→ℤ := fun t=>⌈t/h⌉
  have kfit (t : ℝ) (tm : t∈S) (tT : t<T) : 0<b t ∧ b t≤(ω.1:ℤ) := by
    have t0 : 0<t := ((mem t).mp tm).1.1
    have tlo : t≤T-r := by
      have u := (Ends t tm).2
      rw [abs_of_pos (sub_pos.mpr tT)] at u
      linarith
    have u := (abs_le.mp (cBound T ⟨T0.le,le_rfl⟩)).1
    rw [ticks_end T0.le] at u
    refine ⟨not_le.mp fun he=>t0.not_ge ?_,(ordinal_threshold hp _).mp (by linarith)⟩
    have e := (ordinal_threshold (t:=t) hp 0).mpr (by exact he)
    simpa only [Nat.cast_zero,zero_mul] using e
  let idx (t : ℝ) (tm : t∈S) (tT : t<T) : Fin ω.1 :=
    ⟨(b t).toNat-1, by
      obtain ⟨p,q⟩:=kfit t tm tT
      have qt : (b t).toNat≤ω.1 := by omega
      have po : 0<(b t).toNat := by omega
      omega⟩
  have idx_val (t : ℝ) (tm : t∈S) (tT : t<T) :
      ((idx t tm tT).val+1:ℤ)=b t := by
    have e := (kfit t tm tT).1
    change ((Int.toNat (b t)-1:ℕ):ℤ)+1=b t
    omega
  let D (t : ℝ) : ℝ :=
    if q : t∈S ∧ t<T then sortedTick T ω good (idx t q.1 q.2)-t else 0
  have bD (t : ℝ) (tm : t∈S) : |D t|≤2*δ := by
    by_cases tt : t<T
    · dsimp only [D]
      rw [dite_eq_left ⟨tm,tt⟩]
      let j := idx t tm tt
      let x := sortedTick T ω good j
      have xb := sortedTick_inside T ω good j
      have K := cBound x ⟨xb.1.le,xb.2.le⟩
      change |(ticks T x ω:ℝ)*h-x|≤δ at K
      have ticks := ticks_at_sorted T ω good j
      change A62U12.Ideal.ticks T x ω=j.val+1 at ticks
      rw [ticks] at K
      have R : ((j.val+1:ℕ):ℝ)*h=nextTick h t := by
        unfold nextTick
        change ((j.val+1:ℕ):ℝ)*h=h*((b t:ℤ):ℝ)
        rw [←idx_val t tm tt,Int.cast_add,Int.cast_natCast,Int.cast_one,Nat.cast_add,
            Nat.cast_one,mul_comm]
      rw [R,abs_sub_comm] at K
      exact (abs_sub_le x (nextTick h t) t).trans (by
        have nd := nextTick_bounds hp t
        rw [abs_of_nonneg (sub_nonneg.mpr nd.1)]
        linarith)
    · simp [D,tt,δp.le]
  obtain ⟨C,c0,cT,disp,align⟩ :=
    interpolate_clock S rp (by positivity : 0≤2*δ) Ends Sep ((div_lt_one rp).mpr
        ((sm.trans_le (min_le_right ..))))
      D bD
  obtain ⟨c,hc⟩:=restrictClock C.strictMono C.continuous T0.le c0 cT
  refine ⟨c,fun s=>⟨?_,?_⟩⟩
  · rw [hc s]
    exact (disp s).trans_lt (sm.trans_le (min_le_left ..))
  · change f.val ((ticks T (c s) ω:ℝ)*h)=f.val s
    let v := (ticks T (c s) ω:ℝ)*h
    have vb : v∈Icc 0 (T+1) := by
      refine ⟨mul_nonneg (Nat.cast_nonneg _) hp.le,?_⟩
      have e := (abs_le.mp (cBound (c s) (c s).property)).2
      change v-(c s:ℝ)≤δ at e
      have ct := (c s).property.2
      linarith
    apply same_read_between (f:=f) ⟨s.property.1,by linarith [s.property.2]⟩ vb
    intro t tm
    have ts := (mem t).mpr tm
    by_cases tT : t<T
    · have E := align t ts
      dsimp only [D] at E
      rw [dite_eq_left ⟨ts,tT⟩] at E
      have Et : C t=sortedTick T ω good (idx t ts tT) := by linarith
      change t≤(s:ℝ) ↔ t≤(ticks T (c s) ω:ℝ)*h
      rw [ordinal_threshold hp]
      change t≤(s:ℝ) ↔ b t≤(ticks T (c s) ω:ℤ)
      rw [←idx_val t ts tT]
      have idxCast : (((idx t ts tT).val:ℤ)+1≤(ticks T (c s) ω:ℤ)) ↔
          (idx t ts tT).val+1≤ticks T (c s) ω := by exact_mod_cast Iff.rfl
      rw [idxCast,←ticks_sorted_threshold T (c s) ω good (idx t ts tT),←Et,hc s,C.le_iff_le]
    · have tt : T<t := lt_of_le_of_ne (le_of_not_gt tT) (fun eq=>nT (eq ▸ ts))
      have tr := (Ends t ts).2
      rw [abs_of_neg (sub_neg.mpr tt)] at tr
      have vv := (abs_le.mp (cBound (c s) (c s).property)).2
      change v-(c s:ℝ)≤δ at vv
      have vt : v<t := by linarith [(c s).property.2]
      exact iff_of_false (not_le_of_gt (s.property.2.trans_lt tt)) (not_le_of_gt vt)

open scoped Topology Classical ENNReal NNReal BigOperators in
/-- Translate a true continuity-window time change, and extend it by
the identity off that window. Clamped colors then match globally. -/
theorem shifted_clamp_window_metric (a : ℝ) {T η : ℝ} (T0 : 0 < T) (η0 : 0 < η) :
    ∃ ε>0,∀ f g : Film,g∈windowMatch f 0 T ε →
      nativeDist (timeShift (-a) (clipRegular T T0.le f))
        (timeShift (-a) (clipRegular T T0.le g))≤η := by
  have uc := isCompact_Icc.uniformContinuousOn_of_continuous
    (s:=Icc a (a+T)) Real.continuous_arctan.continuousOn
  obtain ⟨ε,ep,eu⟩:=Metric.uniformContinuousOn_iff.mp uc η η0
  refine ⟨ε,ep,fun f g ⟨c,ct⟩=>?_⟩
  have zero : (c ⟨0,⟨le_rfl,T0.le⟩⟩:ℝ)=0 := by
    obtain ⟨s,e⟩ := c.surjective ⟨0,⟨le_rfl,T0.le⟩⟩
    have q := c.monotone (show (⟨0,⟨le_rfl,T0.le⟩⟩ : Icc 0 T)≤s from s.property.1)
    rw [e] at q
    exact le_antisymm q (c _).property.1
  have last : (c ⟨T,⟨T0.le,le_rfl⟩⟩:ℝ)=T := by
    obtain ⟨s,e⟩ := c.surjective ⟨T,⟨T0.le,le_rfl⟩⟩
    have q := c.monotone (show s≤(⟨T,⟨T0.le,le_rfl⟩⟩ : Icc 0 T) from s.property.2)
    rw [e] at q
    exact le_antisymm (c _).property.2 q
  let F := timeShift (-a) (clipRegular T T0.le f)
  let G := timeShift (-a) (clipRegular T T0.le g)
  let neg : ℝ ≃o ℝ := OrderIso.addRight (-a)
  obtain ⟨C,ins,out⟩:=extendClock T0.le c
  let K : ℝ ≃o ℝ := neg.trans (C.trans neg.symm)
  have kv (t : ℝ) : K t = C (t-a)+a := by
    change neg.symm (C (t+ -a))=_
    rw [show t+ -a=t-a by ring]
    simp only [neg,OrderIso.addRight_symm,neg_neg,OrderIso.addRight_apply]
  apply (nativeDist_le_clock F G K).trans
  apply clockSize_le
  intro t
  have fe (u : ℝ) : F.val u=f.val (capTime T (u-a)) := by
    change f.val (capTime T (u+ -a))=_
    rw [show u+ -a=u-a by ring]
  have ge (u : ℝ) : G.val u=g.val (capTime T (u-a)) := by
    change g.val (capTime T (u+ -a))=_
    rw [show u+ -a=u-a by ring]
  by_cases inside : t∈Icc a (a+T)
  · have M : t-a∈Icc 0 T := ⟨by linarith [inside.1],by linarith [inside.2]⟩
    let s : Icc 0 T := ⟨t-a,M⟩
    have ce : K t-a=(c s:ℝ) := by
      rw [kv,add_sub_cancel_right]
      exact ins s
    have Kmem : K t∈Icc a (a+T) := by
      have p := (c s).property
      exact ⟨by linarith [p.1],by linarith [p.2]⟩
    have small : |K t-t|<ε := by
      have e : K t-t=(c s:ℝ)-(s:ℝ) := by
        rw [←ce]
        change K t-t=K t-a-(t-a)
        ring
      rw [e]
      exact (ct s).1
    have HC : |χ (K t)-χ t|≤η := by
      have e := eu (K t) Kmem t inside (by simpa only [Real.dist_eq] using small)
      simpa only [Real.dist_eq] using e.le
    refine max_le HC ((shade_diff_same_color (f:=F) (g:=G) ?_).trans HC)
    rw [fe,ge,ce,cap_inside_id M,cap_inside_id (c s).property]
    exact (ct s).2
  · have O : t-a∉Icc 0 T := by
      rintro ⟨x,y⟩
      exact inside ⟨by linarith,by linarith⟩
    have same : K t=t := by rw [kv,out _ O,sub_add_cancel]
    have col : G.val t=F.val t := by
      rw [fe,ge]
      by_cases e : t<a
      · have p : capTime T (t-a)=0 := by
          unfold capTime
          rw [max_eq_left (by linarith),min_eq_right T0.le]
        rw [p]
        have H := (ct ⟨0,⟨le_rfl,T0.le⟩⟩).2
        rw [zero] at H
        exact H
      · have x : a+T<t := lt_of_not_ge fun q=>inside ⟨le_of_not_gt e,q⟩
        have p : capTime T (t-a)=T :=
          min_eq_left ((by linarith : T≤t-a).trans (le_max_right ..))
        rw [p]
        have H := (ct ⟨T,⟨T0.le,le_rfl⟩⟩).2
        rw [last] at H
        exact H
    change max |χ (K t)-χ t| |shade G (K t)-shade F t|≤η
    rw [same]
    simp [shade,col,η0.le]


end
end U12B321
