/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.AggregateKL
public import LeanPool.BinaryMovieApproximation.RawPeakTransfer
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzpObservedPrice

/-! Supports the binary-movie formalization, beginning with `expLaw_no_real_atom`. -/

@[expose] public section
noncomputable section
namespace C195.IdealMovie
open MeasureTheory Set Filter
open A62U12.Ideal A62U12.Family A62U12.Accuracy A62U12.Bridge A62U12.Path
open C195.ActualFlank C195.MovieBin C195.AggregateKL
open scoped ENNReal NNReal





/-- Exact measured interval boundaries: every full ideal duration has the
native Exp(1) marginal, even after lifting the null event to ordinary time. -/
theorem expLaw_no_real_atom (q : ℝ) : expLaw {t : ℝ≥0 | (t:ℝ)=q}=0 := by
  have ms : MeasurableSet {t : ℝ≥0 | (t:ℝ)=q} := measurableSet_eq_fun (by fun_prop) measurable_const
  apply (withDensity_absolutelyContinuous _ _)
  rw [clockVol,Measure.map_apply (by fun_prop) ms,posVol,Measure.restrict_apply (by measurability)]
  apply measure_mono_null (t:={q})
  · rintro t ⟨ht,hp⟩
    change ((t.toNNReal:ℝ)=q) at ht
    rw [Real.coe_toNNReal _ hp.out.le] at ht
    exact ht
  · exact measure_singleton _

theorem no_edge_atoms (k c hc b) (q : ℝ) :
    ∀ᵐ p ∂ordinary k c hc b,∀ i : ℤ,(p.1 i:ℝ)≠q := by
  rw [ae_all_iff]
  intro i
  have m : MeasurableSet {t : ℝ≥0 | (t:ℝ)=q} := measurableSet_eq_fun (by fun_prop) measurable_const
  let E : Set Lengths := (fun s => s i) ⁻¹' {t : ℝ≥0 | (t:ℝ)=q}
  have e : atCross k c hc b E=0 := by
    rw [←Measure.map_apply (measurable_pi_apply i) m,crossing_time]
    exact expLaw_no_real_atom _
  apply ae_restrict_of_ae
  rw [ae_iff]
  have qeq : {p : OriginSpace | ¬ (p.1 i:ℝ)≠q}=E ×ˢ (univ : Set ℝ) := by
    ext p
    simp [E]
  rw [qeq,Measure.prod_prod,e,zero_mul]

theorem paint_offset_read (W L : ℝ) (b : Bool) (s : Lengths) (a : ℝ) {t : ℝ}
    (ht : t ∈ Icc 0 W) :
    movieView W (readWindow id (-L) W (paintAt true b (s,a))) t=
      paintAt true b (s,a) (t-L) := by
  simp [movieView,bandView,readWindow,ht,sub_eq_add_neg]

/-- A finite run list remembers only duration intervals and a strict
interior endpoint. Actual values at switching instants are never used. -/
def fitsRuns (x : ℕ → ℝ) (n : ℕ) : List Band → Prop
  | [] => True
  | q::qs => x (n+1)-x n∈q.2 ∧ x (n+1)-x n≤q.1 ∧ fitsRuns x (n+1) qs

theorem exact_finite_read {R : ℝ} {g : Film} {x : ℕ → ℝ} {y : ℕ → Bool}
    (hR : 0 ≤ R) (inc : StrictMono x) (alt : ∀ n, y (n + 1) = !(y n))
    (runs : ∀ n t, x n < t → t < x (n + 1) → g t = y n)
    (n : ℕ) (nn : 0 ≤ x n) (nR : x n ≤ R) (qs : List Band) :
    hits R g (x n) (y n) qs ↔ (qs=[] ∨ x (n+qs.length)<R) ∧ fitsRuns x n qs := by
  induction qs generalizing n with
  | nil => simp [hits,fitsRuns]
  | cons q qs ih =>
    have seekEq : seek R (x n) g (!(y n))=min R (x (n+1)) := by
      have e:=seek_step (m:=g) hR nn (inc (Nat.lt_succ_self n)) (inc (Nat.lt_succ_self (n+1)))
        (b:= !(y n)) (fun t a b=>by rw [runs n t a b];cases y n <;> decide)
        (fun t a b=>(runs (n+1) t a b).trans (alt n))
      rwa [min_eq_right nR] at e
    have atEnd : x (n+1)≤x (n+(q::qs).length) := inc.monotone (by simp)
    by_cases next : x (n+1)<R
    · rw [hits,seekEq,min_eq_right next.le]
      simp only [next,true_and,←alt n,ih (n+1) (nn.trans (inc (Nat.lt_succ_self n)).le) next.le,
        fitsRuns,List.cons_ne_nil,false_or]
      cases qs with
      | nil => simp [fitsRuns,next]
      | cons r rs =>
        simp only [List.cons_ne_nil,false_or,List.length_cons]
        rw [show n+(rs.length+1+1)=n+1+(rs.length+1) by omega]
        tauto
    · rw [hits,seekEq,min_eq_left (not_lt.mp next)]
      simp only [lt_self_iff_false,false_and,List.cons_ne_nil,false_or]
      exact (iff_false_intro (fun h=>next (atEnd.trans_lt h.1))).symm

theorem fitsRuns_budget {x : ℕ → ℝ} (n : ℕ) (l : List Band)
    (h : fitsRuns x n l) :
    x (n+l.length)-x n≤budget l := by
  induction l generalizing n with
  | nil => simp [budget]
  | cons q l ih =>
    obtain ⟨_,hq,ht⟩:=h
    have e:=ih (n+1) ht
    simp only [budget,List.map_cons,List.sum_cons,List.length_cons] at e ⊢
    rw [show n+(l.length+1)=n+1+l.length by omega]
    linarith

theorem fitsRuns_budget_strict {x : ℕ → ℝ} (n : ℕ) (l : List Band)
    (hn : l ≠ []) (h : fitsRuns x n l) (strict : ∀ q ∈ l, ∀ d ∈ q.2, d < q.1) :
    x (n+l.length)-x n<budget l := by
  cases l with
  | nil => contradiction
  | cons q l =>
    obtain ⟨hm,_,ht⟩:=h
    have hq:=strict q List.mem_cons_self _ hm
    have e:=fitsRuns_budget (n+1) l ht
    simp only [budget,List.map_cons,List.sum_cons,List.length_cons] at e ⊢
    rw [show n+(l.length+1)=n+1+l.length by omega]
    linarith

theorem exact_open_read {R : ℝ} {g : Film} {x : ℕ → ℝ} {y : ℕ → Bool}
    (hR : 0 ≤ R) (inc : StrictMono x) (alt : ∀ n, y (n + 1) = !(y n))
    (runs : ∀ n t, x n < t → t < x (n + 1) → g t = y n)
    (n : ℕ) (nn : 0 ≤ x n) (u v z : ℝ) (k : ℕ)
    (hL : 0 ≤ reach k v z) (room : x n + reach k v z ≤ R) :
    hits R g (x n) (y n) (exteriorWord u v z false k) ↔
      fitsRuns x n (exteriorWord u v z false k) := by
  let l:=exteriorWord u v z false k
  have nR : x n≤R := by linarith
  rw [exact_finite_read hR inc alt runs n nn nR]
  refine ⟨And.right,fun h=>⟨?_,h⟩⟩
  by_cases e : l=[]
  · exact Or.inl e
  · right
    have hh:=fitsRuns_budget_strict n l e h (exterior_open_upper u v z k)
    have H := exterior_budget u v z false k
    change budget l=reach k v z at H
    linarith

theorem exterior_fits_indexed (x : ℕ → ℝ) (n : ℕ) (u v z : ℝ) (k : ℕ) :
    fitsRuns x n (exteriorWord u v z false k) ↔
     (∀ j≤k, x (n+2*j+1)-x (n+2*j)∈Ioo u v) ∧
     (∀ j<k, x (n+2*j+2)-x (n+2*j+1)∈Ioo 0 z) := by
  induction k generalizing n with
  | zero =>
    simp only [exteriorWord,Bool.false_eq_true,ite_false,fitsRuns, Nat.le_zero_eq,
      forall_eq, Nat.not_lt_zero, IsEmpty.forall_iff, and_true, mul_zero, add_zero]
    constructor
    · exact fun h=>⟨h.1,fun _=>trivial⟩
    · intro h
      exact ⟨h.1,h.1.2.le⟩
  | succ k ih =>
    simp only [exteriorWord,Bool.false_eq_true,ite_false,fitsRuns]
    have E : n+1+1=n+2 := by omega
    rw [E,ih]
    constructor
    · rintro ⟨f,_,g,_,fa,fb⟩
      constructor
      · intro j hj
        cases j with
        | zero => simpa using f
        | succ j =>
          have h := fa j (by omega)
          rwa [show n+2+2*j=n+2*(j+1) by omega] at h
      · intro j hj
        cases j with
        | zero => simpa using g
        | succ j =>
          have h := fb j (by omega)
          rwa [show n+2+2*j=n+2*(j+1) by omega] at h
    · rintro ⟨fa,fb⟩
      have a := fa 0 (by omega)
      have b := fb 0 (by omega)
      simp only [mul_zero,add_zero] at a b
      refine ⟨a,a.2.le,b,b.2.le,?_,?_⟩
      · intro j hj
        have h := fa (j+1) (by omega)
        rwa [show n+2*(j+1)=n+2+2*j by omega] at h
      · intro j hj
        have h := fb (j+1) (by omega)
        rwa [show n+2*(j+1)=n+2+2*j by omega] at h

/-- Location of edge `i` in the movie after translating the origin by `L-a`. -/
def edgeTime (s : Lengths) (a L : ℝ) (i : ℤ) := L+edge s i-a
/-- Backward edge coordinate measured from the right end of the window. -/
def eBack (s : Lengths) (a L W : ℝ) (n : ℕ) := W-edgeTime s a L (1-(n:ℤ))
/-- Forward coordinate of the edge whose index is `n+2`. -/
def eForth (s : Lengths) (a L : ℝ) (n : ℕ) := edgeTime s a L ((n:ℤ)+2)

theorem edgeTime_next (s : Lengths) (a L : ℝ) (i : ℤ) :
    edgeTime s a L (i+1)=edgeTime s a L i+(s i:ℝ) := by
  unfold edgeTime
  rw [edge_next]
  ring

theorem eBack_gap (s : Lengths) (a L W : ℝ) (n : ℕ) :
    eBack s a L W (n+1)-eBack s a L W n=(s (-(n:ℤ)):ℝ) := by
  have h := edgeTime_next s a L (-(n:ℤ))
  unfold eBack
  rw [Nat.cast_add_one,show 1-((n:ℤ)+1)= -(n:ℤ) by omega,show 1-(n:ℤ)= -(n:ℤ)+1 by omega,h]
  ring

theorem eForth_gap (s : Lengths) (a L : ℝ) (n : ℕ) :
    eForth s a L (n+1)-eForth s a L n=(s ((n:ℤ)+2):ℝ) := by
  unfold eForth
  rw [Nat.cast_add_one,show (n:ℤ)+1+2=(n:ℤ)+2+1 by omega,edgeTime_next]
  ring

theorem paint_run {s : Lengths} (hg : good s) (a L : ℝ) {i : ℤ} {t : ℝ}
    (lo : edgeTime s a L i < t) (hi : t < edgeTime s a L (i + 1)) :
    paintAt true false (s,a) (t-L)=on false i := by
  apply paint_owns hg <;> unfold edgeTime at lo hi <;> linarith

theorem parity_invariant (n : ℤ) : on false (n+2)=on false n := by
  rw [show n+2=n+1+1 by omega,on_next,on_next]
  cases on false n <;> rfl

theorem runs_eBack {s : Lengths} (hg : good s) (a L W : ℝ) :
    StrictMono (eBack s a L W) ∧
      ∀ n t,eBack s a L W n<t → t<eBack s a L W (n+1) →
        paintAt true false (s,a) ((W-t)-L)=on false (n:ℤ) := by
  constructor
  · apply strictMono_nat_of_lt_succ
    intro n
    have h := eBack_gap s a L W n
    have p : 0<(s (-(n:ℤ)):ℝ) := by exact_mod_cast hg.1 (-(n:ℤ))
    linarith
  · intro n t lo hi
    rw [←on_neg false (n:ℤ)]
    apply paint_run hg a L
    · unfold eBack at hi
      rw [Nat.cast_add_one,show 1-((n:ℤ)+1)= -(n:ℤ) by omega] at hi
      linarith
    · unfold eBack at lo
      rw [show 1-(n:ℤ)= -(n:ℤ)+1 by omega] at lo
      linarith

theorem runs_eForth {s : Lengths} (hg : good s) (a L : ℝ) :
    StrictMono (eForth s a L) ∧
      ∀ n t,eForth s a L n<t → t<eForth s a L (n+1) →
        paintAt true false (s,a) (t-L)=on false (n:ℤ) := by
  constructor
  · apply strictMono_nat_of_lt_succ
    intro n
    have h := eForth_gap s a L n
    have p : 0<(s ((n:ℤ)+2):ℝ) := by exact_mod_cast hg.1 ((n:ℤ)+2)
    linarith
  · intro n t lo hi
    rw [←parity_invariant (n:ℤ)]
    unfold eForth at lo hi
    rw [Nat.cast_add_one,show (n:ℤ)+1+2=(n:ℤ)+2+1 by omega] at hi
    exact paint_run hg a L lo hi

theorem phase_false_seek {s : Lengths} {a L W : ℝ} (hg : good s) (ha : (s, a) ∈ inside)
    (L0 : 0 ≤ L) (LW : L ≤ W) :
    guessedCenter W L (readWindow id (-L) W (paintAt true false (s,a)))=
      min W (edgeTime s a L 1) := by
  let g : Film:= fun t => paintAt true false (s,a) (t-L)
  have e0 : edgeTime s a L 0=L-a := by simp [edgeTime,edge_zero]
  have e1 : edgeTime s a L 1=L+(s 0:ℝ)-a := by
    rw [show (1:ℤ)=0+1 by omega,edgeTime_next,e0]
    ring
  have a0 : 0<a := ha.1
  have a1 : a<(s 0:ℝ) := ha.2
  have e1L : L<edgeTime s a L 1 := by rw [e1];linarith
  have e2 : edgeTime s a L 1<edgeTime s a L 2 := by
    have e := edgeTime_next s a L 1
    norm_num at e
    have p : 0<(s 1:ℝ) := by exact_mod_cast hg.1 1
    linarith
  unfold guessedCenter
  rw [seek_region (n:=g) true (fun _ lo hi=>paint_offset_read W L false s a ⟨L0.trans lo.le,hi.le⟩)]
  have U := seek_step (m:=g) (b:=true) (L0.trans LW) L0 e1L e2
    (fun t l h => by
      change paintAt true false (s,a) (t-L)≠true
      have p := paint_run hg a L (i:=0) (t:=t) (by rw [e0];linarith) h
      rw [p];decide)
    (fun t l h => by
      change paintAt true false (s,a) (t-L)=true
      exact (paint_run hg a L (i:=1) l h).trans (by decide))
  rwa [min_eq_right LW] at U


theorem no_atom_times {q : ℝ≥0} {l r : ℝ} (ne : (q : ℝ) ≠ r) :
    (q:ℝ)∈Ioo l r ↔ q∈times l r := by
  exact ⟨fun h=>⟨h.1,h.2.le⟩,fun h=>⟨h.1,lt_of_le_of_ne h.2 ne⟩⟩

theorem fits_ideal_flanks {s : Lengths} (a L W u v z : ℝ) (k : ℕ) (J : Set ℝ≥0)
    (atomV : ∀ i : ℤ,(s i:ℝ)≠v) (atomZ : ∀ i : ℤ,(s i:ℝ)≠z) :
    fitsRuns (eBack s a L W) 0 (exteriorWord u v z false k) ∧
      s 1∈J ∧ fitsRuns (eForth s a L) 0 (exteriorWord u v z false k) ↔
    s∈specified k u v z J := by
  simp only [exterior_fits_indexed,zero_add,eBack_gap,eForth_gap,Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_add,Nat.cast_one]
  constructor
  · rintro ⟨⟨leftA,leftB⟩,cen,⟨rightA,rightB⟩⟩
    intro i hi
    change i∈selected (flankA k) (insert 0 (flankB k)) at hi
    have get : i∈(flankA k).map (indexEmb false) ∨
        i∈(insert 0 (flankB k)).map (indexEmb true) := Finset.mem_union.mp hi
    rcases get with la|rb
    · obtain ⟨j',hj',eqI⟩ := Finset.mem_map.mp la
      subst i
      unfold flankA at hj'
      obtain ⟨lo,up⟩:=Finset.mem_Icc.mp hj'
      let i : ℤ := j'
      change s (atIx (false,i))∈gateCells u v z J (false,i)
      simp only [atIx,gateCells,Bool.false_eq_true,ite_false,add_zero]
      apply (no_atom_times (atomV _)).mp
      by_cases nonpos : i≤0
      · let j := (-i).toNat
        have ji : (j:ℤ)= -i := Int.toNat_of_nonneg (by omega)
        have hj : j≤k := by omega
        have h := leftA j hj
        rwa [show -((2:ℤ)*(j:ℤ))=2*i by omega] at h
      · let j := (i-1).toNat
        have ji : (j:ℤ)= i-1 := Int.toNat_of_nonneg (by omega)
        have hj : j≤k := by omega
        have h := rightA j hj
        rwa [show 2*(j:ℤ)+2=2*i by omega] at h
    · obtain ⟨jt,jtMem,eqI⟩ := Finset.mem_map.mp rb
      subst i
      rcases Finset.mem_insert.mp jtMem with je|hn
      · rw [je]
        exact cen
      · let i : ℤ := jt
        obtain ⟨ne,interval⟩ := Finset.mem_erase.mp hn
        obtain ⟨lo,up⟩ := Finset.mem_Icc.mp interval
        change s (atIx (true,i))∈gateCells u v z J (true,i)
        simp only [atIx,gateCells,show i≠0 from ne,ite_true,ite_false]
        apply (no_atom_times (atomZ _)).mp
        by_cases ng : i<0
        · let j := (-i-1).toNat
          have ji : (j:ℤ)= -i-1 := Int.toNat_of_nonneg (by omega)
          have hj : j<k := by omega
          have h := leftB j hj
          rwa [show -(2*(j:ℤ)+1)=2*i+1 by omega] at h
        · let j := (i-1).toNat
          have ji : (j:ℤ)= i-1 := Int.toNat_of_nonneg (by omega)
          have hj : j<k := by omega
          have h := rightB j hj
          rwa [show 2*(j:ℤ)+1+2=2*i+1 by omega] at h
  · intro h
    refine ⟨⟨?_,?_⟩,tested_center h,⟨?_,?_⟩⟩
    · intro j hj
      have e := tested_A h (-(j:ℤ)) (by omega) (by omega)
      rw [show 2 * -(j:ℤ)= -(2*(j:ℤ)) by ring] at e
      exact (no_atom_times (atomV _)).mpr e
    · intro j hj
      have e := tested_B h (-(j:ℤ)-1) (by omega) (by omega) (by omega)
      rw [show 2*(-(j:ℤ)-1)+1= -(2*(j:ℤ)+1) by ring] at e
      exact (no_atom_times (atomZ _)).mpr e
    · intro j hj
      have e := tested_A h ((j:ℤ)+1) (by omega) (by omega)
      rw [show 2*((j:ℤ)+1)=2*(j:ℤ)+2 by ring] at e
      exact (no_atom_times (atomV _)).mpr e
    · intro j hj
      have e := tested_B h ((j:ℤ)+1) (by omega) (by omega) (by omega)
      rw [show 2*((j:ℤ)+1)+1=2*(j:ℤ)+1+2 by ring] at e
      exact (no_atom_times (atomZ _)).mpr e

theorem phase_false_exit_seek {s : Lengths} {a L W H : ℝ} (hg : good s)
    (A0 : 0 ≤ edgeTime s a L 1) (H0 : 0 ≤ H) (AHW : edgeTime s a L 1 + H ≤ W) :
    seek (edgeTime s a L 1 + H) (edgeTime s a L 1)
        (movieView W (readWindow id (-L) W (paintAt true false (s, a)))) false =
      min (edgeTime s a L 1 + H) (edgeTime s a L 2) := by
  let g : Film := fun t => paintAt true false (s, a) (t - L)
  rw [seek_region (n := g) false
      (fun _ lo hi => paint_offset_read W L false s a ⟨A0.trans lo.le, hi.le.trans AHW⟩)]
  have step (i : ℤ) : edgeTime s a L i < edgeTime s a L (i + 1) := by
    rw [edgeTime_next]
    have p : 0 < (s i : ℝ) := by exact_mod_cast hg.1 i
    linarith
  have U :=
    seek_step (m := g) (b := false) (add_nonneg A0 H0) A0 (step 1) (step 2)
      (fun t l h => by
        change paintAt true false (s, a) (t - L) ≠ false
        have p := paint_run hg a L (i := 1) (t := t) l h
        rw [p]; decide)
      (fun t l h => (paint_run hg a L (i := 2) l h).trans (by decide))
  rwa [min_eq_right (by linarith : edgeTime s a L 1 ≤ edgeTime s a L 1 + H)] at U

theorem exact_phase_false_read {s : Lengths} {a u v z L W H l r : ℝ} (k : ℕ)
    (hL : L = reach k v z) (L0 : 0 ≤ L) (u0 : 0 ≤ u) (H0 : 0 ≤ H)
    (guard : L + u < W) (center : L + u + H ≤ W) (flank : L + u + r + L ≤ W) (rH : r < H)
    (hg : good s) (ha : (s, a) ∈ inside)
    (atomV : ∀ i : ℤ,(s i:ℝ)≠v) (atomZ : ∀ i : ℤ,(s i:ℝ)≠z) :
    readWindow id (-L) W (paintAt true false (s,a))∈OrdinaryBin W L k u v z L H l r false ↔
      (s,a)∈rooted u (specified k u v z (times l r)) := by
  let m := readWindow id (-L) W (paintAt true false (s,a))
  let g := movieView W m
  let A := edgeTime s a L 1
  let D := edgeTime s a L 2
  have LW : L≤W := by linarith
  have a1 : a<(s 0:ℝ) := ha.2
  have Aeq : A=L+(s 0:ℝ)-a := by unfold A edgeTime;norm_num [edge,Finset.sum_range_succ]
  have A0 : L<A := by rw [Aeq];linarith
  have Deq : D=A+(s 1:ℝ) := by exact edgeTime_next s a L 1
  have pos : 0<(s 1:ℝ) := by exact_mod_cast hg.1 1
  have start : g L=false := by
    change movieView W m L=false
    rw [paint_offset_read W L false s a ⟨L0,LW⟩,sub_self,origin_color false hg ha]
  have tag : guessedCenter W L m=min W A := phase_false_seek hg ha L0 LW
  have alc : guessedCenter W L m∈Ioc L (L+u) ∧ guessedCenter W L m<W ↔ A≤L+u := by
    rw [tag]
    constructor
    · rintro ⟨t,lt⟩
      have a : A<W := by
        by_contra! bad
        rw [min_eq_left bad] at lt
        exact (lt_irrefl _ lt)
      simpa [min_eq_right a.le] using t.2
    · intro e
      have a : A<W := by linarith
      rw [min_eq_right a.le]
      exact ⟨⟨A0,e⟩,a⟩
  change (g L=false ∧ guessedCenter W L m∈Ioc L (L+u) ∧ guessedCenter W L m<W ∧
    AbsoluteBin W (guessedCenter W L m) m k u v z L H l r false) ↔ _
  simp only [start,eq_self,true_and,←and_assoc]
  constructor
  · rintro ⟨aa,bins⟩
    have e := alc.mp aa
    have aW : A<W := by linarith
    rw [tag,min_eq_right aW.le] at bins
    have cmp : A+H≤W := by linarith
    have se := phase_false_exit_seek hg (L0.trans A0.le) H0 cmp
    change seek (A+H) A g false=min (A+H) D at se
    change (hits (W-A+L) (C195.MovieBin.mirror W g) (W-A) false (exteriorWord u v z false k) ∧
      seek (A+H) A g false<A+H ∧ seek (A+H) A g false-A∈Ioc l r ∧
      hits (seek (A+H) A g false+L) g (seek
        (A+H) A g false) false (exteriorWord u v z false k)) at bins
    rw [se] at bins
    have DA : D<A+H := by
      by_contra! b
      have q := bins.2.1
      rw [min_eq_left b] at q
      exact (lt_irrefl _ q)
    rw [min_eq_right DA.le] at bins
    have mid : (s 1:ℝ)∈Ioc l r := by
      have b := bins.2.2.1
      rwa [Deq,add_sub_cancel_left] at b
    have right : D+L≤W := by
      have x := mid.2
      linarith
    have nonnegative : 0≤D := by linarith
    have bw := runs_eBack hg a L W
    have fw := runs_eForth hg a L
    let y : ℕ→Bool:=fun n=>on false (n:ℤ)
    have alt (n : ℕ) : y (n+1)= !(y n) := by simp only [y,Nat.cast_add_one,on_next]
    have lb : eBack s a L W 0=W-A := by simp [eBack,A]
    have rf : eForth s a L 0=D := by simp [eForth,D]
    have readL : hits (W-A+L) (C195.MovieBin.mirror W g) (W-A) false (exteriorWord u v z false k) ↔
        fitsRuns (eBack s a L W) 0 (exteriorWord u v z false k) := by
      rw [hits_local _ _ (by linarith) (m:=C195.MovieBin.mirror W g)
          (n:=fun t=>paintAt true false (s,a) (W-t-L))
        (fun t lo hi=>paint_offset_read W L false s a ⟨by linarith,by linarith⟩)]
      simpa only [lb,show y 0=false by decide] using
        (exact_open_read (R:=W-A+L) (x:=eBack s a L W) (y:=y) (by linarith) bw.1 alt bw.2
          0 (by rw [lb];linarith) u v z k (by rw [←hL];exact L0) (by linarith))
    have readR : hits (D+L) g D false (exteriorWord u v z false k) ↔
        fitsRuns (eForth s a L) 0 (exteriorWord u v z false k) := by
      rw [hits_local _ _ (by linarith) (n:=fun t=>paintAt true false (s,a) (t-L))
        (fun t lo hi=>paint_offset_read W L false s a ⟨nonnegative.trans lo.le,hi.le.trans right⟩)]
      simpa only [rf,show y 0=false by decide] using
        (exact_open_read (R:=D+L) (x:=eForth s a L) (y:=y) (by linarith) fw.1 alt fw.2
          0 (by rw [rf];linarith) u v z k (by rw [←hL];exact L0) (by linarith))
    refine ⟨(fits_ideal_flanks a L W u v z k (times l r) atomV atomZ).mp
      ⟨readL.mp bins.1,mid,readR.mp bins.2.2.2⟩,?_⟩
    change (s 0:ℝ)-a≤u
    linarith
  · intro ht
    have search : (s 0:ℝ)-a≤u := ht.2
    have e : A≤L+u := by rw [Aeq];linarith
    have aW : A<W := by linarith
    refine ⟨alc.mpr e,?_⟩
    rw [tag,min_eq_right aW.le]
    obtain ⟨left,mid,right'⟩ := (fits_ideal_flanks a L W u v z k (times l r) atomV atomZ).mpr ht.1
    have cmp : A+H≤W := by linarith
    have ms : (s 1:ℝ)≤r := mid.2
    have out : D<A+H := by linarith
    have right : D+L≤W := by linarith
    have nonnegative : 0≤D := by linarith
    have ss := phase_false_exit_seek hg (L0.trans A0.le) H0 cmp
    change seek (A+H) A g false=min (A+H) D at ss
    unfold AbsoluteBin
    change (hits (W-A+L) (C195.MovieBin.mirror W g) (W-A) false (exteriorWord u v z false k) ∧
      seek (A+H) A g false<A+H ∧ seek (A+H) A g false-A∈Ioc l r ∧
      hits (seek (A+H) A g false+L) g (seek (A+H) A g false) false (exteriorWord u v z false k))
    rw [ss,min_eq_right out.le]
    have bw := runs_eBack hg a L W
    have fw := runs_eForth hg a L
    let y : ℕ→Bool:=fun n=>on false (n:ℤ)
    have alt (n : ℕ) : y (n+1)= !(y n) := by simp only [y,Nat.cast_add_one,on_next]
    have lb : eBack s a L W 0=W-A := by simp [eBack,A]
    have rf : eForth s a L 0=D := by simp [eForth,D]
    refine ⟨?_,out,?_,?_⟩
    · rw [hits_local _ _ (by linarith) (m:=C195.MovieBin.mirror W g)
        (n:=fun t=>paintAt true false (s,a) (W-t-L))
        (fun t lo hi=>paint_offset_read W L false s a ⟨by linarith,by linarith⟩)]
      have E := (exact_open_read (R:=W-A+L) (x:=eBack s a L W) (y:=y) (by linarith) bw.1 alt bw.2
          0 (by rw [lb];linarith) u v z k (by rw [←hL];exact L0) (by linarith)).mpr left
      simpa only [lb,show y 0=false by decide] using E
    · rwa [Deq,add_sub_cancel_left]
    · rw [hits_local _ _ (by linarith) (n:=fun t=>paintAt true false (s,a) (t-L))
        (fun t lo hi=>paint_offset_read W L false s a ⟨nonnegative.trans lo.le,hi.le.trans right⟩)]
      have E := (exact_open_read (R:=D+L) (x:=eForth s a L) (y:=y) (by linarith) fw.1 alt fw.2
          0 (by rw [rf];linarith) u v z k (by rw [←hL];exact L0) (by linarith)).mpr right'
      simpa only [rf,show y 0=false by decide] using E

/-- The exact open external bands as printed and the actual finite target
movie. The half-open native integrals enter only after the checked atom-null
conversion, not as an equality of sets on arbitrary paths. -/
theorem ideal_open_movie_mass (k c hc u v z L W H l r) (hL : L = reach k v z) (hL0 : 0 ≤ L)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z) (hcut : v ≤ threshold (2 ^ (k + 1)) 1)
    (hshort : z ≤ lo c) (hH : 0 ≤ H) (guard : L + u < W) (center : L + u + H ≤ W)
    (flank : L + u + r + L ≤ W) (rH : r < H) :
    ((idealFilm k c hc).map (readWindow id 0 W)) (OrdinaryBin W L k u v z L H l r false) =
      (2 : ℝ≥0∞)⁻¹ *
        (ENNReal.ofReal u * (theta k u v z * dwell k c hc true (0 : ZMod 2) (times l r))) := by
  let B := OrdinaryBin W L k u v z L H l r false
  have mB : MeasurableSet B := ordinaryBin_meas _ _ _ _ _ _ _ _ _ _ false hv hz
  have mE := mB.preimage (readWindow_meas id (-L) W)
  have width : L ≤ W := by linarith
  have phaseOne : phaseFilm k c hc true (readWindow id (-L) W ⁻¹' B) = 0 := by
    rw [phaseFilm, Measure.map_apply (paint_meas ..) mE, measure_eq_zero_iff_ae_notMem]
    filter_upwards [physical_good k c hc true,
      ae_restrict_mem (μ := (atCross k c hc true).prod volume) inside_meas] with p gp hp
    intro h
    rcases p with ⟨v', a⟩
    have no := h.1
    change movieView W (readWindow id (-L) W (paintAt true true (v', a))) L = false at no
    rw [paint_offset_read W L true v' a ⟨hL0, width⟩, sub_self, origin_color true gp hp] at no
    contradiction
  have phaseZero :
    phaseFilm k c hc false (readWindow id (-L) W ⁻¹' B) =
      ordinary k c hc false (rooted u (specified k u v z (times l r))) := by
    rw [phaseFilm, Measure.map_apply (paint_meas ..) mE]
    apply measure_congr
    filter_upwards [physical_good k c hc false,
      ae_restrict_mem (μ := (atCross k c hc false).prod volume) inside_meas,
      no_edge_atoms k c hc false v, no_edge_atoms k c hc false z] with p gp hp av az
    rcases p with ⟨s, a⟩
    exact exact_phase_false_read k hL hL0 hu hH guard center flank rH gp hp av az
  rw [translated_ideal k c hc 0 W, ← translated_ideal k c hc (-L) W,
    Measure.map_apply (readWindow_meas ..) mB, idealFilm, add_apply, smul_apply, smul_apply,
    phaseOne, phaseZero,
    ordinary_flanks k c hc u v z hu hcut hshort (times l r) (times_meas ..)]
  simp [smul_eq_mul]

theorem ideal_open_short_window_contrasts
    (k c hc u v z s) (hu : 0 < u) (hv : u < v) (hcut : v ≤ threshold (2 ^ (k + 1)) 1)
    (hz : 0 < z) (hshort : z ≤ lo c) (hs : 0 < s) (small : s ≤ Real.log 2 / 2) :
    let b:=hi c
    let w:=Real.log 2
    let L:=reach k v z
    let W':=2*L+u+b+w-w/2
    let H:=b+w/2+L
    let I:=(idealFilm k c hc).map (readWindow id 0 W')
    I (OrdinaryBin W' L k u v z L H (b-s) b false)=0 ∧
    gain k u v z c*ENNReal.ofReal s≤I (OrdinaryBin W' L k u v z L H b (b+s) false) := by
  intro b w L W' H I
  have hv0 : 0<v := hu.trans hv
  have L0 : 0<L := by dsimp [L,reach];positivity
  have wc : 0<w := Real.log_pos (by norm_num)
  have c0 : 0≤c := (Real.log_nonneg (by norm_num : (1:ℝ)≤3/2)).trans hc
  have b0 : 0<b := by dsimp [b,hi];linarith
  have sw : s≤w/2 := small
  have hp (l r : ℝ) (hr : r≤b+s) :
      I (OrdinaryBin W' L k u v z L H l r false)=
        (2:ℝ≥0∞)⁻¹*(ENNReal.ofReal u*(theta k u v z*dwell k c hc true (0:ZMod 2) (times l r))) := by
    exact ideal_open_movie_mass k c hc u v z L W' H l r rfl L0.le hu.le (hu.trans
      hv).le hz.le hcut hshort
      (by dsimp [H];linarith) (by dsimp [W'];linarith) (by dsimp [W',H];linarith)
      (by dsimp [W'];linarith) (by dsimp [H];linarith)
  have loEq := hp (b-s) b (by linarith)
  have hiEq := hp b (b+s) le_rfl
  rw [loEq,hiEq,depleted_dwell k c hc (times_meas ..) (fun t ht =>
    ⟨by dsimp [b,hi] at ht ⊢;linarith [ht.1],ht.2⟩),
    neutral_dwell k c hc (0:ZMod 2) (times_meas ..) (fun _ ht => Or.inr ht.1)]
  simp only [mul_zero,true_and]
  unfold gain
  rw [mul_assoc,mul_assoc,mul_assoc]
  gcongr
  have f := exp_times_floor (r:=b+s) b0.le
  rw [add_sub_cancel_left] at f
  apply le_trans _ f
  gcongr
  change _≤_ at sw
  linarith

/-- Restrict a movie on the larger window to the initial closed subwindow. -/
def cropMovie {a b : ℝ} (ab : a ≤ b) (m : Icc 0 b → Bool) (t : Icc 0 a) : Bool :=
  m ⟨t.val,t.property.1,t.property.2.trans ab⟩

theorem cropMovie_meas {a b : ℝ} (ab : a ≤ b) : Measurable (cropMovie ab) :=
  Measurable.of_eval (fun _=>measurable_pi_apply _)

theorem eventTV_crop {a b : ℝ} (ab : a ≤ b) (P Q : Measure (Icc 0 b → Bool)) (e : ℝ≥0∞)
    (h : eventTV P Q ≤ e) : eventTV (P.map (cropMovie ab)) (Q.map (cropMovie ab))≤e := by
  apply (eventTV_le _ _ _).mpr
  intro E mE
  rw [Measure.map_apply (cropMovie_meas ab) mE,Measure.map_apply (cropMovie_meas ab) mE]
  exact (eventTV_le _ _ _).mp h _ (mE.preimage (cropMovie_meas ab))

theorem short_contrast_from_full_movie_TV {X : Type*} [MeasurableSpace X]
    (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
    (d : X → Bool) (md : Measurable d) (k c hc u v z s ε) (hu : 0 < u) (hv : u < v)
    (hcut : v ≤ threshold (2 ^ (k + 1)) 1) (hz : 0 < z) (hshort : z ≤ lo c) (hs : 0 < s)
    (small : s ≤ Real.log 2 / 2) (he : 0 ≤ ε) (gain' : 4 * ε ≤ (gain k u v z c).toReal * s) :
    let b := hi c
    let w := Real.log 2
    let L := reach k v z
    let W := 2 * L + u + b + w
    let W' := W - w / 2
    let H := b + w / 2 + L
    let Q := P.map (readWindow d 0 W' ∘ Subtype.val)
    eventTV ((idealFilm k c hc).map (readWindow id 0 W))
          (P.map (readWindow d 0 W ∘ Subtype.val)) ≤
        ENNReal.ofReal ε →
      Q.real (OrdinaryBin W' L k u v z L H (b - s) b false) ≤ ε ∧
        3 * ε ≤ Q.real (OrdinaryBin W' L k u v z L H b (b + s) false) := by
  intro b w L W W' H Q tv
  let Q₀ := P.map (readWindow d 0 W ∘ Subtype.val)
  let I₀ := (idealFilm k c hc).map (readWindow id 0 W)
  let I := (idealFilm k c hc).map (readWindow id 0 W')
  have wp : 0 < w := Real.log_pos (by norm_num)
  have ab : W' ≤ W := by dsimp [W']; linarith
  have mread (J : ℝ) :
    Measurable (readWindow d 0 J ∘ (Subtype.val : RegularPath X → (ℝ → X))) :=
    (Measurable.of_eval (fun t => md.comp (measurable_pi_apply (t.val + 0)))).comp
      measurable_subtypeVal
  have q : Q₀.map (cropMovie ab) = Q := by
    dsimp only [Q₀, Q]
    rw [Measure.map_map (cropMovie_meas ab) (mread _)]
    rfl
  have i : I₀.map (cropMovie ab) = I := by
    dsimp only [I₀, I]
    rw [Measure.map_map (cropMovie_meas ab) (readWindow_meas ..)]
    rfl
  have ST := eventTV_crop ab I₀ Q₀ (ENNReal.ofReal ε) tv
  rw [q, i] at ST
  have Ipair := ideal_open_short_window_contrasts k c hc u v z s hu hv hcut hz hshort hs small
  change
    I (OrdinaryBin W' L k u v z L H (b - s) b false) = 0 ∧
      gain k u v z c * ENNReal.ofReal s ≤
        I (OrdinaryBin W' L k u v z L H b (b + s) false) at Ipair
  have e :=
    (eventTV_le _ _ _).mp ST _
      (ordinaryBin_meas W' L k u v z L H (b - s) b false (hu.trans hv).le hz.le)
  have g :=
    (eventTV_le _ _ _).mp ST _
      (ordinaryBin_meas W' L k u v z L H b (b + s) false (hu.trans hv).le hz.le)
  rw [Ipair.1, zero_add] at e
  have T := Ipair.2.trans g.1
  have mf : IsFiniteMeasure Q := by dsimp [Q]; infer_instance
  have er : Q.real (OrdinaryBin W' L k u v z L H (b - s) b false) ≤ ε := by
    unfold Measure.real
    simpa [ENNReal.toReal_ofReal he] using ENNReal.toReal_mono ENNReal.ofReal_ne_top e.2
  have te :=
    ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) T
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hs.le,
    ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal he] at te
  exact ⟨er, by unfold Measure.real; linarith⟩

/-- Printed flank constants, not an arbitrary normalization. -/
theorem exponential_band_exact {l r : ℝ} (hl : 0 ≤ l) (lr : l ≤ r) :
    expLaw (times l r) = ENNReal.ofReal (Real.exp (-l) - Real.exp (-r)) := by
  let f : ℝ → ℝ := fun t => Real.exp (-t)
  let E := Ioc l r
  let h : ℝ → ℝ := E.indicator f
  have mE : MeasurableSet E := measurableSet_Ioc
  have mf : Measurable f := by dsimp [f]; fun_prop
  have mh : Measurable h := mf.indicator mE
  have incl : E ⊆ Ioi (0 : ℝ) := fun _ p => hl.trans_lt p.1
  have iffmem (t : ℝ≥0) : t ∈ times l r ↔ (t : ℝ) ∈ E := Iff.rfl
  have I : Integrable f posVol := by exact integrableOn_exp_neg_Ioi 0
  have Ih : Integrable h posVol := I.indicator mE
  have e : (times l r).indicator (lift f) = lift h := by
    funext t
    unfold lift h
    by_cases p : t ∈ times l r
    · rw [indicator_of_mem p, indicator_of_mem ((iffmem t).mp p)]
    · rw [indicator_of_notMem p, indicator_of_notMem (mt (iffmem t).mpr p),
        ENNReal.ofReal_zero]
  rw [expLaw, withDensity_apply _ (times_meas ..), ← lintegral_indicator (times_meas ..),
    show A62U12.Mark.age = f from rfl, e,
    time_integral h mh Ih (fun t _ => Set.indicator_nonneg (fun _ _ => Real.exp_nonneg _) t),
    show h = E.indicator f from rfl, integral_indicator mE, posVol,
    Measure.restrict_restrict_of_subset incl]
  change ENNReal.ofReal (∫ t in Ioc l r, Real.exp (-t)) = _
  have primitive := intervalIntegral.integral_Ioi_sub_Ioi (integrableOn_exp_neg_Ioi l) lr
  rw [integral_exp_neg_Ioi, integral_exp_neg_Ioi,
    intervalIntegral.integral_of_le lr] at primitive
  rw [← primitive]

theorem paper_gamma_exact (k : ℕ) {u v z c : ℝ}
    (hu : 0 < u) (hv : u < v) (hz : 0 < z) :
    perGuard k u v z c=
      (1/2:ℝ)*(Real.exp (-u)-Real.exp (-v))^(2*(k+1))*
        (1-Real.exp (-z))^(2*k)*Real.exp (-(hi c+Real.log 2)) := by
  have a : (flankA k).card=2*(k+1) := by
    simp only [flankA,Int.card_Icc]
    omega
  have b : (flankB k).card=2*k := by
    have h : (0:ℤ)∈Finset.Icc (-(k:ℤ)) (k:ℤ) := by simp
    simp only [flankB,Finset.card_erase_of_mem h,Int.card_Icc]
    omega
  have non1 : 0≤Real.exp (-u)-Real.exp (-v) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
  have non2 : 0≤1-Real.exp (-z) := by
    rw [sub_nonneg,Real.exp_le_one_iff]
    linarith
  unfold perGuard gain theta
  rw [a,b,exponential_band_exact hu.le hv.le,exponential_band_exact le_rfl hz.le]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofNat,ENNReal.toReal_pow,
    neg_zero,Real.exp_zero,ENNReal.toReal_ofReal hu.le,ENNReal.toReal_ofReal non1,
    ENNReal.toReal_ofReal non2,ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  field_simp

section RawCompetition
open U12B145 C195.ActualJump C195.PalmAllocation C195.PeakTransfer
variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- The printed C195 Appendix A.1 Eq. (70) on the actual finite Boolean
movie, for arbitrary stationary finite competing CTMCs. No competitor
reversibility, marginal condition, or given KL / allocation hypothesis. -/
theorem raw_kinetic_inverse (C : StationaryRates X) (P : Measure (RegularPath X))
    [IsProbabilityMeasure P] (law : rawHiddenLaw C (P.map Subtype.val)) (d : X → Bool)
    (k c hc u v z ε) (hu : 0 < u) (hv : u < v) (hcut : v ≤ threshold (2 ^ (k + 1)) 1)
    (hz : 0 < z) (hshort : z ≤ lo c) (he : 0 < ε)
    (small : 4 * ε / (u * perGuard k u v z c) ≤ Real.log 2 / 2) :
    let b := hi c
    let L := reach k v z
    let W := 2 * L + u + b + Real.log 2
    let γ := perGuard k u v z c
    eventTV ((idealFilm k c hc).map (readWindow id 0 W))
          (P.map (readWindow d 0 W ∘ Subtype.val)) ≤
        ENNReal.ofReal ε →
      b ^ 2 * u * γ ^ 2 * (3 * Real.log 3 - 2) / (8 * ε) ≤ traffic C := by
  intro b L W γ tv
  have g : 0 < γ := perGuard_pos k hu hv hz
  have ug : 0 < u * γ := mul_pos hu g
  have v0 := hu.trans hv
  have L0 : 0 < L := by dsimp [L, reach]; positivity
  have wp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have cp : 0 ≤ c := (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3 / 2)).trans hc
  have bp : 0 < b := by dsimp [b, hi]; linarith
  let s := 4 * ε / (u * γ)
  have sn : 0 < s := div_pos (by positivity) ug
  have eq : (gain k u v z c).toReal = u * γ := by
    dsimp [γ, perGuard]
    field_simp
  have geq : 4 * ε ≤ (gain k u v z c).toReal * s := by
    rw [eq, show (u * γ) * s = 4 * ε by dsimp [s]; field_simp]
  have bounds :=
    short_contrast_from_full_movie_TV P d (measurable_of_countable d) k c hc u v z s ε hu hv
      hcut hz hshort sn small he.le geq tv
  exact
    kinetic_floor_from_ordinary_bin_contrast C P law d k u v z b (Real.log 2) γ ε false hu
      v0.le hz.le L0 bp g he small bounds.1 bounds.2

/-- The two independent lower directions of the printed theorem share the
same finite ideal/movie TV premise and actual microscopic law. This is
not the separate upper construction or the dissipation lower direction. -/
theorem raw_kinetic_and_peak (C : StationaryRates X) (P : Measure (RegularPath X))
    [IsProbabilityMeasure P] (law : rawHiddenLaw C (P.map Subtype.val)) (d : X → Bool)
    (k c hc u v z ε) (hu : 0 < u) (hv : u < v) (hcut : v ≤ threshold (2 ^ (k + 1)) 1)
    (hz : 0 < z) (hshort : z ≤ lo c) (he : 0 < ε)
    (smallJump : 4 * ε / (u * perGuard k u v z c) ≤ Real.log 2 / 2)
    (smallPeak : ε < peakRadius k u v z c) :
    let b := hi c
    let L := reach k v z
    let W := 2 * L + u + b + Real.log 2
    let γ := perGuard k u v z c
    eventTV ((idealFilm k c hc).map (readWindow id 0 W))
          (P.map (readWindow d 0 W ∘ Subtype.val)) ≤
        ENNReal.ofReal ε →
      b ^ 2 * u * γ ^ 2 * (3 * Real.log 3 - 2) / (8 * ε) ≤ traffic C ∧
        ∃ x : Support C,
          (∀ y : Support C, (∑ j, C.rate y j) ≤ (∑ j, C.rate x j)) ∧
            b * (u * γ) ^ 2 * Real.log (45 / 13) / (256 * ε ^ 2) ≤ ∑ j, C.rate x j := by
  intro b L W γ tv
  refine
    ⟨raw_kinetic_inverse C P law d k c hc u v z ε hu hv hcut hz hshort he smallJump tv, ?_⟩
  let P' := P.map Subtype.val
  have mP' : IsProbabilityMeasure P' :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtypeVal.aemeasurable).mpr
      inferInstance
  have full : L + outerR k u v z c = W := by dsimp [W, L, b, outerR]; ring
  apply raw_peak_witness C d P' law k c hc u v z ε hu hv hcut hz hshort he smallPeak
  change
    eventTV ((idealFilm k c hc).map (readWindow id (-L) (L + outerR k u v z c)))
        (P'.map (readWindow d (-L) (L + outerR k u v z c))) ≤
      ENNReal.ofReal ε
  rw [full, translated_ideal, ← translated_ideal k c hc 0 W]
  dsimp only [P']
  rw [Measure.map_map (readWindow_meas ..) measurable_subtypeVal,
    translated_native P (fun t => (raw_stationary C P law t).map_eq) d (-L) W]
  exact tv

end RawCompetition
end C195.IdealMovie
