/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B200.TrueCutRanks

/-! Every supported accepted chronological trace really has both
central cuts, with three nonempty finite factors and no remainder. -/

@[expose] public section
namespace U12B200
open Set MeasureTheory A62U12.Ideal U12B161 U12B169
open scoped ENNReal
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

open scoped Classical in
omit [DecidableEq X] [Fintype X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem first_rank_positive [Finite X] {n : ℕ} (d : X → Bool) (z : Trace X n) (r : ℕ)
    (hr : r ≤ phases d z) (pos : 0 < r) : 0 < firstRank d z r hr := by
  classical
  let := Fintype.ofFinite X
  by_contra! p
  have q := first_rank_exact d z r hr
  rw [Nat.eq_zero_of_le_zero p,padded_zero] at q
  omega

open scoped Classical in
omit [DecidableEq X] [Fintype X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem first_rank_prev [Finite X] {n : ℕ} (d : X → Bool) (z : Trace X n) (r : ℕ)
    (hr : r ≤ phases d z) (pos : 0 < r) :
    paddedRank d z (firstRank d z r hr-1)=r-1 := by
  classical
  let := Fintype.ofFinite X
  let s := firstRank d z r hr
  have S : 0 < s := first_rank_positive d z r hr pos
  have N : s ≤ n := first_rank_le d z r hr
  have i : s-1 < n := by omega
  have h : s-1+1=s := by omega
  have a := padded_next d z (s-1) i
  have c := first_rank_exact d z r hr
  have p : paddedRank d z (s-1) < r := prior_rank_lt d z r hr (by change s-1 < s;omega)
  have v : edgeEval (colorEdge d) z ⟨s-1,i⟩≤1 := by
    unfold edgeEval colorEdge
    split <;> omega
  change paddedRank d z s=r at c
  rw [h,c] at a
  change paddedRank d z (s-1)=r-1
  omega

open scoped Classical in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
omit [Fintype X] in
theorem padded_color {n : ℕ} (d : X → Bool) (z : Trace X n) (h : d (z 0).1 = true)
    (i r : ℕ) (eq : paddedRank d z i = r) [Finite X] :
    d (z (padSlot n i)).1=decide (r%2=0) := by
  classical
  let := Fintype.ofFinite X
  have a := rank_parity d z h (padSlot n i)
  change (paddedRank d z i+(d (z (padSlot n i)).1).toNat)%2=1 at a
  rw [eq] at a
  cases c : d (z (padSlot n i)).1 <;> simp [c] at a ⊢ <;> omega

open scoped Classical in
omit [DecidableEq X] [Fintype X] [MeasurableSingletonClass X] in
theorem parse_three_inverse (a m b : ℕ) (y : Trace X (joined (joined a m) b)) :
    joinThree (parseThree a m b y).1 (parseThree a m b y).2.1 (parseThree a m b y).2.2=y := by
  unfold joinThree parseThree
  rw [←join_equiv_apply,←join_equiv_apply]
  simp only [Prod.mk.eta,MeasurableEquiv.apply_symm_apply]

open scoped Classical in
omit [DecidableEq X] [Fintype X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem cast_padded {n j : ℕ} (h : n = j) (d : X → Bool) (z : Trace X n) (i : ℕ) :
    paddedRank d (h ▸ z) i=paddedRank d z i := by subst j;rfl

open scoped Classical in
omit [DecidableEq X] [Fintype X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem cast_first_color {n j : ℕ} (h : n = j) (d : X → Bool) (z : Trace X n) :
    d ((h ▸ z) (0:Fin (j+1))).1=d (z 0).1 := by subst j;rfl

open scoped Classical in
omit [DecidableEq X] [Fintype X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem cast_last_color {n j : ℕ} (h : n = j) (d : X → Bool) (z : Trace X n) :
    d ((h ▸ z) (Fin.last j)).1=d (z (Fin.last n)).1 := by subst j;rfl

open scoped Classical in
omit [DecidableEq X] [Fintype X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem cast_total_phases {n j : ℕ} (h : n = j) (d : X → Bool) (z : Trace X n) :
    phases d (h ▸ z)=phases d z := by subst j;rfl

omit [DecidableEq X] [Fintype X] in
omit [MeasurableSingletonClass X] in
open scoped Classical in
/-- Every accepted raw trace with the true outer color has its two
unique central crossings at real coordinate indices. The witness
uses the original state/wait list only. -/
theorem original_cut_exists [Finite X] (d : X → Bool) {k n : ℕ} {z : Trace X n} (hk : 0 < k)
    (acc : z ∈ accepted d k) (z0 : d (z 0).1 = true) (zn : d (z (Fin.last n)).1 = true) :
    ∃ a m b : ℕ,∃ eq : n=joined (joined a m) b,
      (eq ▸ z)∈cutEvent d (2*k-1) a m b := by
  classical
  let := Fintype.ofFinite X
  let l := 2*k-1
  have lpos : 0 < l := by dsimp [l];omega
  have odd : l%2=1 := by dsimp [l];omega
  have total : phases d z=2*l := acc
  have ls : l ≤ phases d z := by omega
  have lt : l+1 ≤ phases d z := by omega
  let s := firstRank d z l ls
  let t := firstRank d z (l+1) lt
  have sp : 0 < s := first_rank_positive d z l ls lpos
  have ts : s < t := by
    by_contra! bad
    have u := padded_mono d z bad
    change paddedRank d z t ≤ paddedRank d z s at u
    dsimp only [t,s] at u
    rw [first_rank_exact,first_rank_exact] at u
    omega
  have tn : t ≤ n := first_rank_le d z _ _
  let a := s-1
  let m := t-s-1
  let b := n-t
  let N := joined (joined a m) b
  have aa : a+1=s := by dsimp [a];omega
  have tt : joined a m+1=t := by dsimp [joined,a,m];omega
  have eq : n=N := by dsimp [N,joined,a,m,b];omega
  let y : Trace X N := eq ▸ z
  refine ⟨a,m,b,eq,?_⟩
  let u := (parseThree a m b y).1
  let v := (parseThree a m b y).2.1
  let w := (parseThree a m b y).2.2
  change Layout d l u v w
  have paste : joinThree u v w=y := parse_three_inverse a m b y
  have common (i : ℕ) : paddedRank d y i=paddedRank d z i := cast_padded eq d z i
  have y0 : d (y 0).1=true := (cast_first_color eq d z).trans z0
  have yn : d (y (Fin.last N)).1=true := (cast_last_color eq d z).trans zn
  have uc0 : d (u 0).1=true := by
    rw [←paste,joinThree,join_head,join_head] at y0
    exact y0
  have wc1 : d (w (Fin.last b)).1=true := by
    rw [←paste,joinThree,join_last] at yn
    exact yn
  have Lslot : padSlot N (s-1)=Fin.castAdd (b+1) (Fin.castAdd (m+1) (Fin.last a)) := by
    apply Fin.ext
    have p : s-1 ≤ N := by omega
    simp [padSlot,min_eq_left p,a]
  have Wslot : padSlot N t=Fin.natAdd (joined a m+1) (0:Fin (b+1)) := by
    apply Fin.ext
    have p : t ≤ N := by omega
    simp [padSlot,min_eq_left p,tt]
  have Vslot (j : Fin (m+1)) : padSlot N (s+j.val)=
      Fin.castAdd (b+1) (Fin.natAdd (a+1) j) := by
    apply Fin.ext
    have h := j.isLt
    have p : s+j.val ≤ N := by dsimp [m] at h;omega
    simp [padSlot,min_eq_left p,aa]
  have lr : paddedRank d y (s-1)=l-1 := (common _).trans (first_rank_prev d z l ls lpos)
  have wr : paddedRank d y t=l+1 := (common _).trans (first_rank_exact d z (l+1) lt)
  have group (j : Fin (m+1)) : paddedRank d y (s+j.val)=l := by
    rw [common]
    apply (exact_rank_band d z l lt _).mpr
    change s ≤ s+j.val ∧ s+j.val < t
    have jh := j.isLt
    dsimp [m] at jh
    omega
  have uc1 : d (u (Fin.last a)).1=true := by
    have c := padded_color d y y0 _ _ lr
    rw [Lslot,←paste,joinThree,join_left,join_left] at c
    have h : (l-1)%2=0 := by omega
    exact c.trans (decide_eq_true h)
  have wc0 : d (w 0).1=true := by
    have c := padded_color d y y0 _ _ wr
    rw [Wslot,←paste,joinThree,join_right] at c
    have h : (l+1)%2=0 := by omega
    exact c.trans (decide_eq_true h)
  have mid (j : Fin (m+1)) : d (v j).1=false := by
    have c := padded_color d y y0 _ _ (group j)
    rw [Vslot j,←paste,joinThree,join_left,join_right] at c
    simpa [odd] using c
  have lc : phases d u=l-1 := by
    unfold paddedRank at lr
    rw [Lslot,←paste,joinThree,rank_join_left,rank_join_left,rank_last] at lr
    exact lr
  have rc : phases d w=l-1 := by
    have c : phases d y=2*l := (cast_total_phases eq d z).trans total
    rw [←paste,joinThree,phases_join,offset,phases_join,offset,lc,
      core_mono_phase d v mid,join_last] at c
    simp only [colorEdge,uc1,mid, wc0,Bool.true_eq_false,Bool.false_eq_true,ite_false] at c
    omega
  exact ⟨uc0,uc1,mid,wc0,wc1,lc,rc⟩

open scoped Classical in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem outside_left_geometry_zero (C : Rival X) (d : X → Bool) {n : ℕ}
    (z : Trace X n) (h : d (z 0).1 = false) : geometricForward C d z=0 := by
  simp [geometricForward,geometricEndpoint,entrance,h]

open scoped Classical in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem outside_right_geometry_zero (C : Rival X) (d : X → Bool) {n : ℕ}
    (z : Trace X n) (h : d (z (Fin.last n)).1 = false) : geometricForward C d z=0 := by
  simp [geometricForward,geometricEndpoint,departure,h]

omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
open scoped Classical in
/-- Every nonzero selected test on the original common reference
belongs to one of the exact chronological cut fibers. -/
theorem selected_support_cut_exists (C : Rival X) (d : X → Bool) {k n : ℕ} (hk : 0 < k)
    (G : Set (Fin (2 * k - 1) → ℝ)) (D : Set ℝ) (z : Trace X n)
    (nonzero : rawGeometricTest C d k G D ⟨n, z⟩ ≠ 0) :
    ∃ a m b : ℕ,∃ eq : n=joined (joined a m) b,
      (eq ▸ z)∈cutEvent d (2*k-1) a m b := by
  classical
  have s : (⟨n,z⟩ : AllTraces X)∈chosen d k G := by
    by_contra no
    exact nonzero (by simp [rawGeometricTest,no])
  have acc : z∈accepted d k := s.1
  have fw : geometricForward C d z≠0 := by
    intro zz
    exact nonzero (by simp [rawGeometricTest,geometricDensity,acc,zz])
  have left : d (z 0).1=true := by
    cases e : d (z 0).1
    · exact (fw (outside_left_geometry_zero C d z e)).elim
    · rfl
  have right : d (z (Fin.last n)).1=true := by
    cases e : d (z (Fin.last n)).1
    · exact (fw (outside_right_geometry_zero C d z e)).elim
    · rfl
  exact original_cut_exists d hk acc left right

end
end U12B200
