/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B209.MarkedExpectation
public import Mathlib.Topology.Order.MonotoneConvergence

/-! Deterministic enclosing windows exhaust the original physical
selected counting law. Once the actual complete adjacent block is
inside a box, enlarging the box cannot change its selector or mark. -/

@[expose] public section
namespace U12B209
open Set Filter MeasureTheory U12B206 U12B176
open scoped Topology ENNReal
noncomputable section




open scoped Classical in
theorem physicalSort_strict (f : Film) (a b : ℤ) :
    (physicalSort f a b).Pairwise (·<·) := by
  let s := (trueTicks f a b).sort (fun a b : ℝ=>a≤b)
  have p : s.Pairwise (·≤·) := Finset.pairwise_sort _ _
  have nd : s.Nodup := Finset.sort_nodup _ _
  change s.Pairwise (·<·)
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj ij
  have le := List.pairwise_iff_getElem.mp p i j hi hj ij
  exact le.lt_of_ne (fun e=>ij.ne (List.Nodup.getElem_inj_iff nd |>.mp e))

open scoped Classical in
theorem sorted_window_cut (f : Film) {a' a b b' : ℤ} (A : a' ≤ a) (B : a ≤ b) (C : b ≤ b') :
    physicalSort f a' b'=physicalSort f a' a++(physicalSort f a b++physicalSort f b b') := by
  let L := physicalSort f a' a
  let M := physicalSort f a b
  let R := physicalSort f b b'
  have mem (a b : ℤ) (x : ℝ) :
      x∈physicalSort f a b ↔ x∈Ioc (a:ℝ) (b:ℝ) ∧ ∃ u v,Jump f u v x := by
    exact (Finset.mem_sort _).trans (true_ticks_mem f a b x)
  have Am : (a':ℝ)≤(a:ℝ) := by exact_mod_cast A
  have Bm : (a:ℝ)≤(b:ℝ) := by exact_mod_cast B
  have Cm : (b:ℝ)≤(b':ℝ) := by exact_mod_cast C
  have pair : (L++(M++R)).Pairwise (·<·) := by
    apply List.pairwise_append.mpr
    refine ⟨physicalSort_strict _ _ _,List.pairwise_append.mpr ⟨physicalSort_strict _ _
      _,physicalSort_strict _ _ _,?_⟩,?_⟩
    · intro x hx y hy
      exact ((mem a b x).mp hx).1.2.trans_lt (((mem b b' y).mp hy).1.1)
    · intro x hx y hy
      rcases List.mem_append.mp hy with hm|hr
      · exact ((mem a' a x).mp hx).1.2.trans_lt ((mem a b y).mp hm).1.1
      · exact (((mem a' a x).mp hx).1.2.trans Bm).trans_lt ((mem b b' y).mp hr).1.1
  have fin : (L++(M++R)).toFinset=trueTicks f a' b' := by
    ext x
    rw [List.mem_toFinset,List.mem_append,List.mem_append,true_ticks_mem]
    change (x∈physicalSort f a' a ∨ x∈physicalSort f a b ∨ x∈physicalSort f b b') ↔ _
    simp_rw [mem]
    constructor
    · rintro (⟨h,j⟩|⟨h,j⟩|⟨h,j⟩)
      · exact ⟨⟨h.1,(h.2.trans Bm).trans Cm⟩,j⟩
      · exact ⟨⟨Am.trans_lt h.1,h.2.trans Cm⟩,j⟩
      · exact ⟨⟨(Am.trans Bm).trans_lt h.1,h.2⟩,j⟩
    · rintro ⟨h,j⟩
      rcases le_or_gt x (a:ℝ) with ha|ha
      · exact Or.inl ⟨⟨h.1,ha⟩,j⟩
      · rcases le_or_gt x (b:ℝ) with hb|hb
        · exact Or.inr (Or.inl ⟨⟨ha,hb⟩,j⟩)
        · exact Or.inr (Or.inr ⟨⟨hb,h.2⟩,j⟩)
  have sd := (List.toFinset_sort (r:=fun x y : ℝ=>x≤y)
    (pair.imp (fun h=>h.ne) : (L++(M++R)).Nodup)).mpr (pair.imp (fun h=>h.le))
  rw [fin] at sd
  exact sd

open scoped Classical in
theorem old_ordinal_in_extended (f : Film) {a' a b b' : ℤ} (A : a' ≤ a) (B : a ≤ b)
    (C : b ≤ b') {j : ℕ} (jN : j < physicalN a b f) :
    let p := physicalN a' a f
    p+j<physicalN a' b' f ∧ physicalAt a' b' (p+j) f=physicalAt a b j f ∧
      physicalAfter a' b' (p+j) f=physicalAfter a b j f := by
  let p := physicalN a' a f
  have cut := sorted_window_cut f A B C
  have h : physicalN a' b' f=p+physicalN a b f+physicalN b b' f := by
    simp only [physicalN,cut,List.length_append,p,add_assoc]
  have jW : p+j<physicalN a' b' f := by omega
  have eq : physicalAt a' b' (p+j) f=physicalAt a b j f := by
    unfold physicalAt
    rw [cut,List.getD_append_right _ _ _ _ (by change p≤p+j;omega)]
    rw [show p+j-(physicalSort f a' a).length=j by change p+j-p=j;omega]
    exact List.getD_append _ _ _ _ jN
  have af : physicalAfter a' b' (p+j) f=physicalAfter a b j f := by
    simp only [physicalAfter,jW,jN,ite_true,eq]
  exact ⟨jW,eq,af⟩

open scoped Classical in
theorem selected_window_monotone (f : Film) {a' a b b' : ℤ} (A : a' ≤ a) (B : a ≤ b)
    (C : b ≤ b') (l r : ℕ) (G : Set (Fin (l + r) → ℝ)) :
    nativeMarks a b l r G f≤nativeMarks a' b' l r G f := by
  let p := physicalN a' a f
  let iMap (i : ℕ) := p+i
  let S := physicalCenters a b l r f
  let W := physicalCenters a' b' l r f
  let pay (i : ℕ) : ℝ := if blockDurations (physicalBlock a' b' l r i f)∈G then 1 else 0
  have extchoice (i : ℕ) (hi : i∈S) : iMap i∈W ∧
      physicalBlock a' b' l r (iMap i) f=physicalBlock a b l r i f := by
    obtain ⟨_,li,ir,at',col⟩:=Finset.mem_filter.mp hi
    have n : i<physicalN a b f := by omega
    have map := old_ordinal_in_extended f A B C n
    have last := old_ordinal_in_extended f A B C ir
    have h : iMap i+r<physicalN a' b' f := by unfold iMap; rw [add_assoc];exact last.1
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr map.1,by unfold iMap;omega,h,
      by rw [show physicalAt a' b' (iMap i) f=physicalAt a b i f from map.2.1];exact at',
      by rw [show physicalAfter a' b' (iMap i) f=physicalAfter a b i f from map.2.2];exact col⟩,?_⟩
    funext j
    have q : i-l+j.val<physicalN a b f := by have d:=j.isLt;omega
    have eq : iMap i-l+j.val=p+(i-l+j.val) := by unfold iMap;omega
    unfold physicalBlock
    rw [eq]
    exact (old_ordinal_in_extended f A B C q).2.1
  have inj : Function.Injective iMap := fun _ _ e=>Nat.add_left_cancel e
  calc
    nativeMarks a b l r G f=∑ i∈S,pay (iMap i) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [pay,(extchoice i hi).2]
    _=∑ j∈S.image iMap,pay j := by
      rw [Finset.sum_image (fun _ _ _ _ e=>inj e)]
    _≤nativeMarks a' b' l r G f := by
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj=>by obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hj;exact (extchoice i hi).1)
        (fun i _ _=>by unfold pay;split_ifs <;> norm_num)

open scoped Classical in
/-- Left endpoint of the expanding box about the unit observation interval. -/
def boxLo (m : ℕ) : ℤ := -(m:ℤ)
open scoped Classical in
/-- Right endpoint of the expanding box about the unit observation interval. -/
def boxHi (m : ℕ) : ℤ := (m:ℤ)+1

open scoped Classical in
/-- Supremum of the physical mark counts over the expanding observation boxes. -/
def fullNativeMarks (l r : ℕ) (G : Set (Fin (l + r) → ℝ)) (f : Film) : ℝ :=
  ⨆ m : ℕ,nativeMarks (boxLo m) (boxHi m) l r G f

open scoped Classical in
theorem box_native_monotone (l r : ℕ) (G : Set (Fin (l + r) → ℝ)) (f : Film) :
    Monotone (fun m=>nativeMarks (boxLo m) (boxHi m) l r G f) := by
  intro m n le
  apply selected_window_monotone
  · unfold boxLo;omega
  · unfold boxLo boxHi;omega
  · unfold boxHi;omega

open scoped Classical in
theorem physical_exhaustion (l r : ℕ) (G : Set (Fin (l + r) → ℝ)) (f : Film) :
    Tendsto (fun m=>nativeMarks (boxLo m) (boxHi m) l r G f) atTop (𝓝 (fullNativeMarks l r G f)) :=
  tendsto_atTop_ciSup (box_native_monotone l r G f)
    ⟨trueCount f,by rintro _ ⟨m,rfl⟩;exact (nativeMarks_bounded _ _ _ _ _ _).2⟩

open scoped Classical in
theorem fullNativeMarks_measurable (l r : ℕ) {G : Set (Fin (l + r) → ℝ)} (mG : MeasurableSet G) :
    Measurable (fullNativeMarks l r G) :=
  measurable_of_tendsto_metrizable (fun _m=>nativeMarks_measurable _ _ l r mG)
    (tendsto_pi_nhds.mpr (physical_exhaustion l r G))

open scoped Classical in
theorem physical_expectation_exhaustion (P : Measure Film)
    (finite : Integrable trueCount P) (l r : ℕ) {G : Set (Fin (l + r) → ℝ)} (mG : MeasurableSet G) :
    Tendsto (fun m=>∫ f,nativeMarks (boxLo m) (boxHi m) l r G f ∂P)
      atTop (𝓝 (∫ f,fullNativeMarks l r G f ∂P)) := by
  apply tendsto_integral_of_dominated_convergence trueCount
    (fun _m=>(nativeMarks_measurable _ _ l r mG).aestronglyMeasurable) finite
  · intro m
    exact Eventually.of_forall fun f=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (nativeMarks_bounded ..).1]
      exact (nativeMarks_bounded ..).2
  · exact Eventually.of_forall (physical_exhaustion l r G)

open scoped Classical in
/-- The authentic selected target count-Palm expectation is exhausted
by bounded physical windows and recovered in two successive limits
from grid-anchored marks evaluated under the literal clock kernel.
The separate physical-time centering of the rival proxy is not
assumed here. -/
theorem ordered_target_marked_transfer (P : Measure Film) [IsFiniteMeasure P]
    (st : lineStationary P) (finite : Integrable trueCount P)
    (l r : ℕ) {G : Set (Fin (l + r) → ℝ)} (mG : MeasurableSet G)
    (boundary : ∀ m : ℕ,∀ᵐ f ∂P,∀ i∈physicalCenters (boxLo m) (boxHi m) l r f,
      blockDurations (physicalBlock (boxLo m) (boxHi m) l r i f)∉frontier G) :
    (∀ m : ℕ,Tendsto (fun n=>∫ f,clockMarks n (boxLo m) (boxHi m) l r G f ∂P)
      atTop (𝓝 (∫ f,nativeMarks (boxLo m) (boxHi m) l r G f ∂P))) ∧
    Tendsto (fun m=>∫ f,nativeMarks (boxLo m) (boxHi m) l r G f ∂P)
      atTop (𝓝 (∫ f,fullNativeMarks l r G f ∂P)) :=
  ⟨fun m => bounded_native_marked_expectation P st finite
      (by unfold boxLo boxHi; omega) l r mG (boundary m),
    physical_expectation_exhaustion P finite l r mG⟩

open scoped Classical in
theorem fullNativeMarks_bounds (l r : ℕ) (G : Set (Fin (l + r) → ℝ)) (f : Film) :
    0≤fullNativeMarks l r G f ∧ fullNativeMarks l r G f≤trueCount f := by
  have U := physical_exhaustion l r G f
  exact ⟨ge_of_tendsto U (Eventually.of_forall (fun m=>(nativeMarks_bounded (boxLo m)
    (boxHi m) l r G f).1)),
    le_of_tendsto U (Eventually.of_forall (fun m=>(nativeMarks_bounded (boxLo m)
      (boxHi m) l r G f).2))⟩

open scoped Classical in
theorem box_mark_le_full (l r : ℕ) (G : Set (Fin (l + r) → ℝ)) (f : Film) (m : ℕ) :
    nativeMarks (boxLo m) (boxHi m) l r G f≤fullNativeMarks l r G f := by
  unfold fullNativeMarks
  have bd : BddAbove (Set.range (fun m=>nativeMarks (boxLo m) (boxHi m) l r G f)) :=
    ⟨trueCount f,by rintro _ ⟨m,rfl⟩;exact (nativeMarks_bounded (boxLo m) (boxHi m) l r G f).2⟩
  exact le_ciSup bd m

open scoped Classical in
/-- The original no-boundary-mass hypothesis, stated on the **global
physical selected count** of the duration boundary, implies the
required a.e. pathwise boundary property at every enclosing box. -/
theorem boundary_zero_gives_local (P : Measure Film) (finite :
    Integrable trueCount P)
    (l r : ℕ) (G : Set (Fin (l + r) → ℝ))
    (zero : (∫ f, fullNativeMarks l r (frontier G) f ∂P) = 0) (m : ℕ) :
    ∀ᵐ f ∂P,∀ i∈physicalCenters (boxLo m) (boxHi m) l r f,
      blockDurations (physicalBlock (boxLo m) (boxHi m) l r i f)∉frontier G := by
  let H := frontier G
  have bound (f : Film) := fullNativeMarks_bounds l r H f
  have int : Integrable (fullNativeMarks l r H) P :=
    finite.mono' (fullNativeMarks_measurable l r
      isClosed_frontier.measurableSet).aestronglyMeasurable
      (Eventually.of_forall (fun f => by
        rw [Real.norm_eq_abs, abs_of_nonneg (bound f).1]
        exact (bound f).2))
  have hz := (integral_eq_zero_iff_of_nonneg (fun f=>(bound f).1) int).mp zero
  filter_upwards [hz] with f abs0 i hi qi
  have ee := box_mark_le_full l r H f m
  change fullNativeMarks l r H f=0 at abs0
  rw [abs0] at ee
  unfold nativeMarks at ee
  have one : (1:ℝ)≤∑ j ∈ physicalCenters (boxLo m) (boxHi m) l r f,
      if blockDurations (physicalBlock (boxLo m) (boxHi m) l r j f)∈H then 1 else 0 := by
    have L := Finset.single_le_sum (s:=physicalCenters (boxLo m) (boxHi m) l r f)
      (f:=fun j=>if blockDurations (physicalBlock (boxLo m) (boxHi m) l r j f)∈H then (1:ℝ) else 0)
      (fun j _=>by split_ifs <;> norm_num) hi
    simpa only [H,ite_eq_left qi] using L
  linarith

open scoped Classical in
/-- A literal finite sequence of adjacent genuine jumps, all in an
enclosing box, occupies a contiguous segment of its physical chart.
No pathwise stationary or recurrence condition is needed for this
deterministic capture theorem. -/
theorem actual_complete_segment_captured (f : Film) (a b : ℤ) {k : ℕ} (t : Fin (k + 1) → ℝ)
    (ins : ∀ i, t i ∈ trueTicks f a b) (step : ∀ i : Fin k,t i.castSucc<t i.succ)
    (none : ∀ i : Fin k,∀ s∈Ioo (t i.castSucc) (t i.succ),∀ x e,¬Jump f x e s) :
    ∃ base : ℕ,base+k<physicalN a b f ∧
      ∀ i : Fin (k+1),physicalAt a b (base+i.val) f=t i := by
  let L := physicalSort f a b
  have H (i : Fin (k+1)) : ∃ j,∃ h : j<L.length,L[j]=t i := by
    have h : t i∈L := (Finset.mem_sort _).mpr (ins i)
    exact (List.exists_mem_iff_getElem (p:=fun x=>x=t i)).mp ⟨t i,h,rfl⟩
  choose I bounds readTime using H
  have nd := physicalSort_strict f a b
  have pair {u v : ℕ} (hu : u<L.length) (hv : v<L.length) (uv : u<v) : L[u]<L[v] :=
    List.pairwise_iff_getElem.mp nd u v hu hv uv
  have consecutive (i : Fin k) : I i.succ=I i.castSucc+1 := by
    have lt : I i.castSucc<I i.succ := by
      rcases lt_trichotomy (I i.castSucc) (I i.succ) with h|h|h
      · exact h
      · have get (j : Fin (k+1)) : L.getD (I j) 0=t j :=
          (List.getD_eq_getElem _ _ (bounds j)).trans (readTime j)
        have same : t i.castSucc=t i.succ :=
          (get _).symm.trans ((congrArg (fun v=>L.getD v 0) h).trans (get _))
        exact ((step i).ne same).elim
      · have v := pair (bounds i.succ) (bounds i.castSucc) h
        rw [readTime _,readTime _] at v
        exact (v.not_ge (step i).le).elim
    by_contra bad
    have mid : I i.castSucc+1<I i.succ := by omega
    have low : I i.castSucc<I i.castSucc+1 := by omega
    have M : I i.castSucc+1<L.length := mid.trans (bounds _)
    have lower := pair (bounds i.castSucc) M low
    have upper := pair M (bounds i.succ) mid
    rw [readTime i.castSucc] at lower
    rw [readTime i.succ] at upper
    have mem : L[I i.castSucc+1]∈trueTicks f a b :=
      (Finset.mem_sort _).mp (List.getElem_mem M)
    obtain ⟨_,x,e,jump⟩:=(true_ticks_mem f a b _).mp mem
    exact none i _ ⟨lower,upper⟩ x e jump
  have all (i : Fin (k+1)) : I i=I 0+i.val := by
    induction i using Fin.induction with
    | zero => simp
    | succ j hj =>
      rw [consecutive j,hj]
      rfl
  refine ⟨I 0,?_ ,?_⟩
  · have v := bounds (Fin.last k)
    rw [all] at v
    exact v
  · intro i
    have e : physicalAt a b (I i) f=t i :=
      (List.getD_eq_getElem _ _ (bounds i)).trans (readTime i)
    rwa [all] at e

end
end U12B209
