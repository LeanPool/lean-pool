/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZxClosedFrames

/-! The projection of the two-sided hidden law equals the original stopped
ordinary-time binary movie, on every measurable event of every closed
finite window. Handles repeated frames and an initial observation at zero. -/

@[expose] public section
noncomputable section



namespace A62U12.Path
open MeasureTheory Set A62U12.Flow A62U12.Physical A62U12.Palm A62U12.Mark Matrix NormedSpace
open scoped ENNReal NNReal Matrix.Norms.Operator
variable {S : Type*}
/-- Convert successive delays and colors into absolute observation times and hidden-state masks. -/
def absoluteFrames (c : S → Bool) (a : ℝ) : List (ℝ≥0×Bool)→List (Obs S)
  | [] => []
  | (d,b)::l => (a+d,{y | c y=b})::absoluteFrames c (a+d) l
theorem absolute_sorted (c : S → Bool) (a : ℝ) (l : List (ℝ≥0 × Bool)) :
    weakFrames (absoluteFrames c a l) ∧ ∀ q∈absoluteFrames c a l,a≤q.1 := by
  induction l generalizing a with
  | nil => simp [absoluteFrames,weakFrames]
  | cons q l ih =>
    rcases q with ⟨d,b⟩;obtain ⟨s,lo⟩ := ih (a+d)
    have h : a≤a+d := le_add_of_nonneg_right d.val_nonneg
    exact ⟨List.pairwise_cons.mpr ⟨lo,s⟩,fun q hq
      => by
        rcases List.mem_cons.mp hq with rfl | hh
        · exact h
        · exact h.trans (lo q hh)⟩
theorem absolute_event (c : S → Bool) (a : ℝ) (l : List (ℝ≥0 × Bool)) (f : ℝ → S) :
    f∈traceEvent (absoluteFrames c a l) ↔ accepts a l (c ∘ f) := by
  induction l generalizing a with
  | nil => simp [traceEvent,absoluteFrames,accepts]
  | cons q l ih =>
    rcases q with ⟨d,b⟩
    change (∀ p∈_::absoluteFrames c (a+d) l,f p.1∈p.2) ↔ _
    simp only [List.forall_mem_cons,accepts,Function.comp_apply]
    exact and_congr_right (fun _ => ih _)
variable {W M L : Type*} [Fintype W] [DecidableEq W] [Fintype M] [DecidableEq M] [Fintype L]
  [DecidableEq L] {X : M → L → Type*} [∀ m l, Fintype (X m l)] [∀ m l, DecidableEq (X m l)]
  (A : Machine W M L X)
theorem physical_instant (nm : (∑ x, rho A x) = 1) (t : ℝ) (x y : Site A) :
    (physicalSkeleton A nm).step (some (t,x)) t y=if x=y then 1 else 0 := by
  classical
  by_cases e : x=y <;> simp [physicalSkeleton,physicalStep,forward,e]
/-- Conditional probability of passing the mesh via its colored transition-matrix product. -/
def scoreMesh (c : Site A → Bool) (ls : List (ℝ≥0 × Bool)) := testM
    (markedProduct (fun t => forward A t) c ls) (fun _ => 1)
theorem score_next (c : Site A → Bool) (d : ℝ≥0) (b : Bool) (l : List (ℝ≥0 × Bool)) (x : Site A) :
    scoreMesh A c ((d,b)::l) x=∑ y,forward A d x y*(if c y=b then scoreMesh A c l y else 0) := by
  classical
  simp only [scoreMesh,markedProduct,test_mul]
  unfold testM;apply Finset.sum_congr rfl;intro y _
  simp [Matrix.diagonal_apply]
theorem score_positive (nm : (∑ x, rho A x) = 1) (c : Site A → Bool) (l : List (ℝ≥0 × Bool)) (x :
    Site A) :
    0≤scoreMesh A c l x := by
  induction l generalizing x with
  | nil => simp [scoreMesh,markedProduct,testM,Matrix.one_apply]
  | cons q l ih =>
    rw [show q=(q.1,q.2) from rfl,score_next]
    apply Finset.sum_nonneg;intro y _
    apply mul_nonneg ((full_stochastic A nm q.1 x).1 y);split <;> first | exact ih _ | exact le_rfl
theorem trace_conditional (nm : (∑ x,
    rho A x) = 1) (c : Site A → Bool) (a : ℝ) (x : Site A) (l : List (ℝ≥0 × Bool)) :
    traceMass (physicalSkeleton A nm) (some
      (a,x)) (absoluteFrames c a l)=ENNReal.ofReal (scoreMesh A c l x) := by
  classical
  induction l generalizing a x with
  | nil => simp [absoluteFrames,traceMass,scoreMesh,markedProduct,testM,Matrix.one_apply]
  | cons q l ih =>
    rcases q with ⟨d,b⟩
    rw [score_next]
    have pos (y : Site A) : 0≤forward A d x y := (full_stochastic A nm d x).1 y
    have pp (y) : 0 ≤ (if c y=b then scoreMesh A c l y else
      0) := by split <;> first | exact score_positive A nm .. | exact le_rfl
    rw [ENNReal.ofReal_sum_of_nonneg (fun y _ => mul_nonneg (pos y) (pp y))]
    apply Finset.sum_congr rfl;intro y _
    simp only [physicalSkeleton,physicalStep,show
      a+d-a=(d:ℝ) by ring,mem_ofPred_eq,ENNReal.ofReal_mul (pos y)]
    by_cases hh : c y=b <;> simp [hh,←ih (a+d) y,physicalSkeleton]
theorem trace_ordinary (nm : (∑ x, rho A x) = 1) (c : Site A → Bool) (l : List (ℝ≥0 × Bool)) :
    traceMass (physicalSkeleton A nm) none (absoluteFrames c 0 l) =
      ∑ x,ENNReal.ofReal (rho A x * scoreMesh A c l x) := by
  classical
  let K := physicalSkeleton A nm
  have mass (ls : List (Obs (Site A))) (h : ∀ q∈ls,0≤q.1) :
      ∑ x,K.step none 0 x * traceMass K (some (0,x)) ls = traceMass K none ls := by
    cases ls with
    | nil => simpa [traceMass] using K.norm none 0 (by simp)
    | cons q ls =>
      rcases q with ⟨t,E⟩;simp only [traceMass,Finset.mul_sum,←mul_assoc]
      rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro z _
      rw [←Finset.sum_mul,K.merge none 0 t z (by simp) (h (t,E) List.mem_cons_self)]
  rw [←mass _ (absolute_sorted c 0 l).2]
  apply Finset.sum_congr rfl;intro x _
  have pos : 0≤rho A x := A.pi_nonneg ..
  rw [ENNReal.ofReal_mul pos,←trace_conditional A nm c 0 x l];rfl
theorem origin_whole (nm : (∑ x, rho A x) = 1) (c : W → Bool) (l : List (ℝ≥0 × Bool)) :
    generatorWeight A c l=∑ x,ENNReal.ofReal (rho A x * scoreMesh A (fun x => c x.1.1) l x) := by
  classical
  let sc := scoreMesh A (fun x => c x.1.1) l
  have pos x : 0≤rho A x * sc x := mul_nonneg (A.pi_nonneg ..) (score_positive A nm ..)
  have eq (u : W) : rowTotal (initialBlock A u) (markedProduct (fun t => forward A t)
    (fun x => c x.1.1) l)=
      ∑ x,if x.1.1=u then rho A x*sc x else 0 := by
    change (∑ x,∑ y,initialBlock A u x * _)=_
    apply Finset.sum_congr rfl;intro x _
    simp only [initialBlock,ite_mul,zero_mul]
    by_cases hh : x.1.1=u <;> simp [hh,sc,scoreMesh,testM,Finset.mul_sum]
  unfold generatorWeight;simp_rw [eq]
  have nn (u : W) (x : Site A) : 0≤(if x.1.1=u then rho A x*sc x else
    0) := by split <;> first | exact pos x | exact le_rfl
  simp_rw [fun u => ENNReal.ofReal_sum_of_nonneg (s:=Finset.univ) (fun x _ => nn u x)]
  rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro x _
  simp [apply_ite ENNReal.ofReal,sc]
end A62U12.Path
