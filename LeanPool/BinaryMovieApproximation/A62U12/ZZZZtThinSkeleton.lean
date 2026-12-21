/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZsStationarySkeleton

/-! Finite-chain simulation on arbitrary strict time meshes. Erasing *any*
subset of sampled frames gives the original stationary conditional law on the
remaining times. No infinite trajectory is used to establish consistency. -/

@[expose] public section
noncomputable section
namespace A62U12.Path
open MeasureTheory Set
open scoped ENNReal
variable {S : Type*} [Fintype S] (K : Skeleton S)
open scoped Classical in
/-- Multiply successive transition probabilities and sum over states passing their frame masks. -/
def frameWeight (F : ℝ → Set S) (p : Option (ℝ × S)) : List ℝ → ℝ≥0∞
  | [] => 1
  | t::l => ∑ y,K.step p t y * (if y∈F t then frameWeight F (some (t,y)) l else 0)
theorem erase_free_frame (F : ℝ → Set S) (p : Option (ℝ × S)) (t : ℝ) (l : List ℝ)
    (lo : ∀ a x, p = some (a, x) → a ≤ t) (hi : ∀ u ∈ l, t ≤ u) :
    ∑ y,K.step p t y * frameWeight K F (some (t,y)) l = frameWeight K F p l := by
  classical
  cases l with
  | nil => simpa [frameWeight] using K.norm p t lo
  | cons u l =>
    simp only [frameWeight,Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl;intro z _
    rw [←Finset.sum_mul,K.merge p t u z lo (hi u List.mem_cons_self)]
/-- Paths satisfying all specified state-set constraints on the finite list of times. -/
def coordEvent (F : ℝ → Set S) (l : List ℝ) : Set (ℝ → S) := {f | ∀ t∈l,f t∈F t}
variable [MeasurableSpace S] [MeasurableSingletonClass S]
omit [Fintype S] in
theorem coordEvent_meas [Finite S]
    (F : ℝ → Set S) (l : List ℝ) : MeasurableSet (coordEvent F l) := by
  let : Fintype S := Fintype.ofFinite S
  induction l with
  | nil => simp [coordEvent]
  | cons t l ih =>
    have e : coordEvent F (t::l)=(fun f => f
      t) ⁻¹' F t ∩ coordEvent F l := by ext f;simp [coordEvent]
    rw [e];exact ((measurable_pi_apply t) (Set.toFinite _).measurableSet).inter ih
open scoped Classical in
/-- Path law sampled on the time list and filled with a fixed seed at unobserved times. -/
def sampled (seed : S) (p : Option (ℝ × S)) : List ℝ → Measure (ℝ → S)
  | [] => Measure.dirac (fun _ => seed)
  | t::l => ∑ y,K.step p t y • (sampled seed (some (t,y)) l).map (fun f => Function.update f t y)
theorem sampled_thin (seed : S) (F : ℝ → Set S) (keep : ℝ → Bool) (p : Option (ℝ × S)) (l : List ℝ)
    (srt : l.Pairwise (· < ·)) (lo : ∀ t ∈ l, ∀ a x, p = some (a, x) → a ≤ t) :
    sampled K seed p l (coordEvent F (l.filter keep))=frameWeight K F p (l.filter keep) := by
  classical
  induction l generalizing p with
  | nil => simp [sampled,coordEvent,frameWeight]
  | cons t l ih =>
    have s := (List.pairwise_cons.mp srt).1
    have rn := srt.of_cons
    let r := l.filter keep
    have avoids (u) (hu : u∈r) : t≠u := (s u (List.mem_filter.mp hu).1).ne
    have und (u) (hu : u∈r) (f : ℝ→S) (y : S) : Function.update f t y u=f u :=
      Function.update_of_ne (avoids u hu).symm _ _
    have tail (y : S) := ih (p:=some (t,y)) rn (by intro u hu a x he;cases he;exact (s u hu).le)
    have erase (y : S) : (fun f : ℝ→S => Function.update f t
      y) ⁻¹' coordEvent F r=coordEvent F r := by
      ext f;change (∀ u∈r,Function.update f t y u∈F u) ↔ _;simp only [coordEvent,mem_ofPred_eq]
      constructor <;> intro H u hu
      · simpa only [und u hu] using H u hu
      · simpa only [und u hu] using H u hu
    cases kt : keep t with
    | false =>
      simp only [List.filter_cons,kt,Bool.false_eq_true,ite_false,sampled,_root_.sum_apply,
          _root_.smul_apply,smul_eq_mul]
      simp_rw [Measure.map_apply measurable_update_left (coordEvent_meas ..)]
      change (∑ y,K.step p t y * sampled K seed (some (t,y)) l (_ ⁻¹' coordEvent F r))=_
      refine Eq.trans (Finset.sum_congr rfl (fun y _ => congrArg (K.step p t y * ·) ((congrArg
        (sampled K seed (some (t,y)) l) (erase y)).trans (tail y)))) ?_
      exact erase_free_frame K F p t r (lo t List.mem_cons_self) (fun u hu => (s u
        (List.mem_filter.mp hu).1).le)
    | true =>
      simp only [List.filter_cons,kt,ite_true,sampled,_root_.sum_apply,_root_.smul_apply,
          smul_eq_mul,frameWeight]
      apply Finset.sum_congr rfl;intro y _;congr 1
      rw [Measure.map_apply measurable_update_left (coordEvent_meas ..)]
      by_cases hy : y∈F t
      · rw [ite_eq_left hy,←tail y]
        congr 1
        ext f
        change (∀ u∈t::r,Function.update f t y u∈F u) ↔ _
        simp only [List.forall_mem_cons,Function.update_self,hy,true_and]
        exact Set.ext_iff.mp (erase y) f
      · rw [ite_eq_right hy]
        have ee : (fun f : ℝ→S => Function.update f t y) ⁻¹' coordEvent F (t::r)=∅ := by
          ext f;simp [coordEvent,hy]
        rw [ee,measure_empty]
end A62U12.Path
