/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZwStationaryLine

/-! Rectangular events may repeat a physical frame (notably zero lags).
Compress coincident times by intersecting their masks; the physical kernel
is exactly the identity there. -/

@[expose] public section
noncomputable section



namespace A62U12.Path
open Set MeasureTheory
open scoped ENNReal
variable {S : Type*} [Fintype S] (K : Skeleton S)
/-- A frame consisting of an observation time and its permitted set of states. -/
abbrev Obs (S : Type*) := ℝ × Set S
open scoped Classical in
/-- Evaluate an ordered list of observation constraints by successive kernel transitions. -/
def traceMass (p : Option (ℝ × S)) : List (Obs S) → ℝ≥0∞
  | [] => 1
  | (t,E)::l => ∑ y,K.step p t y * (if y∈E then traceMass (some (t,y)) l else 0)
/-- The path satisfies every time-and-state-set requirement in the list. -/
def traceEvent (l : List (Obs S)) : Set (ℝ→S) := {f | ∀ q∈l,f q.1∈q.2}
/-- Observation times in the list are strictly increasing. -/
def strictFrames (l : List (Obs S)) := l.Pairwise (fun q r => q.1<r.1)
/-- Observation times in the list are nondecreasing, allowing ties. -/
def weakFrames (l : List (Obs S)) := l.Pairwise (fun q r => q.1≤r.1)
/-- Intersect all state constraints specified at the same observation time. -/
def frameMasks (l : List (Obs S)) (t : ℝ) : Set S := {x | ∀ q∈l,q.1=t → x∈q.2}
omit [Fintype S] in
theorem strict_mask {l : List (Obs S)} (h : strictFrames l) {q : Obs S} (hq : q ∈ l) :
    frameMasks l q.1 = q.2 := by
  have nod : (l.map Prod.fst).Nodup := (List.pairwise_map.mpr h : (l.map Prod.fst).Pairwise
    (·<·)).nodup
  have inj := (List.nodup_map_iff_inj_on (List.Nodup.of_map _ nod)).mp nod
  ext x;constructor
  · intro hx;exact hx q hq rfl
  · intro hx r hr eq;have := inj r hr q hq eq;simpa [this] using hx
theorem trace_strict_weight (F : ℝ → Set S) (p : Option (ℝ × S)) (l : List (Obs S)) (h : ∀ q ∈ l,
    F q.1 = q.2) :
    frameWeight K F p (l.map Prod.fst)=traceMass K p l := by
  induction l generalizing p with
  | nil => rfl
  | cons q l ih =>
    rcases q with ⟨t,E⟩;simp only [List.map_cons,frameWeight,traceMass]
    rw [show F t=E from h _ List.mem_cons_self]
    simp_rw [fun y => ih (some (t,y)) (fun q hq => h q (List.mem_cons_of_mem _ hq))]
variable [MeasurableSpace S] [MeasurableSingletonClass S]
omit [MeasurableSingletonClass S] in
theorem hidden_strict_rectangles {μ : Measure (ℝ → S)} (law : hiddenLaw K μ) (l : List (Obs S)) (h :
    strictFrames l) :
    μ (traceEvent l)=traceMass K none l := by
  let F := frameMasks l
  have mask (q) (hq : q∈l) : F q.1=q.2 := strict_mask h hq
  have e : traceEvent l=coordEvent F (l.map Prod.fst) := by
    ext f;change (∀ q∈l,f q.1∈q.2) ↔ ∀ t∈l.map Prod.fst,f t∈F t
    simp only [List.forall_mem_map];
    constructor <;> intro H q hq <;> simpa only [mask q hq] using H q hq
  rw [e,law _ (List.pairwise_map.mpr h) _,trace_strict_weight K F none l mask]
/-- Prepend a frame, intersecting its constraint with the next one when their times coincide. -/
def pushFrame (q : Obs S) : List (Obs S)→List (Obs S)
  | [] => [q]
  | r::l => if q.1=r.1 then (q.1,q.2∩r.2)::l else q::r::l
/-- Merge consecutive frames at the same time to compress a list of constraints. -/
def compressFrames : List (Obs S)→List (Obs S)
  | [] => []
  | q::l => pushFrame q (compressFrames l)
omit [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem compressed_times (l : List (Obs S)) : ∀ r∈compressFrames l,∃ q∈l,q.1=r.1 := by
  induction l with
  | nil => simp [compressFrames]
  | cons q l ih =>
    change ∀ r∈pushFrame q _,_
    cases e : compressFrames l with
    | nil => simp [pushFrame]
    | cons s ls =>
      rw [e] at ih
      intro r hr
      by_cases h : q.1 = s.1
      · simp only [pushFrame, ite_eq_left h, List.mem_cons] at hr
        rcases hr with rfl|hm
        · exact ⟨q, List.mem_cons_self, rfl⟩
        · obtain ⟨x,hx,ex⟩ := ih r (by simp [hm]);exact ⟨x,by simp [hx],ex⟩
      · simp only [pushFrame, ite_eq_right h, List.mem_cons] at hr
        rcases hr with eq|eq|hm
        · exact ⟨q,List.mem_cons_self,congrArg Prod.fst eq.symm⟩
        · subst r;obtain ⟨x,hx,ex⟩ := ih s List.mem_cons_self;exact ⟨x,by simp [hx],ex⟩
        · obtain ⟨x,hx,ex⟩ := ih r (by simp [hm]);exact ⟨x,by simp [hx],ex⟩
open scoped Classical in
omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem compress_rectangles (diag : ∀ t x y, K.step (some (t, x)) t y = if x = y then 1 else 0)
    (l : List (Obs S)) (h : weakFrames l) :
    strictFrames (compressFrames l) ∧ traceEvent (compressFrames l)=traceEvent l ∧
    ∀ p,traceMass K p (compressFrames l)=traceMass K p l := by
  classical
  induction l with
  | nil => simp [compressFrames,strictFrames,traceMass]
  | cons q l ih =>
    obtain ⟨srt,evt,wt⟩ := ih h.of_cons
    have lb (s) (hs : s∈compressFrames l) : q.1≤s.1 := by
      obtain ⟨r,hr,e⟩ := compressed_times l s hs
      exact e ▸ (List.pairwise_cons.mp h).1 r hr
    have ev (f : ℝ→S) : (∀ r∈compressFrames l,f r.1∈r.2) ↔ ∀ r∈l,f r.1∈r.2 := Set.ext_iff.mp evt f
    have rwt (p) : traceMass K p (q::compressFrames l)=traceMass K p (q::l) := by
      rcases q with ⟨t,E⟩;simp only [traceMass,wt]
    have rev : traceEvent (q::compressFrames l)=traceEvent (q::l) := by
      ext f;change (∀ r∈q::compressFrames l,f r.1∈r.2) ↔ ∀ r∈q::l,f r.1∈r.2
      simp only [List.forall_mem_cons,ev f]
    simp only [compressFrames]
    cases e : compressFrames l with
    | nil =>
      rw [e] at rev rwt
      exact ⟨by simp [pushFrame,strictFrames],rev,rwt⟩
    | cons r ls =>
      rw [e] at srt lb rev rwt
      have s0 := (List.pairwise_cons.mp srt).1
      by_cases he : q.1=r.1
      · simp only [pushFrame,he,ite_true]
        refine ⟨List.pairwise_cons.mpr ⟨fun b hb => he ▸ s0 b hb,srt.of_cons⟩,?_,?_⟩
        · rw [←rev];ext f;simp [traceEvent,he,and_assoc]
        · intro p;rw [←rwt p]
          rcases q with ⟨t,E⟩;rcases r with ⟨u,G⟩;change t=u at he;subst u
          simp only [traceMass, diag, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ite_true, mem_inter_iff]
          apply Finset.sum_congr rfl;intro y _
          by_cases hy : y∈E <;> simp [hy]
      · simp only [pushFrame,he,ite_false]
        have lt := lt_of_le_of_ne (lb _ List.mem_cons_self) he
        refine ⟨List.pairwise_cons.mpr ⟨?_, srt⟩, rev, rwt⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hh
        · exact lt
        · exact lt_trans lt (s0 b hh)
open scoped Classical in
omit [MeasurableSingletonClass S] in
theorem hidden_weak_rectangles {μ : Measure (ℝ → S)} (law : hiddenLaw K μ)
    (diag : ∀ t x y, K.step (some (t, x)) t y = if x = y then 1 else 0)
    (l : List (Obs S)) (h : weakFrames l) : μ (traceEvent l)=traceMass K none l := by
  obtain ⟨s,e,w⟩ := compress_rectangles K diag l h
  rw [←e,hidden_strict_rectangles K law _ s,w]
end A62U12.Path
