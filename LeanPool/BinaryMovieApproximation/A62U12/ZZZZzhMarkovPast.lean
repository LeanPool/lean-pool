/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzgCadlagUpper

/-! Deterministic-time Markov property against arbitrary measurable past
histories, not just pointwise finite-dimensional distribution notation.
The formula integrates out the next state on actual process histories. -/

@[expose] public section
noncomputable section



namespace A62U12.Path
open MeasureTheory Set
open scoped ENNReal
variable {S : Type*} [Fintype S] (K : Skeleton S)
open scoped Classical in
/-- Sum one-step kernel probabilities over destinations in `B` after starting from `x` at time
`a`. -/
def transit (a b : ℝ) (B : Set S) (x : S) := ∑ y,if y∈B then K.step (some (a,x)) b y else 0
theorem last_bridge (a b : ℝ) (ab : a ≤ b) (B : Set S) (l : List (Obs S)) (p : Option (ℝ × S))
    (lp : ∀ t x, p = some (t, x) → t ≤ a) (past : ∀ q ∈ l, q.1 ≤ a) :
    traceMass K p (l++[(b,B)])=∑ x,transit K a b B x*traceMass K p (l++[(a,{x})]) := by
  classical
  induction l generalizing p with
  | nil =>
    simp only [List.nil_append,traceMass,transit,mem_singleton_iff,mul_ite,mul_one,
        mul_zero,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true,Finset.sum_mul,ite_mul,zero_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl;intro y _
    by_cases hy : y∈B
    · simp only [hy,
        ite_true];rw [←K.merge p a b y lp ab];apply Finset.sum_congr rfl;intro x _;exact mul_comm ..
    · simp [hy]
  | cons q l ih =>
    rcases q with ⟨u,E⟩
    simp only [List.cons_append,traceMass,Finset.mul_sum]
    rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro y _
    by_cases hy : y∈E
    · simp only [hy,ite_true]
      rw [ih (some (u,y)) (by intro t x e;cases e;exact past _ List.mem_cons_self)
        (fun q h => past _ (List.mem_cons_of_mem _ h)),Finset.mul_sum]
      apply Finset.sum_congr rfl;intro x _;ac_rfl
    · simp [hy]
/-- Restrict a path to all times at or before the cutoff. -/
def pastPath (a : ℝ) (f : ℝ → S) (t : Iic a) := f t
variable [MeasurableSpace S] [MeasurableSingletonClass S]
omit [Fintype S] [MeasurableSingletonClass S] in
theorem pastPath_meas (a : ℝ) : Measurable (pastPath (S:=S) a) := Measurable.of_eval
    (fun t => measurable_pi_apply (t:ℝ))
theorem markov_past {μ : Measure (ℝ → S)} [IsProbabilityMeasure μ] (law : hiddenLaw K μ)
    (diag : ∀ t x y, K.step (some (t, x)) t y = @ite ℝ≥0∞ (x = y) (Classical.propDecidable _) 1 0)
    (a b : ℝ) (ab : a ≤ b) (B : Set S) (E : Set (Iic a → S)) (mE : MeasurableSet E) :
    μ ((pastPath a ⁻¹' E) ∩ {f | f b∈B})=∑ x,transit K a b B x*μ ((pastPath a ⁻¹' E) ∩
      {f | f a=x}) := by
  classical
  let pull (u : ℝ) (s : Set S) := (μ.restrict {f : ℝ→S | f u∈s}).map (pastPath a)
  have val (u : ℝ) (s : Set S) (T : Set (Iic a→S)) (mt : MeasurableSet T) :
      pull u s T=μ ((pastPath a ⁻¹' T) ∩ {f | f u∈s}) := by
    dsimp only [pull];rw [Measure.map_apply (pastPath_meas a) mt,
        Measure.restrict_apply ((pastPath_meas a) mt)]
  let P := pull b B
  let Q := ∑ x,transit K a b B x • pull a {x}
  have fin : IsFiniteMeasure P := by dsimp [P,pull];infer_instance
  let fam (I : Finset (Iic a)) := P.map (I.restrict (π:=fun _ => S))
  have lim : IsProjectiveLimit (α:=fun _ : Iic a => S) P fam := fun _ => rfl
  have eq : P=Q := by
    apply lim.unique;intro I;apply Measure.ext_of_singleton;intro v
    let tlist := I.sort (·≤·)
    let value (t : Iic a) := if ht : t∈I then ({v ⟨t,ht⟩}:Set S) else univ
    let l : List (Obs S) := tlist.map (fun t : Iic a => ((t:ℝ),value t))
    let T := (I.restrict (π:=fun _ => S)) ⁻¹' {v}
    have mt : MeasurableSet T := (Finset.measurable_restrict I) (measurableSet_singleton v)
    have e : pastPath a ⁻¹' T=traceEvent l := by
      ext f
      change (I.restrict (pastPath a f)=v) ↔ ∀ q∈l,f q.1∈q.2
      simp only [l,List.forall_mem_map];constructor
      · intro he t ht
        have hh : t∈I := by simpa [tlist] using ht
        simpa [value,hh,pastPath] using congrFun he ⟨t,hh⟩
      · intro he;funext t
        simpa [value,t.property,pastPath] using he t.val (by simp [tlist])
    have srt : weakFrames l := (I.pairwise_sort (·≤·)).map _ (fun _ _ h => h)
    have pb (r) (hr : r∈l) : r.1≤a := by obtain ⟨t,_,rfl⟩ := List.mem_map.mp hr;exact t.property
    have obs (u : ℝ) (au : a≤u) (s : Set S) : pull u s T=traceMass K none (l++[(u,s)]) := by
      rw [val u s T mt,e]
      have z : traceEvent l ∩ {f : ℝ→S | f u∈s}=traceEvent (l++[(u,s)]) := by
        ext f;change ((∀ q∈l,f q.1∈q.2) ∧ f u∈s) ↔ _
        simp only [traceEvent,mem_ofPred_eq,List.forall_mem_append,List.forall_mem_singleton]
      rw [z];apply hidden_weak_rectangles K law diag
      exact List.pairwise_append.mpr ⟨srt,by simp,fun r hr t ht => by
        have eq : t=(u,s) := by simpa using ht
        exact eq ▸ (pb r hr).trans au⟩
    change Q.map I.restrict {v}=P.map I.restrict {v}
    rw [Measure.map_apply (Finset.measurable_restrict I) (measurableSet_singleton _),
      Measure.map_apply (Finset.measurable_restrict I) (measurableSet_singleton _)]
    change Q T=P T
    simp only [P,Q,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,obs b ab,obs a le_rfl]
    exact (last_bridge K a b ab B l none (by simp) pb).symm
  have same := congrArg (fun m : Measure (Iic a→S) => m E) eq
  simpa only [P,Q,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,fun u s => val u s E
    mE,mem_singleton_iff] using same
end A62U12.Path
