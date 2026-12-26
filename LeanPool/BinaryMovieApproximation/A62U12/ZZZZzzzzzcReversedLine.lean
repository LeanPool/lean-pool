/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzzbFlipLaw

/-! Supports the binary-movie formalization, beginning with `native_transpose`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology ENNReal NNReal

variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X)
theorem native_transpose (i j : X) :
    C.π i * generatorQ C i j = C.π j * generatorQ (reversedRival C) j i := by
  simp only [generator_entry, mul_sub]
  by_cases h : i = j
  · subst j; simp only [ite_true];
    change _ = C.π i * reverseRate C i i - C.π i * (∑ j, reverseRate C i j);
    rw [reverse_flux, reverse_exits]; rfl
  · simp only [h, Ne.symm h, ite_false, mul_zero, sub_zero]; exact (reverse_flux C j i).symm
theorem full_reversal (u : ℝ) (i j : X) :
    C.π i*propM (generatorQ C) u i j=C.π j*propM (generatorQ (reversedRival C)) u j i := by
  let M := u • generatorQ C;let N:=u • generatorQ (reversedRival C)
  have basic (i j : X) : C.π i*M i j=C.π j*N j i := by
    dsimp [M,N];linear_combination u*(native_transpose C i j)
  have powr (n : ℕ) (i j : X) : C.π i*(M^n) i j=C.π j*(N^n) j i := by
    induction n generalizing i j with
    | zero => by_cases h : i=j <;> simp [h,Ne.symm]
    | succ n ih =>
      rw [pow_succ M,pow_succ' N,Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl;intro k _
      calc
        _=(C.π i*(M^n) i k)*M k j := by ring
        _=(C.π k*M k j)*(N^n) k i := by rw [ih];ring
        _=_ := by rw [basic];ring
  have s1 := ((Pi.hasSum.mp (Pi.hasSum.mp (exp_series_hasSum_exp' (𝕂:=ℝ) M) i) j).mul_left (C.π i))
  have s2 := ((Pi.hasSum.mp (Pi.hasSum.mp (exp_series_hasSum_exp' (𝕂:=ℝ) N) j) i).mul_left (C.π j))
  apply HasSum.unique s1;apply s2.congr_fun;intro n
  change C.π i*((n.factorial:ℝ)⁻¹*(M^n) i j)=C.π j*((n.factorial:ℝ)⁻¹*(N^n) j i)
  linear_combination ((n.factorial:ℝ)⁻¹)*(powr n i j)
/-- Negate the time of a marked observation while retaining its state. -/
def reflectMark (p : ℝ × X) : ℝ×X:=(-p.1,p.2)
/-- Turn a list of exact time-state pairs into singleton observation constraints. -/
def stamp (l : List (ℝ × X)) : List (Obs X) := l.map (fun p => (p.1,{p.2}))
/-- Reflect the marked times and reverse their order. -/
def reflList (l : List (ℝ × X)) := (l.map reflectMark).reverse
/-- Propagator weight of moving between two states at their specified times. -/
def edgeW (p q : ℝ × X) := ENNReal.ofReal (propM (generatorQ C) (q.1-p.1) p.2 q.2)
/-- Stationary mass of the state at the marked observation. -/
def priorW (p : ℝ × X) := ENNReal.ofReal (C.π p.2)
/-- Probability of passing all the listed singleton state observations. -/
def lineMass (l : List (ℝ × X)) := traceMass (rivalSkeleton C) none (stamp l)
/-- Product of transition probabilities between consecutive marked observations. -/
def chainW (p : ℝ × X) : List (ℝ×X)→ℝ≥0∞
  | [] => 1
  | q::l => edgeW C p q*chainW q l
theorem chain_trace (p : ℝ × X) (l : List (ℝ × X)) :
    traceMass (rivalSkeleton C) (some p) (stamp l) = chainW C p l := by
  induction l generalizing p with
  | nil => rfl
  | cons q l ih =>
    simp only [stamp, List.map_cons, traceMass, mem_singleton_iff, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, chainW];
    rw [← ih]; rfl
theorem line_cons (p : ℝ × X) (l : List (ℝ × X)) :
    lineMass C (p :: l) = priorW C p * chainW C p l := by
  simp only [lineMass, stamp, List.map_cons, traceMass, mem_singleton_iff, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← chain_trace]; rfl
variable [MeasurableSpace X] [MeasurableSingletonClass X]
omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem line_extend (l : List (ℝ × X)) (p q : ℝ × X) :
    lineMass C (l++[p,q])=lineMass C (l++[p])*edgeW C p q := by
  unfold lineMass
  simp only [stamp,List.map_append,List.map_cons,List.map_nil]
  rw [pinned_trace];simp [traceMass,mul_ite,rivalSkeleton,rivalStep,edgeW]
omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem reverse_edge (p q : ℝ × X) :
    priorW C p*edgeW C p q=priorW C q*edgeW (reversedRival C) (reflectMark q) (reflectMark p) := by
  simp only [priorW,edgeW,reflectMark,neg_sub_neg,←ENNReal.ofReal_mul
    (C.positive _).le,full_reversal]
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem line_reverse (l : List (ℝ × X)) :
    lineMass C l = lineMass (reversedRival C) (reflList l) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    cases l with
    | nil => simp [reflList, line_cons, chainW, priorW, reflectMark, reversedRival]
    | cons q
      l =>
      simp only [reflList, List.map_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append] at ih ⊢
      rw [line_extend, ← ih, line_cons, line_cons, chainW]
      calc
        _ = (priorW C p * edgeW C p q) * chainW C q l := by ac_rfl
        _ = _ := by rw [reverse_edge]; ac_rfl
/-- Read a whole hidden path in the opposite time direction. -/
def reflection (f : ℝ → X) (t : ℝ):=f (-t)
omit [Fintype X] [DecidableEq X] [MeasurableSingletonClass X] in
theorem reflection_meas : Measurable (reflection
    (X:=X)) := Measurable.of_eval fun t => measurable_pi_apply (-t)
omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem reflected_stamp (l : List (ℝ × X)) :
    reflection ⁻¹' traceEvent (stamp l) = traceEvent (stamp (reflList l)) := by
  ext f;
  change (∀ q ∈ stamp l, reflection f q.1 ∈ q.2) ↔ ∀ q ∈ stamp (reflList l), f q.1 ∈ q.2
  simp only [stamp, reflList, List.forall_mem_map, List.mem_reverse, reflection, reflectMark,
    mem_singleton_iff]
omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem stamp_sorted (l : List (ℝ × X)) (ord : l.Pairwise (fun p q => p.1 ≤ q.1)) :
    weakFrames (stamp l) ∧ weakFrames (stamp (reflList l)) := by
  constructor
  · exact ord.map _ (fun _ _ h => h)
  have srt : (reflList l).Pairwise (fun p q => p.1≤q.1) := by
    unfold reflList;rw [List.pairwise_reverse];exact ord.map _ (fun _ _ h => neg_le_neg h)
  exact srt.map _ (fun _ _ h => h)
/-- The reflected original line may be left-continuous at random jumps; the
equality is on the full evaluation sigma-algebra, not a pointwise equality
with right-continuous sample paths at every real time. -/
theorem native_reflection (seed : X) (P Q : Measure (RegularPath X))
    (hP : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))
    (hQ : hiddenLaw (rivalSkeleton (reversedRival C)) (Q.map Subtype.val)) :
    (Q.map Subtype.val).map reflection=P.map Subtype.val := by
  classical
  have _ : IsProbabilityMeasure (Q.map Subtype.val) := by
    constructor;rw [show (univ : Set (ℝ→X))=traceEvent [] by ext f;simp [traceEvent],
        hidden_weak_rectangles _ hQ
      (fun t x y => by rw [rival_instant];split <;> simp_all) [] (.nil)];rfl
  apply atom_ext;intro J v
  let l:=(J.sort (·≤·)).map (fun t => (t,if h : t∈J then v ⟨t,h⟩ else seed))
  have eq : atom J v=traceEvent (stamp l) := by
    ext f
    change J.restrict f=v ↔ ∀ q∈stamp l,f q.1∈q.2
    simp only [l,stamp,List.forall_mem_map,Finset.mem_sort,mem_singleton_iff]
    constructor
    · intro h t ht;simpa [ht] using congrFun h ⟨t,ht⟩
    · intro h;funext t;simpa [t.property] using h t.val t.property
  have sorted:=stamp_sorted l ((J.pairwise_sort (·≤·)).map _ (fun _ _ h => h))
  rw [eq,Measure.map_apply reflection_meas (traceMeas _),reflected_stamp,
    hidden_weak_rectangles _ hQ (fun t x y => by rw [rival_instant];split <;> simp_all) _ sorted.2,
    hidden_weak_rectangles _ hP (fun t x y => by rw [rival_instant];split <;> simp_all) _ sorted.1]
  exact (line_reverse C l).symm

end A62U12.Ideal
