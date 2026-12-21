/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B206.GridRuns
public import Mathlib.Analysis.Normed.Group.Tannery

/-! The actual complete integer visit-run law on a fixed stationary grid
is a countable partition of the oriented entrance cylinder. Finite-word
convergence gives its full total variation and bounded retiming tests. -/

@[expose] public section
namespace U12B206
open Set Filter MeasureTheory Function
open scoped Topology ENNReal
noncomputable section


/-- Real mass of the cylinder specifying a Boolean value at each site in a finite index set. -/
def finiteWordLaw (P : Measure GridWord) (A : Finset ℤ) (a : A → Bool) : ℝ :=
  P.real {x | ∀ j : A,x j=a j}

/-- Real mass of the event with the given left and right run record. -/
def atom (P : Measure GridWord) (l r : ℕ) (v : RunRecord) : ℝ := P.real (recordEvent l r v)

theorem atom_partition (P : Measure GridWord) [IsFiniteMeasure P] (stat : stationaryGrid P)
    (l r : ℕ) :
    Summable (atom P l r) ∧ ∑' v,atom P l r v=P.real ingress := by
  classical
  have dj : Pairwise (Disjoint on recordEvent l r) := by
    intro a b h
    apply Set.disjoint_left.mpr
    exact fun _ ha hb=>h (record_event_unique ha hb)
  have eq := measure_iUnion (μ:=P) dj (record_event_measurable l r)
  rw [measure_congr (record_event_exhaustion P stat l r)] at eq
  refine ⟨ENNReal.summable_toReal (by rw [←eq]; exact measure_ne_top _ _),?_⟩
  simp [atom,measureReal_def,←ENNReal.tsum_toReal_eq (fun _=>measure_ne_top P _),←eq]

open scoped Classical in
theorem measure_finite_read {E : Set GridWord} (A : Finset ℤ)
    (locality : ∀ x y : GridWord,(∀ j∈A,x j=y j)→(x∈E ↔ y∈E))
    (P : Measure GridWord) [IsFiniteMeasure P] :
    P.real E=
      ∑ a : A→Bool,if (fun j : ℤ=>if hj : j∈A then a ⟨j,hj⟩ else false)∈E
        then finiteWordLaw P A a else 0 := by
  let F (a : A→Bool) : Set GridWord := {x | ∀ j : A,x j=a j}
  let extn (a : A→Bool) : GridWord := fun j=>if hj : j∈A then a ⟨j,hj⟩ else false
  let g (a : A→Bool) : Set GridWord := if extn a∈E then F a else ∅
  have ef : E=⋃ a : A→Bool,g a := by
    ext x
    constructor
    · intro ex
      let a : A→Bool := fun j=>x j
      have h := (locality x (extn a) (by intro j hj; simp [extn,a,hj])).mp ex
      exact mem_iUnion.mpr ⟨a,by simp [g,h,F,a]⟩
    · intro hx
      obtain ⟨a,ha⟩ := mem_iUnion.mp hx
      by_cases h : extn a∈E
      · simp only [g,ite_eq_left h,F,mem_ofPred_eq] at ha
        exact (locality x (extn a)
          (fun j hj=>by simpa only [extn,dite_eq_left hj] using ha ⟨j,hj⟩)).mpr h
      · simp [g,h] at ha
  have dj : Pairwise (Disjoint on g) := by
    intro a b ne
    apply Set.disjoint_left.mpr
    intro x ha hb
    by_cases e1 : extn a∈E
    · by_cases e2 : extn b∈E
      · simp only [g,e1,e2,ite_true,F,mem_ofPred_eq] at ha hb
        apply ne
        exact funext fun j=>(ha j).symm.trans (hb j)
      · simp [g,e2] at hb
    · simp [g,e1] at ha
  have gm (a : A→Bool) : MeasurableSet (g a) := by
    by_cases h : extn a∈E
    · rw [show g a=F a by simp [g,h]]
      unfold F
      simp only [Set.ofPred_forall]
      refine MeasurableSet.iInter (fun j=>?_ )
      change MeasurableSet ((fun x : GridWord=>x j) ⁻¹' ({a j} : Set Bool))
      exact (measurable_pi_apply (j:ℤ)) (measurableSet_singleton (a j))
    · simp [g,h]
  have fsum : P.real E=∑ a,P.real (g a) := by
    rw [ef,measureReal_iUnion_fintype dj gm (fun _=>measure_ne_top P _)]
  rw [fsum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : extn a∈E <;> simp [g,h,extn,finiteWordLaw,F]

/-- Convergence of the cylinder masses for every finite set of grid coordinates and assignment. -/
def WordConverges (Pₙ : ℕ → Measure GridWord) (P : Measure GridWord) :=
  ∀ A a,Tendsto (fun n=>finiteWordLaw (Pₙ n) A a) atTop (𝓝 (finiteWordLaw P A a))

theorem finite_event_from_words (Pₙ : ℕ → Measure GridWord) (P : Measure GridWord)
    [∀ n, IsFiniteMeasure (Pₙ n)] [IsFiniteMeasure P]
    (h : WordConverges Pₙ P) {E : Set GridWord} (A : Finset ℤ)
    (loc : ∀ x y : GridWord,(∀ j∈A,x j=y j)→(x∈E ↔ y∈E)) :
    Tendsto (fun n=>(Pₙ n).real E) atTop (𝓝 (P.real E)) := by
  classical
  simp_rw [measure_finite_read A loc]
  apply tendsto_finsetSum
  intro a _
  split_ifs
  · exact h A a
  · exact tendsto_const_nhds

theorem crossing_from_words (Pₙ : ℕ → Measure GridWord) (P : Measure GridWord)
    [∀ n, IsFiniteMeasure (Pₙ n)] [IsFiniteMeasure P]
    (h : WordConverges Pₙ P) :
    Tendsto (fun n=>(Pₙ n).real ingress) atTop (𝓝 (P.real ingress)) := by
  apply finite_event_from_words Pₙ P h ({-1,0} : Finset ℤ)
  intro x y eq
  have a := eq (-1) (by simp)
  have b := eq 0 (by simp)
  simp [ingress,a,b]

/-- Genuine normalized count Palm atoms of the first l past and r
future change positions. The full ordered duration vector is a
deterministic function of these offsets. -/
def palmAtom (P : Measure GridWord) (l r : ℕ) (v : RunRecord) := atom P l r v / P.real ingress

theorem palm_atom_partition (P : Measure GridWord) [IsFiniteMeasure P] (stat : stationaryGrid P)
    (pos : 0 < P.real ingress) (l r : ℕ) : Summable (palmAtom P l r) ∧ ∑' v,palmAtom P l r v=1 := by
  rcases atom_partition P stat l r with ⟨ss,eq⟩
  refine ⟨ss.div_const _,?_⟩
  simp [palmAtom,tsum_div_const,eq,pos.ne']

theorem palm_atom_nonneg (P : Measure GridWord) (l r : ℕ) (v : RunRecord) : 0≤palmAtom P l r v :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem nonneg_countable_l1 {T : Type*} (a : ℕ → T → ℝ) (b : T → ℝ)
    (na : ∀ n t, 0 ≤ a n t) (nb : ∀ t, 0 ≤ b t)
    (sa : ∀ n, Summable (a n)) (sb : Summable b)
    (suma : ∀ᶠ n in atTop, ∑' t, a n t = ∑' t, b t)
    (atomwise : ∀ t, Tendsto (fun n => a n t) atTop (𝓝 (b t))) :
    Tendsto (fun n=>∑' t,|a n t-b t|) atTop (𝓝 0) := by
  have md (n : ℕ) (t : T) : ‖min (a n t) (b t)‖≤ b t := by
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (na _ _) (nb _))]
    exact min_le_right _ _
  have sm (n : ℕ) : Summable (fun t=>min (a n t) (b t)) := sb.of_norm_bounded (md n)
  have lm : Tendsto (fun n=>∑' t,min (a n t) (b t)) atTop (𝓝 (∑' t,b t)) := by
    apply tendsto_tsum_of_dominated_convergence sb _ (Eventually.of_forall md)
    intro t
    simpa only [min_self] using (atomwise t).min (tendsto_const_nhds (x:=b t))
  have fact (n : ℕ) (t : T) : |a n t-b t|=a n t+b t-2*min (a n t) (b t) := by
    rcases le_total (a n t) (b t) with q|q
    · rw [min_eq_left q,abs_of_nonpos (sub_nonpos.mpr q)]
      ring
    · rw [min_eq_right q,abs_of_nonneg (sub_nonneg.mpr q)]
      ring
  have freq : (fun n=>∑' t,|a n t-b t|)=ᶠ[atTop]
      (fun n=>2*(∑' t,b t)-2*(∑' t,min (a n t) (b t))) := by
    filter_upwards [suma] with n hn
    simp only [fact,(Summable.add (sa n) sb).tsum_sub ((sm n).mul_left 2),
      (sa n).tsum_add sb,tsum_mul_left,hn]
    ring
  apply Tendsto.congr' freq.symm
  simpa only [sub_self] using (tendsto_const_nhds (x:=2*(∑' t,b t))).sub (lm.const_mul 2)

/-- Fixed-grid robust transfer, valid for the *whole* run vector even
though its physical window cannot be bounded uniformly in advance. No
microscopic intensity of the competing laws enters. -/
theorem fixed_grid_palm_l1 (Pₙ : ℕ → Measure GridWord) (P : Measure GridWord)
    [∀ n, IsFiniteMeasure (Pₙ n)] [IsFiniteMeasure P]
    (stₙ : ∀ n, stationaryGrid (Pₙ n)) (st : stationaryGrid P)
    (h : WordConverges Pₙ P) (pos : 0 < P.real ingress) (l r : ℕ) :
    Tendsto (fun n=>∑' v,|palmAtom (Pₙ n) l r v-palmAtom P l r v|) atTop (𝓝 0) := by
  have ic := crossing_from_words Pₙ P h
  apply nonneg_countable_l1 (fun n=>palmAtom (Pₙ n) l r) (palmAtom P l r)
    (fun n=>palm_atom_nonneg (Pₙ n) l r) (palm_atom_nonneg P l r)
  · intro n
    exact (atom_partition (Pₙ n) (stₙ n) l r).1.div_const _
  · exact (palm_atom_partition P st pos l r).1
  · filter_upwards [ic.eventually (Ioi_mem_nhds pos)] with n hn
    exact (palm_atom_partition (Pₙ n) (stₙ n) hn l r).2.trans
      (palm_atom_partition P st pos l r).2.symm
  · intro v
    exact (finite_event_from_words Pₙ P h (indices v) (record_cylinder l r v)).div ic pos.ne'

/-- Uniform Markov retiming (or any bounded observable or selector)
preserves the same error bound once the input records are recovered. -/
theorem test_error_le {T : Type*} (p q : T → ℝ)
    (sp : Summable p) (sq : Summable q) (np : ∀ t, 0 ≤ p t) (nq : ∀ t, 0 ≤ q t)
    (f : T → ℝ) (bf : ∀ t, |f t| ≤ 1) :
    |(∑' t,p t*f t)-(∑' t,q t*f t)|≤∑' t,|p t-q t| := by
  have sm (a : T→ℝ) (sa : Summable a) (na : ∀ t,0≤a t) :
      Summable (fun t=>a t*f t) := sa.of_norm_bounded (by
    intro t
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (na t)]
    exact mul_le_of_le_one_right (na t) (bf t))
  rw [←(sm p sp np).tsum_sub (sm q sq nq)]
  simp_rw [←sub_mul]
  have s : Summable (fun t=>|p t-q t|) := (sp.sub sq).abs
  exact (norm_tsum_le_tsum_norm (f:=fun t=>(p t-q t)*f t) (s.of_nonneg_of_le
    (fun _=>norm_nonneg _) (fun t=>by
      simp only [Real.norm_eq_abs,abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (bf t)))).trans
    (Summable.tsum_le_tsum (fun t=>by
      simp only [Real.norm_eq_abs,abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (bf t))
      (s.of_nonneg_of_le (fun _=>norm_nonneg _) (fun t=>by
        simp only [Real.norm_eq_abs,abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (bf t))) s)

end
end U12B206
