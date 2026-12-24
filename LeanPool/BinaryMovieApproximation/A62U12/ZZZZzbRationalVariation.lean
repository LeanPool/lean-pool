/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzaOscillationBound

/-! Expected variation of the *entire countable rational skeleton* on
each compact interval. Refining a mesh never decreases its change count,
so its supremum is controlled by the same first moment, uniformly. -/

@[expose] public section
noncomputable section



namespace A62U12.Path
open MeasureTheory Set Filter
open scoped ENNReal
variable {S : Type*}
open scoped Classical in
/-- Unit change count for unequal states and zero for equal states. -/
def delta (x y : S) : ℕ := if x=y then 0 else 1
/-- Count state changes between consecutive samples on a list of rational times. -/
def edges (f : ℚ → S) (a : ℚ) : List ℚ→ℕ
  | [] => 0
  | b::l => delta (f a) (f b)+edges f b l
theorem insert_edge (f : ℚ → S) (a b : ℚ) (l : List ℚ) : edges f a l≤delta (f a)
    (f b)+edges f b l := by
  cases l with
  | nil => simp [edges]
  | cons c l =>
    simp only [edges];have h : delta (f a) (f c)≤delta (f a) (f b)+delta (f b) (f c) := by
      by_cases ab : f a=f b <;> by_cases bc : f b=f c <;> by_cases ac : f a=f c <;> simp_all [delta]
    omega
theorem edges_refine (f : ℚ → S) (a : ℚ) {l r : List ℚ} (h : l.Sublist r) :
    edges f a l≤edges f a r := by
  induction h generalizing a with
  | slnil => rfl
  | cons b h ih => exact (ih a).trans (insert_edge f a b _)
  | cons_cons b h ih => exact Nat.add_le_add_left (ih b) _
/-- Sort the finite set of rational samples that fall in `[-n,n]`. -/
def qgrid (n : ℕ) (i : Finset ℚ) := (i.filter (fun t => -(n:ℚ)≤t ∧ t≤n)).sort (·≤·)
theorem qgrid_mono (n : ℕ) {i j : Finset ℚ} (h : i ⊆ j) : (qgrid n i).Sublist (qgrid n j) := by
  apply List.sublist_of_subperm_of_pairwise (r:=(·≤·)) _ (Finset.pairwise_sort
    ..) (Finset.pairwise_sort ..)
  apply List.subperm_of_subset (Finset.sort_nodup ..)
  intro x hx;simp only [Finset.mem_sort, Finset.mem_filter] at hx ⊢;exact ⟨h hx.1,hx.2⟩
/-- Number of observed state changes on the chosen bounded rational grid. -/
def gridCost (n : ℕ) (i : Finset ℚ) (f : ℝ → S) : ℝ≥0∞ := edges (fun q => f q) (-(n:ℚ)) (qgrid n i)
/-- On each bounded interval all finite rational grids see a uniformly bounded number of
changes. -/
def rationalGood (f : ℝ → S) := ∀ n : ℕ,∃ B : ℕ,∀ i : Finset ℚ, gridCost n i f ≤ B
variable [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]
omit [Fintype S] in
theorem delta_meas [Finite S] (a b : ℚ) :
    Measurable (fun f : ℝ → S => (delta (f a) (f b) : ℝ≥0∞)) := by
  classical
  let := Fintype.ofFinite S
  change Measurable (fun f : ℝ→S => ((if f a=f b then 0 else 1 : ℕ):ℝ≥0∞))
  simp only [apply_ite Nat.cast,Nat.cast_zero,Nat.cast_one]
  exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply _)
    (measurable_pi_apply _)) measurable_const measurable_const
omit [Fintype S] in
theorem edge_meas [Finite S] (a : ℚ) (l : List ℚ) : Measurable (fun f : ℝ→S =>
    (edges (fun q => f q) a l :
    ℝ≥0∞)) := by
  classical
  let := Fintype.ofFinite S
  induction l generalizing a with
  | nil => simp [edges]
  | cons b l ih => simpa [edges,Pi.add_def] using (delta_meas (S:=S) a b).add (ih b)
omit [Fintype S] in
theorem good_meas [Finite S] : MeasurableSet {f : ℝ→S | rationalGood f} := by
  let : Fintype S := Fintype.ofFinite S
  simp only [rationalGood,ofPred_forall,ofPred_exists]
  exact MeasurableSet.iInter (fun n : ℕ => MeasurableSet.iUnion (fun B : ℕ => MeasurableSet.iInter
    (fun i : Finset ℚ => measurableSet_le (edge_meas (S:=S) (-n) (qgrid n i)) measurable_const)))
omit [Fintype S] in
theorem finite_skeleton_variation [Finite S] {μ : Measure (ℝ → S)} (D : ℝ) (hD : 0 ≤ D)
    (bd : ∀ a b : ℝ,a≤b→μ {f | f a≠f b}≤ENNReal.ofReal ((b-a)*D)) :
    ∀ᵐ f ∂μ,rationalGood f := by
  classical
  let := Fintype.ofFinite S
  have step (a b : ℚ) (ab : a≤b) :
      ∫⁻ f : ℝ→S,(delta (f a) (f b) : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal (((b:ℝ)-a)*D) := by
    let E := {f : ℝ→S | f a≠f b}
    have me : MeasurableSet E := (measurableSet_eq_fun (measurable_pi_apply (X:=fun _ : ℝ => S)
      (a:ℝ)) (measurable_pi_apply (b:ℝ))).compl
    have eq (f : ℝ→S) : (delta (f a) (f b):ℝ≥0∞)=E.indicator (fun _ => 1) f := by
      by_cases h : f a=f b <;> simp [E,delta,h]
    simp_rw [eq];rw [lintegral_indicator me];simpa [E] using bd a b (by exact_mod_cast ab)
  have Ebound (a b : ℚ) (l : List ℚ) (sl : l.Pairwise (·≤·)) (ab : a≤b) (inb : ∀ q∈l,a≤q ∧ q≤b) :
      ∫⁻ f : ℝ→S,(edges (fun q => f q) a l : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal (((b:ℝ)-a)*D) := by
    induction l generalizing a with
    | nil => simp [edges]
    | cons u l ih =>
      have au := inb u List.mem_cons_self
      simp only [edges,Nat.cast_add]
      rw [lintegral_add_left (delta_meas ..)]
      refine (add_le_add (step a u au.1) (ih _ sl.of_cons au.2 (fun q hq => ⟨(List.pairwise_cons.mp
        sl).1 q hq,(inb q (List.mem_cons_of_mem _ hq)).2⟩))).trans ?_
      rw [←ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr
        (by exact_mod_cast au.1)) hD) (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast au.2)) hD)]
      apply ENNReal.ofReal_le_ofReal;linarith
  apply ae_all_iff.mpr;intro n
  have M (i : Finset ℚ) : Measurable (gridCost (S:=S) n i) := edge_meas ..
  have di : Directed (·≤·) (gridCost (S:=S) n) := by
    intro i j;refine ⟨i∪j,?_,?_⟩ <;> intro f
    · unfold gridCost
      exact Nat.cast_le.mpr
        (edges_refine _ _ (qgrid_mono n (Finset.subset_union_left (s₁ := i) (s₂ := j))))
    · unfold gridCost
      exact Nat.cast_le.mpr
        (edges_refine _ _ (qgrid_mono n (Finset.subset_union_right (s₁ := i) (s₂ := j))))
  have hh : ∫⁻ f,⨆ i,gridCost n i f ∂μ ≤ ENNReal.ofReal ((((n:ℚ):ℝ)-((-(n:ℚ)):ℚ))*D) := by
    rw [lintegral_iSup_directed_of_measurable M di];apply iSup_le;intro i
    exact Ebound (-(n : ℚ)) (n : ℚ) (qgrid n i) (Finset.pairwise_sort ..)
      (by linarith [Nat.cast_nonneg (α := ℚ) n]) (by
        intro q hq
        exact ((by simpa [qgrid] using hq) : q ∈ i ∧ _).2)
  filter_upwards [ae_lt_top (Measurable.iSup M) (ne_top_of_le_ne_top (by finiteness) hh)] with f hf
  obtain ⟨B,hB⟩ := ENNReal.exists_nat_gt hf.ne
  exact ⟨B,fun i => (le_iSup (fun i => gridCost n i f) i).trans hB.le⟩
end A62U12.Path
