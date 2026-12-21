/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Function.L2Space

/-! Finite Kolmogorov bound with exact first-hit events. Square
integrability suffices; no maximum moment hypothesis is used. -/

@[expose] public section
namespace U12B143
open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section


variable {N : ℕ}
/-- Finite array of natural-valued increments indexed by the mesh cells. -/
abbrev Words (N : ℕ) := Fin N→ℕ

/-- Set of cells whose index lies strictly before the cutoff `k`. -/
def before (N k : ℕ) : Finset (Fin N) := univ.filter (fun i=>i.val<k)

/-- Sum the increment contributions over the cells preceding the cutoff. -/
def partialSum (Y : Fin N → ℕ → ℝ) (k : ℕ) (w : Words N) : ℝ :=
  ∑ i∈before N k,Y i (w i)

/-- Sum the increment contributions over the cells remaining after the prefix. -/
def rear (Y : Fin N → ℕ → ℝ) (k : ℕ) (w : Words N) : ℝ :=
  ∑ i∈(univ \ before N k),Y i (w i)

theorem split_sum (Y : Fin N → ℕ → ℝ) (k : ℕ) (w : Words N) :
    partialSum Y k w+rear Y k w=partialSum Y N w := by
  have all : before N N=Finset.univ := by ext i; simp [before]
  rw [partialSum,rear,partialSum,all,add_comm]
  exact Finset.sum_sdiff (Finset.subset_univ _)

/-- Words whose absolute partial sum first reaches the threshold at index `k`. -/
def firstHit (Y : Fin N → ℕ → ℝ) (x : ℝ) (k : ℕ) : Set (Words N) :=
  {w | x≤|partialSum Y k w| ∧ ∀ j<k,|partialSum Y j w|<x}

theorem hit_disjoint (Y : Fin N → ℕ → ℝ) (x : ℝ) {k l : ℕ} (ne : k ≠ l) :
    Disjoint (firstHit Y x k) (firstHit Y x l) := by
  rw [Set.disjoint_left]
  intro w hk hl
  rcases lt_or_gt_of_ne ne with p|p
  · exact not_lt_of_ge hk.1 (hl.2 k p)
  · exact not_lt_of_ge hl.1 (hk.2 l p)

theorem hit_cover (Y : Fin N → ℕ → ℝ) (x : ℝ) :
    {w : Words N | ∃ k≤N,x≤|partialSum Y k w|} =
      ⋃ k∈range (N+1),firstHit Y x k := by
  classical
  ext w
  simp only [mem_ofPred_eq,mem_iUnion,Finset.mem_range]
  constructor
  · rintro ⟨k,hk,h⟩
    let e : ∃ j,x≤|partialSum Y j w| := ⟨k,h⟩
    exact ⟨Nat.find e,by have l:=Nat.find_min' e h;omega,
      Nat.find_spec e,fun j p=>lt_of_not_ge (Nat.find_min e p)⟩
  · rintro ⟨k,h,h'⟩
    exact ⟨k,by omega,h'.1⟩

theorem prefix_sum_agrees (Y : Fin N → ℕ → ℝ) {j k : ℕ} (jk : j ≤ k) {w v : Words N}
    (same : ∀ i ∈ before N k, w i = v i) : partialSum Y j w=partialSum Y j v := by
  unfold partialSum
  apply Finset.sum_congr rfl
  intro i ij
  have ik : i∈before N k := mem_filter.mpr ⟨Finset.mem_univ _,(mem_filter.mp ij).2.trans_le jk⟩
  rw [same i ik]

/-- Extend a cell assignment by zero on indices outside the selected cells. -/
def extend (S : Finset (Fin N)) (v : S → ℕ) (i : Fin N) : ℕ :=
  if h : i∈S then v ⟨i,h⟩ else 0

theorem extend_eval (S : Finset (Fin N)) (w : Words N) (i : Fin N) (hi : i ∈ S) :
    extend S (fun j=>w j) i=w i := by simp [extend,hi]

variable (P : Fin N → Measure ℕ) [∀ i, IsProbabilityMeasure (P i)]
variable (Y : Fin N → ℕ → ℝ)

theorem partial_L2 (L2 : ∀ i, MemLp (Y i) 2 (P i)) (k : ℕ) :
    MemLp (partialSum Y k) 2 (Measure.pi P) := by
  unfold partialSum
  exact memLp_finsetSum _ (fun i _=>(L2 i).comp_measurePreserving (measurePreserving_eval P i))

theorem rear_L2 (L2 : ∀ i, MemLp (Y i) 2 (P i)) (k : ℕ) :
    MemLp (rear Y k) 2 (Measure.pi P) := by
  unfold rear
  exact memLp_finsetSum _ (fun i _=>(L2 i).comp_measurePreserving (measurePreserving_eval P i))

theorem rear_center (hz : ∀ i, (∫ n, Y i n ∂P i) = 0) (L2 : ∀ i, MemLp (Y i) 2 (P i)) (k : ℕ) :
    (∫ w,rear Y k w ∂Measure.pi P)=0 := by
  unfold rear
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro i _
    have E := measurePreserving_eval P i
    rw [←hz i,←E.map_eq,integral_map E.measurable.aemeasurable
      (measurable_of_countable (Y i)).aestronglyMeasurable]
  · intro i _
    exact (measurePreserving_eval P i).integrable_comp_of_integrable
      ((L2 i).integrable (by norm_num))

theorem hit_product_indep (x : ℝ) (k : ℕ) :
    IndepFun ((firstHit Y x k).indicator (partialSum Y k)) (rear Y k) (Measure.pi P) := by
  let S := before N k
  let T := (univ : Finset (Fin N)) \ S
  let u (w : S→ℕ) := (firstHit Y x k).indicator (partialSum Y k) (extend S w)
  let v (w : T→ℕ) := rear Y k (extend T w)
  have di : Disjoint S T := Finset.disjoint_sdiff
  have ind : iIndepFun (fun i (w : Words N)=>w i) (Measure.pi P) :=
    iIndepFun_pi (fun _=>measurable_id.aemeasurable)
  have a : IndepFun (fun (w : Words N) (i : S)=>w i) (fun (w : Words N) (i : T)=>w i)
      (Measure.pi P) :=
    ind.indepFun_finset S T di (fun _=>measurable_pi_apply _)
  have A (w : Words N) : u (fun i=>w i)=(firstHit Y x k).indicator (partialSum Y k) w := by
    have f {j : ℕ} (jk : j≤k) : partialSum Y j (extend S (fun i=>w i))=partialSum Y j w :=
      prefix_sum_agrees Y jk (fun i hi=>extend_eval S w i hi)
    have e : extend S (fun i=>w i) ∈firstHit Y x k ↔ w∈firstHit Y x k := by
      change (_ ∧ ∀ j<k,_) ↔ (_ ∧ ∀ j<k,_)
      rw [f le_rfl]
      exact and_congr_right (fun _=>⟨fun h j hj=>f hj.le ▸ h j hj,
        fun h j hj=>(f hj.le).symm ▸ h j hj⟩)
    by_cases h : w∈firstHit Y x k
    · simp only [u,indicator_of_mem h,indicator_of_mem (e.mpr h),f le_rfl]
    · simp only [u,indicator_of_notMem h,indicator_of_notMem (fun h'=>h (e.mp h'))]
  have B (w : Words N) : v (fun i=>w i)=rear Y k w := by
    unfold v rear
    apply Finset.sum_congr rfl
    intro i hi
    rw [extend_eval T w i hi]
  simpa only [Function.comp_def,A,B] using a.comp (measurable_of_countable u)
    (measurable_of_countable v)

theorem hit_energy (hz : ∀ i, (∫ n, Y i n ∂P i) = 0) (L2 : ∀ i, MemLp (Y i) 2 (P i))
    (x : ℝ) (k : ℕ) :
    (∫⁻ w in firstHit Y x k,ENNReal.ofReal ((partialSum Y k w)^2) ∂Measure.pi P) ≤
      (∫⁻ w in firstHit Y x k,ENNReal.ofReal ((partialSum Y N w)^2) ∂Measure.pi P) := by
  classical
  let μ := Measure.pi P
  let A := firstHit Y x k
  have mA : MeasurableSet A := (Set.to_countable A).measurableSet
  let S := partialSum Y k
  let R := rear Y k
  have mS : Measurable S := measurable_of_countable _
  have mR : Measurable R := measurable_of_countable _
  have X := (partial_L2 P Y L2 k)
  have Z := (rear_L2 P Y L2 k)
  have product : Integrable (fun w=>S w*R w) μ := X.integrable_mul Z
  have cross : (∫ w in A,S w*R w ∂μ)=0 := by
    have J := (hit_product_indep P Y x k).integral_fun_mul_eq_mul_integral
      ((mS.indicator mA).aestronglyMeasurable) mR.aestronglyMeasurable
    rw [rear_center P Y hz L2 k,mul_zero] at J
    rw [←integral_indicator mA]
    change (∫ w, A.indicator (fun v=>S v*R v) w ∂μ)=0
    have e (w : Words N) : A.indicator (fun v=>S v*R v) w = A.indicator S w * R w := by
      by_cases hw : w∈A <;> simp [hw]
    simpa only [e] using J
  have cmp : (∫ w in A,(S w)^2 ∂μ)≤(∫ w in A,(partialSum Y N w)^2 ∂μ) := by
    have sp : (fun w=>(partialSum Y N w)^2)=(fun w=>(S w)^2+2*(S w*R w)+(R w)^2) := by
      funext w
      rw [←split_sum Y k w]
      change (S w+R w)^2=_
      ring
    rw [sp]
    have xs : Integrable (fun w=>S w ^ 2) (μ.restrict A) := X.integrable_sq.integrableOn
    have zs : Integrable (fun w=>R w ^ 2) (μ.restrict A) := Z.integrable_sq.integrableOn
    have rs : Integrable (fun w=>2*(S w*R w)) (μ.restrict A) := (product.const_mul 2).integrableOn
    have e₁ := integral_add (xs.add rs) zs
    have e₂ := integral_add xs rs
    simp only [Pi.add_apply] at e₁ e₂
    rw [e₁,e₂,integral_const_mul,cross,mul_zero,add_zero]
    exact le_add_of_nonneg_right (integral_nonneg (fun w=>sq_nonneg (R w)))
  rw [←ofReal_integral_eq_lintegral_ofReal (partial_L2 P Y L2 k).integrable_sq.integrableOn
      (ae_of_all _ (fun w=>sq_nonneg (partialSum Y k w))),
    ←ofReal_integral_eq_lintegral_ofReal (partial_L2 P Y L2 N).integrable_sq.integrableOn
      (ae_of_all _ (fun w=>sq_nonneg (partialSum Y N w)))]
  exact ENNReal.ofReal_le_ofReal cmp

/-- The first-hit decomposition gives the finite Kolmogorov inequality. -/
theorem finite_max_bound (hz : ∀ i, (∫ n, Y i n ∂P i) = 0) (L2 : ∀ i, MemLp (Y i) 2 (P i))
    {x : ℝ} (x0 : 0 ≤ x) :
    ENNReal.ofReal (x^2) * (Measure.pi P) {w | ∃ k≤N,x≤|partialSum Y k w|} ≤
      ∫⁻ w,ENNReal.ofReal ((partialSum Y N w)^2) ∂Measure.pi P := by
  let μ := Measure.pi P
  let A := firstHit Y x
  let I := range (N+1)
  have m (k : ℕ) : MeasurableSet (A k) := (Set.to_countable _).measurableSet
  have dj : (↑I : Set ℕ).PairwiseDisjoint A := fun k _ l _ kl=>hit_disjoint Y x kl
  have E (k : ℕ) : ENNReal.ofReal (x^2)*μ (A k) ≤
      ∫⁻ w in A k,ENNReal.ofReal ((partialSum Y N w)^2) ∂μ := by
    apply le_trans _ (hit_energy P Y hz L2 x k)
    rw [←setLIntegral_const]
    apply setLIntegral_mono' (m k)
    intro w hw
    apply ENNReal.ofReal_le_ofReal
    have pos : x≤|partialSum Y k w| := hw.1
    have e := mul_le_mul pos pos x0 (abs_nonneg _)
    simpa only [←pow_two, sq_abs] using e
  rw [hit_cover,measure_biUnion_finset dj (fun k _=>m k),Finset.mul_sum]
  calc
    _≤∑ k∈I,∫⁻ w in A k,ENNReal.ofReal ((partialSum Y N w)^2) ∂μ :=
      Finset.sum_le_sum (fun k _=>E k)
    _≤_ := by
      rw [←lintegral_biUnion_finset dj (fun k _=>m k)]
      exact setLIntegral_le_lintegral _ _

end
end U12B143
