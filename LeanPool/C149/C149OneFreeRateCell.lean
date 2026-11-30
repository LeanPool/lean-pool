/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Topology.Instances.RealVectorSpace

/-! A finite ordered rate cell with two fixed positive levels and one linear
budget. Original zero coordinates stay zero. At an extreme point there is at
most one further rate value. The proof perturbs entire tied groups together. -/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators

namespace C149.OneFreeRateCell
variable {I : Type*}

/-- The bounded rate vectors preserving the reference ordering, zero coordinates and split. -/
def Cell (r : I → ℝ) (alpha beta : ℝ) : Set (I → ℝ) :=
  {u | (∀ i, 0 ≤ u i) ∧ (∀ i, u i ≤ beta) ∧
    (∀ i j, r i ≤ r j → u i ≤ u j) ∧
    (∀ i, r i = 0 → u i = 0) ∧
    (∀ i, r i ≤ alpha → u i ≤ alpha) ∧
    (∀ i, alpha ≤ r i → alpha ≤ u i)}

/-- The ordered rate cell intersected with the linear budget inequality. -/
def BudgetCell (r : I → ℝ) (alpha beta xi : ℝ)
    (cost : (I → ℝ) →ₗ[ℝ] ℝ) : Set (I → ℝ) :=
  Cell r alpha beta ∩ {u | cost u ≤ xi}

theorem self_mem_cell (r : I → ℝ) (alpha beta : ℝ)
    (hlo : ∀ i, 0 ≤ r i) (hhi : ∀ i, r i ≤ beta) :
    r ∈ Cell r alpha beta :=
  ⟨hlo,hhi,fun _ _ h => h,fun _ h => h,fun _ h => h,fun _ h => h⟩

theorem isCompact_cell (r : I → ℝ) (alpha beta : ℝ) :
    IsCompact (Cell r alpha beta) := by
  have hc : IsClosed (Cell r alpha beta) := by
    simp only [Cell, ofPred_and, ofPred_forall]
    have hcont (i : I) : Continuous (fun u : I → ℝ => u i) := continuous_apply i
    apply IsClosed.inter
    · exact isClosed_iInter fun i => isClosed_le continuous_const (hcont i)
    apply IsClosed.inter
    · exact isClosed_iInter fun i => isClosed_le (hcont i) continuous_const
    apply IsClosed.inter
    · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le (hcont i) (hcont j)
    apply IsClosed.inter
    · exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (hcont i) continuous_const
    apply IsClosed.inter
    · exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_le (hcont i) continuous_const
    · exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_le continuous_const (hcont i)
  have hb : IsCompact (Set.pi (univ : Set I) fun _ => Icc (0 : ℝ) beta) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  exact hb.of_isClosed_subset hc (fun _ hu i _ => ⟨hu.1 i,hu.2.1 i⟩)

theorem isCompact_budgetCell [Finite I] (r : I → ℝ) (alpha beta xi : ℝ)
    (cost : (I → ℝ) →ₗ[ℝ] ℝ) : IsCompact (BudgetCell r alpha beta xi cost) := by
  exact (isCompact_cell r alpha beta).inter_right
    (isClosed_le cost.continuous_of_finiteDimensional continuous_const)

lemma bound_eventually (a b d : ℝ) (hab : a ≤ b) (hd : a = b → d = 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), a+t*d ≤ b := by
  by_cases heq : a = b
  · simp [hd heq,heq]
  · have hlt : a < b := lt_of_le_of_ne hab heq
    have hc : Continuous (fun t : ℝ => a+t*d) := by fun_prop
    have h0 : (fun t : ℝ => a + t * d) 0 < b := by simpa using hlt
    exact (hc.continuousAt.eventually (eventually_lt_nhds h0)).mono (fun _ h => h.le)

lemma eq_eventually (a d : ℝ) (ha : a = 0) (hd : d = 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), a+t*d = 0 := by simp [ha,hd]

lemma perturb_eventually [Finite I] (r u d : I → ℝ) (alpha beta xi : ℝ)
    (cost : (I → ℝ) →ₗ[ℝ] ℝ)
    (hu : u ∈ BudgetCell r alpha beta xi cost)
    (hdzero : ∀ i, u i = 0 → d i = 0)
    (hdalpha : ∀ i, u i = alpha → d i = 0)
    (hdbeta : ∀ i, u i = beta → d i = 0)
    (hdtie : ∀ i j, u i = u j → d i = d j)
    (hdcost : cost d = 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), (u+t • d) ∈ BudgetCell r alpha beta xi cost := by
  have hlo : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, 0 ≤ u i+t*d i := by
    rw [Filter.eventually_all]
    intro i
    have h := bound_eventually (-u i) 0 (-d i) (by linarith [hu.1.1 i])
      (fun h => by rw [hdzero i (by linarith)]; simp)
    filter_upwards [h] with t ht
    nlinarith
  have hhi : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, u i+t*d i ≤ beta := by
    rw [Filter.eventually_all]
    exact fun i => bound_eventually _ _ _ (hu.1.2.1 i) (hdbeta i)
  have hord : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i j, r i ≤ r j → u i+t*d i ≤ u j+t*d j := by
    simp only [Filter.eventually_all]
    intro i j hij
    have h := bound_eventually (u i-u j) 0 (d i-d j)
      (by linarith [hu.1.2.2.1 i j hij])
      (fun h => sub_eq_zero.mpr (hdtie i j (sub_eq_zero.mp h)))
    filter_upwards [h] with t ht
    nlinarith
  have hz : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, r i=0 → u i+t*d i=0 := by
    simp only [Filter.eventually_all]
    intro i hi
    exact eq_eventually _ _ (hu.1.2.2.2.1 i hi) (hdzero i (hu.1.2.2.2.1 i hi))
  have hla : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, r i ≤ alpha → u i+t*d i ≤ alpha := by
    simp only [Filter.eventually_all]
    exact fun i hi => bound_eventually _ _ _ (hu.1.2.2.2.2.1 i hi) (hdalpha i)
  have hha : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, alpha ≤ r i → alpha ≤ u i+t*d i := by
    simp only [Filter.eventually_all]
    intro i hi
    have h := bound_eventually (-u i) (-alpha) (-d i)
      (by linarith [hu.1.2.2.2.2.2 i hi])
      (fun h => by rw [hdalpha i (by linarith)]; simp)
    filter_upwards [h] with t ht
    nlinarith
  filter_upwards [hlo,hhi,hord,hz,hla,hha] with t h0 hb ho hz ha ah
  refine ⟨⟨h0,hb,ho,hz,ha,ah⟩,?_⟩
  simpa [map_add,map_smul,hdcost] using hu.2

/-- The indicator of the coordinates whose rate equals the chosen value. -/
def group (u : I → ℝ) (a : ℝ) : I → ℝ := fun i => if u i=a then 1 else 0

lemma group_apply (u : I → ℝ) (a : ℝ) (i : I) (h : u i = a) :
    group u a i=1 := by simp [group,h]

theorem extreme_has_one_free_value [Finite I] (r : I → ℝ) (alpha beta xi : ℝ)
    (cost : (I → ℝ) →ₗ[ℝ] ℝ) (u : I → ℝ)
    (hu : u ∈ (BudgetCell r alpha beta xi cost).extremePoints ℝ) :
    ∃ tstar : ℝ, ∀ i, u i=0 ∨ u i=alpha ∨ u i=beta ∨ u i=tstar := by
  classical
  by_cases hex : ∃ i, u i≠0 ∧ u i≠alpha ∧ u i≠beta
  · obtain ⟨i,hi0,hia,hib⟩ := hex
    refine ⟨u i,fun j => ?_⟩
    by_cases hj0 : u j=0
    · exact Or.inl hj0
    by_cases hja : u j=alpha
    · exact Or.inr (Or.inl hja)
    by_cases hjb : u j=beta
    · exact Or.inr (Or.inr (Or.inl hjb))
    by_contra hj
    have hji : u j≠u i := fun h => hj (Or.inr (Or.inr (Or.inr h)))
    let A := cost (group u (u i))
    let B := cost (group u (u j))
    let d : I → ℝ := if A=0 ∧ B=0 then group u (u i) else
      B • group u (u i) - A • group u (u j)
    have hdvalue (k : I) : d k =
        if A=0 ∧ B=0 then (if u k=u i then 1 else 0) else
        B*(if u k=u i then 1 else 0)-A*(if u k=u j then 1 else 0) := by
      by_cases hAB : A=0 ∧ B=0 <;> simp [d,hAB,group]
    have hdvan (k : I) (hki : u k≠u i) (hkj : u k≠u j) : d k=0 := by
      simp [hdvalue,hki,hkj]
    have hdnz : d≠0 := by
      intro heq
      have hdi := congrFun heq i
      have hdj := congrFun heq j
      by_cases hAB : A=0 ∧ B=0
      · simp [hdvalue, hAB] at hdi
      · have hB : B=0 := by simpa [hdvalue,hAB,Ne.symm hji] using hdi
        have hA : A=0 := by simpa [hdvalue,hAB,hji] using hdj
        exact hAB ⟨hA,hB⟩
    have hdcost : cost d=0 := by
      by_cases hAB : A=0 ∧ B=0
      · rw [show d=group u (u i) by simp only [d,ite_eq_left hAB]]
        exact hAB.1
      · simp [d,hAB,map_sub,map_smul,A,B,mul_comm]
    have hevent := perturb_eventually r u d alpha beta xi cost hu.1
      (fun k hk => hdvan k (by simpa [hk] using hi0.symm) (by simpa [hk] using Ne.symm hj0))
      (fun k hk => hdvan k (by simpa [hk] using hia.symm) (by simpa [hk] using Ne.symm hja))
      (fun k hk => hdvan k (by simpa [hk] using hib.symm) (by simpa [hk] using Ne.symm hjb))
      (fun k l hkl => by simp only [hdvalue,hkl]) hdcost
    obtain ⟨eps,heps,hball⟩ := Metric.mem_nhds_iff.mp hevent
    let t := eps/2
    have ht : 0<t := by dsimp [t]; positivity
    have hplus : u+t • d ∈ BudgetCell r alpha beta xi cost := by
      have ht' : eps / 2 < eps := by linarith
      exact hball (by simpa [Metric.mem_ball, Real.dist_eq, t, abs_of_pos heps] using ht')
    have hminus : u-t • d ∈ BudgetCell r alpha beta xi cost := by
      have hm := hball (show -t ∈ Metric.ball (0:ℝ) eps by
        simp [Metric.mem_ball,t,abs_of_pos heps]; linarith)
      change u+(-t) • d ∈ BudgetCell r alpha beta xi cost at hm
      simpa only [neg_smul,sub_eq_add_neg] using hm
    let : Invertible (2:ℝ) := invertibleOfNonzero (by norm_num)
    have hsegment : u ∈ openSegment ℝ (u+t • d) (u-t • d) :=
      mem_openSegment_add_sub u (t • d)
    have heq := hu.2 hplus hminus hsegment
    have hdz : t • d=0 := by
      exact add_left_cancel (show u+t • d=u+0 by simpa using heq)
    exact hdnz ((smul_eq_zero.mp hdz).resolve_left ht.ne')
  · refine ⟨0,fun i => ?_⟩
    by_contra hi
    exact hex ⟨i,fun h => hi (Or.inl h),fun h => hi (Or.inr (Or.inl h)),
      fun h => hi (Or.inr (Or.inr (Or.inl h)))⟩

/-- A genuine linear objective on the fixed closed ordering cell has a
one-additional-value maximizer under one trace budget. -/
theorem exists_one_free_maximizer [Finite I] (r : I → ℝ) (alpha beta xi : ℝ)
    (cost output : (I → ℝ) →ₗ[ℝ] ℝ)
    (hr : r ∈ BudgetCell r alpha beta xi cost) :
    ∃ u : I → ℝ, u ∈ BudgetCell r alpha beta xi cost ∧
      (∀ v ∈ BudgetCell r alpha beta xi cost, output v ≤ output u) ∧
      ∃ tstar : ℝ, ∀ i, u i=0 ∨ u i=alpha ∨ u i=beta ∨ u i=tstar := by
  let S := BudgetCell r alpha beta xi cost
  let L := output.toContinuousLinearMap
  let T : Set (I → ℝ) := {u ∈ S | ∀ v ∈ S, L v ≤ L u}
  have hS : IsCompact S := isCompact_budgetCell r alpha beta xi cost
  have hTexp : IsExposed ℝ S T := fun _ => ⟨L,rfl⟩
  obtain ⟨m,hm,hmax⟩ := hS.exists_isMaxOn ⟨r,hr⟩ L.continuous.continuousOn
  obtain ⟨u,hu⟩ := (hTexp.isCompact hS).extremePoints_nonempty ⟨m,hm,hmax⟩
  have huext := hTexp.isExtreme.extremePoints_subset_extremePoints hu
  exact ⟨u,hu.1.1,hu.1.2,extreme_has_one_free_value r alpha beta xi cost u huext⟩

end C149.OneFreeRateCell
