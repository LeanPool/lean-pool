/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Topology.Instances.RealVectorSpace
public import Mathlib.Tactic

/-! A real box programme with one budget has an optimum with at most one fractional coordinate. -/

@[expose] public section

noncomputable section
open scoped BigOperators
open Set
namespace C149.EffectScalarExtreme
variable {H : Type*} [Fintype H]

/-- The real linear pairing of objective or cost coefficients with a vector. -/
def pairing (a x : H → ℝ) : ℝ := ∑ i, a i * x i

/-- The unit box intersected with the linear budget inequality. -/
def feasible (a : H → ℝ) (b : ℝ) : Set (H → ℝ) :=
  {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ pairing a x ≤ b}

lemma continuous_pairing (a : H → ℝ) : Continuous (pairing a) := by
  unfold pairing
  fun_prop

lemma pairing_add (a x y : H → ℝ) : pairing a (x+y)=pairing a x+pairing a y := by
  simp [pairing, mul_add, Finset.sum_add_distrib]

lemma pairing_smul (a x : H → ℝ) (t : ℝ) : pairing a (t • x)=t*pairing a x := by
  simp [pairing, Finset.mul_sum, mul_left_comm]

lemma pairing_sub (a x y : H → ℝ) : pairing a (x-y)=pairing a x-pairing a y := by
  simp [pairing, mul_sub, Finset.sum_sub_distrib]

@[simp] lemma pairing_neg (a x : H → ℝ) : pairing a (-x) = -pairing a x := by
  simp [pairing]

lemma isCompact_feasible (a : H → ℝ) (b : ℝ) : IsCompact (feasible a b) := by
  have hc : IsCompact {x : H → ℝ | ∀ i, x i ∈ Icc (0:ℝ) 1} :=
    by simpa only [Set.pi, Set.mem_univ, forall_const] using
      (isCompact_univ_pi (fun _ : H => isCompact_Icc (a := (0:ℝ)) (b := 1)))
  exact hc.inter_right (isClosed_le (continuous_pairing a) continuous_const)

omit [Fintype H] in
/-- A small two-sided perturbation of two interior coordinates stays in the box. -/
lemma exists_small_perturbation [DecidableEq H] (x : H → ℝ) (i j : H)
    (hi : 0 < x i ∧ x i < 1) (hj : 0 < x j ∧ x j < 1)
    (u v : ℝ) (hbox : ∀ k, 0 ≤ x k ∧ x k ≤ 1) :
    ∃ t : ℝ, 0<t ∧
      ∀ s ∈ ({t,-t} : Set ℝ),
      ∀ k, 0 ≤ (x + s • (fun k => if k=i then u else if k=j then v else 0)) k ∧
        (x + s • (fun k => if k=i then u else if k=j then v else 0)) k ≤ 1 := by
  let T : Set ℝ := {s | x i+s*u ∈ Ioo (0:ℝ) 1 ∧ x j+s*v ∈ Ioo (0:ℝ) 1}
  have hopen : IsOpen T := by
    exact (isOpen_Ioo.preimage (by fun_prop)).inter
      (isOpen_Ioo.preimage (by fun_prop))
  have h0 : 0 ∈ T := by simpa [T] using And.intro hi hj
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
  refine ⟨ε/2, by positivity, ?_⟩
  intro s hs k
  have hsabs : |s| < ε := by
    rcases hs with rfl | rfl
    · rw [abs_of_pos (by positivity : 0<ε/2)]; linarith
    · rw [abs_neg, abs_of_pos (by positivity : 0<ε/2)]; linarith
  have hsT := hball (show s ∈ Metric.ball 0 ε by simpa [Real.dist_eq] using hsabs)
  by_cases hki : k=i
  · subst k
    simpa [T] using And.intro (le_of_lt hsT.1.1) (le_of_lt hsT.1.2)
  · by_cases hkj : k=j
    · subst k
      simpa [T,hki] using And.intro (le_of_lt hsT.2.1) (le_of_lt hsT.2.2)
    · simpa [hki,hkj] using hbox k

lemma exists_extreme_max (a m : H → ℝ) (b : ℝ)
    (hne : (feasible a b).Nonempty) :
    ∃ x, x ∈ feasible a b ∧
      (∀ y ∈ feasible a b, pairing m y ≤ pairing m x) ∧
      x ∈ ({y ∈ feasible a b | pairing m y=pairing m x}).extremePoints ℝ := by
  obtain ⟨x,hx,hmax⟩ := (isCompact_feasible a b).exists_isMaxOn hne
    (continuous_pairing m).continuousOn
  let S := {y ∈ feasible a b | pairing m y=pairing m x}
  have hc : IsCompact S := (isCompact_feasible a b).inter_right
    (isClosed_eq (continuous_pairing m) continuous_const)
  obtain ⟨z,hz⟩ := hc.extremePoints_nonempty ⟨x,hx,rfl⟩
  refine ⟨z,hz.1.1,?_,?_⟩
  · intro y hy
    rw [hz.1.2]
    exact hmax hy
  · simpa only [hz.1.2] using hz

/-- The one-budget real box programme has an attained optimum with at most
one coordinate strictly between its two endpoints. No sign assumptions on the
cost or objective coefficients are needed. -/
theorem exists_almostBinary_max (a m : H → ℝ) (b : ℝ)
    (hne : (feasible a b).Nonempty) :
    ∃ x, x ∈ feasible a b ∧
      (∀ y ∈ feasible a b, pairing m y ≤ pairing m x) ∧
      (∀ i j, 0<x i → x i<1 → 0<x j → x j<1 → i=j) := by
  classical
  obtain ⟨x,hx,hmax,hex⟩ := exists_extreme_max a m b hne
  refine ⟨x,hx,hmax,?_⟩
  intro i j hi hi1 hj hj1
  by_contra hij
  let u : ℝ := if a i=0 ∧ a j=0 then 1 else a j
  let v : ℝ := if a i=0 ∧ a j=0 then 0 else -a i
  let d : H → ℝ := fun k => if k=i then u else if k=j then v else 0
  have hdi : d i=u := by simp [d]
  have hdj : d j=v := by simp [d,Ne.symm hij]
  have hdne : d ≠ 0 := by
    intro hd
    have hui : u=0 := by simpa only [hdi, Pi.zero_apply] using congrFun hd i
    have hvj : v=0 := by simpa only [hdj, Pi.zero_apply] using congrFun hd j
    by_cases hz : a i=0 ∧ a j=0
    · simp [u, hz] at hui
    · have hai : a i=0 := by simpa [v,hz] using hvj
      have haj : a j=0 := by simpa [u,hz] using hui
      exact hz ⟨hai,haj⟩
  have hcost : pairing a d=0 := by
    have heq : pairing a d=a i*u+a j*v := by
      have hdsplit : d=(fun k => if k=i then u else 0)+(fun k => if k=j then v else 0) := by
        ext k
        by_cases hki : k=i
        · subst k; simp [d,hij]
        · simp [d,hki]
      rw [hdsplit,pairing_add]
      simp [pairing,mul_ite]
    rw [heq]
    by_cases hz : a i=0 ∧ a j=0
    · simp [u,v,hz]
    · simp [u,v,hz]; ring
  obtain ⟨t,ht,hpert⟩ := exists_small_perturbation x i j ⟨hi,hi1⟩ ⟨hj,hj1⟩ u v hx.1
  let y := x+t • d
  let z := x+(-t) • d
  have hy : y ∈ feasible a b := by
    refine ⟨hpert t (by simp),?_⟩
    simpa [y,pairing_add,pairing_smul,hcost] using hx.2
  have hz : z ∈ feasible a b := by
    refine ⟨hpert (-t) (by simp),?_⟩
    simpa [z,pairing_add,pairing_smul,hcost] using hx.2
  have hmy := hmax y hy
  have hmz := hmax z hz
  have hobj : pairing m d=0 := by
    simp only [y,z,pairing_add,pairing_smul] at hmy hmz
    nlinarith
  have hyS : y ∈ {q ∈ feasible a b | pairing m q=pairing m x} :=
    ⟨hy,by simp [y,pairing_add,pairing_smul,hobj]⟩
  have hzS : z ∈ {q ∈ feasible a b | pairing m q=pairing m x} :=
    ⟨hz,by simp [z,pairing_add,pairing_smul,hobj]⟩
  have hseg : x ∈ openSegment ℝ y z := by
    simpa only [y,z,neg_smul,←sub_eq_add_neg] using
      (mem_openSegment_add_sub (𝕜 := ℝ) x (t • d))
  have heq : y=x := hex.2 hyS hzS hseg
  have hzero : t • d=(0 : H → ℝ) := by
    have heq' := congrArg (fun q : H → ℝ => q-x) heq
    simpa [y] using heq'
  exact hdne ((smul_eq_zero.mp hzero).resolve_left ht.ne')

end C149.EffectScalarExtreme
