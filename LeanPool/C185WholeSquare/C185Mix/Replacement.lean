/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Mix.Stubs

/-!
# Replacement in mix
-/

@[expose] public section
noncomputable section
open MeasureTheory Set C185Square C185Collar
namespace C185Mix
section tensor
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type} [∀ i, Fintype (V i)]
/-- Product mass using p on the selected coordinates and q on their complement. -/
def hybrid (S : Finset I) (p q : (i : I) → V i → ℝ) (w : (i : I) → V i) :=
  ∏ i, if i∈S then p i (w i) else q i (w i)
private theorem switch (S : Finset I) (a : I) (ha : a ∉ S) (p q : (i : I) → V i → ℝ)
    (p0 : ∀ i x, 0 ≤ p i x) (q0 : ∀ i x, 0 ≤ q i x)
    (p1 : ∀ i, ∑ x, p i x = 1) (q1 : ∀ i, ∑ x, q i x = 1) :
    C185Poisson.tv (hybrid S p q) (hybrid (insert a S) p q) = C185Poisson.tv (q a) (p a) := by
  classical
  let F (i : I) (x : V i) := if i∈S then p i x else q i x
  let G (i : I) (x : V i) := if i∈insert a S then p i x else q i x
  let R (i : I) (x : V i) := if i=a then |q i x-p i x| else F i x
  have g (w : (i : I) → V i) : |hybrid S p q w-hybrid (insert a S) p q w| = ∏ i,R i (w i) := by
    let T := Finset.univ.erase a
    have fg : ∏ i ∈ T, G i (w i) = ∏ i ∈ T, F i (w i) := by
      apply Finset.prod_congr rfl; intro i hi; have ne := (Finset.mem_erase.mp hi).1
      simp [G,F,ne]
    have rf : ∏ i ∈ T, R i (w i) = ∏ i ∈ T, F i (w i) := by
      apply Finset.prod_congr rfl; intro i hi; simp [R,(Finset.mem_erase.mp hi).1]
    have non : 0 ≤ ∏ i ∈ T, F i (w i) := Finset.prod_nonneg fun i _ => by
      dsimp [F]
      split <;> first | apply p0 | apply q0
    change |(∏ i,F i (w i))-(∏ i,G i (w i))|=_
    rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ a),
      ←Finset.mul_prod_erase _ (fun i => G i (w i)) (Finset.mem_univ a),
      ←Finset.mul_prod_erase _ (fun i => R i (w i)) (Finset.mem_univ a)]
    change |F a (w a) * _ - G a (w a) * (∏ i ∈ T,G i (w i))| = R a (w a) * (∏ i ∈ T,R i (w i))
    rw [fg,rf,←sub_mul,abs_mul,abs_of_nonneg non]
    simp [F,G,R,ha]
  simp only [C185Poisson.tv,tsum_fintype,g,←Fintype.prod_sum]
  have simpR (i) : (∑ x,R i x) = if i=a then ∑ x,|q i x-p i x| else 1 := by
    by_cases hi : i=a
    · subst i; simp [R]
    · by_cases hs : i∈S <;> simp [R,F,hi,hs,p1,q1]
  simp_rw [simpR]
  simp
theorem replacement_sum (S : Finset I) (p q : (i : I) → V i → ℝ)
    (p0 : ∀ i x, 0 ≤ p i x) (q0 : ∀ i x, 0 ≤ q i x)
    (p1 : ∀ i, ∑ x, p i x = 1) (q1 : ∀ i, ∑ x, q i x = 1) :
    C185Poisson.tv (hybrid ∅ p q) (hybrid S p q) ≤ ∑ i ∈ S,C185Poisson.tv (q i) (p i) := by
  induction S using Finset.induction_on with
  | empty => simp [C185Poisson.tv]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    have t := C185Fine.finite_triangle (hybrid ∅ p q) (hybrid S p q) (hybrid (insert a S) p q)
    rw [switch S a ha p q p0 q0 p1 q1] at t
    linarith
end tensor
variable {N : ℕ}
private theorem group_norm (C : Finset (Column N)) (μ : Measure ℝ) [IsProbabilityMeasure μ] (s
  : ℝ) (j) :
    ∑ v, groupMass C μ s j v=1 := by
  have m : Measurable (groupWord C s j) := by
    apply Measurable.of_eval; intro e; unfold groupWord C185Square.code
    exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) measurable_const
      (Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) measurable_const
        measurable_const)
  simpa [groupMass] using sum_measureReal_preimage_singleton (μ := Measure.pi fun _ : Vert C j => μ)
    Finset.univ (f := groupWord C s j) (fun v _ => m (measurableSet_singleton v))
theorem physical_stub_cost (C : Finset (Column N)) (S : Finset (BlockID N)) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (s : ℝ) :
    C185Poisson.tv (fun v : BlockWords C => (grid N ν).real (box C Finset.univ s v))
      (law ((grid N ν).prod (grid N μ)) (fun z => assembleWords C S s (portion C Sᶜ
        (squareField N s z.1)) z.2)) ≤
      ∑ j ∈ S,C185Poisson.tv (groupMass C ν s j) (groupMass C μ s j) := by
  have t := replacement_sum S (groupMass C μ s) (groupMass C ν s)
    (fun _ _ => measureReal_nonneg) (fun _ _ => measureReal_nonneg) (group_norm C μ s)
      (group_norm C ν s)
  have eq := funext (stub_redraw C S μ ν s)
  rw [eq]
  have m : (fun v : BlockWords C => (grid N ν).real (box C Finset.univ s v)) = hybrid ∅
    (groupMass C μ s) (groupMass C ν s) := by
    funext v; simp [box_mass,hybrid]
  rw [m]; exact t
end C185Mix
