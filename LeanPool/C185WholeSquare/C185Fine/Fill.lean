/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Fine.Orders

/-!
# Refilling ternary observations

Kernels that redistribute ordinary cells while preserving the rare labels.
-/

@[expose] public section

noncomputable section
open Finset Filter
open scoped Topology
namespace C185Fine

/-- Literal ternary cells on m observed edges; the three letters may be coded
0 (inactive), 1 and 2 (the two strict comparisons). -/
abbrev Cell (m : ℕ) := Fin m → Fin 3
variable {X : Type*} [Fintype X] [DecidableEq X]
variable (O : X → Prop) [DecidablePred O]
/-- The subtype of cells outside the ordinary class. -/
abbrev Rare := {x : X // ¬ O x}
/-- The subtype of cells in the ordinary class. -/
abbrev Ord := {x : X // O x}
/-- Total probability mass in the ordinary class of cells. -/
def mass (p : X → ℝ) := ∑ x : Ord O, p x
/-- Restrict the fine-cell mass to its rare labels. -/
def rare (p : X → ℝ) (x : Rare O) := p x

/-- Return a rare label's exact cell or draw from the reference's ordinary conditional law. -/
def kernel (p : X → ℝ) (c : Option (Rare O)) (x : X) : ℝ :=
  match c with
  | none => if O x then p x / mass O p else 0
  | some i => if x = i.val then 1 else 0

/-- Use the target's rare masses and rescale the reference to the target's ordinary mass. -/
def lifted (p q : X → ℝ) (x : X) := if O x then mass O q / mass O p * p x else q x

omit [DecidableEq X] in
private theorem split_sum (p : X → ℝ) : mass O p + C185Poisson.q (rare O p) = ∑ x, p x :=
  Fintype.sum_subtype_add_sum_subtype O p

theorem kernel_stochastic (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hP : 0 < mass O p) (c) :
    (∀ x, 0 ≤ kernel O p c x) ∧ ∑ x, kernel O p c x = 1 := by
  cases c with
  | none =>
    refine ⟨fun x => by by_cases h : O x <;> simp [kernel,h,div_nonneg (hp x) hP.le], ?_⟩
    rw [← Fintype.sum_subtype_add_sum_subtype O]
    have ho (i : Ord O) : O i := i.property
    have hr (i : Rare O) : ¬ O i := i.property
    simp only [kernel,ho,hr,ite_true,ite_false,sum_const_zero,add_zero,← sum_div]
    exact div_self hP.ne'
  | some i => exact ⟨fun x => by simp only [kernel]; split <;> norm_num,by simp [kernel]⟩

theorem kernel_action (p q : X → ℝ) (nq : ∑ x, q x = 1) (x : X) :
    (∑ c, C185Poisson.wt (rare O q) c * kernel O p c x) = lifted O p q x := by
  have hm := split_sum O q
  rw [nq] at hm
  have hn : 1-C185Poisson.q (rare O q) = mass O q := by linarith
  rw [Fintype.sum_option]
  by_cases hx : O x
  · have h (i : Rare O) : x ≠ i.val := by intro e; exact i.property (e ▸ hx)
    simp [C185Poisson.wt,kernel,lifted,hx,h,hn]; ring
  · let i : Rare O := ⟨x,hx⟩
    have he (j : Rare O) : x = j.val ↔ j = i := by
      constructor
      · intro h; exact Subtype.ext h.symm
      · rintro rfl; rfl
    simp [C185Poisson.wt,kernel,lifted,hx,he,rare,i]

/-- The joint channel conditions ordinary marks independently, without
reading an alternative parameter.  Its input is the ordered collapsed string. -/
def fill (p : X → ℝ) {n : ℕ} (c : Fin n → Option (Rare O)) (w : Fin n → X) : ℝ :=
  ∏ j, kernel O p (c j) (w j)

theorem fill_stochastic (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hP : 0 < mass O p)
    {n : ℕ} (c : Fin n → Option (Rare O)) :
    (∀ w, 0 ≤ fill O p c w) ∧ ∑ w, fill O p c w = 1 := by
  refine ⟨fun _ => prod_nonneg fun j _ => (kernel_stochastic O p hp hP (c j)).1 _,?_⟩
  have h := prod_univ_sum (fun _ : Fin n => (univ : Finset X)) (fun j x => kernel O p (c j) x)
  simpa [fill,(kernel_stochastic O p hp hP _).2] using h.symm

theorem fill_action (p q : X → ℝ) (nq : ∑ x, q x = 1) {n : ℕ} (w : Fin n → X) :
    (∑ c, word n (C185Poisson.wt (rare O q)) c * fill O p c w) = word n (lifted O p q) w := by
  have h := prod_univ_sum (fun _ : Fin n => (univ : Finset (Option (Rare O))))
    (fun j c => C185Poisson.wt (rare O q) c * kernel O p c (w j))
  simpa [word,fill,prod_mul_distrib,kernel_action O p q nq] using h.symm

omit [DecidableEq X] in
theorem reference_exact (p : X → ℝ) (hP : 0 < mass O p) : lifted O p p = p := by
  funext x; simp [lifted,div_self hP.ne']

omit [DecidableEq X] in
theorem lifted_law (p q : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hP : 0 < mass O p) (nq : ∑ x, q x = 1) :
    (∀ x, 0 ≤ lifted O p q x) ∧ ∑ x, lifted O p q x = 1 := by
  have hQ : 0 ≤ mass O q := sum_nonneg fun x _ => hq x
  refine ⟨?_, ?_⟩
  · intro x
    unfold lifted
    split
    · exact mul_nonneg (div_nonneg hQ hP.le) (hp x)
    · exact hq x
  · rw [← Fintype.sum_subtype_add_sum_subtype O]
    have ho (i : Ord O) : O i := i.property
    have hr (i : Rare O) : ¬ O i := i.property
    simp only [lifted,ho,hr,ite_true,ite_false,← mul_sum]
    change mass O q / mass O p * mass O p + C185Poisson.q (rare O q) = 1
    rw [div_mul_cancel₀ _ hP.ne']
    have h := split_sum O q
    rw [nq] at h
    exact h

omit [DecidableEq X] in
/-- Exact normalization control even when some ordinary cells have zero mass:
the normalized cost is at most sqrt(Qordinary/Pordinary) times the raw cost. -/
theorem normalized_cost_le (p q : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hP : 0 < mass O p) :
    hsq (lifted O p q) q ≤ Real.sqrt (mass O q / mass O p) * ∑ x : Ord O, cost (p x) (q x) := by
  let z := Real.sqrt (mass O q / mass O p)
  have hQ : 0 ≤ mass O q := sum_nonneg fun x _ => hq x
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hzsq : z^2 = mass O q / mass O p := Real.sq_sqrt (div_nonneg hQ hP.le)
  have hmass : mass O q = z^2 * mass O p := by rw [hzsq]; field_simp
  have hstep (i : Ord O) :
      cost (lifted O p q i) (q i) = z*cost (p i) (q i) + (z^2-z)*p i + (1-z)*q i := by
    simp only [lifted,i.property,↓reduceIte,cost,← hzsq,
      Real.sqrt_mul (sq_nonneg z),Real.sqrt_sq hz]
    nlinarith [Real.sq_sqrt (hp i),Real.sq_sqrt (hq i),
      mul_left_comm (z^2-z) (Real.sqrt (p i)) (Real.sqrt (p i)),
      mul_nonneg hz (Real.sqrt_nonneg (p i))]
  rw [hsq,← Fintype.sum_subtype_add_sum_subtype O]
  simp only [hstep,sum_add_distrib,← mul_sum]
  have zeroRare : (∑ i : Rare O, cost (lifted O p q i) (q i)) = 0 := by
    apply sum_eq_zero; intro i _; simp [cost,lifted,i.property]
  rw [zeroRare,add_zero]
  change _ + (z^2-z)*mass O p + (1-z)*mass O q ≤ z*_
  rw [hmass]
  nlinarith [mul_nonneg (mul_nonneg hz (sq_nonneg (z-1))) hP.le]

end C185Fine
