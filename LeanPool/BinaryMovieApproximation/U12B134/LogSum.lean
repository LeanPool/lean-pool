/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B105.NativeProxy

/-! Log-sum on reciprocal-support fluxes, including common zero cells.
The supporting affine functional can be summed on a count mixture without
postulating continuity of entropy at zero or exchanging signed infinities. -/

@[expose] public section
namespace U12B134
noncomputable section

open Classical Finset in
/-- One relative-entropy contribution `x log (x/y)`. -/
def relTerm (x y : ℝ) : ℝ := x*Real.log (x/y)

open Classical Finset in
/-- Linear form tangent to the relative-entropy term at positive `(A,B)`, and zero otherwise. -/
def logLine (A B x y : ℝ) : ℝ :=
  if 0<A ∧ 0<B then (Real.log (A/B)+1)*x-(A/B)*y else 0

open Classical Finset in
theorem rel_scale {k : ℝ} (x y : ℝ) :
    relTerm (k*x) (k*y)=k*relTerm x y := by
  by_cases h : k=0
  · simp [h,relTerm]
  · unfold relTerm
    rw [mul_div_mul_left _ _ h,mul_assoc]

open Classical Finset in
theorem line_at_self {A B : ℝ} (A0 : 0 ≤ A) (ab : 0 < A → 0 < B) :
    logLine A B A B = relTerm A B := by
  by_cases ap : 0 < A
  · have h : 0 < A ∧ 0 < B := ⟨ap, ab ap⟩
    simp only [logLine, ite_eq_left h, relTerm]
    rw [div_mul_cancel₀ _ (ab ap).ne']
    ring
  · have e : A = 0 := le_antisymm (le_of_not_gt ap) A0
    simp [e, logLine, relTerm]

open Classical Finset in
theorem positive_line_le {A B x y : ℝ} (ha : 0 < A) (hb : 0 < B) (x0 : 0 ≤ x) (y0 : 0 ≤ y)
    (supp : 0 < x → 0 < y) : (Real.log (A / B) + 1) * x - (A / B) * y ≤ relTerm x y := by
  by_cases hx : 0 < x
  · have hy := supp hx
    let r := (A / B) / (x / y)
    have r0 : 0 < r := div_pos (div_pos ha hb) (div_pos hx hy)
    have l := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos r0) hx.le
    have rL : Real.log r = Real.log (A / B) - Real.log (x / y) :=
      Real.log_div (div_pos ha hb).ne' (div_pos hx hy).ne'
    have rR : x * r = (A / B) * y := by dsimp only [r]; field_simp
    rw [rL, mul_sub, mul_sub, rR, mul_one] at l
    unfold relTerm
    linarith only [l]
  · have xz : x = 0 := le_antisymm (le_of_not_gt hx) x0
    have r := mul_nonneg (div_nonneg ha.le hb.le) y0
    rw [xz]; simp only [mul_zero, zero_sub, relTerm, zero_mul]
    linarith only [r]

open Classical Finset in
theorem line_le {A B x y : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (supp : 0 < x → 0 < y)
    (dom : 0 < x → 0 < A ∧ 0 < B) : logLine A B x y ≤ relTerm x y := by
  unfold logLine
  split
  · rename_i h
    exact positive_line_le h.1 h.2 x0 y0 supp
  · rename_i no
    have xz : x = 0 := le_antisymm (le_of_not_gt (fun hp => no (dom hp))) x0
    simp [xz, relTerm]

open Classical Finset in
theorem finite_log_sum {I : Type*} [Fintype I] (x y : I → ℝ) (x0 : ∀ i, 0 ≤ x i)
    (y0 : ∀ i, 0 ≤ y i) (supp : ∀ i, 0 < x i → 0 < y i) :
    relTerm (∑ i, x i) (∑ i, y i) ≤ ∑ i, relTerm (x i) (y i) := by
  let A := ∑ i, x i
  let B := ∑ i, y i
  have xa (i : I) : x i ≤ A := single_le_sum (fun z _ => x0 z) (mem_univ i)
  have yb (i : I) : y i ≤ B := single_le_sum (fun z _ => y0 z) (mem_univ i)
  have ap : 0 < A → 0 < B := by
    intro hp
    obtain ⟨i, _, hi⟩ := (sum_pos_iff_of_nonneg (fun i _ => x0 i)).mp hp
    exact (supp i hi).trans_le (yb i)
  have l (i : I) : logLine A B (x i) (y i) ≤ relTerm (x i) (y i) :=
    line_le (x0 i) (y0 i) (supp i) (fun h => ⟨h.trans_le (xa i), (supp i h).trans_le (yb i)⟩)
  have eq : (∑ i, logLine A B (x i) (y i)) = logLine A B A B := by
    by_cases h : 0 < A ∧ 0 < B
    · simp only [logLine, ite_eq_left h, sum_sub_distrib, ← mul_sum]
      rfl
    · simp [logLine, h]
  change relTerm A B ≤ _
  rw [← line_at_self (sum_nonneg (fun i _ => x0 i)) ap, ← eq]
  exact sum_le_sum (fun i _ => l i)

open Classical Finset in
/-- An exact countable mixture supports a summable lower affine proxy.
Only these linear terms, not arbitrary signed KL summands, are summed. -/
theorem count_log_line {x y : ℕ → ℝ} {A B : ℝ} (hx : HasSum x A) (hy : HasSum y B)
    (x0 : ∀ n, 0 ≤ x n) (y0 : ∀ n, 0 ≤ y n) (supp : ∀ n, 0 < x n → 0 < y n) :
    HasSum (fun n=>logLine A B (x n) (y n)) (relTerm A B) ∧
      (∀ n,logLine A B (x n) (y n)≤relTerm (x n) (y n)) := by
  have xa (n : ℕ) : x n≤A := by rw [←hx.tsum_eq]; exact hx.summable.le_tsum n (fun j _=>x0 j)
  have yb (n : ℕ) : y n≤B := by rw [←hy.tsum_eq]; exact hy.summable.le_tsum n (fun j _=>y0 j)
  constructor
  · by_cases a : 0<A
    · obtain ⟨n,hn⟩ : ∃ n,0<x n := by
        by_contra! h
        have e : x=(fun _=>0) := funext (fun k=>le_antisymm (h k) (x0 k))
        have eq := hx.tsum_eq
        rw [e,tsum_zero] at eq
        exact (ne_of_gt a) eq.symm
      have b := (supp n hn).trans_le (yb n)
      rw [←line_at_self a.le (fun _=>b)]
      have h : 0<A ∧ 0<B := ⟨a,b⟩
      simp only [logLine,ite_eq_left h]
      exact (hx.mul_left _).sub (hy.mul_left _)
    · have A0 : 0≤A := (x0 0).trans (xa 0)
      have az : A=0 := le_antisymm (le_of_not_gt a) A0
      simp [logLine,relTerm,az]
  · intro n
    exact line_le (x0 n) (y0 n) (supp n)
      (fun hp=>⟨hp.trans_le (xa n),(supp n hp).trans_le (yb n)⟩)

end
end U12B134
