/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.JObservation
public import LeanPool.BinaryMovieApproximation.A62U12.BPooling

/-! Lift the actual integer fiber identity to conditional density values at
an entire prescribed list of B visits. No smoothing of exact equalities. -/

@[expose] public section
noncomputable section
namespace A62U12
/-- Boolean observation of row `r`: true exactly when its stencil sign is negative. -/
def rowBit {k : ℕ} (D : Finset (ℤ × Fin k)) (z : D → Bool) (r : ℤ) : Bool :=
  decide (rowSign D z r = -1)
theorem bitSign_rowBit {k : ℕ} (D : Finset (ℤ × Fin k)) (z : D → Bool) (r : ℤ) :
    bitSign (rowBit D z r) = rowSign D z r := by
  have h := rowSign_sq D z r
  have hh : (rowSign D z r-1)*(rowSign D z r+1)=0 := by linarith only [h]
  rcases mul_eq_zero.mp hh with ha|ha
  · have he : rowSign D z r=1 := by omega
    simp [rowBit,bitSign,he]
  · have he : rowSign D z r= -1 := by omega
    simp [rowBit,bitSign,he]

theorem uniform_row_assignment {k : ℕ} (S A : Finset ℤ) (hA : A.card < 2 * k)
    (D : Finset (ℤ × Fin k))
    (hd : ∀ r ∈ S, ∀ j : Fin k, (leftSite r j,j) ∈ D ∧ (rightSite r j,j) ∈ D)
    (w : (D → Bool) → ℤ)
    (hw : ∀ z z', (∀ q : D, q.val.1 ∈ A → z q = z' q) → w z = w z')
    (b : S → Bool) :
    (2:ℤ)^S.card * (∑ z, if (fun r : S => rowBit D z r) = b then w z else 0)
    = ∑ z, w z := by
  classical
  let bb : ℤ → Bool := fun r => if h : r ∈ S then b ⟨r,h⟩ else false
  have hh := observation_fiber_uniform S A hA D hd w hw bb
  have hi : Function.Injective bitSign := by intro x y; cases x <;> cases y <;> decide
  have he (z : D → Bool) : (∀ r ∈ S, rowSign D z r = bitSign (bb r)) ↔
      (fun r : S => rowBit D z r) = b := by
    constructor
    · intro h; funext r; apply hi
      simpa [bitSign_rowBit,bb,r.property] using h r r.property
    · intro h r hr; have he := congrFun h ⟨r,hr⟩
      rw [← bitSign_rowBit,show bb r = b ⟨r,hr⟩ by simp [bb,hr],he]
  simpa only [he] using hh

theorem emission_fiber_sum {X I : Type*} [Fintype X] [Fintype I]
    (out : X → I → Bool) (w : X → ℝ) (c : ℝ) (f : I → Bool → ℝ)
    (h : ∀ b : I → Bool, ∑ z, (if out z=b then w z else 0) = c) :
    (∑ z, w z * (∏ i, f i (out z i))) = c * ∏ i, ∑ e, f i e := by
  classical
  calc
    _ = ∑ z, ∑ b : I → Bool, (if out z=b then w z else 0)*(∏ i, f i (b i)) := by
      apply Finset.sum_congr rfl; intro z _; simp [ite_mul]
    _ = ∑ b : I → Bool, c*(∏ i, f i (b i)) := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b _; rw [← Finset.sum_mul,h]
    _ = _ := by rw [← Finset.mul_sum,← Fintype.prod_sum]

theorem stencil_exp_emissions {k : ℕ} (S A : Finset ℤ) (hA : A.card < 2 * k)
    (D : Finset (ℤ × Fin k))
    (hd : ∀ r ∈ S, ∀ j : Fin k, (leftSite r j,j) ∈ D ∧ (rightSite r j,j) ∈ D)
    (w : (D → Bool) → ℤ)
    (hw : ∀ z z', (∀ q : D, q.val.1 ∈ A → z q = z' q) → w z = w z')
    (f : Bool → ℝ → ℝ) (pool : ∀ t, (∑ e, f e t) = 2*Real.exp (-t))
    (t : S → ℝ) :
    (∑ z, (w z:ℝ) * ∏ i : S, f (rowBit D z i) (t i)) =
    (∑ z, (w z:ℝ)) * ∏ i : S, Real.exp (-(t i)) := by
  classical
  let c : ℝ := (∑ z, (w z:ℝ))/(2:ℝ)^S.card
  have hu (b : S → Bool) : ∑ z, (if (fun i : S => rowBit D z i) = b then (w z:ℝ) else 0) = c := by
    apply (eq_div_iff (by positivity)).mpr
    rw [mul_comm]; exact_mod_cast uniform_row_assignment S A hA D hd w hw b
  rw [emission_fiber_sum (fun z (i : S) => rowBit D z i) (fun z => (w z:ℝ)) c (fun i e => f e (t
    i)) hu]
  simp only [pool,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_coe,c]
  field_simp
end A62U12
