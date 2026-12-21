/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B158.GeoKernel

/-! The geometric two-ended kernel is dominated by the actual forward
selected native duration density, with the true entrance and exit
weights. This is the finite spectral shape seam, not a KL assertion. -/

@[expose] public section
namespace U12B158
open A62U12.Flow A62U12.Ideal A62U12.Path Matrix Set Filter MeasureTheory
open scoped Matrix Matrix.Norms.Operator Topology
noncomputable section


variable {B E : Type*} [Fintype B] [DecidableEq B] [Fintype E] (P : Passage B E)

/-- Total accepted exit weight at a state, summed over exit labels. -/
def exitWeight (a : B → E → ℝ) (j : B) : ℝ :=
  ∑ e, P.out j e * a j e

/-- Geometric mean of initial mass and accepted exit weight at a state. -/
def pairedWeight (a : B → E → ℝ) (i : B) : ℝ :=
  Real.sqrt (P.a i) * Real.sqrt (exitWeight P a i)

/-- Quadratic form of the symmetrized killed propagator against the boundary weights. -/
def rootDensity (w : B → ℝ) (t : ℝ) : ℝ :=
  ∑ i,∑ j,w i*propM (killedRoot P) t i j*w j

omit [DecidableEq B] in
theorem exitWeight_nonneg (a : B → E → ℝ) (a0 : ∀ i e, 0 ≤ a i e) (j : B) :
    0 ≤ exitWeight P a j :=
  Finset.sum_nonneg fun e _ => mul_nonneg (P.out0 j e) (a0 j e)

theorem forward_density_exact (a : B → E → ℝ) (t : ℝ) :
    successDensity P a t = ∑ i, ∑ j, P.a i * propM (killedQ P) t i j * exitWeight P a j := by
  let u (i j : B) := P.a i * propM (killedQ P) t i j
  change (∑ j, ∑ e, (∑ i, u i j) * P.out j e * a j e) = _
  calc
    _ = ∑ j, (∑ i, u i j) * exitWeight P a j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [exitWeight, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => by ring
    _ = _ := by
      simp only [Finset.sum_mul]
      exact Finset.sum_comm

theorem rootDensity_nonneg (w : B → ℝ) (w0 : ∀ i, 0 ≤ w i) {t : ℝ} (t0 : 0 ≤ t) :
    0≤rootDensity P w t :=
  Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>
    mul_nonneg (mul_nonneg (w0 i) (killed_root_semigroup P t0 i j).1) (w0 j)

theorem root_density_domination (a : B → E → ℝ) (a0 : ∀ i e, 0 ≤ a i e)
    (w : B → ℝ) (w0 : ∀ i, 0 ≤ w i) (wle : ∀ i, w i ≤ pairedWeight P a i)
    {t : ℝ} (t0 : 0 ≤ t) :
    rootDensity P w t≤successDensity P a t := by
  let F (p : B×B) : ℝ := P.a p.1*propM (killedQ P) t p.1 p.2*exitWeight P a p.2
  have f0 (p : B×B) : 0≤F p :=
    mul_nonneg (mul_nonneg (P.a0 _) (killed_kernel_nonneg P t0 ..)) (exitWeight_nonneg P a a0 _)
  have wp (i : B) : 0≤pairedWeight P a i := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have bound (i j : B) :
      w i*propM (killedRoot P) t i j*w j≤Real.sqrt (F (i,j))*Real.sqrt (F (j,i)) := by
    obtain ⟨c0,c⟩ := killed_root_semigroup P t0 i j
    have e := mul_le_mul (mul_le_mul (wle i) c c0 (wp i)) (wle j) (w0 j)
      (mul_nonneg (wp i) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    refine e.trans_eq ?_
    simp only [F,pairedWeight]
    rw [Real.sqrt_mul (mul_nonneg (P.a0 i) (killed_kernel_nonneg P t0 i j)),
      Real.sqrt_mul (mul_nonneg (P.a0 j) (killed_kernel_nonneg P t0 j i)),
      Real.sqrt_mul (P.a0 i),Real.sqrt_mul (P.a0 j)]
    ring
  have total : (∑ p : B×B,F p)=successDensity P a t := by
    rw [forward_density_exact P a,Fintype.sum_prod_type]
  have rev : (∑ p : B×B,F p.swap)=successDensity P a t := by
    rw [Fintype.sum_prod_type,forward_density_exact P a]
    exact Finset.sum_comm
  unfold rootDensity
  calc
    _≤∑ i,∑ j,Real.sqrt (F (i,j))*Real.sqrt (F (j,i)) :=
      Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>bound i j
    _=∑ p : B×B,Real.sqrt (F p)*Real.sqrt (F p.swap) := by rw [Fintype.sum_prod_type]; rfl
    _≤Real.sqrt (∑ p : B×B,F p)*Real.sqrt (∑ p : B×B,F p.swap) :=
      Real.sum_sqrt_mul_sqrt_le _ f0 (fun p=>f0 p.swap)
    _=_ := by
      rw [total,rev,←pow_two,Real.sq_sqrt]
      rw [←total]
      exact Finset.sum_nonneg (fun p _=>f0 p)

end
end U12B158
