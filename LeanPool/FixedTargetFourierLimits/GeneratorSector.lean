/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FixedTargetFourierLimits.FlowSector
public import LeanPool.FixedTargetFourierLimits.Cemetery

/-! Generator Sector for the selected C153 scope. -/

@[expose] public section

noncomputable section
open Matrix Finset
open scoped BigOperators ComplexConjugate

namespace C153.GeneratorSector
open C153.Cemetery C153.FlowCycles C153.FlowSector
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The off-diagonal transition rate from `j` to `i` multiplied by the source weight `ρ j`. -/
def flux (H : Matrix α α ℝ) (ρ : α → ℝ) (i j : α) : ℝ :=
  if i = j then 0 else H i j * ρ j

omit [Fintype α] in
theorem flux_nonneg (H : Matrix α α ℝ) (ρ : α → ℝ)
    (hoff : ∀ i j, i ≠ j → 0 ≤ H i j) (hρ : ∀ i, 0 ≤ ρ i) :
    ∀ i j, 0 ≤ flux H ρ i j := by
  intro i j
  by_cases h : i = j
  · simp [flux,h]
  · simp only [flux,h,ite_false]
    exact mul_nonneg (hoff i j h) (hρ j)

omit [Fintype α] in
theorem flux_diag (H : Matrix α α ℝ) (ρ : α → ℝ) :
    ∀ i, flux H ρ i i = 0 := by intro i; simp [flux]

omit [Fintype α] in
theorem flux_eq_sub (H : Matrix α α ℝ) (ρ : α → ℝ) (i j : α) :
    flux H ρ i j = H i j * ρ j - if i = j then H i j * ρ j else 0 := by
  by_cases h : i = j <;> simp [flux,h]

theorem flux_balance (H : Matrix α α ℝ) (ρ : α → ℝ)
    (hcol : ∀ j, ∑ i, H i j = 0)
    (hstat : H.mulVec ρ = 0) : Balanced (flux H ρ) := by
  intro j
  have hout : (∑ i, flux H ρ i j) = -(H j j * ρ j) := by
    simp_rw [flux_eq_sub]
    simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, hcol, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, zero_sub]
  have hin : (∑ i, flux H ρ j i) = -(H j j * ρ j) := by
    simp_rw [flux_eq_sub]
    have hs : (∑ i, H j i * ρ i) = 0 := by
      simpa [Matrix.mulVec_apply_eq_sum] using congrFun hstat j
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, hs, zero_sub]
  exact hout.trans hin.symm

theorem quadratic_flux_eq_sum (H : Matrix α α ℝ) (ρ : α → ℝ)
    (f : α → ℂ) :
    quadratic (flux H ρ) f =
      ∑ i, ∑ j, ((H i j * ρ j : ℝ) : ℂ) *
        (star (f j) * (f i - f j)) := by
  unfold quadratic
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j
  · subst j
    simp [flux]
  · simp [flux,hij]

theorem quadratic_flux_eq_backward (H : Matrix α α ℝ) (ρ : α → ℝ)
    (hcol : ∀ j, ∑ i, H i j = 0) (f : α → ℂ) :
    quadratic (flux H ρ) f =
      ∑ j, (ρ j : ℂ) * star (f j) *
        (complexify H).transpose.mulVec f j := by
  rw [quadratic_flux_eq_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Complex.ofReal_mul, Matrix.mulVec_apply_eq_sum,
    Matrix.transpose_apply, complexify]
  have hc : (∑ i, (H i j : ℂ)) = 0 := by
    rw [← Complex.ofReal_sum, hcol]
    rfl
  have hfirst : (∑ x, (H x j : ℂ) * (ρ j : ℂ) * star (f j) * f x) =
      (ρ j : ℂ) * star (f j) * ∑ x, (H x j : ℂ) * f x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hsecond : (∑ x, (ρ j : ℂ) * star (f j) * (H x j : ℂ) * f j) = 0 := by
    calc
      _ = ((ρ j : ℂ) * star (f j) * f j) * ∑ x, (H x j : ℂ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = 0 := by rw [hc, mul_zero]
  calc
    _ = (∑ x, (H x j : ℂ) * (ρ j : ℂ) * star (f j) * f x) -
        (∑ x, (ρ j : ℂ) * star (f j) * (H x j : ℂ) * f j) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by rw [hfirst, hsecond, sub_zero]

omit [DecidableEq α] in
/-- A positive stationary cemetery gives a rate-independent backward
sector estimate on the original eigenpair, with an arbitrary positive shift. -/
theorem backward_sector_shift (G : Matrix α α ℝ)
    (hoff : ∀ i j, i ≠ j → 0 ≤ G i j)
    (hcol : ∀ j, ∑ i, G i j = 0)
    (δ : ℝ) (hδ : 0 < δ)
    (f : α → ℂ) (hf : f ≠ 0) (lam : ℂ)
    (heig : (complexify G).transpose.mulVec f = lam • f) :
    |lam.im| ≤ (Fintype.card α + 1 : ℝ) * (δ - lam.re) := by
  classical
  obtain ⟨π,hπ,hb⟩ := exists_positive_residual G hoff hcol δ hδ
  let H := cemetery G δ (residual G δ π)
  let ρ := augmentedWeight π
  let ff := extendZero f
  let F := flux H ρ
  have hHcol : ∀ j, ∑ i, H i j = 0 :=
    cemetery_column_sum G hcol δ (residual G δ π)
  have hHstat : H.mulVec ρ = 0 := cemetery_stationary G hcol δ π
  have hHoff : ∀ i j, i ≠ j → 0 ≤ H i j :=
    cemetery_offdiag_nonneg G hoff δ hδ.le (residual G δ π)
      (fun i => (hb i).le)
  have hρ : ∀ i, 0 ≤ ρ i := fun i => (augmentedWeight_pos π hπ i).le
  have hF : ∀ i j, 0 ≤ F i j := flux_nonneg H ρ hHoff hρ
  have hbal : Balanced F := flux_balance H ρ hHcol hHstat
  have hdiag : ∀ i, F i i = 0 := flux_diag H ρ
  have hQ := balanced_flow_sector F hF hbal hdiag ff
  have hQeq : quadratic F ff =
      (lam - (δ : ℂ)) * (weightedNorm π f : ℂ) := by
    rw [quadratic_flux_eq_backward H ρ hHcol ff]
    exact cemetery_rayleigh_backward G δ (residual G δ π) π f lam heig
  have hS : 0 < weightedNorm π f := weightedNorm_pos π hπ f hf
  rw [hQeq] at hQ
  have him : ((lam - (δ : ℂ)) * (weightedNorm π f : ℂ)).im =
      lam.im * weightedNorm π f := by
    simp [Complex.mul_im]
  have hre : ((lam - (δ : ℂ)) * (weightedNorm π f : ℂ)).re =
      (lam.re - δ) * weightedNorm π f := by
    simp [Complex.mul_re]
  rw [him,hre,abs_mul,abs_of_pos hS] at hQ
  rw [cemetery_card (α := α)] at hQ
  simp only [Nat.cast_add, Nat.cast_one] at hQ
  have hmul : |lam.im| * weightedNorm π f ≤
      ((Fintype.card α + 1 : ℝ) * (δ-lam.re)) * weightedNorm π f := by
    nlinarith [hQ]
  exact (mul_le_mul_iff_of_pos_right hS).mp hmul

omit [DecidableEq α] in
/-- Uniform spectral sector for every finite conservative Metzler generator,
including reducible generators and zero eigenvalues. -/
theorem backward_sector (G : Matrix α α ℝ)
    (hoff : ∀ i j, i ≠ j → 0 ≤ G i j)
    (hcol : ∀ j, ∑ i, G i j = 0)
    (f : α → ℂ) (hf : f ≠ 0) (lam : ℂ)
    (heig : (complexify G).transpose.mulVec f = lam • f) :
    |lam.im| ≤ (Fintype.card α + 1 : ℝ) * (-lam.re) := by
  let N : ℝ := Fintype.card α + 1
  have hN : 0 < N := by dsimp [N]; positivity
  change |lam.im| ≤ N * (-lam.re)
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ : ℝ := ε / N
  have hδ : 0 < δ := div_pos hε hN
  have h := backward_sector_shift G hoff hcol δ hδ f hf lam heig
  change |lam.im| ≤ N * (δ - lam.re) at h
  have hδN : N * δ = ε := by
    dsimp [δ]
    field_simp
  nlinarith

/-- The same bound for every complex root of the original generator's
characteristic polynomial. -/
theorem characteristic_root_sector (G : Matrix α α ℝ)
    (hoff : ∀ i j, i ≠ j → 0 ≤ G i j)
    (hcol : ∀ j, ∑ i, G i j = 0)
    (lam : ℂ) (hroot : (complexify G).charpoly.IsRoot lam) :
    |lam.im| ≤ (Fintype.card α + 1 : ℝ) * (-lam.re) := by
  let A := complexify G
  have hrootT : A.transpose.charpoly.IsRoot lam := by
    rw [Matrix.charpoly_transpose]
    exact hroot
  have hdet : (Matrix.scalar α lam - A.transpose).det = 0 := by
    rw [← Matrix.eval_charpoly]
    exact hrootT
  obtain ⟨f,hf,hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have heig : A.transpose.mulVec f = lam • f := by
    have hm := hmul
    simp only [Matrix.sub_mulVec] at hm
    have hs : (Matrix.scalar α lam).mulVec f = lam • f := by
      funext i
      simp [Matrix.scalar_apply, Matrix.mulVec_diagonal, Pi.smul_apply]
    rw [hs] at hm
    exact (sub_eq_zero.mp hm).symm
  exact backward_sector G hoff hcol f hf lam heig


end C153.GeneratorSector
