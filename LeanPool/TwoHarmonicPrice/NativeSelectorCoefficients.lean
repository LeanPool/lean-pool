/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSelectorBlock
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Smooth coefficient lifts for Appendix B's finite torus selector -/

@[expose] public section

noncomputable section

open Function Matrix MeasureTheory
open scoped ContDiff

namespace C201.AppendixB.Selector

/-- The smoothed strip indicators and the normalized densities of the padded
cells are indexed by the same finite type. The selector period is one. -/
structure SelectorData (ι n : Type*) [Fintype ι] [Fintype n] where
  /-- Gives the positive mixture weight of a padded cell. -/
  weight : ι → ℝ
  /-- Gives a smooth periodic partition-of-unity function for each cell. -/
  patch : ι → ℝ → ℝ
  /-- Gives the positive horizontal density of each cell. -/
  rho : ι → (n → ℝ) → ℝ
  /-- Gives the positive definite horizontal mobility numerator for each cell. -/
  A : ι → Matrix n n ℝ
  /-- Gives the constant horizontal flux vector for each cell. -/
  J : ι → n → ℝ
  /-- Gives the positive diffusivity numerator on the selector axis. -/
  gamma : ℝ
  weight_pos : ∀ i, 0 < weight i
  weight_sum : ∑ i, weight i = 1
  patch_nonneg : ∀ i s, 0 ≤ patch i s
  patch_sum : ∀ s, ∑ i, patch i s = 1
  patch_periodic : ∀ i, Periodic (patch i) 1
  patch_smooth : ∀ i, ContDiff ℝ ∞ (patch i)
  patch_mean_pos : ∀ i, 0 < ∫ s in 0..1, patch i s
  rho_pos : ∀ i y, 0 < rho i y
  rho_smooth : ∀ i, ContDiff ℝ ∞ (rho i)
  A_posDef : ∀ i, (A i).PosDef
  gamma_pos : 0 < gamma

namespace SelectorData

variable {ι n : Type*} [Fintype ι] [Fintype n] (D : SelectorData ι n)

/-- Each patch has mean `d_i`; this rescaling gives exactly weight `λ_i`
to the associated component in the full stationary density. -/
def c (i : ι) (s : ℝ) : ℝ :=
  (D.weight i / (∫ t in 0..1, D.patch i t)) * D.patch i s

/-- Density on the lift of the horizontal torus times the selector circle. -/
def density (x : (n → ℝ) × ℝ) : ℝ :=
  ∑ i, D.c i x.2 * D.rho i x.1

/-- The actual mobility, including the added positive selector block. -/
def mobility (x : (n → ℝ) × ℝ) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ :=
  (D.density x)⁻¹ • selectorBlock (mixedMatrix (fun i ↦ D.c i x.2) D.A) D.gamma

/-- The actual current velocity, with zero selector component. -/
def current (x : (n → ℝ) × ℝ) : n ⊕ Unit → ℝ :=
  (D.density x)⁻¹ • selectorFlux (mixedFlux (fun i ↦ D.c i x.2) D.J)

theorem c_nonneg (i : ι) (s : ℝ) : 0 ≤ D.c i s :=
  mul_nonneg (div_nonneg (D.weight_pos i).le (D.patch_mean_pos i).le) (D.patch_nonneg i s)

private theorem exists_pos_patch (s : ℝ) : ∃ i, 0 < D.patch i s := by
  have hs : 0 < ∑ i, D.patch i s := by rw [D.patch_sum]; exact zero_lt_one
  obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ ↦ D.patch_nonneg i s)).1 hs
  exact ⟨i, hi⟩

theorem c_sum_pos (s : ℝ) : 0 < ∑ i, D.c i s := by
  obtain ⟨i, hi⟩ := D.exists_pos_patch s
  exact
    (Finset.sum_pos_iff_of_nonneg (fun i _ ↦ D.c_nonneg i s)).2
      ⟨i, Finset.mem_univ _, mul_pos (div_pos (D.weight_pos i) (D.patch_mean_pos i)) hi⟩

theorem c_smooth (i : ι) : ContDiff ℝ ∞ (D.c i) :=
  contDiff_const.mul (D.patch_smooth i)

theorem c_integral (i : ι) : (∫ s in 0..1, D.c i s) = D.weight i := by
  unfold c
  rw [intervalIntegral.integral_const_mul, div_mul_cancel₀ _ (D.patch_mean_pos i).ne']

theorem density_pos (x : (n → ℝ) × ℝ) : 0 < D.density x := by
  obtain ⟨i, hi, hci⟩ :=
    (Finset.sum_pos_iff_of_nonneg (fun i _ ↦ D.c_nonneg i x.2)).1 (D.c_sum_pos x.2)
  exact
    (Finset.sum_pos_iff_of_nonneg
          (fun j _ ↦ mul_nonneg (D.c_nonneg j x.2) (D.rho_pos j x.1).le)).2
      ⟨i, hi, mul_pos hci (D.rho_pos i x.1)⟩

theorem mobility_posDef (x : (n → ℝ) × ℝ) : (D.mobility x).PosDef :=
  (selectorBlock_posDef
        (mixedMatrix_posDef D.A (fun i ↦ D.c_nonneg i x.2) (D.c_sum_pos x.2) D.A_posDef)
        D.gamma_pos).smul
    (inv_pos.mpr (D.density_pos x))

theorem density_smooth : ContDiff ℝ ∞ D.density := by
  apply ContDiff.sum
  intro i _
  exact ((D.c_smooth i).comp contDiff_snd).mul ((D.rho_smooth i).comp contDiff_fst)

private theorem densityInv_smooth : ContDiff ℝ ∞ (fun x ↦ (D.density x)⁻¹) :=
  D.density_smooth.inv (fun x ↦ (D.density_pos x).ne')

theorem mobility_smooth (i j : n ⊕ Unit) : ContDiff ℝ ∞ (fun x => D.mobility x i j) := by
  cases i <;> cases j
  · simp only [mobility, selectorBlock, Matrix.fromBlocks_apply₁₁, Matrix.smul_apply,
      mixedMatrix, Matrix.sum_apply, smul_eq_mul]
    refine D.densityInv_smooth.mul ?_
    exact ContDiff.sum (fun k _ ↦ ((D.c_smooth k).comp contDiff_snd).mul contDiff_const)
  · simpa only [mobility, selectorBlock, Matrix.fromBlocks_apply₁₂, Matrix.smul_apply,
      Matrix.zero_apply, smul_eq_mul, mul_zero] using
      (contDiff_const : ContDiff ℝ ∞ (fun _ : (n → ℝ) × ℝ ↦ (0 : ℝ)))
  · simpa only [mobility, selectorBlock, Matrix.fromBlocks_apply₂₁, Matrix.smul_apply,
      Matrix.zero_apply, smul_eq_mul, mul_zero] using
      (contDiff_const : ContDiff ℝ ∞ (fun _ : (n → ℝ) × ℝ ↦ (0 : ℝ)))
  · exact D.densityInv_smooth.mul contDiff_const

theorem current_smooth : ContDiff ℝ ∞ D.current := by
  refine contDiff_pi.mpr (fun i ↦ ?_)
  cases i
  · simp only [current, selectorFlux, mixedFlux, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Sum.elim_inl]
    refine D.densityInv_smooth.mul ?_
    exact ContDiff.sum (fun k _ ↦ ((D.c_smooth k).comp contDiff_snd).mul contDiff_const)
  · simpa [current, selectorFlux] using
      (contDiff_const : ContDiff ℝ ∞ (fun _ : (n → ℝ) × ℝ ↦ (0 : ℝ)))

theorem density_mul_mobility (x : (n → ℝ) × ℝ) :
    D.density x • D.mobility x =
      selectorBlock (mixedMatrix (fun i ↦ D.c i x.2) D.A) D.gamma :=
  by rw [mobility, smul_smul, mul_inv_cancel₀ (D.density_pos x).ne', one_smul]

theorem density_mul_current (x : (n → ℝ) × ℝ) :
    D.density x • D.current x = selectorFlux (mixedFlux (fun i ↦ D.c i x.2) D.J) := by
  rw [current, smul_smul, mul_inv_cancel₀ (D.density_pos x).ne', one_smul]

/-- The lifted coefficients are periodic in the genuine selector circle. -/
theorem selector_periodic (y : n → ℝ) :
    Periodic (fun s ↦ D.density (y, s)) 1 ∧
      Periodic (fun s ↦ D.mobility (y, s)) 1 ∧ Periodic (fun s ↦ D.current (y, s)) 1 := by
  have hc (i : ι) (s : ℝ) : D.c i (s + 1) = D.c i s := by simp only [c, D.patch_periodic i s]
  refine ⟨fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_⟩ <;> simp only [density, mobility, current, hc]

variable [DecidableEq n]

/-- Periodicity along each padded horizontal coordinate is inherited from the
input density. The same translations fix the mobility and current. -/
theorem horizontal_periodic (L : n → ℝ)
    (hρ : ∀ i y j, D.rho i (y + Pi.single j (L j)) = D.rho i y) (y : n → ℝ) (s : ℝ) (j : n) :
    D.density (y + Pi.single j (L j), s) = D.density (y, s) ∧
      D.mobility (y + Pi.single j (L j), s) = D.mobility (y, s) ∧
        D.current (y + Pi.single j (L j), s) = D.current (y, s) :=
  by simp [density, mobility, current, hρ]

/-- The coordinate divergence of the actual density times current on the
lift, using the actual derivative in every horizontal and selector direction. -/
def fluxDivergence (x : (n → ℝ) × ℝ) : ℝ :=
  (∑ j : n,
      deriv
        (fun t : ℝ ↦
          (D.density (x.1 + Pi.single j t, x.2) • D.current (x.1 + Pi.single j t, x.2))
            (Sum.inl j))
        0) +
    deriv (fun t : ℝ ↦ (D.density (x.1, x.2 + t) • D.current (x.1, x.2 + t)) (Sum.inr ())) 0

theorem fluxDivergence_eq_zero (x : (n → ℝ) × ℝ) : D.fluxDivergence x = 0 := by
  simp only [fluxDivergence, density_mul_current, selectorFlux, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, deriv_const, Finset.sum_const_zero, add_zero]

/-- The actual density times inverse-mobility current energy is independent
of the padded-torus coordinate and of the positive selector coefficient. -/
theorem density_mul_current_energy (x : (n → ℝ) × ℝ) :
    D.density x * fluxCost (D.mobility x) (D.current x) =
      fluxCost (mixedMatrix (fun i ↦ D.c i x.2) D.A) (mixedFlux (fun i ↦ D.c i x.2) D.J) :=
  selectorBlock_weighted_cost
    (mixedMatrix_posDef D.A (fun i ↦ D.c_nonneg i x.2) (D.c_sum_pos x.2) D.A_posDef) _
    D.gamma_pos (D.density_pos x)

end SelectorData
end C201.AppendixB.Selector
