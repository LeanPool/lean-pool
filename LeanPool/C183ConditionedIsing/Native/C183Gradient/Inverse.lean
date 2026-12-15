/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Gradient.Fourier

/-! Native normalized inverse of the actual backward divergence on the
periodic square. The kernel is real, removes only the constant mode,
and its exact row energy is the reciprocal discrete Laplacian sum. -/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace C183Gradient
variable {L : ℕ} [NeZero L]

/-- The unit step in the first torus coordinate. -/
def east (L : ℕ) : Site L := (1,0)
/-- The unit step in the second torus coordinate. -/
def north (L : ℕ) : Site L := (0,1)

/-- The Fourier multiplier for a backward first difference. -/
def stepSymbol (a : ZMod L) : ℂ := 1-chi (-a)
/-- The sum of squared first-difference symbols in the two coordinates. -/
def lapSymbol (k : Site L) : ℝ := normSq (stepSymbol k.1)+normSq (stepSymbol k.2)

theorem step_eq_zero (a : ZMod L) : stepSymbol a=0 ↔ a=0 := by
  unfold stepSymbol
  rw [sub_eq_zero,eq_comm,chi_one_iff,neg_eq_zero]

theorem lap_eq_zero (k : Site L) : lapSymbol k=0 ↔ k=0 := by
  unfold lapSymbol
  rw [add_eq_zero_iff_of_nonneg (normSq_nonneg _) (normSq_nonneg _),
    normSq_eq_zero,normSq_eq_zero,step_eq_zero,step_eq_zero,Prod.ext_iff]
  rfl

theorem lap_pos {k : Site L} (nz : k ≠ 0) : 0<lapSymbol k :=
  lt_of_le_of_ne (add_nonneg (normSq_nonneg _) (normSq_nonneg _))
    (Ne.symm (mt (lap_eq_zero k).mp nz))

/-- The horizontal Fourier multiplier of the inverse-gradient kernel. -/
def ampX (k : Site L) : ℂ := conj (stepSymbol k.1)/(lapSymbol k:ℂ)
/-- The vertical Fourier multiplier of the inverse-gradient kernel. -/
def ampY (k : Site L) : ℂ := conj (stepSymbol k.2)/(lapSymbol k:ℂ)

theorem amp_divergence (k : Site L) :
    ampX k*stepSymbol k.1+ampY k*stepSymbol k.2=(if k=0 then 0 else 1) := by
  classical
  by_cases h : k=0
  · subst k
    simp [ampX,ampY,stepSymbol,chi_zero,lapSymbol]
  · rw [ite_eq_right h]
    unfold ampX ampY
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,←normSq_eq_conj_mul_self,
      ←normSq_eq_conj_mul_self,←Complex.ofReal_add,←lapSymbol,div_self]
    exact_mod_cast (lap_pos h).ne'

theorem amp_energy (k : Site L) :
    normSq (ampX k)+normSq (ampY k)=(lapSymbol k)⁻¹ := by
  by_cases h : k=0
  · subst k
    simp [ampX,ampY,stepSymbol,chi_zero,lapSymbol]
  · unfold ampX ampY
    rw [normSq_div,normSq_div,normSq_conj,normSq_conj,←add_div,←lapSymbol,normSq_ofReal]
    field_simp [(lap_pos h).ne']

/-- The normalized inverse Fourier synthesis of a complex multiplier. -/
def cKernel (q : Site L → ℂ) (x : Site L) : ℂ := ((L:ℂ)^2)⁻¹*synthesise q x
/-- The real horizontal inverse-gradient kernel. -/
def realKX (x : Site L) : ℝ := (cKernel ampX x).re
/-- The real vertical inverse-gradient kernel. -/
def realKY (x : Site L) : ℝ := (cKernel ampY x).re

theorem mode_step_X (k x : Site L) : mode k (x-east L)=mode k x*chi (-k.1) := by
  rw [sub_eq_add_neg,mode_add_right]
  simp [east,mode,chi_zero]

theorem mode_step_Y (k x : Site L) : mode k (x-north L)=mode k x*chi (-k.2) := by
  rw [sub_eq_add_neg,mode_add_right]
  simp [north,mode,chi_zero]

theorem kernel_step_X (q : Site L → ℂ) (x : Site L) :
    cKernel q x-cKernel q (x-east L) = cKernel (fun k=>q k*stepSymbol k.1) x := by
  unfold cKernel synthesise
  rw [←mul_sub,←sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [mode_step_X]
  unfold stepSymbol
  ring

theorem kernel_step_Y (q : Site L → ℂ) (x : Site L) :
    cKernel q x-cKernel q (x-north L) = cKernel (fun k=>q k*stepSymbol k.2) x := by
  unfold cKernel synthesise
  rw [←mul_sub,←sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [mode_step_Y]
  unfold stepSymbol
  ring

theorem native_complex_green_divergence (x : Site L) :
    cKernel ampX x-cKernel ampX (x-east L)+(cKernel ampY x-cKernel ampY (x-north L))=
      (if x=0 then 1 else 0)-((L:ℂ)^2)⁻¹ := by
  classical
  rw [kernel_step_X,kernel_step_Y]
  unfold cKernel synthesise
  rw [←mul_add,←sum_add_distrib]
  have e (k : Site L) :
      ampX k*stepSymbol k.1*mode k x + ampY k*stepSymbol k.2*mode k x =
      mode k x-(if k=0 then 1 else 0) := by
    rw [←add_mul,amp_divergence]
    by_cases h : k=0 <;> simp [h,mode_zero]
  simp_rw [e,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,mode_symm _ x,mode_sum]
  have l0 : (L:ℂ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  by_cases h : x=0 <;> simp [h,mul_sub,l0]

theorem native_real_green_divergence (x : Site L) :
    realKX x-realKX (x-east L)+(realKY x-realKY (x-north L))=
      (if x=0 then 1 else 0)-((L:ℝ)^2)⁻¹ := by
  classical
  have e := congrArg Complex.re (native_complex_green_divergence x)
  have r : (((L:ℂ)^2)⁻¹).re=((L:ℝ)^2)⁻¹ := by
    change (((((L:ℝ):ℂ)^2)⁻¹)).re=_
    rw [←Complex.ofReal_pow,←Complex.ofReal_inv,Complex.ofReal_re]
  by_cases h : x=0 <;> simpa [h,realKX,realKY,Complex.sub_re,Complex.add_re,r] using e

theorem kernel_energy (q : Site L → ℂ) :
    (∑ x : Site L,normSq (cKernel q x))=((L:ℝ)^2)⁻¹*∑ k,normSq (q k) := by
  have l : (L:ℝ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  simp only [cKernel,normSq_mul,←mul_sum,synthesise_energy_raw,normSq_inv,
    ←Complex.ofReal_natCast,←Complex.ofReal_pow,normSq_ofReal]
  field_simp

theorem real_kernel_energy_le :
    (∑ x : Site L,((realKX (L:=L) x)^2+(realKY (L:=L) x)^2))≤
      ((L:ℝ)^2)⁻¹*∑ k : Site L,(lapSymbol k)⁻¹ := by
  have scalar (a : ℂ) : a.re^2≤normSq a := by
    change _≤a.re*a.re+a.im*a.im
    nlinarith [sq_nonneg a.im]
  calc
    _ ≤ ∑ x : Site L,(normSq (cKernel ampX x)+normSq (cKernel ampY x)) :=
      sum_le_sum (fun x _=>add_le_add (scalar _) (scalar _))
    _ = _ := by
      rw [sum_add_distrib,kernel_energy,kernel_energy,
        ←mul_add,←sum_add_distrib]; simp_rw [amp_energy]

/-- The horizontal inverse-gradient primitive of a pressure field. -/
def pressurePrimitiveX (Q : Site L → ℝ) (x : Site L) : ℝ :=
  ∑ y : Site L, realKX (x-y)*Q y
/-- The vertical inverse-gradient primitive of a pressure field. -/
def pressurePrimitiveY (Q : Site L → ℝ) (x : Site L) : ℝ :=
  ∑ y : Site L, realKY (x-y)*Q y

theorem pressure_divergence_exact (Q : Site L → ℝ) (x : Site L) :
    pressurePrimitiveX Q x-pressurePrimitiveX Q (x-east L)+
      (pressurePrimitiveY Q x-pressurePrimitiveY Q (x-north L))=
      Q x-(∑ y : Site L,Q y)/((L:ℝ)^2) := by
  classical
  unfold pressurePrimitiveX pressurePrimitiveY
  rw [←sum_sub_distrib,←sum_sub_distrib,←sum_add_distrib]
  have h (y : Site L) :
      (realKX (x-y)*Q y-realKX (x-east L-y)*Q y)+
        (realKY (x-y)*Q y-realKY (x-north L-y)*Q y)=
      (if y=x then Q y else 0)-((L:ℝ)^2)⁻¹*Q y := by
    rw [show x-east L-y=x-y-east L by abel,show x-north L-y=x-y-north L by abel,
      ←sub_mul,←sub_mul,←add_mul,native_real_green_divergence,sub_mul]
    by_cases hy : y=x
    · subst y; simp
    · have hxy : x≠y := Ne.symm hy
      simp [hy,sub_eq_zero,hxy]
  simp_rw [h,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,←mul_sum,div_eq_mul_inv,mul_comm]

end C183Gradient
