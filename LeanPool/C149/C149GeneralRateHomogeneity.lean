/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralProfileAttainment

/-! Homogeneity of the actual finite inverse-dual rate integral. The proof uses
its sorted finite layer operator, whose fixed-prefix projectors do not depend
on the rates. Ties and zero rates remain included. -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder BigOperators

namespace C149.GeneralRateHomogeneity
open C003B.BlockGap C149.DRE43ThresholdSupport C149.GeneralRateProfile
open C149.DRE41.OutputLog C149.OrderedTriangular
open C149.DRE44.RateLayerContinuity C149.DRE41.SortedOutputLog
open C149.GeneralNativeYContinuity

variable {n : ℕ}

/-- Positive scalar multiplication preserves a fixed sorting, and the actual
finite layer operator scales linearly without any global concavity premise. -/
theorem rateLayerOperator_scale
    (rho : Fin (n + 1) → ℝ) (hrho : Antitone rho) (s : ℝ) (hs : 0 ≤ s)
    (E : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    rateLayerOperator (fun i => s*rho i) E V = s • rateLayerOperator rho E V := by
  have hscaled : Antitone (fun i => s * rho i) :=
    fun _ _ hij => mul_le_mul_of_nonneg_left (hrho hij) hs
  rw [rateLayerOperator_eq_prefix _ hscaled,rateLayerOperator_eq_prefix _ hrho]
  simp only [rateGap,diagonalSequence,mul_sub,smul_add,Finset.smul_sum,smul_smul]

variable {H : Type*} [Fintype H] [DecidableEq H]

variable [Nonempty H] in
/-- Literal native output scales when both physical rate lists are multiplied
by s in [0,1]. This is the source B_i(sG)=s B_i(G) identity at the trace level,
proved from the genuine finite layer expression for Y. -/
theorem physicalRateOutput_scale
    (C0 C1 : Matrix H H ℂ) (c beta s : ℝ)
    (hc : 0 ≤ c) (hc1 : c < 1) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (g0 g1 : H → ℝ)
    (hlo0 : ∀ i, 0 ≤ g0 i) (hlo1 : ∀ i, 0 ≤ g1 i)
    (hhi0 : ∀ i, g0 i ≤ beta) (hhi1 : ∀ i, g1 i ≤ beta) :
    physicalRateOutput C0 C1 c beta F0 F1 (fun i => s*g0 i) (fun i => s*g1 i) =
      s*physicalRateOutput C0 C1 c beta F0 F1 g0 g1 := by
  let e0 := fullCoordinateEquiv (H:=H)
  let e := sortedIndexEquiv e0 (Sum.elim g0 g1)
  have hsort : Antitone (Sum.elim g0 g1 ∘ e.symm) := sortedRates_antitone e0 _
  have hsortS : Antitone (Sum.elim (fun i => s*g0 i) (fun i => s*g1 i) ∘ e.symm) := by
    have heq : (Sum.elim (fun i => s*g0 i) (fun i => s*g1 i) ∘ e.symm) =
        (fun i => s*(Sum.elim g0 g1 ∘ e.symm) i) := by
      funext i
      cases h : e.symm i <;> simp [h]
    rw [heq]
    exact fun _ _ hij => mul_le_mul_of_nonneg_left (hsort hij) hs
  have hscaled0 (i : H) : s*g0 i ≤ beta :=
    (mul_le_of_le_one_left (hlo0 i) hs1).trans (hhi0 i)
  have hscaled1 (i : H) : s*g1 i ≤ beta :=
    (mul_le_of_le_one_left (hlo1 i) hs1).trans (hhi1 i)
  rw [← sortedLayer_trace_eq_nativeY e C0 C1 c beta hc hc1 F0 F1
    (fun i => s*g0 i) (fun i => s*g1 i)
    (fun i => mul_nonneg hs (hlo0 i)) (fun i => mul_nonneg hs (hlo1 i))
    hscaled0 hscaled1 hsortS]
  rw [← sortedLayer_trace_eq_nativeY e C0 C1 c beta hc hc1 F0 F1
    g0 g1 hlo0 hlo1 hhi0 hhi1 hsort]
  have heq : (Sum.elim (fun i => s*g0 i) (fun i => s*g1 i) ∘ e.symm) =
      (fun i => s*(Sum.elim g0 g1 ∘ e.symm) i) := by
    funext i
    cases h : e.symm i <;> simp [h]
  rw [heq,rateLayerOperator_scale _ hsort s hs,Matrix.mul_smul,rTr_smul]

/-- The full spectral generator itself scales, in its original frame. -/
theorem rateMatrix_scale (F : Matrix.unitaryGroup H ℂ) (g : H → ℝ) (s : ℝ) :
    rateMatrix F (fun i => s*g i) = s • rateMatrix F g := by
  have hd : Matrix.diagonal (fun i => ((s*g i : ℝ):ℂ)) =
      s • Matrix.diagonal (fun i => (g i:ℂ)) := by
    ext i j
    by_cases hij : i=j <;> simp [hij,Complex.real_smul]
  simp only [rateMatrix,hd,Matrix.mul_smul,Matrix.smul_mul]

/-- The source trace budget has the same exact homogeneity as Y. -/
theorem input_scale (C0 C1 : Matrix H H ℂ)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (g0 g1 : H → ℝ) (s : ℝ) :
    rTr (C0*rateMatrix F0 (fun i => s*g0 i)) +
      rTr (C1*rateMatrix F1 (fun i => s*g1 i)) =
      s*(rTr (C0*rateMatrix F0 g0)+rTr (C1*rateMatrix F1 g1)) := by
  rw [rateMatrix_scale,rateMatrix_scale,Matrix.mul_smul,Matrix.mul_smul,rTr_smul,rTr_smul]
  ring

/-- Scaling a compatible feasible tuple down preserves both crossed caps,
its exact marginal split and the genuine matrix compatibility condition. -/
theorem feasible_scale
    (tau C0 : Matrix H H ℂ) (alpha beta xi s : ℝ)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (g0 g1 : H → ℝ)
    (hF : Feasible tau alpha beta xi C0 F0 F1 g0 g1)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    Feasible tau alpha beta (s*xi) C0 F0 F1 (fun i => s*g0 i) (fun i => s*g1 i) := by
  refine ⟨hF.c0_pos,hF.c1_pos,?_,?_,?_,?_,?_,?_⟩
  · intro i; exact mul_nonneg hs (hF.gamma0_nonneg i)
  · intro i; exact mul_nonneg hs (hF.gamma1_nonneg i)
  · intro i
    exact (mul_le_of_le_one_left (hF.gamma0_nonneg i) hs1).trans (hF.gamma0_cap i)
  · intro i
    exact (mul_le_of_le_one_left (hF.gamma1_nonneg i) hs1).trans (hF.gamma1_cap i)
  · simp only [rateMatrix_scale,Matrix.smul_mul,Matrix.mul_smul,hF.compatible,smul_zero]
  · rw [input_scale]
    exact mul_le_mul_of_nonneg_left hF.budget hs

end C149.GeneralRateHomogeneity
