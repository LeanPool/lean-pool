/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Weight.ApproxRow
public import LeanPool.LiYau.Form.SliceMoment

/-! # Li–Yau gives the local row growth required for a bounded change of speed -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace LiYau
noncomputable section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
namespace Weight
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MetricSpace X] {D : FormData μ F} (w : Weight μ) (H : D.IsDirichlet)
variable [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] [SigmaFinite μ] (d : H.EnergyDominant)
open FormData.IsDirichlet

variable (i : H.Intrinsic d)


variable [CompleteSpace X] [μ.IsOpenPosMeasure] {p : ℝ → X → X → ℝ} (K : H.Kernel p)
  {A Λ δ : ℝ}

include i in
theorem growth (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (L : H.HasLY d p A Λ δ) :
    LocalGrowth H K := by
  intro x
  let M := p 4 x x + 1
  have P : 0 < M := add_pos (K.pos _ (by norm_num) _ _) one_pos
  have c : Continuous (fun y => p 4 y y) :=
    (K.spatial 4 (by norm_num)).comp (continuous_id.prodMk continuous_id)
  obtain ⟨n,hn⟩ := exists_nat_gt (A/δ)
  let B := M * (2:ℝ)^(A/δ) * Real.exp (Λ*4/δ)
  have g : 0 ≤ B := by unfold B; positivity
  refine ⟨{y | p 4 y y < M},c.continuousAt (gt_mem_nhds (show p 4 x x < M by
    unfold M;linarith)),n,B+1,by positivity,fun y hy s hs => ?_⟩
  have a := hs.1
  have b := hs.2
  have l := K.harnack_row H d i hδ L (add_pos a a) (show s+s < 4 by linarith) y y y
  rw [dist_self,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div,add_zero,
    show 4/(s+s) = 2/s by field_simp;ring,Real.div_rpow (by norm_num) a.le,
    div_eq_mul_inv,← Real.rpow_neg a.le] at l
  let R := s ^ (-(1/2:ℝ) - n)
  have j : 1 ≤ R := Real.one_le_rpow_of_pos_of_le_one_of_nonpos a b (by
    linarith [(Nat.cast_nonneg (α := ℝ) n)])
  have h : ‖K.row s y‖^2 ≤ B * R := by
    rw [← real_inner_self_eq_norm_sq,K.row_inner a a]
    have r : s ^ (-(A/δ)) ≤ R := Real.rpow_le_rpow_of_exponent_ge a b (by linarith)
    have z : Real.exp (Λ * (4 - (s+s)) / δ) ≤ Real.exp (Λ * 4 / δ) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) hΛ) hδ.le)
    have m : p 4 y y ≤ M := le_of_lt hy
    refine l.trans ?_
    unfold B
    calc
      _ ≤ M * ((2:ℝ)^(A/δ) * R) * Real.exp (Λ*4/δ) := by
        have := K.pos 4 (by norm_num) y y
        gcongr
      _ = _ := by ring
  change _ ≤ (B+1)*R
  nlinarith [sq_nonneg (‖K.row s y‖ - 1/2)]

end Weight
end
end LiYau
