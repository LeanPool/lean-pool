/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Tree.Energy

/-! # Detecting volume by a single endpoint in the Poincaré inequality -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
namespace LiYau
noncomputable section
namespace Tree
variable {X : Type*} [MetricSpace X] {x y z u v : X} {r s : ℝ}
open FormData.IsDirichlet
variable {F : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
  [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
  (m : h.Intrinsic d) (p : FourPoint X)


omit [MeasurableSpace X] [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] in
theorem endpoint (x y : X) (c : ℝ) :
    ∃ z, dist x z ≤ dist x y ∧
      ∀ u ∈ ball z (dist x y/4), dist x y/4 ≤ |coord x y u - c| := by
  have a : ∃ z, dist x z ≤ dist x y ∧ dist x y/2 ≤ |coord x y z - c| := by
    by_cases h : c ≤ dist x y/2
    · exact ⟨y,le_rfl,by rw [coord_right]; linarith [le_abs_self (dist x y - c)]⟩
    exact ⟨x,by simp,by rw [coord_left];linarith [neg_le_abs (0-c)]⟩
  obtain ⟨z,e,k⟩ := a
  refine ⟨z,e,fun u hu => ?_⟩
  have i := (coord_lip x y).dist_le_mul z u
  rw [NNReal.coe_one,one_mul,Real.dist_eq,dist_comm z u] at i
  rw [mem_ball] at hu
  linarith [abs_sub_le (coord x y z) (coord x y u) c]

include p m in
theorem endpoint_volume [GeodesicSpace X] (a : μ = μH[1]) {R C : ℝ} (b : 0 ≤ C)
    (P : h.HasPoincare d R C) (k : 0 < dist x y) (l : 2 * dist x y ≤ R) :
    ∃ z, dist x z ≤ dist x y ∧
      μ (ball z (dist x y/4)) ≤ ENNReal.ofReal (64*C*dist x y) := by
  let r := dist x y
  let U := ball x (2*r)
  let c := ⨍ v in U, coord x y v ∂μ
  obtain ⟨z,hz,g⟩ := endpoint x y c
  have i : ball z (r/4) ⊆ U := by
    intro v hv
    have q : dist v z < r/4 := hv
    change dist v x < 2*r
    unfold r at *
    linarith [dist_triangle v z x,dist_comm x z]
  have F := (h.intrinsic_rademacher d m isOpen_univ
    (coord_lip x y).lipschitzOnWith).1
  have j := P x (2*r) (by unfold r;positivity) l _ (F.mono (subset_univ _))
  have A : ENNReal.ofReal (r/4) ^ (2:ℝ) * μ (ball z (r/4)) ≤
      ENNReal.ofReal (C * (2*r)^2) * ENNReal.ofReal r := by
    calc
      _ = ∫⁻ _ in ball z (r/4), ENNReal.ofReal (r/4) ^ (2:ℝ) ∂μ :=
        (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ v in ball z (r/4), ENNReal.ofReal |coord x y v - c| ^ (2:ℝ) ∂μ := by
        apply setLIntegral_mono' measurableSet_ball
        exact fun u hu => ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (g u hu)) (by norm_num)
      _ ≤ ∫⁻ v in U, ENNReal.ofReal |coord x y v - c| ^ (2:ℝ) ∂μ := lintegral_mono_set i
      _ ≤ _ := j.trans (mul_le_mul_of_nonneg_left (coord_energy h d m p a x y U) zero_le)
  have hr : 0 < r := k
  rw [ENNReal.rpow_two,← ENNReal.ofReal_pow (by positivity)] at A
  refine ⟨z,hz,?_⟩
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr
    (by positivity : 0 < (r/4)^2)).ne' ENNReal.ofReal_ne_top).mp
  refine A.trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  unfold r
  congr 1
  ring

end Tree
end
end LiYau
