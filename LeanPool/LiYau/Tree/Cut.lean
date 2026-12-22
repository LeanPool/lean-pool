/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Tree.Volume
public import LeanPool.LiYau.Form.LevelZero

/-! # A radial cutoff with a quantitative energy bound from linear volume growth -/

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

variable [μ.IsOpenPosMeasure]
variable [ProperSpace X] (m : h.Intrinsic d) {R K : ℝ} (L : LinearGrowth μ R K)


include L m
theorem cutoff (z : X) (p : 0 < s) (i : 3 * s ≤ 2 * R) :
    ∃ (χ : X → ℝ) (b : F), Continuous χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ ball z (3*s) ∧ ⇑(D.j b) =ᵐ[μ] χ ∧
      (∀ y ∈ ball z s, χ y = 1) ∧ D.energy b b ≤ 3*K/s := by
  let χ := fun y => min (max (2 - dist y z/s) 0) 1
  have l : LipschitzWith (1/s).toNNReal χ := by
    apply LipschitzWith.min_const
    apply LipschitzWith.max_const
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have a := (LipschitzWith.dist_left z).dist_le_mul y x
    rw [Real.dist_eq,NNReal.coe_one,one_mul,dist_comm y x] at a
    rw [Real.dist_eq,Real.coe_toNNReal _ (by positivity),
      show (2 - dist x z / s) - (2 - dist y z / s) =
        (dist y z - dist x z) / s by ring,abs_div,abs_of_pos p,div_mul_eq_mul_div,one_mul]
    exact div_le_div_of_nonneg_right a p.le
  have j : tsupport χ ⊆ closedBall z (2*s) := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    by_contra v
    have e : 2 ≤ dist x z / s := (le_div_iff₀ p).mpr (le_of_not_ge v)
    exact hx (by simp [χ,max_eq_right (sub_nonpos.mpr e)])
  have k : HasCompactSupport χ :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport χ) j
  have t := j.trans (closedBall_subset_ball (show 2*s < 3*s by linarith))
  obtain ⟨f,g⟩ := h.intrinsic_rademacher d m isOpen_univ l.lipschitzOnWith
  obtain ⟨b,e⟩ := h.compact_support_lift f l.continuous k (subset_univ _)
  refine ⟨χ,b,l.continuous,k,t,e,?_,?_⟩
  · intro y hy
    have a := (div_lt_one p).mpr (mem_ball.mp hy)
    exact min_eq_right ((show 1 ≤ 2-dist y z/s by linarith).trans (le_max_left _ _))
  have a := h.localGamma_level_zero d isOpen_univ l.continuous.continuousOn f
  rw [Measure.restrict_univ,Real.coe_toNNReal _ (by positivity)] at g
  rw [Measure.restrict_univ] at a
  obtain ⟨u,v⟩ := h.localGamma_energy d e
  have B : μ (ball z (3*s)) < ⊤ :=
    (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top
  have y : h.localGamma d χ ≤ᵐ[μ] (ball z (3*s)).indicator (fun _ => (1/s)^2) := by
    filter_upwards [a,g] with x hx he
    by_cases q : x ∈ ball z (3*s)
    · rwa [indicator_of_mem q]
    rw [indicator_of_notMem q,hx (image_eq_zero_of_notMem_tsupport (mt (@t x) q))]
  rw [v]
  refine (integral_mono_ae u ((integrableOn_const B.ne).integrable_indicator
    measurableSet_ball) y).trans ?_
  rw [integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul]
  have z₁ := ENNReal.toReal_mono ENNReal.ofReal_ne_top (L z _ (by positivity) i)
  have z₂ : 0 ≤ K := by
    by_contra! hK
    have q := L z (3*s) (by positivity) i
    rw [ENNReal.ofReal_of_nonpos (by nlinarith)] at q
    exact (measure_ball_pos μ z (by positivity : 0 < 3*s)).not_ge q
  rw [ENNReal.toReal_ofReal (by positivity)] at z₁
  exact (mul_le_mul_of_nonneg_right z₁ (sq_nonneg _)).trans_eq (by field_simp)

end Tree
end
end LiYau
