/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Tree.Harmonic
public import LeanPool.LiYau.Tree.Cut

/-! # Cheng–Yau on the open positivity set without a Harnack assumption -/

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


open Band
variable {f χ : X → ℝ} {a b : F} {U : Set X} {ε δ : ℝ}
variable [μ.IsOpenPosMeasure] [ProperSpace X] {h d} (P : Radial h d)
open Real
variable {v : X → ℝ}
variable (m : h.Intrinsic d) {R K : ℝ} (L : LinearGrowth μ R K) (hK : 0 ≤ K)


/-- The coefficient controlling logarithmic oscillation in terms of the linear volume bound. -/
def logCost (K : ℝ) := 12*K / (π/4)^2

include P L m hK

theorem Radial.log_lip (c : Continuous f) (n : ∀ x, 0 ≤ f x) (e : ⇑(D.j a) =ᵐ[μ] f)
    (l : ∀ v, D.Test (ball z (3 * s)) v → D.energy a v = 0)
    (p : 0 < s) (i : 3 * s ≤ 2 * R) :
    LipschitzOnWith (logCost K / s).toNNReal (log ∘ f)
      (ball z (s/4) ∩ {y | 0 < f y}) := by
  obtain ⟨χ,b,q,k,t,j,w,y⟩ := cutoff h d m L z p i
  refine LipschitzOnWith.of_dist_le_mul fun x hx u hu => ?_
  have X₁ := mem_ball.mp hx.1
  have U₁ := mem_ball.mp hu.1
  have o : dist x u < s/2 := by linarith [dist_triangle x z u,dist_comm u z]
  have χ₁ (v) (hv : v ∈ ball x (s/2)) : χ v = 1 :=
    w v (mem_ball.mpr (by linarith [dist_triangle v x z,mem_ball.mp hv]))
  have a₁ : ∀ᶠ ε in 𝓝[>] (0:ℝ),
      |log (f x + ε) - log (f u + ε)| * (π/4)^2 ≤ dist x u * (4 * D.energy b b) :=
    eventually_mem_nhdsWithin.mono fun _ he => P.log_bound c n e l q k t j χ₁ he o
  have a₂ (v : X) (p : 0 < f v) :
      Tendsto (fun ε => log (f v + ε)) (𝓝[>] (0:ℝ)) (𝓝 (log (f v))) := by
    have r : ContinuousAt (fun ε => log (f v + ε)) 0 :=
      (continuousAt_const.add continuousAt_id).log (by simp [p.ne'])
    simpa [ContinuousWithinAt] using r.continuousWithinAt (s := Ioi 0)
  have a₃ := le_of_tendsto (((a₂ x hx.2).sub (a₂ u hu.2)).abs.mul_const ((π/4)^2)) a₁
  rw [Real.dist_eq,Real.coe_toNNReal _ (by unfold logCost; positivity)]
  unfold logCost
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_right_comm,le_div_iff₀ (by positivity)]
  exact a₃.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left y
    (by norm_num : (0:ℝ) ≤ 4)) dist_nonneg).trans_eq (by ring))

end Tree
end
end LiYau
