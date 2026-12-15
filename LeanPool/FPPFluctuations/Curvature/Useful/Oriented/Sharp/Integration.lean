/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Useful.Oriented.Sharp.Pivotal
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The oriented finite-volume mean-field bound

Ported from FPPVariance@95ee324: CurvatureVariance/Infra/Percolation/Differential.lean

Russo's formula gives `1 - f ≤ p (1 - p) f'` for the oriented arm probability
when all finite sets containing the origin have `φ ≥ 1`. Integrating the
inequality gives the lower bound in Duminil-Copin and Tassion, §2.2.
-/

public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal Topology
open CurvatureVariance CurvatureVariance.Infra.Percolation

namespace FPPCurvature.Oriented

private theorem orientedArm_zero (x : Vertex 1) : orientedArm x 0 = Set.univ := by
  refine Set.eq_univ_of_forall fun ω => ⟨x, by simp, OrientedConnected.refl ω Set.univ x⟩

private noncomputable def orientedArmPoly (n : ℕ) : ℝ → ℝ :=
  cylinderPoly (coneEdgeFinset n) (orientedArm 0 n)

private theorem toReal_percolation_orientedArm_eq_poly (n : ℕ) (p : unitInterval) :
    (percolation (latticeGraph 1) p (orientedArm 0 n)).toReal = orientedArmPoly n p :=
  toReal_bernoulliProduct_eq_cylinderPoly _ (measurableSet_orientedArm 0 n)
    (dependsOn_orientedArm_coneEdgeFinset n) p

private theorem orientedArmPoly_deriv_ge {n : ℕ} (hn : 1 ≤ n) (p : unitInterval)
    (hφ : ∀ S : Finset (Vertex 1), (0 : Vertex 1) ∈ S → S ⊆ orientedCone 0 n →
      1 ≤ orientedPhi p 0 S) :
    ∃ f' : ℝ, HasDerivAt (orientedArmPoly n) f' p ∧
      (1 - orientedArmPoly n p) ≤ p * (1 - p) * f' := by
  refine ⟨_, hasDerivAt_cylinderPoly_eq_sum_pivotal _ (measurableSet_orientedArm 0 n)
    (dependsOn_orientedArm_coneEdgeFinset n) (isUpperSet_orientedArm 0 n) p, ?_⟩
  have h := le_mul_sum_pivotal_orientedArm hn p hφ
  rw [one_mul, toReal_percolation_orientedArm_eq_poly] at h
  exact h

/-- **The mean-field lower bound in finite volume** ([Duminil-Copin and Tassion, §2.2]): if
`φ_p(S) ≥ 1` for every `S ∋ 0` and every `p ∈ (q, p₁)`, then
`P_{p₁}(0 → level n) ≥ (p₁ - q)/(p₁ (1 - q))` for every `n`. -/
theorem le_toReal_percolation_orientedArm (n : ℕ) {q : ℝ} {p₁ : unitInterval}
    (hq : 0 < q) (hqp : q ≤ p₁) (hp1 : (p₁ : ℝ) < 1)
    (hφ : ∀ p : unitInterval, q < p → (p : ℝ) < p₁ → ∀ S : Finset (Vertex 1),
      (0 : Vertex 1) ∈ S → 1 ≤ orientedPhi p 0 S) :
    (p₁ - q) / (p₁ * (1 - q)) ≤ (percolation (latticeGraph 1) p₁ (orientedArm 0 n)).toReal := by
  have hq1 : q < 1 := hqp.trans_lt hp1
  have hp₁0 : 0 < (p₁ : ℝ) := hq.trans_le hqp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [orientedArm_zero, measure_univ, ENNReal.toReal_one, div_le_one (by
      have : 0 < 1 - q := by linarith
      positivity)]
    nlinarith
  set f := orientedArmPoly n
  set u : ℝ → ℝ := fun x => (1 - f x) * (x / (1 - x))
  have hfc : Continuous f := continuous_cylinderPoly _ _
  -- the derivative of `u` is nonpositive on `(q, p₁)`
  have hderiv : ∀ x ∈ Set.Ioo q (p₁ : ℝ), ∃ u' : ℝ, HasDerivAt u u' x ∧ u' ≤ 0 := by
    intro x ⟨hqx, hxp⟩
    have hx0 : 0 < x := hq.trans hqx
    have hx1 : x < 1 := hxp.trans hp1
    set xI : unitInterval := ⟨x, hx0.le, hx1.le⟩
    obtain ⟨f', hf', hle⟩ := orientedArmPoly_deriv_ge hn xI
      fun S hoS _ => hφ xI hqx hxp S hoS
    have hf'' : HasDerivAt f f' x := hf'
    have hle' : 1 - f x ≤ x * (1 - x) * f' := hle
    have h1x : (1 - x) ≠ 0 := by linarith
    have hdiv : HasDerivAt (fun y => y / (1 - y)) (1 / (1 - x) ^ 2) x :=
      ((hasDerivAt_id' x).div ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)) h1x).congr_deriv
        (by simp only [Pi.sub_apply]; field_simp; ring)
    have hu : HasDerivAt u (-f' * (x / (1 - x)) + (1 - f x) * (1 / (1 - x) ^ 2)) x :=
      (((hasDerivAt_const x (1 : ℝ)).sub hf'').mul hdiv).congr_deriv
        (by simp only [Pi.sub_apply]; ring)
    refine ⟨_, hu, ?_⟩
    have h1x' : 0 < 1 - x := by linarith
    have key : -f' * (x / (1 - x)) + (1 - f x) * (1 / (1 - x) ^ 2) =
        ((1 - f x) - x * (1 - x) * f') / (1 - x) ^ 2 := by
      field_simp; ring
    rw [key]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hanti : AntitoneOn u (Set.Icc q p₁) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
    · refine ((continuous_const.sub hfc).continuousOn).mul ?_
      refine continuousOn_id.div (continuousOn_const.sub continuousOn_id) fun x hx => ?_
      have : x < 1 := hx.2.trans_lt hp1
      linarith
    · intro x hx
      rw [interior_Icc] at hx
      obtain ⟨u', hu', -⟩ := hderiv x hx
      exact hu'.differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      obtain ⟨u', hu', hle⟩ := hderiv x hx
      rw [hu'.deriv]; exact hle
  have hmono := hanti ⟨le_rfl, hqp⟩ ⟨hqp, le_rfl⟩ hqp
  -- `u q ≤ q / (1 - q)`
  set qI : unitInterval := ⟨q, hq.le, hq1.le⟩
  have hfq : 0 ≤ f q := by
    have : f qI = (percolation (latticeGraph 1) qI (orientedArm 0 n)).toReal :=
      (toReal_percolation_orientedArm_eq_poly n qI).symm
    exact this ▸ ENNReal.toReal_nonneg
  have hfp : f p₁ = (percolation (latticeGraph 1) p₁ (orientedArm 0 n)).toReal :=
    (toReal_percolation_orientedArm_eq_poly n p₁).symm
  rw [← hfp]
  have hq1' : 0 < 1 - q := by linarith
  have hp1' : 0 < 1 - (p₁ : ℝ) := by linarith
  simp only [u] at hmono
  have h1 : (1 - f p₁) * (p₁ / (1 - p₁)) ≤ q / (1 - q) :=
    hmono.trans (by
      have : 0 ≤ q / (1 - q) := by positivity
      nlinarith [div_nonneg hq.le hq1'.le])
  rw [div_le_iff₀ (by positivity)]
  rw [mul_div_assoc', div_le_div_iff₀ hp1' hq1'] at h1
  nlinarith

end FPPCurvature.Oriented
