/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.SpatialDerivativeAux

/-! # Spatial derivative -/

@[expose] public section

/-!
# The spatial derivative of the mollified free energy

Z, `eq:mollified-spatial-derivative`, R, `pf_uxeps1`, and pinned ZH-E6
(39). Differentiation and continuity use the same locally uniform pathwise
majorant. The factor beta from the weight cancels that in the free energy.
-/

open MeasureTheory ProbabilityTheory GaussianAnalysis Set Filter
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOCY.BF

/-- At every starting level the mollified free energy has the integrable
quenched spatial insertion as its continuous derivative;
Z, `eq:mollified-spatial-derivative`, R, `pf_uxeps1`, pinned ZH-E6 (39). -/
theorem mollified_spatial_derivative {β : PositiveReal} {n : ℕ+}
    (M : PolyModel β n.val) (φ : RealMollifier) (ε : Scale)
    (k : Fin (n.val + 1)) :
    (∀ x : ℝ,
      Integrable (velocityε M φ ε x k) (Qε M φ ε x k) ∧
      HasDerivAt (fun u => Fε M φ ε u k)
        (∫ γ, velocityε M φ ε x k γ ∂Qε M φ ε x k) x) ∧
    Continuous (fun x : ℝ =>
      ∫ γ, velocityε M φ ε x k γ ∂Qε M φ ε x k) := by
  obtain ⟨N, hD, A, hA, hB, hN⟩ := SpatialDerivative.coordinate_calculus M φ ε
  let B := smoothedModel M φ ε
  let W (x : ℝ) (γ : JumpTimes (n.val - k.val)) := weight β B.val x k γ
  let v (x : ℝ) (γ : JumpTimes (n.val - k.val)) := H N x k γ
  let J (x : ℝ) := ∫ γ, W x γ * v x γ ∂reference β (n.val - k.val)
  have hv (x : ℝ) (γ : JumpTimes (n.val - k.val)) : velocityε M φ ε x k γ = v x γ :=
    (SpatialDerivative.hamiltonian_hasDerivAt B.val N hD k γ x).deriv
  have hWpos (x : ℝ) (γ : JumpTimes (n.val - k.val)) : 0 ≤ W x γ := Real.exp_nonneg _
  have hWcont (x : ℝ) : Continuous (W x) :=
    Real.continuous_exp.comp ((continuous_H B.val x k).const_mul β.val)
  have hvcont (x : ℝ) : Continuous (v x) := continuous_H N x k
  have hdiff (x : ℝ) (γ : JumpTimes (n.val - k.val)) :
      HasDerivAt (fun u => W u γ) (β.val * (W x γ * v x γ)) x := by
    have h := ((SpatialDerivative.hamiltonian_hasDerivAt B.val N hD k γ x).const_mul β.val).exp
    change HasDerivAt (fun u => Real.exp (β.val * H B.val u k γ))
      (β.val * (Real.exp (β.val * H B.val x k γ) * H N x k γ)) x
    rw [show β.val * (Real.exp (β.val * H B.val x k γ) * H N x k γ) =
      Real.exp (β.val * H B.val x k γ) * (β.val * H N x k γ) by ring]
    exact h
  -- On each spatial neighborhood the reference tail dominates both W and Wv.
  have hlocal (x : ℝ) : ∃ g : JumpTimes (n.val - k.val) → ℝ,
      Integrable g (reference β (n.val - k.val)) ∧
      ∀ u ∈ Ioo (x - 1) (x + 1), ∀ γ ∈ closedSimplex (n.val - k.val),
        W u γ * (1 + |v u γ|) ≤ g γ := by
    obtain ⟨g, hg, hb⟩ := SpatialDerivative.weighted_velocity_bound
      B.val N A hA hB hN k (|x| + 1) (by positivity)
    refine ⟨g, hg, fun u hu => hb u ?_⟩
    exact abs_le.mpr ⟨by linarith only [hu.1, neg_abs_le x],
      by linarith only [hu.2, le_abs_self x]⟩
  have hpoint (x : ℝ) :
      Integrable (v x) (Q B x k) ∧
      HasDerivAt (fun u => F B u k) (∫ γ, v x γ ∂Q B x k) x := by
    obtain ⟨g, hg, hbound⟩ := hlocal x
    have hx : x ∈ Ioo (x - 1) (x + 1) := by constructor <;> linarith
    have hWv : Integrable (fun γ => W x γ * v x γ) (reference β (n.val - k.val)) := by
      apply hg.mono' ((hWcont x).mul (hvcont x)).aestronglyMeasurable
      filter_upwards [reference_ae_closedSimplex β (n.val - k.val)] with γ hγ
      simp only [Pi.mul_apply]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hWpos x γ)]
      exact (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left zero_le_one) (hWpos x γ)).trans (hbound x hx γ hγ)
    have hvi : Integrable (v x) (Q B x k) := (integrable_Q_iff B x k (v x)).mpr hWv
    -- Differentiate the partition under the finite-jump reference integral.
    have hzint : HasDerivAt
        (fun u => ∫ γ, W u γ ∂reference β (n.val - k.val))
        (∫ γ, β.val * (W x γ * v x γ) ∂reference β (n.val - k.val)) x := by
      apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (isOpen_Ioo.mem_nhds hx)
        (Eventually.of_forall fun u => (hWcont u).aestronglyMeasurable)
        (B.property x k).1
        (((hWcont x).mul (hvcont x)).const_mul β.val).aestronglyMeasurable
        ?_ (hg.const_mul β.val) ?_).2
      · filter_upwards [reference_ae_closedSimplex β (n.val - k.val)] with γ hγ u hu
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos β.property, abs_mul,
          abs_of_nonneg (hWpos u γ)]
        exact mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
            (hWpos u γ)).trans (hbound u hu γ hγ)) β.property.le
      · exact Eventually.of_forall fun γ u _ => hdiff u γ
    have hz := hzint.const_mul (normalization β (n.val - k.val))
    have hpos : 0 < Z B x k := (B.property x k).2
    -- Normalize and cancel the inverse temperature in the logarithm.
    refine ⟨hvi, ?_⟩
    change HasDerivAt (fun u => β.val⁻¹ * Real.log
      (normalization β (n.val - k.val) * ∫ γ, W u γ ∂reference β (n.val - k.val))) _ x
    convert (hz.log hpos.ne').const_mul β.val⁻¹ using 1
    rw [(integral_Q B x k (v x) hvi).2, integral_const_mul]
    change normalization β (n.val - k.val) * J x / Z B x k =
      β.val⁻¹ * (normalization β (n.val - k.val) * (β.val * J x) / Z B x k)
    field_simp [β.property.ne', hpos.ne']
  have hi (x : ℝ) : Integrable (velocityε M φ ε x k) (Qε M φ ε x k) := by
    change Integrable (velocityε M φ ε x k) (Q B x k)
    rw [show velocityε M φ ε x k = v x from funext (hv x)]
    exact (hpoint x).1
  have hratio (x : ℝ) :
      (∫ γ, velocityε M φ ε x k γ ∂Qε M φ ε x k) =
        normalization β (n.val - k.val) * J x / Z B x k := by
    change (∫ γ, velocityε M φ ε x k γ ∂Q B x k) = _
    rw [show velocityε M φ ε x k = v x from funext (hv x)]
    exact (integral_Q B x k (v x) (hpoint x).1).2
  refine ⟨fun x => ⟨hi x, ?_⟩, ?_⟩
  · change HasDerivAt (fun u => F B u k) (∫ γ, velocityε M φ ε x k γ ∂Q B x k) x
    rw [show velocityε M φ ε x k = v x from funext (hv x)]
    exact (hpoint x).2
  -- The same majorant gives continuity of the inserted numerator.
  have hJ : Continuous J := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨g, hg, hbound⟩ := hlocal x
    apply continuousAt_of_dominated
      (Eventually.of_forall fun u => ((hWcont u).mul (hvcont u)).aestronglyMeasurable)
      ?_ hg ?_
    · have hx : x ∈ Ioo (x - 1) (x + 1) := by constructor <;> linarith
      filter_upwards [isOpen_Ioo.mem_nhds hx] with u hu
      filter_upwards [reference_ae_closedSimplex β (n.val - k.val)] with γ hγ
      simp only [Pi.mul_apply]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hWpos u γ)]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
        (hWpos u γ)).trans (hbound u hu γ hγ)
    · exact Eventually.of_forall fun γ =>
        ((Real.continuous_exp.comp ((continuous_H_start B.val k γ).const_mul β.val)).mul
          (continuous_H_start N k γ)).continuousAt
  have hZ : Continuous (fun x => Z B x k) := continuous_Z_of_polynomial B A hA hB k
  exact ((hJ.const_mul _).div hZ (fun x => (B.property x k).2.ne')).congr
    (fun x => (hratio x).symm)

end PathLaws.StationaryOCY.BF
