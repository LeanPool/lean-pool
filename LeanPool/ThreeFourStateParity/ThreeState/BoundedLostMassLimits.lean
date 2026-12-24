/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.BoundedLostMassCoordinates

public import LeanPool.ThreeFourStateParity.ThreeState.RegularFastSlowObstruction

/-! # Derive the actual a=0 bounded-d₂ C.5 chart data on the punctured circle -/

@[expose] public section

noncomputable section
open Matrix Filter Set Finset
open scoped Matrix.Norms.Operator Topology BigOperators

namespace C153.BoundedLostMass
open C153.BoundedPhysical C153.FiniteSampleCH C153.ThreeStateC1
open C153.RegularFastSlow C153.RegularTwoState C153.PhysicalSpectralBound

/-- Pointwise limits of the normalized fast column and unscaled slow columns. -/
def ColumnLimits (m : ℕ → PhysicalThree) (M : PhysicalThree) : Prop :=
  ∀ z i j, Tendsto (fun k => (m k).tilted z i j / (columnScale (m k) j : ℂ))
    atTop (𝓝 (M.tilted z i j))

theorem actualD_ratio_limit (m : ℕ → PhysicalThree) (M : PhysicalThree)
    (hcols : ColumnLimits m M) (z : ℂ) :
    Tendsto (fun k => actualD (m k) z / (diagonalRate (m k) 0 : ℂ)) atTop (𝓝 (actualD M z)) := by
  simpa [columnScale, actualD, neg_div] using (hcols z 0 0).neg

private theorem scale_eventually_nonzero (m : ℕ → PhysicalThree)
    (hscale : Tendsto (fun k => diagonalRate (m k) 0) atTop atTop) :
    ∀ᶠ k in atTop, diagonalRate (m k) 0 ≠ 0 :=
  (tendsto_atTop.1 hscale 1).mono fun _ h => ne_of_gt ((by norm_num : (0 : ℝ) < 1).trans_le h)

theorem limit_fastExit_zero_and_diagonal_one (m : ℕ → PhysicalThree) (M : PhysicalThree)
    (hcols : ColumnLimits m M)
    (hscale : Tendsto (fun k => diagonalRate (m k) 0) atTop atTop)
    (ha : Tendsto (fun k => fastExit (m k) / diagonalRate (m k) 0) atTop (𝓝 0)) :
    fastExit M = 0 ∧ diagonalRate M 0 = 1 := by
  have hOne := actualD_ratio_limit m M hcols 1
  simp only [actualD_at_one] at hOne
  have hZero : Tendsto (fun k => (fastExit (m k) : ℂ) / (diagonalRate (m k) 0 : ℂ))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp ha
  have hParity := actualD_ratio_limit m M hcols (-1)
  simp only [actualD_at_parity] at hParity
  have hConstant : Tendsto (fun k => (diagonalRate (m k) 0 : ℂ) / (diagonalRate (m k) 0 : ℂ))
      atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [scale_eventually_nonzero m hscale] with k hk
    exact (div_self (Complex.ofReal_ne_zero.mpr hk)).symm
  exact ⟨by exact_mod_cast tendsto_nhds_unique hOne hZero,
    by exact_mod_cast tendsto_nhds_unique hParity hConstant⟩

theorem unitCircle_re_lt_one {z : ℂ} (hz : ‖z‖ = 1) (hz₁ : z ≠ 1) : z.re < 1 := by
  have hle : z.re ≤ 1 := (Complex.re_le_norm _).trans_eq hz
  apply lt_of_le_of_ne hle
  intro hr
  apply hz₁
  have hsq := Complex.normSq_eq_norm_sq z
  rw [hz] at hsq
  have hh : z.re*z.re+z.im*z.im = 1 := by simpa only [Complex.normSq_apply, one_pow] using hsq
  rw [hr, one_mul, add_eq_left] at hh
  exact Complex.ext hr (mul_self_eq_zero.mp hh)

theorem actualU_zero_on_circle (M : PhysicalThree) (z : ℂ)
    (hz : ‖z‖ = 1) (hA : fastExit M = 0) : actualU M z = 0 := by
  funext i
  change M.tilted z i.succ 0 = 0
  apply norm_le_zero_iff.mp
  calc
    ‖M.tilted z i.succ 0‖ ≤ unsignedRate M i.succ 0 := by
      have hh := offdiag_norm_le M z hz i.succ 0 (Fin.succ_ne_zero i)
      have hmarks : Finset.Icc (-1 : ℤ) 1 = {-1,0,1} := by decide
      simpa only [Nat.cast_one, hmarks,
        Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0,1} : Finset ℤ)),
        Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)), Finset.sum_singleton,
        unsignedRate, add_assoc] using hh
    _ ≤ fastExit M := normalized_fastExit_bound M i
    _ = 0 := hA

theorem actualV_component_limit (m : ℕ → PhysicalThree) (M : PhysicalThree)
    (hcols : ColumnLimits m M) (z : ℂ) (i : Fin 2) :
    Tendsto (fun k => actualV (m k) z i) atTop (𝓝 (actualV M z i)) := by
  simpa only [columnScale, ite_eq_right (Fin.succ_ne_zero i), Complex.ofReal_one, div_one, actualV]
    using hcols z 0 i.succ

theorem actualE_component_limit (m : ℕ → PhysicalThree) (M : PhysicalThree)
    (hcols : ColumnLimits m M) (z : ℂ) (i j : Fin 2) :
    Tendsto (fun k => actualE (m k) z i j) atTop (𝓝 (actualE M z i j)) := by
  simpa only [columnScale, ite_eq_right (Fin.succ_ne_zero j), Complex.ofReal_one, div_one, actualE]
    using hcols z i.succ j.succ

private theorem inverse_scale_limit (m : ℕ → PhysicalThree)
    (hscale : Tendsto (fun k => diagonalRate (m k) 0) atTop atTop) :
    Tendsto (fun k => ((diagonalRate (m k) 0 : ℝ) : ℂ)⁻¹) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] using
    (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp hscale)

private theorem divide_from_scaled_limit (f D : ℕ → ℂ) (d : ℕ → ℝ) (D₀ : ℂ)
    (hD₀ : D₀ ≠ 0) (hd : ∀ᶠ k in atTop, d k ≠ 0)
    (hD : Tendsto (fun k => D k / (d k : ℂ)) atTop (𝓝 D₀))
    (hf : Tendsto (fun k => f k / (d k : ℂ)) atTop (𝓝 0)) :
    Tendsto (fun k => f k / D k) atTop (𝓝 0) := by
  have h := hf.div hD hD₀
  rw [zero_div] at h
  apply h.congr'
  filter_upwards [hd] with k hk
  exact div_div_div_cancel_right₀ (Complex.ofReal_ne_zero.mpr hk) _ _

theorem lost_mass_chart_of_limits (m : ℕ → PhysicalThree) (M : PhysicalThree)
    (hcols : ColumnLimits m M)
    (hscale : Tendsto (fun k => diagonalRate (m k) 0) atTop atTop)
    (ha : Tendsto (fun k => fastExit (m k) / diagonalRate (m k) 0) atTop (𝓝 0))
    (z : ℂ) (hz : ‖z‖ = 1) (hz₁ : z ≠ 1) :
    PointwiseChart m z (actualE M z) 0 0 := by
  obtain ⟨hA,hdM⟩ := limit_fastExit_zero_and_diagonal_one m M hcols hscale ha
  let d := fun k => diagonalRate (m k) 0
  let D := fun k => actualD (m k) z
  have hD : Tendsto (fun k => D k / (d k : ℂ)) atTop (𝓝 (actualD M z)) :=
    actualD_ratio_limit m M hcols z
  have hDpos : 0 < (actualD M z).re := by
    rw [normalizedD_real_part M hA hdM z hz]
    exact div_pos (sub_pos.mpr (unitCircle_re_lt_one hz hz₁)) (by norm_num)
  have hD₀ : actualD M z ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hDpos
    exact (lt_irrefl 0) hDpos
  have huM := actualU_zero_on_circle M z hz hA
  have hdi := inverse_scale_limit m hscale
  have hdn := scale_eventually_nonzero m hscale
  have hU : Tendsto (fun k => physicalChartU (m k) z) atTop (𝓝 (0 : Vec)) := by
    apply tendsto_pi_nhds.2
    intro i
    have hraw : Tendsto (fun k => actualU (m k) z i / (d k : ℂ)) atTop (𝓝 0) := by
      have h := hcols z i.succ 0
      change Tendsto (fun k => actualU (m k) z i / (columnScale (m k) 0 : ℂ)) atTop
        (𝓝 (actualU M z i)) at h
      simpa [columnScale, d, huM] using h
    exact divide_from_scaled_limit (fun k => actualU (m k) z i) D d _ hD₀ hdn hD hraw
  have hV : Tendsto (fun k => physicalChartV (m k) z) atTop (𝓝 (0 : Vec)) := by
    apply tendsto_pi_nhds.2
    intro i
    have hraw : Tendsto (fun k => actualV (m k) z i / (d k : ℂ)) atTop (𝓝 0) := by
      simpa only [d, div_eq_mul_inv, mul_zero] using (actualV_component_limit m M hcols z i).mul hdi
    exact divide_from_scaled_limit (fun k => actualV (m k) z i) D d _ hD₀ hdn hD hraw
  have hC : Tendsto (fun k => physicalChartC (m k) z) atTop (𝓝 (actualE M z)) := by
    apply tendsto_pi_nhds.2
    intro i
    apply tendsto_pi_nhds.2
    intro j
    have hUi : Tendsto (fun k => physicalChartU (m k) z i) atTop (𝓝 0) := tendsto_pi_nhds.1 hU i
    have h := (actualE_component_limit m M hcols z i j).add
      (hUi.mul (actualV_component_limit m M hcols z j))
    simp only [zero_mul, add_zero] at h
    apply h.congr
    intro k
    simp only [physicalChartC, correctedCenter, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      vecMulVec_apply, physicalChartU, normalized, div_eq_mul_inv]
    ring
  have hE₀ : Tendsto (fun k => actualE (m k) z 0 0 / (d k : ℂ)) atTop (𝓝 0) := by
    simpa only [d, div_eq_mul_inv, mul_zero] using (actualE_component_limit m M hcols z 0 0).mul hdi
  have hE₁ : Tendsto (fun k => actualE (m k) z 1 1 / (d k : ℂ)) atTop (𝓝 0) := by
    simpa only [d, div_eq_mul_inv, mul_zero] using (actualE_component_limit m M hcols z 1 1).mul hdi
  have hTr : Tendsto (fun k => ((m k).tilted z).trace / (d k : ℂ)) atTop (𝓝 (-(actualD M z))) := by
    have h := (hD.neg.add hE₀).add hE₁
    simp only [add_zero] at h
    apply h.congr
    intro k
    rw [actual_trace_split]
    simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, add_assoc, add_div, neg_div, D]
  have hTr' : Tendsto (fun k => ((m k).tilted z).trace.re / d k) atTop (𝓝 (-(actualD M z).re)) := by
    simpa only [Function.comp_def, Complex.div_ofReal_re, Complex.neg_re] using
      (Complex.continuous_re.tendsto _).comp hTr
  exact ⟨⟨actualD M z,hD₀,hD⟩,⟨-(actualD M z).re,neg_lt_zero.mpr hDpos,hTr'⟩,hU,hV,hC⟩

end C153.BoundedLostMass
