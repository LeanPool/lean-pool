/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.BoundedLostMassLimits

public import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! # C.6: rigorous denominator replacement on each fixed annular band -/

@[expose] public section

noncomputable section
open Matrix Set Filter Finset
open scoped Matrix.Norms.Operator Topology BigOperators

namespace C153.FastPairC6
open C153.BoundedLostMass C153.FiniteSampleCH C153.ThreeStateC1
open C153.RegularFastSlow C153.RegularTwoState

/-- The largest signed diagonal magnitude at parity, after relabeling. -/
abbrev d₁ (m : PhysicalThree) : ℝ := diagonalRate m 0
/-- The middle signed diagonal magnitude at parity, after relabeling. -/
abbrev d₂ (m : PhysicalThree) : ℝ := diagonalRate m 1
/-- The smallest signed diagonal magnitude at parity, after relabeling. -/
abbrev d₃ (m : PhysicalThree) : ℝ := diagonalRate m 2

/-- Literal checked C.1 hypotheses, in printed d₁,d₂,d₃ order. -/
structure PairHypotheses (m : PhysicalThree) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  order12 : d₂ m ≤ d₁ m
  order23 : d₃ m ≤ d₂ m
  positive₂ : 0 < d₂ m
  minor12 : principalMinor m 0 1 ≤ K*d₁ m
  minor13 : principalMinor m 0 2 ≤ K*d₁ m

/-- The closed reciprocal annulus bounding the Fourier point and its inverse. -/
def band (R : ℝ) : Set ℂ := {z | z ≠ 0 ∧ ‖z‖ ≤ R ∧ ‖z⁻¹‖ ≤ R}

/-- The physical marked rate Laurent polynomial for two phase indices. -/
def rateLaurent (m : PhysicalThree) (i j : Fin 3) (z : ℂ) : ℂ :=
  ∑ r ∈ Finset.Icc (-1 : ℤ) 1, (m.rates i j r : ℂ)*z^r

theorem actual_offdiag_Laurent (m : PhysicalThree) {i j : Fin 3} (hij : i ≠ j) (z : ℂ) :
    m.tilted z i j = rateLaurent m i j z := by
  simp only [Model.tilted, Nat.cast_one, ite_eq_right hij, sub_zero, rateLaurent]

theorem norm_rateLaurent_le (m : PhysicalThree) (i j : Fin 3)
    (R : ℝ) (hR : 1 ≤ R) (z : ℂ) (hz : z ∈ band R) :
    ‖rateLaurent m i j z‖ ≤ R * unsignedRate m i j := by
  have hm : Finset.Icc (-1 : ℤ) 1 = {-1,0,1} := by decide
  have hzpow (r : ℤ) (hr : r ∈ Finset.Icc (-1 : ℤ) 1) : ‖z^r‖ ≤ R := by
    obtain ⟨h₁,h₃⟩ := Finset.mem_Icc.mp hr
    have h : r = -1 ∨ r = 0 ∨ r = 1 := by omega
    rcases h with rfl|rfl|rfl
    · simpa only [_root_.zpow_neg, zpow_one] using hz.2.2
    · simpa only [zpow_zero, norm_one] using hR
    · simpa only [zpow_one] using hz.2.1
  unfold rateLaurent
  calc
    _ ≤ ∑ r ∈ Finset.Icc (-1 : ℤ) 1, ‖(m.rates i j r : ℂ)*z^r‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ Finset.Icc (-1 : ℤ) 1, R*m.rates i j r := by
      apply Finset.sum_le_sum
      intro r hr
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (m.rates_nonneg i j r), mul_comm R]
      exact mul_le_mul_of_nonneg_left (hzpow r hr) (m.rates_nonneg _ _ _)
    _ = _ := by
      rw [← Finset.mul_sum, hm]
      congr 1
      norm_num [unsignedRate, Finset.sum_insert, add_assoc]

theorem fastExit_breakdown (m : PhysicalThree) :
    fastExit m = unsignedRate m 1 0 + unsignedRate m 2 0 := by
  have hf : (Finset.univ : Finset (Fin 3)).erase 0 = {1,2} := by decide
  unfold fastExit
  rw [hf]
  simp [Finset.sum_insert]

theorem fast_diagonal_breakdown (m : PhysicalThree) :
    d₁ m = fastExit m + selfOddTwice m 0 := rfl

theorem fastExit_gap_eq (m : PhysicalThree) :
    d₁ m - fastExit m = selfOddTwice m 0 := by
  rw [fast_diagonal_breakdown]
  ring

theorem selfOdd_nonneg (m : PhysicalThree) (j : Fin 3) : 0 ≤ selfOddTwice m j :=
  mul_nonneg (by norm_num) (add_nonneg (m.rates_nonneg j j (-1)) (m.rates_nonneg j j 1))

theorem fastExit_deficit_bound (m : PhysicalThree) (K : ℝ) (h : PairHypotheses m K) :
    0 ≤ d₁ m - fastExit m ∧
    d₁ m - fastExit m ≤ K*d₁ m/d₂ m ∧
    unsignedRate m 2 0 ≤ K*d₁ m/d₂ m := by
  obtain ⟨_, hs, _, _⟩ := fastPair_bounds_C3 m h.order12 h.order23 h.positive₂ h.minor12 h.minor13
  have ha := unsignedRate_nonneg m 2 0
  have hh := selfOdd_nonneg m 0
  rw [fastExit_gap_eq]
  exact ⟨hh, (le_add_of_nonneg_left ha).trans hs, (le_add_of_nonneg_right hh).trans hs⟩

theorem fastExit_half_of_diagonal (m : PhysicalThree) (K : ℝ) (h : PairHypotheses m K)
    (hlarge : 2 * K ≤ d₂ m) : d₁ m/2 ≤ fastExit m := by
  obtain ⟨_,hgap,_⟩ := fastExit_deficit_bound m K h
  have hk : K / d₂ m ≤ 1/2 := (div_le_iff₀ h.positive₂).2 (by linarith)
  have h₁ : 0 ≤ d₁ m := (h.positive₂.le.trans h.order12)
  have hb : K*d₁ m/d₂ m ≤ d₁ m/2 := by
    calc
      K*d₁ m/d₂ m = (K/d₂ m)*d₁ m := by ring
      _ ≤ (1/2:ℝ)*d₁ m := mul_le_mul_of_nonneg_right hk h₁
      _ = _ := by ring
  linarith

theorem D_sub_exit_exact (m : PhysicalThree) (z : ℂ) :
    actualD m z - (fastExit m : ℂ) =
      (m.rates 0 0 1 : ℂ)*(1-z) + (m.rates 0 0 (-1) : ℂ)*(1-z⁻¹) := by
  have hA : (∑ i ∈ (Finset.univ : Finset (Fin 3)).erase 0, (unsignedRate m i 0 : ℂ)) =
      (fastExit m : ℂ) := by rw [fastExit, Complex.ofReal_sum]
  rw [actual_D_formula, hA]
  ring

theorem D_sub_exit_self_bound (m : PhysicalThree) (R : ℝ) (z : ℂ) (hz : z ∈ band R) :
    ‖actualD m z - (fastExit m : ℂ)‖ ≤ (1+R)*selfOddTwice m 0/2 := by
  have h₁ : ‖(1:ℂ)-z‖ ≤ 1+R := by
    simpa only [norm_one] using ((norm_sub_le (1:ℂ) z).trans (add_le_add (le_refl ‖(1:ℂ)‖) hz.2.1))
  have h₂ : ‖(1:ℂ)-z⁻¹‖ ≤ 1+R := by
    simpa only [norm_one] using ((norm_sub_le (1:ℂ) z⁻¹).trans
      (add_le_add (le_refl ‖(1:ℂ)‖) hz.2.2))
  rw [D_sub_exit_exact]
  apply (norm_add_le _ _).trans
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (m.rates_nonneg 0 0 1), abs_of_nonneg (m.rates_nonneg 0 0 (-1))]
  calc
    _ ≤ m.rates 0 0 1*(1+R) + m.rates 0 0 (-1)*(1+R) :=
      add_le_add (mul_le_mul_of_nonneg_left h₁ (m.rates_nonneg 0 0 1))
        (mul_le_mul_of_nonneg_left h₂ (m.rates_nonneg 0 0 (-1)))
    _ = _ := by unfold selfOddTwice; ring

theorem D_sub_exit_scaled_bound (m : PhysicalThree) (K R : ℝ) (h : PairHypotheses m K)
    (hR : 1 ≤ R) (hlarge : 2 * K ≤ d₂ m) (z : ℂ) (hz : z ∈ band R) :
    ‖actualD m z - (fastExit m : ℂ)‖ ≤ (1+R)*K*fastExit m/d₂ m := by
  obtain ⟨_,hgap,_⟩ := fastExit_deficit_bound m K h
  have hself : selfOddTwice m 0 ≤ K*d₁ m/d₂ m := by
    rwa [fastExit_gap_eq] at hgap
  have hf := fastExit_half_of_diagonal m K h hlarge
  have hR' : 0 ≤ 1+R := by linarith
  apply (D_sub_exit_self_bound m R z hz).trans
  calc
    _ ≤ (1+R)*(K*d₁ m/d₂ m)/2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hself hR') (by norm_num)
    _ = (1+R)*K*(d₁ m/2)/d₂ m := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hf (mul_nonneg hR' h.nonneg))
      h.positive₂.le

/-- The exact fixed-band quantitative D/a₁ estimate. -/
theorem D_ratio_error (m : PhysicalThree) (K R : ℝ) (h : PairHypotheses m K)
    (hR : 1 ≤ R) (hlarge : 2 * K ≤ d₂ m) (z : ℂ) (hz : z ∈ band R) :
    ‖actualD m z / (fastExit m : ℂ) - 1‖ ≤ (1+R)*K/d₂ m := by
  have hp : 0 < fastExit m := (half_pos (h.positive₂.trans_le h.order12)).trans_le
    (fastExit_half_of_diagonal m K h hlarge)
  have hA : (fastExit m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have he : actualD m z / (fastExit m : ℂ) - 1 = (actualD m z - (fastExit m : ℂ))/
      (fastExit m : ℂ) := by rw [sub_div, div_self hA]
  rw [he, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  apply (div_le_iff₀ hp).2
  calc
    _ ≤ (1+R)*K*fastExit m/d₂ m := D_sub_exit_scaled_bound m K R h hR hlarge z hz
    _ = _ := by ring

theorem large_implies_basic (m : PhysicalThree) (K R : ℝ) (hK : 0 ≤ K) (hR : 1 ≤ R)
    (hlarge : 2 * (1 + R) * K ≤ d₂ m) : 2*K ≤ d₂ m := by nlinarith

theorem D_norm_lower (m : PhysicalThree) (K R : ℝ) (h : PairHypotheses m K)
    (hR : 1 ≤ R) (hlarge : 2 * (1 + R) * K ≤ d₂ m) (z : ℂ) (hz : z ∈ band R) :
    fastExit m/2 ≤ ‖actualD m z‖ := by
  have hb := large_implies_basic m K R h.nonneg hR hlarge
  have hA : 0 < fastExit m := (half_pos (h.positive₂.trans_le h.order12)).trans_le
    (fastExit_half_of_diagonal m K h hb)
  have herr : ‖actualD m z / (fastExit m : ℂ)-1‖ ≤ 1/2 :=
    (D_ratio_error m K R h hR hb z hz).trans ((div_le_iff₀ h.positive₂).2 (by linarith))
  have ht := norm_le_insert' (1 : ℂ) (actualD m z / (fastExit m : ℂ))
  rw [norm_one, norm_sub_rev, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA] at ht
  have hh : 1/2 ≤ ‖actualD m z‖ / fastExit m := by linarith
  have hh' := (le_div_iff₀ hA).1 hh
  linarith

theorem U_norm_bound (m : PhysicalThree) (R : ℝ) (hR : 1 ≤ R)
    (z : ℂ) (hz : z ∈ band R) (i : Fin 2) :
    ‖actualU m z i‖ ≤ R*fastExit m := by
  change ‖m.tilted z i.succ 0‖ ≤ _
  rw [actual_offdiag_Laurent m (Fin.succ_ne_zero i)]
  exact (norm_rateLaurent_le m _ _ R hR z hz).trans
    (mul_le_mul_of_nonneg_left (normalized_fastExit_bound m i) (by linarith))

theorem V_norm_bound (m : PhysicalThree) (K R : ℝ) (h : PairHypotheses m K)
    (hR : 1 ≤ R) (z : ℂ) (hz : z ∈ band R) (j : Fin 2) :
    ‖actualV m z j‖ ≤ R*d₂ m := by
  change ‖m.tilted z 0 j.succ‖ ≤ _
  have hj := Ne.symm (Fin.succ_ne_zero j)
  rw [actual_offdiag_Laurent m hj]
  have hdiag : diagonalRate m j.succ ≤ d₂ m := by
    fin_cases j
    · exact le_rfl
    · exact h.order23
  exact (norm_rateLaurent_le m _ _ R hR z hz).trans
    (mul_le_mul_of_nonneg_left ((unsignedRate_le_diagonal m hj).trans hdiag) (by linarith))

/-- The Schur center using the physical outgoing rate as denominator. -/
def exitCenter (m : PhysicalThree) (z : ℂ) : Mat :=
  correctedCenter (fastExit m : ℂ) (actualE m z) (actualU m z) (actualV m z)

theorem denominator_replacement_exact (m : PhysicalThree) (z : ℂ)
    (hD : actualD m z ≠ 0) (hA : (fastExit m : ℂ) ≠ 0) (i j : Fin 2) :
    physicalChartC m z i j - exitCenter m z i j =
      (actualU m z i * actualV m z j)*((fastExit m : ℂ)-actualD m z)/
        (actualD m z * (fastExit m : ℂ)) := by
  simp only [physicalChartC, exitCenter, correctedCenter, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, vecMulVec_apply]
  field_simp
  ring

/-- Exact uniform O(1) denominator replacement in every entry, including
the printed (C6) large product. No bounded-h assumption is used here. -/
theorem denominator_replacement_bound (m : PhysicalThree) (K R : ℝ)
    (h : PairHypotheses m K) (hR : 1 ≤ R) (hlarge : 2 * (1 + R) * K ≤ d₂ m)
    (z : ℂ) (hz : z ∈ band R) (i j : Fin 2) :
    ‖physicalChartC m z i j - exitCenter m z i j‖ ≤ 2*R^2*(1+R)*K := by
  let A := fastExit m
  have hb := large_implies_basic m K R h.nonneg hR hlarge
  have hA : 0 < A := (half_pos (h.positive₂.trans_le h.order12)).trans_le
    (fastExit_half_of_diagonal m K h hb)
  have hD := D_norm_lower m K R h hR hlarge z hz
  have hd : 0 < ‖actualD m z‖ := (half_pos hA).trans_le hD
  have hu := U_norm_bound m R hR z hz i
  have hv := V_norm_bound m K R h hR z hz j
  have hE := D_sub_exit_scaled_bound m K R h hR hb z hz
  have hr : 0 ≤ R := by linarith
  have hq : 0 ≤ 1+R := by linarith
  rw [denominator_replacement_exact m z (norm_pos_iff.mp hd)
    (Complex.ofReal_ne_zero.mpr hA.ne') i j,
    norm_div, norm_mul, norm_mul, norm_mul, norm_sub_rev ((fastExit m : ℂ)) (actualD m z),
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA]
  apply (div_le_iff₀ (mul_pos hd hA)).2
  calc
    _ ≤ (R*A*(R*d₂ m))*((1+R)*K*A/d₂ m) :=
      mul_le_mul (mul_le_mul hu hv (norm_nonneg _) (mul_nonneg hr hA.le)) hE (norm_nonneg _)
        (mul_nonneg (mul_nonneg hr hA.le) (mul_nonneg hr h.positive₂.le))
    _ = (2*R^2*(1+R)*K)*(A/2*A) := by
      field_simp [h.positive₂.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD hA.le)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg R)) hq) h.nonneg)

/-- Along the actual unbounded-d₂ branch, D/a₁→1 uniformly on each fixed
annular band. This statement does not presume any bound on h. -/
theorem D_ratio_uniform (m : ℕ → PhysicalThree) (K R : ℝ) (hR : 1 ≤ R)
    (h : ∀ᶠ k in atTop, PairHypotheses (m k) K)
    (hd₂ : Tendsto (fun k => d₂ (m k)) atTop atTop) :
    TendstoUniformlyOn (fun k z => actualD (m k) z / (fastExit (m k) : ℂ))
      (fun _ => 1) atTop (band R) := by
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  have hlim : Tendsto (fun k => (1+R)*K/d₂ (m k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hd₂)
  filter_upwards [h, tendsto_atTop.1 hd₂ (2*K), (tendsto_order.1 hlim).2 ε hε]
    with k hk hlarge hs z hz
  rw [dist_eq_norm, norm_sub_rev]
  exact (D_ratio_error (m k) K R hk hR hlarge z hz).trans_lt hs

end C153.FastPairC6
