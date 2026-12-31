/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.CorContact.Defs
public import LeanPool.FPPFluctuations.Lattice.CorRate.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.CorContact.Measurable
import LeanPool.FPPFluctuations.Lattice.CorContact.Preliminary
import LeanPool.FPPFluctuations.Lattice.CorMain.Iteration
import LeanPool.FPPFluctuations.Lattice.CorMain.Rate
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb
import LeanPool.FPPFluctuations.Lattice.StrictCmp.HighEdges
import LeanPool.FPPFluctuations.Lattice.StrictCmp

/-! Uniform contact-mass bounds in the three lattice charts, from corridors.tex, lines 496–520. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

private theorem cor_main_bound_dyadic_term {J W : ℝ → ℝ≥0∞}
    {θ h₀ C u : ℝ} {Q : ℝ≥0∞} (n : ℕ) (hC : 2 ≤ C)
    (hQ : 1 ≤ Q) (hbound : ∀ h ≥ h₀, J h ≤ Q * W h)
    (hpoly : ∀ h ≥ h₀, (1 + h) ^ 3 ≤ corMainMajorant θ h)
    (hW : ∀ h, W h = ENNReal.ofReal (corMainMajorant θ h))
    (hr : h₀ ≤ (2 : ℝ) ^ n)
    (hu : 0 ≤ u) (hkernel : u * corMainMajorant θ (C * (2 : ℝ) ^ n) ≤ ((2 : ℝ) ^ n)⁻¹) :
    ENNReal.ofReal u * (((2 : ℝ≥0∞) ^ n) ^ 3 + J (C * (2 : ℝ) ^ n)) ≤
      (2 * Q) * ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  let r := (2 : ℝ) ^ n
  have hr₀ : 0 < r := by positivity
  have hCr : r ≤ C * r := le_mul_of_one_le_left hr₀.le (by linarith)
  have hcub : r ^ 3 ≤ corMainMajorant θ (C * r) :=
    (pow_le_pow_left₀ hr₀.le (by linarith) 3).trans (hpoly _ (hr.trans hCr))
  have hpow : ENNReal.ofReal r = (2 : ℝ≥0∞) ^ n := by
    simp only [r, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  have hcub' : ((2 : ℝ≥0∞) ^ n) ^ 3 ≤ W (C * r) := by
    rw [← hpow, ← ENNReal.ofReal_pow hr₀.le, hW]
    exact ENNReal.ofReal_le_ofReal hcub
  have hJ := hbound (C * r) (hr.trans hCr)
  have hsum : ((2 : ℝ≥0∞) ^ n) ^ 3 + J (C * r) ≤ (2 * Q) * W (C * r) := by
    have hc : W (C * r) ≤ Q * W (C * r) := by
      simpa only [one_mul] using mul_le_mul' hQ (le_refl (W (C * r)))
    calc
      _ ≤ Q * W (C * r) + Q * W (C * r) := add_le_add (hcub'.trans hc) hJ
      _ = _ := by rw [← two_mul, mul_assoc]
  calc
    _ ≤ ENNReal.ofReal u * ((2 * Q) * W (C * r)) := mul_le_mul' le_rfl hsum
    _ = (2 * Q) * ENNReal.ofReal (u * corMainMajorant θ (C * r)) := by
      rw [hW, ENNReal.ofReal_mul hu, mul_left_comm]
    _ ≤ _ := by
      rw [← hpow, ← ENNReal.ofReal_inv_of_pos hr₀]
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hkernel)

private theorem cor_main_dyadic_budget (Q : ℝ≥0∞) (j : ℕ) (hj : 12 ≤ (2 : ℝ) ^ j) :
    (2 * Q) * ((2 : ℝ≥0∞) ^ j)⁻¹ + (2 * Q) * ((2 : ℝ≥0∞) ^ j)⁻¹ * 2 ≤ Q / 2 := by
  have hj' : (12 : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ j := by
    simpa only [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      using ENNReal.ofReal_le_ofReal hj
  have hinv := ENNReal.inv_le_inv.mpr hj'
  calc
    _ ≤ (2 * Q) * (12 : ℝ≥0∞)⁻¹ + (2 * Q) * (12 : ℝ≥0∞)⁻¹ * 2 :=
      add_le_add (mul_le_mul' le_rfl hinv) (mul_le_mul' (mul_le_mul' le_rfl hinv) le_rfl)
    _ = Q * (2 * (12 : ℝ≥0∞)⁻¹ + 2 * (12 : ℝ≥0∞)⁻¹ * 2) := by ring
    _ = Q / 2 := by
      rw [div_eq_mul_inv]
      congr 1
      have he := congrArg ENNReal.ofReal
        (show (2 : ℝ) * 12⁻¹ + 2 * 12⁻¹ * 2 = 2⁻¹ by norm_num)
      simpa only [ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 2 * 12⁻¹)
        (by norm_num : (0 : ℝ) ≤ 2 * 12⁻¹ * 2),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2 * 12⁻¹),
        ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 12),
        ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat] using he

theorem corContactMass_le_exp_of_inputs
    (h_corContactMass_le_recurrence_of_rate_witness :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1))
        (_hgap : ∃ c : ℝ, 0 < c ∧ ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights
          P F →
          ∀ μ : PtNorm 1, IsTimeConstant P μ → ∀ a b : ℝ,
            ((minWeight F : ℝ) + c) * (|a| + |b|) ≤ μ.val (pt2 a b)) (P : Measure (Config 1))
              [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (κ : ℝ) (_hκ : 0 < κ),
        ∃ aMax C c D M : ℝ, 0 < aMax ∧ 2 ≤ C ∧ 0 < c ∧ 1 ≤ D ∧ 1 ≤ M ∧
          ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
          ∀ (S T : Finset ℤ) (G H f : ℤ → ℝ),
            corOrderedOffers S T G H (corVertical μ k - κ) →
            (∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|) →
            ∀ (b L h : ℝ) (j : ℕ), 0 < b → b ≤ 1 → 2 ≤ L → C * (L / b) ^ D ≤ h →
              let R : ℕ := 2 ^ j
              let ℓ := ⌈L * h⌉₊
              C * ℓ ≤ (R : ℝ) →
              (∀ z : {z : Vertex 1 // z ≠ 0}, corRadius k z.val = ℓ →
                ∃ a ∈ Ioo 0 aMax,
                  corRate P μ k z a = ((b * h / ℓ : ℝ) : EReal) ∧
                  ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ a →
                    corRate P μ k z t ≤ corRate P μ k z s +
                      ((b / (100 * M) * (t - s) : ℝ) : EReal)) →
              corContactMass P k N S T G H f h ≤
                ENNReal.ofReal (C * (R : ℝ) ^ 6 * Real.exp ((6 / 5 : ℝ) * b * h)) +
                ENNReal.ofReal (C * Real.exp (-(c * R / L ^ D))) *
                  ((R : ℝ≥0∞) ^ 3 + corContactMass P k N S T G H f (C * R)) +
                ∑' i : ℕ, ENNReal.ofReal (C * Real.exp (-(c * (2 : ℝ) ^ (j + i)))) *
                  (((2 : ℝ≥0∞) ^ (j + i)) ^ 3 +
                    corContactMass P k N S T G H f (C * (2 : ℝ) ^ (j + i))))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ ε : ℝ) (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
      ∀ (S T : Finset ℤ) (G H f : ℤ → ℝ),
        corOrderedOffers S T G H (corVertical μ k - κ) →
        (∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|) →
        ∀ h : ℝ, 1 ≤ h →
          corContactMass P k N S T G H f h ≤ ENNReal.ofReal (C * Real.exp (ε * h)) := by
  obtain ⟨aMax, C, c, D, M, haMax, hC, hc, hD, hM, hrec⟩ :=
    h_corContactMass_le_recurrence_of_rate_witness F hexp
      (zero_atom_lt_bondCriticalProb_of_minWeight hatom) (exists_gap_of_atom_lt_half F hatom) P hP
      μ hμ κ hκ
  obtain ⟨p, b₀, hp, hb₀, hrate⟩ :=
    cor_main_exists_rate_witness F hexp hatom P hP μ hμ aMax M haMax hM
  let θ := (4 * p)⁻¹
  have hθ : 0 < θ := by
    have : 0 < p := by linarith
    dsimp [θ]
    positivity
  have hεsmall : ∀ᶠ h in atTop, corMainB θ h < ε / 10 :=
    (cor_main_tendsto_b hθ).eventually (gt_mem_nhds (by positivity))
  obtain ⟨h₀, hcut⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (12 : ℝ)).and
      ((cor_main_eventually_dyadic_bounds hp (θ := θ) rfl hC hD hc hb₀).and
        ((cor_main_eventually_poly_le_majorant hp (θ := θ) rfl).and hεsmall)))
  let H₀ := max 12 h₀
  have hH₀ : 12 ≤ H₀ := le_max_left _ _
  have hcut' (h : ℝ) (hh : H₀ ≤ h) := hcut h ((le_max_right _ _).trans hh)
  have hpoly (h : ℝ) (hh : H₀ ≤ h) := (hcut' h hh).2.2.1
  let W (h : ℝ) := ENNReal.ofReal (corMainMajorant θ h)
  let A := 2 * corMainMajorant θ H₀ + 2
  have hA : 0 < A := by dsimp [A, corMainMajorant]; positivity
  refine ⟨A, hA, fun k N hk hN S T G H f hST hf => ?_⟩
  let J := corContactMass P k N S T G H f
  obtain ⟨B, hB, hpre⟩ := corContactMass_le_poly F hexp (zero_atom_lt_bondCriticalProb_of_minWeight
    hatom) P hP μ hμ κ hκ k N hk hN S T G H f hST hf
  have hW₀ (h : ℝ) (_hh : H₀ ≤ h) : W h ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hWfin (h : ℝ) (_hh : H₀ ≤ h) : W h ≠ ⊤ := ENNReal.ofReal_ne_top
  have hproxy : ∃ B' : ℝ≥0∞, B' ≠ ⊤ ∧ ∀ h ≥ H₀, J h ≤ B' * W h := by
    refine ⟨ENNReal.ofReal B, ENNReal.ofReal_ne_top, fun h hh => ?_⟩
    rw [show W h = ENNReal.ofReal (corMainMajorant θ h) by rfl, ← ENNReal.ofReal_mul hB.le]
    exact (hpre h (by linarith)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hpoly h hh) hB.le))
  have hstep (Q : ℝ≥0∞) (hQ : 1 ≤ Q) (hbound : ∀ h ≥ H₀, J h ≤ Q * W h)
      (h : ℝ) (hh : H₀ ≤ h) : J h ≤ (1 + Q / 2) * W h := by
    have hh₀ : 1 ≤ h := by linarith
    have hdata := (hcut' h hh).2.1
    obtain ⟨j, hb, hbb, hb1, hL, hsize, hR, hfirst, htail⟩ := hdata
    let b := corMainB θ h
    let L := corMainL p θ h
    let ℓ := ⌈L * h⌉₊
    let R := (2 : ℝ) ^ j
    have hcast : ((2 ^ j : ℕ) : ℝ) = R := by push_cast; rfl
    have hcast' : ((2 ^ j : ℕ) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ j := by push_cast; rfl
    have hw := hrate k hk b h ℓ hb hbb hb1 (by linarith)
      (Nat.le_ceil _)
    have hj := hrec k N hk hN S T G H f hST hf b L h j hb hb1 hL hsize
      (by rw [hcast]; exact hR) (fun z _hz => hw z)
    rw [hcast, hcast'] at hj
    have hterm₁ := cor_main_bound_dyadic_term j hC hQ hbound hpoly (fun _ => rfl)
      (hh.trans (htail R le_rfl).1) (mul_nonneg (by linarith) (Real.exp_nonneg _))
      (htail R le_rfl).2.1
    have hterm₂ (i : ℕ) :
        ENNReal.ofReal (C * Real.exp (-(c * (2 : ℝ) ^ (j + i)))) *
          (((2 : ℝ≥0∞) ^ (j + i)) ^ 3 + J (C * (2 : ℝ) ^ (j + i))) ≤
          (2 * Q) * ((2 : ℝ≥0∞) ^ (j + i))⁻¹ := by
      have hir : R ≤ (2 : ℝ) ^ (j + i) := pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
      obtain ⟨hi, _, hki⟩ := htail _ hir
      exact cor_main_bound_dyadic_term (j + i) hC hQ hbound hpoly (fun _ => rfl)
        (hh.trans hi) (mul_nonneg (by linarith) (Real.exp_nonneg _)) hki
    have hWone : 1 ≤ W h := by
      rw [show W h = ENNReal.ofReal (corMainMajorant θ h) by rfl, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal
        (Real.one_le_exp (mul_nonneg (by norm_num) (mul_nonneg hb.le (zero_le_one.trans hh₀))))
    have hj₁₂ : 12 ≤ R := hH₀.trans (hh.trans (htail R le_rfl).1)
    have hsum := tsum_le_tsum hterm₂
    rw [cor_main_dyadic_tsum] at hsum
    have hrest := (add_le_add hterm₁ hsum).trans (cor_main_dyadic_budget Q j hj₁₂)
    rw [add_assoc] at hj
    calc
      J h ≤ _ := hj
      _ ≤ W h + Q / 2 := add_le_add (ENNReal.ofReal_le_ofReal hfirst) hrest
      _ ≤ (1 + Q / 2) * W h := by
        rw [add_mul, one_mul]
        exact add_le_add le_rfl (by
          simpa only [mul_one] using mul_le_mul' (le_refl (Q / 2)) hWone)
  have hmajor := cor_main_le_two_of_contract J W H₀ hW₀ hWfin hproxy hstep
  intro h hh
  by_cases hu : H₀ ≤ h
  · have hbε := (hcut' h hu).2.2.2
    have hWε : corMainMajorant θ h ≤ Real.exp (ε * h) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right hbε.le (zero_le_one.trans hh)
      linarith
    refine (hmajor h hu).trans ?_
    change 2 * ENNReal.ofReal (corMainMajorant θ h) ≤ _
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hWε (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (by
        dsimp [A]
        have hp₀ : 0 ≤ corMainMajorant θ H₀ := Real.exp_nonneg _
        linarith only [hp₀]) (Real.exp_nonneg _)))
  · have hm := corContactMass_mono P k N S T G H f (le_of_not_ge hu)
    refine hm.trans ((hmajor H₀ le_rfl).trans ?_)
    change 2 * ENNReal.ofReal (corMainMajorant θ H₀) ≤ _
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply ENNReal.ofReal_le_ofReal
    exact (show 2 * corMainMajorant θ H₀ ≤ A by dsimp [A]; linarith).trans
      (le_mul_of_one_le_right hA.le (Real.one_le_exp (mul_nonneg hε.le (zero_le_one.trans hh))))

end FPPLattice
