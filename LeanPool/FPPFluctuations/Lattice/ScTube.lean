/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.ScTail.Defs
public import LeanPool.FPPFluctuations.Lattice.ScWidth.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.Algebra.Order.Round
import LeanPool.FPPFluctuations.Lattice.ScTube.UniformTail
import LeanPool.FPPFluctuations.Lattice.ScTail.Basic
import LeanPool.FPPFluctuations.Lattice.ScMain
import LeanPool.FPPFluctuations.Lattice.ScTightLoc
import LeanPool.FPPFluctuations.Lattice.ScWidth.Bounds
import LeanPool.FPPFluctuations.Lattice.ScWidth.Spec
import LeanPool.FPPFluctuations.Lattice.ScScale.Decay
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPFluctuations.Lattice.StrictCmp.HighEdges

/-! Geodesic confinement at the unamplified transverse scale (scales.tex, lines 608–624). -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

private theorem scTube_width_le_mul (μ : PtNorm 1) {n Q Q' b : ℝ} (hn : 0 < n)
    (hQ : 0 < Q) (hQ' : 0 < Q') (hb : 1 ≤ b) (hQQ' : Q' ≤ b * Q) (t : ℝ) :
    scWidth μ n t Q' ≤ b * scWidth μ n t Q := by
  let w := scWidth μ n t Q
  let W := scWidth μ n t Q'
  obtain ⟨hw, heq⟩ := scWidth_spec μ hn hQ t
  obtain ⟨hW, heq'⟩ := scWidth_spec μ hn hQ' t
  change 0 < w at hw
  change 0 < W at hW
  change n * secondDiff μ t (w / n) = Q at heq
  change n * secondDiff μ t (W / n) = Q' at heq'
  change W ≤ b * w
  by_contra! hlt
  have hr : 1 ≤ W / w := hb.trans ((le_div_iff₀ hw).2 hlt.le)
  have hr₀ := zero_lt_one.trans_le hr
  have hs := secondDiff_div_le μ t (div_nonneg hW.le hn.le) hr
  rw [show W / n / (W / w) = w / n by field_simp [hn.ne', hw.ne', hW.ne']] at hs
  have hh := mul_le_mul_of_nonneg_left ((le_div_iff₀ hr₀).mp hs) hn.le
  rw [← mul_assoc, heq, heq', ← mul_div_assoc] at hh
  have hc : Q * W ≤ w * Q' := by
    simpa only [mul_comm Q' w] using (div_le_iff₀ hw).mp hh
  have he : Q * W ≤ Q * (b * w) := calc
    _ ≤ w * Q' := hc
    _ ≤ w * (b * Q) := mul_le_mul_of_nonneg_left hQQ' hw.le
    _ = _ := by ring
  exact hlt.not_ge (le_of_mul_le_mul_left he hQ)

private theorem scTube_round_error (n : ℕ) (t : ℝ) :
    |(round ((n : ℝ) * t) : ℝ) - t * n| ≤ 1 / 2 := by
  rw [mul_comm t, abs_sub_comm]
  exact abs_sub_round _

private theorem scTube_reduced_le (c : ScStripFrame) (μ : PtNorm 1) {cost K k : ℝ}
    (hk : 0 < k) (hkQ : k ≤ c.Q) (hb : |c.secant μ| ≤ μ.val (pt2 0 1))
    (hcost : cost - c.n * slopeCost μ c.t ≤ K * c.Q) :
    c.reduced μ 0 (vtx c.n (round ((c.n : ℝ) * c.t))) cost ≤
      K + (μ.val (pt2 0 1) / 2) / k := by
  let y := round ((c.n : ℝ) * c.t)
  have hcorr : -(c.secant μ * ((y : ℝ) - c.t * c.n)) ≤ μ.val (pt2 0 1) / 2 := calc
    _ ≤ |c.secant μ * ((y : ℝ) - c.t * c.n)| := neg_le_abs _
    _ ≤ μ.val (pt2 0 1) * (1 / 2) := by
      rw [abs_mul]
      exact mul_le_mul hb (scTube_round_error c.n c.t) (abs_nonneg _) (apply_nonneg _ _)
    _ = _ := by ring
  have hcorrQ : μ.val (pt2 0 1) / 2 ≤ ((μ.val (pt2 0 1) / 2) / k) * c.Q := calc
    _ = ((μ.val (pt2 0 1) / 2) / k) * k := (div_mul_cancel₀ _ hk.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hkQ (by positivity)
  unfold ScStripFrame.reduced
  simp only [sub_zero, scLinear, vtx, Int.cast_natCast]
  apply (div_le_iff₀ c.hQ).2
  change cost - (c.n * slopeCost μ c.t + c.secant μ * ((y : ℝ) - c.t * c.n)) ≤ _
  linarith only [hcost, hcorr, hcorrQ]

private theorem scTube_exp_neg_eight_le : Real.exp (-8) ≤ 1 / 8 := by
  rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos _) (by norm_num : 0 < (8 : ℝ))]
  have h := Real.add_one_le_exp (8 : ℝ)
  linarith only [h]

private theorem scTube_measure_good {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {G E₁ E₂ : Set Ω}
    (h₁ : P E₁ ≤ ENNReal.ofReal (1 / 8)) (h₂ : P E₂ ≤ ENNReal.ofReal (1 / 8))
    (hcover : G ∪ (E₁ ∪ E₂) = univ) : ENNReal.ofReal (3 / 4) ≤ P G := by
  have hsum : P (E₁ ∪ E₂) ≤ ENNReal.ofReal (1 / 4) := by
    calc
      _ ≤ P E₁ + P E₂ := measure_union_le _ _
      _ ≤ ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 8) := add_le_add h₁ h₂
      _ = _ := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have htotal := (measure_union_le (μ := P) G (E₁ ∪ E₂)).trans (add_le_add_right hsum (P G))
  rw [hcover, measure_univ] at htotal
  apply (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp
  calc
    ENNReal.ofReal (3 / 4) + ENNReal.ofReal (1 / 4) = 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    _ ≤ _ := htotal

/-- All minimizing walks stay within a fixed multiple of the unamplified width
between the endpoint columns, with probability at least three quarters. -/
theorem sc_tube_of_atom_lt_half_of_inputs
    (h_sc_core_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [_instF : IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [_instP : IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ)
      (_hρ' : ρ < 1 / 2),
      ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ (n : ℕ) (A : ℝ), 1 ≤ n → A₀ ≤ A → ScRecordTail P μ ρ n A →
        ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n → ∀ x : ℝ, 1 ≤ x →
          P {ω | envelopeB μ ρ (A * x) n ((y : ℝ) / n) / 4 <
              |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
            ENNReal.ofReal (Real.exp (-x)))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ t : ℝ, |t| ≤ 2 →
      ENNReal.ofReal (3 / 4) ≤ P {ω | ∀ γ : (latticeGraph 1).Walk 0 (vtx n (round ((n : ℝ) * t))),
        walkCost ω γ = passageTime ω 0 (vtx n (round ((n : ℝ) * t))) →
        ∀ q ∈ γ.support, 0 ≤ q.1 → q.1 ≤ n →
          |(q.2 0 : ℝ) - t * q.1| ≤ C₀ * scWidth μ n t (envelopeB μ ρ 1 n t)} := by
  obtain ⟨A, hA, htail⟩ := sc_exists_uniform_scTailAt_of_scCore F hexp
    (zero_atom_lt_bondCriticalProb_of_minWeight hatom) P hP μ hμ ρ hρ hρ'
    (h_sc_core_of_atom_lt_half F hexp hatom P hP μ hμ ρ hρ hρ')
  have hA₀ := zero_lt_one.trans_le hA
  have hrecord (n : ℕ) : ScRecordTail P μ ρ n A := by
    intro s hs
    apply scTailAt_mono P μ hρ hs hA₀ _ (htail s hs)
    exact le_mul_of_one_le_right hA₀.le (le_max_left _ _)
  obtain ⟨C, hC, hrounded⟩ :=
    measure_abs_passageTime_round_sub_gt_le_envelopeB_of_atom_lt_half_of_inputs
      h_sc_core_of_atom_lt_half F hexp hatom P hP μ hμ ρ hρ hρ'
  obtain ⟨k, hk, hbounds⟩ := scWidth_bounds μ hρ hρ'.le
  -- The amplified width is uniformly at least k², so one window fits both rounded endpoints.
  let B := max 1 (1 / 2 / (k * k))
  let D := C * 8 ^ 2 + (μ.val (pt2 0 1) / 2) / k
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hD : 0 < D := by dsimp only [D]; positivity
  obtain ⟨L, ε₀, n₁, hL, hε₀, hn₁, hloc⟩ :=
    sc_measure_exists_low_cost_walk_leaves_of_atom_lt_half F hexp hatom P hP μ hμ ρ hρ hρ'
      1 1 le_rfl zero_lt_one B D (1 / 8) hB hD (by norm_num)
  -- The dilation bound and the unit-amplitude width bound give width ≤ A² Q².
  let δ := Real.sqrt ε₀ / A
  have hδ : 0 < δ := div_pos (Real.sqrt_pos_of_pos hε₀) hA₀
  obtain ⟨s₀, _hs₀, hdecay⟩ := envelopeB_le_mul_sqrt μ
    (strictConvex_timeConstant_of_atom_lt_half F hexp hatom P hP μ hμ) hρ hρ' hδ
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge s₀
  refine ⟨L * A ^ 2, mul_pos hL (pow_pos hA₀ _), max n₁ n₂, ?_⟩
  intro n hn t ht
  have hnloc := (le_max_left n₁ n₂).trans hn
  have hn₂' : s₀ ≤ (n : ℝ) := hn₂.trans (by exact_mod_cast (le_max_right n₁ n₂).trans hn)
  have hn2 : 2 ≤ n := hn₁.trans hnloc
  have hn1 : 1 ≤ n := by omega
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnpos := zero_lt_one.trans_le hnR
  have ht4 := ht.trans (by norm_num : (2 : ℝ) ≤ 4)
  let Q := envelopeB μ ρ 1 n t
  let Q' := envelopeB μ ρ A n t
  let w := scWidth μ n t Q
  have hkQ : k ≤ Q := by
    have h := (hbounds n 1 t hn1 le_rfl ht4).1
    rw [one_pow, mul_one] at h
    exact (le_mul_of_one_le_right hk.le (Real.one_le_rpow hnR hρ.le)).trans h
  have hQ : 0 < Q := hk.trans_le hkQ
  have hQQ' : Q ≤ Q' := envelopeB_mono_amplitude μ hρ zero_lt_one hA hnR t
  have hQ' := hQ.trans_le hQQ'
  have hamp : Q' ≤ A ^ 2 * Q := by
    simpa only [mul_one] using (envelopeB_amplitude μ hρ zero_lt_one hnR hA t).2
  let c : ScStripFrame := ⟨n, hn1, t, Q', hQ'⟩
  have hwa : c.width μ ≤ A ^ 2 * w :=
    scTube_width_le_mul μ hnpos hQ hQ' (one_le_pow₀ hA) hamp t
  have hwpos : 0 < c.width μ := (scWidth_spec μ hnpos hQ' t).1
  have hkQ' := hkQ.trans hQQ'
  have hwlow : k * k ≤ c.width μ :=
    (mul_le_mul_of_nonneg_left hkQ' hk.le).trans (hbounds n A t hn1 hA ht4).2.1
  have hb : |c.secant μ| ≤ μ.val (pt2 0 1) :=
    (le_add_of_nonneg_right (div_nonneg hQ'.le hwpos.le)).trans
      (hbounds n A t hn1 hA ht4).2.2.2
  have hwsmall : c.width μ ≤ ε₀ * n := calc
    _ ≤ A ^ 2 * w := hwa
    _ ≤ A ^ 2 * Q ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg A)
      simpa only [one_pow, one_mul] using (hbounds n 1 t hn1 le_rfl ht4).2.2.1
    _ ≤ A ^ 2 * (δ * Real.sqrt n) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hQ.le (hdecay n hn₂' t ht4).2 2) (sq_nonneg A)
    _ = _ := by
      rw [← mul_pow, show A * (δ * Real.sqrt n) = Real.sqrt ε₀ * Real.sqrt n by
        dsimp only [δ]; rw [← mul_assoc, mul_div_cancel₀ _ hA₀.ne']]
      rw [mul_pow, Real.sq_sqrt hε₀.le, Real.sq_sqrt hnpos.le]
  let y := round ((n : ℝ) * t)
  have hstart : |c.startHeight μ 0| ≤ B := by
    simp only [ScStripFrame.startHeight, Int.cast_zero, zero_div, abs_zero]
    exact hB.le
  have hend : |c.endHeight μ n y| ≤ B := calc
    _ ≤ (1 / 2) / c.width μ := by
      rw [ScStripFrame.endHeight, abs_div, abs_of_pos hwpos]
      exact div_le_div_of_nonneg_right (scTube_round_error n t) hwpos.le
    _ ≤ (1 / 2) / (k * k) := div_le_div_of_nonneg_left (by norm_num) (mul_pos hk hk) hwlow
    _ ≤ _ := le_max_right _ _
  let Ecost : Set (Config 1) := {ω | C * 8 ^ 2 * Q <
    |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ t|}
  have hEcost : P Ecost ≤ ENNReal.ofReal (1 / 8) :=
    (hrounded t ht n hn1 8 (by norm_num)).trans (ENNReal.ofReal_le_ofReal scTube_exp_neg_eight_le)
  let Eleave : Set (Config 1) := {ω | ∃ i j : ℤ, |c.startHeight μ i| ≤ B ∧ |c.endHeight μ n j| ≤ B ∧
    ∃ γ : (latticeGraph 1).Walk (0 + vtx 0 i) (0 + vtx n j),
      c.reduced μ (0 + vtx 0 i) (0 + vtx n j) (walkCost ω γ : ℝ) ≤ D ∧
        ∃ q ∈ γ.support, (0 : Vertex 1).1 ≤ q.1 ∧ q.1 ≤ (0 : Vertex 1).1 + (n : ℤ) ∧
          L < |scCoordY c.t (c.width μ) (q - 0)|}
  have hEleave : P Eleave ≤ ENNReal.ofReal (1 / 8) :=
    hloc c A 1 hnloc hA le_rfl le_rfl ht (hrecord n) (by simp only [mul_one]; rfl)
      hwsmall 0 n hn2 (by simp only [one_mul]; rfl)
  -- Subadditivity on the cover gives the probability bound for the full walk event.
  apply scTube_measure_good P hEcost hEleave
  apply Set.eq_univ_of_forall
  intro ω
  by_cases hcost : ω ∈ Ecost
  · exact Or.inr (Or.inl hcost)
  by_cases hleave : ω ∈ Eleave
  · exact Or.inr (Or.inr hleave)
  refine Or.inl ?_
  intro γ hγ q hq hlo hhi
  by_contra! hfar
  have hcost' : (walkCost ω γ : ℝ) - n * slopeCost μ t ≤ C * 8 ^ 2 * Q' := by
    rw [hγ]
    exact ((le_abs_self _).trans (le_of_not_gt hcost)).trans
      (mul_le_mul_of_nonneg_left hQQ' (by positivity))
  have hred := scTube_reduced_le c μ hk hkQ' hb hcost'
  have hfar' : L < |scCoordY c.t (c.width μ) (q - 0)| := by
    rw [sub_zero, scCoordY, abs_div, abs_of_pos hwpos]
    apply (lt_div_iff₀ hwpos).2
    exact (mul_le_mul_of_nonneg_left hwa hL.le).trans_lt (by
      rwa [← mul_assoc])
  apply hleave
  refine ⟨0, y, hstart, hend, ?_⟩
  rw [show (0 : Vertex 1) + vtx 0 0 = 0 from rfl, zero_add]
  have hhi' : q.1 ≤ (0 : ℤ) + (n : ℤ) := by rwa [zero_add]
  exact ⟨γ, hred, q, hq, hlo, hhi', hfar'⟩

end FPPLattice
