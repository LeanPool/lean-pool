/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegStop
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Inputs.L1Norm
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.RegLow.Counting
import LeanPool.FPPFluctuations.Lattice.RegLow.Direct
import LeanPool.FPPFluctuations.Lattice.RegLow.Geometry
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.Symmetry
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Proposition low of regularity.tex, lines 254–265. The two conditional inputs are the
small probability of a cheap cell witness and the intrinsic regularity theorem. -/

public section

namespace FPPLattice

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal Topology BigOperators

private theorem regLow_slope_differentiable (μ : PtNorm 1) {α : ℝ}
    (hC1 : IsC1HolderOnCircle μ α) : Differentiable ℝ (slopeCost μ) := by
  intro t
  have hchart : (fun s : ℝ => pt2 1 s) = fun s => pt2 1 0 + s • pt2 0 1 := by
    funext s
    apply ptCoord_injective
    funext k
    rw [ptCoord_add, ptCoord_smul]
    cases k <;> simp [ptCoord, pt2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hne : pt2 1 t ≠ 0 := by
    intro h
    have hh := congrFun (congrArg ptCoord h) none
    change (1 : ℝ) = 0 at hh
    exact one_ne_zero hh
  have hdiff : DifferentiableAt ℝ (fun s : ℝ => pt2 1 s) t := by
    rw [hchart]
    fun_prop
  exact (hC1.1 _ hne).comp t hdiff

private theorem regLow_failure_subset (μ : PtNorm 1) (t b : ℝ) (s : ℕ) (h : ℝ)
    {c c' d d' : ℝ} (hc : c ≤ c') (hd : d' ≤ d) :
    regLowFailure μ t b s h c d ⊆ regLowFailure μ t b s h c' d' := by
  rintro ω ⟨x, y, p, hx, hp⟩
  exact ⟨x, y, p, hx, hp.trans_le
    (sub_le_sub (mul_le_mul_of_nonneg_right hc (abs_nonneg _)) hd)⟩

private theorem regLow_tail_weaken {K C a b u v : ℝ} (hK : 0 ≤ K) (hKC : K ≤ C)
    (hb : 0 ≤ b) (hba : b ≤ a) (hv : 0 ≤ v) (hvu : v ≤ u) :
    ENNReal.ofReal (K * Real.exp (-(a * u))) ≤ ENNReal.ofReal (C * Real.exp (-(b * v))) := by
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul hKC (Real.exp_le_exp.mpr (neg_le_neg
    ((mul_le_mul_of_nonneg_left hvu hb).trans
      (mul_le_mul_of_nonneg_right hba (hv.trans hvu))))) (Real.exp_nonneg _) (hK.trans hKC)

theorem reg_measure_low_le_of_atom_lt_half_of_inputs
    (h_reg_measure_cheap_witness_le_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ θ A c α D₀ : ℝ, 0 < θ ∧ 0 < A ∧ 0 < c ∧ 0 < α ∧ 1 ≤ D₀ ∧
          ∀ D : ℝ, D₀ ≤ D → ∃ N : ℕ, 2 ≤ N ∧
            ∀ (m : ℕ), N ≤ m → ∀ t : ℝ, |t| ≤ 1 → ∀ c₀ : ℤ × ℤ,
              P (witnessEvent (regCheapWitnesses μ t (deriv (slopeCost μ) t) θ D m c₀)) ≤
                ENNReal.ofReal (A * Real.exp (-(c * D ^ α))))
    (h_int_scaleR_growth_and_isC1HolderOnCircle :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2)
        (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        IsC1HolderOnCircle μ (1 / 2) ∧
          ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
            c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
            scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
            c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c₁ c₂ C : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < C ∧
      ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℕ, 1 ≤ s → ∀ h : ℝ,
      let b := deriv (slopeCost μ) t
      let q := scaleR μ s t
      (∀ k : ℕ, 1 ≤ k → k ≤ s →
        P (regLowFailure μ t b s h (c₂ / q) (C * k * scaleR μ ((s : ℝ) / k) t)) ≤
          ENNReal.ofReal (C * Real.exp (-(c₁ * k))) ∧
        P (regLowTerminalFailure μ t b s h (c₂ / q) (C * k * scaleR μ ((s : ℝ) / k) t)) ≤
          ENNReal.ofReal (C * Real.exp (-(c₁ * k)))) ∧
      (∀ v : ℝ, 1 ≤ v →
        P (regLowFailure μ t b s h (c₂ / q) (C * v * q)) ≤
          ENNReal.ofReal (C * Real.exp (-(c₁ * v))) ∧
        P (regLowTerminalFailure μ t b s h (c₂ / q) (C * v * q)) ≤
          ENNReal.ofReal (C * Real.exp (-(c₁ * v)))) := by
  have hd := regLow_slope_differentiable μ
    (h_int_scaleR_growth_and_isC1HolderOnCircle F hexp hatom P hP μ hμ).1
  obtain ⟨θ, A, c, α, D₀, hθ, hA, hc, hα, hD₀, hlocal⟩ :=
    h_reg_measure_cheap_witness_le_of_atom_lt_half F hexp hatom P hP μ hμ
  obtain ⟨cL, CL, KL, hcL, hCL, hKL, N, hN, hlarge⟩ :=
    regLow_measure_amplified_large hP μ hd hθ hA hc hα hD₀ hlocal
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  obtain ⟨cD, CD, δ, KD, hcD, hCD, hδ, hKD, hdirect⟩ :=
    regLow_measure_direct F (assumptionW_of_atom_lt_half F hexp hatom) P hP μ hμ hd
      (strictConvex_timeConstant_of_atom_lt_half F hexp hatom P hP μ hμ) N hNR
  obtain ⟨r, _, hr, _, hrough⟩ := regLow_rough_scale μ
  let c₁ := min 1 δ
  let c₂ := min cL cD
  let B := max CL (CD / r)
  let C := max (2 * B) (max KL KD)
  have hc₁ : 0 < c₁ := lt_min zero_lt_one hδ
  have hc₂ : 0 < c₂ := lt_min hcL hcD
  have hB : 0 < B := hCL.trans_le (le_max_left ..)
  have hCB : 2 * B ≤ C := le_max_left ..
  have hC : 0 < C := (by positivity : 0 < 2 * B).trans_le hCB
  have hCKL : KL ≤ C := (le_max_left KL KD).trans (le_max_right ..)
  have hCKD : KD ≤ C := (le_max_right KL KD).trans (le_max_right ..)
  have hBCL : CL ≤ B := le_max_left ..
  have hBCD {q : ℝ} (hq : r ≤ q) : CD ≤ B * q := by
    have hh := (div_le_iff₀ hr).mp (le_max_right CL (CD / r))
    exact hh.trans (mul_le_mul_of_nonneg_left hq hB.le)
  refine ⟨c₁, c₂, C, hc₁, hc₂, hC, fun t ht s hs h => ?_⟩
  let b := deriv (slopeCost μ) t
  let q := scaleR μ s t
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hqr : r ≤ q := (hrough t ht s hsR).1
  have hq : 0 < q := hr.trans_le hqr
  have hamp (h : ℝ) (k : ℕ) (hk : 1 ≤ k) (hks : k ≤ s) :
      P (regLowFailure μ t b s h (c₂ / q) (B * k * scaleR μ ((s : ℝ) / k) t)) ≤
        ENNReal.ofReal (C * Real.exp (-(c₁ * k))) := by
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hk₀ : (0 : ℝ) < k := zero_lt_one.trans_le hkR
    have hrange : (1 : ℝ) ≤ (s : ℝ) / k := (le_div_iff₀ hk₀).mpr (by rw [one_mul]; exact_mod_cast
      hks)
    have hqk := (hrough t ht ((s : ℝ) / k) hrange).1
    by_cases hm : N ≤ s / k
    · refine (measure_mono (regLow_failure_subset μ t b s h
        (div_le_div_of_nonneg_right (min_le_left ..) hq.le) ?_)).trans
        ((hlarge s k hk hks hm t ht h).trans
          (by simpa only [one_mul] using
            regLow_tail_weaken hKL.le hCKL hc₁.le (min_le_left ..) hk₀.le le_rfl))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBCL hk₀.le)
        (hr.trans_le hqk).le
    · have hsmall : (s : ℝ) ≤ (N : ℝ) * k := by
        have hsmall' : s < N * k := (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mp (lt_of_not_ge hm)
        exact_mod_cast hsmall'.le
      refine (measure_mono (regLow_failure_subset μ t b s h
        (div_le_div_of_nonneg_right (min_le_right ..) hq.le) ?_)).trans
        ((hdirect t ht s hs h k hkR hsmall).trans
          (regLow_tail_weaken hKD.le hCKD hc₁.le (min_le_right ..) hk₀.le le_rfl))
      calc
        _ ≤ (B * scaleR μ ((s : ℝ) / k) t) * k :=
          mul_le_mul_of_nonneg_right (hBCD hqk) hk₀.le
        _ = _ := by ring
  have hBC : B ≤ C := by linarith only [hCB, hB]
  have hamp' (h : ℝ) (k : ℕ) (hk : 1 ≤ k) (hks : k ≤ s) :
      P (regLowFailure μ t b s h (c₂ / q) (C * k * scaleR μ ((s : ℝ) / k) t)) ≤
        ENNReal.ofReal (C * Real.exp (-(c₁ * k))) := by
    have hk₀ : (0 : ℝ) < k := by exact_mod_cast hk
    refine (measure_mono (regLow_failure_subset μ t b s h le_rfl ?_)).trans (hamp h k hk hks)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBC hk₀.le)
      (Provider.scaleR_spec μ (div_pos (zero_lt_one.trans_le hsR) hk₀) t).1.le
  have hreal (h : ℝ) (v : ℝ) (hv : 1 ≤ v) :
      P (regLowFailure μ t b s h (c₂ / q) (C * v * q)) ≤
        ENNReal.ofReal (C * Real.exp (-(c₁ * v))) := by
    have hv₀ := zero_lt_one.trans_le hv
    by_cases hvs : v ≤ (s : ℝ)
    · let k := ⌈v⌉₊
      have hvk : v ≤ (k : ℝ) := Nat.le_ceil v
      have hk : 1 ≤ k := by exact_mod_cast hv.trans hvk
      have hks : k ≤ s := Nat.ceil_le.mpr hvs
      have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hk₀ := zero_lt_one.trans_le hkR
      have hkv : (k : ℝ) ≤ 2 * v := by
        have hh := Nat.ceil_lt_add_one hv₀.le
        linarith only [hh, hv]
      have hsq := scaleR_mono μ (div_pos (zero_lt_one.trans_le hsR) hk₀)
        (div_le_self (zero_lt_one.trans_le hsR).le hkR) t
      refine (measure_mono (regLow_failure_subset μ t b s h le_rfl ?_)).trans
        ((hamp h k hk hks).trans (regLow_tail_weaken hC.le le_rfl hc₁.le le_rfl hv₀.le hvk))
      calc
        _ ≤ (B * (2 * v)) * q := mul_le_mul
          (mul_le_mul_of_nonneg_left hkv hB.le) hsq
          (Provider.scaleR_spec μ (div_pos (zero_lt_one.trans_le hsR) hk₀) t).1.le (by positivity)
        _ = (2 * B) * v * q := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCB hv₀.le) hq.le
    · have hsmall : (s : ℝ) ≤ (N : ℝ) * v :=
        (le_of_not_ge hvs).trans (le_mul_of_one_le_left hv₀.le hNR)
      refine (measure_mono (regLow_failure_subset μ t b s h
        (div_le_div_of_nonneg_right (min_le_right ..) hq.le) ?_)).trans
        ((hdirect t ht s hs h v hv hsmall).trans
          (regLow_tail_weaken hKD.le hCKD hc₁.le (min_le_right ..) hv₀.le le_rfl))
      calc
        _ ≤ (B * q) * v := mul_le_mul_of_nonneg_right (hBCD hqr) hv₀.le
        _ = B * v * q := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBC hv₀.le) hq.le
  refine ⟨fun k hk hks => ⟨hamp' h k hk hks, ?_⟩, fun v hv => ⟨hreal h v hv, ?_⟩⟩
  · rw [regLow_measure_terminal_eq hP]
    exact hamp' _ k hk hks
  · rw [regLow_measure_terminal_eq hP]
    exact hreal _ v hv

end FPPLattice
