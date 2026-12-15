/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Stability.Control.Defs
import LeanPool.FPPFluctuations.Curvature.Stability.Control.Modulus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The simultaneous visit control bound (pl:2779–2794). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology

namespace FPPCurvature

private theorem visitControl_position_exception (P : Measure (Config 1)) (μ : PtNorm 1)
    {t h a n H c C : ℝ} (hn : 0 < n) (hQ : 0 < scaleR μ n t) (hH : 1 ≤ H)
    (hc : 0 < c) (hC : 0 < C)
    (hrect : ∀ a' b' final, P (visitControlBadRect μ t n a' b' H c C final) ≤
      ENNReal.ofReal (C * Real.exp (-(c * H)))) :
    ∃ E : Set (Config 1), P E ≤ ENNReal.ofReal ((24 * C / c) * Real.exp (-(c / 2 * H))) ∧
      ∀ ω ∉ E, ∀ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
        a ≤ x.1 → (x.1 : ℝ) ≤ a + n → a ≤ y.1 → (y.1 : ℝ) ≤ a + n →
        |lineOffset t h x| ≤ H * scaleW μ n t → |lineOffset t h y| ≤ H * scaleW μ n t →
        reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ H * scaleR μ n t →
        (∀ z ∈ π.support, a ≤ z.1 → (z.1 : ℝ) ≤ a + n →
          |lineOffset t h z| ≤ (1 + (1 + 4 * C) / c) * H * scaleW μ n t) ∧
        (∀ (u v : Vertex 1) (p : (latticeGraph 1).Walk x u) (q : (latticeGraph 1).Walk u v)
            (r : (latticeGraph 1).Walk v y), π = p.append (q.append r) →
            a ≤ u.1 → (u.1 : ℝ) ≤ a + n → a ≤ v.1 → (v.1 : ℝ) ≤ a + n →
            reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ (1 + 4 * C) * H * scaleR μ n t) := by
  have hH₀ := zero_le_one.trans hH
  let b := h - H * scaleW μ n t
  obtain ⟨E, hEP, hE⟩ := visitControl_grid P μ (t := t) (a := a) (b := b) (L := 1) (B := 2 * H)
    hn hQ zero_le_one (by positivity) hc hC hrect
  refine ⟨E, hEP.trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · have hh := visitControl_grid_tail (A := 12 * C) (M := 1) (v := H)
      (by positivity) hc hH₀ zero_lt_one (by simp)
    calc
      _ ≤ 12 * C * H * (1 : ℝ) ^ 2 * Real.exp (-(c * H)) := by
        have h := mul_nonneg (mul_nonneg hC.le (sub_nonneg.mpr hH)) (Real.exp_pos (-(c * H))).le
        nlinarith only [h]
      _ ≤ _ := by
        convert hh using 1
        ring
  · intro ω hω x y π hx hx' hy hy' hxt hyt hπ
    have hbox (z : Vertex 1) (hz : |lineOffset t h z| ≤ H * scaleW μ n t) :
        b ≤ lineOffset t 0 z ∧ lineOffset t 0 z ≤ b + (2 * H) * scaleW μ n t := by
      have hh : lineOffset t 0 z = lineOffset t h z + h := by unfold lineOffset; ring
      dsimp [b]
      exact ⟨by linarith only [hh, (abs_le.mp hz).1], by linarith only [hh, (abs_le.mp hz).2]⟩
    refine visitControl_position_and_subwalk μ ω hQ hH hc hC π hxt hπ ?_ ?_
    · intro u p _hua hun
      simpa only [visitControl_offset_sub t h] using hE ω hω x u p false hx
        (by simpa only [one_mul, Bool.false_eq_true, ite_false] using hx') (hbox x hxt).1 (hbox x
          hxt).2 1
        (by rw [one_mul]; linarith only [hx, hun]) zero_le_one
    · intro v r hva _hvn
      simpa only [visitControl_offset_sub t h] using hE ω hω v y r true hy
        (by simpa only [one_mul, ite_true] using hy') (hbox y hyt).1 (hbox y hyt).2 1
        (by rw [one_mul]; linarith only [hy', hva]) zero_le_one

/-- Uniform position, subwalk, and modulus control from the all-walk estimate and scale growth. -/
theorem visitControl_of_useful_of_inputs
    (h_allwalk_reducedCost_lower_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ m : ℝ, 1 ≤ m → ∀ a b : ℝ,
          ∀ v : ℝ, 1 ≤ v →
          P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
              a ≤ x.1 ∧ (x.1 : ℝ) ≤ a + m ∧ b ≤ lineOffset t 0 x ∧ lineOffset t 0 x ≤ b + scaleW μ
                m t ∧
              reducedCost μ t (deriv (slopeCost μ) t) ω π <
                c * |lineOffset t 0 (y - x)| / scaleR μ m t +
                c * (max (-((y - x).1 : ℝ)) 0 / m) * scaleR μ m t -
                C * (v + max ((y - x).1 : ℝ) 0 / m) * scaleR μ m t} ≤
            ENNReal.ofReal (C * Real.exp (-(c * v))) ∧
          P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
              a ≤ y.1 ∧ (y.1 : ℝ) ≤ a + m ∧ b ≤ lineOffset t 0 y ∧ lineOffset t 0 y ≤ b + scaleW μ
                m t ∧
              reducedCost μ t (deriv (slopeCost μ) t) ω π <
                c * |lineOffset t 0 (y - x)| / scaleR μ m t +
                c * (max (-((y - x).1 : ℝ)) 0 / m) * scaleR μ m t -
                C * (v + max ((y - x).1 : ℝ) 0 / m) * scaleR μ m t} ≤
            ENNReal.ofReal (C * Real.exp (-(c * v))))
    (h_scaleR_growth :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P
          F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
        ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
          c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
          scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
          c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ (a : ℤ) (h : ℝ) (n M : ℕ), 2 ≤ M → M ≤ n →
      ∀ H : ℝ, 1 ≤ H →
      P (visitControlEvent μ t h a n M H C)ᶜ ≤ ENNReal.ofReal (C * Real.exp (-(c * H))) := by
  obtain ⟨c, C, hc, hC, hamp⟩ := h_allwalk_reducedCost_lower_of_useful F hU P hP μ hμ
  obtain ⟨k, hk, hgrowth⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  let B := 1 + (1 + 4 * C) / c
  let D := 1 + 4 * C
  let A := 1 + 2 / c
  let J := D / (c * k) + C * (11 * A + 2) / (c * k ^ 2)
  let T := 24 * C / c + (2 * (4 * (2 * B + 1) * C) / c)
  let K := B + D + J + T
  have hB : 0 < B := by dsimp [B]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hJ : 0 < J := by dsimp [J]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hKB : B ≤ K := by dsimp [K]; linarith only [hD, hJ, hT]
  have hKD : D ≤ K := by dsimp [K]; linarith only [hB, hJ, hT]
  have hKJ : J ≤ K := by dsimp [K]; linarith only [hB, hD, hT]
  have hKT : T ≤ K := by dsimp [K]; linarith only [hB, hD, hJ]
  refine ⟨K, c / 2, hK, by positivity, ?_⟩
  intro t ht a h n M hM hMn H hH
  have hH₀ := zero_le_one.trans hH
  have hM₁ : 1 ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  have hMn' : (M : ℝ) ≤ n := by exact_mod_cast hMn
  have hM₀ := zero_lt_one.trans_le hM₁
  have hn := hM₁.trans hMn'
  let m := (n : ℝ) / M
  have hm : 1 ≤ m := (one_le_div hM₀).2 hMn'
  have hmn : m ≤ n := div_le_self (zero_le_one.trans hn) hM₁
  have hm₀ := zero_lt_one.trans_le hm
  have hmn' : (M : ℝ) * m = n := by dsimp [m]; field_simp
  have hnm : (n : ℝ) / m = M := (div_eq_iff hm₀.ne').2 hmn'.symm
  obtain ⟨hscale, hupper, hnpos⟩ := hgrowth t ht m n hm hmn
  rw [hnm] at hscale hupper
  have hq : 0 < scaleR μ m t :=
    (mul_pos hk (Real.rpow_pos_of_pos hm₀ _)).trans_le (hgrowth t ht m m hm le_rfl).2.2
  have hQ : 0 < scaleR μ n t := (mul_pos hk (Real.rpow_pos_of_pos (zero_lt_one.trans_le hn)
    _)).trans_le hnpos
  have hwidth : scaleW μ n t ≤ M * scaleW μ m t := by
    simpa only [scaleW, mul_pow, Real.sq_sqrt hM₀.le] using pow_le_pow_left₀ hQ.le hupper 2
  have hlog := Real.log_nonneg hM₁
  have hAv : c * (A * (H + Real.log M)) = (c + 2) * (H + Real.log M) := by
    dsimp [A]
    field_simp
  have hv : 1 ≤ A * (H + Real.log M) := by
    apply one_le_mul_of_one_le_of_one_le
    · dsimp [A]; linarith only [show 0 ≤ 2 / c by positivity]
    · linarith only [hH, hlog]
  have hrect (s v : ℝ) (hs : 1 ≤ s) (hv' : 1 ≤ v) (a' b' : ℝ) (final : Bool) :
      P (visitControlBadRect μ t s a' b' v c C final) ≤
        ENNReal.ofReal (C * Real.exp (-(c * v))) := by
    cases final
    · exact (hamp t ht s hs a' b' v hv').1
    · exact (hamp t ht s hs a' b' v hv').2
  obtain ⟨E, hEP, hE⟩ := visitControl_position_exception P μ (h := h) (a := (a : ℝ))
    (zero_lt_one.trans_le hn) hQ hH hc hC (hrect n H hn hH)
  obtain ⟨G, hGP, hG⟩ := visitControl_modulus_exception P μ (h := h) (a := (a : ℝ))
    hm₀ hmn' hM₁ hH hB.le hD.le hk hc hC hA.le hq hQ hwidth hscale
    (hrect m _ hm hv)
  have hGP' : P G ≤ ENNReal.ofReal (2 * (4 * (2 * B + 1) * C) / c * Real.exp (-(c / 2 * H))) := by
    apply hGP.trans (ENNReal.ofReal_le_ofReal ?_)
    apply visitControl_grid_tail (by positivity) hc hH₀ hM₀
    rw [hAv]
    nlinarith only [mul_nonneg hc.le hlog, hH₀]
  have hsubset : (visitControlEvent μ t h a n M H K)ᶜ ⊆ E ∪ G := by
    intro ω hω
    by_contra hbad
    have hwE : ω ∉ E := fun hh => hbad (Or.inl hh)
    have hwG : ω ∉ G := fun hh => hbad (Or.inr hh)
    apply hω
    intro x y π hx hx' hy hy' hxt hyt hπ
    have hcast₁ (z : Vertex 1) (hz : a ≤ z.1) : (a : ℝ) ≤ (z.1 : ℝ) := by exact_mod_cast hz
    have hcast₂ (z : Vertex 1) (hz : z.1 ≤ a + n) : (z.1 : ℝ) ≤ (a : ℝ) + n := by
      exact_mod_cast hz
    obtain ⟨hpos, hsub⟩ := hE ω hwE x y π (hcast₁ x hx) (hcast₂ x hx')
      (hcast₁ y hy) (hcast₂ y hy') hxt hyt hπ
    have hW : 0 ≤ scaleW μ n t := sq_nonneg _
    refine ⟨?_, ?_, ?_⟩
    · intro z hz hza hzn
      exact (hpos z hz (hcast₁ z hza) (hcast₂ z hzn)).trans (by gcongr)
    · intro u v p q r heq hua hun hva hvn
      exact (hsub u v p q r heq (hcast₁ u hua) (hcast₂ u hun)
        (hcast₁ v hva) (hcast₂ v hvn)).trans (by gcongr)
    · intro z hz z' hz' hza hzn hz'a hz'n hd
      have hd' : |(z.1 : ℝ) - z'.1| ≤ 2 * m := by
        simpa only [Int.cast_sub, m, mul_div_assoc] using hd
      have hmono : J * H * (M : ℝ) ^ (-(1 / 10 : ℝ)) * scaleW μ n t ≤
          K * H * (M : ℝ) ^ (-(1 / 10 : ℝ)) * scaleW μ n t := by gcongr
      rcases visitControl_exists_middle_walk hz hz' with ⟨p, q, r, heq⟩ | ⟨p, q, r, heq⟩
      · rw [abs_sub_comm]
        exact (hG ω hwG z z' q (hcast₁ z hza) (hcast₂ z hzn) (hpos z hz (hcast₁ z hza) (hcast₂ z
          hzn))
          (by rwa [abs_sub_comm]) (hsub z z' p q r heq (hcast₁ z hza) (hcast₂ z hzn)
            (hcast₁ z' hz'a) (hcast₂ z' hz'n))).trans hmono
      · exact (hG ω hwG z' z q (hcast₁ z' hz'a) (hcast₂ z' hz'n)
          (hpos z' hz' (hcast₁ z' hz'a) (hcast₂ z' hz'n)) hd'
          (hsub z' z p q r heq (hcast₁ z' hz'a) (hcast₂ z' hz'n)
            (hcast₁ z hza) (hcast₂ z hzn))).trans hmono
  calc
    _ ≤ P (E ∪ G) := measure_mono hsubset
    _ ≤ P E + P G := measure_union_le _ _
    _ ≤ _ := by
      refine (add_le_add hEP hGP').trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = T * Real.exp (-(c / 2 * H)) := by dsimp [T]; ring
        _ ≤ _ := by gcongr

end FPPCurvature
