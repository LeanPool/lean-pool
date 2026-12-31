/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Stability.Box.Defs
public import LeanPool.FPPFluctuations.Curvature.Stability.Control.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.Algebra.Order.Round
import LeanPool.FPPFluctuations.Curvature.Stability.Box.Ends
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The positive-probability confined saving of pl:2804–2812. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

private theorem box_lengths {l l' k N : ℕ} (hk : 2 ≤ k) (hl : 32 ≤ l)
    (hN : 8 * k * (N + 2) ≤ l) (hlo : l ≤ 2 * l') (hhi : l' ≤ 3 * l) :
    let q := l' / 4
    let s := l' / (2 * k)
    let r := l' - (q + k * s)
    q + k * s + r = l' ∧ 2 ≤ q ∧ 2 ≤ r ∧ 16 * q ≥ l ∧ 16 * r ≥ l ∧
      N + 2 ≤ s ∧ s ≤ l ∧ l ≤ 8 * (k * s) := by
  let q := l' / 4
  let s := l' / (2 * k)
  let r := l' - (q + k * s)
  change q + k * s + r = l' ∧ 2 ≤ q ∧ 2 ≤ r ∧ 16 * q ≥ l ∧ 16 * r ≥ l ∧
    N + 2 ≤ s ∧ s ≤ l ∧ l ≤ 8 * (k * s)
  have hk₀ : 0 < 2 * k := by omega
  have hdiv : 2 * (k * s) ≤ l' := by
    simpa only [s, Nat.mul_assoc] using Nat.mul_div_le l' (2 * k)
  have hmod : 2 * (k * s) + l' % (2 * k) = l' := by
    simpa only [s, Nat.mul_assoc] using Nat.div_add_mod l' (2 * k)
  have hrem := Nat.mod_lt l' hk₀
  have hsmall : N + 2 ≤ s := (Nat.le_div_iff_mul_le hk₀).mpr (by
    have hh : 4 * (2 * k * (N + 2)) ≤ l := by
      simpa only [← Nat.mul_assoc, show 4 * 2 = 8 by decide] using hN
    rw [Nat.mul_comm]
    omega)
  have hks : 2 * s ≤ k * s := Nat.mul_le_mul_right s hk
  have hks' : k ≤ k * s := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left k (show 1 ≤ s by omega)
  have hq : l' = 4 * q + l' % 4 := (Nat.div_add_mod l' 4).symm
  have hqr : l' % 4 < 4 := Nat.mod_lt _ (by decide)
  exact ⟨by omega, by omega, by omega, by omega, by omega, hsmall, by omega, by omega⟩

private theorem box_scale_bounds (μ : PtNorm 1) (t g : ℝ) (hg : 0 < g)
    (growth : ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      g * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      g * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t) :
    (∀ n : ℕ, 1 ≤ n → g ≤ scaleR μ n t) ∧
    (∀ n l : ℕ, 1 ≤ n → 1 ≤ l → n ≤ 3 * l → scaleR μ n t ≤ (4 + 1 / g) * scaleR μ l t) ∧
    (∀ n l : ℕ, 1 ≤ n → 1 ≤ l → l ≤ 16 * n → scaleR μ l t ≤ (4 + 1 / g) * scaleR μ n t) := by
  have lower (n : ℕ) (hn : 1 ≤ n) : g ≤ scaleR μ n t := by
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    exact (le_mul_of_one_le_right hg.le (Real.one_le_rpow hn' (by norm_num))).trans
      (growth n n hn' le_rfl).2.2
  have compare (n l : ℕ) (hn : 1 ≤ n) (hl : 1 ≤ l) (hnl : n ≤ 16 * l) :
      scaleR μ n t ≤ (4 + 1 / g) * scaleR μ l t := by
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have hl' : 1 ≤ (l : ℝ) := by exact_mod_cast hl
    have hQl := hg.le.trans (lower l hl)
    have hgn : 0 ≤ scaleR μ n t := hg.le.trans (lower n hn)
    have hD₁ : 4 ≤ 4 + 1 / g := le_add_of_nonneg_right (by positivity)
    have hD₂ : 1 / g ≤ 4 + 1 / g := le_add_of_nonneg_left (by norm_num)
    by_cases h : l ≤ n
    · have h' : (l : ℝ) ≤ n := by exact_mod_cast h
      have hh : (n : ℝ) ≤ 16 * l := by exact_mod_cast hnl
      have hroot : Real.sqrt ((n : ℝ) / l) ≤ 4 := by
        apply Real.sqrt_le_iff.mpr
        exact ⟨by norm_num, (div_le_iff₀ (by positivity)).mpr (by norm_num; exact hh)⟩
      exact (growth l n hl' h').2.1.trans (mul_le_mul_of_nonneg_right (hroot.trans hD₁) hQl)
    · have h' : (n : ℝ) ≤ l := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge h))
      have hpow : 1 ≤ ((l : ℝ) / n) ^ (1 / 10 : ℝ) :=
        Real.one_le_rpow ((le_div_iff₀ (by positivity)).mpr (by simpa using h')) (by norm_num)
      have hh : g * scaleR μ n t ≤ scaleR μ l t :=
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hg.le hpow) hgn).trans
          (growth n l hn' h').1
      calc
        _ ≤ scaleR μ l t / g := (le_div_iff₀ hg).mpr (by rwa [mul_comm])
        _ = (1 / g) * scaleR μ l t := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hD₂ hQl
  exact ⟨lower, fun n l hn hl hnl => compare n l hn hl (by omega),
    fun n l hn hl hnl => compare l n hl hn hnl⟩

private theorem box_middle_walk (μ : PtNorm 1) (t h : ℝ) (ω : Config 1)
    (a b : ℤ) (cut : ℕ → ℤ) (width budget : ℝ) (k : ℕ)
    (hstart : |lineOffset t h (boxAnchor t h (cut 0))| ≤ width)
    (hpieces : ∀ i < k, ∃ π : (latticeGraph 1).Walk (boxAnchor t h (cut i))
        (boxAnchor t h (cut (i + 1))), IsStripWalk a b π ∧
        (∀ z ∈ π.support, |lineOffset t h z| ≤ width) ∧
        reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ budget) :
    ∃ π : (latticeGraph 1).Walk (boxAnchor t h (cut 0)) (boxAnchor t h (cut k)),
      IsStripWalk a b π ∧ (∀ z ∈ π.support, |lineOffset t h z| ≤ width) ∧
      reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ (k : ℝ) * budget := by
  induction k with
  | zero =>
    refine ⟨.nil, by simp [IsStripWalk], ?_, ?_⟩
    · simpa using hstart
    · simp [reducedCost, tangentLine, walkCost]
  | succ k ih =>
    obtain ⟨π, hπ, hwπ, hcπ⟩ := ih (fun i hi => hpieces i (hi.trans (Nat.lt_succ_self _)))
    obtain ⟨σ, hσ, hwσ, hcσ⟩ := hpieces k (Nat.lt_succ_self _)
    refine ⟨π.append σ, ?_⟩
    rw [Nat.cast_succ, add_mul, one_mul]
    exact box_append_walk μ t h ω hπ hσ hwπ hwσ hcπ hcσ

private theorem box_anchor_offset_scale (t h : ℝ) (z : ℤ) {B D g Q : ℝ}
    (hB : 0 ≤ B) (hg : 0 < g) (hQ : g ≤ Q) :
    |lineOffset t h (boxAnchor t h z)| ≤ ((B + 2) * D ^ 2 + 1 / (2 * g ^ 2)) * Q ^ 2 := by
  let J := (B + 2) * D ^ 2 + 1 / (2 * g ^ 2)
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hJg : (1 / 2 : ℝ) ≤ J * g ^ 2 := by
    have hh : (1 / (2 * g ^ 2)) * g ^ 2 = 1 / 2 := by field_simp [hg.ne']
    dsimp [J]
    rw [add_mul, hh]
    exact le_add_of_nonneg_left (by positivity)
  exact (boxAnchor_offset t h z).trans
    (hJg.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg.le hQ 2) hJ))

private theorem box_width_le_of_scale_le {μ : PtNorm 1} {t n l D : ℝ}
    (hn : 0 ≤ scaleR μ n t) (hscale : scaleR μ n t ≤ D * scaleR μ l t) :
    scaleW μ n t ≤ D ^ 2 * scaleW μ l t := by
  rw [scaleW, scaleW, ← mul_pow]
  exact pow_le_pow_left₀ hn hscale 2

private theorem box_middle_measure (P : Measure (Config 1)) (μ : PtNorm 1)
    (t h : ℝ) (a : ℤ) (s : ℕ) {width H C c : ℝ} (hs : 2 ≤ s) (hc : 0 < c)
    (hH : 0 ≤ H) (hQ : 0 ≤ scaleR μ s t) (hwidth : C * H * scaleW μ s t ≤ width)
    (hAnchor : ∀ z : ℤ, |lineOffset t h (boxAnchor t h z)| ≤ H * scaleW μ s t)
    (hcontrol : P (visitControlEvent μ t h a s 2 H C)ᶜ ≤ ENNReal.ofReal (c / 2))
    (htrial : ENNReal.ofReal c ≤ P {ω |
      (stripTime a (a + s) ω (boxAnchor t h a) (boxAnchor t h (a + s))).toReal -
        tangentLine μ t (deriv (slopeCost μ) t) (boxAnchor t h (a + s) - boxAnchor t h a) <
          -(c * scaleR μ s t)}) :
    ENNReal.ofReal (c / 2) ≤ P (boxPieceEvent μ t h a (a + s) width (-(c * scaleR μ s t))
      (fun x y => x = boxAnchor t h a ∧ y = boxAnchor t h (a + s))) := by
  let T : Set (Config 1) := {ω |
    (stripTime a (a + s) ω (boxAnchor t h a) (boxAnchor t h (a + s))).toReal -
      tangentLine μ t (deriv (slopeCost μ) t) (boxAnchor t h (a + s) - boxAnchor t h a) <
        -(c * scaleR μ s t)}
  have hT : ENNReal.ofReal (c / 2 + c / 2) ≤ P T := by
    rw [show c / 2 + c / 2 = c by ring]
    exact htrial
  refine box_measure_subtract P T (visitControlEvent μ t h a s 2 H C)ᶜ _
    (by positivity) (by positivity) hT hcontrol ?_
  intro ω hω
  have hcontrolled : ω ∈ visitControlEvent μ t h a s 2 H C := by
    by_contra hb
    exact hω.2 hb
  refine box_piece_from_time μ t h a s _ hs
    ((neg_nonpos.mpr (mul_nonneg hc.le hQ)).trans (mul_nonneg hH hQ)) hwidth ?_ hcontrolled ?_
  · rintro x y ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, hAnchor _, hAnchor _⟩
  · rintro x y ⟨rfl, rfl⟩
    exact hω.1

private theorem box_piece_intersection_measure {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    {A₀ A₁ : Set (Config 1)} {E : ℕ → Set (Config 1)} {k : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hA₀m : MeasurableSet A₀) (hA₁m : MeasurableSet A₁)
    (hA₀l : IsLowerSet A₀) (hA₁l : IsLowerSet A₁)
    (hEm : ∀ i < k, MeasurableSet (E i)) (hEl : ∀ i < k, IsLowerSet (E i))
    (hqm : ENNReal.ofReal (3 / 4) ≤ P A₀) (hrm : ENNReal.ofReal (3 / 4) ≤ P A₁)
    (hEp : ∀ i < k, ENNReal.ofReal (c / 2) ≤ P (E i)) :
    ENNReal.ofReal ((3 / 4) * ((3 / 4) * (c / 2) ^ k)) ≤ P (A₀ ∩ (A₁ ∩ ⋂ i < k, E i)) := by
  obtain ⟨hmidM, hmidL, hmidP⟩ := box_measure_prefix hP E (ENNReal.ofReal (c / 2)) k hEm hEl hEp
  have hfirst := (mul_le_mul' hrm hmidP).trans
    (measure_mul_measure_le_measure_inter_of_isLowerSet hP hA₁l hmidL hA₁m hmidM)
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_pow (by positivity)]
  exact (mul_le_mul' hqm hfirst).trans
    (measure_mul_measure_le_measure_inter_of_isLowerSet hP hA₀l (hA₁l.inter hmidL)
      hA₀m (hA₁m.inter hmidM))

private theorem box_middle_cost_saving {m s l : ℕ} {K B c Qs Ql : ℝ}
    (hs : 0 < s) (hls : l ≤ 8 * ((m * m) * s)) (hQs : 0 ≤ Qs) (hK : 0 ≤ 2 * K + B + 1)
    (hscale : Ql ≤ Real.sqrt ((l : ℝ) / s) * Qs)
    (hmC : 3 * (2 * K + B + 1) ≤ (m : ℝ) * c) :
    (2 * K + B + 1) * Ql ≤ ((m * m : ℕ) : ℝ) * (c * Qs) := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hratio : Real.sqrt ((l : ℝ) / s) ≤ 3 * (m : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, (div_le_iff₀ hs').mpr ?_⟩
    have hh : (l : ℝ) ≤ 8 * ((m : ℝ) * m * s) := by exact_mod_cast hls
    exact hh.trans (by nlinarith only [show 0 ≤ (m : ℝ) * m * s by positivity])
  have hQl := hscale.trans (mul_le_mul_of_nonneg_right hratio hQs)
  have hpre := mul_le_mul_of_nonneg_right hmC (mul_nonneg (Nat.cast_nonneg m) hQs)
  have hb := mul_le_mul_of_nonneg_left hQl hK
  simp only [Nat.cast_mul]
  nlinarith only [hb, hpre]

private theorem box_confinement_width {μ : PtNorm 1} {t n l B C H D : ℝ}
    (hB : 0 ≤ B) (hCH : 0 ≤ C * H) (hn : 0 ≤ scaleR μ n t)
    (hscale : scaleR μ n t ≤ D * scaleR μ l t) :
    C * H * scaleW μ n t ≤ (B + 4 + C * H * D ^ 2) * scaleW μ l t := by
  exact (mul_le_mul_of_nonneg_left (box_width_le_of_scale_le hn hscale) hCH).trans (by
    rw [← mul_assoc (C * H)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (sq_nonneg _))

private theorem box_end_offset {μ : PtNorm 1} {t h n l B D g : ℝ} {x : Vertex 1}
    (hB : 0 ≤ B) (hl : 0 ≤ scaleR μ l t) (hscale : scaleR μ l t ≤ D * scaleR μ n t)
    (hx : |lineOffset t h x| ≤ (B + 2) * scaleW μ l t) :
    |lineOffset t h x| ≤ ((B + 2) * D ^ 2 + 1 / (2 * g ^ 2)) * scaleW μ n t := by
  exact hx.trans ((mul_le_mul_of_nonneg_left (box_width_le_of_scale_le hl hscale)
    (by positivity)).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)))

private theorem box_cut_end (a : ℤ) {q k s r l : ℕ} (hlen : q + k * s + r = l) :
    a + q + (k : ℤ) * s + r = a + l := by
  have hz : (q : ℤ) + (k : ℤ) * s + r = (l : ℤ) := by exact_mod_cast hlen
  linarith only [hz]

private theorem box_confinement_constants {H₁ J v C e δ B D : ℝ} (hH₁ : 1 ≤ H₁)
    (hC : 0 < C) (htail : ∀ u : ℝ, H₁ ≤ u → C * Real.exp (-(e * u ^ (1 : ℝ))) ≤ δ) :
    let H := max H₁ (max J (v + 1))
    let L₀ := B + 4 + C * H * D ^ 2
    1 ≤ H ∧ J ≤ H ∧ v + 1 ≤ H ∧ 0 < C * H ∧ C * Real.exp (-(e * H)) ≤ δ ∧ B + 3 < L₀ := by
  intro H L₀
  have hH : 1 ≤ H := hH₁.trans (le_max_left ..)
  have hCH : 0 < C * H := mul_pos hC (zero_lt_one.trans_le hH)
  exact ⟨hH, (le_max_left J (v + 1)).trans (le_max_right ..),
    (le_max_right J (v + 1)).trans (le_max_right ..), hCH,
    by simpa only [Real.rpow_one] using htail H (le_max_left ..),
    by dsimp [L₀]; linarith only [mul_nonneg hCH.le (sq_nonneg D)]⟩

/-- The box saving follows from compact costs, trial savings, visit control, and scale growth. -/
theorem boxEvent_prob_of_useful_of_inputs
    (h_profile_compact_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
          (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (B : ℝ),
        ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, 2 ≤ s →
          ∀ a : ℤ, ∀ h v : ℝ, 1 ≤ v →
          P {ω | ∃ x y : Vertex 1, x.1 = a ∧ y.1 = a + s ∧
              |lineOffset t h x| ≤ B * scaleW μ s t ∧ |lineOffset t h y| ≤ B * scaleW μ s t ∧
              v * scaleR μ s t <
                |(stripTime x.1 y.1 ω x y).toReal - tangentLine μ t (deriv (slopeCost μ) t) (y -
                  x)| +
                |(passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x)|} ≤
            ENNReal.ofReal (C * Real.exp (-(c * v ^ θ))))
    (h_profile_trial_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
          (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, N ≤ s → ∀ a : ℤ, ∀ h : ℝ,
          ENNReal.ofReal c ≤ P {ω |
            (stripTime a (a + s) ω (vtx a (round (t * a + h))) (vtx (a + s) (round (t * (a + s) +
              h)))).toReal -
              tangentLine μ t (deriv (slopeCost μ) t)
                (vtx (a + s) (round (t * (a + s) + h)) - vtx a (round (t * a + h))) <
              -(c * scaleR μ s t)}) ∧
        ∀ R : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, N ≤ s → ∀ a : ℤ,
          ∀ h : ℝ, ∀ x y : Vertex 1, |x.1 - a| ≤ R → |x.2 0 - round (t * a + h)| ≤ R →
            |y.1 - (a + s)| ≤ R → |y.2 0 - round (t * (a + s) + h)| ≤ R →
            ENNReal.ofReal c ≤ P {ω | (passageTime ω x y : ℝ) -
              tangentLine μ t (deriv (slopeCost μ) t) (y - x) < -(c * scaleR μ s t)})
    (h_visitControl_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
          (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ (a : ℤ) (h : ℝ) (n M : ℕ), 2 ≤ M → M ≤
          n →
          ∀ H : ℝ, 1 ≤ H →
          P (visitControlEvent μ t h a n M H C)ᶜ ≤ ENNReal.ofReal (C * Real.exp (-(c * H))))
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
          (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights
            P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
        ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
          c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
          scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
          c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ L₀ pstar : ℝ, B + 3 < L₀ ∧ 0 < pstar ∧ ∃ l₀ : ℕ, ∀ t : ℝ, |t| ≤ 5 / 4 →
      ∀ l : ℕ, l₀ ≤ l → ∀ l' : ℕ, l ≤ 2 * l' → l' ≤ 3 * l → ∀ (a : ℤ) (h : ℝ),
      ENNReal.ofReal pstar ≤ P (boxEvent μ t h (fun _ _ _ => True) B L₀ l a l') := by
  obtain ⟨g, hg, growth⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  let D := 4 + 1 / g
  let J := (B + 2) * D ^ 2 + 1 / (2 * g ^ 2)
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨d, A, θ, hd, _hA, hθ, compact⟩ := h_profile_compact_of_useful F hU P hP μ hμ J
  obtain ⟨v, hv, hvtail⟩ := box_exp_tail (C := A) (δ := 1 / 8) hd hθ (by norm_num)
  obtain ⟨c, hc, N, trial⟩ := (h_profile_trial_of_useful F hU P hP μ hμ).1
  obtain ⟨C, e, hC, he, control⟩ := h_visitControl_of_useful F hU P hP μ hμ
  let δ := min (1 / 8) (c / 2)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  obtain ⟨H₁, hH₁, htail⟩ := box_exp_tail (C := C) he (by norm_num : (0 : ℝ) < 1) hδ
  let H := max H₁ (max J (v + 1))
  let L₀ := B + 4 + C * H * D ^ 2
  obtain ⟨hH, hJH, hvH, hCH, hHtail, hL₀⟩ :=
    box_confinement_constants (J := J) (v := v) (B := B) (D := D) hH₁ hC htail
  let K := (v + 1) * D
  obtain ⟨m, hm⟩ := exists_nat_gt (max 2 (3 * (2 * K + B + 1) / c))
  have hm₂ : (2 : ℝ) ≤ m := (le_max_left _ _).trans hm.le
  have hmC : 3 * (2 * K + B + 1) ≤ (m : ℝ) * c :=
    (div_le_iff₀ hc).mp ((le_max_right _ _).trans hm.le)
  let k := m * m
  have hk : 2 ≤ k := by
    have hmN : 2 ≤ m := by exact_mod_cast hm₂
    exact hmN.trans (by simpa only [k, Nat.mul_one] using
      Nat.mul_le_mul_left m (show 1 ≤ m by omega))
  let pstar := (3 / 4) * ((3 / 4) * (c / 2) ^ k)
  refine ⟨L₀, pstar, hL₀, by dsimp [pstar]; positivity, max 32 (8 * k * (N + 2)), ?_⟩
  intro t ht l hl l' hlo hhi a h
  let q := l' / 4
  let s := l' / (2 * k)
  let r := l' - (q + k * s)
  obtain ⟨hlen, hq₂, hr₂, hql, hrl, hsN, hsl, hls⟩ := box_lengths hk
    ((le_max_left _ _).trans hl) ((le_max_right _ _).trans hl) hlo hhi
  have hl₁ : 1 ≤ l := (by decide : 1 ≤ 32).trans ((le_max_left _ _).trans hl)
  have hs₂ : 2 ≤ s := (by omega : 2 ≤ N + 2).trans hsN
  have hs₁ : 1 ≤ s := by omega
  have hlR : (1 : ℝ) ≤ l := by exact_mod_cast hl₁
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs₁
  obtain ⟨lower, upper, endScale⟩ := box_scale_bounds μ t g hg (growth t ht)
  let width := L₀ * scaleW μ l t
  have hQ (n : ℕ) (hn : 1 ≤ n) : 0 < scaleR μ n t := hg.trans_le (lower n hn)
  have hround (z : ℤ) (n : ℕ) (hn : 1 ≤ n) :
      |lineOffset t h (boxAnchor t h z)| ≤ J * scaleW μ n t :=
    box_anchor_offset_scale t h z hB hg (lower n hn)
  have hconf (n : ℕ) (hn : 1 ≤ n) (hnl : n ≤ 3 * l) :=
    box_confinement_width hB hCH.le (hQ n hn).le (upper n l hn hl₁ hnl)
  have hendOffset (n : ℕ) (hn : 1 ≤ n) (hln : l ≤ 16 * n) {x : Vertex 1}
      (hx : |lineOffset t h x| ≤ (B + 2) * scaleW μ l t) :=
    box_end_offset (g := g) hB (hQ l hl₁).le (endScale n l hn hl₁ hln) hx
  have hct (a' : ℤ) (n : ℕ) (hn : 2 ≤ n) :
      P (visitControlEvent μ t h a' n 2 H C)ᶜ ≤ ENNReal.ofReal δ :=
    (control t ht a' h n 2 le_rfl hn H hH).trans (ENNReal.ofReal_le_ofReal hHtail)
  have hend (a' : ℤ) (n : ℕ) (hn : 2 ≤ n) (hnl : n ≤ 3 * l)
      (pairs : Vertex 1 → Vertex 1 → Prop)
      (hpairs : ∀ x y, pairs x y → x.1 = a' ∧ y.1 = a' + n ∧
        |lineOffset t h x| ≤ J * scaleW μ n t ∧ |lineOffset t h y| ≤ J * scaleW μ n t) :
      ENNReal.ofReal (3 / 4) ≤ P (boxPieceEvent μ t h a' (a' + n) width
        ((v + 1) * scaleR μ n t) pairs) := by
    have hn₁ : 1 ≤ n := by omega
    exact box_end_measure P μ t h a' n pairs hn
      (mul_lt_mul_of_pos_right (lt_add_one _) (hQ n hn₁))
      (mul_le_mul_of_nonneg_right hvH (hQ n hn₁).le)
      (hconf n hn₁ hnl) hJH hpairs
      ((compact t ht n hn a' h v hv).trans (ENNReal.ofReal_le_ofReal (hvtail v le_rfl)))
      ((hct a' n hn).trans (ENNReal.ofReal_le_ofReal (min_le_left ..)))
  let cut (i : ℕ) : ℤ := a + (q : ℤ) + (i : ℤ) * s
  have hcut₀ : cut 0 = a + q := by simp [cut]
  have hcut_succ (i : ℕ) : cut (i + 1) = cut i + s := by push_cast [cut]; ring
  have hcut_end : cut k + r = a + l' := box_cut_end a hlen
  let leftPairs (x y : Vertex 1) : Prop :=
    x.1 = a ∧ |lineOffset t h x| ≤ (B + 2) * scaleW μ l t ∧ y = boxAnchor t h (cut 0)
  let rightPairs (x y : Vertex 1) : Prop :=
    x = boxAnchor t h (cut k) ∧ y.1 = a + l' ∧ |lineOffset t h y| ≤ (B + 2) * scaleW μ l t
  let middlePairs (i : ℕ) (x y : Vertex 1) : Prop :=
    x = boxAnchor t h (cut i) ∧ y = boxAnchor t h (cut (i + 1))
  let A₀ := boxPieceEvent μ t h a (a + q) width ((v + 1) * scaleR μ q t) leftPairs
  let A₁ := boxPieceEvent μ t h (cut k) (cut k + r) width ((v + 1) * scaleR μ r t) rightPairs
  let E (i : ℕ) := boxPieceEvent μ t h (cut i) (cut i + s) width (-(c * scaleR μ s t)) (middlePairs
    i)
  change q + k * s + r = l' at hlen
  have hql' : q ≤ 3 * l := (show q ≤ l' by omega).trans hhi
  have hrl' : r ≤ 3 * l := (show r ≤ l' by omega).trans hhi
  have hq₁ : 1 ≤ q := by omega
  have hr₁ : 1 ≤ r := (by decide : 1 ≤ 2).trans hr₂
  have hqm : ENNReal.ofReal (3 / 4) ≤ P A₀ := by
    apply hend a q hq₂ hql' leftPairs
    intro x y hxy
    obtain ⟨hx, hxo, hy⟩ := hxy
    subst y
    exact ⟨hx, hcut₀, hendOffset q hq₁ hql hxo, hround (cut 0) q hq₁⟩
  have hrm : ENNReal.ofReal (3 / 4) ≤ P A₁ := by
    apply hend (cut k) r hr₂ hrl' rightPairs
    intro x y hxy
    obtain ⟨hx, hy, hyo⟩ := hxy
    subst x
    exact ⟨rfl, hy.trans hcut_end.symm, hround (cut k) r hr₁, hendOffset r hr₁ hrl hyo⟩
  have hEm (i : ℕ) : ENNReal.ofReal (c / 2) ≤ P (E i) := by
    have htrial := trial t ht s (by omega) (cut i) h
    have hoff (z : ℤ) := (hround z s hs₁).trans (mul_le_mul_of_nonneg_right hJH (sq_nonneg _))
    have hcontrol := (hct (cut i) s hs₂).trans (ENNReal.ofReal_le_ofReal (min_le_right ..))
    simpa only [E, middlePairs, hcut_succ] using
      box_middle_measure P μ t h (cut i) s hs₂ hc (zero_le_one.trans hH) (hQ s hs₁).le
        (hconf s hs₁ (by omega)) hoff hcontrol (by
          simpa only [boxAnchor, Int.cast_add, Int.cast_natCast] using htrial)
  have hmass : ENNReal.ofReal pstar ≤ P (A₀ ∩ (A₁ ∩ ⋂ i < k, E i)) :=
    box_piece_intersection_measure hP hc.le
      (boxPieceEvent_measurable μ t h _ _ _ _ leftPairs)
      (boxPieceEvent_measurable μ t h _ _ _ _ rightPairs)
      (boxPieceEvent_isLowerSet μ t h _ _ _ _ leftPairs)
      (boxPieceEvent_isLowerSet μ t h _ _ _ _ rightPairs)
      (fun i _ => boxPieceEvent_measurable μ t h _ _ _ _ (middlePairs i))
      (fun i _ => boxPieceEvent_isLowerSet μ t h _ _ _ _ (middlePairs i)) hqm hrm (fun i _ => hEm i)
  refine hmass.trans (measure_mono ?_)
  intro ω hω x y hx hy hxo hyo
  obtain ⟨π, hπ, hwπ, hcπ⟩ := hω.1 x (boxAnchor t h (cut 0)) ⟨hx, hxo, rfl⟩
  obtain ⟨σ, hσ, hwσ, hcσ⟩ := hω.2.1 (boxAnchor t h (cut k)) y ⟨rfl, hy, hyo⟩
  have hcutLower (i : ℕ) : a ≤ cut i := by
    dsimp [cut]
    have hp : (0 : ℤ) ≤ (i : ℤ) * s := by positivity
    omega
  have hcutUpper (i : ℕ) (hi : i ≤ k) : cut i ≤ a + l' := by
    have hmul := Nat.mul_le_mul_right s hi
    have hcast : ((i : ℤ) * s) ≤ (k : ℤ) * s := by exact_mod_cast hmul
    dsimp [cut] at hcut_end ⊢
    have hrnn : (0 : ℤ) ≤ r := by positivity
    linarith only [hcut_end, hcast, hrnn]
  obtain ⟨τ, hτ, hwτ, hcτ⟩ := box_middle_walk μ t h ω a (a + l') cut width
    (-(c * scaleR μ s t)) k (hwπ _ π.end_mem_support) (by
      intro i hi
      have hiω := mem_iInter.mp (mem_iInter.mp hω.2.2 i) hi
      obtain ⟨p, hp, hwp, hcp⟩ := hiω _ _ ⟨rfl, rfl⟩
      refine ⟨p, fun d hd' => stripEdgeSet_mono (hcutLower i) ?_ (hp d hd'), hwp, hcp⟩
      rw [← hcut_succ]
      exact hcutUpper (i + 1) (by omega))
  have hπ' : IsStripWalk a (a + l') π := fun d hd' =>
    stripEdgeSet_mono le_rfl (hcut₀ ▸ hcutUpper 0 (Nat.zero_le _)) (hπ d hd')
  have hσ' : IsStripWalk a (a + l') σ := fun d hd' =>
    stripEdgeSet_mono (hcutLower k) hcut_end.le (hσ d hd')
  obtain ⟨hpτ, hwpτ, hcpτ⟩ := box_append_walk μ t h ω hπ' hτ hwπ hwτ hcπ hcτ
  obtain ⟨hpτσ, hwpτσ, hcpτσ⟩ := box_append_walk μ t h ω hpτ hσ' hwpτ hwσ hcpτ hcσ
  have hsave : (2 * K + B + 1) * scaleR μ l t ≤ (k : ℝ) * (c * scaleR μ s t) :=
    box_middle_cost_saving (by omega) hls (hQ s hs₁).le
      (by have := zero_lt_one.trans_le hv; dsimp [K]; positivity)
      (growth t ht s l hsR (by exact_mod_cast hsl)).2.1 hmC
  have hendCost (n : ℕ) (hn : 1 ≤ n) (hnl : n ≤ 3 * l) :
      (v + 1) * scaleR μ n t ≤ K * scaleR μ l t := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (upper n l hn hl₁ hnl) (by linarith only [hv])
  refine ⟨(π.append τ).append σ, trivial, hpτσ, hwpτσ, ?_⟩
  exact hcpτσ.trans (by linarith only [hsave, hendCost q hq₁ hql', hendCost r hr₁ hrl'])

end FPPCurvature
