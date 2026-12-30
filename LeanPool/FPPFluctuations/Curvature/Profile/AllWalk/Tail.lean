/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Lattice.IntCoordinates
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPFluctuations.Lattice.IntCoordinates.Frame
public import LeanPool.FPPFluctuations.Lattice.RegLocal.Connection
public import LeanPool.FPPFluctuations.Lattice.RegLocal.Point
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import LeanPool.FPPFluctuations.Lattice.Scale

/-! Pair and cap estimates in the tangent coordinates used by the stopping rule. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

theorem allWalk_envelope_le (μ : PtNorm 1) (t : ℝ) {c s : ℝ} (hc : 0 < c) (hs : 1 ≤ s)
    (h : ∀ r : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t) :
    envelopeB μ (1 / 10) 1 s t ≤ max 1 c⁻¹ * scaleR μ s t := by
  refine envelopeB_le_of_forall μ hs t fun r hr hrs => ?_
  rw [scaleRA_one]
  have h₁ : (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ c⁻¹ * scaleR μ s t := by
    exact (le_div_iff₀' hc).2 (by simpa only [mul_assoc] using h r hr hrs) |>.trans_eq (by ring)
  exact h₁.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (Provider.scaleR_spec μ (zero_lt_one.trans_le hs) t).1.le)

theorem allWalk_measure_pair
    (h_measure_pair_tail_of_abs_le : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (T : ℝ) (_hT : 1 ≤ T) (K : ℝ) (_hK : 1 ≤ K),
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ T →
      ∀ n : ℕ, 1 ≤ n → ∀ q w : ℝ, 0 < q → 0 < w → envelopeB μ (1 / 10) 1 n t ≤ K * q →
      w ≤ q ^ 2 →
      ∀ a i : ℤ, ∀ m : ℕ, 1 ≤ m → ∀ j : ℤ, |(j : ℝ) / m| ≤ 2 * T →
      ∀ v : ℝ, 1 ≤ v →
        P {ω | C * q * v ^ 2 * (intTimeFactor ((m : ℝ) / n) +
            Real.sqrt (|(j - t * m) / w|)) <
          |(passageTime ω (vtx a i) (vtx (a + m) (i + j)) : ℝ) -
            m * slopeCost μ ((j : ℝ) / m)|} ≤ ENNReal.ofReal (Real.exp (-v)))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (K : ℝ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ m : ℕ, 1 ≤ m →
      envelopeB μ (1 / 10) 1 m t ≤ K * scaleR μ m t →
      ∀ x y : Vertex 1, 0 < (y.1 : ℝ) - x.1 → (y.1 : ℝ) - x.1 ≤ 6 * m →
        |(y.2 0 : ℝ) - x.2 0| ≤ (5 / 2) * ((y.1 : ℝ) - x.1) →
        ∀ v : ℝ, 1 ≤ v →
          let q := scaleR μ m t
          P {ω | C * v ^ 2 * (3 + Real.sqrt (|regTransverse t x y| / q ^ 2)) * q <
            |(passageTime ω x y : ℝ) - μ.val (point y - point x)|} ≤
            ENNReal.ofReal (Real.exp (-v)) := by
  obtain ⟨C, hC, htail⟩ :=
    h_measure_pair_tail_of_abs_le F hU P hP μ hμ (5 / 4) (by norm_num) K hK
  refine ⟨C, hC, fun t ht m hm hB x y hn hn₆ hsl v hv => ?_⟩
  let k := (y.1 - x.1).toNat
  let j := y.2 0 - x.2 0
  have hnZ : 0 < y.1 - x.1 := by exact_mod_cast (show 0 < ((y.1 - x.1 : ℤ) : ℝ) by push_cast; exact
    hn)
  have hkZ : (k : ℤ) = y.1 - x.1 := Int.toNat_of_nonneg hnZ.le
  have hk : (k : ℝ) = y.1 - x.1 := by exact_mod_cast hkZ
  have hj : (j : ℝ) = y.2 0 - x.2 0 := Int.cast_sub ..
  have hkpos : 0 < (k : ℝ) := hk ▸ hn
  have hk₁ : 1 ≤ k := by exact_mod_cast (show 0 < k by exact_mod_cast hkpos)
  have hmr : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hq := (Provider.scaleR_spec μ hmr t).1
  have hxy : vtx (x.1 + (k : ℤ)) (x.2 0 + j) = y := by
    apply Prod.ext
    · change x.1 + (k : ℤ) = y.1
      rw [hkZ]; omega
    · funext i
      fin_cases i
      change x.2 0 + j = y.2 0
      dsimp [j]; omega
  have hxx : vtx x.1 (x.2 0) = x := by
    apply Prod.ext
    · rfl
    · funext i
      fin_cases i
      rfl
  have hnorm := regLocal_norm_eq_slope μ x y hn
  rw [← hk, ← hj] at hnorm
  have hsl' : |(j : ℝ) / k| ≤ 2 * (5 / 4) := by
    rw [abs_div, abs_of_pos hkpos, div_le_iff₀ hkpos, hj, hk]
    norm_num at hsl ⊢
    exact hsl
  have htF : intTimeFactor ((k : ℝ) / m) ≤ 3 := by
    unfold intTimeFactor
    split_ifs with h
    · exact (Real.rpow_le_rpow (by positivity) h (by norm_num)).trans (by norm_num)
    · apply (Real.sqrt_le_iff).2
      refine ⟨by norm_num, (div_le_iff₀ hmr).2 ?_⟩
      rw [hk]
      exact hn₆.trans (by linarith)
  have htr : (j : ℝ) - t * k = regTransverse t x y := by rw [hj, hk, regTransverse]
  have htail' := htail t ht m hm _ _ hq (sq_pos_of_pos hq) hB le_rfl x.1 (x.2 0) k hk₁ j hsl' v hv
  rw [hxx, hxy, ← hnorm, htr, abs_div, abs_of_nonneg (sq_nonneg (scaleR μ m t))] at htail'
  refine (measure_mono ?_).trans htail'
  intro ω hω
  change C * v ^ 2 * (3 + Real.sqrt (|regTransverse t x y| / scaleR μ m t ^ 2)) *
    scaleR μ m t < |(passageTime ω x y : ℝ) - μ.val (point y - point x)| at hω
  change _ < |(passageTime ω x y : ℝ) - μ.val (point y - point x)|
  refine lt_of_le_of_lt ?_ hω
  calc
    _ ≤ C * scaleR μ m t * v ^ 2 * (3 + Real.sqrt (|regTransverse t x y| / scaleR μ m t ^ 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add_left htF _) (by positivity)
    _ = _ := by ring

theorem allWalk_measure_caps
    (h_measure_free_connect_of_abs_le : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (T : ℝ) (_hT : 1 ≤ T) (_hT₂ : T ≤ 2)
    (K : ℝ) (_hK : 1 ≤ K),
    ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ ≤ 1 / 32 ∧
      ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ T →
        ∀ n : ℕ, n₀ ≤ n → ∀ q w : ℝ, ∀ hq : 0 < q,
        0 < w → scaleR μ n t ≤ q → q ≤ K * envelopeB μ (1 / 10) 1 n t →
        envelopeB μ (1 / 10) 1 n t ≤ K * q →
        (n : ℝ) * secondDiff μ t (w / n) = q →
        ∀ x : Vertex 1, ∀ v : ℝ, 1 ≤ v →
          P {ω | ∃ d : Vertex 1, |(d.1 : ℝ) - a * n| ≤ θ * a * n ∧
            |(d.2 0 : ℝ) - t * d.1| ≤ θ * a * w ∧
            (C * a ^ (1 / 10 : ℝ) * v ^ 2 <
                intFreeCost μ t (symmSecant μ t (w / n)) q hq ω x (x + d) ∨
              C * a ^ (1 / 10 : ℝ) * v ^ 2 <
                intFreeCost μ t (symmSecant μ t (w / n)) q hq ω (x - d) x)} ≤
            ENNReal.ofReal (C * Real.exp (-v)))
    (h_width_bounds_and_abs_symmSecant_sub_le : ∀ (μ : PtNorm 1) {s q w : ℝ} (_hs : 0 < s)
    (_hw : 0 < w) (t : ℝ) (_hq : scaleR μ s t ≤ q) (_heq : s * secondDiff μ t (w / s) = q)
    {b : ℝ} (_hb : ∀ y : ℝ, slopeCost μ t + b * (y - t) ≤ slopeCost μ y),
    scaleR μ s t ^ 2 ≤ w ∧ w ≤ q * scaleR μ s t ∧ q * scaleR μ s t ≤ q ^ 2 ∧
      |symmSecant μ t (w / s) - b| ≤ q / w)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (K : ℝ) (hK : 1 ≤ K) :
    ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ ≤ 1 / 32 ∧ ∃ N : ℕ, 1 ≤ N ∧
      ∀ t : ℝ, |t| ≤ 5 / 4 →
      (∀ y : ℝ, slopeCost μ t + deriv (slopeCost μ) t * (y - t) ≤ slopeCost μ y) →
      ∀ n : ℕ, N ≤ n → envelopeB μ (1 / 10) 1 n t ≤ K * scaleR μ n t →
      ∀ x : Vertex 1, ∀ v : ℝ, 1 ≤ v →
        let b := deriv (slopeCost μ) t
        let q := scaleR μ n t
        let L := (C + 1) * v ^ 2 * q
        P (regLocalForward μ t b θ q L n x) ≤ ENNReal.ofReal (C * Real.exp (-v)) ∧
        P (regLocalBackward μ t b θ q L n x) ≤ ENNReal.ofReal (C * Real.exp (-v)) := by
  obtain ⟨C, θ, hC, hθ, hθ₁, hcap⟩ :=
    h_measure_free_connect_of_abs_le F hU P hP μ hμ (5 / 4) (by norm_num) (by norm_num) K hK
  obtain ⟨N, hN, hcap⟩ := hcap 1 one_pos le_rfl
  refine ⟨C, θ, hC, hθ, hθ₁, N, hN, fun t ht hb n hn hB x v hv => ?_⟩
  let q := scaleR μ n t
  let w := q ^ 2
  let b := deriv (slopeCost μ) t
  let p := symmSecant μ t (w / n)
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hN.trans hn
  have hn₀ := zero_lt_one.trans_le hn₁
  obtain ⟨hq, hqeq⟩ := Provider.scaleR_spec μ hn₀ t
  have hw : 0 < w := sq_pos_of_pos hq
  have hqB : q ≤ envelopeB μ (1 / 10) 1 n t := by
    simpa only [scaleRA_one] using scaleRA_le_envelopeB μ (by norm_num : (0 : ℝ) < 1 / 10)
      zero_lt_one hn₁ t
  have hB₀ := hq.le.trans hqB
  have hp : |p - b| ≤ q / w :=
    (h_width_bounds_and_abs_symmSecant_sub_le μ hn₀ hw t le_rfl hqeq hb).2.2.2
  have hprob := hcap t ht n hn q w hq hw le_rfl
    (hqB.trans (le_mul_of_one_le_left hB₀ hK)) hB hqeq x v hv
  simp only [one_mul, mul_one, Real.one_rpow] at hprob
  have hchange (u z : Vertex 1) (ω : Config 1)
      (hz : |regTransverse t u z| ≤ θ * w)
      (hc : (C + 1) * v ^ 2 * q < (passageTime ω u z : ℝ) - regLinear μ t b u z) :
      C * v ^ 2 < intFreeCost μ t p q hq ω u z := by
    have hl : regLinear μ t p u z - regLinear μ t b u z ≤ q := by
      rw [regLocal_linear_eq, regLocal_linear_eq,
        show slopeCost μ t * ((z.1 : ℝ) - u.1) + p * regTransverse t u z -
            (slopeCost μ t * ((z.1 : ℝ) - u.1) + b * regTransverse t u z) =
          (p - b) * regTransverse t u z by ring]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      calc
        _ ≤ q / w * (θ * w) := mul_le_mul hp hz (abs_nonneg _) (by positivity)
        _ = θ * q := by field_simp
        _ ≤ q := mul_le_of_le_one_left hq.le (hθ₁.trans (by norm_num))
    have hv₂ : 1 ≤ v ^ 2 := by nlinarith only [hv, sq_nonneg (v - 1)]
    have hqv := mul_le_mul_of_nonneg_right hv₂ hq.le
    change C * v ^ 2 < ((passageTime ω u z : ℝ) - regLinear μ t p u z) / q
    apply (lt_div_iff₀ hq).2
    linarith only [hc, hl, hqv, show (C + 1) * v ^ 2 * q = C * v ^ 2 * q + v ^ 2 * q by ring]
  constructor
  · refine (measure_mono ?_).trans hprob
    rintro ω ⟨y, ht', hz, hc⟩
    refine ⟨y - x, ?_, ?_, Or.inl ?_⟩
    · simpa only [Prod.fst_sub, Int.cast_sub] using ht'
    · simpa only [regTransverse, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub] using hz
    · rw [add_sub_cancel]
      exact hchange x y ω hz hc
  · refine (measure_mono ?_).trans hprob
    rintro ω ⟨y, ht', hz, hc⟩
    refine ⟨x - y, ?_, ?_, Or.inr ?_⟩
    · simpa only [Prod.fst_sub, Int.cast_sub] using ht'
    · simpa only [regTransverse, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub] using hz
    · rw [sub_sub_cancel]
      exact hchange y x ω hz hc

end FPPCurvature
