/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Lattice.IntCoordinates
public import LeanPool.FPPFluctuations.Lattice.IntCoordinates.Frame
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
import LeanPool.FPPFluctuations.Curvature.Profile.AllWalk.Local
import LeanPool.FPPFluctuations.Curvature.Profile.AllWalk.Counting
import LeanPool.FPPFluctuations.Curvature.Profile.AllWalk.Orientation
import LeanPool.FPPFluctuations.Lattice.RegLocal.Geometry
import LeanPool.FPPFluctuations.Lattice.Scale

/-! Initial and terminal rectangle estimates at every real scale (pl:2325–2368). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

private theorem allWalk_offset_zero (t : ℝ) (x : Vertex 1) :
    lineOffset t 0 x = regTransverse t 0 x := by
  simp only [lineOffset, regTransverse, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply,
    Int.cast_zero, sub_zero]

private theorem allWalk_offset_displacement (t : ℝ) (x y : Vertex 1) :
    lineOffset t 0 (y - x) = regTransverse t x y := by
  simp only [lineOffset, regTransverse, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
    Int.cast_sub, sub_zero]

private theorem allWalk_reducedCost_eq (μ : PtNorm 1) (t b : ℝ) (ω : Config 1)
    {x y : Vertex 1} (π : (latticeGraph 1).Walk x y) :
    reducedCost μ t b ω π = regStopCost μ t b ω π := by
  simp only [reducedCost, tangentLine, regStopCost, regLocal_linear_eq, regTransverse,
    Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]

private theorem allWalk_extend_scale {μ : PtNorm 1} {t m M c C c' C' K : ℝ}
    (hm : 0 < m) (hmM : m ≤ M) (hM : M ≤ K * m)
    (hq : 0 < scaleR μ m t)
    (hqQ : scaleR μ m t ≤ scaleR μ M t) (hQq : scaleR μ M t ≤ K * scaleR μ m t)
    (hc : 0 ≤ c) (hc' : c * K ≤ c') (hC' : 0 ≤ C') (hC : C' * K ≤ C)
    (a b v : ℝ) (hv : 0 ≤ v) :
    allWalkFailure μ t m a b c C v ⊆ allWalkFailure μ t M a b c' C' v := by
  have hM₀ := hm.trans_le hmM
  have hQ := hq.trans_le hqQ
  rintro ω ⟨x, y, π, hx, ht, hπ⟩
  let d := regStopDx x y
  let z := |regTransverse t x y|
  let q := scaleR μ m t
  let Q := scaleR μ M t
  have hpos : c * z / q ≤ c' * z / Q := by
    apply (div_le_div_iff₀ hq hQ).2
    have h₁ := mul_le_mul_of_nonneg_left hQq hc
    have h₂ := mul_le_mul_of_nonneg_right hc' hq.le
    have h₃ : c * Q ≤ c' * q := by nlinarith only [h₁, h₂]
    nlinarith only [mul_le_mul_of_nonneg_right h₃ (abs_nonneg (regTransverse t x y))]
  have hneg : c * (max (-d) 0 / m) * q ≤ c' * (max (-d) 0 / M) * Q := by
    have h₁ : c / m ≤ c' / M := by
      apply (div_le_div_iff₀ hm hM₀).2
      have hh := mul_le_mul_of_nonneg_left hM hc
      have hh' := mul_le_mul_of_nonneg_right hc' hm.le
      linarith only [hh, hh', show c * (K * m) = (c * K) * m by ring]
    have h₂ := mul_le_mul h₁ hqQ hq.le ((div_nonneg hc hm.le).trans h₁)
    have h₃ := mul_le_mul_of_nonneg_left h₂ (le_max_right (-d) 0)
    convert h₃ using 1 <;> ring
  have hforward : C' * (v + max d 0 / M) * Q ≤ C * (v + max d 0 / m) * q := by
    have hd := le_max_right d 0
    have h₁ := add_le_add (le_refl v) (div_le_div_of_nonneg_left hd hm hmM)
    have h₂ := mul_le_mul h₁ hQq hQ.le (add_nonneg hv (div_nonneg hd hm.le))
    have h₃ := mul_le_mul_of_nonneg_left h₂ hC'
    have h₄ := mul_le_mul_of_nonneg_right hC
      (mul_nonneg (add_nonneg hv (div_nonneg hd hm.le)) hq.le)
    linarith only [h₃, h₄, show C' * ((v + max d 0 / m) * (K * q)) =
      (C' * K) * ((v + max d 0 / m) * q) by ring,
      show C * (v + max d 0 / m) * q = C * ((v + max d 0 / m) * q) by ring,
      show C' * (v + max d 0 / M) * Q = C' * ((v + max d 0 / M) * Q) by ring]
  refine ⟨x, y, π, ⟨hx.1, hx.2.trans (add_le_add (le_refl a) hmM)⟩,
    ⟨ht.1, ht.2.trans (add_le_add (le_refl b) (pow_le_pow_left₀ hq.le hqQ 2))⟩, ?_⟩
  exact hπ.trans_le (sub_le_sub (add_le_add hpos hneg) hforward)

/-- d:allwalk / d:amp (pl:2325–2331): walks from a rectangle `[a, a+m] × [b, b+W_m]` in
coordinates `(v₁, P(v))`; second conjunct: the rectangle containing the final point. -/
theorem allwalk_reducedCost_lower_of_useful_of_inputs
    (h_tangent_secondDiff_scaleR_powers_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ p₀ p₁ β₀ β₁ c C u₀ : ℝ, 1 < p₀ ∧ p₀ ≤ p₁ ∧ 1 / 10 ≤ β₀ ∧ β₀ ≤ β₁ ∧ β₁ < 1 / 2 ∧
      0 < c ∧ 0 < C ∧ 0 < u₀ ∧
      ∀ t : ℝ, |t| ≤ 5 / 4 →
        (∀ u : ℝ, 0 < u → u ≤ u₀ →
          0 < secondDiff μ t u ∧
          c * secondDiff μ t u ≤ regTangent μ t (deriv (slopeCost μ) t) u ∧
          regTangent μ t (deriv (slopeCost μ) t) u ≤ C * secondDiff μ t u ∧
          c * secondDiff μ t u ≤ regTangent μ t (deriv (slopeCost μ) t) (-u) ∧
          regTangent μ t (deriv (slopeCost μ) t) (-u) ≤ C * secondDiff μ t u ∧
          c * (u * (deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) (t - u))) ≤
            secondDiff μ t u ∧
          secondDiff μ t u ≤
            C * (u * (deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) (t - u)))) ∧
        (∀ u v : ℝ, 0 < u → u ≤ v → v ≤ u₀ →
          c * (v / u) ^ p₀ * secondDiff μ t u ≤ secondDiff μ t v ∧
          secondDiff μ t v ≤ C * (v / u) ^ p₁ * secondDiff μ t u) ∧
        (∀ r s : ℝ, 1 ≤ r → r ≤ s →
          c * (s / r) ^ β₀ * scaleR μ r t ≤ scaleR μ s t ∧
          scaleR μ s t ≤ C * (s / r) ^ β₁ * scaleR μ r t))
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (h_width_bounds_and_abs_symmSecant_sub_le : ∀ (μ : PtNorm 1) {s q w : ℝ} (_hs : 0 < s)
    (_hw : 0 < w) (t : ℝ) (_hq : scaleR μ s t ≤ q) (_heq : s * secondDiff μ t (w / s) = q)
    {b : ℝ} (_hb : ∀ y : ℝ, slopeCost μ t + b * (y - t) ≤ slopeCost μ y),
    scaleR μ s t ^ 2 ≤ w ∧ w ≤ q * scaleR μ s t ∧ q * scaleR μ s t ≤ q ^ 2 ∧
      |symmSecant μ t (w / s) - b| ≤ q / w)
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
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ m : ℝ, 1 ≤ m → ∀ a b : ℝ,
      ∀ v : ℝ, 1 ≤ v →
      P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
          a ≤ x.1 ∧ (x.1 : ℝ) ≤ a + m ∧ b ≤ lineOffset t 0 x ∧ lineOffset t 0 x ≤ b + scaleW μ m t ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω π <
            c * |lineOffset t 0 (y - x)| / scaleR μ m t +
            c * (max (-((y - x).1 : ℝ)) 0 / m) * scaleR μ m t -
            C * (v + max ((y - x).1 : ℝ) 0 / m) * scaleR μ m t} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v))) ∧
      P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
          a ≤ y.1 ∧ (y.1 : ℝ) ≤ a + m ∧ b ≤ lineOffset t 0 y ∧ lineOffset t 0 y ≤ b + scaleW μ m t ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω π <
            c * |lineOffset t 0 (y - x)| / scaleR μ m t +
            c * (max (-((y - x).1 : ℝ)) 0 / m) * scaleR μ m t -
            C * (v + max ((y - x).1 : ℝ) 0 / m) * scaleR μ m t} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v))) := by
  obtain ⟨θ, A, c₁, α, D₀, hθ, hA, hc₁, hα, hD₀, hlocal⟩ :=
    allWalk_measure_cheap_witness_of_inputs h_tangent_secondDiff_scaleR_powers_of_useful
    h_scaleR_growth
      h_width_bounds_and_abs_symmSecant_sub_le h_measure_pair_tail_of_abs_le
      h_measure_free_connect_of_abs_le F hU P hP μ hμ
  obtain ⟨k, hk, hgrowth⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  obtain ⟨c', C', B, hc', hC', hB, N, _, hnat⟩ :=
    allWalk_measure_amplified hP μ hθ hA hc₁ hα hD₀ hk
      (fun t ht m hm => (hgrowth t ht 1 m le_rfl (by exact_mod_cast hm)).2.2) hlocal
  let K : ℝ := N + 2
  have hK : 1 ≤ K := by dsimp [K]; linarith only [Nat.cast_nonneg (α := ℝ) N]
  have hK₀ := zero_lt_one.trans_le hK
  let c := min 1 (c' / K)
  let C := max B (C' * K)
  have hc : 0 < c := lt_min one_pos (div_pos hc' hK₀)
  have hC : 0 < C := hB.trans_le (le_max_left ..)
  have hcK : c * K ≤ c' := (le_div_iff₀ hK₀).1 (min_le_right ..)
  have hCK : C' * K ≤ C := le_max_right ..
  have hstart (t : ℝ) (ht : |t| ≤ 5 / 4) (m : ℝ) (hm : 1 ≤ m) (a b v : ℝ) (hv : 1 ≤ v) :
      P (allWalkFailure μ t m a b c C v) ≤ ENNReal.ofReal (C * Real.exp (-(c * v))) := by
    let M := max N ⌈m⌉₊
    have hm₀ := zero_lt_one.trans_le hm
    have hmM : m ≤ (M : ℝ) := (Nat.le_ceil m).trans
      (by exact_mod_cast (le_max_right N ⌈m⌉₊))
    have hM : (M : ℝ) ≤ K * m := by
      rw [Nat.cast_max, max_le_iff]
      have hN₀ : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      have hNm := le_mul_of_one_le_right hN₀ hm
      have hceil := (Nat.ceil_lt_add_one hm₀.le).le
      dsimp [K]
      constructor <;> nlinarith only [hN₀, hNm, hceil, hm]
    have hq := (Provider.scaleR_spec μ hm₀ t).1
    have hqQ := scaleR_mono μ hm₀ hmM t
    have hsqrt : Real.sqrt ((M : ℝ) / m) ≤ K := by
      refine (Real.sqrt_le_iff).2 ⟨hK₀.le, ((div_le_iff₀ hm₀).2 hM).trans ?_⟩
      nlinarith only [mul_le_mul_of_nonneg_right hK hK₀.le]
    have hQq := (hgrowth t ht m M hm hmM).2.1.trans
      (mul_le_mul_of_nonneg_right hsqrt hq.le)
    have hsub := allWalk_extend_scale hm₀ hmM hM hq hqQ hQq hc.le hcK hC'.le hCK a b v
      (zero_lt_one.trans_le hv).le
    refine (measure_mono hsub).trans ((hnat M (le_max_left ..) t ht a b v hv).trans ?_)
    apply ENNReal.ofReal_le_ofReal
    refine mul_le_mul (le_max_left ..) (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) hC.le
    have hh := mul_le_mul_of_nonneg_right (min_le_left 1 (c' / K)) (zero_lt_one.trans_le hv).le
    linarith only [hh]
  refine ⟨c, C, hc, hC, fun t ht m hm a b v hv => ?_⟩
  have hfinish : P (allWalkTerminalFailure μ t m a b c C v) ≤
      ENNReal.ofReal (C * Real.exp (-(c * v))) := by
    rw [allWalk_measure_terminal_eq hP]
    exact hstart t ht m hm _ _ v hv
  constructor
  · convert hstart t ht m hm a b v hv using 2
    ext ω
    simp only [allWalk_offset_displacement]
    simp only [allWalkFailure, mem_ofPred_eq, mem_Icc, scaleW, allWalk_offset_zero,
      allWalk_reducedCost_eq, Prod.fst_sub, Int.cast_sub, regStopDx,
      and_assoc]
  · convert hfinish using 2
    ext ω
    simp only [allWalk_offset_displacement]
    simp only [allWalkTerminalFailure, mem_ofPred_eq, mem_Icc, scaleW, allWalk_offset_zero,
      allWalk_reducedCost_eq, Prod.fst_sub, Int.cast_sub, regStopDx,
      and_assoc]

end FPPCurvature
