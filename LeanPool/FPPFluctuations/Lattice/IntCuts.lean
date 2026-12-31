/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntCuts.Defs
public import LeanPool.FPPFluctuations.Lattice.ScWidth.Defs
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPFluctuations.Lattice.Convex.Defs
public import LeanPool.FPPFluctuations.Lattice.IntCoordinates.Frame
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
import LeanPool.FPPFluctuations.Lattice.IntCuts.Walks
import LeanPool.FPPFluctuations.Lattice.IntCuts.Counting
import LeanPool.FPPFluctuations.Lattice.IntCuts.Scales
import LeanPool.FPPFluctuations.Lattice.IntCuts.Deficits
import LeanPool.FPPFluctuations.Lattice.IntCuts.Comparison
import LeanPool.FPPFluctuations.Lattice.IntCuts.Localization
import LeanPool.FPPFluctuations.Lattice.IntCells.Localization
import LeanPool.FPPFluctuations.Lattice.IntCells.Scales
import LeanPool.FPPFluctuations.Lattice.IntSparse
import LeanPool.FPPFluctuations.Lattice.RegPaths
import LeanPool.FPPFluctuations.Lattice.ScCell.Geometry
import LeanPool.FPPFluctuations.Lattice.StripCompare
import LeanPool.FPPFluctuations.Lattice.ThmD
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import LeanPool.FPPFluctuations.Lattice.StrictCmp.HighEdges

/-! Bounded and eligible cuts of a minimum-cost free walk, from intrinsic.tex 575–588. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

private theorem cut_length_tendsto {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {L : ℕ} (hL : 1 ≤ L) :
    Tendsto (fun j => L * n j) atTop atTop ∧ Tendsto (fun j => (↑(L * n j) : ℝ)) atTop atTop := by
  have hNj : Tendsto (fun j => L * n j) atTop atTop := by
    refine tendsto_atTop.mpr fun m => (hn.eventually_ge_atTop m).mono fun j hj => ?_
    exact hj.trans (by simpa only [one_mul] using Nat.mul_le_mul_right (n j) hL)
  exact ⟨hNj, tendsto_natCast_atTop_atTop.comp hNj⟩

private theorem cut_fixed_exp_bound : Real.exp (-8) ≤ 1 / 8 := by
  rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 8)]
  linarith only [Real.add_one_le_exp (8 : ℝ)]

private theorem cut_exception_threshold {C₀ β θ : ℝ}
    (hC₀ : 0 < C₀) (hβ : 0 < β) (hθ : 0 < θ) :
    ∃ v₀ : ℝ, 1 ≤ v₀ ∧
      let δ := ENNReal.ofReal (C₀ * Real.exp (-(β * v₀ ^ θ)))
      δ + δ ≤ ENNReal.ofReal (1 / 8) := by
  have hδlim : Tendsto (fun v : ℝ => C₀ * Real.exp (-(β * v ^ θ))) atTop (𝓝 0) := by
    have hh := (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp ((tendsto_rpow_atTop hθ).const_mul_atTop hβ))).const_mul C₀
    simpa only [Function.comp_def, mul_zero] using hh
  obtain ⟨v₀, hv₀, hvsmall⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (hδlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16)))).exists
  let δ := ENNReal.ofReal (C₀ * Real.exp (-(β * v₀ ^ θ)))
  have hδ : δ + δ ≤ ENNReal.ofReal (1 / 8) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hvsmall])
  exact ⟨v₀, hv₀, hδ⟩

private theorem cut_disjoint_blocks (k N : ℕ) (hN₂ : 2 ≤ N) :
    let a (j : Fin k) : ℤ := (j.val : ℤ) * N
    let f (j : Fin k) : ℤ := a j + N
    (∀ j : Fin k, a j + 2 ≤ f j) ∧ Pairwise (fun i j => f i ≤ a j ∨ f j ≤ a i) := by
  intro a f
  have hgap (j : Fin k) : a j + 2 ≤ f j := by
    dsimp only [f]
    exact add_le_add_right (by exact_mod_cast hN₂) _
  have hdisj : Pairwise fun i j => f i ≤ a j ∨ f j ≤ a i := by
    intro i j hij
    have hh (i j : Fin k) (hij : i < j) : f i ≤ a j := by
      have hh : (i.val : ℤ) + 1 ≤ j.val := by exact_mod_cast hij
      simpa only [f, a, add_mul, one_mul] using
        mul_le_mul_of_nonneg_right hh (Int.natCast_nonneg N)
    rcases lt_or_gt_of_ne hij with h | h
    · exact Or.inl (hh i j h)
    · exact Or.inr (hh j i h)
  exact ⟨hgap, hdisj⟩

private theorem cut_width_budget (μ : PtNorm 1) {n N m k : ℕ} {s R L r : ℝ}
    (hn : (1 : ℝ) ≤ n) (hnN : (n : ℝ) ≤ N) (hm : (1 : ℝ) ≤ m)
    (hL : 0 ≤ L) (hr : 1 ≤ r) (hR : 0 < R)
    (hplat : envelopeB μ (1 / 10) 1 N s = L * envelopeB μ (1 / 10) 1 n s)
    (hplat' : envelopeB μ (1 / 10) 1 m s = r * envelopeB μ (1 / 10) 1 N s)
    (hnear : envelopeB μ (1 / 10) 1 n s ≤ 2 * scaleR μ n s)
    (hrk : r = (k : ℝ) ^ (1 / 10 : ℝ)) :
    let w := scWidth μ N s (envelopeB μ (1 / 10) 1 N s)
    let W := scWidth μ m s (envelopeB μ (1 / 10) 1 m s)
    0 < w → R * (W / w) ≤ 4 * L ^ 2 * R * (k : ℝ) ^ (1 / 5 : ℝ) := by
  intro w W hw
  have hwr : W ≤ (4 * L ^ 2 * r ^ 2) * w :=
    intCut_width_ratio μ hn hnN hm hL (zero_le_one.trans hr) hplat hplat' hnear
  have hh := (div_le_iff₀ hw).2 hwr
  refine (mul_le_mul_of_nonneg_left hh hR.le).trans_eq ?_
  rw [hrk, ← Real.rpow_mul_natCast (Nat.cast_nonneg k)]
  norm_num
  ring

private theorem cut_centered_budget (μ : PtNorm 1) {m : ℕ} {s U Q' : ℝ}
    {ω : Config 1} {γ : (latticeGraph 1).Walk 0 (vtx m (round ((m : ℝ) * s)))}
    {W : ℝ} (hW' : 0 < W) (hm₀ : 0 < (m : ℝ)) (hQ' : 0 < Q') (hQ1 : 1 ≤ Q')
    (hγ : walkCost ω γ = passageTime ω 0 (vtx m (round ((m : ℝ) * s))))
    (htgood : (passageTime ω 0 (vtx m (round ((m : ℝ) * s))) : ℝ) -
      m * slopeCost μ s ≤ (U * 8 ^ 2) * Q') :
    let y := vtx m (round ((m : ℝ) * s))
    let b' := symmSecant μ s (W / m)
    let D := U * (8 : ℝ) ^ 2 + μ.val (pt2 0 1) / 2
    ((walkCost ω γ : ℝ) - scLinear μ s b' y) / Q' ≤ D := by
  intro y b' D
  have hD' : ((walkCost ω γ : ℝ) - scLinear μ s b' y) / Q' ≤ D := by
    rw [hγ]
    have hh := intCut_centered_le μ m s b' (passageTime ω 0 y)
      (U * 8 ^ 2 * Q') (intCut_abs_secant_le μ s (div_pos hW' hm₀)) htgood
    apply (div_le_iff₀ hQ').2
    have hc := mul_le_mul_of_nonneg_left hQ1 (show 0 ≤ μ.val (pt2 0 1) / 2 by
      exact div_nonneg (apply_nonneg _ _) (by norm_num))
    dsimp only [D]
    linarith only [hh, hc]
  exact hD'

private theorem cut_centered_total (μ : PtNorm 1) {N m k : ℕ} {s U Q Q' w : ℝ}
    {ω : Config 1} (hN₀ : 0 < (N : ℝ)) (hw : 0 < w) (hQ : 0 < Q)
    (hQ1 : 1 ≤ Q) (hkR : (1 : ℝ) ≤ k) (hU : 0 ≤ U)
    (hplat' : Q' = (k : ℝ) ^ (1 / 10 : ℝ) * Q)
    (htgood : (passageTime ω 0 (vtx m (round ((m : ℝ) * s))) : ℝ) -
      m * slopeCost μ s ≤ U * 8 ^ 2 * Q') :
    let y := vtx m (round ((m : ℝ) * s))
    let b := symmSecant μ s (w / N)
    let D := U * (8 : ℝ) ^ 2 + μ.val (pt2 0 1) / 2
    ((passageTime ω 0 y : ℝ) - scLinear μ s b y) / Q ≤ D * k := by
  intro y b D
  let r := (k : ℝ) ^ (1 / 10 : ℝ)
  have hh := intCut_centered_le μ m s b (passageTime ω 0 y)
    (U * 8 ^ 2 * Q') (intCut_abs_secant_le μ s (div_pos hw hN₀)) htgood
  have hrk : r ≤ (k : ℝ) := by
    simpa only [r, Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hkR (show (1 / 10 : ℝ) ≤ 1 by norm_num)
  have hQk : Q' ≤ Q * k := by
    rw [hplat', mul_comm Q]
    exact mul_le_mul_of_nonneg_right hrk hQ.le
  have h₁ := mul_le_mul_of_nonneg_left hQk (show 0 ≤ U * 8 ^ 2 by positivity)
  have h₂ : μ.val (pt2 0 1) / 2 ≤ (μ.val (pt2 0 1) / 2) * (Q * k) :=
    le_mul_of_one_le_right (div_nonneg (apply_nonneg _ _) (by norm_num))
      (one_le_mul_of_one_le_of_one_le hQ1 hkR)
  apply (div_le_iff₀ hQ).2
  dsimp only [D]
  linarith only [hh, h₁, h₂]

/-- The statement assumed as `h_strictConvex` in `int_measure_good_cuts_of_inputs`. -/
private abbrev StrictConvexInput
    (Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop) : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}

/-- The statement assumed as `h_int_cell_deficit` in `int_measure_good_cuts_of_inputs`. -/
private abbrev IntCellDeficitInput
    (Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop) : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∀ K H : ℝ, 1 ≤ K → 0 < H → ∃ c A b θ : ℝ, 0 < c ∧ 0 < A ∧ 0 < b ∧ 0 < θ ∧
          ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, n₀ ≤ n →
          ∀ q w : ℝ, ∀ hq : 0 < q, ∀ hw : 0 < w,
          scaleR μ n t ≤ q → q ≤ K * envelopeB μ (1 / 10) 1 n t → envelopeB μ (1 / 10) 1 n t ≤
            K * q →
          (n : ℝ) * secondDiff μ t (w / n) = q →
          ∀ a i : ℤ, ∀ v : ℝ, 1 ≤ v →
            let p := symmSecant μ t (w / n)
            P {ω | ∃ x y : Vertex 1,
              x.1 = a ∧ 0 ≤ (y.1 - a : ℤ) ∧ (y.1 - a : ℝ) ≤ H * n ∧
              intSpace t w hw a (x.2 0) ∈ Icc (i : ℝ) (i + 1) ∧
              intFreeCost μ t p q hq ω x y <
                c * |intSpace t w hw y.1 (y.2 0) - intSpace t w hw a (x.2 0)| - v} ≤
              ENNReal.ofReal (A * Real.exp (-(b * v ^ θ)))

/-- The statement assumed as `h_measure_abs_passageTime_round_sub_gt_le_envelopeB_of_atom_lt_half`
in `int_measure_good_cuts_of_inputs`. -/
private abbrev MeasureAbsPassageTimeRoundSubGtLeEnvelopeBOfAtomLtHalfInput
    (Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop) : Prop :=
    ∀ (F : Measure ℝ≥0)
        [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ)
        (_hρ' : ρ < 1 / 2),
        ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 2 → ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 1 ≤ x →
          P {ω | C * x ^ 2 * envelopeB μ ρ 1 n t <
              |(passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) - n * slopeCost μ t|} ≤
            ENNReal.ofReal (Real.exp (-x))

/-- The statement assumed as `h_isC1HolderOnCircle_of_atom_lt_half` in
`int_measure_good_cuts_of_inputs`. -/
private abbrev IsC1HolderOnCircleOfAtomLtHalfInput
    (Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop) : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
        (_hε' : ε < 1 / 2), IsC1HolderOnCircle μ (1 / 2 - ε)

/-- The conclusion of `int_measure_good_cuts_of_inputs`. -/
private abbrev IntMeasureGoodCutsOfInputsConclusion (P : Measure (Config 1))
    (μ : PtNorm 1) (n : ℕ → ℕ) (t : ℕ → ℝ) : Prop :=
    ∃ M : ℝ, 0 < M ∧ ∀ L : ℕ, 1 ≤ L →
      ∃ A : ℝ, 0 < A ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
        ∀ᶠ j in atTop,
          let N := L * n j
          let Q := envelopeB μ (1 / 10) 1 N (t j)
          let w := scWidth μ N (t j) Q
          ∃ hw : 0 < w, ENNReal.ofReal (1 / 2 : ℝ) ≤
            P (intGoodCuts μ (t j) (symmSecant μ (t j) (w / N)) Q w M A hw N k)

private theorem int_measure_good_cuts_of_inputs_core_part1 (μ : PtNorm (1 : ℕ)) (n : ℕ → ℕ)
    (t : ℕ → ℝ) (_ht : ∀ (j : ℕ), |t j| ≤ (1 : ℝ)) :
    let ρ : ℝ := (1 / 10 : ℝ)
    ∀ (_hρ : (0 : ℝ) < ρ) (U : ℝ) (_hU : (0 : ℝ) < U) (c : ℝ) (_hc : (0 : ℝ) < c) (n₀ : ℕ) (e : ℝ)
      (_hlow : ∀ {n t q w : ℝ}, (1 : ℝ) ≤ n → |t| ≤ (1 : ℝ) → (0 : ℝ) < w → envelopeB μ (1 / 10 :
          ℝ) (1 : ℝ) n t ≤ (1 : ℝ) * q → n * secondDiff μ t (w / n) = q → e * n ^ (1 / 10 : ℝ) ≤ q
          ∧ e * q ≤ w) (C : ℝ) (_hC : (0 : ℝ) < C) (k₁ : ℕ),
    let D : ℝ := U * (8 : ℝ) ^ (2 : ℕ) + ((↑μ : Seminorm ℝ (Pt (1 : ℕ))) : Pt (1 : ℕ) → ℝ) (pt2 (0
        : ℝ) (1 : ℝ)) / (2 : ℝ)
    ∀ (_hD : (0 : ℝ) < D),
    let B : ℝ := (D + C + c / (2 : ℝ) + (1 : ℝ)) / (c / (2 : ℝ))
    let M : ℝ := (2 : ℝ) * (B + C + c / (2 : ℝ) * (B + (1 : ℝ)) + (1 : ℝ))
    ∀ (v₀ : ℝ) (_hv₀ : (1 : ℝ) ≤ v₀),
    let R : ℝ := (D + (2 : ℝ) * v₀) / ((2 : ℝ) * c) + (2 : ℝ)
    ∀ (_hR : (0 : ℝ) < R) (L : ℕ) (_hL : (1 : ℕ) ≤ L),
    let l : ℝ := (↑L : ℝ) ^ ρ
    let A : ℝ := (4 : ℝ) * l ^ (2 : ℕ) * R
    ∀ (_hl : (0 : ℝ) < l) (k : ℕ) (_hk : max (1 : ℕ) k₁ ≤ k) (_hk₁ : (1 : ℕ) ≤ k)
      (_hkR : (1 : ℝ) ≤ (↑k : ℝ)),
    let r : ℝ := (↑k : ℝ) ^ ρ
    ∀ (_hr : (1 : ℝ) ≤ r),
    let win : ℝ := A * (↑k : ℝ) ^ (1 / 5 : ℝ)
    ∀ (j : ℕ) (_hj : (1 : ℕ) ≤ n j) (_hNj' : max (2 : ℕ) n₀ ≤ L * n j)
      (_hpow : max (1 : ℝ) ((1 : ℝ) / e) ≤ e * (↑(L * n j) : ℝ) ^ ρ)
      (_hplatL : envelopeB μ (1 / 10 : ℝ) (1 : ℝ) ((↑L : ℝ) * (↑(n j) : ℝ)) (t j) = (↑L : ℝ) ^ (1 /
          10 : ℝ) * envelopeB μ (1 / 10 : ℝ) (1 : ℝ) (↑(n j) : ℝ) (t j))
      (_hplatKL : envelopeB μ (1 / 10 : ℝ) (1 : ℝ) ((↑k : ℝ) * (↑L : ℝ) * (↑(n j) : ℝ)) (t j) =
          ((↑k : ℝ) * (↑L : ℝ)) ^ (1 / 10 : ℝ) * envelopeB μ (1 / 10 : ℝ) (1 : ℝ) (↑(n j) : ℝ) (t
          j))
      (_hnearj : envelopeB μ (1 / 10 : ℝ) (1 : ℝ) (↑(n j) : ℝ) (t j) ≤ (2 : ℝ) * scaleR μ (↑(n j) :
          ℝ) (t j)),
    let N : ℕ := L * n j
    let m : ℕ := k * N
    let s : ℝ := t j
    let Q : ℝ := envelopeB μ ρ (1 : ℝ) (↑N : ℝ) s
    let Q' : ℝ := envelopeB μ ρ (1 : ℝ) (↑m : ℝ) s
    let w : ℝ := scWidth μ (↑N : ℝ) s Q
    let W : ℝ := scWidth μ (↑m : ℝ) s Q'
    ∀ (_hN₂ : (2 : ℕ) ≤ N) (_hNm : N ≤ m) (_hN₁ : (1 : ℝ) ≤ (↑N : ℝ)) (_hm₁ : (1 : ℝ) ≤ (↑m : ℝ))
      (_hN₀ : (0 : ℝ) < (↑N : ℝ)) (_hm₀ : (0 : ℝ) < (↑m : ℝ)) (_hs : |t j| ≤ (1 : ℝ))
      (hQ : (0 : ℝ) < envelopeB μ (1 / 10 : ℝ) (1 : ℝ) (↑N : ℝ) s)
      (_hwEq : (↑N : ℝ) * secondDiff μ s (scWidth μ (↑N : ℝ) s (envelopeB μ (1 / 10 : ℝ) (1 : ℝ)
          (↑N : ℝ) s) / (↑N : ℝ)) = envelopeB μ (1 / 10 : ℝ) (1 : ℝ) (↑N : ℝ) s)
      (_hQ' : (0 : ℝ) < envelopeB μ (1 / 10 : ℝ) (1 : ℝ) (↑m : ℝ) s) (hw : (0 : ℝ) < w)
      (_hW' : (0 : ℝ) < W) (_hplat : Q = l * envelopeB μ ρ (1 : ℝ) (↑(n j) : ℝ) s)
      (_hplat' : Q' = r * Q) (_hLow : e * (↑N : ℝ) ^ (1 / 10 : ℝ) ≤ Q ∧ e * Q ≤ w)
      (_hQ1 : (1 : ℝ) ≤ Q) (_hQQ' : Q ≤ Q')
      (_hwratio : R * (scWidth μ (↑m : ℝ) s (envelopeB μ (1 / 10 : ℝ) (1 : ℝ) (↑m : ℝ) s) /
          scWidth μ (↑N : ℝ) s (envelopeB μ (1 / 10 : ℝ) (1 : ℝ) (↑N : ℝ) s)) ≤ (4 : ℝ) * l ^ (2 :
          ℕ) * R * (↑k : ℝ) ^ (1 / 5 : ℝ)),
    let b : ℝ := symmSecant μ s (w / (↑N : ℝ))
    let b' : ℝ := symmSecant μ s (W / (↑m : ℝ))
    let y : Vertex (1 : ℕ) := vtx (↑m : ℤ) (round ((↑m : ℝ) * s))
    let a : Fin k → ℤ := fun (j : Fin k) ↦ (↑(↑j : ℕ) : ℤ) * (↑N : ℤ)
    let f : Fin k → ℤ := fun (j : Fin k) ↦ a j + (↑N : ℤ)
    ∀
      (hgap : ∀ (j : Fin k), (fun (j : Fin k) ↦ (↑(↑j : ℕ) : ℤ) * (↑N : ℤ)) j + (2 : ℤ) ≤ (fun (j
          : Fin k) ↦ (fun (j : Fin k) ↦ (↑(↑j : ℕ) : ℤ) * (↑N : ℤ)) j + (↑N : ℤ)) j),
    let Z₀ : Fin k → Config (1 : ℕ) → ℤ → ℝ≥0∞ := fun (j : Fin k) (ω : Config (1 : ℕ)) (i : ℤ) ↦
        intStripDeficit μ s b Q w c hQ hw (a j) (f j) i (hgap j) ω
    let Z : Fin k → Config (1 : ℕ) → ℤ → ℝ := fun (j : Fin k) (ω : Config (1 : ℕ)) (i : ℤ) ↦ (Z₀ j
        ω i).toReal
    ∀ (γ : Config (1 : ℕ) → (latticeGraph (1 : ℕ)).Walk (0 : Vertex (1 : ℕ)) y)
      (ω : Config (1 : ℕ)) (_hfin : ∀ (j : Fin k) (i : ℤ), Z₀ j ω i < ∞)
      (_hγ : (γ ω).IsPath ∧ walkCost ω (γ ω) = passageTime ω (0 : Vertex (1 : ℕ)) y)
      (_hx : ω ∉ {ω : Config (1 : ℕ) | U * (8 : ℝ) ^ (2 : ℕ) * envelopeB μ ρ (1 : ℝ) (↑m : ℝ) s <
          |(↑(passageTime ω (0 : Vertex (1 : ℕ)) (vtx (↑m : ℤ) (round ((↑m : ℝ) * s)))) : ℝ) - (↑m
          : ℝ) * slopeCost μ s|} ∪ {ω : Config (1 : ℕ) | ∃ (γ : (latticeGraph (1 : ℕ)).Walk (0 :
          Vertex (1 : ℕ)) (vtx (↑m : ℤ) (round ((↑m : ℝ) * s)))), ((↑(walkCost ω γ) : ℝ) -
          scLinear μ s b' (vtx (↑m : ℤ) (round ((↑m : ℝ) * s)))) / Q' ≤ D ∧ ∃ z ∈ γ.support, (0 :
          ℤ) ≤ z.1 ∧ z.1 ≤ (↑m : ℤ) ∧ (D + (2 : ℝ) * v₀) / ((2 : ℝ) * c) + (2 : ℝ) < |scCoordY s W
          z|} ∪ {ω : Config (1 : ℕ) | ∃ (j_1 : Fin k) (u : ℤ) (v : ℤ),
          have a := (↑(↑j_1 : ℕ) : ℤ) * (↑(L * n j) : ℤ);
          |intSpace s w hw a u| ≤ win ∧ |intSpace s w hw (a + (↑(L * n j) : ℤ)) v| ≤ win ∧
          (↑(passageTime ω (vtx a u) (vtx (a + (↑(L * n j) : ℤ)) v)) : ℝ≥0∞) + ENNReal.ofReal Q <
          stripTime a (a + (↑(L * n j) : ℤ)) ω (vtx a u) (vtx (a + (↑(L * n j) : ℤ)) v)} ∪ {ω :
          Config (1 : ℕ) | ∃ (a : Fin (k + (1 : ℕ)) → ℤ), a (0 : Fin (k + (1 : ℕ))) = (0 : ℤ) ∧ C
          * (↑k : ℝ) + c / (2 : ℝ) * (↑(intVariation a) : ℝ) < ∑ j : Fin k, Z j ω (a
          j.castSucc)}),
    ω ∈ intGoodCuts μ (t j) (symmSecant μ (t j) (scWidth μ (↑(L * n j) : ℝ) (t j) (envelopeB μ (1
        / 10 : ℝ) (1 : ℝ) (↑(L * n j) : ℝ) (t j)) / (↑(L * n j) : ℝ))) (envelopeB μ (1 / 10 : ℝ)
        (1 : ℝ) (↑(L * n j) : ℝ) (t j)) (scWidth μ (↑(L * n j) : ℝ) (t j) (envelopeB μ (1 / 10 :
        ℝ) (1 : ℝ) (↑(L * n j) : ℝ) (t j))) M A hw (L * n j) k := by
  intro ρ hρ U hU c hc n₀ e hlow C hC k₁ D hD B M v₀ hv₀ R hR L hL l A hl k hk hk₁ hkR r hr win j
    hj hNj' hpow hplatL hplatKL hnearj N m s Q Q' w W hN₂ hNm hN₁ hm₁ hN₀ hm₀ hs hQ hwEq hQ' hw
      hW' hplat hplat' hLow hQ1 hQQ' hwratio b b' y a f hgap Z₀ Z γ ω hfin hγ hx
  simp only [Set.mem_union, not_or] at hx
  obtain ⟨⟨⟨hTbad, hXbad⟩, hCbad⟩, hSbad⟩ := hx
  have htgood : (passageTime ω 0 y : ℝ) - m * slopeCost μ s ≤ (U * 8 ^ 2) * Q' :=
    (le_abs_self _).trans (le_of_not_gt hTbad)
  have hD' := cut_centered_budget μ hW' hm₀ hQ' (hQ1.trans hQQ') hγ.2 htgood
  obtain ⟨pieces, hp0, hpz, hpc, hsupport⟩ :=
    intCut_exists_walks ω (show 0 < N by omega) (show 0 < k by omega)
      (round ((m : ℝ) * s)) (γ ω)
  have hmin := hpc.trans hγ.2
  have hloc (i : Fin (k + 1)) : |intSpace s w hw ((i.val : ℤ) * N) (pieces.height i)| ≤ win := by
    let x := vtx ((i.val : ℤ) * N) (pieces.height i)
    have hx₀ : 0 ≤ x.1 := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have hxm : x.1 ≤ (m : ℤ) := by
      simpa only [x, vtx, m, Nat.cast_mul] using
        mul_le_mul_of_nonneg_right (show (i.val : ℤ) ≤ k by exact_mod_cast Nat.le_of_lt_succ i.isLt)
          (Int.natCast_nonneg N)
    have hh : |scCoordY s W x| ≤ R := le_of_not_gt fun hbad =>
      hXbad ⟨γ ω, hD', x, hsupport i, hx₀, hxm, hbad⟩
    change |scCoordY s w x| ≤ win
    have heq : scCoordY s w x = scCoordY s W x * (W / w) := by
      unfold scCoordY
      field_simp
    rw [heq, abs_mul, abs_of_nonneg (div_nonneg hW'.le hw.le)]
    exact (mul_le_mul_of_nonneg_right hh (div_nonneg hW'.le hw.le)).trans hwratio
  refine ⟨pieces, hp0, hpz, hmin, hloc, ?_⟩
  have hbc : (∑ j : Fin k, ((walkCost ω (pieces.piece j) : ℝ) -
        scLinear μ s b (vtx (f j) (pieces.height j.succ) -
          vtx (a j) (pieces.height j.castSucc))) / Q) ≤ D * k := by
    rw [intCut_sum_reduced μ s b Q pieces ω hp0 hpz hmin]
    exact cut_centered_total μ hN₀ hw hQ hQ1 hkR hU.le hplat' htgood
  let I (i : Fin (k + 1)) := ⌊intSpace s w hw ((i.val : ℤ) * N) (pieces.height i)⌋
  have hI0 : I 0 = 0 := by simp [I, hp0, intSpace, scCoordY, vtx]
  have hSparse : (∑ j : Fin k, Z j ω (I j.castSucc)) ≤ C * k + (c / 2) * intVariation I :=
    le_of_not_gt fun hbad => hSbad ⟨I, hI0, hbad⟩
  refine intCut_count_of_deficits μ s b Q w hw hQ pieces ω c C D hc hC hD
    (fun j i => Z j ω i) (fun _ _ => ENNReal.toReal_nonneg) hbc hSparse fun j => ?_
  have hF : ((j.succ.val : ℤ) * N) = f j := by
    simp only [f, a, Fin.val_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  have hloc' : |intSpace s w hw (f j) (pieces.height j.succ)| ≤ win := hF ▸ hloc j.succ
  have hcomp' : stripTime (a j) (f j) ω
      (vtx (a j) (pieces.height j.castSucc)) (vtx (f j) (pieces.height j.succ)) ≤
      (passageTime ω (vtx (a j) (pieces.height j.castSucc)) (vtx (f j) (pieces.height j.succ)) :
        ℝ≥0∞)
        + ENNReal.ofReal Q :=
    le_of_not_gt fun hbad =>
      hCbad ⟨j, pieces.height j.castSucc, pieces.height j.succ, hloc j.castSucc, hloc', hbad⟩
  exact intCut_cost_lower μ s b Q w c hQ hw (a j) (f j)
    (pieces.height j.castSucc) (pieces.height j.succ) (I j.castSucc) (hgap j) ω
    (pieces.piece j) (intCut_mem_floor_cell _) (hfin j (I j.castSucc)) hcomp'

/-- The proof of `int_measure_good_cuts_of_inputs`, stated with names for its long hypotheses and
its conclusion. -/
private theorem int_measure_good_cuts_of_inputs_core
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_strictConvex : StrictConvexInput Adm)
    (h_assumptionW : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F), AssumptionW 1 F) (h_int_cell_deficit : IntCellDeficitInput Adm)
    (h_measure_abs_passageTime_round_sub_gt_le_envelopeB_of_atom_lt_half :
      MeasureAbsPassageTimeRoundSubGtLeEnvelopeBOfAtomLtHalfInput Adm)
    (h_isC1HolderOnCircle_of_atom_lt_half : IsC1HolderOnCircleOfAtomLtHalfInput Adm)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F) (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1)
    (hμ : IsTimeConstant P μ) (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop)
    (ht : ∀ j, |t j| ≤ 1)
    (hplateau : ∀ k : ℝ, 1 ≤ k → ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (k * n j) (t j) = k ^ (1 / 10 : ℝ) * envelopeB μ (1 / 10) 1 (n j) (t
        j)) (hnear : ∀ᶠ j in atTop, envelopeB μ (1 / 10) 1 (n j) (t j) ≤ 2 * scaleR μ (n j) (t j)) :
    IntMeasureGoodCutsOfInputsConclusion P μ n t := by
  unfold IntMeasureGoodCutsOfInputsConclusion
  let ρ : ℝ := 1 / 10
  have hρ : 0 < ρ := by norm_num [ρ]
  have hρ' : ρ < 1 / 2 := by norm_num [ρ]
  have hS := h_strictConvex F hexp hatom P hP μ hμ
  have hW := h_assumptionW F hexp hatom
  have hreg : IsC1HolderOnCircle μ (1 / 4) := by
    convert h_isC1HolderOnCircle_of_atom_lt_half F hexp hatom P hP μ hμ
      (1 / 4) (by norm_num) (by norm_num) using 1
    norm_num
  obtain ⟨U, hU, htime⟩ :=
    h_measure_abs_passageTime_round_sub_gt_le_envelopeB_of_atom_lt_half F hexp hatom P hP μ hμ ρ hρ
      hρ'
  obtain ⟨J, hJ, hcomp⟩ := measure_stripTime_gt_passageTime_add_le_of_isC1HolderOnCircle
    F hW P hP μ hμ hS (by norm_num) (by norm_num) hreg 2 (by norm_num)
  obtain ⟨Jp, hJp, hpair⟩ := hcomp 3
  obtain ⟨c, C₀, β, θ, hc, hC₀, hβ, hθ, n₀, hn₀, hcell⟩ :=
    h_int_cell_deficit F hexp hatom P hP μ hμ 1 1 le_rfl one_pos
  obtain ⟨e, he, hlow⟩ := intCell_scale_lower μ 1 le_rfl
  obtain ⟨C, hC, hsparse⟩ := int_sparse_layers P hC₀ hβ hθ (show 0 < c / 2 by positivity)
  obtain ⟨k₁, hsparse⟩ := hsparse (1 / 8) (by norm_num)
  let D := U * (8 : ℝ) ^ 2 + μ.val (pt2 0 1) / 2
  have hD : 0 < D := by
    dsimp only [D]
    exact add_pos_of_pos_of_nonneg (by positivity) (div_nonneg (apply_nonneg _ _) (by norm_num))
  let B := (D + C + c / 2 + 1) / (c / 2)
  let M := 2 * (B + C + (c / 2) * (B + 1) + 1)
  have hM : 0 < M := by dsimp [M, B]; positivity
  obtain ⟨v₀, hv₀, hδ⟩ := cut_exception_threshold hC₀ hβ hθ
  let δ := ENNReal.ofReal (C₀ * Real.exp (-(β * v₀ ^ θ)))
  have hex8 := cut_fixed_exp_bound
  let R := (D + 2 * v₀) / (2 * c) + 2
  have hR : 0 < R := by dsimp only [R]; positivity
  refine ⟨M, hM, fun L hL => ?_⟩
  let l := (L : ℝ) ^ ρ
  let A := 4 * l ^ 2 * R
  have hl : 0 < l := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < L by omega)) ρ
  have hA : 0 < A := by dsimp only [A]; positivity
  refine ⟨A, hA, max 1 k₁, le_max_left _ _, fun k hk => ?_⟩
  have hk₁ : 1 ≤ k := (le_max_left _ _).trans hk
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk₁
  let r := (k : ℝ) ^ ρ
  have hr : 1 ≤ r := Real.one_le_rpow hkR hρ.le
  let win := A * (k : ℝ) ^ (1 / 5 : ℝ)
  have hwin : 0 < win := by dsimp only [win]; positivity
  let ε := 1 / (2 * win)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨T, _, hupper⟩ := intCell_scale_upper μ hS 1 ε le_rfl hε
  obtain ⟨hNj, hNr⟩ := cut_length_tendsto hn hL
  have hpg : Tendsto (fun j => e * (↑(L * n j) : ℝ) ^ ρ) atTop atTop := by
    exact ((tendsto_rpow_atTop hρ).comp hNr).const_mul_atTop he
  have hcmp := hNj.eventually (intCut_measure_comparison P k J Jp e win hJ hJp he
    (by simpa only [show (-3 : ℝ) = -(3 : ℝ) by norm_num] using hpair))
  filter_upwards [hn.eventually_ge_atTop 1, hNj.eventually_ge_atTop (max 2 n₀),
    hNr.eventually_ge_atTop T, hpg.eventually_ge_atTop (max 1 (1 / e)),
    hplateau L (by exact_mod_cast hL), hplateau ((k : ℝ) * L) (one_le_mul_of_one_le_of_one_le hkR
      (by exact_mod_cast hL)),
    hnear, hcmp] with j hj hNj' hT hpow hplatL hplatKL hnearj hcompare
  let N := L * n j
  let m := k * N
  let s := t j
  let Q := envelopeB μ ρ 1 N s
  let Q' := envelopeB μ ρ 1 m s
  let w := scWidth μ N s Q
  let W := scWidth μ m s Q'
  have hN₂ : 2 ≤ N := (le_max_left _ _).trans hNj'
  have hNn₀ : n₀ ≤ N := (le_max_right _ _).trans hNj'
  have hNm : N ≤ m := by simpa only [m, one_mul] using Nat.mul_le_mul_right N hk₁
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hN₀ := zero_lt_one.trans_le hN₁
  have hm₀ := zero_lt_one.trans_le hm₁
  have hs := ht j
  obtain ⟨hRQ, hQ, hw, hwEq⟩ := intCut_scale_spec μ hN₁ (t := s)
  obtain ⟨hRQ', hQ', hW', hWEq⟩ := intCut_scale_spec μ hm₁ (t := s)
  change 0 < w at hw
  change 0 < W at hW'
  have hplat : Q = l * envelopeB μ ρ 1 (n j) s := by
    simpa only [Q, N, l, s, Nat.cast_mul] using hplatL
  have hplat' : Q' = r * Q := by
    calc
      Q' = ((k : ℝ) * L) ^ ρ * envelopeB μ ρ 1 (n j) s := by
        simpa only [Q', m, N, Nat.cast_mul, ← mul_assoc, s, ρ] using hplatKL
      _ = r * Q := by
        rw [Real.mul_rpow (Nat.cast_nonneg k) (Nat.cast_nonneg L), hplat]
        change r * l * _ = r * (l * _)
        rw [mul_assoc]
  have hLow := hlow hN₁ hs hw (show envelopeB μ ρ 1 N s ≤ 1 * Q by rw [one_mul]) hwEq
  have hLow' := hlow hm₁ hs hW' (show envelopeB μ ρ 1 m s ≤ 1 * Q' by rw [one_mul]) hWEq
  have hQ1 : 1 ≤ Q := (le_max_left _ _).trans (hpow.trans hLow.1)
  have hQQ' : Q ≤ Q' := by rw [hplat']; exact le_mul_of_one_le_left hQ.le hr
  have hW1 : 1 ≤ W := by
    have hh := (le_max_right (1 : ℝ) (1 / e)).trans (hpow.trans hLow.1)
    exact (by simpa only [mul_comm] using (div_le_iff₀ he).mp hh : 1 ≤ e * Q).trans
      ((mul_le_mul_of_nonneg_left hQQ' he.le).trans hLow'.2)
  have hwsmall := (hupper hT hs hQ hw hRQ (show Q ≤ 1 * envelopeB μ ρ 1 N s by rw [one_mul]) hwEq).1
  have hWin : win * w ≤ N / 2 := calc
    _ ≤ win * (ε * N) := mul_le_mul_of_nonneg_left
      (hwsmall.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hN₀.le)) hwin.le
    _ = _ := by dsimp only [ε]; field_simp
  have hwratio := cut_width_budget μ (k := k) (R := R) (L := l) (r := r)
    (by exact_mod_cast hj) (by exact_mod_cast (show n j ≤ N from
      by simpa only [N, one_mul] using Nat.mul_le_mul_right (n j) hL))
    hm₁ hl.le hr hR hplat hplat' hnearj rfl hw
  let b := symmSecant μ s (w / N)
  let b' := symmSecant μ s (W / m)
  let y := vtx m (round ((m : ℝ) * s))
  let a (j : Fin k) : ℤ := (j.val : ℤ) * N
  let f (j : Fin k) : ℤ := a j + N
  obtain ⟨hgap, hdisj⟩ := cut_disjoint_blocks k N hN₂
  let Z₀ (j : Fin k) (ω : Config 1) (i : ℤ) :=
    intStripDeficit μ s b Q w c hQ hw (a j) (f j) i (hgap j) ω
  let Z (j : Fin k) (ω : Config 1) (i : ℤ) := (Z₀ j ω i).toReal
  have hZtail (j : Fin k) (i : ℤ) (v : ℝ) (hv : 1 ≤ v) :
      P {ω | ENNReal.ofReal v < Z₀ j ω i} ≤ ENNReal.ofReal (C₀ * Real.exp (-(β * v ^ θ))) := by
    apply intCell_measure_stripDeficit_le P μ s b Q w c N hQ hw (a j) (f j) i (hgap j)
      (by simp [f]) v hv
    simpa only [b, one_mul] using hcell s hs N hNn₀ Q w hQ hw hRQ
      (by rw [one_mul]) (by rw [one_mul]) hwEq (a j) i v hv
  have hfinite : ∀ᵐ ω ∂P, ∀ j i, Z₀ j ω i < ⊤ := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun i => ?_
    exact int_stripDeficit_ae_lt_top_of_tail μ s b Q w c hQ hw
      (a j) (f j) i (hgap j) P C₀ β θ hβ hθ (hZtail j i)
  have hSb := hsparse k ((le_max_right _ _).trans hk) Z
    (fun j => measurable_pi_iff.mpr fun i => (measurable_intStripDeficit μ s b Q w c hQ hw _ _ _
      _).ennreal_toReal)
    (intCut_iIndepFun_toReal_deficit F P hP μ s b Q w c hQ hw a f hgap hdisj)
    (fun _ _ _ => ENNReal.toReal_nonneg)
    (fun j i v hv => (intCut_real_deficit_tail P μ s b Q w c hQ hw _ _ _ _
      (zero_le_one.trans hv)).trans (hZtail j i v hv))
  have hXb := intCut_measure_excursion F P hP μ s b' Q' W c v₀ D hQ' hc hW1 m δ
    (by
      intro a i
      have h := hcell s hs m (hNn₀.trans hNm) Q' W hQ' hW' hRQ'
        (by rw [one_mul]) (by rw [one_mul]) hWEq a i v₀ hv₀
      refine (measure_mono ?_).trans (by simpa only [one_mul] using h)
      rintro ω ⟨x, y, hx, hxy, hxm, hc, hcost⟩
      have he (z : Vertex 1) : intSpace s W hW' z.1 (z.2 0) = scCoordY s W z := by
        rw [intSpace, scCell_vtx_self]
      refine ⟨x, y, hx, hxy, hxm, ?_, ?_⟩
      · rwa [← hx, he]
      · rwa [he, ← hx, he])
  have hTb := (htime s (hs.trans (by norm_num)) m (by omega) 8 (by norm_num)).trans
    (ENNReal.ofReal_le_ofReal hex8)
  have hCb := hcompare s w Q hw hs hLow.1 hWin
  obtain ⟨γ, _, hγ⟩ := exists_reg_measurable_geodesic_of_atom_lt_half F hexp ((h_assumptionW F hexp
    hatom).2) P hP 0 y
  refine ⟨hw, intCut_measure_half_of_cover P hTb (hXb.trans hδ) hCb hSb ?_⟩
  filter_upwards [hfinite, hγ] with ω hfin hγ
  rw [Set.mem_union, or_iff_not_imp_right]
  intro hx
  exact int_measure_good_cuts_of_inputs_core_part1 μ n t ht hρ U hU c hc n₀ e hlow C hC k₁ hD v₀
    hv₀ hR L hL hl k hk hk₁ hkR hr j hj hNj' hpow hplatL hplatKL hnearj hN₂ hNm hN₁ hm₁ hN₀ hm₀ hs
    hQ hwEq hQ' hw hW' hplat hplat' hLow hQ1 hQQ' hwratio hgap γ ω hfin hγ hx

/-- At least half the pieces are eligible on an event of probability at least one half. -/
theorem int_measure_good_cuts_of_inputs
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_strictConvex : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (h_assumptionW : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F), AssumptionW 1 F)
    (h_int_cell_deficit :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∀ K H : ℝ, 1 ≤ K → 0 < H → ∃ c A b θ : ℝ, 0 < c ∧ 0 < A ∧ 0 < b ∧ 0 < θ ∧
          ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, n₀ ≤ n →
          ∀ q w : ℝ, ∀ hq : 0 < q, ∀ hw : 0 < w,
          scaleR μ n t ≤ q → q ≤ K * envelopeB μ (1 / 10) 1 n t → envelopeB μ (1 / 10) 1 n t ≤
            K * q →
          (n : ℝ) * secondDiff μ t (w / n) = q →
          ∀ a i : ℤ, ∀ v : ℝ, 1 ≤ v →
            let p := symmSecant μ t (w / n)
            P {ω | ∃ x y : Vertex 1,
              x.1 = a ∧ 0 ≤ (y.1 - a : ℤ) ∧ (y.1 - a : ℝ) ≤ H * n ∧
              intSpace t w hw a (x.2 0) ∈ Icc (i : ℝ) (i + 1) ∧
              intFreeCost μ t p q hq ω x y <
                c * |intSpace t w hw y.1 (y.2 0) - intSpace t w hw a (x.2 0)| - v} ≤
              ENNReal.ofReal (A * Real.exp (-(b * v ^ θ))))
    (h_measure_abs_passageTime_round_sub_gt_le_envelopeB_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0)
        [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ)
        (_hρ' : ρ < 1 / 2),
        ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 2 → ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 1 ≤ x →
          P {ω | C * x ^ 2 * envelopeB μ ρ 1 n t <
              |(passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) - n * slopeCost μ t|} ≤
            ENNReal.ofReal (Real.exp (-x)))
    (h_isC1HolderOnCircle_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
        (_hε' : ε < 1 / 2), IsC1HolderOnCircle μ (1 / 2 - ε))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
    (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1)
    (hplateau : ∀ k : ℝ, 1 ≤ k → ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (k * n j) (t j) = k ^ (1 / 10 : ℝ) * envelopeB μ (1 / 10) 1 (n j) (t
        j))
    (hnear : ∀ᶠ j in atTop, envelopeB μ (1 / 10) 1 (n j) (t j) ≤ 2 * scaleR μ (n j) (t j)) :
    ∃ M : ℝ, 0 < M ∧ ∀ L : ℕ, 1 ≤ L →
      ∃ A : ℝ, 0 < A ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
        ∀ᶠ j in atTop,
          let N := L * n j
          let Q := envelopeB μ (1 / 10) 1 N (t j)
          let w := scWidth μ N (t j) Q
          ∃ hw : 0 < w, ENNReal.ofReal (1 / 2 : ℝ) ≤
            P (intGoodCuts μ (t j) (symmSecant μ (t j) (w / N)) Q w M A hw N k) :=
  int_measure_good_cuts_of_inputs_core h_strictConvex h_assumptionW h_int_cell_deficit
    h_measure_abs_passageTime_round_sub_gt_le_envelopeB_of_atom_lt_half
    h_isC1HolderOnCircle_of_atom_lt_half F hexp hatom P hP μ hμ n t hn ht hplateau hnear

end FPPLattice
