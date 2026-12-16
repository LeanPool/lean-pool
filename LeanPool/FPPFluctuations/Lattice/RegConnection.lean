/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegFlat.Defs
public import LeanPool.FPPFluctuations.Lattice.Convex.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Lattice.Convex.Secant
import LeanPool.FPPFluctuations.Lattice.RegFlat.Support
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.Symmetry
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tangent-centered connections from a lattice anchor

In regularity.tex, lines 277–281, the free connection estimate is centered
at the tangent. The intrinsic connection estimate uses the symmetric secant.
At the natural width the change in centering costs at most `θ * a * scaleR μ m t`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

open CurvatureVariance.Infra.FPP

private theorem regConnection_slopeCost_differentiableAt (μ : PtNorm 1) {α : ℝ}
    (hC1 : IsC1HolderOnCircle μ α) (t : ℝ) : DifferentiableAt ℝ (slopeCost μ) t := by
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

private theorem regConnection_linear_gap (μ : PtNorm 1) {m t θ a : ℝ}
    (hm : 0 < m)
    (hd : DifferentiableAt ℝ (slopeCost μ) t) {x y : Vertex 1}
    (hxy : |regTransverse t x y| ≤ θ * a * (scaleR μ m t) ^ 2) :
    |regLinear μ t (symmSecant μ t ((scaleR μ m t) ^ 2 / m)) x y -
      regLinear μ t (deriv (slopeCost μ) t) x y| ≤ θ * a * scaleR μ m t := by
  let q := scaleR μ m t
  obtain ⟨hq, hscale⟩ := Provider.scaleR_spec μ hm t
  change 0 < q at hq
  change m * secondDiff μ t (q ^ 2 / m) = q at hscale
  have hw : 0 < q ^ 2 := pow_pos hq _
  have hu : 0 < q ^ 2 / m := div_pos hw hm
  have hratio : secondDiff μ t (q ^ 2 / m) / (q ^ 2 / m) = q / q ^ 2 := by
    calc
      _ = (m * secondDiff μ t (q ^ 2 / m)) / q ^ 2 := by field_simp
      _ = _ := by rw [hscale]
  have hs := abs_symmSecant_sub_le μ hu (reg_deriv_supporting_slope μ hd)
  rw [hratio] at hs
  have hgap :
      regLinear μ t (symmSecant μ t (q ^ 2 / m)) x y -
        regLinear μ t (deriv (slopeCost μ) t) x y =
      (symmSecant μ t (q ^ 2 / m) - deriv (slopeCost μ) t) * regTransverse t x y := by
    simp only [regLinear, scLinear, regTransverse, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
      Int.cast_sub]
    ring
  change |regLinear μ t (symmSecant μ t (q ^ 2 / m)) x y -
    regLinear μ t (deriv (slopeCost μ) t) x y| ≤ θ * a * q
  rw [hgap, abs_mul]
  calc
    _ ≤ (q / q ^ 2) * (θ * a * q ^ 2) :=
      mul_le_mul hs hxy (abs_nonneg _) (div_nonneg hq.le hw.le)
    _ = θ * a * q := by
      rw [mul_comm (q / q ^ 2), mul_assoc, mul_comm (q ^ 2), div_mul_cancel₀ _ hw.ne']

private theorem regConnection_centering_le {θ a v q : ℝ} (hθ : θ ≤ 1) (ha : 0 < a)
    (ha₁ : a ≤ 1) (hv : 1 ≤ v) (hq : 0 ≤ q) :
    θ * a * q ≤ a ^ (1 / 10 : ℝ) * v ^ 2 * q := by
  have haPow : a ≤ a ^ (1 / 10 : ℝ) := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge ha ha₁ (show (1 / 10 : ℝ) ≤ 1 by norm_num))
  have hvPow : 1 ≤ v ^ 2 := by nlinarith only [hv, sq_nonneg (v - 1)]
  apply mul_le_mul_of_nonneg_right _ hq
  calc
    θ * a ≤ a := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hθ ha.le
    _ ≤ a ^ (1 / 10 : ℝ) := haPow
    _ ≤ a ^ (1 / 10 : ℝ) * v ^ 2 :=
      le_mul_of_one_le_right (Real.rpow_nonneg ha.le _) hvPow

/-- The natural-scale free-connection tail with the supporting form in place of the secant. -/
theorem reg_tangent_connection_of_atom_lt_half_of_inputs
    (h_int_free_connect_at_scaleR :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2)
        (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ ≤ 1 / 32 ∧
          ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ 1 →
            ∀ n : ℕ, n₀ ≤ n → ∀ x : Vertex 1, ∀ v : ℝ, 1 ≤ v →
              let q := scaleR μ n t
              let w := q ^ 2
              let b := symmSecant μ t (w / n)
              P {ω | ∃ d : Vertex 1, |(d.1 : ℝ) - a * n| ≤ θ * a * n ∧
                |(d.2 0 : ℝ) - t * d.1| ≤ θ * a * w ∧
                (C * a ^ (1 / 10 : ℝ) * v ^ 2 * q <
                  (passageTime ω x (x + d) : ℝ) - scLinear μ t b d ∨
                  C * a ^ (1 / 10 : ℝ) * v ^ 2 * q <
                    (passageTime ω (x - d) x : ℝ) - scLinear μ t b d)} ≤
                ENNReal.ofReal (C * Real.exp (-v)))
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
    ∃ θ C : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ 0 < C ∧
      ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ N : ℕ, 2 ≤ N ∧
        ∀ (m : ℕ), N ≤ m → ∀ t : ℝ, |t| ≤ 1 → ∀ x : Vertex 1, ∀ v : ℝ, 1 ≤ v →
          let q := scaleR μ m t
          P {ω | ∃ y : Vertex 1,
            |((y.1 : ℝ) - (x.1 : ℝ)) - a * (m : ℝ)| ≤ θ * a * m ∧
            |regTransverse t x y| ≤ θ * a * q ^ 2 ∧
            C * a ^ (1 / 10 : ℝ) * v ^ 2 * q <
              (passageTime ω x y : ℝ) - regLinear μ t (deriv (slopeCost μ) t) x y} ≤
          ENNReal.ofReal (C * Real.exp (-v)) := by
  obtain ⟨C, θ, hC, hθ, hθmax, hconnect⟩ := h_int_free_connect_at_scaleR F hexp hatom P hP μ hμ
  have hC1 := (h_int_scaleR_growth_and_isC1HolderOnCircle F hexp hatom P hP μ hμ).1
  refine ⟨θ, C + 1, hθ, hθmax.trans (by norm_num), add_pos hC one_pos, fun a ha ha₁ => ?_⟩
  obtain ⟨n₀, _, hn₀⟩ := hconnect a ha ha₁
  refine ⟨max 2 n₀, le_max_left _ _, fun m hm t ht x v hv => ?_⟩
  have hmpos : 0 < (m : ℝ) := by
    exact_mod_cast (show 0 < m from lt_of_lt_of_le (by decide : 0 < 2)
      ((le_max_left 2 n₀).trans hm))
  let q := scaleR μ m t
  let b := symmSecant μ t (q ^ 2 / m)
  have hq : 0 < q := (Provider.scaleR_spec μ hmpos t).1
  have hcenter := regConnection_centering_le (hθmax.trans (by norm_num)) ha ha₁ hv hq.le
  have hd := regConnection_slopeCost_differentiableAt μ hC1 t
  dsimp only
  refine (measure_mono ?_).trans
    ((hn₀ t ht m ((le_max_right 2 n₀).trans hm) x v hv).trans ?_)
  · intro ω hω
    obtain ⟨y, hlong, htrans, htime⟩ := hω
    let d := y - x
    have hxd : x + d = y := by
      dsimp only [d]
      rw [add_comm, sub_add_cancel]
    have hgap := regConnection_linear_gap μ hmpos hd htrans
    have hdiff : regLinear μ t b x y - regLinear μ t (deriv (slopeCost μ) t) x y ≤
        a ^ (1 / 10 : ℝ) * v ^ 2 * q := (le_abs_self _).trans (hgap.trans hcenter)
    have htime' : C * a ^ (1 / 10 : ℝ) * v ^ 2 * q <
        (passageTime ω x y : ℝ) - regLinear μ t b x y := by
      have hsum : (C + 1) * a ^ (1 / 10 : ℝ) * v ^ 2 * q =
          C * a ^ (1 / 10 : ℝ) * v ^ 2 * q + a ^ (1 / 10 : ℝ) * v ^ 2 * q := by ring
      change (C + 1) * a ^ (1 / 10 : ℝ) * v ^ 2 * q < _ at htime
      rw [hsum] at htime
      linarith only [htime, hdiff]
    refine ⟨d, ?_, ?_, Or.inl ?_⟩
    · simpa only [d, Prod.fst_sub, Int.cast_sub] using hlong
    · simpa only [d, regTransverse, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
        using htrans
    · rw [hxd]
      exact htime'
  · apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le

end FPPLattice
