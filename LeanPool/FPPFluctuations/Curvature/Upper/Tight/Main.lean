/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Upper.Frame.Defs
public import LeanPool.FPPFluctuations.Curvature.Upper.Record.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
import LeanPool.FPPFluctuations.Curvature.Upper.Frame.Estimates
import LeanPool.FPPFluctuations.Curvature.Upper.Tight.Regime
import LeanPool.FPPFluctuations.Curvature.Upper.Tight.Origin
import LeanPool.FPPFluctuations.Curvature.Upper.Tight.Lower
import LeanPool.FPPFluctuations.Curvature.Upper.Tight.PenaltyBounds
import LeanPool.FPPFluctuations.Curvature.Upper.Tight.Penalty
import LeanPool.FPPFluctuations.Curvature.Upper.Tight.Representative
import LeanPool.FPPFluctuations.Lattice.ScTight.TestWalk
import LeanPool.FPPFluctuations.Lattice.ScLim

/-! Compact containment of continuous penalized crossing fields and bounds on every
minimizer in a compact center window (pl:1087–1096). -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology

private theorem upper_penalized_tight_part1 (μ : PtNorm 1) (ρ : ℝ) (n : ℕ → ℕ) (A x : ℕ → ℝ)
    (y : ℕ → ℤ) (σ : ℤ) (d : ℝ) (N : ℕ → ℕ) (lam : ℝ) (hlam : 0 < lam) (hlam₁ : lam ≤ 1) :
    let t : ℕ → ℝ := fun (j : ℕ) ↦ (↑(y j) : ℝ) / (↑(n j) : ℝ)
    let Q : ℕ → ℝ := fun (j : ℕ) ↦ envelopeB μ ρ (A j * x j) (↑(n j) : ℝ) (t j)
    let w : ℕ → ℝ := fun (j : ℕ) ↦ upperWidth μ ρ (A j * x j) (n j) (t j)
    let p : ℕ → ℝ := fun (j : ℕ) ↦ upperSecant μ ρ (A j * x j) (n j) (t j)
    let Λ : ℕ → ℝ := fun (j : ℕ) ↦ 1 + (↑σ : ℝ) * t j
    let W : ℕ → ℝ := fun (j : ℕ) ↦ w j / Λ j
    let v : ℕ → ℝ := fun (j : ℕ) ↦ t j * (↑(N j) : ℝ) / Λ j
    ∀ (δ : ℝ),
    let φ : ℕ → Fin 2 → ℝ → ℝ := fun (j : ℕ) ↦ upperPenalty μ (ScPenaltyChoice.asymm δ) lam (p j)
        (w j / Q j)
    ∀ (_hδ : 0 < δ) (_hδd : 4 * δ < d) (_hdpos : 0 < d),
    let V : ℝ := ((↑μ : Seminorm ℝ (Pt 1)) : Pt 1 → ℝ) (pt2 0 1)
    let C : ℝ := 4 * V / d + 1
    ∀ (hC : 0 ≤ C) (j : ℕ) (_hround : |((↑⌊v j⌋ : ℝ) - v j) / W j| ≤ 1)
      (_hΛ : 1 ≤ 1 + (↑σ : ℝ) * ((↑(y j) : ℝ) / (↑(n j) : ℝ)))
      (_hQ : 0 < envelopeB μ ρ (A j * x j) (↑(n j) : ℝ) ((↑(y j) : ℝ) / (↑(n j) : ℝ)))
      (_hW : 0 < upperWidth μ ρ (A j * x j) (n j) ((↑(y j) : ℝ) / (↑(n j) : ℝ)) / (1 + (↑σ : ℝ) *
          ((↑(y j) : ℝ) / (↑(n j) : ℝ)))) (_hw : 0 < w j)
      (_hmδ : 0 ≤ ((↑μ : Seminorm ℝ (Pt 1)) : Pt 1 → ℝ) (pt2 0 1) - δ)
      (_hCp : w j / envelopeB μ ρ (A j * x j) (↑(n j) : ℝ) ((↑(y j) : ℝ) / (↑(n j) : ℝ)) * (((↑μ :
          Seminorm ℝ (Pt 1)) : Pt 1 → ℝ) (pt2 0 1) + |upperSecant μ ρ (A j * x j) (n j) ((↑(y j) :
          ℝ) / (↑(n j) : ℝ))|) ≤ 4 * ((↑μ : Seminorm ℝ (Pt 1)) : Pt 1 → ℝ) (pt2 0 1) / d + 1)
      (_hCz : w j / envelopeB μ ρ (A j * x j) (↑(n j) : ℝ) ((↑(y j) : ℝ) / (↑(n j) : ℝ)) * (2 *
          (((↑μ : Seminorm ℝ (Pt 1)) : Pt 1 → ℝ) (pt2 0 1) - δ)) ≤ 4 * ((↑μ : Seminorm ℝ (Pt 1)) :
          Pt 1 → ℝ) (pt2 0 1) / d + 1),
    (∀ (l : Fin 2) (s u : ℝ), |φ j l s - φ j l u| ≤ (↑(Nonneg.mk C hC) : ℝ) * |s - u|) ∧ φ j 0 0 +
        φ j 1 (((↑⌊v j⌋ : ℝ) - v j) / W j) ≤ 3 * (↑(Nonneg.mk C hC) : ℝ) := by
  intro t Q w p Λ W v δ φ hδ hδd hdpos V C hC j hround hΛ hQ hW hw hmδ hCp hCz
  constructor
  · intro l s u
    exact upper_tight_asymm_lip hmδ hδ.le hlam (div_pos hw hQ).le hCp
      (e := if l = 0 then 1 else -1) (by split <;> simp) s u
  · change scPenAsym V δ lam (p j) (w j / Q j) 1 0 +
      scPenAsym V δ lam (p j) (w j / Q j) (-1) (((⌊v j⌋ : ℝ) - v j) / W j) ≤ 3 * C
    have hh := upper_tight_asymm_test (s := ((⌊v j⌋ : ℝ) - v j) / W j)
      hmδ hδ.le hlam.le (div_pos hw hQ).le hCp hCz
    change scPenAsym V δ lam (p j) (w j / Q j) 1 0 +
      scPenAsym V δ lam (p j) (w j / Q j) (-1) (((⌊v j⌋ : ℝ) - v j) / W j) ≤
      C * lam + C * |((⌊v j⌋ : ℝ) - v j) / W j| at hh
    have hround' := mul_le_mul_of_nonneg_left hround hC
    linarith only [hh, hC, mul_le_mul_of_nonneg_left hlam₁ hC, hround']

private theorem upper_penalized_tight_part2 (P : Measure (Config 1)) (μ : PtNorm 1) (ρ : ℝ)
    (n : ℕ → ℕ) (A x : ℕ → ℝ) (y : ℕ → ℤ) (σ : ℤ) (N : ℕ → ℕ) (mode : ScPenaltyChoice) (lam : ℝ) :
    let t : ℕ → ℝ := fun (j : ℕ) ↦ (↑(y j) : ℝ) / (↑(n j) : ℝ)
    let Q : ℕ → ℝ := fun (j : ℕ) ↦ envelopeB μ ρ (A j * x j) (↑(n j) : ℝ) (t j)
    let w : ℕ → ℝ := fun (j : ℕ) ↦ upperWidth μ ρ (A j * x j) (n j) (t j)
    let p : ℕ → ℝ := fun (j : ℕ) ↦ upperSecant μ ρ (A j * x j) (n j) (t j)
    let Λ : ℕ → ℝ := fun (j : ℕ) ↦ 1 + (↑σ : ℝ) * t j
    let W : ℕ → ℝ := fun (j : ℕ) ↦ w j / Λ j
    let v : ℕ → ℝ := fun (j : ℕ) ↦ t j * (↑(N j) : ℝ) / Λ j
    let φ : ℕ → Fin 2 → ℝ → ℝ := fun (j : ℕ) ↦ upperPenalty μ mode lam (p j) (w j / Q j)
    let D : ℕ → Config 1 → ℝ → ℝ → EReal := fun (j : ℕ) ↦ upperPenalized μ σ (t j) (p j) (Q j) (w
        j) 0 (N j) (φ j 0) (φ j 1)
    ∀ (κ : ℝ)
      (_hpen : ∀ᶠ (j : ℕ) in atTop, ∀ (s : ℝ), |s| / 2 ≤ upperPenalty μ mode lam (upperSecant μ ρ
          (A j * x j) (n j) ((↑(y j) : ℝ) / (↑(n j) : ℝ))) (upperWidth μ ρ (A j * x j) (n j) ((↑(y
          j) : ℝ) / (↑(n j) : ℝ)) / envelopeB μ ρ (A j * x j) (↑(n j) : ℝ) ((↑(y j) : ℝ) / (↑(n j)
          : ℝ))) 0 s ∧ |s| / 2 ≤ upperPenalty μ mode lam (upperSecant μ ρ (A j * x j) (n j) ((↑(y
          j) : ℝ) / (↑(n j) : ℝ))) (upperWidth μ ρ (A j * x j) (n j) ((↑(y j) : ℝ) / (↑(n j) : ℝ))
          / envelopeB μ ρ (A j * x j) (↑(n j) : ℝ) ((↑(y j) : ℝ) / (↑(n j) : ℝ))) 1 s ∧ |upperForm
          μ ((↑(y j) : ℝ) / (↑(n j) : ℝ)) (upperSecant μ ρ (A j * x j) (n j) ((↑(y j) : ℝ) / (↑(n
          j) : ℝ))) (point (corVtx σ 0 1)) + envelopeB μ ρ (A j * x j) (↑(n j) : ℝ) ((↑(y j) : ℝ)
          / (↑(n j) : ℝ)) / (upperWidth μ ρ (A j * x j) (n j) ((↑(y j) : ℝ) / (↑(n j) : ℝ)) / (1 +
          (↑σ : ℝ) * ((↑(y j) : ℝ) / (↑(n j) : ℝ)))) * deriv (upperPenalty μ mode lam (upperSecant
          μ ρ (A j * x j) (n j) ((↑(y j) : ℝ) / (↑(n j) : ℝ))) (upperWidth μ ρ (A j * x j) (n j)
          ((↑(y j) : ℝ) / (↑(n j) : ℝ)) / envelopeB μ ρ (A j * x j) (↑(n j) : ℝ) ((↑(y j) : ℝ) /
          (↑(n j) : ℝ))) 0) s| ≤ corVertical μ σ - κ ∧ |-upperForm μ ((↑(y j) : ℝ) / (↑(n j) : ℝ))
          (upperSecant μ ρ (A j * x j) (n j) ((↑(y j) : ℝ) / (↑(n j) : ℝ))) (point (corVtx σ 0 1))
          + envelopeB μ ρ (A j * x j) (↑(n j) : ℝ) ((↑(y j) : ℝ) / (↑(n j) : ℝ)) / (upperWidth μ ρ
          (A j * x j) (n j) ((↑(y j) : ℝ) / (↑(n j) : ℝ)) / (1 + (↑σ : ℝ) * ((↑(y j) : ℝ) / (↑(n
          j) : ℝ)))) * deriv (upperPenalty μ mode lam (upperSecant μ ρ (A j * x j) (n j) ((↑(y j)
          : ℝ) / (↑(n j) : ℝ))) (upperWidth μ ρ (A j * x j) (n j) ((↑(y j) : ℝ) / (↑(n j) : ℝ)) /
          envelopeB μ ρ (A j * x j) (↑(n j) : ℝ) ((↑(y j) : ℝ) / (↑(n j) : ℝ))) 1) s| ≤
          corVertical μ σ - κ) (K : ℝ≥0) (j₀ : ℕ)
      (hj₀ : ∀ (b : ℕ), j₀ ≤ b → ∃ (U : Config 1 → C(EuclideanSpace ℝ (Fin 2), ℝ)), Measurable U ∧
          (∀ (ω : Config 1), LipschitzWith (2 * K) (⇑(U ω) : EuclideanSpace ℝ (Fin 2) → ℝ)) ∧ ∀ᵐ
          (ω : Config 1) ∂P, ∀ (z : EuclideanSpace ℝ (Fin 2)), D b ω (z.ofLp 0) (z.ofLp 1) = (↑((U
          ω : EuclideanSpace ℝ (Fin 2) → ℝ) z) : EReal)),
    let U : ℕ → Config 1 → C(EuclideanSpace ℝ (Fin 2), ℝ) := fun (j : ℕ) ↦ if hj : j₀ ≤ j then
        Classical.choose (hj₀ j hj) else fun (_x : Config 1) ↦ ContinuousMap.const (EuclideanSpace
        ℝ (Fin 2)) 0
    ∀
      (_hU : ∀ (j : ℕ), Measurable (U j) ∧ ∀ (ω : Config 1), LipschitzWith (2 * K) (⇑(U j ω) :
          EuclideanSpace ℝ (Fin 2) → ℝ))
      (_hUeq : ∀ᶠ (j : ℕ) in atTop, ∀ᵐ (ω : Config 1) ∂P, ∀ (z : EuclideanSpace ℝ (Fin 2)), D j ω
          (z.ofLp 0) (z.ofLp 1) = (↑((U j ω : EuclideanSpace ℝ (Fin 2) → ℝ) z) : EReal)) (R : ℝ)
      (ε : ℝ) (_hR : 0 < R) (J : ℝ) (B : ℝ)
      (_hprob : ∀ᶠ (j : ℕ) in atTop, (P : Set (Config 1) → ℝ≥0∞) {ω : Config 1 | (¬∀ (i k : ℤ),
          (↑(-J - (|(↑i : ℝ) / W j| + |((↑k : ℝ) - v j) / W j|) / 4) : EReal) ≤ upperStripKernel μ
          σ (t j) (p j) (Q j) 0 (N j) ω i k) ∨ (↑B : EReal) < D j ω 0 0} ≤ ENNReal.ofReal ε),
    ∀ᶠ (j : ℕ) in atTop, (P : Set (Config 1) → ℝ≥0∞) {ω : Config 1 | ∃ (a : ℝ) (b : ℝ) (i : ℤ) (k
        : ℤ), |a| ≤ R ∧ |b| ≤ R ∧ upperStripKernel μ σ ((↑(y j) : ℝ) / (↑(n j) : ℝ)) (upperSecant
        μ ρ (A j * x j) (n j) ((↑(y j) : ℝ) / (↑(n j) : ℝ))) (envelopeB μ ρ (A j * x j) (↑(n j) :
        ℝ) ((↑(y j) : ℝ) / (↑(n j) : ℝ))) 0 (N j) ω i k + (↑(upperPenalty μ mode lam (upperSecant
        μ ρ (A j * x j) (n j) ((↑(y j) : ℝ) / (↑(n j) : ℝ))) (upperWidth μ ρ (A j * x j) (n j)
        ((↑(y j) : ℝ) / (↑(n j) : ℝ)) / envelopeB μ ρ (A j * x j) (↑(n j) : ℝ) ((↑(y j) : ℝ) /
        (↑(n j) : ℝ))) 0 ((↑i : ℝ) / (upperWidth μ ρ (A j * x j) (n j) ((↑(y j) : ℝ) / (↑(n j) :
        ℝ)) / (1 + (↑σ : ℝ) * ((↑(y j) : ℝ) / (↑(n j) : ℝ)))) - a) + upperPenalty μ mode lam
        (upperSecant μ ρ (A j * x j) (n j) ((↑(y j) : ℝ) / (↑(n j) : ℝ))) (upperWidth μ ρ (A j * x
        j) (n j) ((↑(y j) : ℝ) / (↑(n j) : ℝ)) / envelopeB μ ρ (A j * x j) (↑(n j) : ℝ) ((↑(y j) :
        ℝ) / (↑(n j) : ℝ))) 1 (((↑k : ℝ) - (↑(y j) : ℝ) / (↑(n j) : ℝ) * (↑(N j) : ℝ) / (1 + (↑σ :
        ℝ) * ((↑(y j) : ℝ) / (↑(n j) : ℝ)))) / (upperWidth μ ρ (A j * x j) (n j) ((↑(y j) : ℝ) /
        (↑(n j) : ℝ)) / (1 + (↑σ : ℝ) * ((↑(y j) : ℝ) / (↑(n j) : ℝ)))) - b)) : EReal) =
        upperPenalized μ σ ((↑(y j) : ℝ) / (↑(n j) : ℝ)) (upperSecant μ ρ (A j * x j) (n j) ((↑(y
        j) : ℝ) / (↑(n j) : ℝ))) (envelopeB μ ρ (A j * x j) (↑(n j) : ℝ) ((↑(y j) : ℝ) / (↑(n j) :
        ℝ))) (upperWidth μ ρ (A j * x j) (n j) ((↑(y j) : ℝ) / (↑(n j) : ℝ))) 0 (N j)
        (upperPenalty μ mode lam (upperSecant μ ρ (A j * x j) (n j) ((↑(y j) : ℝ) / (↑(n j) : ℝ)))
        (upperWidth μ ρ (A j * x j) (n j) ((↑(y j) : ℝ) / (↑(n j) : ℝ)) / envelopeB μ ρ (A j * x
        j) (↑(n j) : ℝ) ((↑(y j) : ℝ) / (↑(n j) : ℝ))) 0) (upperPenalty μ mode lam (upperSecant μ
        ρ (A j * x j) (n j) ((↑(y j) : ℝ) / (↑(n j) : ℝ))) (upperWidth μ ρ (A j * x j) (n j) ((↑(y
        j) : ℝ) / (↑(n j) : ℝ)) / envelopeB μ ρ (A j * x j) (↑(n j) : ℝ) ((↑(y j) : ℝ) / (↑(n j) :
        ℝ))) 1) ω a b ∧ 4 * (B + J + R + 4 * (↑K : ℝ) * R) < |(↑i : ℝ) / (upperWidth μ ρ (A j * x
        j) (n j) ((↑(y j) : ℝ) / (↑(n j) : ℝ)) / (1 + (↑σ : ℝ) * ((↑(y j) : ℝ) / (↑(n j) : ℝ))))|
        + |((↑k : ℝ) - (↑(y j) : ℝ) / (↑(n j) : ℝ) * (↑(N j) : ℝ) / (1 + (↑σ : ℝ) * ((↑(y j) : ℝ)
        / (↑(n j) : ℝ)))) / (upperWidth μ ρ (A j * x j) (n j) ((↑(y j) : ℝ) / (↑(n j) : ℝ)) / (1 +
        (↑σ : ℝ) * ((↑(y j) : ℝ) / (↑(n j) : ℝ))))|} ≤ ENNReal.ofReal ε := by
  intro t Q w p Λ W v φ D κ hpen K j₀ hj₀ U hU hUeq R ε hR J B hprob
  filter_upwards [hprob, hUeq, hpen] with j hprobj heq hpenj
  refine (measure_mono_ae ?_).trans hprobj
  filter_upwards [heq] with ω hω
  rintro ⟨a, b, i, k, ha, hb, hmin, hlarge⟩
  by_contra hgood
  obtain ⟨hlo, hup⟩ := not_or.mp hgood
  have hf := (not_not.mp hlo) i k
  let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]
  have hz : ‖z‖ ≤ 2 * R := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
    change Real.sqrt (|a| ^ 2 + |b| ^ 2) ≤ 2 * R
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith only [pow_le_pow_left₀ (abs_nonneg a) ha 2, pow_le_pow_left₀ (abs_nonneg b) hb 2,
      sq_nonneg R]
  have hLip := ((hU j).2 ω).dist_le_mul z 0
  rw [Real.dist_eq, dist_zero_right, NNReal.coe_mul, NNReal.coe_ofNat] at hLip
  have htop : U j ω 0 ≤ B := by
    have hh := hω 0
    simp only [PiLp.zero_apply] at hh
    exact EReal.coe_le_coe_iff.mp (hh ▸ le_of_not_gt hup)
  have hcentre : U j ω z ≤ B + 4 * (K : ℝ) * R := by
    have hh := (le_abs_self _).trans (hLip.trans (mul_le_mul_of_nonneg_left hz (by positivity)))
    linarith only [hh, htop]
  have hlow := upper_tight_penalized_pair_lower μ σ (t j) (p j) (Q j) (w j) (N j) ω
    (φ j 0) (φ j 1) a b J (1 / 2) (by norm_num)
    (fun s => by linarith only [(hpenj s).1]) (fun s => by linarith only [(hpenj s).2.1]) i k hf
  have he : D j ω a b = (U j ω z : EReal) := hω z
  have hcost : (1 / 2 - 1 / 4) * (|(i : ℝ) / W j| + |((k : ℝ) - v j) / W j|) -
      J - 1 / 2 * (|a| + |b|) ≤ U j ω z :=
    EReal.coe_le_coe_iff.mp (hlow.trans (hmin.le.trans he.le))
  change 4 * (B + J + R + 4 * (K : ℝ) * R) <
    |(i : ℝ) / W j| + |((k : ℝ) - v j) / W j| at hlarge
  linarith only [hlarge, hcentre, hcost, ha, hb]

private theorem upper_penalized_tight_part3 (μ : PtNorm 1) (ρ : ℝ) (n : ℕ → ℕ) (A x : ℕ → ℝ)
    (y : ℕ → ℤ) (σ : ℤ) (d : ℝ) (N : ℕ → ℕ) (lam : ℝ) (hlam : 0 < lam) (hlam₁ : lam ≤ 1) :
    let t : ℕ → ℝ := fun (j : ℕ) ↦ (↑(y j) : ℝ) / (↑(n j) : ℝ)
    let Q : ℕ → ℝ := fun (j : ℕ) ↦ envelopeB μ ρ (A j * x j) (↑(n j) : ℝ) (t j)
    let w : ℕ → ℝ := fun (j : ℕ) ↦ upperWidth μ ρ (A j * x j) (n j) (t j)
    let p : ℕ → ℝ := fun (j : ℕ) ↦ upperSecant μ ρ (A j * x j) (n j) (t j)
    let Λ : ℕ → ℝ := fun (j : ℕ) ↦ 1 + (↑σ : ℝ) * t j
    let W : ℕ → ℝ := fun (j : ℕ) ↦ w j / Λ j
    let v : ℕ → ℝ := fun (j : ℕ) ↦ t j * (↑(N j) : ℝ) / Λ j
    ∀
      (_hWt : Tendsto (fun (j : ℕ) ↦ (fun (j : ℕ) ↦ upperWidth μ ρ ((fun (j : ℕ) ↦ A j * x j) j) (n
          j) ((fun (j : ℕ) ↦ (↑(y j) : ℝ) / (↑(n j) : ℝ)) j)) j / (fun (j : ℕ) ↦ 1 + (↑σ : ℝ) *
          (fun (j : ℕ) ↦ (↑(y j) : ℝ) / (↑(n j) : ℝ)) j) j) atTop atTop)
      (_hround : ∀ᶠ (j : ℕ) in atTop, |((↑⌊v j⌋ : ℝ) - v j) / W j| ≤ 1) (M : ℝ)
      (_hmode : match ScPenaltyChoice.symm M with
          | ScPenaltyChoice.symm M => 1 ≤ M ∧ d = 0
          | ScPenaltyChoice.asymm δ => σ = 0 ∧ 0 < δ ∧ 4 * δ < d),
    let φ : ℕ → Fin 2 → ℝ → ℝ := fun (j : ℕ) ↦ upperPenalty μ (ScPenaltyChoice.symm M) lam (p j)
        (w j / Q j)
    ∃ (K : ℝ≥0), ∀ᶠ (j : ℕ) in atTop, (∀ (l : Fin 2) (s u : ℝ), |φ j l s - φ j l u| ≤ (↑K : ℝ) *
        |s - u|) ∧ φ j 0 0 + φ j 1 (((↑⌊v j⌋ : ℝ) - v j) / W j) ≤ 3 * (↑K : ℝ) := by
  intro t Q w p Λ W v hWt hround M hmode φ
  have hM : 0 ≤ M := zero_le_one.trans hmode.1
  refine ⟨⟨M, hM⟩, ?_⟩
  filter_upwards [hround] with j hj
  refine ⟨fun _ s u => upper_tight_symm_lip hM hlam s u, ?_⟩
  change scPenSym M lam 0 + scPenSym M lam _ ≤ 3 * M
  have hh := upper_tight_symm_test (s := ((⌊v j⌋ : ℝ) - v j) / W j) hM hlam.le
  linarith only [hh, mul_le_mul_of_nonneg_left hlam₁ hM, mul_le_mul_of_nonneg_left hj hM]

/-- Lemma u:tight (pl:1087–1091): continuous versions of `U_N`, tight for local uniform
convergence, with minimizing endpoints bounded in probability for centers in compact sets. -/
theorem upper_penalized_tight (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (X₀ : ℝ) (n : ℕ → ℕ) (A x : ℕ → ℝ) (y : ℕ → ℤ) (σ : ℤ) (d : ℝ)
    (hA : Tendsto A atTop atTop) (hn : ∀ j, 1 ≤ n j) (hx : ∀ j, 1 ≤ x j ∧ x j ≤ X₀)
    (hy : ∀ j, |(y j : ℝ)| ≤ n j) (hreg : ∀ j, UpperRecordTail P μ ρ (n j) (A j))
    (hfail : ∀ j, ENNReal.ofReal (Real.exp (-x j)) <
      P {ω | envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / 4 <
        |(passageTime ω 0 (vtx (n j) (y j)) : ℝ) - n j * slopeCost μ ((y j : ℝ) / n j)|})
    (hd : Tendsto (fun j => envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) /
      upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)) atTop (𝓝 d))
    (hσ : (σ = 0 ∧ (0 < d ∨ ∀ j, |upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)| ≤
        7 / 8 * μ.val (pt2 0 1))) ∨
      (d = 0 ∧ ∀ j, 7 / 8 * μ.val (pt2 0 1) <
        |upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)| ∧
        (σ : ℝ) = SignType.sign ((y j : ℝ) / n j)))
    (N : ℕ → ℕ) (h : ℝ) (hh : 0 < h)
    (hN : Tendsto (fun j => (N j : ℝ) / ((1 + σ * ((y j : ℝ) / n j)) * n j)) atTop (𝓝 h))
    (mode : ScPenaltyChoice) (lam : ℝ) (hlam : 0 < lam) (hlam₁ : lam ≤ 1)
    (hmode : match mode with
      | .symm M => 1 ≤ M ∧ d = 0
      | .asymm δ => σ = 0 ∧ 0 < δ ∧ 4 * δ < d) :
    ∃ U : ℕ → Config 1 → C(EuclideanSpace ℝ (Fin 2), ℝ), (∀ j, Measurable (U j)) ∧
      (∀ᶠ j in atTop, ∀ᵐ ω ∂P, ∀ z : EuclideanSpace ℝ (Fin 2),
        upperPenalized μ σ ((y j : ℝ) / n j) (upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j))
        (envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j))
        (upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)) 0 (N j)
        (upperPenalty μ mode lam (upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j))
          (upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) /
            envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)) 0)
        (upperPenalty μ mode lam (upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j))
          (upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) /
            envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)) 1)
          ω (z 0) (z 1) = (U j ω z : EReal)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set C(EuclideanSpace ℝ (Fin 2), ℝ), IsCompact K ∧
        ∀ᶠ j in atTop, P {ω | U j ω ∉ K} ≤ ENNReal.ofReal ε) ∧
      (∀ R ε : ℝ, 0 < R → 0 < ε → ∃ L : ℝ, ∀ᶠ j in atTop,
        P {ω | ∃ (a b : ℝ) (i k : ℤ), |a| ≤ R ∧ |b| ≤ R ∧
          upperStripKernel μ σ ((y j : ℝ) / n j) (upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n
          j)) (envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)) 0 (N j) ω i k +
            ((upperPenalty μ mode lam (upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j))
            (upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / (envelopeB μ ρ (A j * x j) (n j)
            ((y j : ℝ) / n j))) 0 ((i : ℝ) / (upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) /
            (1 + σ * ((y j : ℝ) / n j))) - a) +
              upperPenalty μ mode lam (upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j))
              (upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / (envelopeB μ ρ (A j * x j) (n j)
              ((y j : ℝ) / n j))) 1
                (((k : ℝ) - ((y j : ℝ) / n j) * N j / (1 + σ * ((y j : ℝ) / n j))) / (upperWidth μ ρ
                (A j * x j) (n j) ((y j : ℝ) / n j) / (1 + σ * ((y j : ℝ) / n j))) - b) : ℝ) :
                EReal) =
            upperPenalized μ σ ((y j : ℝ) / n j) (upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n
            j))
        (envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j))
        (upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)) 0 (N j)
        (upperPenalty μ mode lam (upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j))
          (upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) /
            envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)) 0)
        (upperPenalty μ mode lam (upperSecant μ ρ (A j * x j) (n j) ((y j : ℝ) / n j))
          (upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) /
            envelopeB μ ρ (A j * x j) (n j) ((y j : ℝ) / n j)) 1)
              ω a b ∧
          L < |(i : ℝ) / (upperWidth μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / (1 + σ * ((y j : ℝ) /
          n j)))| + |((k : ℝ) - ((y j : ℝ) / n j) * N j / (1 + σ * ((y j : ℝ) / n j))) / (upperWidth
          μ ρ (A j * x j) (n j) ((y j : ℝ) / n j) / (1 + σ * ((y j : ℝ) / n j)))|} ≤
          ENNReal.ofReal ε) := by
  classical
  let t (j : ℕ) := (y j : ℝ) / n j
  let Q (j : ℕ) := envelopeB μ ρ (A j * x j) (n j) (t j)
  let w (j : ℕ) := upperWidth μ ρ (A j * x j) (n j) (t j)
  let p (j : ℕ) := upperSecant μ ρ (A j * x j) (n j) (t j)
  let Λ (j : ℕ) := 1 + (σ : ℝ) * t j
  let W (j : ℕ) := w j / Λ j
  let v (j : ℕ) := t j * N j / Λ j
  let H := h + 1
  let φ (j : ℕ) := upperPenalty μ mode lam (p j) (w j / Q j)
  let D (j : ℕ) := upperPenalized μ σ (t j) (p j) (Q j) (w j) 0 (N j) (φ j 0) (φ j 1)
  obtain ⟨c, B₀, _, _, hc, _, _, hσ₁, _, _, hWt, hregime⟩ :=
    upper_tight_regime F hF P hP μ hμ ρ hρ hρ' X₀ n A x y σ d hA hn hx hy hreg hfail hd hσ N h hh hN
  obtain ⟨κ, hκ, hpen⟩ := upper_penalty_estimates F hF P hP μ hμ ρ hρ hρ'
    X₀ n A x y σ d hA hn hx hy hreg hfail hd hσ mode lam hlam hlam₁ hmode
  have hK : ∃ K : ℝ≥0, ∀ᶠ j in atTop,
      (∀ l s u, |φ j l s - φ j l u| ≤ (K : ℝ) * |s - u|) ∧
        φ j 0 0 + φ j 1 (((⌊v j⌋ : ℝ) - v j) / W j) ≤ 3 * (K : ℝ) := by
    have hround : ∀ᶠ j in atTop, |((⌊v j⌋ : ℝ) - v j) / W j| ≤ 1 := by
      filter_upwards [hWt.eventually_ge_atTop 1] with j hj
      rw [abs_div, abs_of_pos (zero_lt_one.trans_le hj)]
      exact (div_le_one₀ (zero_lt_one.trans_le hj)).mpr ((sc_tight_round_dist (v j)).trans hj)
    cases mode with
    | symm M =>
      exact upper_penalized_tight_part3 μ ρ n A x y σ d N lam hlam hlam₁ hWt hround M hmode
    | asymm δ =>
      obtain ⟨_, hδ, hδd⟩ := hmode
      have hdpos : 0 < d := (by positivity : 0 < 4 * δ).trans hδd
      let V := μ.val (pt2 0 1)
      let C := 4 * V / d + 1
      have hC : 0 ≤ C := by dsimp [C, V]; positivity
      refine ⟨⟨C, hC⟩, ?_⟩
      filter_upwards [hround, hregime, hd.eventually_const_lt (half_lt_self hdpos),
        hd.eventually_const_lt hδd] with j hround hj hdj hδj
      obtain ⟨_, _, hΛ, _, hQ, hW, _, _, _, _, _, hgap, _⟩ := hj
      have hw : 0 < w j := (div_pos_iff.mp hW).resolve_right (fun h => (zero_lt_one.trans_le
      hΛ).not_gt h.2) |>.1
      obtain ⟨hmδ, _, hCp, hCz⟩ := upper_tight_asymm_constants hdpos hδ hQ hw hdj.le hδj.le hgap
      exact upper_penalized_tight_part1 μ ρ n A x y σ d N lam hlam hlam₁ δ hδ hδd hdpos hC j
        hround hΛ hQ hW hw hmδ hCp hCz
  obtain ⟨K, hK⟩ := hK
  have hex : ∀ᶠ j in atTop, ∃ U : Config 1 → C(EuclideanSpace ℝ (Fin 2), ℝ),
      Measurable U ∧ (∀ ω, LipschitzWith (2 * K) (U ω : _ → ℝ)) ∧
        ∀ᵐ ω ∂P, ∀ z, D j ω (z 0) (z 1) = (U ω z : EReal) := by
    filter_upwards [hregime, hpen, hK] with j hj hpj hkj
    obtain ⟨_, _, hΛ, _, hQ, hW, hNj, hNH, _, _, _, _, _, hmoment⟩ := hj
    have hn' : 0 < (n j : ℝ) := by exact_mod_cast zero_lt_one.trans_le (hn j)
    exact upper_tight_strip_representative P μ σ hσ₁ (n j) (t j) (Q j) (w j) (p j) c H (N j)
      hNj hn' hQ hc.le (by dsimp [H]; positivity) (zero_lt_one.trans_le hΛ) hW hNH (φ j) K
      (fun l s => by
        fin_cases l
        · exact (hpj s).1
        · exact (hpj s).2.1)
      hkj.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmoment)
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 hex
  let U (j : ℕ) : Config 1 → C(EuclideanSpace ℝ (Fin 2), ℝ) :=
    if hj : j₀ ≤ j then Classical.choose (hj₀ j hj) else fun _ => ContinuousMap.const _ 0
  have hU (j : ℕ) : Measurable (U j) ∧ ∀ ω, LipschitzWith (2 * K) (U j ω : _ → ℝ) := by
    by_cases hj : j₀ ≤ j
    · have hp := Classical.choose_spec (hj₀ j hj)
      simpa only [U, dite_eq_left hj] using And.intro hp.1 hp.2.1
    · simp only [U, dite_eq_right hj]
      exact ⟨measurable_const, fun _ => LipschitzWith.const' 0⟩
  have hUeq : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, ∀ z, D j ω (z 0) (z 1) = (U j ω z : EReal) := by
    filter_upwards [eventually_ge_atTop j₀] with j hj
    simpa only [U, dite_eq_left hj] using (Classical.choose_spec (hj₀ j hj)).2.2
  have hzero : ∀ ε : ℝ, 0 < ε → ∃ J B : ℝ, 0 < J ∧ 0 ≤ B ∧ ∀ᶠ j in atTop,
      P {ω | (¬ ∀ i k : ℤ,
        ((-J - (|(i : ℝ) / W j| + |((k : ℝ) - v j) / W j|) / 4 : ℝ) : EReal) ≤
          upperStripKernel μ σ (t j) (p j) (Q j) 0 (N j) ω i k) ∨
        ((B : ℝ) : EReal) < D j ω 0 0} ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨J, hJ, hJ'⟩ := upper_tight_lower_bound F hF P hP μ hμ ρ hρ hρ'
      X₀ n A x y σ d hA hn hx hy hreg hfail hd hσ N h hh hN (ε / 2) (half_pos hε)
    obtain ⟨B, hB, hB'⟩ := upper_tight_origin_bound F hF P hP μ hμ ρ hρ hρ'
      X₀ n A x y σ d hA hn hx hy hreg hfail hd hσ N h hh hN (ε / 2) (half_pos hε)
    refine ⟨J, B + 3 * (K : ℝ), hJ, by positivity, ?_⟩
    filter_upwards [hJ', hB' mode lam hlam hlam₁ hmode, hK] with j hJj hBj hKj
    let E := {ω | ¬ ∀ i k : ℤ,
      ((-J - (|(i : ℝ) / W j| + |((k : ℝ) - v j) / W j|) / 4 : ℝ) : EReal) ≤
        upperStripKernel μ σ (t j) (p j) (Q j) 0 (N j) ω i k}
    let G := {ω | ((B + 3 * (K : ℝ) : ℝ) : EReal) < D j ω 0 0}
    change P (E ∪ G) ≤ ENNReal.ofReal ε
    refine (measure_union_le E G).trans ((add_le_add hJj ((measure_mono ?_).trans hBj)).trans ?_)
    · intro ω hω
      change (((B + 3 * (K : ℝ)) : ℝ) : EReal) < D j ω 0 0 at hω
      exact lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (add_le_add_right hKj.2 B)) hω
    · rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  refine ⟨U, fun j => (hU j).1, hUeq, ?_, ?_⟩
  · intro ε hε
    obtain ⟨J, B, hJ, hB, hprob⟩ := hzero ε hε
    refine ⟨_, sc_isCompact_lipschitz_value (2 * K) (max J B), ?_⟩
    filter_upwards [hprob, hUeq, hpen] with j hprobj heq hpenj
    refine (measure_mono_ae ?_).trans hprobj
    filter_upwards [heq] with ω hω
    intro hbad
    by_contra hb
    obtain ⟨hlo, hup⟩ := not_or.mp hb
    have hlo' : ((-J : ℝ) : EReal) ≤ D j ω 0 0 := by
      apply le_iInf₂
      intro i k
      have hh := upper_tight_penalized_pair_lower μ σ (t j) (p j) (Q j) (w j) (N j) ω
        (φ j 0) (φ j 1) 0 0 J (1 / 2) (by norm_num)
        (fun s => by linarith only [(hpenj s).1]) (fun s => by linarith only [(hpenj s).2.1])
        i k ((not_not.mp hlo) i k)
      refine le_trans (EReal.coe_le_coe_iff.mpr ?_) hh
      have hnon := add_nonneg (abs_nonneg ((i : ℝ) / W j)) (abs_nonneg (((k : ℝ) - v j) / W j))
      change -J ≤ (1 / 2 - 1 / 4) * (|(i : ℝ) / W j| + |((k : ℝ) - v j) / W j|) -
        J - 1 / 2 * (|(0 : ℝ)| + |(0 : ℝ)|)
      simp only [abs_zero, add_zero, mul_zero, sub_zero]
      linarith only [hnon]
    have hu := le_of_not_gt hup
    have hh := hω 0
    simp only [PiLp.zero_apply] at hh
    rw [hh, EReal.coe_le_coe_iff] at hlo' hu
    exact hbad ⟨(hU j).2 ω, abs_le.mpr ⟨(neg_le_neg (le_max_left J B)).trans hlo',
      hu.trans (le_max_right J B)⟩⟩
  · intro R ε hR hε
    obtain ⟨J, B, _, _, hprob⟩ := hzero ε hε
    refine ⟨4 * (B + J + R + 4 * (K : ℝ) * R), ?_⟩
    exact upper_penalized_tight_part2 P μ ρ n A x y σ N mode lam κ hpen K j₀ hj₀ hU hUeq R ε hR J
      B hprob

end FPPCurvature
