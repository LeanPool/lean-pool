/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.CorCount.Mark
public import LeanPool.FPPFluctuations.Lattice.CorFill.Certificate
public import LeanPool.FPPFluctuations.Lattice.CorChart.Refill
public import LeanPool.FPPFluctuations.Lattice.CorRate.Defs
import LeanPool.FPPFluctuations.Lattice.CorCount.Exceptional
import LeanPool.FPPFluctuations.Lattice.CorCount.Refill
import LeanPool.FPPFluctuations.Lattice.CorCount.Terminal
import LeanPool.FPPFluctuations.Lattice.CorErase
import LeanPool.FPPFluctuations.Lattice.CorErase.Geometry
import LeanPool.FPPFluctuations.Lattice.CorCoarse.Geometry
import LeanPool.FPPFluctuations.Lattice.CorContact.Measurable
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.TimeConstantNorm
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! The contact-mass recurrence with a prescribed rate witness (corridors.tex, lines 459–512). -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

private theorem corCount_ofReal_exponential_factor_le {A B C t u : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : A * B ≤ C) (ht : t ≤ u) :
    ENNReal.ofReal A * ENNReal.ofReal (B * Real.exp t) ≤ ENNReal.ofReal (C * Real.exp u) := by
  rw [← ENNReal.ofReal_mul hA, ← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul hC (Real.exp_le_exp.mpr ht)
    (Real.exp_nonneg _) ((mul_nonneg hA hB).trans hC))

private theorem corCount_absorb_terminal {A B C h r s : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : A + B ≤ C)
    (hh₀ : 0 ≤ h) (hh : h ≤ r) (hr : 1 ≤ r) (hs : 0 ≤ s) :
    ENNReal.ofReal (A * r ^ 6 * Real.exp s) + ENNReal.ofReal (B * h * r ^ 2) ≤
      ENNReal.ofReal (C * r ^ 6 * Real.exp s) := by
  have hd : h * r ^ 2 ≤ r ^ 6 * Real.exp s := calc
    _ ≤ r * r ^ 2 := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = r ^ 3 := by ring
    _ ≤ r ^ 6 := pow_le_pow_right₀ hr (by decide)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_exp hs)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity : 0 ≤ B * h * r ^ 2)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (A + B) * (r ^ 6 * Real.exp s) := by
      rw [add_mul, ← mul_assoc A, mul_assoc B h]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hd hB) _
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hC (by positivity)

private theorem corCount_constant_bounds {Ca Cb Ce Cg Ct Bc : ℝ} (r₀ re : ℕ)
    (hCa : 0 < Ca) (hCb : 0 < Cb) (hCe : 0 < Ce) (hCg : 0 < Cg) (hCt : 0 < Ct)
    (hBc : 0 < Bc) :
    let C := 100 + Ca + Cb + Ce + Cg + Ct + Ce * Bc + Ce * Cb + (r₀ : ℝ) + (re : ℝ)
    100 ≤ C ∧ Ca ≤ C ∧ Cb ≤ C ∧ Ce ≤ C ∧ Ce * Bc ≤ C ∧ Ce * Cb ≤ C ∧ Cg + Ct ≤ C ∧
      (r₀ : ℝ) ≤ C ∧ (re : ℝ) ≤ C := by
  intro C
  have hC : 100 ≤ C := by
    dsimp only [C]
    linarith only [hCa, hCb, hCe, hCg, hCt, mul_nonneg (by positivity : 0 ≤ Ce) hBc.le,
      mul_nonneg (by positivity : 0 ≤ Ce) (by positivity : 0 ≤ Cb), Nat.cast_nonneg (α := ℝ) r₀,
      Nat.cast_nonneg (α := ℝ) re]
  have hCaC : Ca ≤ C := by
    dsimp only [C]
    linarith only [hCb, hCe, hCg, hCt, mul_nonneg (by positivity : 0 ≤ Ce) hBc.le,
      mul_nonneg (by positivity : 0 ≤ Ce) (by positivity : 0 ≤ Cb), Nat.cast_nonneg (α := ℝ) r₀,
      Nat.cast_nonneg (α := ℝ) re]
  have hCbC : Cb ≤ C := by
    dsimp only [C]
    linarith only [hCa, hCe, hCg, hCt, mul_nonneg (by positivity : 0 ≤ Ce) hBc.le,
      mul_nonneg (by positivity : 0 ≤ Ce) (by positivity : 0 ≤ Cb), Nat.cast_nonneg (α := ℝ) r₀,
      Nat.cast_nonneg (α := ℝ) re]
  have hCeC : Ce ≤ C := by
    dsimp only [C]
    linarith only [hCa, hCb, hCg, hCt, mul_nonneg (by positivity : 0 ≤ Ce) hBc.le,
      mul_nonneg (by positivity : 0 ≤ Ce) (by positivity : 0 ≤ Cb), Nat.cast_nonneg (α := ℝ) r₀,
      Nat.cast_nonneg (α := ℝ) re]
  have hCc : Ce * Bc ≤ C := by
    dsimp only [C]
    linarith only [hCa, hCb, hCe, hCg, hCt, mul_nonneg (by positivity : 0 ≤ Ce) (by positivity : 0
      ≤ Cb),
      Nat.cast_nonneg (α := ℝ) r₀, Nat.cast_nonneg (α := ℝ) re]
  have hCbc : Ce * Cb ≤ C := by
    dsimp only [C]
    linarith only [hCa, hCb, hCe, hCg, hCt, mul_nonneg (by positivity : 0 ≤ Ce) hBc.le,
      Nat.cast_nonneg (α := ℝ) r₀, Nat.cast_nonneg (α := ℝ) re]
  have hCgt : Cg + Ct ≤ C := by
    dsimp only [C]
    linarith only [hCa, hCb, hCe, mul_nonneg (by positivity : 0 ≤ Ce) hBc.le,
      mul_nonneg (by positivity : 0 ≤ Ce) (by positivity : 0 ≤ Cb), Nat.cast_nonneg (α := ℝ) r₀,
      Nat.cast_nonneg (α := ℝ) re]
  have hr₀ : (r₀ : ℝ) ≤ C := by
    dsimp only [C]
    linarith only [hCa, hCb, hCe, hCg, hCt, mul_nonneg (by positivity : 0 ≤ Ce) hBc.le,
      mul_nonneg (by positivity : 0 ≤ Ce) (by positivity : 0 ≤ Cb), Nat.cast_nonneg (α := ℝ) re]
  have hre : (re : ℝ) ≤ C := by
    dsimp only [C]
    linarith only [hCa, hCb, hCe, hCg, hCt, mul_nonneg (by positivity : 0 ≤ Ce) hBc.le,
      mul_nonneg (by positivity : 0 ≤ Ce) (by positivity : 0 ≤ Cb), Nat.cast_nonneg (α := ℝ) r₀]
  exact ⟨hC, hCaC, hCbC, hCeC, hCc, hCbc, hCgt, hr₀, hre⟩

/-- The statement assumed as `h_ae_cor_exists_activation_with_badChain_tail` in
`corContactMass_le_recurrence_of_rate_witness_of_inputs`. -/
private abbrev AeCorExistsActivationWithBadChainTailInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (_hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1))
      (_hgap : ∃ c : ℝ, 0 < c ∧ ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P
        F →
        ∀ μ : PtNorm 1, IsTimeConstant P μ → ∀ a b : ℝ,
          ((minWeight F : ℝ) + c) * (|a| + |b|) ≤ μ.val (pt2 a b)) (P : Measure (Config 1))
            [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
    (κ : ℝ) (_hκ : 0 < κ),
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (ε C₀ : ℝ), 0 < ε → ε ≤ ε₀ → 0 < C₀ →
    ∀ K₀ : ℕ, 2 ≤ K₀ →
    ∃ (K K' : ℕ) (U aMax C D M Cb cb Db : ℝ),
      10 ≤ K ∧ K < K' ∧ 0 < U ∧ 0 < aMax ∧ 2 ≤ C ∧ 1 ≤ D ∧ 1 ≤ M ∧ 2 ≤ Cb ∧ 0 < cb ∧ 1 ≤ Db ∧
      (∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
        ∀ (S T : Finset ℤ) (G H f : ℤ → ℝ),
          corOrderedOffers S T G H (corVertical μ k - κ) →
          (∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|) →
          ∀ (b L h : ℝ) (R : ℕ), 0 < b → b ≤ 1 → 2 ≤ L → C * (L / b) ^ D ≤ h →
            let ℓ := ⌈L * h⌉₊
            C * ℓ ≤ (R : ℝ) →
            (∀ z : {z : Vertex 1 // z ≠ 0}, corRadius k z.val = ℓ →
              ∃ a ∈ Ioo 0 aMax,
                corRate P μ k z a = ((b * h / ℓ : ℝ) : EReal) ∧
                ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ a →
                  corRate P μ k z t ≤ corRate P μ k z s +
                    ((b / (100 * M) * (t - s) : ℝ) : EReal)) →
            ∀ᵐ ω ∂P, ∀ (c : ℝ) (p : Vertex 1),
              corContact k N S T G H f h c ω p →
              corRegularAbove μ k N ε C₀ K₀ ω p R →
              4 * (R : ℤ) ≤ N - corColumn k p →
              ¬corBadChain P μ k N p R (K * ℓ) (K' * ℓ) h (U * h) ω →
              ∃ x ∈ corBox k p (2 * R), ∃ saving : ℝ, 0 < saving ∧
                ENNReal.ofReal (Real.exp (-((6 / 5 : ℝ) * b * h))) ≤
                  P {ξ | corActivated k N S T G H f h c saving (C * ℓ) (C * h) (C * R) p ω
                    (corRefill (corFillEdges k N x (K * ℓ)) ω ξ)}) ∧
      (∀ (k N : ℤ), |k| ≤ 1 → ∀ (L h : ℝ), 2 ≤ L → Cb * L ^ Db ≤ h →
        let ℓ := ⌈L * h⌉₊
        10 * (ℓ : ℤ) ≤ N → ∀ (p : Vertex 1) (R : ℕ), 100 * ℓ ≤ R →
          let A : Set (Config 1) :=
            {ω | corBadChain P μ k N p R (K * ℓ) (K' * ℓ) h (U * h) ω}
          MeasurableSet A ∧
          (∀ ω ξ : Config 1, (∀ e ∈ corInternalEdges (corBox k p ((K' + 2) * R)),
              ω e = ξ e) → (ω ∈ A ↔ ξ ∈ A)) ∧
          P A ≤ ENNReal.ofReal (Cb * Real.exp (-(cb * R / L ^ Db))))

/-- The conclusion of `corContactMass_le_recurrence_of_rate_witness_of_inputs`. -/
private abbrev CorContactMassLeRecurrenceOfRateWitnessOfInputsConclusion
    (P : Measure (Config 1)) (μ : PtNorm 1) (κ : ℝ) : Prop :=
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
                corContactMass P k N S T G H f (C * (2 : ℝ) ^ (j + i)))

private theorem corContactMass_le_recurrence_of_rate_witness_of_inputs_core_part1
    (P : Measure (Config (1 : ℕ))) [IsProbabilityMeasure P] (μ : PtNorm (1 : ℕ)) (κ l : ℝ) :
    let a : ℝ := l / (2 : ℝ)
    ∀ (εa : ℝ) (εe : ℝ),
    let ε : ℝ := min (min εa εe) (min (a / (4 : ℝ)) (κ / (4 : ℝ)))
    ∀ (Bc : ℝ) (cc : ℝ) (C₀ : ℝ) (K₀ : ℕ) (r₀ : ℕ) (_hBc : (0 : ℝ) < Bc) (_hcc : (0 : ℝ) < cc)
      (_aux2 : (1 : ℕ) ≤ r₀)
      (_hcoarse : ∀ (k N : ℤ), |k| ≤ (1 : ℤ) → (2 : ℤ) ≤ N → ∀ (p : Vertex (1 : ℕ)), corInStrip k
          (0 : ℤ) N p → ∀ (r : ℕ), r₀ ≤ r → MeasurableSet {ω : Config (1 : ℕ) | corCoarse μ k N ε
          C₀ K₀ ω p r} ∧ (P : Set (Config (1 : ℕ)) → ℝ≥0∞) {ω : Config (1 : ℕ) | ¬corCoarse μ k N
          ε C₀ K₀ ω p r} ≤ ENNReal.ofReal (Bc * Real.exp (-(cc * (↑r : ℝ))))) (K : ℕ) (K' : ℕ)
      (U : ℝ) (aMax : ℝ) (Ca : ℝ) (Da : ℝ) (M : ℝ) (Cb : ℝ) (cb : ℝ) (Db : ℝ) (_hCa : (2 : ℝ) ≤ Ca)
      (_hDa : (1 : ℝ) ≤ Da) (_hCb : (2 : ℝ) ≤ Cb) (_hcb : (0 : ℝ) < cb) (_hDb : (1 : ℝ) ≤ Db)
      (_hactivation : ∀ (k N : ℤ), |k| ≤ (1 : ℤ) → (2 : ℤ) ≤ N → ∀ (S T : Finset ℤ) (G H f : ℤ →
          ℝ), corOrderedOffers S T G H (corVertical μ k - κ) → (∀ (x y : ℤ), |f x - f y| ≤
          (corVertical μ k - κ) * |(↑x : ℝ) - (↑y : ℝ)|) → ∀ (b L h : ℝ) (R : ℕ), (0 : ℝ) < b → b
          ≤ (1 : ℝ) → (2 : ℝ) ≤ L → Ca * (L / b) ^ Da ≤ h →
          have ℓ := ⌈L * h⌉₊;
          Ca * (↑ℓ : ℝ) ≤ (↑R : ℝ) → (∀ (z : { z : Vertex (1 : ℕ) // z ≠ (0 : Vertex (1 : ℕ)) }),
          corRadius k (↑z : Vertex (1 : ℕ)) = ℓ → ∃ a ∈ Ioo (0 : ℝ) aMax, corRate P μ k z a = (↑(b
          * h / (↑ℓ : ℝ)) : EReal) ∧ ∀ (s t : ℝ), (0 : ℝ) ≤ s → s ≤ t → t ≤ a → corRate P μ k z t
          ≤ corRate P μ k z s + (↑(b / ((100 : ℝ) * M) * (t - s)) : EReal)) → ∀ᵐ (ω : Config (1 :
          ℕ)) ∂P, ∀ (c : ℝ) (p : Vertex (1 : ℕ)), corContact k N S T G H f h c ω p →
          corRegularAbove μ k N ε C₀ K₀ ω p R → (4 : ℤ) * (↑R : ℤ) ≤ N - corColumn k p →
          ¬corBadChain P μ k N p R (K * ℓ) (K' * ℓ) h (U * h) ω → ∃ x ∈ corBox k p ((2 : ℕ) * R),
          ∃ (saving : ℝ), (0 : ℝ) < saving ∧ ENNReal.ofReal (Real.exp (-((6 / 5 : ℝ) * b * h))) ≤
          (P : Set (Config (1 : ℕ)) → ℝ≥0∞) {ξ : Config (1 : ℕ) | corActivated k N S T G H f h c
          saving (Ca * (↑ℓ : ℝ)) (Ca * h) (Ca * (↑R : ℝ)) p ω (corRefill (corFillEdges k N x (K *
          ℓ)) ω ξ)})
      (_hchain : ∀ (k N : ℤ), |k| ≤ (1 : ℤ) → ∀ (L h : ℝ), (2 : ℝ) ≤ L → Cb * L ^ Db ≤ h →
          have ℓ := ⌈L * h⌉₊;
          (10 : ℤ) * (↑ℓ : ℤ) ≤ N → ∀ (p : Vertex (1 : ℕ)) (R : ℕ), (100 : ℕ) * ℓ ≤ R →
          have A := {ω : Config (1 : ℕ) | corBadChain P μ k N p R (K * ℓ) (K' * ℓ) h (U * h) ω};
          MeasurableSet A ∧ (∀ (ω ξ : Config (1 : ℕ)), (∀ e ∈ corInternalEdges (corBox k p ((K' +
          (2 : ℕ)) * R)), ω e = ξ e) → (ω ∈ A ↔ ξ ∈ A)) ∧ (P : Set (Config (1 : ℕ)) → ℝ≥0∞) A ≤
          ENNReal.ofReal (Cb * Real.exp (-(cb * (↑R : ℝ) / L ^ Db)))),
    let Ke : ℕ := max K₀ (K' + (2 : ℕ))
    ∀ (Ce : ℝ) (re : ℕ) (_hCe : (1 : ℝ) ≤ Ce) (_aux3 : (1 : ℕ) ≤ re)
      (_herase : ∀ (k N : ℤ), |k| ≤ (1 : ℤ) → (2 : ℤ) ≤ N → ∀ (S T : Finset ℤ) (G H f : ℤ → ℝ),
          corOrderedOffers S T G H (corVertical μ k - κ) → (∀ (x y : ℤ), |f x - f y| ≤
          (corVertical μ k - κ) * |(↑x : ℝ) - (↑y : ℝ)|) → ∀ (j : ℕ) (h : ℝ),
          have r := (2 : ℕ) ^ j;
          re ≤ r → (1 : ℝ) ≤ h → h ≤ (↑r : ℝ) → ∀ (A : Vertex (1 : ℕ) → Set (Config (1 : ℕ))) (δ :
          ℝ≥0∞), (∀ (p : Vertex (1 : ℕ)), MeasurableSet (A p)) → (∀ (p : Vertex (1 : ℕ)) (ω ω' :
          Config (1 : ℕ)), (∀ e ∈ corInternalEdges (corBox k p (Ke * r)), ω e = ω' e) → (ω ∈ A p ↔
          ω' ∈ A p)) → (∀ (p : Vertex (1 : ℕ)), (P : Set (Config (1 : ℕ)) → ℝ≥0∞) (A p) ≤ δ) → ∫⁻
          (c : ℝ), ∑' (p : Vertex (1 : ℕ)), (P : Set (Config (1 : ℕ)) → ℝ≥0∞) {ω : Config (1 : ℕ)
          | corContact k N S T G H f h c ω p ∧ corRegularAbove μ k N ε C₀ K₀ ω p ((2 : ℕ) * r) ∧ ω
          ∈ A p} ≤ ENNReal.ofReal Ce * δ * ((↑r : ℝ≥0∞) ^ (3 : ℕ) + corContactMass P k N S T G H f
          (Ce * (↑r : ℝ)))) (Cg : ℝ) (_hCg : (0 : ℝ) < Cg)
      (_hgood : ∀ (k N : ℤ), |k| ≤ (1 : ℤ) → (2 : ℤ) ≤ N → ∀ (S T : Finset ℤ) (G H f : ℤ → ℝ),
          corOrderedOffers S T G H (corVertical μ k - κ) → (∀ (x y : ℤ), |f x - f y| ≤
          (corVertical μ k - κ) * |(↑x : ℝ) - (↑y : ℝ)|) → ∀ (h s : ℝ) (ℓ R : ℕ), (1 : ℝ) ≤ h → h
          ≤ (↑ℓ : ℝ) → ℓ ≤ R → ∀ (V : Vertex (1 : ℕ) → Set (ℝ × Config (1 : ℕ))), (∀ (p : Vertex
          (1 : ℕ)), MeasurableSet (V p)) → (∀ᵐ (ω : Config (1 : ℕ)) ∂P, ∀ (c : ℝ) (p : Vertex (1 :
          ℕ)), (c, ω) ∈ V p → corContact k N S T G H f h c ω p ∧ corRegularAbove μ k N ε C₀ K₀ ω p
          R ∧ ∃ x ∈ corBox k p ((2 : ℕ) * R), ∃ (saving : ℝ), (0 : ℝ) < saving ∧ ENNReal.ofReal
          (Real.exp (-s)) ≤ (P : Set (Config (1 : ℕ)) → ℝ≥0∞) {ξ : Config (1 : ℕ) | corActivated k
          N S T G H f h c saving (Ca * (↑ℓ : ℝ)) (Ca * h) (Ca * (↑R : ℝ)) p ω (corRefill
          (corFillEdges k N x (K * ℓ)) ω ξ)}) → ∫⁻ (c : ℝ), ∑' (p : Vertex (1 : ℕ)), (P : Set
          (Config (1 : ℕ)) → ℝ≥0∞) {ω : Config (1 : ℕ) | (c, ω) ∈ V p} ≤ ENNReal.ofReal (Cg * (↑R
          : ℝ) ^ (6 : ℕ) * Real.exp s)) (Ct : ℝ) (_hCt : (0 : ℝ) < Ct)
      (_hterm : ∀ (k N : ℤ), |k| ≤ (1 : ℤ) → (2 : ℤ) ≤ N → ∀ (S T : Finset ℤ) (G H f : ℤ → ℝ),
          corOrderedOffers S T G H (corVertical μ k - κ) → (∀ (x y : ℤ), |f x - f y| ≤
          (corVertical μ k - κ) * |(↑x : ℝ) - (↑y : ℝ)|) → ∀ (h : ℝ) (R : ℕ), (1 : ℝ) ≤ h → h ≤
          (↑R : ℝ) → ∫⁻ (c : ℝ), ∑' (p : Vertex (1 : ℕ)), (P : Set (Config (1 : ℕ)) → ℝ≥0∞) {ω :
          Config (1 : ℕ) | corContact k N S T G H f h c ω p ∧ corRegularAbove μ k N ε C₀ K₀ ω p R
          ∧ N - corColumn k p ≤ (4 : ℤ) * (↑R : ℤ)} ≤ ENNReal.ofReal (Ct * h * (↑R : ℝ) ^ (2 :
          ℕ))),
    let C : ℝ := (100 : ℝ) + Ca + Cb + Ce + Cg + Ct + Ce * Bc + Ce * Cb + (↑r₀ : ℝ) + (↑re : ℝ)
    let D : ℝ := max Da Db
    let c₀ : ℝ := min cc cb
    ∀
      (_hC : (100 : ℝ) ≤ (100 : ℝ) + Ca + Cb + Ce + Cg + Ct + Ce * Bc + Ce * Cb + (↑r₀ : ℝ) + (↑re
          : ℝ))
      (_hCaC : Ca ≤ (100 : ℝ) + Ca + Cb + Ce + Cg + Ct + Ce * Bc + Ce * Cb + (↑r₀ : ℝ) + (↑re : ℝ))
      (_hCbC : Cb ≤ (100 : ℝ) + Ca + Cb + Ce + Cg + Ct + Ce * Bc + Ce * Cb + (↑r₀ : ℝ) + (↑re : ℝ))
      (_hCeC : Ce ≤ (100 : ℝ) + Ca + Cb + Ce + Cg + Ct + Ce * Bc + Ce * Cb + (↑r₀ : ℝ) + (↑re :
          ℝ))
      (_hCc : Ce * Bc ≤ (100 : ℝ) + Ca + Cb + Ce + Cg + Ct + Ce * Bc + Ce * Cb + (↑r₀ : ℝ) + (↑re
          : ℝ))
      (_hCbc : Ce * Cb ≤ (100 : ℝ) + Ca + Cb + Ce + Cg + Ct + Ce * Bc + Ce * Cb + (↑r₀ : ℝ) + (↑re
          : ℝ))
      (_hCgt : Cg + Ct ≤ (100 : ℝ) + Ca + Cb + Ce + Cg + Ct + Ce * Bc + Ce * Cb + (↑r₀ : ℝ) + (↑re
          : ℝ))
      (_hr₀ : (↑r₀ : ℝ) ≤ (100 : ℝ) + Ca + Cb + Ce + Cg + Ct + Ce * Bc + Ce * Cb + (↑r₀ : ℝ) + (↑re
          : ℝ))
      (_hre : (↑re : ℝ) ≤ (100 : ℝ) + Ca + Cb + Ce + Cg + Ct + Ce * Bc + Ce * Cb + (↑r₀ : ℝ) + (↑re
          : ℝ)) (k : ℤ) (N : ℤ) (_hk : |k| ≤ (1 : ℤ)) (_hN : (2 : ℤ) ≤ N) (S : Finset ℤ)
      (T : Finset ℤ) (G : ℤ → ℝ) (H : ℤ → ℝ) (f : ℤ → ℝ)
      (_hST : corOrderedOffers S T G H (corVertical μ k - κ))
      (_hf : ∀ (x y : ℤ), |f x - f y| ≤ (corVertical μ k - κ) * |(↑x : ℝ) - (↑y : ℝ)|) (b : ℝ)
      (L : ℝ) (h : ℝ) (j : ℕ) (_hb : (0 : ℝ) < b) (_hb₁ : b ≤ (1 : ℝ)) (_hL : (2 : ℝ) ≤ L)
      (_hh : C * (L / b) ^ D ≤ h) (_hR : C * (↑⌈L * h⌉₊ : ℝ) ≤ (↑((2 : ℕ) ^ j) : ℝ))
      (_hw : ∀ (z : { z : Vertex (1 : ℕ) // z ≠ (0 : Vertex (1 : ℕ)) }), corRadius k (↑z : Vertex
          (1 : ℕ)) = ⌈L * h⌉₊ → ∃ a ∈ Ioo (0 : ℝ) aMax, corRate P μ k z a = (↑(b * h / (↑⌈L * h⌉₊
          : ℝ)) : EReal) ∧ ∀ (s t : ℝ), (0 : ℝ) ≤ s → s ≤ t → t ≤ a → corRate P μ k z t ≤ corRate
          P μ k z s + (↑(b / ((100 : ℝ) * M) * (t - s)) : EReal)),
    let R : ℕ := (2 : ℕ) ^ j
    let ℓ : ℕ := ⌈L * h⌉₊
    let _s : ℝ := (6 / 5 : ℝ) * b * h
    ∀ (_hL₁ : (1 : ℝ) ≤ L) (_hLb : L ≤ L / b) (_hbase : (1 : ℝ) ≤ L / b)
      (_hpow : (1 : ℝ) ≤ (L / b) ^ D) (_hh₁ : (1 : ℝ) ≤ h) (_hhℓ : h ≤ (↑ℓ : ℝ))
      (_hℓ₁ : (1 : ℝ) ≤ (↑ℓ : ℝ)) (_hℓR : ℓ ≤ R) (_hhR : h ≤ (↑R : ℝ)) (_hR₁ : (1 : ℝ) ≤ (↑R : ℝ))
      (_hR₀ : r₀ ≤ R) (_heR : re ≤ R) (_h100 : (100 : ℕ) * ℓ ≤ R) (_hha : Ca * (L / b) ^ Da ≤ h)
      (_hhb : Cb * L ^ Db ≤ h)
      (_hA : ∀ᵐ (ω : Config (1 : ℕ)) ∂P, ∀ (c : ℝ) (p : Vertex (1 : ℕ)), corContact k N S T G H f
          h c ω p → corRegularAbove μ k N ε C₀ K₀ ω p R → (4 : ℤ) * (↑R : ℤ) ≤ N - corColumn k p →
          ¬corBadChain P μ k N p R (K * ⌈L * h⌉₊) (K' * ⌈L * h⌉₊) h (U * h) ω → ∃ x ∈ corBox k p
          ((2 : ℕ) * R), ∃ (saving : ℝ), (0 : ℝ) < saving ∧ ENNReal.ofReal (Real.exp (-((6 / 5 :
          ℝ) * b * h))) ≤ (P : Set (Config (1 : ℕ)) → ℝ≥0∞) {ξ : Config (1 : ℕ) | corActivated k N
          S T G H f h c saving (Ca * (↑⌈L * h⌉₊ : ℝ)) (Ca * h) (Ca * (↑R : ℝ)) p ω (corRefill
          (corFillEdges k N x (K * ⌈L * h⌉₊)) ω ξ)}),
    let Bad : Vertex (1 : ℕ) → Set (Config (1 : ℕ)) := fun (p : Vertex (1 : ℕ)) ↦ {ω : Config (1 :
        ℕ) | corInStrip k (0 : ℤ) N p ∧ (4 : ℤ) * (↑R : ℤ) ≤ N - corColumn k p ∧ corBadChain P μ k
        N p R (K * ℓ) (K' * ℓ) h (U * h) ω}
    let Fail : ℕ → Vertex (1 : ℕ) → Set (Config (1 : ℕ)) := fun (i : ℕ) (p : Vertex (1 : ℕ)) ↦ {ω
        : Config (1 : ℕ) | corInStrip k (0 : ℤ) N p ∧ ¬corCoarse μ k N ε C₀ K₀ ω p ((2 : ℕ) ^ (j +
        i))}
    ∀
      (_hBad : ∀ (p : Vertex (1 : ℕ)), MeasurableSet (Bad p) ∧ (∀ (ω ξ : Config (1 : ℕ)), (∀ e ∈
          corInternalEdges (corBox k p (Ke * R)), ω e = ξ e) → (ω ∈ Bad p ↔ ξ ∈ Bad p)) ∧ (P : Set
          (Config (1 : ℕ)) → ℝ≥0∞) (Bad p) ≤ ENNReal.ofReal (Cb * Real.exp (-(cb * (↑R : ℝ) / L ^
          Db))))
      (_hFail : ∀ (i : ℕ) (p : Vertex (1 : ℕ)), MeasurableSet (Fail i p) ∧ (∀ (ω ξ : Config (1 :
          ℕ)), (∀ e ∈ corInternalEdges (corBox k p (Ke * (2 : ℕ) ^ (j + i))), ω e = ξ e) → (ω ∈
          Fail i p ↔ ξ ∈ Fail i p)) ∧ (P : Set (Config (1 : ℕ)) → ℝ≥0∞) (Fail i p) ≤
          ENNReal.ofReal (Bc * Real.exp (-(cc * (↑((2 : ℕ) ^ (j + i)) : ℝ))))),
    let E₁ : Vertex (1 : ℕ) → Set (ℝ × Config (1 : ℕ)) := fun (p : Vertex (1 : ℕ)) ↦ {z : ℝ ×
        Config (1 : ℕ) | corContact k N S T G H f h z.1 z.2 p ∧ corRegularAbove μ k N ε C₀ K₀ z.2
        p R ∧ (4 : ℤ) * (↑R : ℤ) ≤ N - corColumn k p ∧ z.2 ∉ Bad p}
    let E₂ : Vertex (1 : ℕ) → Set (ℝ × Config (1 : ℕ)) := fun (p : Vertex (1 : ℕ)) ↦ {z : ℝ ×
        Config (1 : ℕ) | corContact k N S T G H f h z.1 z.2 p ∧ corRegularAbove μ k N ε C₀ K₀ z.2
        p R ∧ N - corColumn k p ≤ (4 : ℤ) * (↑R : ℤ)}
    let E₃ : Vertex (1 : ℕ) → Set (ℝ × Config (1 : ℕ)) := fun (p : Vertex (1 : ℕ)) ↦ {z : ℝ ×
        Config (1 : ℕ) | corContact k N S T G H f h z.1 z.2 p ∧ corRegularAbove μ k N ε C₀ K₀ z.2
        p ((2 : ℕ) * R) ∧ z.2 ∈ Bad p}
    let E₄ : ℕ → Vertex (1 : ℕ) → Set (ℝ × Config (1 : ℕ)) := fun (i : ℕ) (p : Vertex (1 : ℕ)) ↦
        {z : ℝ × Config (1 : ℕ) | corContact k N S T G H f h z.1 z.2 p ∧ corRegularAbove μ k N ε
        C₀ K₀ z.2 p ((2 : ℕ) * (2 : ℕ) ^ (j + i)) ∧ z.2 ∈ Fail i p}
    ∀ (_hm₁ : ∀ (p : Vertex (1 : ℕ)), MeasurableSet (E₁ p))
      (_hm₂ : ∀ (p : Vertex (1 : ℕ)), MeasurableSet (E₂ p))
      (_hm₃ : ∀ (p : Vertex (1 : ℕ)), MeasurableSet (E₃ p))
      (_hm₄ : ∀ (i : ℕ) (p : Vertex (1 : ℕ)), MeasurableSet (E₄ i p)),
    corContactMass P k N S T G H f h ≤ ENNReal.ofReal (C * (↑((2 : ℕ) ^ j) : ℝ) ^ (6 : ℕ) *
        Real.exp ((6 / 5 : ℝ) * b * h)) + ENNReal.ofReal (C * Real.exp (-(c₀ * (↑((2 : ℕ) ^ j) :
        ℝ) / L ^ D))) * ((↑((2 : ℕ) ^ j) : ℝ≥0∞) ^ (3 : ℕ) + corContactMass P k N S T G H f (C *
        (↑((2 : ℕ) ^ j) : ℝ))) + ∑' (i : ℕ), ENNReal.ofReal (C * Real.exp (-(c₀ * (2 : ℝ) ^ (j +
        i)))) * (((2 : ℝ≥0∞) ^ (j + i)) ^ (3 : ℕ) + corContactMass P k N S T G H f (C * (2 : ℝ) ^
        (j + i))) := by
  intro a εa εe ε Bc cc C₀ K₀ r₀ hBc hcc _ hcoarse K K' U aMax Ca Da M Cb cb Db hCa hDa hCb hcb
    hDb hactivation hchain Ke Ce re hCe _ herase Cg hCg hgood Ct hCt hterm C D c₀ hC hCaC hCbC
      hCeC hCc hCbc hCgt hr₀ hre k N hk hN S T G H f hST hf b L h j hb hb₁ hL hh hR hw R ℓ s hL₁
        hLb hbase hpow hh₁ hhℓ hℓ₁ hℓR hhR hR₁ hR₀ heR h100 hha hhb hA Bad Fail hBad hFail E₁ E₂
          E₃ E₄ hm₁ hm₂ hm₃ hm₄
  have hpartition := corCount_lintegral_cover_le (P := P) (k := k) (N := N) (S := S) (T := T)
    (G := G) (H := H) (f := f) (h := h) E₁ E₂ E₃ E₄ hm₁ hm₂ hm₃ hm₄ (by
      filter_upwards [corCount_ae_largest_failure hBc.le hcc
        (fun p hp r hr => (hcoarse k N hk hN p hp r hr).2)] with ω hω c p hp
      rcases hω p hp.1 j with hreg | ⟨i, hfail, hreg⟩
      · by_cases hnear : N - corColumn k p ≤ 4 * (R : ℤ)
        · exact Or.inr (Or.inl ⟨hp, hreg, hnear⟩)
        have hfar : 4 * (R : ℤ) ≤ N - corColumn k p := le_of_lt (lt_of_not_ge hnear)
        by_cases hbad : ω ∈ Bad p
        · exact Or.inr (Or.inr (Or.inl ⟨hp, fun t ht => hreg t (by omega), hbad⟩))
        · exact Or.inl ⟨hp, hreg, hfar, hbad⟩
      · exact Or.inr (Or.inr (Or.inr ⟨i, hp, hreg, hp.1, hfail⟩)))
  have hg := hgood k N hk hN S T G H f hST hf h s ℓ R hh₁ hhℓ hℓR E₁ hm₁ (by
    filter_upwards [hA] with ω hAω c p hw
    obtain ⟨hp, hreg, hfar, hb⟩ := hw
    exact ⟨hp, hreg, hAω c p hp hreg hfar (fun hc => hb ⟨hp.1, hfar, hc⟩)⟩)
  have ht := hterm k N hk hN S T G H f hST hf h R hh₁ hhR
  have he₃ := herase k N hk hN S T G H f hST hf j h heR hh₁ hhR Bad _
    (fun p => (hBad p).1) (fun p => (hBad p).2.1) (fun p => (hBad p).2.2)
  have he₄ (i : ℕ) :=
    herase k N hk hN S T G H f hST hf (j + i) h
      (heR.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right j i))) hh₁
      (hhR.trans (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) (Nat.le_add_right j i)))) (Fail
        i) _
      (fun p => (hFail i p).1) (fun p => (hFail i p).2.1) (fun p => (hFail i p).2.2)
  refine hpartition.trans (add_le_add (add_le_add ?_ ?_) (tsum_le_tsum (fun i => ?_)))
  · exact (add_le_add hg ht).trans (corCount_absorb_terminal hCg.le hCt.le hCgt
      (by positivity) hhR hR₁ (show 0 ≤ s by dsimp only [s]; positivity))
  · refine he₃.trans (mul_le_mul' (corCount_ofReal_exponential_factor_le (by positivity)
      (by positivity) hCbc ?_) (add_le_add le_rfl ?_))
    · have hLp := Real.rpow_le_rpow_of_exponent_le hL₁ (le_max_right Da Db)
      have hd : 0 < L ^ Db := Real.rpow_pos_of_pos (by positivity) _
      have hden : 0 < L ^ D := Real.rpow_pos_of_pos (by positivity) _
      apply neg_le_neg
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right cc cb)
        (Nat.cast_nonneg R)) hden.le).trans (div_le_div_of_nonneg_left (by positivity) hd hLp)
    · exact corContactMass_mono P k N S T G H f (mul_le_mul_of_nonneg_right hCeC (Nat.cast_nonneg
      R))
  · have hh₄ := he₄ i
    push_cast at hh₄
    refine hh₄.trans (mul_le_mul' (corCount_ofReal_exponential_factor_le (by positivity)
      hBc.le hCc ?_) (add_le_add le_rfl ?_))
    · exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left cc cb) (by positivity))
    · exact corContactMass_mono P k N S T G H f (mul_le_mul_of_nonneg_right hCeC (by positivity))

/-- The proof of `corContactMass_le_recurrence_of_rate_witness_of_inputs`, stated with names for
its long hypotheses and its conclusion. -/
private theorem corContactMass_le_recurrence_of_rate_witness_of_inputs_core
    (h_ae_cor_exists_activation_with_badChain_tail : AeCorExistsActivationWithBadChainTailInput)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1))
    (hgap : ∃ c : ℝ, 0 < c ∧ ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
      ∀ μ : PtNorm 1, IsTimeConstant P μ → ∀ a b : ℝ,
        ((minWeight F : ℝ) + c) * (|a| + |b|) ≤ μ.val (pt2 a b)) (P : Measure (Config 1))
    [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ) :
    CorContactMassLeRecurrenceOfRateWitnessOfInputsConclusion P μ κ := by
  unfold CorContactMassLeRecurrenceOfRateWitnessOfInputsConclusion
  classical
  obtain ⟨l, _, hl, _, hnorm⟩ := CurvatureVariance.Infra.FPP.PtNorm.exists_bounds μ
  let a := l / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hμa (k : ℤ) (hk : |k| ≤ 1) (z : Vertex 1) : a * corRadius k z ≤ μ.val (point z) := by
    have H := mul_le_mul_of_nonneg_left (corErase_radius_le_norm hk z) ha.le
    refine H.trans ?_
    dsimp only [a]
    rw [show l / 2 * (2 * ‖point z‖) = l * ‖point z‖ by ring]
    exact (hnorm (point z)).1
  obtain ⟨εa, hεa, hactivation⟩ :=
    h_ae_cor_exists_activation_with_badChain_tail F hexp hzero hgap P hP μ hμ κ hκ
  obtain ⟨εe, hεe, herase⟩ := cor_lintegral_erase_le F hexp hzero P hP μ hμ κ hκ
  let ε := min (min εa εe) (min (a / 4) (κ / 4))
  have hε : 0 < ε := lt_min (lt_min hεa hεe) (lt_min (by positivity) (by positivity))
  have hεa' : ε ≤ εa := (min_le_left _ _).trans (min_le_left _ _)
  have hεe' : ε ≤ εe := (min_le_left _ _).trans (min_le_right _ _)
  have hεnorm : 2 * ε ≤ a / 2 := by
    linarith only [(min_le_right (min εa εe) (min (a / 4) (κ / 4))).trans (min_le_left _ _)]
  have hεκ : 2 * ε ≤ κ / 2 := by
    linarith only [(min_le_right (min εa εe) (min (a / 4) (κ / 4))).trans (min_le_right _ _)]
  obtain ⟨Bc, cc, C₀, K₀, r₀, hBc, hcc, hC₀, hK₀, _, hcoarse⟩ :=
    corCoarse_measure_compl_le F hexp hzero P hP μ hμ ε hε
  obtain ⟨K, K', U, aMax, Ca, Da, M, Cb, cb, Db, _, _, _, haMax, hCa, hDa, hM, hCb, hcb, hDb,
    hactivation, hchain⟩ := hactivation ε C₀ hε hεa' hC₀ K₀ hK₀
  let Ke := max K₀ (K' + 2)
  have hKe : 1 ≤ Ke := (by omega : 1 ≤ K₀).trans (le_max_left _ _)
  obtain ⟨Ce, re, hCe, _, herase⟩ := herase ε C₀ hε hεe' hC₀ K₀ Ke hK₀ hKe
  let C₂ := Ca + 1 + 10 * (2 * Ca + 2)
  obtain ⟨W, hW⟩ := exists_nat_gt ((C₂ + Ca) / (a / 2))
  let C₃ := max 1 W
  have hbox : C₂ + Ca ≤ a / 2 * C₃ := by
    have hm : (W : ℝ) ≤ C₃ := Nat.cast_le.mpr (le_max_right _ _)
    linarith only [(div_lt_iff₀ (show 0 < a / 2 by positivity)).mp hW,
      mul_le_mul_of_nonneg_left hm (show 0 ≤ a / 2 by positivity)]
  obtain ⟨Cg, hCg, hgood⟩ := corCount_lintegral_activated_le F hexp hzero P hP μ hμ κ hκ ε C₀
    a Ca C₂ K₀ K C₃ hK₀ hC₀.le hε.le ha hεnorm hμa hCa le_rfl (le_max_left _ _) hbox
  obtain ⟨Ct, hCt, hterm⟩ := corCount_lintegral_terminal_le F hexp hzero P hP μ hμ κ hκ
    ε C₀ K₀ hε.le hεκ hC₀.le hK₀
  let C := 100 + Ca + Cb + Ce + Cg + Ct + Ce * Bc + Ce * Cb + (r₀ : ℝ) + (re : ℝ)
  let D := max Da Db
  let c₀ := min cc cb
  obtain ⟨hC, hCaC, hCbC, hCeC, hCc, hCbc, hCgt, hr₀, hre⟩ :=
    corCount_constant_bounds r₀ re (by linarith only [hCa]) (by linarith only [hCb])
      (zero_lt_one.trans_le hCe) hCg hCt hBc
  have hD : 1 ≤ D := hDa.trans (le_max_left _ _)
  refine ⟨aMax, C, c₀, D, M, haMax, by linarith only [hC], lt_min hcc hcb, hD, hM, ?_⟩
  intro k N hk hN S T G H f hST hf b L h j hb hb₁ hL hh
  dsimp only
  intro hR hw
  let R : ℕ := 2 ^ j
  let ℓ : ℕ := ⌈L * h⌉₊
  let s := (6 / 5 : ℝ) * b * h
  have hL₁ : 1 ≤ L := by linarith only [hL]
  have hLb : L ≤ L / b := (le_div_iff₀ hb).mpr (by
    linarith only [mul_le_mul_of_nonneg_left hb₁ (show 0 ≤ L by positivity)])
  have hbase : 1 ≤ L / b := hL₁.trans hLb
  have hpow : 1 ≤ (L / b) ^ D := Real.one_le_rpow hbase (by positivity)
  have hh₁ : 1 ≤ h := by
    have hCp := le_mul_of_one_le_right (show 0 ≤ C by positivity) hpow
    linarith only [hh, hC, hCp]
  have hhℓ : h ≤ (ℓ : ℝ) := (le_mul_of_one_le_left (show 0 ≤ h by positivity) hL₁).trans
    (Nat.le_ceil _)
  have hℓ₁ : 1 ≤ (ℓ : ℝ) := hh₁.trans hhℓ
  have hℓR : ℓ ≤ R := Nat.cast_le.mp ((le_mul_of_one_le_left (Nat.cast_nonneg ℓ)
    (show 1 ≤ C by linarith only [hC])).trans hR)
  have hhR : h ≤ (R : ℝ) := hhℓ.trans (Nat.cast_le.mpr hℓR)
  have hR₁ : 1 ≤ (R : ℝ) := hh₁.trans hhR
  have hR₀ : r₀ ≤ R := Nat.cast_le.mp (hr₀.trans
    ((le_mul_of_one_le_right (show 0 ≤ C by positivity) hℓ₁).trans hR))
  have heR : re ≤ R := Nat.cast_le.mp (hre.trans
    ((le_mul_of_one_le_right (show 0 ≤ C by positivity) hℓ₁).trans hR))
  have h100 : 100 * ℓ ≤ R := by
    exact_mod_cast (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg (α := ℝ) ℓ)).trans hR
  have hha : Ca * (L / b) ^ Da ≤ h := by
    exact (mul_le_mul hCaC (Real.rpow_le_rpow_of_exponent_le hbase (le_max_left _ _))
      (Real.rpow_nonneg (by positivity) _) (by positivity)).trans hh
  have hhb : Cb * L ^ Db ≤ h := by
    exact (mul_le_mul hCbC ((Real.rpow_le_rpow (by positivity) hLb (by positivity : 0 ≤ Db)).trans
      (Real.rpow_le_rpow_of_exponent_le hbase (le_max_right _ _))) (by positivity) (by
        positivity)).trans hh
  have hA := hactivation k N hk hN S T G H f hST hf b L h R hb hb₁ hL hha
    ((mul_le_mul_of_nonneg_right hCaC (Nat.cast_nonneg ℓ)).trans hR) hw
  let Bad (p : Vertex 1) : Set (Config 1) :=
    {ω | corInStrip k 0 N p ∧ 4 * (R : ℤ) ≤ N - corColumn k p ∧
      corBadChain P μ k N p R (K * ℓ) (K' * ℓ) h (U * h) ω}
  let Fail (i : ℕ) (p : Vertex 1) : Set (Config 1) :=
    {ω | corInStrip k 0 N p ∧ ¬corCoarse μ k N ε C₀ K₀ ω p (2 ^ (j + i))}
  have hBad (p : Vertex 1) :
      MeasurableSet (Bad p) ∧
      (∀ ω ξ : Config 1, (∀ e ∈ corInternalEdges (corBox k p (Ke * R)), ω e = ξ e) →
        (ω ∈ Bad p ↔ ξ ∈ Bad p)) ∧
      P (Bad p) ≤ ENNReal.ofReal (Cb * Real.exp (-(cb * R / L ^ Db))) := by
    by_cases hp : corInStrip k 0 N p ∧ 4 * (R : ℤ) ≤ N - corColumn k p
    · have hlong : 10 * (ℓ : ℤ) ≤ N := by
        have hcol : 0 ≤ corColumn k p := hp.1.1
        have hcast : 100 * (ℓ : ℤ) ≤ R := by exact_mod_cast h100
        omega
      obtain ⟨hm, hl, ht⟩ := hchain k N hk L h hL hhb hlong p R h100
      refine ⟨?_, ?_, ?_⟩
      · simpa only [Bad, hp.1, hp.2, true_and] using hm
      · intro ω ξ he
        have he' : ∀ e ∈ corInternalEdges (corBox k p ((K' + 2) * R)), ω e = ξ e :=
          fun e hm => he e (fun y hy =>
            (corCoarse_box_mono (Nat.mul_le_mul_right _ (le_max_right _ _))) (hm y hy))
        simpa only [Bad, mem_ofPred_eq, hp.1, hp.2, true_and] using hl ω ξ he'
      · simpa only [Bad, hp.1, hp.2, true_and] using ht
    · have he : Bad p = ∅ := by ext ω; exact iff_false_intro fun hw => hp ⟨hw.1, hw.2.1⟩
      simp only [he, MeasurableSet.empty, mem_empty_iff_false, iff_self, implies_true,
        measure_empty,
        zero_le, and_self]
  have hFail (i : ℕ) (p : Vertex 1) :
      MeasurableSet (Fail i p) ∧
      (∀ ω ξ : Config 1, (∀ e ∈ corInternalEdges (corBox k p (Ke * 2 ^ (j + i))), ω e = ξ e) →
        (ω ∈ Fail i p ↔ ξ ∈ Fail i p)) ∧
      P (Fail i p) ≤ ENNReal.ofReal (Bc * Real.exp (-(cc * ((2 ^ (j + i) : ℕ) : ℝ)))) := by
    have hrad : R ≤ 2 ^ (j + i) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right j i)
    by_cases hp : corInStrip k 0 N p
    · obtain ⟨hm, ht⟩ := hcoarse k N hk hN p hp _ (hR₀.trans hrad)
      refine ⟨?_, ?_, ?_⟩
      · have hnot : MeasurableSet {ω | ¬corCoarse μ k N ε C₀ K₀ ω p (2 ^ (j + i))} := hm.compl
        simpa only [Fail, hp, true_and] using hnot
      · intro ω ξ he
        have he' : ∀ e ∈ corInternalEdges (corBox k p (K₀ * 2 ^ (j + i))), ω e = ξ e :=
          fun e hm => he e (fun y hy =>
            (corCoarse_box_mono (Nat.mul_le_mul_right _ (le_max_left _ _))) (hm y hy))
        simpa only [Fail, mem_ofPred_eq, hp, true_and] using (corCoarse_congr he').not
      · simpa only [Fail, hp, true_and] using ht
    · have he : Fail i p = ∅ := by ext ω; exact iff_false_intro fun hw => hp hw.1
      simp only [he, MeasurableSet.empty, mem_empty_iff_false, iff_self, implies_true,
        measure_empty,
        zero_le, and_self]
  let E₁ (p : Vertex 1) := {z : ℝ × Config 1 | corContact k N S T G H f h z.1 z.2 p ∧
    corRegularAbove μ k N ε C₀ K₀ z.2 p R ∧ 4 * (R : ℤ) ≤ N - corColumn k p ∧ z.2 ∉ Bad p}
  let E₂ (p : Vertex 1) := {z : ℝ × Config 1 | corContact k N S T G H f h z.1 z.2 p ∧
    corRegularAbove μ k N ε C₀ K₀ z.2 p R ∧ N - corColumn k p ≤ 4 * (R : ℤ)}
  let E₃ (p : Vertex 1) := {z : ℝ × Config 1 | corContact k N S T G H f h z.1 z.2 p ∧
    corRegularAbove μ k N ε C₀ K₀ z.2 p (2 * R) ∧ z.2 ∈ Bad p}
  let E₄ (i : ℕ) (p : Vertex 1) := {z : ℝ × Config 1 | corContact k N S T G H f h z.1 z.2 p ∧
    corRegularAbove μ k N ε C₀ K₀ z.2 p (2 * 2 ^ (j + i)) ∧ z.2 ∈ Fail i p}
  have hm₁ (p : Vertex 1) : MeasurableSet (E₁ p) :=
    corCount_measurable_contact_region k N S T G H f h p
      ((measurableSet_corRegularAbove μ k N ε C₀ K₀ p R).inter
        (measurable_const.setOf.inter (hBad p).1.compl))
  have hm₂ (p : Vertex 1) : MeasurableSet (E₂ p) :=
    corCount_measurable_contact_region k N S T G H f h p
      ((measurableSet_corRegularAbove μ k N ε C₀ K₀ p R).inter measurable_const.setOf)
  have hm₃ (p : Vertex 1) : MeasurableSet (E₃ p) :=
    corCount_measurable_contact_region k N S T G H f h p
      ((measurableSet_corRegularAbove μ k N ε C₀ K₀ p (2 * R)).inter (hBad p).1)
  have hm₄ (i : ℕ) (p : Vertex 1) : MeasurableSet (E₄ i p) :=
    corCount_measurable_contact_region k N S T G H f h p
      ((measurableSet_corRegularAbove μ k N ε C₀ K₀ p (2 * 2 ^ (j + i))).inter (hFail i p).1)
  exact corContactMass_le_recurrence_of_rate_witness_of_inputs_core_part1 P μ κ l εa εe Bc cc C₀
    K₀ r₀ hBc hcc ‹_› hcoarse K K' U aMax Ca Da M Cb cb Db hCa hDa hCb hcb hDb hactivation hchain
    Ce re hCe ‹_› herase Cg hCg hgood Ct hCt hterm hC hCaC hCbC hCeC hCc hCbc hCgt hr₀ hre k N hk
    hN S T G H f hST hf b L h j hb hb₁ hL hh hR hw hL₁ hLb hbase hpow hh₁ hhℓ hℓ₁ hℓR hhR hR₁ hR₀
    heR h100 hha hhb hA hBad hFail hm₁ hm₂ hm₃ hm₄

theorem corContactMass_le_recurrence_of_rate_witness_of_inputs
    (h_ae_cor_exists_activation_with_badChain_tail :
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (_hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1))
      (_hgap : ∃ c : ℝ, 0 < c ∧ ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P
        F →
        ∀ μ : PtNorm 1, IsTimeConstant P μ → ∀ a b : ℝ,
          ((minWeight F : ℝ) + c) * (|a| + |b|) ≤ μ.val (pt2 a b)) (P : Measure (Config 1))
            [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
    (κ : ℝ) (_hκ : 0 < κ),
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (ε C₀ : ℝ), 0 < ε → ε ≤ ε₀ → 0 < C₀ →
    ∀ K₀ : ℕ, 2 ≤ K₀ →
    ∃ (K K' : ℕ) (U aMax C D M Cb cb Db : ℝ),
      10 ≤ K ∧ K < K' ∧ 0 < U ∧ 0 < aMax ∧ 2 ≤ C ∧ 1 ≤ D ∧ 1 ≤ M ∧ 2 ≤ Cb ∧ 0 < cb ∧ 1 ≤ Db ∧
      (∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
        ∀ (S T : Finset ℤ) (G H f : ℤ → ℝ),
          corOrderedOffers S T G H (corVertical μ k - κ) →
          (∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|) →
          ∀ (b L h : ℝ) (R : ℕ), 0 < b → b ≤ 1 → 2 ≤ L → C * (L / b) ^ D ≤ h →
            let ℓ := ⌈L * h⌉₊
            C * ℓ ≤ (R : ℝ) →
            (∀ z : {z : Vertex 1 // z ≠ 0}, corRadius k z.val = ℓ →
              ∃ a ∈ Ioo 0 aMax,
                corRate P μ k z a = ((b * h / ℓ : ℝ) : EReal) ∧
                ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ a →
                  corRate P μ k z t ≤ corRate P μ k z s +
                    ((b / (100 * M) * (t - s) : ℝ) : EReal)) →
            ∀ᵐ ω ∂P, ∀ (c : ℝ) (p : Vertex 1),
              corContact k N S T G H f h c ω p →
              corRegularAbove μ k N ε C₀ K₀ ω p R →
              4 * (R : ℤ) ≤ N - corColumn k p →
              ¬corBadChain P μ k N p R (K * ℓ) (K' * ℓ) h (U * h) ω →
              ∃ x ∈ corBox k p (2 * R), ∃ saving : ℝ, 0 < saving ∧
                ENNReal.ofReal (Real.exp (-((6 / 5 : ℝ) * b * h))) ≤
                  P {ξ | corActivated k N S T G H f h c saving (C * ℓ) (C * h) (C * R) p ω
                    (corRefill (corFillEdges k N x (K * ℓ)) ω ξ)}) ∧
      (∀ (k N : ℤ), |k| ≤ 1 → ∀ (L h : ℝ), 2 ≤ L → Cb * L ^ Db ≤ h →
        let ℓ := ⌈L * h⌉₊
        10 * (ℓ : ℤ) ≤ N → ∀ (p : Vertex 1) (R : ℕ), 100 * ℓ ≤ R →
          let A : Set (Config 1) :=
            {ω | corBadChain P μ k N p R (K * ℓ) (K' * ℓ) h (U * h) ω}
          MeasurableSet A ∧
          (∀ ω ξ : Config 1, (∀ e ∈ corInternalEdges (corBox k p ((K' + 2) * R)),
              ω e = ξ e) → (ω ∈ A ↔ ξ ∈ A)) ∧
          P A ≤ ENNReal.ofReal (Cb * Real.exp (-(cb * R / L ^ Db)))))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1))
    (hgap : ∃ c : ℝ, 0 < c ∧ ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
      ∀ μ : PtNorm 1, IsTimeConstant P μ → ∀ a b : ℝ,
        ((minWeight F : ℝ) + c) * (|a| + |b|) ≤ μ.val (pt2 a b)) (P : Measure (Config 1))
          [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ) :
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
                corContactMass P k N S T G H f (C * (2 : ℝ) ^ (j + i))) :=
  corContactMass_le_recurrence_of_rate_witness_of_inputs_core
    h_ae_cor_exists_activation_with_badChain_tail F hexp hzero hgap P hP μ hμ κ hκ

end FPPLattice
