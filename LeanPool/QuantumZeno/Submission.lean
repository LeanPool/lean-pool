/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.QuantumZeno.Density
public import LeanPool.QuantumZeno.Limit
public import LeanPool.QuantumZeno.Matrix
public import LeanPool.QuantumZeno.Operator
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_zeno_limit.{u_1} :
    ∀ {𝔸 : Type u_1} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
      [NormOneClass 𝔸] (P A : 𝔸),
      IsIdempotentElem P →
        Filter.Tendsto
          (fun (n : ℕ) ↦ (P * NormedSpace.exp (HSMul.hSMul (α := ℝ) (↑n : ℝ)⁻¹ A) * P) ^ n)
          Filter.atTop (nhds (NormedSpace.exp (P * A * P) * P)) :=
  _root_.Zeno.zeno_limit

public theorem problem_norm_zeno_operator_sub_le.{u} :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [CompleteSpace E] [Nontrivial E] (P H : E →L[ℂ] E),
      IsStarProjection P →
        ∀ (t : ℝ) (n : ℕ),
          1 ≤ n →
            ‖(P * NormedSpace.exp ((-(↑(t / (↑n : ℝ)) : ℂ) * Complex.I) • H) * P) ^ n -
                  NormedSpace.exp ((-(↑t : ℂ) * Complex.I) • (P * H * P)) * P‖ ≤
              2 * (|t| * ‖H‖) ^ 2 * Real.exp (|t| * ‖H‖) / (↑n : ℝ) :=
  _root_.Zeno.norm_zeno_operator_sub_le

public theorem problem_tendsto_zeno_operator.{u} :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [CompleteSpace E] [Nontrivial E] (P H : E →L[ℂ] E),
      IsStarProjection P →
        ∀ (t : ℝ),
          Filter.Tendsto
            (fun (n : ℕ) ↦
              (P * NormedSpace.exp ((-(↑(t / (↑n : ℝ)) : ℂ) * Complex.I) • H) * P) ^ n)
            Filter.atTop
            (nhds (NormedSpace.exp ((-(↑t : ℂ) * Complex.I) • (P * H * P)) * P)) :=
  _root_.Zeno.tendsto_zeno_operator

public theorem problem_quantum_zeno.{u_1} :
    ∀ {ι : Type u_1} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ),
      H.IsHermitian →
        ∀ (ψ : ι → ℂ),
          ∑ i : ι, ‖ψ i‖ ^ 2 = 1 →
            ∀ (t : ℝ),
              Filter.Tendsto
                (fun (n : ℕ) ↦
                  ‖Star.star ψ ⬝ᵥ (Zeno.evol H (t / (↑n : ℝ))).mulVec ψ‖ ^ (2 * n))
                Filter.atTop (nhds 1) :=
  _root_.Zeno.quantum_zeno

public theorem problem_tendsto_survival_density.{u_1} :
    ∀ {ι : Type u_1} [Fintype ι] [DecidableEq ι] (P H : Matrix ι ι ℂ),
      P.IsHermitian →
        IsIdempotentElem P →
          H.IsHermitian →
            ∀ (ρ : Matrix ι ι ℂ),
              @Matrix.PosSemidef _ _ _ Complex.partialOrder _ ρ →
                P * ρ * P = ρ →
                  ρ.trace = 1 →
                    ∀ (t : ℝ),
                      (∀ (n : ℕ),
                          LE.le (self :=
                              Preorder.toLE (self :=
                                PartialOrder.toPreorder (self := Complex.partialOrder)))
                              0
                              ((P * Zeno.evol H (t / (↑n : ℝ)) * P) ^ n * ρ *
                                  ((P * Zeno.evol H (t / (↑n : ℝ)) * P) ^
                                      n).conjTranspose).trace ∧
                            LE.le (self :=
                              Preorder.toLE (self :=
                                PartialOrder.toPreorder (self := Complex.partialOrder)))
                              ((P * Zeno.evol H (t / (↑n : ℝ)) * P) ^ n * ρ *
                                  ((P * Zeno.evol H (t / (↑n : ℝ)) * P) ^
                                      n).conjTranspose).trace
                              1) ∧
                        Filter.Tendsto
                          (fun (n : ℕ) ↦
                            ((P * Zeno.evol H (t / (↑n : ℝ)) * P) ^ n * ρ *
                                ((P * Zeno.evol H (t / (↑n : ℝ)) * P) ^
                                    n).conjTranspose).trace)
                          Filter.atTop (nhds 1) :=
  _root_.Zeno.tendsto_survival_density
