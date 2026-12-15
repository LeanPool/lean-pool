/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Superorthogonality.LeanSuperorthogonality.MainTheorem
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_sqfct_estimate_of_type_iv_superorthogonal.{u_1, u_2} :
    ∀ {α : Type u_1} [MeasurableSpace α] (μ : MeasureTheory.Measure α) {ι : Type u_2}
      {r : ℕ} [Countable ι] [Fact (1 ≤ 2 * (↑r : ENNReal))],
      1 ≤ r →
        ∀ {f : ι → ↥(MeasureTheory.Lp ℂ (2 * (↑r : ENNReal)) μ)},
          Superorthogonal.TypeIVSuperorthogonal μ
              (fun (i : ι) ↦ (↑(↑(f i) : α →ₘ[μ] ℂ) : α → ℂ)) r →
            (∀ᵐ (x : α) ∂μ,
                Summable (α := ℝ) fun (j : ι) ↦ ‖(↑(↑(f j) : α →ₘ[μ] ℂ) : α → ℂ) x‖ ^ 2) →
              MeasureTheory.MemLp
                  (Superorthogonal.sqfct fun (i : ι) ↦ (↑(↑(f i) : α →ₘ[μ] ℂ) : α → ℂ))
                  (2 * (↑r : ENNReal)) μ →
                Summable f ∧
                  ENNReal.ofReal
                      (Norm.norm.{u_1} (E := ↥(MeasureTheory.Lp ℂ (2 * (↑r : ENNReal)) μ))
                        (∑' (j : ι), f j)) ≤
                    Superorthogonal.C r *
                      MeasureTheory.eLpNorm
                        (Superorthogonal.sqfct fun (i : ι) ↦
                          (↑(↑(f i) : α →ₘ[μ] ℂ) : α → ℂ))
                        (2 * (↑r : ENNReal)) μ :=
  _root_.Superorthogonal.sqfct_estimate_of_type_iv_superorthogonal
