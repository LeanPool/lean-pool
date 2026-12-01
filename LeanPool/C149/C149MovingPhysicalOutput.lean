/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.OutputLogTransfer

/-! C149/C003-B DRE41–44: the uniform crossed-floor comparison applied to
arbitrary moving physical reference blocks. This bridges actual noisy outputs
to the scalar-floored output model. Spectral threshold convergence and Y_G(C)
identification are separate; no raw-rate, optimizer or profile claim is made. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

namespace C149.DRE44.MovingPhysicalOutput
open C149.DRE41.NoisyOutputOrder C149.DRE41.PhysicalOutputLog
variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

omit [Nonempty H] in
private theorem floored_model_posDef
    (V : Matrix (Fin 2) (Fin 2) ℂ) (hV : IsUnit V)
    (A₀ A₁ : Matrix H H ℂ) (hA₀ : A₀.PosSemidef) (hA₁ : A₁.PosSemidef)
    (δ₀ δ₁ : ℝ) (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁) :
    (frame V * C149.DRE41.PhysicalWitness.blockState
      (A₀ + δ₁ • 1) (A₁ + δ₀ • 1) * (frame V)ᴴ).PosDef := by
  have h₀ : (A₀ + δ₁ • (1 : Matrix H H ℂ)).PosDef := by
    simpa only [add_comm] using ((Matrix.PosDef.one (n := H) (R := ℂ)).smul hδ₁).posSemidef_add hA₀
  have h₁ : (A₁ + δ₀ • (1 : Matrix H H ℂ)).PosDef := by
    simpa only [add_comm] using ((Matrix.PosDef.one (n := H) (R := ℂ)).smul hδ₀).posSemidef_add hA₁
  have hb : (C149.DRE41.PhysicalWitness.blockState
      (A₀ + δ₁ • 1) (A₁ + δ₀ • 1)).PosDef := by
    simpa only [C149.DRE41.PhysicalWitness.blockState, C149.PhysicalHS.reference] using
      C149.PhysicalHS.reference_posDef h₀ h₁
  exact (lifted_frame_isUnit V hV).posDef_star_right_conjugate_iff.mpr hb

/-- One pair of constants works for every physical reference pair, including
singular blocks, and for every admissible pair of noncommuting qubit noise
shapes. This is the exact actual-output log step of native (41.7)–(41.8). -/
theorem uniform_physical_noisy_log_error
    (V : Matrix (Fin 2) (Fin 2) ℂ) (hV : IsUnit V)
    (τ : Matrix H H ℂ) {κ K m M : ℝ}
    (hκ : 0 < κ) (hK : 0 < K) (hm : 0 < m) (hM : 0 < M)
    (hfloor : m • (1 : Matrix H H ℂ) ≤ τ)
    (hceil : τ ≤ M • (1 : Matrix H H ℂ)) :
    ∃ L : ℝ, 0 < L ∧ ∃ U : ℝ, 0 < U ∧
      ∀ (A₀ A₁ : Matrix H H ℂ) (σ₀ σ₁ : Matrix (Fin 2) (Fin 2) ℂ)
        (δ₀ δ₁ : ℝ),
      A₀.PosSemidef → A₁.PosSemidef → A₀ + A₁ = τ →
      σ₀.PosSemidef → σ₁.PosSemidef →
      0 < δ₀ → 0 < δ₁ → δ₀ ≤ 1/2 → δ₁ ≤ 1/2 →
      (κ*δ₀) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₀ →
      (κ*δ₁) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₁ →
      ‖σ₀-purePreparation V 0‖ ≤ K*δ₀ →
      ‖σ₁-purePreparation V 1‖ ≤ K*δ₁ →
      ‖CFC.log (preparedOutput σ₀ σ₁ A₀ A₁) - CFC.log
        (frame V * C149.DRE41.PhysicalWitness.blockState
          (A₀ + δ₁ • 1) (A₁ + δ₀ • 1) * (frame V)ᴴ)‖ ≤
          |Real.log L| + |Real.log U| := by
  obtain ⟨L,hL,U,hU,horder⟩ :=
    uniform_crossedFloor hV hκ hK hm hM hfloor hceil
  refine ⟨L,hL,U,hU,?_⟩
  intro A₀ A₁ σ₀ σ₁ δ₀ δ₁ hA₀ hA₁ hmarg hσ₀ hσ₁ hδ₀ hδ₁ hd₀ hd₁ hf₀ hf₁ hn₀ hn₁
  have hp := floored_model_posDef V hV A₀ A₁ hA₀ hA₁ δ₀ δ₁ hδ₀ hδ₁
  have ho := horder A₀ A₁ σ₀ σ₁ δ₀ δ₁ hA₀ hA₁ hmarg hσ₀ hσ₁
    hδ₀.le hδ₁.le hd₀ hd₁ hf₀ hf₁ hn₀ hn₁
  exact log_error_of_order hp hL hU ho.1 ho.2

/-- Along any moving physical reference family, crossed-floor comparison
makes the actual noisy output logarithm asymptotically equal to the moving
scalar-floored model logarithm. No eigenbasis, gap, output limit, or Y_G(C)
is assumed. The noise hypotheses are eventual, as in native (41.N). -/
theorem moving_physical_normalized_log_difference
    (V : Matrix (Fin 2) (Fin 2) ℂ) (hV : IsUnit V)
    (τ : Matrix H H ℂ) {κ K m M : ℝ}
    (hκ : 0 < κ) (hK : 0 < K) (hm : 0 < m) (hM : 0 < M)
    (hfloor : m • (1 : Matrix H H ℂ) ≤ τ)
    (hceil : τ ≤ M • (1 : Matrix H H ℂ))
    (A₀ A₁ : ℝ → Matrix H H ℂ)
    (σ₀ σ₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (δ₀ δ₁ : ℝ → ℝ)
    (hdata : ∀ᶠ T : ℝ in atTop,
      (A₀ T).PosSemidef ∧ (A₁ T).PosSemidef ∧ A₀ T + A₁ T = τ ∧
      (σ₀ T).PosSemidef ∧ (σ₁ T).PosSemidef ∧
      0 < δ₀ T ∧ 0 < δ₁ T ∧ δ₀ T ≤ 1 / 2 ∧ δ₁ T ≤ 1 / 2 ∧
      (κ * δ₀ T) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₀ T ∧
      (κ * δ₁ T) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₁ T ∧
      ‖σ₀ T - purePreparation V 0‖ ≤ K * δ₀ T ∧
      ‖σ₁ T - purePreparation V 1‖ ≤ K * δ₁ T) :
    Tendsto (fun T : ℝ => (-(T⁻¹)) •
      (CFC.log (preparedOutput (σ₀ T) (σ₁ T) (A₀ T) (A₁ T)) -
        CFC.log (frame V * C149.DRE41.PhysicalWitness.blockState
          (A₀ T + δ₁ T • 1) (A₁ T + δ₀ T • 1) * (frame V)ᴴ)))
      atTop (𝓝 0) := by
  let B : ℝ → Matrix (H ⊕ H) (H ⊕ H) ℂ := fun T =>
    frame V * C149.DRE41.PhysicalWitness.blockState
      (A₀ T + δ₁ T • 1) (A₁ T + δ₀ T • 1) * (frame V)ᴴ
  let N : ℝ → Matrix (H ⊕ H) (H ⊕ H) ℂ := fun T =>
    preparedOutput (σ₀ T) (σ₁ T) (A₀ T) (A₁ T)
  obtain ⟨L,hL,U,hU,hpoint⟩ :=
    uniform_crossedFloor hV hκ hK hm hM hfloor hceil
  have hB : ∀ᶠ T : ℝ in atTop, (B T).PosDef := by
    filter_upwards [hdata] with T hd
    rcases hd with ⟨ha₀,ha₁,_,_,_,hd₀,hd₁,_,_,_,_,_,_⟩
    exact floored_model_posDef V hV (A₀ T) (A₁ T) ha₀ ha₁
      (δ₀ T) (δ₁ T) hd₀ hd₁
  have horder : ∀ᶠ T : ℝ in atTop, L • B T ≤ N T ∧ N T ≤ U • B T := by
    filter_upwards [hdata] with T hd
    rcases hd with ⟨ha₀,ha₁,hmarg,hs₀,hs₁,hd₀,hd₁,hd₀hi,hd₁hi,hf₀,hf₁,hn₀,hn₁⟩
    exact hpoint (A₀ T) (A₁ T) (σ₀ T) (σ₁ T) (δ₀ T) (δ₁ T)
      ha₀ ha₁ hmarg hs₀ hs₁ hd₀.le hd₁.le hd₀hi hd₁hi hf₀ hf₁ hn₀ hn₁
  exact normalized_log_difference_tendsto_zero B N hB hL hU horder

end C149.DRE44.MovingPhysicalOutput
