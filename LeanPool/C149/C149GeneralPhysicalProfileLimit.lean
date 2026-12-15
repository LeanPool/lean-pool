/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralExactProfileLower
public import LeanPool.C149.C149GeneralZeroProfile

/-! General prescribed-spectrum exact/budget physical profile equality.
For every finite faithful trace-one helper, arbitrary 0<c<1, positive ordered
noise exponents and finite nonnegative input rate, all four original full
coherent physical profiles converge to the literal attained compatible-rate
profile. The requested real input path and actual preparations remain fixed.
The positive-input lower is an actual exactly calibrated faithful path;
the zero-input endpoint uses genuine finite-time domain nonemptiness. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

namespace C149.GeneralPhysicalProfileLimit
open C149.DRE41.FixedOutputUmegaki
open C149.DRE44.PhysicalProfileSupremum C149.DRE44.FaithfulProfileDomain
open C149.GeneralRateProfile C149.GeneralPhysicalProfileUpper
open C149.GeneralExactProfileLower C149.GeneralZeroProfile

variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

/-- All four physical profiles have the same finite literal rate-profile
limit. Quantifying `mode` covers both exact input and input budget; each mode
contains both the full supported and faithfully restricted coherent domain.
There is no optimizer, rate-padding, existence-of-limit or realizability
assumption. The sole tail assumption on the requested path besides its ratio
limit is eventual nonnegativity, needed at the zero-rate endpoint. -/
theorem four_physical_profiles_tendsto
    (τ : Matrix H H ℂ) (hτ : τ.PosDef) (htrace : trace τ = 1)
    (α β : ℝ) (hα : 0 < α) (hαβ : α ≤ β)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (κ K : ℝ) (hκ : 0 < κ) (hK : 0 < K)
    (σ₀ σ₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : SourceNoise c α β κ K σ₀ σ₁)
    (x : ℝ → ℝ) (ξ : ℝ) (hξ : 0 ≤ ξ)
    (hxnonneg : ∀ᶠ T : ℝ in atTop, 0 ≤ x T)
    (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 ξ)) :
    ∀ mode : InputMode,
      Tendsto (fun T => noisyProfile (σ₀ T) (σ₁ T) τ mode (x T)/T)
        atTop (𝓝 (profile τ c α β ξ)) ∧
      Tendsto (fun T => faithfulNoisyProfile (σ₀ T) (σ₁ T) τ mode (x T)/T)
        atTop (𝓝 (profile τ c α β ξ)) := by
  intro mode
  by_cases hz : ξ=0
  · subst ξ
    have hpzero := profile_zero τ c α β hτ.posSemidef hc.le hc1
      hα.le (hα.le.trans hαβ) hαβ
    rw [hpzero]
    exact physical_profiles_tendsto_zero τ hτ htrace α β hα hαβ c hc hc1
      κ K hκ hK σ₀ σ₁ hnoise x hxnonneg hx mode
  · have hξpos : 0 < ξ := lt_of_le_of_ne hξ (Ne.symm hz)
    have hlo := positive_physical_profiles_liminf τ hτ htrace α β hα hαβ
      c hc hc1 κ K hκ hK σ₀ σ₁ hnoise x ξ hξpos hx mode
    have hsup := physical_profile_limsup τ hτ htrace α β hα hαβ
      c hc hc1 κ K hκ hK σ₀ σ₁ hnoise x ξ hξ hx mode
    have hfaith := faithful_profile_limsup τ hτ htrace α β hα hαβ
      c hc hc1 κ K hκ hK σ₀ σ₁ hnoise x ξ hξ hx mode
    exact ⟨EReal.tendsto_coe.mp (tendsto_of_le_liminf_of_limsup_le hlo.2 hsup),
      EReal.tendsto_coe.mp (tendsto_of_le_liminf_of_limsup_le hlo.1 hfaith)⟩

end C149.GeneralPhysicalProfileLimit
