/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.ApproximateCalibration
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic.FieldSimp

/-!
# Closing and calibrating the boundary scale factors

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–280;
`coord/PROOF_ROUTE.md`, Section 2, item 5. DAG node: `G11_BoundaryScaleFactors`.

The last boundary factor is one, independently of the recursion at earlier boundaries.
This keeps the physical start and end scales equal. The last multiplier is handled by
the authorized approximate calibration, using continuity only.
-/

@[expose] public section

noncomputable section

namespace Hilbert16

open Filter Set
open scoped Topology

/-- Source §2.4 scale recursion, stopped before the last boundary. The values beyond
the last boundary are also one, solely to make the function total. -/
def boundaryScaleFactors (n : ℕ) (c nu : ℕ → ℝ) (κ : ℕ → ℝ → ℝ) (τ : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => if k + 1 < n then
      κ k τ * (boundaryScaleFactors n c nu κ τ k) ^ nu k / c k else 1

/-- Positivity, continuity and closure of the source's boundary factors.

Source: source §2.4, lines 269–276, and G11 step 5. Induct over the boundaries.
The initial factor is one. Before the last boundary the new factor is the product
of a positive continuous coefficient and a real power of a positive continuous factor,
divided by the positive desired coefficient. These operations preserve positivity and
continuity. At the last boundary, and beyond it, the definition is one. This proof
does not require positive exponents: only the intended application needs that condition.
-/
theorem boundary_scale_factors (n : ℕ) (c nu : ℕ → ℝ) (κ : ℕ → ℝ → ℝ)
    (U : Set ℝ) (hc : ∀ k < n, 0 < c k)
    (hκc : ∀ k < n, ContinuousOn (κ k) U)
    (hκp : ∀ k < n, ∀ τ ∈ U, 0 < κ k τ) :
    let rho := boundaryScaleFactors n c nu κ
    (∀ k, ContinuousOn (fun τ ↦ rho τ k) U) ∧
    (∀ τ ∈ U, ∀ k, 0 < rho τ k) ∧
    (∀ τ, rho τ 0 = 1) ∧ (∀ τ, rho τ n = 1) ∧
    ∀ k, k + 1 < n → ∀ τ,
      rho τ (k + 1) = κ k τ * (rho τ k) ^ nu k / c k := by
  let rho := boundaryScaleFactors n c nu κ
  have hprop : ∀ k, ContinuousOn (fun τ ↦ rho τ k) U ∧ ∀ τ ∈ U, 0 < rho τ k := by
    intro k
    induction k with
    | zero => exact ⟨continuousOn_const, fun _ _ ↦ zero_lt_one⟩
    | succ k ih =>
      by_cases hk : k + 1 < n
      · have hkn : k < n := Nat.lt_trans (Nat.lt_succ_self k) hk
        simp only [rho, boundaryScaleFactors, hk, ↓reduceIte]
        exact ⟨((hκc k hkn).mul
          (ih.1.rpow_const (fun τ hτ ↦ Or.inl (ih.2 τ hτ).ne'))).div_const _,
          fun τ hτ ↦ div_pos (mul_pos (hκp k hkn τ hτ)
            (Real.rpow_pos_of_pos (ih.2 τ hτ) _)) (hc k hkn)⟩
      · simp only [rho, boundaryScaleFactors, hk, ↓reduceIte]
        exact ⟨continuousOn_const, fun _ _ ↦ zero_lt_one⟩
  refine ⟨fun k ↦ (hprop k).1, fun τ hτ k ↦ (hprop k).2 τ hτ,
    fun _ ↦ rfl, ?_, ?_⟩
  · intro τ
    cases n <;> simp [boundaryScaleFactors]
  · intro k hk τ
    simp only [boundaryScaleFactors, hk, ↓reduceIte]

/-- Continuous last-factor calibration for the recursively chosen boundary factors.

Source: source §2.4, lines 274–280, with the repair in `coord/PROOF_ROUTE.md`.
The preceding theorem makes the penultimate factor continuous and positive near zero.
Consequently `K(t)=κ_last(t)*rho_penultimate(t)^(nu_last+t)/c_last` is continuous
and positive there. Apply `approximate_calibration` with the positive penultimate
nominal exponent gamma. Its explicit reciprocal-log parameter tends to zero, and the
last multiplier is exactly `K(tau sigma)/K(0)` on `(0,1)`, hence tends to one.
Shrink one positive sigma interval below one so that tau stays in U and the final
exponent stays positive. The case n=1 uses rho_0=rho_1=1 and the same argument.
-/
theorem calibrated_boundary_factors (n : ℕ) (hn : 0 < n) (c nu : ℕ → ℝ)
    (κ : ℕ → ℝ → ℝ) (U : Set ℝ) (hU : U ∈ 𝓝 (0 : ℝ))
    (hc : ∀ k < n, 0 < c k) (hnu : 0 < nu (n - 1))
    (hκc : ∀ k < n, ContinuousOn (κ k) U)
    (hκp : ∀ k < n, ∀ τ ∈ U, 0 < κ k τ) (gamma : ℝ) (hgamma : 0 < gamma) :
    let rho := boundaryScaleFactors n c nu κ
    let K := fun t ↦ κ (n - 1) t * (rho t (n - 1)) ^ (nu (n - 1) + t) / c (n - 1)
    let tau := fun σ ↦ -Real.log (K 0) / (gamma * Real.log σ)
    ContinuousAt K 0 ∧ 0 < K 0 ∧
    Tendsto tau (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    (∀ σ ∈ Ioo (0 : ℝ) 1,
      K (tau σ) * σ ^ (gamma * tau σ) = K (tau σ) / K 0) ∧
    Tendsto (fun σ ↦ K (tau σ) * σ ^ (gamma * tau σ)) (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∀ σ ∈ Ioo 0 ε, tau σ ∈ U ∧ 0 < nu (n - 1) + tau σ := by
  let rho := boundaryScaleFactors n c nu κ
  let K := fun t ↦ κ (n - 1) t * (rho t (n - 1)) ^ (nu (n - 1) + t) / c (n - 1)
  obtain ⟨hrc, hrp, _⟩ := boundary_scale_factors n c nu κ U hc hκc hκp
  have hlast : n - 1 < n := Nat.sub_lt hn (by omega)
  have h0 : (0 : ℝ) ∈ U := mem_of_mem_nhds hU
  have hK : ContinuousAt K 0 :=
    (((hκc _ hlast).continuousAt hU).mul
      (((hrc _).continuousAt hU).rpow (continuousAt_const.add continuousAt_id)
        (Or.inl (hrp 0 h0 _).ne'))).div_const _
  have hK0 : 0 < K 0 := div_pos (mul_pos (hκp _ hlast 0 h0)
    (Real.rpow_pos_of_pos (hrp 0 h0 _) _)) (hc _ hlast)
  obtain ⟨ht, _, heq, hlim, _, _, _, hsmall⟩ := approximate_calibration gamma K hgamma hK hK0
  obtain ⟨ε, hε, hεmem⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hsmall U hU _ hnu)
  refine ⟨hK, hK0, ht, heq, hlim, min ε (1 / 2), lt_min hε (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  intro σ hσ
  exact hεmem ⟨hσ.1, hσ.2.trans_le (min_le_left _ _)⟩

/-- The nonfinal scale recursion cancels every nominal power of sigma.

Source: source §2.4, lines 269–276, and G11 step 8. Expand the power of the
positive product, combine the two powers of sigma, and substitute the outgoing
factor. The sigma powers and incoming factor cancel; the surviving coefficient
is the desired c times the actual-to-reference coefficient ratio.
-/
theorem normalized_nonfinal_multiplier (σ rho κ₀ κq c nu gamma : ℝ)
    (hσ : 0 < σ) (hrho : 0 < rho) (hκ₀ : 0 < κ₀) (hc : 0 < c) :
    κq * (rho * σ ^ gamma) ^ nu /
        ((κ₀ * rho ^ nu / c) * σ ^ (nu * gamma)) = c * κq / κ₀ := by
  rw [Real.mul_rpow hrho.le (Real.rpow_nonneg hσ.le _),
    ← Real.rpow_mul hσ.le, mul_comm gamma nu]
  field_simp [hκ₀.ne', hc.ne', (Real.rpow_pos_of_pos hrho nu).ne',
    (Real.rpow_pos_of_pos hσ (nu * gamma)).ne']

/-- With the final scale fixed to sigma, exactly the calibration power remains.

Source: source §2.4, lines 269–280, and G11 step 8. Expand the power of the positive
product and use gamma*nu=1 to write sigma^(gamma*(nu+tau)) as
sigma*sigma^(gamma*tau). Cancel the final scale sigma. Inserting c and the reference
coefficient gives precisely their ratio times K(tau) times the calibration power.
The perturbed coefficient may be any real number; the scale factors are positive.
-/
theorem normalized_final_multiplier (σ rho κ₀ κq c nu gamma tau : ℝ)
    (hσ : 0 < σ) (hrho : 0 < rho) (hκ₀ : 0 < κ₀) (hc : 0 < c)
    (hclose : gamma * nu = 1) :
    κq * (rho * σ ^ gamma) ^ (nu + tau) / σ =
      (c * κq / κ₀) * (κ₀ * rho ^ (nu + tau) / c) * σ ^ (gamma * tau) := by
  rw [Real.mul_rpow hrho.le (Real.rpow_nonneg hσ.le _),
    ← Real.rpow_mul hσ.le, mul_add, hclose, Real.rpow_add hσ, Real.rpow_one]
  field_simp [hσ.ne', hκ₀.ne', hc.ne']

end Hilbert16
