/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMaxwellDerivation. -/
module

public import LeanPool.C19Maxwell.Vacuum

/-! Local stress and energy of the measured Maxwell fields. We use vacuum
normalization with electric coefficient one and inverse magnetic coefficient
12. The quantities are densities, not integrals of infinite plane waves. -/

@[expose] public section

namespace LeanEinstein.Wave
noncomputable section
open Filter Topology

/-- Energy per volume in the chosen normalization of the vacuum fields. -/
def energyOf (E B : V) := (inner3 E E + 12 * inner3 B B) / 2

/-- Poynting flux with inverse magnetic coefficient twelve. -/
def fluxOf (E B : V) := scale 12 (cross3 E B)

/-- Momentum flux, the negative of the Maxwell stress convention. -/
def tensorOf (E B : V) (i j : Fin 3) :=
  (if i=j then energyOf E B else 0) - E i * E j - 12 * B i * B j

variable {k : V} (m : Mode k)

/-- Local measured energy at a given phase. -/
def energy (θ : ℝ) := energyOf (electric m θ) (magnetic m θ)
/-- Local measured momentum per volume. -/
def momentum (θ : ℝ) := cross3 (electric m θ) (magnetic m θ)
/-- Energy flux for the measured wave. -/
def poynting (θ : ℝ) := fluxOf (electric m θ) (magnetic m θ)
/-- One row of the momentum flux for the measured wave. -/
def stressFlux (i : Fin 3) (θ : ℝ) := tensorOf (electric m θ) (magnetic m θ) i

theorem energy_balance (θ : ℝ) :
    inner3 (electric m θ) (electric m θ) = 12 * inner3 (magnetic m θ) (magnetic m θ) := by
  rw [electric, inner_scale, magnetic, lagrange, transverse, ← sq, freq_sq]
  ring

theorem energy_formula (θ : ℝ) :
    energy m θ = freq k ^ 2 * inner3 (tangent m θ) (tangent m θ) := by
  unfold energy energyOf
  rw [← energy_balance, electric, inner_scale]
  ring

theorem nonnegative_energy (θ : ℝ) : 0 ≤ energy m θ := by
  rw [energy_formula]
  unfold inner3
  simp only [← sq]
  positivity

theorem null_fields (θ : ℝ) : inner3 (electric m θ) (magnetic m θ) = 0 := by
  simp [electric, magnetic, inner3, scale, cross3, antisymmetricComponents]; ring

theorem momentum_formula (θ : ℝ) (i : Fin 3) :
    momentum m θ i = freq k * inner3 (tangent m θ) (tangent m θ) * k i := by
  have s (r : ℝ) (u v : V) : cross3 (scale r u) v i = r * cross3 u v i := by
    fin_cases i <;> simp [scale, cross3, antisymmetricComponents] <;> ring
  unfold momentum electric magnetic
  rw [s, triple, show inner3 (tangent m θ) k = 0 by
    rw [← transverse m θ]; unfold inner3; ring]
  ring

theorem flux_momentum (θ : ℝ) : poynting m θ = scale 12 (momentum m θ) := rfl

theorem energy_momentum (θ : ℝ) :
    energy m θ ^ 2 = 12 * inner3 (momentum m θ) (momentum m θ) := by
  rw [momentum, lagrange, null_fields, energy, energyOf, energy_balance]
  ring

theorem flux_speed (θ : ℝ) :
    inner3 (poynting m θ) (poynting m θ) = 12 * energy m θ ^ 2 := by
  rw [flux_momentum, inner_scale, energy_momentum]; ring

theorem energy_projection (θ : ℝ) :
    inner3 k (poynting m θ) = freq k * energy m θ := by
  rw [energy_formula, freq_sq, flux_momentum]
  simp only [inner3, scale, momentum_formula]
  ring

private theorem contract (E B : V) (i : Fin 3) :
    inner3 k (tensorOf E B i) =
    k i * energyOf E B - E i * inner3 k E - 12 * B i * inner3 k B := by
  fin_cases i <;> simp [inner3, tensorOf] <;> ring

theorem normal_traction (θ : ℝ) (i : Fin 3) :
    inner3 k (stressFlux m i θ) = energy m θ * k i := by
  have e : inner3 k (electric m θ) = 0 := by
    have p := transverse m θ
    unfold inner3 at p
    unfold electric inner3 scale
    linear_combination freq k * p
  rw [stressFlux, contract, e, show inner3 k (magnetic m θ) = 0 from perpendicular _ _]
  unfold energy
  ring

theorem momentum_projection (θ : ℝ) (i : Fin 3) :
    inner3 k (stressFlux m i θ) = freq k * momentum m θ i := by
  rw [normal_traction, energy_formula, momentum_formula]; ring

/-- Local balance in the time coordinate and all three spatial coordinates. -/
def Conserved (k : V) (d : ℝ → ℝ) (f : ℝ → V) (θ : ℝ) : Prop :=
  partialAt d θ (-freq k) + divergence k f θ = 0

private theorem conservation {d : ℝ → ℝ} {f : ℝ → V} (θ : ℝ)
    (hd : DifferentiableAt ℝ d θ)
    (hf : ∀ j, DifferentiableAt ℝ (fun r => f r j) θ)
    (law : ∀ r, inner3 k (f r) = freq k * d r) : Conserved k d f θ := by
  let y : V := fun j => deriv (fun r => f r j) θ
  have dy (j) : HasDerivAt (fun r => f r j) (y j) θ := (hf j).hasDerivAt
  have h : HasDerivAt (fun r => inner3 k (f r)) (inner3 k y) θ :=
    (((dy 0).const_mul (k 0)).fun_add ((dy 1).const_mul (k 1))).fun_add ((dy 2).const_mul (k 2))
  rw [show (fun r => inner3 k (f r)) = fun r => freq k * d r by funext r; exact law r] at h
  have u := h.unique (hd.hasDerivAt.const_mul (freq k))
  unfold Conserved
  rw [partial_chain hd.hasDerivAt, (curl_chain (f := f) dy k).2.1, u]
  ring

private theorem energy_diff (θ : ℝ) : DifferentiableAt ℝ (energy m) θ := by
  have a (j) := (electric_deriv m θ j).differentiableAt
  have b (j) := (magnetic_deriv m θ j).differentiableAt
  unfold energy energyOf inner3
  fun_prop

private theorem momentum_diff (θ : ℝ) (i : Fin 3) :
    DifferentiableAt ℝ (fun r => momentum m r i) θ := by
  have a (j) := (electric_deriv m θ j).differentiableAt
  have b (j) := (magnetic_deriv m θ j).differentiableAt
  have cell (i j : Fin 3) := ((a i).mul (b j)).sub ((a j).mul (b i))
  fin_cases i
  · exact cell 1 2
  · exact cell 2 0
  · exact cell 0 1

theorem poynting_law (θ : ℝ) : Conserved k (energy m) (poynting m) θ :=
  conservation θ (energy_diff m θ) (fun j => (momentum_diff m θ j).const_mul 12)
    (energy_projection m)

theorem momentum_law (θ : ℝ) (i : Fin 3) :
    Conserved k (fun r => momentum m r i) (stressFlux m i) θ := by
  apply conservation θ (momentum_diff m θ i) _ (fun r => momentum_projection m r i)
  intro j
  have a (l) := (electric_deriv m θ l).differentiableAt
  have b (l) := (magnetic_deriv m θ l).differentiableAt
  have d := energy_diff m θ
  unfold stressFlux tensorOf
  change DifferentiableAt ℝ (fun r => (if i=j then energy m r else 0) -
    electric m r i * electric m r j - 12 * magnetic m r i * magnetic m r j) θ
  by_cases s : i=j <;> simp only [s, ite_true, ite_false] <;> fun_prop

end
end LeanEinstein.Wave
