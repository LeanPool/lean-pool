/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.ClassicalEllipticFunctions.Zeta

/-!
# The quasi-periodicity of the Weierstrass `σ` function

The Weierstrass function `σ(z) = z ∏'_{w ≠ 0} (1 − z/w) e^{z/w + z²/2w²}` of a lattice `L`, entire,
odd, vanishing exactly at the periods, with `σ'/σ = ζ`, is that of the `Chudnovsky` project
(`PeriodPair.weierstrassSigma`). This file proves its transformation under the periods.

## Main results

* `hasDerivAt_weierstrassSigma`: `σ' = ζσ` off the lattice;
* `weierstrassSigma_add`: for a period `ω` with `ω/2` not a period,
  `σ(z + ω) = −e^{η(ω)(z + ω/2)} σ(z)` for every `z`, where `η(ω) = 2ζ(ω/2)` is the quasi-period
  of `ω` (`weierstrassZeta_add_of_half_notMem`);
* `weierstrassSigma_add_ω₁`, `weierstrassSigma_add_ω₂`, `weierstrassSigma_add_ω₁_add_ω₂`: the
  three cases `ω₁`, `ω₂`, `ω₁ + ω₂`, with `η₁`, `η₂` and `η₁ + η₂`.
-/

@[expose] public section

namespace LeanPool.ClassicalEllipticFunctions

open Complex PeriodPair Filter
open scoped Topology

variable (L : PeriodPair)

theorem weierstrassSigma_ne_zero {z : ℂ} (hz : z ∉ L.lattice) : L.weierstrassSigma z ≠ 0 :=
  fun h => hz ((L.weierstrassSigma_eq_zero_iff z).1 h)

/-- `σ' = ζσ` off the lattice. -/
theorem hasDerivAt_weierstrassSigma {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt L.weierstrassSigma (L.weierstrassZeta z * L.weierstrassSigma z) z := by
  have h := L.logDeriv_weierstrassSigma z hz
  rw [logDeriv_apply, div_eq_iff (weierstrassSigma_ne_zero L hz)] at h
  rw [← h]
  exact (L.differentiable_weierstrassSigma z).hasDerivAt

/-- **The quasi-periodicity of `σ`.** For a period `ω` with `ω/2` not a period,
`σ(z + ω) = −e^{η(ω)(z + ω/2)} σ(z)` for every `z`, where `η(ω) = 2ζ(ω/2)` is the quasi-period
of `ω`. -/
theorem weierstrassSigma_add {ω : ℂ} (hω : ω ∈ L.lattice) (h2 : ω / 2 ∉ L.lattice) (z : ℂ) :
    L.weierstrassSigma (z + ω) =
      -exp (2 * L.weierstrassZeta (ω / 2) * (z + ω / 2)) * L.weierstrassSigma z := by
  set η := 2 * L.weierstrassZeta (ω / 2) with hη
  by_cases hz : z ∈ L.lattice
  · rw [(L.weierstrassSigma_eq_zero_iff _).2 hz,
      (L.weierstrassSigma_eq_zero_iff _).2 (add_mem hz hω), mul_zero]
  have hs := isOpen_compl_lattice L
  have hshift : ∀ w ∉ L.lattice, w + ω ∉ L.lattice := fun w hw h =>
    hw (by simpa using sub_mem h hω)
  set k : ℂ → ℂ := fun w =>
    L.weierstrassSigma (w + ω) * exp (-(η * w)) / L.weierstrassSigma w with hk
  have hd : ∀ w ∉ L.lattice, HasDerivAt k 0 w := by
    intro w hw
    have hA := (hasDerivAt_weierstrassSigma L (hshift w hw)).comp_add_const w ω
    have hB := ((hasDerivAt_id w).const_mul η).neg.cexp
    have hC := hasDerivAt_weierstrassSigma L hw
    have := (hA.mul hB).div hC (weierstrassSigma_ne_zero L hw)
    refine this.congr_deriv ?_
    have e := weierstrassZeta_add_of_half_notMem L hω h2 hw
    rw [← hη] at e
    simp only [id, mul_one, Pi.mul_apply, Pi.neg_apply]
    rw [e]
    have := weierstrassSigma_ne_zero L hw
    field_simp
    ring
  have hc := hs.is_const_of_deriv_eq_zero (isPreconnected_compl_lattice L) (f := k)
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hd w hw).deriv) hz (x := z) (y := -(ω / 2))
    (fun h => h2 (by simpa using neg_mem h))
  have hσ2 := weierstrassSigma_ne_zero L h2
  have hσz := weierstrassSigma_ne_zero L hz
  simp only [hk, show -(ω / 2) + ω = ω / 2 by ring, L.weierstrassSigma_neg] at hc
  rw [div_eq_div_iff hσz (neg_ne_zero.2 hσ2)] at hc
  have hE : exp (-(η * z)) * exp (η * (z + ω / 2)) = exp (η * (ω / 2)) := by
    rw [← Complex.exp_add]; ring_nf
  have hE' : exp (-(η * -(ω / 2))) = exp (η * (ω / 2)) := by ring_nf
  rw [hE'] at hc
  have hne := Complex.exp_ne_zero (-(η * z))
  apply mul_left_cancel₀ (mul_ne_zero hσ2 hne)
  linear_combination (-1 : ℂ) * hc + L.weierstrassSigma (ω / 2) * L.weierstrassSigma z * hE

/-- `σ(z + ω₁) = −e^{η₁(z + ω₁/2)} σ(z)`. -/
theorem weierstrassSigma_add_ω₁ (z : ℂ) : L.weierstrassSigma (z + L.ω₁) =
    -exp (L.eta₁ * (z + L.ω₁ / 2)) * L.weierstrassSigma z :=
  weierstrassSigma_add L L.ω₁_mem_lattice L.ω₁_div_two_notMem_lattice z

/-- `σ(z + ω₂) = −e^{η₂(z + ω₂/2)} σ(z)`. -/
theorem weierstrassSigma_add_ω₂ (z : ℂ) : L.weierstrassSigma (z + L.ω₂) =
    -exp (L.eta₂ * (z + L.ω₂ / 2)) * L.weierstrassSigma z :=
  weierstrassSigma_add L L.ω₂_mem_lattice L.ω₂_div_two_notMem_lattice z

/-- `σ(z + ω₁ + ω₂) = −e^{(η₁ + η₂)(z + (ω₁ + ω₂)/2)} σ(z)`. -/
theorem weierstrassSigma_add_ω₁_add_ω₂ (z : ℂ) : L.weierstrassSigma (z + (L.ω₁ + L.ω₂)) =
    -exp ((L.eta₁ + L.eta₂) * (z + (L.ω₁ + L.ω₂) / 2)) * L.weierstrassSigma z := by
  rw [weierstrassSigma_add L (add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice)
    L.add_div_two_notMem_lattice, two_mul_weierstrassZeta_add_div_two]

end LeanPool.ClassicalEllipticFunctions
