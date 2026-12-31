/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.ChargeFeedback

/-! # The moving Poisson response of the conserved staggered charge -/

@[expose] public section

namespace C19SchrodingerPoisson

open LeanDirac Stage1Native.SharedAction
open LeanGauge.Matter (cross)
noncomputable section

/-- Regulator reference formed by adding the charge Green response to the vacuum level. -/
def chargePotential (s : Finset CubicSite) (p : ℕ → Profile CubicSite) (z : ℂ)
    (n : ℕ) (i : CubicSite) : ℝ :=
  19 + finiteSourcePotential s (carrierDensity p z n) i

private theorem charge_density_support (s : Finset CubicSite)
    (p : ℕ → Profile CubicSite) (z : ℂ) (n : ℕ) (hs : ∀ x ∉ s, p n x = 0)
    (i : CubicSite) (hi : i ∉ s) : carrierDensity p z n i = 0 := by
  simp [carrierDensity, linkCharge, hs i hi, cross]

private theorem charge_potential_stencil (s : Finset CubicSite)
    (p : ℕ → Profile CubicSite) (z : ℂ) (n : ℕ) (hs : ∀ x ∉ s, p n x = 0)
    (i : CubicSite) :
    stencil infiniteC19 (fun x => (chargePotential s p z n x : ℂ)) i =
      19 * (carrierDensity p z n i : ℂ) := by
  simp only [chargePotential, Complex.ofReal_add, Complex.ofReal_ofNat]
  rw [stencil_add, stencil_const, zero_add]
  exact finite_source_stencil s _ (charge_density_support s p z n hs) i

/-- The moving source may redistribute its charge. Its signed total, hence
the coefficient of the leading Coulomb tail, is constant. -/
theorem live_carrier_source_total (h : ℝ) {p0 p1 : Profile CubicSite}
    (c0 c1 : Profile CubicSite) {s0 s1 : Finset CubicSite}
    (h0 : ∀ i ∉ s0, p0 i = 0) (h1 : ∀ i ∉ s1, p1 i = 0) (z : ℂ) (n : ℕ) :
    let p := fun j => (polarizedHistory h p0 c0 p1 c1 j).1
    (∑ x ∈ matterSupport s0 s1 n, carrierDensity p z n x) =
      ∑ x ∈ s0, carrierDensity p z 0 x := by
  let p := fun j => (polarizedHistory h p0 c0 p1 c1 j).1
  have hc := live_total_link_charge h c0 c1 h0 h1 n
  change totalLinkCharge s0 s1 p n = totalLinkCharge s0 s1 p 0 at hc
  change (∑ x ∈ matterSupport s0 s1 n, carrierDensity p z n x) =
    ∑ x ∈ matterSupport s0 s1 0, carrierDensity p z 0 x
  simp only [carrierDensity, div_eq_mul_inv, ← Finset.sum_mul]
  change totalLinkCharge s0 s1 p n * z.im⁻¹ = totalLinkCharge s0 s1 p 0 * z.im⁻¹
  rw [hc]

theorem charge_potential_support_extend {s t : Finset CubicSite} (hst : s ⊆ t)
    (p : ℕ → Profile CubicSite) (z : ℂ) (n : ℕ) (hs : ∀ x ∉ s, p n x = 0)
    (i : CubicSite) : chargePotential s p z n i = chargePotential t p z n i := by
  unfold chargePotential finiteSourcePotential
  congr 1
  apply Finset.sum_subset hst
  intro x _ hx
  rw [charge_density_support s p z n hs x hx, mul_zero, zero_mul]

/-- At each native step the change of the charge-generated Poisson
readout is a weighted current, with one neighbor difference falling on
the Green kernel. Both link densities can be summed over their common
finite support. -/
theorem charge_potential_transport (h : ℝ) (p0 c0 p1 c1 : Profile CubicSite)
    (z : ℂ) (n : ℕ) (s : Finset CubicSite) (i : CubicSite)
    (hnow : ∀ x ∉ s, (polarizedHistory h p0 c0 p1 c1 (n + 1)).1 x = 0) :
    let live := polarizedHistory h p0 c0 p1 c1
    let p := fun j => (live j).1
    let a := fun x => (live (n + 1)).2 x * p (n + 1) x
    let G := fun x => LeanEinstein.c19SliceKernel (i - x)
    chargePotential s p z (n + 1) i - chargePotential s p z n i =
      ((-(19 / 12 : ℝ) / z.im) * (h ^ 2 / 2)) *
        ∑ x ∈ s, ∑ d : LeanDirac.C19Neighbor,
          (G x - G (infiniteC19.neighbor x d)) * areaCurrent a x d := by
  let live := polarizedHistory h p0 c0 p1 c1
  let p := fun j => (live j).1
  let G := fun x => LeanEinstein.c19SliceKernel (i - x)
  have hw := live_weak_charge_step h p0 c0 p1 c1 n s G hnow
  change chargePotential s p z (n + 1) i - chargePotential s p z n i = _
  have hdiff :
      chargePotential s p z (n + 1) i - chargePotential s p z n i =
      (-(19 / 12 : ℝ) / z.im) *
        ∑ x ∈ s, G x * (linkCharge p (n + 1) x - linkCharge p n x) := by
    unfold chargePotential
    rw [add_sub_add_left_eq_sub]
    unfold finiteSourcePotential
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    unfold carrierDensity G
    simp only [div_eq_mul_inv]
    ring
  rw [hdiff, hw, mul_assoc]

/-- A second time difference of the charge potential comes from the
difference of two successive live currents. The common finite sum may
always be chosen to cover the three matter layers. -/
theorem charge_potential_second_difference (h : ℝ) (p0 c0 p1 c1 : Profile CubicSite)
    (z : ℂ) (n : ℕ) (s : Finset CubicSite) (i : CubicSite)
    (h1 : ∀ x ∉ s, (polarizedHistory h p0 c0 p1 c1 (n + 1)).1 x = 0)
    (h2 : ∀ x ∉ s, (polarizedHistory h p0 c0 p1 c1 (n + 2)).1 x = 0) :
    let live := polarizedHistory h p0 c0 p1 c1
    let p := fun j => (live j).1
    let a := fun j x => (live j).2 x * p j x
    let G := fun x => LeanEinstein.c19SliceKernel (i - x)
    chargePotential s p z (n + 2) i - 2 * chargePotential s p z (n + 1) i +
        chargePotential s p z n i =
      ((-(19 / 12 : ℝ) / z.im) * (h ^ 2 / 2)) *
        ∑ x ∈ s, ∑ d : LeanDirac.C19Neighbor,
          (G x - G (infiniteC19.neighbor x d)) *
            (areaCurrent (a (n + 2)) x d - areaCurrent (a (n + 1)) x d) := by
  have hb := charge_potential_transport h p0 c0 p1 c1 z n s i h1
  have hf := charge_potential_transport h p0 c0 p1 c1 z (n + 1) s i h2
  dsimp only at hb hf ⊢
  simp only [mul_sub, Finset.sum_sub_distrib]
  linear_combination hf - hb

/-- A bound at any finite layer in terms of the live carrier-removed
area increments, with one spatial difference on the Green kernel. -/
theorem charge_potential_variation_bound (h : ℝ) (p0 c0 p1 c1 : Profile CubicSite)
    (z : ℂ) (hz : Complex.normSq z = 1) (n : ℕ) (s : Finset CubicSite) (i : CubicSite)
    (h1 : ∀ x ∉ s, (polarizedHistory h p0 c0 p1 c1 (n + 1)).1 x = 0)
    (h2 : ∀ x ∉ s, (polarizedHistory h p0 c0 p1 c1 (n + 2)).1 x = 0) :
    let live := polarizedHistory h p0 c0 p1 c1
    let p := fun j => (live j).1
    let a := fun j x => (live j).2 x * p j x
    let da := fun x => a (n + 2) x - z * a (n + 1) x
    let G := fun x => LeanEinstein.c19SliceKernel (i - x)
    |chargePotential s p z (n + 2) i - 2 * chargePotential s p z (n + 1) i +
        chargePotential s p z n i| ≤
      |(-(19 / 12 : ℝ) / z.im) * (h ^ 2 / 2)| *
        ∑ x ∈ s, ∑ d : LeanDirac.C19Neighbor,
          let y := infiniteC19.neighbor x d
          |G x - G y| * ((2 * LeanDirac.c19Weight d / 361) *
            (‖da x‖ * ‖a (n + 2) y‖ + ‖a (n + 1) x‖ * ‖da y‖)) := by
  let live := polarizedHistory h p0 c0 p1 c1
  let a := fun j x => (live j).2 x * (live j).1 x
  let G := fun x => LeanEinstein.c19SliceKernel (i - x)
  dsimp only
  rw [charge_potential_second_difference h p0 c0 p1 c1 z n s i h1 h2, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro x _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro d _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (area_current_variation_bound (a (n + 1)) (a (n + 2))
    z hz x d) (abs_nonneg (G x - G (infiniteC19.neighbor x d)))

/-- The native regulator can be measured relative to the potential of its
conserved matter charge. The only difference in the leading load is exactly
the carrier mismatch. Both reciprocal forces still evolve freely. -/
theorem live_charge_poisson_remainder (h : ℝ) {s0 s1 : Finset CubicSite}
    {p0 p1 : Profile CubicSite} (c0 c1 : Profile CubicSite)
    (h0 : ∀ i ∉ s0, p0 i = 0) (h1 : ∀ i ∉ s1, p1 i = 0)
    (z : ℂ) (hz : z.im ≠ 0) (n : ℕ) (i : CubicSite) :
    let live := polarizedHistory h p0 c0 p1 c1
    let p := fun j => (live j).1
    let Q := fun j x => (chargePotential (matterSupport s0 s1 j) p z j x : ℂ)
    let C := fun j x => (live j).2 x - Q j x
    centerDifference (fun j => C j i) n =
      (h : ℂ) ^ 2 * stencil infiniteC19 (C (n + 1)) i +
      (h : ℂ) ^ 2 * (regulatorSourceCorrection (p (n + 1)) (live (n + 1)).2 i +
        19 * ((cross (p (n + 1) i) (carrierMismatch p z (n + 1) i) / z.im : ℝ) : ℂ)) -
      centerDifference (fun j => Q j i) n := by
  let live := polarizedHistory h p0 c0 p1 c1
  let p := fun j => (live j).1
  let Q := fun j x => (chargePotential (matterSupport s0 s1 j) p z j x : ℂ)
  let C := fun j x => (live j).2 x - Q j x
  have hQ := charge_potential_stencil (matterSupport s0 s1 (n + 1)) p z (n + 1)
    (polarized_matter_supported h c0 c1 h0 h1 (n + 1)) i
  have hLive := (polarized_history_zero_defects h p0 c0 p1 c1 n i).2
  have hSource := regulator_source_density_split (p (n + 1)) (live (n + 1)).2 i
  have hDensity := congrArg (fun d : ℝ => (d : ℂ)) (carrier_density_split p z hz (n + 1) i)
  push_cast at hDensity
  change regulatorStepDefect h live n i = 0 at hLive
  change stencil infiniteC19 (Q (n + 1)) i = _ at hQ
  have hs : stencil infiniteC19 (C (n + 1)) i =
      stencil infiniteC19 (live (n + 1)).2 i - stencil infiniteC19 (Q (n + 1)) i := by
    have he : C (n + 1) = fun x => (live (n + 1)).2 x + (-1 : ℂ) * Q (n + 1) x := by
      funext x
      unfold C
      ring
    rw [he, stencil_add, stencil_scale]
    ring
  change centerDifference (fun j => C j i) n = _
  rw [hs, hQ]
  unfold regulatorStepDefect at hLive
  unfold regulatorSource at hSource
  unfold centerDifference at hLive ⊢
  dsimp only [C]
  push_cast
  linear_combination hLive + (h : ℂ) ^ 2 * hSource + (h : ℂ) ^ 2 * 19 * hDensity

end
end C19SchrodingerPoisson
