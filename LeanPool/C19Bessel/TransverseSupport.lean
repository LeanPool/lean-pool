/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Bessel.TransversePlane

/-! # TransverseSupport for the finite-width cubic Bessel profile -/

@[expose] public section

namespace C19Bessel

open Ehrenfest C19Airy MeasureTheory

/-- An occupied point of the actual narrow ring, written in the centered
Brillouin chart, lies in the angle square used by the sine substitution. -/
theorem narrow_ring_occupied_angle_square (u : Fin 3 → ℝ)
    (hu : ∀ a, u a ∈ Set.Ioc (-(1 / 2 : ℝ)) (1 / 2))
    (hn : narrowForwardRing (9 / 256) (toTorus u) ≠ 0) :
    |radians u 0| ≤ (1 / 25 : ℝ) ∧
      |radians u 1| ≤ (1 / 25 : ℝ) := by
  have hbox := narrow_ring_chart_box_support u hu hn
  have hring := narrowForwardRing_sine_shell
    (by norm_num : (0 : ℝ) < 9 / 256) hn
  rw [radialSinSq_on_lift] at hring
  have h0 := angle_sq_le_sine_sq (le_of_lt (hbox 0))
  have h1 := angle_sq_le_sine_sq (le_of_lt (hbox 1))
  have hs0 : (radians u 0) ^ 2 ≤ (1 / 25 : ℝ) ^ 2 := by
    nlinarith [hring.2, h0, sq_nonneg (Real.sin (radians u 1))]
  have hs1 : (radians u 1) ^ 2 ≤ (1 / 25 : ℝ) ^ 2 := by
    nlinarith [hring.2, h1, sq_nonneg (Real.sin (radians u 0))]
  exact ⟨by simpa using (sq_le_sq.mp hs0),
    by simpa using (sq_le_sq.mp hs1)⟩

/-- The published nonzero ring witness supplies a nonzero axial factor at
one explicit chart coordinate, for every lattice site. This lets the
prepared transverse factor inherit occupied full-ring support. -/
theorem prepared_axial_witness_nonzero
    (site : Stage1Native.SharedAction.CubicSite) :
    preparedAxialFactor site (1/(16 * Real.pi)) ≠ 0 := by
  let u : Fin 3 → ℝ := ![1/(60 * Real.pi), 0, 1/(16 * Real.pi)]
  have hn : narrowForwardRing (9 / 256) (toTorus u) ≠ 0 := by
    simpa only [u, narrowPoint] using narrowForwardRing_nonzero
  have hphase : C19Airy.phase
      (LeanDirac.latticePhase (radians u) site) ≠ 0 := by
    intro hz
    have hnorm := C19Airy.norm_phase
      (LeanDirac.latticePhase (radians u) site)
    rw [hz, norm_zero] at hnorm
    norm_num at hnorm
  have hprod : C19Airy.phase
      (LeanDirac.latticePhase (radians u) site) *
      narrowForwardRing (9 / 256) (toTorus u) ≠ 0 :=
    mul_ne_zero hphase hn
  rw [prepared_ring_integrand_factors] at hprod
  exact (mul_ne_zero_iff.mp hprod).1

/-- Any nonzero value of the prepared transverse factor inside the
Brillouin square lies in the small angular square. The proof uses the
existing nonzero axial witness to relate this factor to the full ring. -/
theorem prepared_transverse_angle_support
    (site : Stage1Native.SharedAction.CubicSite) (v : Fin 2 → ℝ)
    (hv : ∀ a, v a ∈ Set.Ioc (-(1 / 2 : ℝ)) (1 / 2))
    (ht : preparedTransverseFactor site v ≠ 0) :
    |2 * Real.pi * v 0| ≤ (1 / 25 : ℝ) ∧
      |2 * Real.pi * v 1| ≤ (1 / 25 : ℝ) := by
  let u : Fin 3 → ℝ := ![v 0, v 1, 1/(16 * Real.pi)]
  have hax : preparedAxialFactor site (u 2) ≠ 0 := by
    change preparedAxialFactor site (1/(16 * Real.pi)) ≠ 0
    exact prepared_axial_witness_nonzero site
  have hfull : C19Airy.phase
      (LeanDirac.latticePhase (radians u) site) *
      narrowForwardRing (9 / 256) (toTorus u) ≠ 0 := by
    rw [prepared_ring_integrand_factors]
    have htrans : preparedTransverseFactor site ![u 0, u 1] ≠ 0 := by
      have hvect : ![v 0, v 1] = v := by
        funext j
        fin_cases j <;> rfl
      simpa only [u, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, hvect] using ht
    exact mul_ne_zero hax htrans
  have hn : narrowForwardRing (9 / 256) (toTorus u) ≠ 0 :=
    (mul_ne_zero_iff.mp hfull).2
  have hz : (1/(16 * Real.pi) : ℝ) ∈
      Set.Ioc (-(1 / 2 : ℝ)) (1 / 2) := by
    have hp := Real.pi_gt_three
    have hd : (0 : ℝ) < 16 * Real.pi := by positivity
    constructor
    · have hpos : (0 : ℝ) < 1/(16 * Real.pi) := by positivity
      linarith
    · apply (div_le_iff₀ hd).mpr
      nlinarith
  have hu : ∀ a, u a ∈ Set.Ioc (-(1 / 2 : ℝ)) (1 / 2) := by
    intro a
    fin_cases a
    · simpa [u] using hv 0
    · simpa [u] using hv 1
    · simpa [u] using hz
  have hs := narrow_ring_occupied_angle_square u hu hn
  simpa [u, radians] using hs

/-- The support statement in turn coordinates matches the `1/25` square
used by the exact sine-chart substitution. -/
theorem prepared_transverse_turn_support
    (site : Stage1Native.SharedAction.CubicSite) (v : Fin 2 → ℝ)
    (hv : ∀ a, v a ∈ Set.Ioc (-(1 / 2 : ℝ)) (1 / 2))
    (ht : preparedTransverseFactor site v ≠ 0) :
    |v 0| ≤ (1 / 25 : ℝ) ∧ |v 1| ≤ (1 / 25 : ℝ) := by
  have hs := prepared_transverse_angle_support site v hv ht
  have hpi : (1 : ℝ) ≤ 2 * Real.pi := by
    nlinarith [Real.pi_gt_three]
  have hcoord (a : Fin 2) : |v a| ≤ |2 * Real.pi * v a| := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    nlinarith [abs_nonneg (v a)]
  exact ⟨(hcoord 0).trans hs.1, (hcoord 1).trans hs.2⟩

private theorem prepared_transverse_zero_outside_small_square
    (site : Stage1Native.SharedAction.CubicSite) (p : ℝ × ℝ)
    (hcell : p ∈ Set.Ioc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ
      Set.Ioc (-(1 / 2 : ℝ)) (1 / 2))
    (hout : p ∉ Set.Icc (-(1 / 25 : ℝ)) (1 / 25) ×ˢ
      Set.Icc (-(1 / 25 : ℝ)) (1 / 25)) :
    preparedTransverseFactor site ![p.1,p.2] = 0 := by
  by_contra hn
  have hv : ∀ a : Fin 2,
      ![p.1,p.2] a ∈ Set.Ioc (-(1 / 2 : ℝ)) (1 / 2) := by
    intro a
    fin_cases a
    · simpa using hcell.1
    · simpa using hcell.2
  have hs := prepared_transverse_turn_support site ![p.1,p.2] hv hn
  apply hout
  exact ⟨(abs_le.mp (by simpa using hs.1)),
    (abs_le.mp (by simpa using hs.2))⟩

/-- The actual transverse integral may be restricted to the small central
square. The proof uses occupied support of the prepared factor, not a
hard-coded or substituted aperture. -/
theorem prepared_transverse_integral_small_square
    (site : Stage1Native.SharedAction.CubicSite) :
    (∫ p : ℝ × ℝ, preparedTransverseFactor site ![p.1,p.2]
      ∂((volume.restrict (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2))).prod
        (volume.restrict (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2))))) =
    ∫ p in (Set.Icc (-(1 / 25 : ℝ)) (1 / 25) ×ˢ
        Set.Icc (-(1 / 25 : ℝ)) (1 / 25)),
      preparedTransverseFactor site ![p.1,p.2]
      ∂((volume.restrict (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2))).prod
        (volume.restrict (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)))) := by
  let cell : Set ℝ := Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)
  let μ : Measure ℝ := volume.restrict cell
  let S : Set (ℝ × ℝ) :=
    Set.Icc (-(1 / 25 : ℝ)) (1 / 25) ×ˢ Set.Icc (-(1 / 25 : ℝ)) (1 / 25)
  have hcell : ∀ᵐ p ∂(μ.prod μ), p ∈ cell ×ˢ cell := by
    rw [show μ.prod μ = (volume.prod volume).restrict (cell ×ˢ cell) by
      exact Measure.prod_restrict cell cell]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have hzero : ∀ᵐ p ∂(μ.prod μ), p ∉ S →
      preparedTransverseFactor site ![p.1,p.2] = 0 := by
    filter_upwards [hcell] with p hp hnot
    exact prepared_transverse_zero_outside_small_square site p hp hnot
  change (∫ p : ℝ × ℝ, preparedTransverseFactor site ![p.1,p.2]
      ∂μ.prod μ) = ∫ p in S, preparedTransverseFactor site ![p.1,p.2]
      ∂μ.prod μ
  exact (setIntegral_eq_integral_of_ae_compl_eq_zero hzero).symm

/-- On the certified small square, the restricted Brillouin measure is
ordinary planar Lebesgue measure. This removes the original cell measure
only after the support theorem has justified the restriction. -/
theorem prepared_transverse_integral_planar_square
    (site : Stage1Native.SharedAction.CubicSite) :
    (∫ p : ℝ × ℝ, preparedTransverseFactor site ![p.1,p.2]
      ∂((volume.restrict (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2))).prod
        (volume.restrict (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2))))) =
    ∫ p in (Set.Icc (-(1 / 25 : ℝ)) (1 / 25) ×ˢ
        Set.Icc (-(1 / 25 : ℝ)) (1 / 25)),
      preparedTransverseFactor site ![p.1,p.2]
      ∂(volume.prod volume) := by
  rw [prepared_transverse_integral_small_square]
  let cell : Set ℝ := Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)
  let S : Set (ℝ × ℝ) :=
    Set.Icc (-(1 / 25 : ℝ)) (1 / 25) ×ˢ Set.Icc (-(1 / 25 : ℝ)) (1 / 25)
  have hs : S ⊆ cell ×ˢ cell := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    exact ⟨⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩,
      ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩⟩
  have hm : ((volume.restrict cell).prod (volume.restrict cell)).restrict S =
      (volume.prod volume).restrict S := by
    rw [Measure.prod_restrict, Measure.restrict_restrict_of_subset hs]
  change (∫ p : ℝ × ℝ, preparedTransverseFactor site ![p.1,p.2]
      ∂((volume.restrict cell).prod (volume.restrict cell)).restrict S) =
    ∫ p : ℝ × ℝ, preparedTransverseFactor site ![p.1,p.2]
      ∂(volume.prod volume).restrict S
  rw [hm]

end C19Bessel
