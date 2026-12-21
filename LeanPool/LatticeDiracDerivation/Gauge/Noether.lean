/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanGaugeDerivation at commit
2ce82fd4a2d33f4f4d908b6f029d44d41c8ab724.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.NativeVariation
public import LeanPool.LatticeDiracDerivation.Gauge.MatterPhase

/-! # Local and total charge for the native position-Verlet update -/

@[expose] public section
namespace LeanGauge.Matter
open LeanDirac
noncomputable section
variable {S E : Type}

private theorem pair_mix (d v w : C3) (a b : ℝ) :
    c3RealPair d (a • v + b • w) = a * c3RealPair d v + b * c3RealPair d w := by
  simp only [c3RealPair, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [Complex.real_smul, Complex.mul_re, Complex.mul_im]
  ring

private theorem area_mix (s : State S) (v w : S → C3) (a b : ℝ) (e : Bond S) :
    bondAreaFirstVariation s ⟨a • v + b • w,0⟩ e =
      a • bondAreaFirstVariation s ⟨v,0⟩ e + b • bondAreaFirstVariation s ⟨w,0⟩ e := by
  funext i
  fin_cases i <;> simp [bondAreaFirstVariation, difference, wedgeFirstVariation, c3Add,
    wedge, Complex.real_smul] <;> ring

variable [Fintype S] [Fintype E]

theorem variation_mix (s : State S) (b : E → Bond S) (u v : S → C3) (r t : ℝ) :
    variation s b (r • u + t • v) = r * variation s b u + t * variation s b v := by
  have site (x : S) (w : S → C3) : substrateSitePotentialFirstVariation 19 s ⟨w,0⟩ x =
      (density (s.chi x) + density (s.psi x)) * c3RealPair (s.psi x) (w x) := by
    simp [substrateSitePotentialFirstVariation, substrateRadialWellFirstVariation, c3RealPair]
  have spring (w : S → C3) (e : Bond S) :
      substrateChiSpringBondFirstVariation s ⟨w,0⟩ e = 0 := by
    simp [substrateChiSpringBondFirstVariation, chiBondFirstVariation, difference, c3RealPair]
  simp only [variation, substratePotentialFirstVariation, site, spring, Pi.add_apply,
    Pi.smul_apply, pair_mix, exteriorAreaBondFirstVariation, area_mix,
    Finset.sum_const_zero, add_zero]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  simp only [← mul_assoc, mul_comm _ r, mul_comm _ t]
  ring

/-- A unit test angle at one site. -/
def point (x y : S) : ℝ := by
  classical
  exact if y = x then 1 else 0

/-- Signed outward flux, summed over both ends of all directed action terms. -/
def outward (s : State S) (b : E → Bond S) (x : S) :=
  ∑ j, (point x (b j).source - point x (b j).target) * flux s (b j)

theorem torque (s : State S) (b : E → Bond S) (x : S) :
    (∑ i, cross (s.psi x i) ((acceleration s b).psi x i)) = -outward s b x := by
  classical
  let v := fun i => (-(s.psi x i).im) • probe x i 1 + (s.psi x i).re • probe x i Complex.I
  have eq : rotation s (point x) = v 0 + v 1 + v 2 := by
    funext y i
    by_cases h : y = x
    · subst y
      fin_cases i <;> apply Complex.ext <;> simp [rotation, point, v, probe, Complex.real_smul]
    · simp [rotation, point, v, probe, h]
  have add (u w : S → C3) : variation s b (u + w) = variation s b u + variation s b w := by
    simpa using variation_mix s b u w 1 1
  have comp (i : Fin 3) : cross (s.psi x i) ((acceleration s b).psi x i) =
      -variation s b (v i) := by
    unfold v
    rw [variation_mix]
    simp [cross, acceleration, force, variation, Complex.mul_im]
  unfold outward
  rw [← phase_variation, eq, add, add]
  simp only [comp, Fin.sum_univ_succ]
  simp
  ring

theorem continuity (h : ℝ) (hh : h ≠ 0) (p s t : State S) (b : E → Bond S)
    (step : t = advance h b p s) (x : S) :
    (charge h s t x - charge h p s x) / h + outward s b x = 0 := by
  have link (i : Fin 3) : cross (s.psi x i) (t.psi x i) =
      cross (p.psi x i) (s.psi x i) + h^2 * cross (s.psi x i) ((acceleration s b).psi x i) := by
    rw [step]
    simp [advance, cross, Complex.mul_im, Complex.mul_re, sq]
    ring
  simp only [charge, link, Finset.sum_add_distrib, ← Finset.mul_sum, torque]
  field_simp
  ring

theorem total_charge (h : ℝ) (hh : h ≠ 0) (p s t : State S) (b : E → Bond S)
    (step : t = advance h b p s) :
    ∑ x, charge h s t x = ∑ x, charge h p s x := by
  classical
  have zero : ∑ x, outward s b x = 0 := by
    unfold outward
    rw [Finset.sum_comm]
    simp [point, sub_mul, Finset.sum_sub_distrib, ite_mul]
  have sum := Finset.sum_congr (show (Finset.univ : Finset S) = Finset.univ from rfl)
    (fun x _ => continuity h hh p s t b step x)
  rw [Finset.sum_add_distrib, zero, Finset.sum_const_zero, add_zero,
    ← Finset.sum_div, Finset.sum_sub_distrib] at sum
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp sum).resolve_right hh)

end
end LeanGauge.Matter
