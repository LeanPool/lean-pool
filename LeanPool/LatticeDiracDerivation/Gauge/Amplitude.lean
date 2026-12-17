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
public import LeanPool.LatticeDiracDerivation.Gauge.Dynamics

/-! # Amplitude, orientation and the original interaction -/

@[expose] public section
namespace LeanGauge
open LeanDirac
noncomputable section

variable {S E : Type}

/-- Actual chi radius R and unit frame p. -/
def breathing (R : S → ℝ) (p : S → Q) (u : S → ℂ) : State S :=
  ⟨fun x => ![0, 0, u x], fun x => ![R x * readK (p x), R x * second (p x), 0]⟩

theorem breathing_plane (R : S → ℝ) (p : S → Q) (u : S → ℂ) :
    InPlane (breathing R p u) := by
  intro x
  simp [breathing]

/-- The variable radius rescales the amplitude entering each wedge, without normalizing links. -/
theorem breathing_overlap (R : S → ℝ) (p : S → Q) (u : S → ℂ) (e : Bond S)
    (hp : ∀ x, UnitQ (p x)) :
    let v := fun x => (R x : ℂ) * u x / 19
    exteriorAreaBond 19 (breathing R p u) e = e.weight / 2 *
      (Complex.normSq (v e.source) + Complex.normSq (v e.target) -
        2 * (star (v e.source) * overlap (p e.source) (p e.target) * v e.target).re) := by
  let v := fun x => (R x : ℂ) * u x / 19
  have eq (x : S) : wedge ((breathing R p u).chi x) ((breathing R p u).psi x) =
      wedge ((polarized p v).chi x) ((polarized p v).psi x) := by
    funext i
    fin_cases i <;> simp [breathing, polarized, wedge, v] <;> ring
  exact (show exteriorAreaBond 19 (breathing R p u) e =
    exteriorAreaBond 19 (polarized p v) e by rw [exteriorAreaBond, exteriorAreaBond, eq, eq]).trans
    (native_overlap p v e hp)

/-- Uniform real slice used to test whether the original vacuum radius is invariant. -/
def uniformPair (S : Type) (r u : ℝ) : State S :=
  ⟨fun _ => ![0,0,u], fun _ => ![r,0,0]⟩

/-- The exact radial acceleration at uniform real data for any directed bond list. -/
theorem uniform_radial [Fintype S] [Fintype E] (b : E → Bond S) (x : S) (r u : ℝ) :
    (acceleration (uniformPair S r u) b).chi x 0 =
      ((-(3 * (r^2 - 19^2)^5 / 19^8 + u^2) * r : ℝ) : ℂ) := by
  classical
  have eq (z : ℂ) :
      substratePotentialFirstVariation 19 (uniformPair S r u) ⟨0, probe x 0 z⟩ b =
        (3 * (r^2 - 19^2)^5 / 19^8 + u^2) * r * z.re := by
    let s := uniformPair S r u
    let v : State S := ⟨0, probe x 0 z⟩
    have site (y : S) : substrateSitePotentialFirstVariation 19 s v y =
        if y = x then (3 * (r^2 - 19^2)^5 / 19^8 + u^2) * r * z.re else 0 := by
      by_cases h : y = x <;>
        simp [substrateSitePotentialFirstVariation, substrateRadialWellFirstVariation,
          density, Fin.sum_univ_succ, c3RealPair, s, v, uniformPair, probe, h,
          Complex.normSq_apply, Complex.mul_re]
      ring
    have bond (e : Bond S) : exteriorAreaBondFirstVariation 19 s v e = 0 := by
      simp [exteriorAreaBondFirstVariation, bondAreaDifference, difference, s,
        uniformPair, c3RealPair]
    have spring (e : Bond S) : substrateChiSpringBondFirstVariation s v e = 0 := by
      simp [substrateChiSpringBondFirstVariation, chiBondDifference, difference, s,
        uniformPair, c3RealPair]
    change substratePotentialFirstVariation 19 s v b = _
    simp [substratePotentialFirstVariation, site, bond, spring]
  apply Complex.ext <;> simp only [acceleration, force, eq, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.I_re, mul_one, mul_zero, neg_zero, neg_mul]

theorem radius_departure [Fintype S] [Fintype E] (b : E → Bond S) (x : S) (u h : ℝ) :
    let s := uniformPair S 19 u
    (advance h b s s).chi x 0 = (19 : ℂ) * (1 - (h * u : ℂ)^2) := by
  simp only [advance, uniform_radial]
  norm_num [uniformPair]
  ring

/-- Recover an orientation from two components wherever the radius is positive. -/
theorem recover_frame (a b : ℂ) (r : ℝ) (hr : 0 < r)
    (hlen : Complex.normSq a + Complex.normSq b = r ^ 2) :
    ∃ p : Q, UnitQ p ∧ (r : ℂ) * readK p = a ∧ (r : ℂ) * second p = b := by
  let p : Q := ⟨a.re / r, b.re / r, a.im / r, b.im / r⟩
  refine ⟨p, ?_, ?_, ?_⟩
  · simp only [UnitQ, Quaternion.normSq_def', p]
    simp only [Complex.normSq_apply] at hlen
    field_simp
    nlinarith
  · apply Complex.ext <;> simp [readK, p, mul_div_cancel₀ _ hr.ne']
  · apply Complex.ext <;> simp [second, p, mul_div_cancel₀ _ hr.ne']

/-- Every nonvanishing polarized configuration has a unit frame and a positive radius. -/
theorem plane_factor (s : State S) (hs : InPlane s) (hn : ∀ x, 0 < density (s.chi x)) :
    ∃ (R : S → ℝ) (p : S → Q), (∀ x, 0 < R x) ∧ (∀ x, UnitQ (p x)) ∧
      s = breathing R p (fun x => s.psi x 2) := by
  let R := fun x => Real.sqrt (density (s.chi x))
  have hr (x : S) : 0 < R x := Real.sqrt_pos.mpr (hn x)
  have hl (x : S) : Complex.normSq (s.chi x 0) + Complex.normSq (s.chi x 1) = R x ^ 2 := by
    rw [show R x ^ 2 = density (s.chi x) from Real.sq_sqrt (hn x).le]
    simp [density, Fin.sum_univ_succ, (hs x).2.2]
  choose p hp ha hb using fun x => recover_frame _ _ _ (hr x) (hl x)
  refine ⟨R, p, hr, hp, ?_⟩
  have e₁ : s.psi = (breathing R p (fun x => s.psi x 2)).psi := by
    funext x i
    fin_cases i <;> simp [breathing, (hs x).1, (hs x).2.1]
  have e₂ : s.chi = (breathing R p (fun x => s.psi x 2)).chi := by
    funext x i
    fin_cases i <;> simp [breathing, ha, hb, (hs x).2.2]
  exact congrArg₂ State.mk e₁ e₂

end
end LeanGauge
